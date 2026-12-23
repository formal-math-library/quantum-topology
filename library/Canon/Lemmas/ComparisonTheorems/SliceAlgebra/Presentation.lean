/-
The algebra of a slice by generators and relations.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism

/-!
# The algebra of a slice by generators and relations

Ozsváth and Szabó define the algebra `B(m, k, S)` in three steps: the algebra `B_0(m, k)` with a
copy of `F[U_1, …, U_m]` for each pair of states, its quotient by the products of two shifts in the
same direction and by the `U_j` at states beside which nothing lies, and central generators `C_j`
with `C_j ^ 2 = 0` and `dC_j = U_j`.  So a homomorphism from `B(m, k, S)` to a ring is a family of
elements that satisfy these rules.  The algebra on the basis of pure elements has this property.

## Main results

* `ComparisonTheorems.SliceAlgebra.existsUnique_ringHom_iff_relations`: the universal property.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState MvPolynomial

variable {m k : ℕ} {S : Finset ℕ} {R : Type*} [Ring R]

/-- Elements of a ring that satisfy the rules of `B_0(m, k)` are the images of its elements
`φ^{x,y}(p)`. -/
theorem exists_pairSum_ringHom
    (φ : IdemState m k → IdemState m k → VarRing m →+ R) (h1 : ∑ x, φ x x 1 = 1)
    (hmul : ∀ x y z p q, φ x y p * φ y z q = φ x z (p * q * monomial (productExponent x y z) 1))
    (hne : ∀ x y y' z p q, y ≠ y' → φ x y p * φ y' z q = 0) :
    ∃ f : PairSum m k →+* R, ∀ x y p, f (phi x y p) = φ x y p := by
  refine ⟨{ toFun := fun a => ∑ x, ∑ y, φ x y (a x y)
            map_zero' := by simp [PairSum.zero_apply]
            map_add' := fun a b => by simp [PairSum.add_apply, Finset.sum_add_distrib]
            map_one' := ?_
            map_mul' := fun a b => ?_ }, fun x y p => ?_⟩
  · simp only [PairSum.one_apply, apply_ite (φ _ _), map_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact h1
  · have h : ∀ x y, φ x y (a x y) * ∑ y', ∑ z, φ y' z (b y' z) =
        ∑ z, φ x z (a x y * b y z * monomial (productExponent x y z) 1) := fun x y => by
      rw [Finset.mul_sum, Finset.sum_eq_single y]
      · simp only [Finset.mul_sum, hmul]
      · intro y' _ hy'
        simp only [Finset.mul_sum, hne _ _ _ _ _ _ hy'.symm, Finset.sum_const_zero]
      · simp
    simp only [PairSum.mul_apply, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (h x y).symm
  · change ∑ x', ∑ y', φ x' y' (phi x y p x' y') = _
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp [phi_apply]
    · intro y' _ hy'
      simp [phi_apply, hy']
    · simp
    · intro x' _ hx'
      simp [phi_apply, hx']
    · simp

/-- Elements of a ring that satisfy the rules of `B(m, k)` are the images of the classes of the
`φ^{x,y}(p)`. -/
theorem exists_reduced_ringHom
    (φ : IdemState m k → IdemState m k → VarRing m →+ R) (h1 : ∑ x, φ x x 1 = 1)
    (hmul : ∀ x y z p q, φ x y p * φ y z q = φ x z (p * q * monomial (productExponent x y z) 1))
    (hne : ∀ x y y' z p q, y ≠ y' → φ x y p * φ y' z q = 0)
    (hs : ∀ (i : ℕ) (x y z : IdemState m k),
      i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1)) →
      i ∈ y.1 ∧ i + 1 ∉ y.1 ∧ z.1 = insert (i + 1) (y.1.erase i) →
      φ x y 1 * φ y z 1 = 0 ∧ φ z y 1 * φ y x 1 = 0)
    (hU : ∀ (x : IdemState m k) (j : Finset.Icc 1 m), (j : ℕ) - 1 ∉ x.1 → (j : ℕ) ∉ x.1 →
      φ x x (X j) = 0) :
    ∃ f : ReducedAlgebra m k →+* R, ∀ x y p, f (toReduced (phi x y p)) = φ x y p := by
  obtain ⟨f, hf⟩ := exists_pairSum_ringHom φ h1 hmul hne
  have hR : ∀ j, f (rightShift j) = ∑ x : IdemState m k, ∑ y : IdemState m k,
      if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then
        φ x y 1 else 0 := fun j => by
    simp only [rightShift, map_sum, apply_ite f, map_zero, hf]
  have hL : ∀ j, f (leftShift j) = ∑ x : IdemState m k, ∑ y : IdemState m k,
      if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then
        φ y x 1 else 0 := fun j => by
    simp only [leftShift, map_sum, apply_ite f, map_zero, hf]
  refine ⟨RingCon.lift _ f (span_ringCon_le_ker _ ?_), fun x y p =>
    (RingCon.lift_mk' _ _).trans (hf x y p)⟩
  rintro a (⟨i, j, hij, rfl | rfl⟩ | ⟨x, j, h, h', rfl⟩)
  · rw [map_mul, hL, hL]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h1 h2
    · by_cases hyz : z = y
      · subst hyz
        exact (hs i x z w h2 (by simpa [hij] using h1)).2
      · exact hne _ _ _ _ _ _ hyz
    all_goals simp
  · rw [map_mul, hR, hR]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h1 h2
    · by_cases hwx : w = x
      · subst hwx
        exact (hs i z w y h1 (by simpa [hij] using h2)).1
      · exact hne _ _ _ _ _ _ hwx
    all_goals simp
  · rw [phi_mul_varU, hf, hU x j h h']

open scoped IsMulCommutative in
/-- Commuting elements give a homomorphism from the monomials. -/
theorem exists_monomial_monoidHom {σ M : Type*} [Monoid M] (C : σ → M)
    (h : ∀ i j, C i * C j = C j * C i) :
    ∃ g : Multiplicative (σ →₀ ℕ) →* M, (∀ j, g (.ofAdd (Finsupp.single j 1)) = C j) ∧
      ∀ a, (∀ j, Commute a (C j)) → ∀ e, Commute a (g e) := by
  have : IsMulCommutative (Submonoid.closure (Set.range C)) :=
    Submonoid.isMulCommutative_closure _ (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact h i j)
  let g₀ : (σ →₀ ℕ) →+ Additive (Submonoid.closure (Set.range C)) :=
    Finsupp.liftAddHom fun j => multiplesHom (Additive (Submonoid.closure (Set.range C)))
      (Additive.ofMul ⟨C j, Submonoid.subset_closure ⟨j, rfl⟩⟩)
  refine ⟨(Submonoid.subtype _).comp (AddMonoidHom.toMultiplicativeLeft g₀), fun j => ?_,
    fun a ha e => ?_⟩
  · change ((g₀ (Finsupp.single j 1)).toMul : M) = C j
    rw [Finsupp.liftAddHom_apply_single]
    simp
  · have h2 : Submonoid.closure (Set.range C) ≤ Submonoid.centralizer {a} :=
      Submonoid.closure_le.2 (by
        rintro _ ⟨j, rfl⟩
        exact Submonoid.mem_centralizer_iff.2 fun b hb => by rw [hb]; exact ha j)
    exact Submonoid.mem_centralizer_iff.1 (h2 (Subtype.property _)) a rfl

/-- A homomorphism from `B(m, k, S)` is determined by its values on the generators. -/
theorem ringHom_ext_of_generators {f g : ExteriorExtension m k S →+* R}
    (hφ : ∀ x y p, f (toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x y p)))) =
      g (toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x y p)))))
    (hC : ∀ j, f (toExterior (varC j)) = g (toExterior (varC j))) : f = g := by
  have h : f.comp toExterior = g.comp toExterior := by
    refine RingHom.eq_of_eqOn_set_dense closure_constants_variables ?_
    rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (relationIdeal m k).ringCon b
      have h : (f.comp (toExterior.comp AddMonoidAlgebra.singleZeroRingHom)).comp toReduced a =
          (g.comp (toExterior.comp AddMonoidAlgebra.singleZeroRingHom)).comp toReduced a := by
        rw [PairSum.eq_sum_single a]
        simp only [map_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hφ x y _
      exact h
    · exact hC j
  ext a
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k S).ringCon a
  exact DFunLike.congr_fun h a

/-- The homomorphism from `B(m, k, S)` sends `φ^{x,y}(p)` to its value. -/
theorem extendedHom_phi (x y : IdemState m k) (p : VarRing m) :
    extendedHom m k S (toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x y p)))) =
      entryHom S x y p := by
  rw [extendedHom_toExterior, polynomialHom_single, ofAdd_zero, map_one, mul_one,
    reducedHom_toReduced, pairHom_phi]

/-- The homomorphism from `B(m, k, S)` sends `C_j` to the exterior generator. -/
theorem extendedHom_varC (j : GenIndex m S) :
    extendedHom m k S (toExterior (varC j)) = exteriorProduct m k S {(j.1 : ℕ)} := by
  have h2 : positions (generatorPosition m S) (Finsupp.single j 1) = {(j.1 : ℕ)} := by
    rw [positions, Finsupp.support_single j one_ne_zero, Finset.map_singleton]
    rfl
  rw [varC, extendedHom_toExterior, polynomialHom_single, map_one, one_mul, exteriorHom_apply,
    if_pos, toAdd_ofAdd, h2]
  intro i
  rw [toAdd_ofAdd, Finsupp.single_apply]
  split_ifs <;> omega

/-- Elements of a ring that satisfy the rules of `B(m, k, S)` are the images of its generators. -/
theorem exists_exterior_ringHom (f : ReducedAlgebra m k →+* R) (C : GenIndex m S → R)
    (hC : ∀ j, C j * C j = 0) (hCC : ∀ i j, C i * C j = C j * C i)
    (hCf : ∀ j x y p, C j * f (toReduced (phi x y p)) = f (toReduced (phi x y p)) * C j) :
    ∃ g : ExteriorExtension m k S →+* R,
      (∀ b, g (toExterior (AddMonoidAlgebra.single 0 b)) = f b) ∧
        ∀ j, g (toExterior (varC j)) = C j := by
  obtain ⟨h, hh, hhc⟩ := exists_monomial_monoidHom C hCC
  have hcomm : ∀ b j, Commute (f b) (C j) := fun b j => by
    obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (relationIdeal m k).ringCon b
    change Commute (f.comp toReduced a) (C j)
    rw [PairSum.eq_sum_single a]
    simp only [map_sum]
    exact Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => (hCf j x y _).symm
  let P : PolynomialAlgebra m k S →+* R :=
    AddMonoidAlgebra.liftNCRingHom f h fun b e => hhc _ (hcomm b) e
  have hP : ∀ e b, P (AddMonoidAlgebra.single e b) = f b * h (.ofAdd e) :=
    AddMonoidAlgebra.liftNCRingHom_single _ _ _
  have hPC : ∀ j, P (varC j) = C j := fun j => by rw [varC, hP, map_one, one_mul, hh]
  refine ⟨RingCon.lift _ P (span_ringCon_le_ker _ ?_), fun b => ?_, fun j => ?_⟩
  · rintro _ ⟨j, rfl⟩
    change P (varC j ^ 2) = 0
    rw [map_pow, hPC, sq, hC]
  · refine (RingCon.lift_mk' _ _).trans ?_
    rw [hP, ofAdd_zero, map_one, mul_one]
  · exact (RingCon.lift_mk' _ _).trans (hPC j)

/-- **The algebra of a slice by generators and relations.**  Let `v x i` be the number of elements
of the state `x` from `i` on, and let `shift i x y` mean that `y` is `x` with `i` in the place of
`i - 1`.  The algebra has elements `φ^{x,y}(p)`, for states `x`, `y` and a polynomial `p` in
`U_1, …, U_m`, and `C_j` for `j` in `S`, with `dφ^{x,y}(p) = 0` and `dC_j = U_j`.  It is universal:
elements `φ'^{x,y}(p)` and `C'_j` of a ring `R` are the images of these under exactly one
homomorphism if and only if they satisfy the rules of Ozsváth and Szabó:

* the unit is the sum of the `φ'^{x,x}(1)`, and products at states that do not meet are zero;
* `φ'^{x,y}(p) φ'^{y,z}(q) = φ'^{x,z}(p q U^t)` with
  `t = w^{x,y} + w^{y,z} - w^{x,z}`, where `w^{x,y}_i = |v x i - v y i| / 2`;
* `R_i R_{i+1} = 0` and `L_{i+1} L_i = 0`, state by state;
* `U_j` is zero at a state that contains neither `j - 1` nor `j`;
* the `C'_j` have square zero and commute with everything. -/
theorem existsUnique_ringHom_iff_relations (m k : ℕ) (S : Finset ℕ)
    {v : IdemState m k → ℕ → ℤ} (hv : ∀ x i, v x i = (x.1.filter (i ≤ ·)).card)
    {shift : ℕ → IdemState m k → IdemState m k → Prop}
    (hs : ∀ i x y, shift i x y ↔ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1))) :
    ∃ (φ : IdemState m k → IdemState m k →
          MvPolynomial (Finset.Icc 1 m) (ZMod 2) →+ BorderedKnot.SliceAlgebra m k S)
        (C : {j : Finset.Icc 1 m // (j : ℕ) ∈ S} → BorderedKnot.SliceAlgebra m k S),
      (∀ x y p, BorderedKnot.SliceAlgebra.differential (φ x y p) = 0) ∧
      (∀ j, BorderedKnot.SliceAlgebra.differential (C j) = ∑ x, φ x x (X j.1)) ∧
      ∀ {R : Type*} [Ring R]
        (φ' : IdemState m k → IdemState m k → MvPolynomial (Finset.Icc 1 m) (ZMod 2) →+ R)
        (C' : {j : Finset.Icc 1 m // (j : ℕ) ∈ S} → R),
        (∃! f : BorderedKnot.SliceAlgebra m k S →+* R,
          (∀ x y p, f (φ x y p) = φ' x y p) ∧ ∀ j, f (C j) = C' j) ↔
        ∑ x, φ' x x 1 = 1 ∧
        (∀ x y y' z p q, y ≠ y' → φ' x y p * φ' y' z q = 0) ∧
        (∀ x y z p q, ∀ t : Finset.Icc 1 m →₀ ℕ,
          (∀ i, 2 * (t i : ℤ) = |v x i - v y i| + |v y i - v z i| - |v x i - v z i|) →
          φ' x y p * φ' y z q = φ' x z (p * q * monomial t 1)) ∧
        (∀ i x y z, shift i x y → shift (i + 1) y z →
          φ' x y 1 * φ' y z 1 = 0 ∧ φ' z y 1 * φ' y x 1 = 0) ∧
        (∀ x (j : Finset.Icc 1 m), (j : ℕ) - 1 ∉ x.1 → (j : ℕ) ∉ x.1 → φ' x x (X j) = 0) ∧
        ∀ j, C' j * C' j = 0 ∧ (∀ i, C' i * C' j = C' j * C' i) ∧
          ∀ x y p, C' j * φ' x y p = φ' x y p * C' j := by
  have hj (j : GenIndex m S) : {(j.1 : ℕ)} ⊆ S ∩ Finset.Icc 1 m :=
    Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨j.2, j.1.2⟩)
  refine ⟨fun x y => (entryHom S x y).toAddMonoidHom, fun j => exteriorProduct m k S {(j.1 : ℕ)},
    fun x y p => ?_, fun j => ?_, fun {R} _ φ' C' => ⟨?_, ?_⟩⟩
  · change BorderedKnot.SliceAlgebra.differential (entryHom S x y p) = 0
    rw [← pairHom_phi, ← reducedHom_toReduced, differential_reducedHom]
  · change BorderedKnot.SliceAlgebra.differential (exteriorProduct m k S {(j.1 : ℕ)}) =
      ∑ x, entryHom S x x (X j.1)
    rw [differential_exteriorProduct j.2, varU, map_sum]
    exact Finset.sum_congr rfl fun x _ => pairHom_phi x x _
  · rintro ⟨f, ⟨hφ, hC⟩, -⟩
    change ∀ x y p, f (entryHom S x y p) = φ' x y p at hφ
    simp only [← hφ, ← hC, ← map_mul]
    refine ⟨?_, fun x y y' z p q h => ?_, fun x y z p q t ht => ?_, fun i x y z h1 h2 => ?_,
      fun x j h h' => ?_, fun j => ⟨?_, fun i => ?_, fun x y p => ?_⟩⟩
    · have h1 : pairHom m k S 1 = ∑ x, entryHom S x x 1 := by
        rw [pairHom_apply]
        simp only [PairSum.one_apply, apply_ite (entryHom S _ _), map_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      rw [← map_sum, ← h1, map_one, map_one]
    · rw [entryHom_mul_of_ne h, map_zero]
    · obtain rfl : t = productExponent x y z := by
        ext i
        have h1 := two_mul_productExponent x y z i
        have h2 := ht i
        simp only [hv] at h2
        change _ = |((x.1.filter ((i : ℕ) ≤ ·)).card : ℤ) - (y.1.filter ((i : ℕ) ≤ ·)).card| +
          |((y.1.filter ((i : ℕ) ≤ ·)).card : ℤ) - (z.1.filter ((i : ℕ) ≤ ·)).card| -
            |((x.1.filter ((i : ℕ) ≤ ·)).card : ℤ) - (z.1.filter ((i : ℕ) ≤ ·)).card| at h1
        omega
      rw [entryHom_mul]
    · rw [hs] at h1 h2
      have h3 : ¬ Close x.1 z.1 := not_close_of_shifts h1 (by simpa using h2)
      rw [entryHom_mul, entryHom_mul, entryHom_eq_zero_of_not_close h3,
        entryHom_eq_zero_of_not_close fun h => h3 h.symm, map_zero]
      exact ⟨rfl, rfl⟩
    · rw [← pairHom_phi, ← phi_mul_varU, pairHom_relation _ (Or.inr ⟨x, j, h, h', rfl⟩), map_zero]
    · rw [exteriorProduct_mul (hj j) (hj j), if_neg (by simp), map_zero]
    · rw [(commute_exteriorProduct (hj j) _).eq]
    · rw [(commute_exteriorProduct (hj j) _).eq]
  · rintro ⟨h1, hne, hmul, hR, hU, hC⟩
    obtain ⟨f, hf⟩ := exists_reduced_ringHom φ' h1 (fun x y z p q => hmul x y z p q _ fun i => by
      simp only [hv]
      exact two_mul_productExponent x y z i) hne (fun i x y z h h' =>
        hR i x y z ((hs _ _ _).2 h) ((hs _ _ _).2 (by simpa using h'))) hU
    obtain ⟨g, hg, hgC⟩ := exists_exterior_ringHom f C' (fun j => (hC j).1)
      (fun i j => (hC j).2.1 i) fun j x y p => by rw [hf]; exact (hC j).2.2 x y p
    let e := RingEquiv.ofBijective (extendedHom m k S) (extendedHom_bijective m k S)
    have he : ∀ x y p, e.symm (entryHom S x y p) =
        toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x y p))) := fun x y p =>
      e.symm_apply_eq.2 (extendedHom_phi x y p).symm
    have heC : ∀ j : GenIndex m S, e.symm (exteriorProduct m k S {(j.1 : ℕ)}) =
        toExterior (varC j) := fun j => e.symm_apply_eq.2 (extendedHom_varC j).symm
    refine ⟨g.comp e.symm.toRingHom, ⟨fun x y p => ?_, fun j => ?_⟩, fun f' ⟨h, h'⟩ => ?_⟩
    · change g (e.symm (entryHom S x y p)) = _
      rw [he, hg, hf]
    · change g (e.symm (exteriorProduct m k S {(j.1 : ℕ)})) = _
      rw [heC, hgC]
    · have h2 : f'.comp (extendedHom m k S) = g := ringHom_ext_of_generators (fun x y p => by
          rw [RingHom.comp_apply, extendedHom_phi, hg, hf]
          exact h x y p) fun j => by
          rw [RingHom.comp_apply, extendedHom_varC, hgC]
          exact h' j
      ext a
      obtain ⟨a, rfl⟩ := e.surjective a
      exact (DFunLike.congr_fun h2 a).trans (congrArg g (e.symm_apply_apply a).symm)

end ComparisonTheorems.SliceAlgebra
