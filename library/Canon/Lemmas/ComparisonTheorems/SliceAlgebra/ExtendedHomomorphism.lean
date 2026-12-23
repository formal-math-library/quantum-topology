/-
The algebra of a slice as a quotient, compared with its basis of pure elements.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExteriorProducts
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.PairHomomorphism
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# The comparison of the two forms of the algebra of a slice

The homomorphism from `B(m, k)` extends to `B(m, k, S)` by the exterior generators.  It sends the
element `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` to the pure element with these data, or to zero when they are
not pure, it commutes with the differentials, and it is bijective.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.extendedHom`: the homomorphism from `B(m, k, S)`.

## Main results

* `ComparisonTheorems.SliceAlgebra.extendedHom_monomialElement`: its values on monomials.
* `ComparisonTheorems.SliceAlgebra.extendedHom_differential`: it commutes with the differentials.
* `ComparisonTheorems.SliceAlgebra.extendedHom_bijective`: it is bijective.
* `ComparisonTheorems.SliceAlgebra.mem_maslovPart_iff`: it respects the Maslov gradings.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState BorderedKnot.SliceAlgebra MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-- The position of an exterior generator. -/
def generatorPosition (m : ℕ) (S : Finset ℕ) : GenIndex m S ↪ ℕ :=
  (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)

/-- The exterior generators sit at the elements of `S` between `1` and `m`. -/
theorem generatorPosition_mem (j : GenIndex m S) :
    generatorPosition m S j ∈ S ∩ Finset.Icc 1 m :=
  Finset.mem_inter.2 ⟨j.2, j.1.2⟩

/-- The homomorphism from the polynomials in the `C_j` over `B(m, k)`. -/
noncomputable def polynomialHom (m k : ℕ) (S : Finset ℕ) :
    PolynomialAlgebra m k S →+* SliceAlgebra m k S :=
  AddMonoidAlgebra.liftNCRingHom (reducedHom m k S)
    (exteriorHom k (generatorPosition m S) generatorPosition_mem) fun a e => by
      rw [exteriorHom_apply]
      split_ifs
      · exact commute_exteriorProduct (positions_subset _ generatorPosition_mem _) _
      · exact Commute.zero_right _

/-- The value of the homomorphism on a monomial in the `C_j`. -/
theorem polynomialHom_single (c : GenIndex m S →₀ ℕ)
    (b : ReducedAlgebra m k) :
    polynomialHom m k S (AddMonoidAlgebra.single c b) = reducedHom m k S b *
      exteriorHom k (generatorPosition m S) generatorPosition_mem (Multiplicative.ofAdd c) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

/-- The homomorphism kills the squares of the `C_j`. -/
theorem polynomialHom_square (a : PolynomialAlgebra m k S)
    (h : a ∈ Set.range fun j => varC j ^ 2) : polynomialHom m k S a = 0 := by
  obtain ⟨j, rfl⟩ := h
  change polynomialHom m k S (AddMonoidAlgebra.single (Finsupp.single j 1) 1 ^ 2) = 0
  rw [AddMonoidAlgebra.single_pow, polynomialHom_single, exteriorHom_apply, if_neg, mul_zero]
  intro h
  have := h j
  simp at this

/-- The homomorphism from `B(m, k, S)` to the algebra of a slice. -/
noncomputable def extendedHom (m k : ℕ) (S : Finset ℕ) :
    ExteriorExtension m k S →+* SliceAlgebra m k S :=
  RingCon.lift _ (polynomialHom m k S) (span_ringCon_le_ker _ polynomialHom_square)

/-- The value of the homomorphism on the class of a polynomial. -/
theorem extendedHom_toExterior (a : PolynomialAlgebra m k S) :
    extendedHom m k S (toExterior a) = polynomialHom m k S a :=
  RingCon.lift_mk' _ _

/-- The class of a monomial in all variables. -/
noncomputable def monomialClass (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (c : GenIndex m S →₀ ℕ) : ExteriorExtension m k S :=
  toExterior (AddMonoidAlgebra.single c (toReduced (phi x y (monomial e 1))))

/-- The value of the class of a monomial. -/
theorem extendedHom_monomialClass (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (c : GenIndex m S →₀ ℕ) : extendedHom m k S (monomialClass x y e c) =
      if ∀ j, c j ≤ 1 then monomialValue S x y e (positions (generatorPosition m S) c) else 0 := by
  rw [monomialClass, extendedHom_toExterior, polynomialHom_single, reducedHom_toReduced,
    pairHom_phi, entryHom_monomial, exteriorHom_apply, toAdd_ofAdd]
  by_cases h : ∀ j, c j ≤ 1
  · rw [if_pos h, if_pos h, monomialValue, ofData_mul_exteriorProduct (isAdmissible_doubledWeight
      x y e (Finset.empty_subset _)) (positions_subset _ generatorPosition_mem _),
      if_pos (Finset.disjoint_empty_left _), Finset.empty_union]
    rfl
  · rw [if_neg h, if_neg h, mul_zero]

/-- The exponents of the product of the `C_j`, `j ∈ T`. -/
noncomputable def generatorExponents (m : ℕ) (S T : Finset ℕ) :
    GenIndex m S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if (j.1 : ℕ) ∈ T then 1 else 0

/-- The generators that divide the product of the `C_j`, `j ∈ T`, are those at `T`. -/
theorem positions_generatorExponents {T : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    positions (generatorPosition m S) (generatorExponents m S T) = T := by
  ext a
  rw [positions, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finsupp.mem_support_iff] at hj
    change (if _ then 1 else 0) ≠ 0 at hj
    by_contra h
    exact hj (if_neg h)
  · intro ha
    have hS := Finset.mem_inter.1 (hT ha)
    refine ⟨⟨⟨a, hS.2⟩, hS.1⟩, ?_, rfl⟩
    rw [Finsupp.mem_support_iff]
    change (if _ then 1 else 0) ≠ 0
    rw [if_pos (by exact ha)]
    exact one_ne_zero

/-- The product of the `C_j`, `j ∈ T`, has no squares. -/
theorem generatorExponents_le (T : Finset ℕ) (j : GenIndex m S) :
    generatorExponents m S T j ≤ 1 := by
  change (if _ then 1 else 0) ≤ 1
  split_ifs <;> omega

/-- The element `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` is sent to the pure element with these data, or to zero
when they are not pure. -/
theorem extendedHom_monomialElement (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    extendedHom m k S (monomialElement x y e T) = pureElement S x y e T := by
  change extendedHom m k S (monomialClass x y e (generatorExponents m S T)) = _
  rw [extendedHom_monomialClass, if_pos (generatorExponents_le T), positions_generatorExponents hT,
    monomialValue_eq x y e hT]

/-! ### Bijectivity -/

/-- The exponents of the monomial of a pure element. -/
noncomputable def exponents (p : PureElement m k S) : Finset.Icc 1 m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun t =>
    (p.weight t - ((weight p.left t : ℤ) - weight p.right t).natAbs) / 2

/-- The monomial of a pure element has its weights. -/
theorem doubledWeight_exponents (p : PureElement m k S) :
    doubledWeight p.left p.right (exponents p) = p.weight := funext fun t => by
  have h1 := p.min_le t
  have h2 := p.parity t
  simp only [countFrom_eq_weight, abs_eq_max_neg, Int.even_iff] at h1 h2
  unfold doubledWeight
  split_ifs with ht
  · change _ + 2 * ((p.weight t - ((weight p.left t : ℤ) - weight p.right t).natAbs) / 2) = _
    omega
  · exact (p.support t (by rw [Finset.mem_Icc] at ht; omega)).symm

/-- The weights of a pure element determine the exponents of its monomial. -/
theorem exponents_eq {p : PureElement m k S} {e : Finset.Icc 1 m →₀ ℕ}
    (h : p.weight = doubledWeight p.left p.right e) : exponents p = e := Finsupp.ext fun t => by
  change (p.weight t - ((weight p.left t : ℤ) - weight p.right t).natAbs) / 2 = _
  rw [h, doubledWeight, dif_pos t.2, Subtype.coe_eta]
  omega

/-- The class of a monomial is zero, or it is `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` for the data of a pure
element. -/
theorem monomialClass_eq (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (c : GenIndex m S →₀ ℕ) :
    monomialClass x y e c = 0 ∨ ∃ p : PureElement m k S,
      monomialClass x y e c = monomialElement p.left p.right (exponents p) p.gens := by
  by_cases hv : Vanishes m x.1 y.1 (doubledWeight x y e)
  · left
    rw [monomialClass, mk'_eq_zero_of_mem (phi_monomial_mem hv), AddMonoidAlgebra.single_zero,
      map_zero]
  by_cases hc : ∀ j, c j ≤ 1
  · right
    have hs := isAdmissible_doubledWeight (S := S) x y e
      (positions_subset (generatorPosition m S) generatorPosition_mem c)
    refine ⟨⟨x, y, doubledWeight x y e, positions (generatorPosition m S) c, hs.min_le, hs.parity,
      hs.support, hs.gens_subset, hv⟩, ?_⟩
    rw [exponents_eq (e := e) rfl]
    change _ = monomialClass x y e (generatorExponents m S _)
    congr 1
    ext j
    change c j = if generatorPosition m S j ∈ positions (generatorPosition m S) c then 1 else 0
    have := hc j
    have h : generatorPosition m S j ∈ positions (generatorPosition m S) c ↔ c j ≠ 0 := by
      rw [positions, Finset.mem_map', Finsupp.mem_support_iff]
    split_ifs with h' <;> rw [h] at h' <;> omega
  · left
    obtain ⟨j, hj⟩ := not_forall.1 hc
    have h : (AddMonoidAlgebra.single c (toReduced (phi x y (monomial e 1))) :
        PolynomialAlgebra m k S) =
        AddMonoidAlgebra.single (c - Finsupp.single j 2) (toReduced (phi x y (monomial e 1))) *
          AddMonoidAlgebra.single (Finsupp.single j 1) 1 ^ 2 := by
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      ext i
      by_cases hi : i = j
      · subst hi
        simp
        omega
      · simp [Ne.symm hi]
    rw [monomialClass, h]
    exact mk'_eq_zero_of_mem (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span ⟨j, rfl⟩))

/-- An element of `B(m, k)` times a product of the `C_j` is a sum of classes of monomials. -/
theorem toExterior_single_mem (c : GenIndex m S →₀ ℕ) (b : ReducedAlgebra m k) :
    toExterior (AddMonoidAlgebra.single c b) ∈
      AddSubgroup.closure {a | ∃ x y e, a = monomialClass x y e c} := by
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (relationIdeal m k).ringCon b
  let f : PairSum m k →+ ExteriorExtension m k S :=
    (toExterior (S := S)).toAddMonoidHom.comp
      ((AddMonoidAlgebra.singleAddHom c).comp toReduced.toAddMonoidHom)
  have h : ∀ (x y : IdemState m k) (p : VarRing m), f (phi x y p) ∈
      AddSubgroup.closure {a | ∃ x y e, a = monomialClass x y e c} := fun x y p => by
    induction p using varRing_induction with
    | zero => rw [map_zero, map_zero]; exact AddSubgroup.zero_mem _
    | add p q hp hq => rw [map_add, map_add]; exact AddSubgroup.add_mem _ hp hq
    | monomial e => exact AddSubgroup.subset_closure ⟨x, y, e, rfl⟩
  change f b ∈ _
  rw [PairSum.eq_sum_single b, map_sum]
  refine AddSubgroup.sum_mem _ fun x _ => ?_
  rw [map_sum]
  exact AddSubgroup.sum_mem _ fun y _ => h x y _

/-- The classes of the monomials generate `B(m, k, S)` as a group. -/
theorem closure_monomialClass (m k : ℕ) (S : Finset ℕ) :
    AddSubgroup.closure {a : ExteriorExtension m k S | ∃ x y e c, a = monomialClass x y e c} =
      ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k S).ringCon a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add a b ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
  | single c b =>
    refine AddSubgroup.closure_mono ?_ (toExterior_single_mem c b)
    exact fun _ ⟨x, y, e, h⟩ => ⟨x, y, e, c, h⟩

/-- The monomial with the data of a pure element is sent to it. -/
theorem extendedHom_exponents (p : PureElement m k S) :
    extendedHom m k S (monomialElement p.left p.right (exponents p) p.gens) = basisElem p := by
  rw [extendedHom_monomialElement p.left p.right (exponents p) p.gens_subset,
    ← monomialValue_eq _ _ _ p.gens_subset, monomialValue, doubledWeight_exponents,
    PureElement.ofData_self]
  rfl

/-- The homomorphism from `B(m, k, S)` to the algebra of a slice is bijective. -/
theorem extendedHom_bijective (m k : ℕ) (S : Finset ℕ) :
    Function.Bijective (extendedHom m k S) := by
  refine bijective_of_closure (ι := PureElement m k S) (fun a => ?_)
    (extendedHom m k S).toAddMonoidHom
    (fun p => monomialElement p.left p.right (exponents p) p.gens) (closure_monomialClass m k S)
    extendedHom_exponents ?_
  · have h := congrArg ((toExterior (S := S)).comp AddMonoidAlgebra.singleZeroRingHom)
      (ReducedAlgebra.two_eq_zero (m := m) (k := k))
    rw [map_ofNat, map_zero] at h
    rw [nsmul_eq_mul, Nat.cast_ofNat, h, zero_mul]
  · rintro _ ⟨x, y, e, c, rfl⟩
    exact monomialClass_eq x y e c

/-! ### The degrees -/

/-- The number of exterior generators that divide a monomial without squares. -/
theorem card_positions {c : GenIndex m S →₀ ℕ} (hc : ∀ j, c j ≤ 1) :
    (positions (generatorPosition m S) c).card = c.degree := by
  rw [positions, Finset.card_map, Finset.card_eq_sum_ones, Finsupp.degree_apply]
  exact Finset.sum_congr rfl fun j hj =>
    (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)).antisymm (hc j)

/-- The Maslov grading of a pure element is the Maslov degree of its monomial. -/
theorem maslov_eq_maslovDegree {p : PureElement m k S} {t : Finset.Icc 1 m →₀ ℕ}
    {c : GenIndex m S →₀ ℕ} {w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}
    (hp : p.weight = doubledWeight p.left p.right t) (hc : ∀ j, c j ≤ 1)
    (hg : p.gens = positions (generatorPosition m S) c)
    (hw : ∀ i, (w i : ℚ) = relativeWeight p.left p.right i + t i) :
    (p.maslov : ℚ) = maslovDegree m S (w, c) := by
  have h1 : S ∩ Finset.Icc 1 m = Finset.univ.map (generatorPosition m S) := Finset.ext fun a =>
    ⟨fun h => Finset.mem_map.2 ⟨⟨⟨a, (Finset.mem_inter.1 h).2⟩, (Finset.mem_inter.1 h).1⟩,
      Finset.mem_univ _, rfl⟩, fun h => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
        exact generatorPosition_mem j⟩
  rw [PureElement.maslov, h1, Finset.sum_map, maslovDegree_apply, hg, card_positions hc,
    Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : generatorPosition m S j ∈ p.gens ↔ c j ≠ 0 := by
    rw [hg, positions, Finset.mem_map', Finsupp.mem_support_iff]
  have h3 : p.weight (generatorPosition m S j) =
      ((weight p.left j.1 : ℤ) - weight p.right j.1).natAbs + 2 * t j.1 := by
    rw [hp]
    exact dif_pos j.1.2
  have h4 : (if c j ≠ 0 then 2 else 0) = 2 * c j := by
    have := hc j
    split_ifs <;> omega
  rw [PureElement.totalWeight, if_congr h2 rfl rfl, h3, h4, hw, relativeWeight]
  push_cast
  rw [Nat.cast_natAbs]
  push_cast
  ring

/-- An element has Maslov degree `n` if and only if all pure elements in its image have it. -/
theorem mem_maslovPart_iff (n : ℤ) (a : ExteriorExtension m k S) :
    a ∈ maslovPart m k S n ↔ ∀ p ∈ @Finsupp.support (PureElement m k S) (ZMod 2) _
      (extendedHom m k S a), p.maslov = n := by
  let f : ExteriorExtension m k S →ₗ[ZMod 2] (PureElement m k S →₀ ZMod 2) :=
    (extendedHom m k S).toAddMonoidHom.toZModLinearMap 2
  let P := Finsupp.supported (ZMod 2) (ZMod 2) {p : PureElement m k S | p.maslov = n}
  change _ ↔ f a ∈ P
  constructor
  · suffices h : maslovPart m k S n ≤ P.comap f from fun ha => h ha
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, c, b, hb, hn, rfl⟩
    let g : PairSum m k →+ (PureElement m k S →₀ ZMod 2) := f.toAddMonoidHom.comp
      ((toExterior (S := S)).toAddMonoidHom.comp
        ((AddMonoidAlgebra.singleAddHom c).comp toReduced.toAddMonoidHom))
    change g b ∈ P
    rw [PairSum.eq_sum_single b, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun y _ => ?_
    change g (phi x y (b x y)) ∈ P
    rw [(b x y).as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun t ht => ?_
    have h1 : coeff t (b x y) = 1 :=
      (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ (mem_support_iff.1 ht)
    rw [h1]
    change extendedHom m k S (monomialClass x y t c) ∈ P
    rw [extendedHom_monomialClass]
    split_ifs with hc
    · rw [monomialValue]
      cases h : PureElement.ofData x y (doubledWeight x y t)
          (positions (generatorPosition m S) c) with
      | none => exact P.zero_mem
      | some p =>
        obtain ⟨rfl, rfl, hp, hg⟩ : p.left = x ∧ p.right = y ∧ p.weight = doubledWeight x y t ∧
            p.gens = positions (generatorPosition m S) c := by
          unfold PureElement.ofData at h
          split at h <;> cases h
          exact ⟨rfl, rfl, rfl, rfl⟩
        exact Finsupp.single_mem_supported _ _ (Int.cast_injective (α := ℚ)
          ((maslov_eq_maslovDegree hp hc hg (hb _ _ t ht)).trans hn))
    · exact P.zero_mem
  · intro ha
    have h : P ≤ (maslovPart m k S n).map f := by
      refine (Finsupp.supported_eq_span_single _ _).trans_le (Submodule.span_le.2 ?_)
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw⟩ := PairSum.exists_weight p.left p.right (exponents p)
      refine ⟨monomialElement p.left p.right (exponents p) p.gens, Submodule.subset_span
        ⟨w, generatorExponents m S p.gens, _, PairSum.isHomogeneous_single hw 1, ?_, rfl⟩,
        extendedHom_exponents p⟩
      rw [← maslov_eq_maslovDegree (doubledWeight_exponents p).symm (generatorExponents_le _)
        (positions_generatorExponents p.gens_subset).symm hw, hp]
    obtain ⟨b, hb, hab⟩ := h ha
    exact (extendedHom_bijective m k S).1 hab ▸ hb

/-! ### The differentials -/

/-- The differential of an exterior generator is the variable. -/
theorem differential_exteriorProduct {j : Finset.Icc 1 m} (hj : (j : ℕ) ∈ S) :
    BorderedKnot.SliceAlgebra.differential (exteriorProduct m k S {(j : ℕ)}) =
      pairHom m k S (varU j) := by
  have hj' : {(j : ℕ)} ⊆ S ∩ Finset.Icc 1 m :=
    Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨hj, j.2⟩)
  rw [exteriorProduct, map_sum, varU, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [differential_ofData (isAdmissible_zero x hj'), Finset.sum_singleton, pairHom_phi,
    show (X j : VarRing m) = monomial (Finsupp.single j 1) 1 from rfl, entryHom_monomial,
    monomialValue]
  congr 2
  · funext t
    simp only [SlicePure.raise, doubledWeight]
    split_ifs with h1 h2 h2
    · obtain rfl : j = ⟨t, h2⟩ := Subtype.ext h1.symm
      simp
    · exact absurd (h1 ▸ j.2) h2
    · have : j ≠ ⟨t, h2⟩ := fun e => h1 (congrArg Subtype.val e).symm
      simp [Finsupp.single_eq_of_ne' this]
    · rfl
  · simp

/-- The homomorphism commutes with the differentials. -/
theorem extendedHom_differential (a : ExteriorExtension m k S) :
    extendedHom m k S (exteriorDifferential m k S a) =
      BorderedKnot.SliceAlgebra.differential (extendedHom m k S a) := by
  have hs : Function.Surjective (toExterior (m := m) (k := k) (S := S)) := RingCon.mk'_surjective _
  refine map_derivation_of_closure (extendedHom m k S) (exteriorDifferential m k S)
    (BorderedKnot.SliceAlgebra.differential (m := m) (k := k) (S := S)).toAddMonoidHom
    exteriorDifferential_mul BorderedKnot.SliceAlgebra.differential_mul
    (s := toExterior '' (Set.range
      (AddMonoidAlgebra.single (0 : GenIndex m S →₀ ℕ) : ReducedAlgebra m k → _) ∪
      Set.range fun j => (AddMonoidAlgebra.single (Finsupp.single j 1) 1 :
        PolynomialAlgebra m k S))) ?_ ?_ a
  · rw [← RingHom.map_closure, closure_constants_variables, ← RingHom.range_eq_map,
      RingHom.range_eq_top]
    exact hs
  · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · have h0 : polynomialDifferential m k S (AddMonoidAlgebra.single 0 b) = 0 := by
        rw [polynomialDifferential, centralDerivation_single]
        simp
      change extendedHom m k S (toExterior (polynomialDifferential m k S _)) =
        BorderedKnot.SliceAlgebra.differential (extendedHom m k S (toExterior _))
      rw [h0, map_zero, map_zero, extendedHom_toExterior, polynomialHom_single, ofAdd_zero, map_one,
        mul_one, differential_reducedHom]
    · have h1 : polynomialDifferential m k S (AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
          AddMonoidAlgebra.single 0 (toReduced (varU j.1)) := by
        rw [polynomialDifferential, centralDerivation_single, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [Finsupp.single_eq_of_ne hi]
        · simp
      have h2 : positions (generatorPosition m S) (Finsupp.single j 1) = {(j.1 : ℕ)} := by
        rw [positions, Finsupp.support_single j one_ne_zero, Finset.map_singleton]
        rfl
      change extendedHom m k S (toExterior (polynomialDifferential m k S _)) =
        BorderedKnot.SliceAlgebra.differential (extendedHom m k S (toExterior _))
      rw [h1, extendedHom_toExterior, polynomialHom_single, ofAdd_zero, map_one, mul_one,
        reducedHom_toReduced, extendedHom_toExterior, polynomialHom_single, map_one, one_mul,
        exteriorHom_apply, if_pos, toAdd_ofAdd, h2, differential_exteriorProduct j.2]
      intro i
      rw [toAdd_ofAdd, Finsupp.single_apply]
      split_ifs <;> omega

/-! ### The basis of `B(m, k, S)` -/

/-- The data of pure elements and the pure elements correspond. -/
noncomputable def pureEquiv (m k : ℕ) (S : Finset ℕ) :
    {q : IdemState m k × IdemState m k × (Finset.Icc 1 m →₀ ℕ) × Finset ℕ //
      IsPure S q.1 q.2.1 q.2.2.1 q.2.2.2} ≃ PureElement m k S where
  toFun q := q.2.toPureElement
  invFun p := ⟨(p.left, p.right, exponents p, p.gens), (isPure_iff p.gens_subset).2 (by
    rw [doubledWeight_exponents]
    exact p.not_vanishes)⟩
  left_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (exponents_eq rfl) rfl)))
  right_inv p := PureElement.ext rfl rfl (doubledWeight_exponents p) rfl

/-- The elements `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` with the data of pure elements form a basis of
`B(m, k, S)`. -/
theorem exists_basis_monomialElement (m k : ℕ) (S : Finset ℕ) :
    ∃ b : Module.Basis {q : IdemState m k × IdemState m k × (Finset.Icc 1 m →₀ ℕ) × Finset ℕ //
        IsPure S q.1 q.2.1 q.2.2.1 q.2.2.2} (ZMod 2) (ExteriorExtension m k S),
      ∀ q, b q = monomialElement q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 := by
  let f : ExteriorExtension m k S →ₗ[ZMod 2] (PureElement m k S →₀ ZMod 2) :=
    AddMonoidHom.toZModLinearMap 2 (extendedHom m k S).toAddMonoidHom
  let E := LinearEquiv.ofBijective f (extendedHom_bijective m k S)
  refine ⟨(Module.Basis.ofRepr E).reindex (pureEquiv m k S).symm, fun q => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.coe_ofRepr,
    LinearEquiv.symm_apply_eq]
  refine Eq.symm ((extendedHom_monomialElement _ _ _ q.2.2.2).trans ?_)
  exact dif_pos q.2

/-! ### The rules of `B(m, k, S)` -/

/-- An element `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` whose data are not those of a pure element is zero. -/
theorem monomialElement_eq_zero {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ} {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) (h : ¬ IsPure S x y e T) :
    (monomialElement x y e T : ExteriorExtension m k S) = 0 :=
  (extendedHom_bijective m k S).1 (by
    rw [extendedHom_monomialElement x y e hT, map_zero]
    exact dif_neg h)

/-- The product of two monomials at consecutive pairs of states. -/
theorem monomialElement_mul (x y z : IdemState m k) (e f : Finset.Icc 1 m →₀ ℕ) {T T' : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    (monomialElement x y e T * monomialElement y z f T' : ExteriorExtension m k S) =
      if Disjoint T T' then monomialElement x z (e + f + productExponent x y z) (T ∪ T') else 0 :=
  (extendedHom_bijective m k S).1 (by
    rw [map_mul, extendedHom_monomialElement x y e hT, extendedHom_monomialElement y z f hT',
      pureElement_mul_pureElement x y z e f hT hT', apply_ite (extendedHom m k S), map_zero,
      extendedHom_monomialElement x z _ (Finset.union_subset hT hT')])

/-- Monomials at pairs of states that do not meet have product zero. -/
theorem monomialElement_mul_of_ne {x y y' z : IdemState m k} (h : y ≠ y')
    (e f : Finset.Icc 1 m →₀ ℕ) {T T' : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m)
    (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    (monomialElement x y e T * monomialElement y' z f T' : ExteriorExtension m k S) = 0 :=
  (extendedHom_bijective m k S).1 (by
    rw [map_mul, extendedHom_monomialElement x y e hT, extendedHom_monomialElement y' z f hT',
      pureElement_mul_pureElement_of_ne h e f hT hT', map_zero])

/-- The differential of a monomial. -/
theorem differential_monomialElement (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    exteriorDifferential m k S (monomialElement x y e T) =
      ∑ j ∈ Finset.univ.filter fun j : Finset.Icc 1 m => (j : ℕ) ∈ T,
        monomialElement x y (e + Finsupp.single j 1) (T.erase j) :=
  (extendedHom_bijective m k S).1 (by
    rw [extendedHom_differential, extendedHom_monomialElement x y e hT,
      differential_pureElement x y e hT, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (extendedHom_monomialElement x y _ ((Finset.erase_subset _ _).trans hT)).symm)

end ComparisonTheorems.SliceAlgebra
