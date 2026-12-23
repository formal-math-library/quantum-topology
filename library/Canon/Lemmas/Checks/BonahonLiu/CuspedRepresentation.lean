/-
The central elements in the representations of the polynomial core.
-/
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.QuantumTeichmuller.HyperbolicShadow

/-!
# Cusped representations of the polynomial core

Bonahon and Liu (page 35) single out the representations `ρ` of the polynomial core with
`ρ H = ρ P = 1` for the central elements `H` of the surface and `P` of its punctures.  On the page
these are elements of the polynomial core itself, the same in the algebra of every triangulation
(Lemma 24).  `FareySet.CoreRepresentation.IsCusped` asks the two equations for every
triangulation.  Here the elements are shown to act in the same way for all triangulations, in
every representation of the polynomial core, irreducible or not and for every `q`; so the
condition for one triangulation is enough.

A generator of one triangulation is a fraction of another one, with a Laurent polynomial in the
generator of the exchanged edge as denominator.  Moving these denominators past the monomials of
the quantum torus one gets the value of every monomial.

## Main definitions and statements

* `Checks.BonahonLiu.IsValue`: the value of a fraction with such a denominator.
* `Checks.BonahonLiu.hom_surfaceElement_eq`, `hom_cuspElement_eq`: the central elements act in the
  same way for all triangulations.
* `Checks.BonahonLiu.isCusped_iff`: the condition of the page, for one triangulation.
-/

open FareySet FareySet.IdealTriangulation Skein Skein.QuantumTorus
  Skein.QuantumTorus.FractionField

namespace Checks.BonahonLiu

/-! ### Values with denominators in one generator -/

section Values

variable {R Λ : Type*} [CommRing R] [AddCommGroup Λ] {q : Rˣ} {ω : Λ →+ Λ →+ ℤ}

/-- The Laurent polynomials in the basis vector `e w` of a quantum torus. -/
def laurent (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (w : Λ) : Subalgebra R (QuantumTorus R q ω) :=
  Algebra.adjoin R (Set.range fun m : ℤ => e q ω (m • w))

/-- The basis vectors of the multiples of `w` are Laurent polynomials in `e w`. -/
theorem e_mem_laurent (w : Λ) (m : ℤ) : e q ω (m • w) ∈ laurent q ω w :=
  Algebra.subset_adjoin ⟨m, rfl⟩

/-- The Laurent polynomials in one basis vector commute. -/
theorem commute_of_mem_laurent {w : Λ} {x y : QuantumTorus R q ω}
    (hx : x ∈ laurent q ω w) (hy : y ∈ laurent q ω w) : Commute x y := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_
  rintro _ ⟨m, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm
  rintro _ ⟨m', rfl⟩
  have h : ω (m • w) (m' • w) = ω (m' • w) (m • w) := by
    simp only [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
    ring
  change _ * _ = _ * _
  rw [e_mul_e, e_mul_e, add_comm, h]

/-- A basis vector can be moved past a Laurent polynomial. -/
theorem exists_e_mul_eq {w : Λ} (c : Λ) {x : QuantumTorus R q ω} (hx : x ∈ laurent q ω w) :
    ∃ y ∈ laurent q ω w, e q ω c * x = y * e q ω c := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    refine ⟨((q ^ (ω c (m • w) - ω (m • w) c) : Rˣ) : R) • e q ω (m • w),
      Subalgebra.smul_mem _ (e_mem_laurent w m) _, ?_⟩
    rw [smul_mul_assoc, e_mul_e, e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel,
      add_comm]
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, (Algebra.commutes r _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, add_mul, ex, ey]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', by rw [← mul_assoc, ex, mul_assoc, ey, mul_assoc]⟩

variable [IsDomain R] [UniqueSums Λ] {V : Type*} [AddCommGroup V] [Module R V]

/-- The pair `z` of a fraction and an endomorphism is a *value* of the representation `ρ`, with a
denominator in the basis vector `e w`: after multiplication by a Laurent polynomial in `e w` with
invertible image it is the image of an element of the algebra. -/
def IsValue (w : Λ) (ρ : QuantumTorus R q ω →ₐ[R] Module.End R V)
    (z : FractionField R q ω × Module.End R V) : Prop :=
  ∃ d ∈ laurent q ω w, ∃ n ∈ laurent q ω w, ∃ c : Λ, IsUnit (ρ d) ∧
    (toFractionField q ω).prod ρ d * z = (toFractionField q ω).prod ρ (n * e q ω c)

variable {w : Λ} {ρ : QuantumTorus R q ω →ₐ[R] Module.End R V}

/-- Products of values are values. -/
theorem IsValue.mul {z z' : FractionField R q ω × Module.End R V} (hz : IsValue w ρ z)
    (hz' : IsValue w ρ z') : IsValue w ρ (z * z') := by
  obtain ⟨d₁, hd₁, n₁, hn₁, c₁, hu₁, h₁⟩ := hz
  obtain ⟨d₂, hd₂, n₂, hn₂, c₂, hu₂, h₂⟩ := hz'
  obtain ⟨d, hd, ed⟩ := exists_e_mul_eq c₁ hd₂
  obtain ⟨n, hn, en⟩ := exists_e_mul_eq c₁ hn₂
  have hu : IsUnit (ρ d) := by
    have h := congrArg ρ ed
    rw [map_mul, map_mul] at h
    refine (Units.isUnit_mul_units (ρ d) (Units.map (ρ : _ →* Module.End R V)
      (eUnit q ω c₁))).1 ?_
    change IsUnit (ρ d * ρ (e q ω c₁))
    rw [← h]
    exact ((eUnit q ω c₁).isUnit.map ρ).mul hu₂
  set φ := (toFractionField q ω).prod ρ
  refine ⟨d * d₁, mul_mem hd hd₁, n₁ * ((q ^ ω c₁ c₂ : Rˣ) : R) • n,
    mul_mem hn₁ (Subalgebra.smul_mem _ hn _), c₁ + c₂, ?_, ?_⟩
  · rw [map_mul]
    exact hu.mul hu₁
  · calc φ (d * d₁) * (z * z') = φ d * (φ d₁ * z) * z' := by rw [map_mul]; noncomm_ring
      _ = φ (d * n₁ * e q ω c₁) * z' := by rw [h₁, ← map_mul, mul_assoc]
      _ = φ (n₁ * e q ω c₁) * (φ d₂ * z') := by
        rw [(commute_of_mem_laurent hd hn₁).eq, mul_assoc, ← ed, ← mul_assoc, map_mul, mul_assoc]
      _ = φ (n₁ * (e q ω c₁ * n₂) * e q ω c₂) := by rw [h₂, ← map_mul]; simp only [mul_assoc]
      _ = φ (n₁ * ((q ^ ω c₁ c₂ : Rˣ) : R) • n * e q ω (c₁ + c₂)) := by
        rw [en, mul_assoc, mul_assoc n, e_mul_e]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- Multiples of values are values. -/
theorem IsValue.smul {z : FractionField R q ω × Module.End R V} (hz : IsValue w ρ z) (r : R) :
    IsValue w ρ (r • z) := by
  obtain ⟨d, hd, n, hn, c, hu, h⟩ := hz
  refine ⟨d, hd, r • n, Subalgebra.smul_mem _ hn r, c, hu, ?_⟩
  rw [mul_smul_comm, h, ← map_smul, smul_mul_assoc]

/-- An element of the algebra has its image as its only value. -/
theorem IsValue.eq {a : QuantumTorus R q ω} {M : Module.End R V}
    (h : IsValue w ρ (toFractionField q ω a, M)) : M = ρ a := by
  obtain ⟨d, -, n, -, c, hu, h⟩ := h
  have h1 : toFractionField q ω (d * a) = toFractionField q ω (n * e q ω c) := by
    rw [map_mul]
    exact congrArg Prod.fst h
  have h2 : ρ d * M = ρ (n * e q ω c) := congrArg Prod.snd h
  rw [← toFractionField_injective h1, map_mul] at h2
  exact hu.mul_left_cancel h2

end Values

/-! ### Values along a diagonal exchange -/

section Flip

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]

variable {T T' : FareySet.IdealTriangulation G p cusp ι}

/-- Two representations `ρ` and `ρ'` of the algebras of `T` and `T'` correspond to each other under
the coordinate change `θ`: the condition on the page, on the generators of `T'`. -/
def Corresponds
    (θ : FractionField R κ T'.edgeFormInner ≃ₐ[R] FractionField R κ T.edgeFormInner)
    (ρ : QuantumTorus R κ T.edgeFormInner →ₐ[R] Module.End R V)
    (ρ' : QuantumTorus R κ T'.edgeFormInner →ₐ[R] Module.End R V) : Prop :=
  ∀ (i : ι) (hi : T'.IsInnerEdge i), ∃ P Q : QuantumTorus R κ T.edgeFormInner, Q ≠ 0 ∧
    IsUnit (ρ Q) ∧ θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' i hi)) =
      toFractionField κ T.edgeFormInner P * (toFractionField κ T.edgeFormInner Q)⁻¹ ∧
    ρ' (InnerChekhovFock.gen κ T' i hi) = ρ P * Ring.inverse (ρ Q)

variable {θ : FractionField R κ T'.edgeFormInner ≃ₐ[R] FractionField R κ T.edgeFormInner}
  {ρ : QuantumTorus R κ T.edgeFormInner →ₐ[R] Module.End R V}
  {ρ' : QuantumTorus R κ T'.edgeFormInner →ₐ[R] Module.End R V}

/-- A fraction that represents the image of a generator gives the value of the generator. -/
theorem Corresponds.mul_eq (h : Corresponds θ ρ ρ') {i : ι} (hi : T'.IsInnerEdge i)
    {A B : QuantumTorus R κ T.edgeFormInner}
    (hAB : toFractionField κ T.edgeFormInner B *
      θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' i hi)) =
        toFractionField κ T.edgeFormInner A) :
    (toFractionField κ T.edgeFormInner).prod ρ B *
        (θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' i hi)),
          ρ' (InnerChekhovFock.gen κ T' i hi)) =
      (toFractionField κ T.edgeFormInner).prod ρ A := by
  obtain ⟨P, Q, hQ, hu, hP, hv⟩ := h i hi
  have hQ0 : toFractionField κ T.edgeFormInner Q ≠ 0 := toFractionField_ne_zero hQ
  have h1 : toFractionField κ T.edgeFormInner (B * P) =
      toFractionField κ T.edgeFormInner (A * Q) := by
    rw [map_mul, map_mul, ← hAB, hP, mul_assoc, mul_assoc, inv_mul_cancel₀ hQ0, mul_one]
  refine Prod.ext hAB ?_
  change ρ B * ρ' _ = ρ A
  rw [hv, ← mul_assoc, ← map_mul, toFractionField_injective h1, map_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

/-- In a division ring a non-zero left fraction times its denominator is its numerator. -/
theorem mul_eq_of_eq_inv_mul {K : Type*} [DivisionRing K] {a b y : K} (h : y = b⁻¹ * a)
    (hy : y ≠ 0) : b * y = a := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hy (by rw [h, inv_zero, zero_mul])
  rw [h, mul_inv_cancel_left₀ hb]

/-- Along the exchange of the edge `i` the values of the generators have denominators in the
generator of `i`. -/
theorem Corresponds.isValue_gen {i h : ι} (hρ : Corresponds θ ρ ρ') (hf : T.IsFlip T' i)
    {Θ : ∀ T T' : FareySet.IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) (hθ : θ = Θ T T') (hi : T.IsInnerEdge i)
    (hh : T'.IsInnerEdge h) :
    IsValue (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1) ρ
      (θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' h hh)),
        ρ' (InnerChekhovFock.gen κ T' h hh)) := by
  have := T.isFareyAction
  have hi' : T'.IsInnerEdge i := (hf.isInnerEdge_iff i).1 hi
  have hhT : T.IsInnerEdge h := (hf.isInnerEdge_iff h).2 hh
  set w : {i : ι // T.IsInnerEdge i} → ℤ := Pi.single ⟨i, hi⟩ 1 with hw
  set v : {i : ι // T.IsInnerEdge i} → ℤ := Pi.single ⟨h, hhT⟩ 1 with hv
  have hω : T.edgeFormInner w w = 0 := T.edgeForm_self _
  have hinv : (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner w))⁻¹ =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (-w)) := by
    rw [inv_toFractionField_e, hω, zpow_zero, Units.val_one, one_smul]
  obtain ⟨h1, h2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  -- the factors of the coordinate change, as Laurent polynomials
  let D : ℤ → ℕ → QuantumTorus R κ T.edgeFormInner := fun m s =>
    ((List.range s).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • e κ T.edgeFormInner (m • w)).prod
  have hD : ∀ m s, D m s ∈ laurent κ T.edgeFormInner w := fun m s =>
    Subalgebra.list_prod_mem _ fun x hx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact add_mem (one_mem _) (Subalgebra.smul_mem _ (e_mem_laurent w m) _)
  have hDmap : ∀ m s, toFractionField κ T.edgeFormInner (D m s) =
      ((List.range s).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) •
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (m • w))).prod := fun m s => by
    simp only [D, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply, map_add, map_one, map_smul]
  have hw1 : e κ T.edgeFormInner ((1 : ℤ) • w) = e κ T.edgeFormInner w := by rw [one_smul]
  have hwn : e κ T.edgeFormInner ((-1 : ℤ) • w) = e κ T.edgeFormInner (-w) := by rw [neg_one_smul]
  by_cases hne : h = i
  · subst hne
    refine ⟨e κ T.edgeFormInner ((1 : ℤ) • w), e_mem_laurent w 1, 1, one_mem _, 0, ?_, ?_⟩
    · exact (eUnit κ T.edgeFormInner ((1 : ℤ) • w)).isUnit.map ρ
    · rw [e_zero, mul_one, hw1]
      refine hρ.mul_eq hh ?_
      rw [map_one, hθ]
      refine (congrArg (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner w) * ·) h1).trans ?_
      exact mul_inv_cancel₀ (toFractionField_ne_zero (e_ne_zero _))
  · obtain ⟨c1, c2, c3, c4⟩ := h2 h hhT hh hne
    rcases lt_trichotomy (T.adjacency h i) 0 with hs | hs | hs
    · have hm := hρ.mul_eq hh (B := D (-1) (-T.adjacency h i).toNat)
        (A := e κ T.edgeFormInner v) (by
          rw [hDmap, hθ, hwn, ← hinv]
          refine mul_eq_of_eq_inv_mul (c2 hs) fun h0 => ?_
          exact toFractionField_ne_zero (e_ne_zero _) ((Θ T T').injective (h0.trans
            (map_zero _).symm)))
      refine ⟨D (-1) (-T.adjacency h i).toNat, hD _ _, 1, one_mem _, v, ?_, by rw [one_mul, hm]⟩
      refine (Units.isUnit_mul_units _ (Units.map (ρ' : _ →* Module.End R V)
        (eUnit κ T'.edgeFormInner (Pi.single ⟨h, hh⟩ 1)))).1 ?_
      have hm2 := congrArg Prod.snd hm
      change ρ (D (-1) (-T.adjacency h i).toNat) *
        ρ' (e κ T'.edgeFormInner (Pi.single ⟨h, hh⟩ 1)) = ρ (e κ T.edgeFormInner v) at hm2
      change IsUnit (ρ (D (-1) (-T.adjacency h i).toNat) *
        ρ' (e κ T'.edgeFormInner (Pi.single ⟨h, hh⟩ 1)))
      rw [hm2]
      exact (eUnit κ T.edgeFormInner v).isUnit.map ρ
    · by_cases hc : T.cornerCount i h = 0
      · refine ⟨1, one_mem _, 1, one_mem _, v, by rw [map_one]; exact isUnit_one, ?_⟩
        refine hρ.mul_eq hh ?_
        rw [map_one, one_mul, one_mul, hθ]
        exact c3 hs hc
      · refine ⟨1, one_mem _, e κ T.edgeFormInner ((1 : ℤ) • w), e_mem_laurent w 1, v,
          by rw [map_one]; exact isUnit_one, ?_⟩
        refine hρ.mul_eq hh ?_
        rw [map_one, one_mul, hθ, hw1, map_mul]
        exact c4 hs hc
    · refine ⟨1, one_mem _, D 1 (T.adjacency h i).toNat, hD _ _, v,
        by rw [map_one]; exact isUnit_one, ?_⟩
      refine hρ.mul_eq hh ?_
      rw [map_one, one_mul, hθ, map_mul, hDmap, hw1]
      exact c1 hs

/-- Along a re-indexing the values of the generators are those of generators. -/
theorem Corresponds.isValue_gen_of_reindex {α : Equiv.Perm ι} {h : ι}
    (hρ : Corresponds θ ρ ρ') (hT : T' = T.reindex α)
    {Θ : ∀ T T' : FareySet.IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) (hθ : θ = Θ T T') (hh : T'.IsInnerEdge h) :
    IsValue 0 ρ (θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' h hh)),
      ρ' (InnerChekhovFock.gen κ T' h hh)) := by
  subst hT
  have hα : T.IsInnerEdge (α h) := (isInnerEdge_reindex_iff T α h).1 hh
  refine ⟨1, one_mem _, 1, one_mem _, Pi.single ⟨α h, hα⟩ 1, by rw [map_one]; exact isUnit_one, ?_⟩
  refine hρ.mul_eq hh ?_
  rw [map_one, one_mul, one_mul, hθ]
  exact hΘ.2.2.1 T α h hα hh

/-- When the generators of `T'` have values with denominators in one basis vector, a monomial with
non-negative exponents which the coordinate change carries to a monomial of `T` acts in the same
way for `T'` and for `T`. -/
theorem map_monomial_eq {w : {j : ι // T.IsInnerEdge j} → ℤ}
    (hgen : ∀ (h : ι) (hh : T'.IsInnerEdge h), IsValue w ρ
      (θ (toFractionField κ T'.edgeFormInner (InnerChekhovFock.gen κ T' h hh)),
        ρ' (InnerChekhovFock.gen κ T' h hh)))
    {a' : {j : ι // T'.IsInnerEdge j} → ℤ} (ha' : ∀ j, 0 ≤ a' j)
    {a : {j : ι // T.IsInnerEdge j} → ℤ}
    (he : θ (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner a')) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a)) :
    ρ' (e κ T'.edgeFormInner a') = ρ (e κ T.edgeFormInner a) := by
  let M : AddSubmonoid ({j : ι // T'.IsInnerEdge j} → ℤ) :=
    { carrier := {b | IsValue w ρ
        (θ (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner b)),
          ρ' (e κ T'.edgeFormInner b))}
      zero_mem' := ⟨1, one_mem _, 1, one_mem _, 0, by rw [map_one]; exact isUnit_one, by
        simp only [e_zero, map_one, mul_one]
        exact one_mul _⟩
      add_mem' := fun {b c} hb hc => by
        have h := (hb.mul hc).smul ((κ ^ (-T'.edgeFormInner b c) : Rˣ) : R)
        have e1 : ((κ ^ (-T'.edgeFormInner b c) : Rˣ) : R) •
            (e κ T'.edgeFormInner b * e κ T'.edgeFormInner c) = e κ T'.edgeFormInner (b + c) := by
          rw [e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
            Units.val_one, one_smul]
        rw [Prod.mk_mul_mk, ← map_mul, ← map_mul, ← map_mul, Prod.smul_mk, ← map_smul, ← map_smul,
          ← map_smul, e1] at h
        exact h }
  have hM : a' ∈ M := by
    classical
    have := Fintype.ofFinite {j : ι // T'.IsInnerEdge j}
    have e2 : a' = ∑ j, (a' j).toNat • (Pi.single j 1 : {j : ι // T'.IsInnerEdge j} → ℤ) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [ha' k]
      · intro j _ hj
        rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
      · simp
    rw [e2]
    refine sum_mem fun j _ => nsmul_mem ?_ _
    have h := hgen j.1 j.2
    exact h
  have h : IsValue w ρ (θ (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner a')),
    ρ' (e κ T'.edgeFormInner a')) := hM
  rw [he] at h
  exact h.eq

/-- Monomials with non-negative exponents which the coordinate changes carry to each other act in
the same way for all triangulations, in every representation of the polynomial core. -/
theorem hom_weight_eq (ρ : CoreRepresentation G p cusp ι κ V)
    (K : FareySet.IdealTriangulation G p cusp ι → ι → ℤ) (hpos : ∀ T h, 0 ≤ K T h)
    (hK0 : ∀ T h, ¬ T.IsInnerEdge h → K T h = 0)
    (hflip : ∀ (T T' : FareySet.IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      T.flipMap i (K T') = K T ∧ T.edgeForm (K T) (Pi.single i 1) = 0)
    (hre : ∀ (T : FareySet.IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      K (T.reindex α) h = K T (α h))
    (T₀ T : FareySet.IdealTriangulation G p cusp ι) :
    ρ.hom T (e κ T.edgeFormInner fun j => K T j.1) =
      ρ.hom T₀ (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
  have := T₀.isFareyAction
  obtain ⟨Θ, hΘ, hc⟩ := ρ.compatible
  have hcor : ∀ U U', Corresponds (Θ U U') (ρ.hom U) (ρ.hom U') := fun U U' i hi => hc U U' i hi
  have hreindex : ∀ (U U' : FareySet.IdealTriangulation G p cusp ι) (β : Equiv.Perm ι),
      U' = U.reindex β → ρ.hom U' (e κ U'.edgeFormInner fun j => K U' j.1) =
        ρ.hom U (e κ U.edgeFormInner fun j => K U j.1) := by
    intro U U' β hU
    refine map_monomial_eq (fun h hh => (hcor U U').isValue_gen_of_reindex hU hΘ rfl hh)
      (fun j => hpos U' j.1) ?_
    subst hU
    refine hΘ.map_monomial_of_reindex U β fun h => ?_
    rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), hre]
  have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T₀ U →
      ρ.hom U (e κ U.edgeFormInner fun j => K U j.1) =
        ρ.hom T₀ (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
    intro U hU
    induction hU with
    | refl => rfl
    | @tail U U' _ hstep ih =>
      obtain ⟨i, hf⟩ := hstep
      obtain ⟨h1, h2⟩ := hflip U U' i hf
      refine (map_monomial_eq (fun h hh => (hcor U U').isValue_gen hf hΘ rfl hf.isInnerEdge hh)
        (fun j => hpos U' j.1) (hΘ.map_monomial_of_flip hf ?_ ?_)).trans ih
      · rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), h1]
      · rw [innerExtend_comp_val _ (hK0 _), h2]
  obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T₀ T
  exact (hreindex (T.reindex α) T α⁻¹ (eq_reindex_inv_of_eq_reindex rfl)).trans (hgen _ hpath)

/-- The element `H` acts in the same way for all triangulations. -/
theorem hom_surfaceElement_eq (ρ : CoreRepresentation G p cusp ι κ V)
    (hall : ∀ (T : FareySet.IdealTriangulation G p cusp ι) i, T.IsInnerEdge i)
    (T₀ T : FareySet.IdealTriangulation G p cusp ι) :
    ρ.hom T (T.surfaceElement κ) = ρ.hom T₀ (T₀.surfaceElement κ) := by
  have := T₀.isFareyAction
  exact hom_weight_eq ρ (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun U h hh => absurd (hall U h) hh) (fun U U' i hf => ⟨hf.flipMap_one, hf.edgeForm_one⟩)
    (fun _ _ _ => rfl) T₀ T

/-- The element of a puncture acts in the same way for all triangulations. -/
theorem hom_cuspElement_eq (ρ : CoreRepresentation G p cusp ι κ V)
    (hall : ∀ (T : FareySet.IdealTriangulation G p cusp ι) i, T.IsInnerEdge i)
    (T₀ T : FareySet.IdealTriangulation G p cusp ι) (c : C) :
    ρ.hom T (T.cuspElement κ c) = ρ.hom T₀ (T₀.cuspElement κ c) := by
  classical
  have := T₀.isFareyAction
  have hK : ∀ (U : FareySet.IdealTriangulation G p cusp ι) (a b : C) (h : ι),
      U.label s(a, b) = some h → (U.cuspEndCount c h : ℤ) =
        (if a ∈ MulAction.orbit G c then 1 else 0) + (if b ∈ MulAction.orbit G c then 1 else 0) :=
    fun U a b h hab => by
      rw [U.cuspEndCount_eq c hab]
      push_cast
      rfl
  refine hom_weight_eq ρ (fun U h => U.cuspEndCount c h) (fun _ _ => Nat.cast_nonneg _)
    (fun U h hh => absurd (hall U h) hh)
    (fun U U' i hf => ⟨hf.flipMap_ends (hK U) (hK U'), hf.edgeForm_ends (hK U)⟩)
    (fun U α h => ?_) T₀ T
  obtain ⟨s, hs⟩ := U.exists_label_eq (α h)
  induction s using Sym2.ind with
  | _ a b => rw [hK _ a b h ((label_reindex_eq_some_iff U α _ h).2 hs), hK U a b (α h) hs]

end Flip

/-- **Agreement with the page.**  On a surface without boundary `H` and the elements of the
punctures are elements of the polynomial core: a representation is cusped as soon as they act as
the identity for one triangulation. -/
theorem isCusped_iff {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*}
    [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℂˣ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : CoreRepresentation G p cusp ι κ V)
    (T : FareySet.IdealTriangulation G p cusp ι) (hT : ∀ i, T.IsInnerEdge i) :
    ρ.IsCusped ↔ ρ.hom T (T.surfaceElement κ) = 1 ∧
      ∀ c : C, ρ.hom T (T.cuspElement κ c) = 1 := by
  have := T.isFareyAction
  have hall : ∀ (U : FareySet.IdealTriangulation G p cusp ι) i, U.IsInnerEdge i := fun U =>
    T.isInnerEdge_of_forall U hT
  refine ⟨fun h => ⟨(h T).2, (h T).1⟩, fun h U => ⟨fun c => ?_, ?_⟩⟩
  · rw [hom_cuspElement_eq ρ hall T U c, h.2 c]
  · rw [hom_surfaceElement_eq ρ hall T U, h.1]

end Checks.BonahonLiu
