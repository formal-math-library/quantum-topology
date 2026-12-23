import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.RingTheory.SkewFieldOfFractions
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AlgebraTower

/-!
# The quantum torus of a seed as the group ring of a Heisenberg group

Fock and Goncharov define the quantum torus of a lattice with a skew-symmetric form as the group
ring of its Heisenberg group. This ring is the quantum torus over `ℤ[q, q⁻¹]`, and the elements of
the Heisenberg group over the basis weights are the cluster coordinates.

## Main definitions and results

* `Checks.HeisenbergTorus.Heisenberg ω`: the Heisenberg group of the form `ω`.
* `Checks.HeisenbergTorus.groupRingEquiv`: its group ring is the quantum torus over `ℤ[q, q⁻¹]`.
* `Checks.HeisenbergTorus.exists_ringHom_xGen`: the cluster coordinates of an ideal triangulation
  are the elements of the Heisenberg group over the basis weights, in the skew field of fractions of
  its group ring.
* `Checks.HeisenbergTorus.e_eq_smul_prod_xGen`: the ordered monomials of the cluster coordinates.
-/

open scoped LaurentPolynomial

open LaurentPolynomial Skein

namespace Checks.HeisenbergTorus

variable {Λ : Type*} [AddCommGroup Λ]

/-- The *Heisenberg group* of an integer form `ω` on a lattice: the pairs `{v, n}` of a vector and
an integer. -/
@[ext]
structure Heisenberg (ω : Λ →+ Λ →+ ℤ) where
  /-- The vector. -/
  vec : Λ
  /-- The integer. -/
  height : ℤ

variable {ω : Λ →+ Λ →+ ℤ}

/-- The composition law is `{v, m} ∘ {w, n} = {v + w, m + n + ω v w}`. -/
instance : Group (Heisenberg ω) where
  mul x y := ⟨x.vec + y.vec, x.height + y.height + ω x.vec y.vec⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.vec, -x.height + ω x.vec x.vec⟩
  mul_assoc x y z := Heisenberg.ext (add_assoc _ _ _) (by
    change x.height + y.height + ω x.vec y.vec + z.height + ω (x.vec + y.vec) z.vec =
      x.height + (y.height + z.height + ω y.vec z.vec) + ω x.vec (y.vec + z.vec)
    simp only [map_add, AddMonoidHom.add_apply]
    ring)
  one_mul x := Heisenberg.ext (zero_add _) (by
    change 0 + x.height + ω 0 x.vec = x.height
    simp)
  mul_one x := Heisenberg.ext (add_zero _) (by
    change x.height + 0 + ω x.vec 0 = x.height
    simp)
  inv_mul_cancel x := Heisenberg.ext (neg_add_cancel _) (by
    change -x.height + ω x.vec x.vec + x.height + ω (-x.vec) x.vec = 0
    simp)

/-- The powers of the unit `q = T 1` of `ℤ[T;T⁻¹]`. -/
theorem val_zpow_eq_T {q : ℤ[T;T⁻¹]ˣ} (hq : (q : ℤ[T;T⁻¹]) = T 1) (n : ℤ) :
    ((q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  have hinv : ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← T_add]; simp)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hq, ← T_add]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- The element `{v, n}` of the Heisenberg group as the element `q ^ n • e v` of the quantum
torus. -/
noncomputable def toTorus (q : ℤ[T;T⁻¹]ˣ) (ω : Λ →+ Λ →+ ℤ) :
    Heisenberg ω →* QuantumTorus ℤ[T;T⁻¹] q ω where
  toFun x := ((q ^ x.height : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • QuantumTorus.e q ω x.vec
  map_one' := by
    change ((q ^ (0 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • QuantumTorus.e q ω 0 = 1
    rw [QuantumTorus.e_zero, zpow_zero, Units.val_one, one_smul]
  map_mul' x y := by
    change ((q ^ (x.height + y.height + ω x.vec y.vec) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      QuantumTorus.e q ω (x.vec + y.vec) = _
    rw [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, zpow_add, zpow_add, Units.val_mul,
      Units.val_mul]

/-- The group ring of the Heisenberg group is the quantum torus over `ℤ[q, q⁻¹]`. -/
noncomputable def groupRingEquiv {q : ℤ[T;T⁻¹]ˣ} (hq : (q : ℤ[T;T⁻¹]) = T 1)
    (ω : Λ →+ Λ →+ ℤ) :
    MonoidAlgebra ℤ (Heisenberg ω) ≃ₐ[ℤ] QuantumTorus ℤ[T;T⁻¹] q ω :=
  AlgEquiv.ofBijective (MonoidAlgebra.lift ℤ _ _ (toTorus q ω)) (by
    let c : Module.Basis (ℤ × Λ) ℤ (QuantumTorus ℤ[T;T⁻¹] q ω) :=
      (AddMonoidAlgebra.basis ℤ ℤ).smulTower (QuantumTorus.basis q ω)
    let s : Heisenberg ω ≃ ℤ × Λ :=
      { toFun := fun x => (x.height, x.vec)
        invFun := fun y => ⟨y.2, y.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h : (MonoidAlgebra.lift ℤ _ _ (toTorus q ω)).toLinearMap =
        ((MonoidAlgebra.basis (Heisenberg ω) ℤ).equiv c s).toLinearMap := by
      refine (MonoidAlgebra.basis (Heisenberg ω) ℤ).ext fun x => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.smulTower_apply,
        MonoidAlgebra.basis_apply]
      change MonoidAlgebra.lift ℤ _ _ (toTorus q ω) (MonoidAlgebra.single x 1) =
        (T x.height : ℤ[T;T⁻¹]) • QuantumTorus.basis q ω x.vec
      rw [MonoidAlgebra.lift_single, one_smul, QuantumTorus.basis_apply, ← val_zpow_eq_T hq]
      rfl
    have h' : ⇑(MonoidAlgebra.lift ℤ _ _ (toTorus q ω)) =
        ⇑((MonoidAlgebra.basis (Heisenberg ω) ℤ).equiv c s) := congrArg DFunLike.coe h
    exact h' ▸ ((MonoidAlgebra.basis (Heisenberg ω) ℤ).equiv c s).bijective)

/-- The value of the isomorphism on the element `{v, n}` of the Heisenberg group. -/
theorem groupRingEquiv_single {q : ℤ[T;T⁻¹]ˣ} (hq : (q : ℤ[T;T⁻¹]) = T 1) (v : Λ) (n : ℤ) :
    groupRingEquiv hq ω (MonoidAlgebra.single ⟨v, n⟩ 1) =
      (T n : ℤ[T;T⁻¹]) • QuantumTorus.e q ω v := by
  change MonoidAlgebra.lift ℤ _ _ (toTorus q ω) (MonoidAlgebra.single ⟨v, n⟩ 1) = _
  rw [MonoidAlgebra.lift_single, one_smul, ← val_zpow_eq_T hq]
  rfl

/-- An ordered product of powers of generators of the skew field of fractions of a quantum torus is
a power of `q` times one generator. -/
theorem prod_ofFn_zpow {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} [UniqueSums Λ] {n : ℕ}
    (v : Fin n → Λ) (hv : ∀ i, ω (v i) (v i) = 0) (a : Fin n → ℤ) :
    (List.ofFn fun i => QuantumTorus.toFractionField q ω (QuantumTorus.e q ω (v i)) ^ a i).prod =
      ((q ^ ∑ i, ∑ j ∈ Finset.Ioi i, a i * a j * ω (v i) (v j) : Rˣ) : R) •
        QuantumTorus.toFractionField q ω (QuantumTorus.e q ω (∑ i, a i • v i)) := by
  induction n with
  | zero => simp [QuantumTorus.e_zero]
  | succ n ih =>
    have h0 : ∑ j ∈ Finset.Ioi (0 : Fin (n + 1)), a 0 * a j * ω (v 0) (v j) =
        ω (a 0 • v 0) (∑ j : Fin n, a j.succ • v j.succ) := by
      rw [Fin.sum_Ioi_zero, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [List.ofFn_succ, List.prod_cons, ih _ (fun i => hv i.succ),
      QuantumTorus.FractionField.toFractionField_e_zpow _ (hv 0), mul_smul_comm,
      QuantumTorus.FractionField.toFractionField_e_mul, smul_smul, ← Units.val_mul, ← zpow_add,
      Fin.sum_univ_succ (fun i => a i • v i), Fin.sum_univ_succ (n := n), h0]
    simp only [Fin.sum_Ioi_succ]
    rw [add_comm]

section Triangulation

open FareySet IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The skew field in which the cluster coordinates of an ideal triangulation `Δ` lie is a skew
field of fractions of the group ring of the Heisenberg group of the exchange form. The central
element `{0, 1}` is the parameter `q`, and the cluster coordinate of an inner edge `i` is the
element `{v, 0}` for the weight `v` that is `1` on `i` and `0` on the other inner edges. -/
theorem exists_ringHom_xGen (Δ : IdealTriangulation G p cusp ι) {q : ℤ[T;T⁻¹]ˣ}
    (hq : (q : ℤ[T;T⁻¹]) = T 1) :
    ∃ φ : MonoidAlgebra ℤ (Heisenberg Δ.exchangeForm) →+*
        QuantumTorus.FractionField ℤ[T;T⁻¹] q Δ.exchangeForm,
      IsSkewFieldOfFractions φ ∧
      φ (MonoidAlgebra.single ⟨0, 1⟩ 1) = algebraMap ℤ[T;T⁻¹] _ (T 1) ∧
      ∀ (i : ι) (hi : Δ.IsInnerEdge i),
        φ (MonoidAlgebra.single ⟨Pi.single ⟨i, hi⟩ 1, 0⟩ 1) = Δ.xGen q i := by
  let θ := groupRingEquiv hq Δ.exchangeForm
  refine ⟨(QuantumTorus.toFractionField q Δ.exchangeForm).toRingHom.comp θ.toRingEquiv.toRingHom,
    ⟨QuantumTorus.toFractionField_injective.comp θ.injective, fun x => ?_⟩, ?_, fun i hi => ?_⟩
  · obtain ⟨P, Q, hQ, h⟩ := QuantumTorus.FractionField.exists_eq_mul_inv x
    refine ⟨θ.symm P, θ.symm Q, fun h0 => hQ ?_, ?_⟩
    · exact (map_eq_zero_iff _ θ.symm.injective).1 h0
    · change x = QuantumTorus.toFractionField q Δ.exchangeForm (θ (θ.symm P)) *
        (QuantumTorus.toFractionField q Δ.exchangeForm (θ (θ.symm Q)))⁻¹
      rw [θ.apply_symm_apply, θ.apply_symm_apply, h]
  · change QuantumTorus.toFractionField q Δ.exchangeForm (θ (MonoidAlgebra.single ⟨0, 1⟩ 1)) = _
    rw [groupRingEquiv_single, QuantumTorus.e_zero, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
  · change QuantumTorus.toFractionField q Δ.exchangeForm (θ (MonoidAlgebra.single ⟨_, 0⟩ 1)) = _
    rw [groupRingEquiv_single, T_zero, one_smul, xGen_of_isInnerEdge]

/-- The ordered monomials of the cluster coordinates. For an order `f 0, f 1, …` of the inner edges
the generator of the weight `a` is the ordered product of the powers `X i ^ a i`, divided by `q` to
the sum of `a i * a j * ε i j` over the pairs `i` before `j`. -/
theorem e_eq_smul_prod_xGen {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
    (Δ : IdealTriangulation G p cusp ι) {n : ℕ} (f : Fin n ≃ {i : ι // Δ.IsInnerEdge i})
    (a : {i : ι // Δ.IsInnerEdge i} → ℤ) :
    QuantumTorus.toFractionField q Δ.exchangeForm (QuantumTorus.e q _ a) =
      ((q ^ (-∑ i, ∑ j ∈ Finset.Ioi i, a (f i) * a (f j) * Δ.exchangeMatrix (f i) (f j)) :
        Rˣ) : R) • (List.ofFn fun i => Δ.xGen q (f i : ι) ^ a (f i)).prod := by
  have hsum : ∑ i, a (f i) • (Pi.single (f i) 1 : {i : ι // Δ.IsInnerEdge i} → ℤ) = a := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single (f.symm j)]
    · simp
    · intro i _ hij
      have hj : j ≠ f i := fun h => hij (by rw [h, f.symm_apply_apply])
      simp [hj]
    · simp
  have hform (i j : Fin n) : Δ.exchangeForm (Pi.single (f i) 1) (Pi.single (f j) 1) =
      Δ.exchangeMatrix (f i) (f j) :=
    Δ.exchangeForm_single_single (f i).2 (f j).2
  have h := prod_ofFn_zpow (q := q) (ω := Δ.exchangeForm) (fun i => Pi.single (f i) 1)
    (fun i => Δ.exchangeForm_self _) fun i => a (f i)
  simp only [hsum, hform] at h
  have hX : (List.ofFn fun i => Δ.xGen q (f i : ι) ^ a (f i)) = List.ofFn fun i =>
      QuantumTorus.toFractionField q Δ.exchangeForm
        (QuantumTorus.e q Δ.exchangeForm (Pi.single (f i) 1)) ^ a (f i) :=
    congrArg List.ofFn (funext fun i => by rw [xGen_of_isInnerEdge Δ q (f i).2])
  rw [hX, h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

end Triangulation

end Checks.HeisenbergTorus
