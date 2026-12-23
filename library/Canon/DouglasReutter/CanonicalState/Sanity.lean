import Canon.DouglasReutter.CanonicalState
import Canon.DouglasReutter.TenJAction
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.RootBichar
import Canon.Lemmas.CraneYetter.SphereCofaces
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.SimplexBoundary
import Canon.Lemmas.DouglasReutter.StateSumIndependence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the canonical associated state and its 10j action

* In every prefusion 2-category the copairing sends `1` to `∑ᵢ eᵢ ⊗ eⁱ` for every basis and its
  dual family, satisfies both zigzag identities and is the only map that satisfies the first.
* The canonical associated state is the tensor product of the copairings, the sum over the
  complete states of their basis vectors tensored with the dual ones.
* A linear map that agrees with the 10j action on pure tensors sends the canonical associated
  state to the scalar `Z(Γ)`; this scalar is independent of the bases and is the one in the
  state sum.
* On the boundary of the 5-simplex in the 2-category of words, for the state of the lines of one
  degree the contraction of the canonical associated state with all pairings is `1` and `Z(Γ)`
  is `1`; `Z(Γ)` vanishes for a function on the triangles that is no cocycle.
-/

namespace DouglasReutter.CanonicalStateSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords
open scoped TensorProduct

universe w' w v u u₁

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}
  (Γ : State M T.complex.toPreAbstractSimplicialComplex)
  (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)

/-- The copairing sends `1` to `∑ᵢ eᵢ ⊗ eⁱ` for every basis and its dual family. -/
theorem copairing_one {ι : Type*} [Fintype ι] (e : Module.Basis ι k (Γ.AssocSpace true κ)) :
    Γ.copairing h S κ 1 = ∑ i, e i ⊗ₜ[k] Γ.dualFamily h S κ e i := by
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  have := Γ.isPerfPair_pairing h S κ
  have key : coevaluation k (Γ.AssocSpace true κ) 1 = ∑ i, e i ⊗ₜ[k] e.coord i := by
    apply (TensorProduct.comm k _ _).injective
    apply (dualTensorHomEquiv k (Γ.AssocSpace true κ) (Γ.AssocSpace true κ)).injective
    refine LinearMap.ext fun v => ?_
    simp [coevaluation_apply_one, dualTensorHomEquiv, Module.Basis.sum_repr]
    simpa using (Module.Basis.ofVectorSpace k (Γ.AssocSpace true κ)).sum_repr v
  simp only [State.copairing, LinearMap.comp_apply, key, map_sum, LinearMap.lTensor_tmul]
  rfl

/-- The first zigzag identity: contracting `∪_{Γ,κ}(1)` with a vector of `V⁺` gives it back. -/
theorem copairing_zigzag_pos (x : Γ.AssocSpace true κ) :
    TensorProduct.rid k _ (((Γ.pairing h S κ).flip x).lTensor _ (Γ.copairing h S κ 1)) = x := by
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  rw [copairing_one h S Γ κ (Γ.posBasis h κ)]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.rid_tmul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((Γ.posBasis h κ).sum_repr x)
  congr 1
  have := Γ.isPerfPair_pairing h S κ
  exact LinearMap.congr_fun
    ((Γ.pairing h S κ).apply_symm_toPerfPair_self ((Γ.posBasis h κ).coord i)) x

/-- The second zigzag identity: contracting `∪_{Γ,κ}(1)` with a vector of `V⁻` gives it back. -/
theorem copairing_zigzag_neg (y : Γ.AssocSpace false κ) :
    TensorProduct.lid k _ ((Γ.pairing h S κ y).rTensor _ (Γ.copairing h S κ 1)) = y := by
  have := Γ.isPerfPair_pairing h S κ
  apply (Γ.pairing h S κ).toPerfPair.injective
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.toPerfPair_apply]
  conv_rhs => rw [← copairing_zigzag_pos h S Γ κ x]
  induction Γ.copairing h S κ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp [ha, hb]

/-- The first zigzag identity alone determines the copairing. -/
theorem copairing_unique (c : k →ₗ[k] Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ)
    (hc : ∀ x, TensorProduct.rid k _ (((Γ.pairing h S κ).flip x).lTensor _ (c 1)) = x) :
    c = Γ.copairing h S κ := by
  have := Γ.isPerfPair_pairing h S κ
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  apply LinearMap.ext_ring
  apply (TensorProduct.congr (LinearEquiv.refl k (Γ.AssocSpace true κ))
    (Γ.pairing h S κ).toPerfPair).injective
  apply (TensorProduct.comm k _ _).injective
  apply (dualTensorHomEquiv k (Γ.AssocSpace true κ) (Γ.AssocSpace true κ)).injective
  have key : ∀ (t : Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) x,
      dualTensorHomEquiv k (Γ.AssocSpace true κ) (Γ.AssocSpace true κ)
          (TensorProduct.comm k _ _ (TensorProduct.congr (LinearEquiv.refl k _)
            (Γ.pairing h S κ).toPerfPair t)) x =
        TensorProduct.rid k _ (((Γ.pairing h S κ).flip x).lTensor _ t) := fun t x => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [dualTensorHomEquiv]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  exact LinearMap.ext fun x => by rw [key, key, hc, copairing_zigzag_pos]

/-- The global copairing is the tensor product of the copairings: on a scalar `r`, for any
vectors that satisfy the first zigzag identity it gives `r` times their tensor product. -/
theorem totalCopairing_apply (r : k)
    (t : ∀ κ, Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ)
    (ht : ∀ κ x, TensorProduct.rid k _ (((Γ.pairing h S κ).flip x).lTensor _ (t κ)) = x) :
    Γ.totalCopairing h S r = r • PiTensorProduct.tprod k t := by
  have e : t = fun κ => Γ.copairing h S κ 1 := funext fun κ => by
    have := copairing_unique h S Γ κ (LinearMap.toSpanSingleton k _ (t κ)) fun x => by
      rw [LinearMap.toSpanSingleton_apply_one]
      exact ht κ x
    rw [← this, LinearMap.toSpanSingleton_apply_one]
  rw [e]
  rfl

/-- The canonical associated state is the tensor product over all tetrahedra of the vectors that
satisfy the first zigzag identity with the pairings. -/
theorem canonicalState_eq (t : ∀ κ, Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ)
    (ht : ∀ κ x, TensorProduct.rid k _ (((Γ.pairing h S κ).flip x).lTensor _ (t κ)) = x) :
    Γ.canonicalState h S = PiTensorProduct.tprod k t :=
  (totalCopairing_apply h S Γ 1 t ht).trans (one_smul k _)

/-- The canonical associated state is the tensor product of the copairings. -/
theorem canonicalState_eq_tprod_copairing :
    Γ.canonicalState h S = PiTensorProduct.tprod k fun κ => Γ.copairing h S κ 1 :=
  canonicalState_eq h S Γ _ fun κ x => copairing_zigzag_pos h S Γ κ x

open scoped Classical in
/-- The canonical associated state is the sum over the complete states, the choices of a basis
vector at every tetrahedron, of the chosen vectors tensored with their duals. -/
theorem canonicalState_eq_sum
    [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    {ι : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*} [∀ κ, Fintype (ι κ)]
    (e : ∀ κ, Module.Basis (ι κ) k (Γ.AssocSpace true κ)) :
    Γ.canonicalState h S = ∑ c : ∀ κ, ι κ,
      PiTensorProduct.tprod k fun κ => e κ (c κ) ⊗ₜ[k] Γ.dualFamily h S κ (e κ) (c κ) := by
  rw [canonicalState_eq_tprod_copairing, funext fun κ => copairing_one h S Γ κ (e κ),
    MultilinearMap.map_sum]

/-- A linear map on the tensor product of all `V⁺ ⊗ V⁻` that agrees with the 10j action on pure
tensors sends the canonical associated state to `Z(Γ)`. -/
theorem apply_canonicalState (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (L : (PiTensorProduct k fun κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ) →ₗ[k] k)
    (hL : ∀ x y, L (PiTensorProduct.tprod k fun κ => x κ ⊗ₜ[k] y κ) =
      Γ.tenJProduct h S oT x y) :
    L (Γ.canonicalState h S) = Γ.canonicalValue h S oT hT := by
  classical
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  simp only [State.canonicalState, State.totalCopairing, LinearMap.toSpanSingleton_apply,
    one_smul]
  rw [funext fun κ => copairing_one h S Γ κ (Γ.posBasis h κ), MultilinearMap.map_sum, map_sum]
  simp only [hL]
  exact (finsum_eq_sum_of_fintype _).symm

/-- `Z(Γ)` can be formed with any bases and their dual families. -/
theorem canonicalValue_eq (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (e : ∀ κ, Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k
      (Γ.AssocSpace true κ))
    (e' : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (he : ∀ κ i j, Γ.pairing h S κ (e' κ i) (e κ j) = if i = j then 1 else 0) :
    Γ.canonicalValue h S oT hT = Γ.action h S oT (fun κ i => e κ i) e' := by
  rw [← Γ.action_eq_of_dual h S oT hT (fun κ => Γ.posBasis h κ) e
    (fun κ => Γ.dualFamily h S κ (Γ.posBasis h κ)) e'
    (fun κ => Γ.pairing_dualFamily h S κ _) he]
  unfold State.canonicalValue State.action State.tenJProduct
  rfl

/-- The summand of the state sum at a state is `Z(Γ)` times the weights. -/
theorem stateSum_eq [CharZero k] (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (ω : Skeleton M)
    (oT : T.Orientation 4) :
    stateSum h S hS hT ω oT =
      ∑ᶠ Γ : {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω},
        ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
          (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
            (h.simpleDim S ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩)⁻¹) *
          (∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle, h.dim S (Γ.1.hom t)) *
          Γ.1.canonicalValue h S oT hT :=
  rfl

end General

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] [IsAlgClosed k]
  (c : Bichar G k) (h : (semistrict c).IsPrefusion k)

/-- The complex of the boundary of the 5-simplex. -/
abbrev sphere :=
  (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex

/-- For the lines of one degree, the contraction of a copairing with its pairing is `1`, the
dimension of the associator state space. -/
theorem pairing_copairing_const (g : G) (κ : sphere.OrdTetrahedron) :
    TensorProduct.lift ((lineState c sphere fun _ => g).pairing h (pivotal c) κ).flip
      ((lineState c sphere fun _ => g).copairing h (pivotal c) κ 1) = 1 := by
  rw [copairing_one h (pivotal c) _ κ ((lineState c sphere fun _ => g).posBasis h κ), map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, State.pairing_dualFamily, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have := finrank_posSpace_lineState c (fun _ : sphere.OrdTriangle => g) κ
  rw [this, if_pos rfl, Nat.cast_one]

/-- For the lines of one degree, a linear map that contracts each tetrahedron with its pairing
sends the canonical associated state to `1`. -/
theorem contract_canonicalState_const (g : G)
    (L : (PiTensorProduct k fun κ : sphere.OrdTetrahedron =>
      (lineState c sphere fun _ => g).AssocSpace true κ ⊗[k]
        (lineState c sphere fun _ => g).AssocSpace false κ) →ₗ[k] k)
    (hL : ∀ t, L (PiTensorProduct.tprod k t) = ∏ᶠ κ,
      TensorProduct.lift ((lineState c sphere fun _ => g).pairing h (pivotal c) κ).flip (t κ)) :
    L ((lineState c sphere fun _ => g).canonicalState h (pivotal c)) = 1 := by
  simp only [State.canonicalState, State.totalCopairing, LinearMap.toSpanSingleton_apply,
    one_smul, hL, pairing_copairing_const, finprod_one]

/-- On the boundary of the 5-simplex `Z(Γ)` is `1` for the lines of one degree. -/
theorem canonicalValue_const (g : G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (hT : ∀ t : (TriangulationB.simplexBoundaryB 4).Simplex 3,
      Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    (lineState c sphere fun _ => g).canonicalValue h (pivotal c) oT hT = 1 := by
  simp only [State.canonicalValue, State.tenJProduct_eq_finprod_ite]
  refine (finsum_finprod_tenJ_lineState c h oT _ _ _
    fun κ => (lineState c sphere fun _ => g).pairing_dualFamily h (pivotal c) κ _).trans ?_
  refine (if_pos fun _ => rfl).trans ?_
  refine Eq.trans (finprod_congr fun ξ => ?_)
    (simplexBoundaryB.finprod_crossing c oT (g := fun _ => g) fun _ => rfl)
  by_cases hξ : ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
      (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1
  · exact (if_pos hξ).trans (if_pos hξ).symm
  · exact (if_neg hξ).trans (if_neg hξ).symm

open scoped Classical in
/-- `Z(Γ)` vanishes for the lines of a function that is no cocycle. -/
theorem canonicalValue_eq_zero (g : sphere.OrdTriangle → G)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (hT : ∀ t : (TriangulationB.simplexBoundaryB 4).Simplex 3,
      Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (hg : ¬∀ κ : sphere.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) :
    (lineState c sphere g).canonicalValue h (pivotal c) oT hT = 0 := by
  simp only [State.canonicalValue, State.tenJProduct_eq_finprod_ite]
  exact (finsum_finprod_tenJ_lineState c h oT _ _ _
    fun κ => (lineState c sphere g).pairing_dualFamily h (pivotal c) κ _).trans (if_neg hg)

/-- On the boundary of the 5-simplex exactly two 4-simplices lie on every tetrahedron, so `Z(Γ)`
is defined there. -/
theorem card_cofaces_sphere (t : (TriangulationB.simplexBoundaryB 4).Simplex 3) :
    Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2 :=
  (CraneYetter.natCard_cofaces_simplexBoundary t).le

end Words

section Example

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The complex 2-category of words graded by `ℤ/4` with the bicharacter of `i` is prefusion, and
the boundary of the 5-simplex with its orientation has at most two 4-simplices on every
tetrahedron: for the lines of degree `1` the contraction of a copairing is `1`, that of the
canonical associated state is `1`, and so is `Z(Γ)`; `Z(Γ)` is `0` for a function that is no
cocycle. -/
theorem values_zmod_four (κ : sphere.OrdTetrahedron) (g : sphere.OrdTriangle → ZMod 4)
    (hg : ¬∀ κ : sphere.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) :
    let c := rootBichar 4 Complex.I Complex.I_pow_four
    let Γ := lineState c sphere fun _ => 1
    let oT := TriangulationB.simplexBoundaryB.orientation 4
    TensorProduct.lift (Γ.pairing (isPrefusion c) (pivotal c) κ).flip
        (Γ.copairing (isPrefusion c) (pivotal c) κ 1) = 1 ∧
      (∀ L : (PiTensorProduct ℂ fun κ : sphere.OrdTetrahedron =>
          Γ.AssocSpace true κ ⊗[ℂ] Γ.AssocSpace false κ) →ₗ[ℂ] ℂ,
        (∀ t, L (PiTensorProduct.tprod ℂ t) = ∏ᶠ κ,
          TensorProduct.lift (Γ.pairing (isPrefusion c) (pivotal c) κ).flip (t κ)) →
        L (Γ.canonicalState (isPrefusion c) (pivotal c)) = 1) ∧
      Γ.canonicalValue (isPrefusion c) (pivotal c) oT card_cofaces_sphere = 1 ∧
      (lineState c sphere g).canonicalValue (isPrefusion c) (pivotal c) oT card_cofaces_sphere =
        0 :=
  ⟨pairing_copairing_const _ _ _ κ, fun L hL => contract_canonicalState_const _ _ _ L hL,
    canonicalValue_const _ _ _ _ _, canonicalValue_eq_zero _ _ g _ _ hg⟩

/-- Some function on the triangles is no cocycle. -/
theorem exists_not_cocycle : ∃ g : sphere.OrdTriangle → ZMod 4,
    ¬∀ κ : sphere.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2 := by
  refine ⟨fun t => if (t.1.1.val, t.1.2.1.val, t.1.2.2.val) = (0, 1, 2) then 1 else 0, fun H => ?_⟩
  have e := H (CraneYetter.simplexBoundaryB.tet 0 1 2 3 (by decide) (by decide) (by decide))
  revert e
  decide

end Example

end DouglasReutter.CanonicalStateSanity
