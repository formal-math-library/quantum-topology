import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.AlgebraicTopology.HQFT.Lattice.Theory
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Ring.PUnit
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.ProperAction.Basic

noncomputable section

open Set Topology Topology.CWComplex HQFT
open scoped Manifold

universe u v

namespace LatticeSanity

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

/-- The inverse of `⊕α Lα ≅ L` sends `a ∈ Lα` to its summand `α`. -/
theorem symm_apply_of_mem (h : IsGroupGradedAlgebra 𝒜) (α : π) (a : 𝒜 α) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent
        h.iSup_eq_top)).symm (a : L) = DirectSum.lof K π (fun β => 𝒜 β) α a :=
  (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of (A := 𝒜) α a).symm

/-- Characterisation: the projection `L → Lα` is the identity on `Lα`. -/
theorem proj_of_mem (h : IsGroupGradedAlgebra 𝒜) (α : π) (a : 𝒜 α) : h.proj α a = a :=
  (congrArg (DirectSum.component K π (fun β => 𝒜 β) α) (symm_apply_of_mem h α a)).trans
    (by rw [DirectSum.component.lof_self])

/-- Characterisation: the projection `L → Lα` vanishes on `Lβ` for `β ≠ α`. -/
theorem proj_of_mem_ne (h : IsGroupGradedAlgebra 𝒜) {α β : π} (hne : α ≠ β) (a : 𝒜 β) :
    h.proj α a = 0 :=
  calc h.proj α a = DirectSum.component K π (fun γ => 𝒜 γ) α
        (DirectSum.lof K π (fun γ => 𝒜 γ) β a) :=
        congrArg (DirectSum.component K π (fun γ => 𝒜 γ) α) (symm_apply_of_mem h β a)
    _ = 0 := by rw [DirectSum.component.of, dif_neg hne.symm]

/-- Degenerate case: the face form of a face without sides is `η (1, 1) = Tr (id | L₁)`. -/
theorem cyclicForm_zero (h : IsGroupGradedAlgebra 𝒜) (v : Fin 0 → L) :
    h.cyclicForm 0 v = h.pieceTrace 1 (h.mulLeftOn 1 ⟨1, h.one_mem⟩) := by
  have h1 : h.proj 1 1 = ⟨1, h.one_mem⟩ := proj_of_mem h 1 ⟨1, h.one_mem⟩
  rw [IsGroupGradedAlgebra.cyclicForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_zero, List.prod_nil]
  exact congrArg (fun y => h.pieceTrace 1 (h.mulLeftOn 1 y)) h1

/-- Characterisation: a two-sided face on `a ∈ Lα`, `b ∈ L_{α⁻¹}` contributes `η (a, b)`. -/
theorem cyclicForm_two (h : IsGroupGradedAlgebra 𝒜) (α : π) (a : 𝒜 α) (b : 𝒜 α⁻¹) :
    h.cyclicForm 2 ![(a : L), b] = h.traceForm α a b := by
  have hab : (a : L) * b ∈ 𝒜 1 := mul_inv_cancel α ▸ h.mul_mem a.2 b.2
  have hprod : (List.ofFn ![(a : L), b]).prod = (a : L) * b := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [IsGroupGradedAlgebra.cyclicForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, hprod, IsGroupGradedAlgebra.traceForm_apply]
  exact congrArg (fun y => h.pieceTrace 1 (h.mulLeftOn 1 y)) (proj_of_mem h 1 ⟨_, hab⟩)

omit [DecidableEq π] in
/-- `η` contracted with the canonical element is the trace of the identity,
`Σᵢ η (pᵢ, qᵢ) = Tr (id | Lα)`. -/
theorem lift_traceForm_canonicalElement (h : IsBiangularAlgebra 𝒜) (α : π) :
    TensorProduct.lift (h.toIsGroupGradedAlgebra.traceForm α) (h.canonicalElement α) =
      h.toIsGroupGradedAlgebra.pieceTrace α LinearMap.id := by
  have := h.toIsGroupGradedAlgebra.finite α
  have := h.toIsGroupGradedAlgebra.projective α
  have := h.isPerfPair α
  have hc : TensorProduct.lift (h.toIsGroupGradedAlgebra.traceForm α) ∘ₗ
      (TensorProduct.comm K _ _).toLinearMap ∘ₗ TensorProduct.map
        ((h.toIsGroupGradedAlgebra.traceForm α).flip.toPerfPair.symm.toLinearMap) LinearMap.id =
      contractLeft K (𝒜 α) := TensorProduct.ext' fun f e => by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearMap.id_apply, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
      LinearMap.apply_toPerfPair_flip, contractLeft_apply]
  exact LinearMap.congr_fun hc _

/-- Characterisation: a one-sided face on `Lα`, `α ≠ 1`, contributes `η (a, 1) = 0`. -/
theorem cyclicForm_one_of_ne (h : IsGroupGradedAlgebra 𝒜) {α : π} (hα : α ≠ 1) (a : 𝒜 α) :
    h.cyclicForm 1 ![(a : L)] = 0 := by
  have hprod : (List.ofFn ![(a : L)]).prod = a := by
    simp only [Nat.succ_eq_add_one, zero_add, List.ofFn_succ, Nat.reduceAdd, Fin.isValue,
      Fin.cast_eq_self, Matrix.cons_val_fin_one, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one]
  rw [IsGroupGradedAlgebra.cyclicForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, hprod]
  exact (congrArg (fun y => h.pieceTrace 1 (h.mulLeftOn 1 y)) (proj_of_mem_ne h hα.symm a)).trans
    (by rw [map_zero, map_zero])

/-- Characterisation: every edge slot is used once, so `Σ_c sides c = k₀ + 2m + k₁`. -/
theorem flagData_sum_sides {k₀ m k₁ : ℕ} (d : FlagData k₀ m k₁) :
    ∑ c, d.sides c = k₀ + m * 2 + k₁ := by
  have := Fintype.card_congr d.flag
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at this
  omega

/-- Flag data of the empty surface. -/
def emptyData : FlagData 0 0 0 where
  Cell := Empty
  sides := Empty.elim
  flag := @Equiv.equivOfIsEmpty _ _ ⟨fun p => p.1.elim⟩
    ⟨fun s => Sum.elim (fun i => i.elim0) (Sum.elim (fun p => p.1.elim0) (fun i => i.elim0)) s⟩

/-- Flag data of the sphere with one face and no edge. -/
def sphereData : FlagData 0 0 0 where
  Cell := Unit
  sides := fun _ => 0
  flag := @Equiv.equivOfIsEmpty _ _ ⟨fun p => p.2.elim0⟩
    ⟨fun s => Sum.elim (fun i => i.elim0) (Sum.elim (fun p => p.1.elim0) (fun i => i.elim0)) s⟩

/-- Degenerate case: the empty surface has flag data (no cells, no edges). -/
theorem exists_flagData_empty : ∃ d : FlagData 0 0 0, IsEmpty d.Cell :=
  ⟨emptyData, inferInstanceAs (IsEmpty Empty)⟩

omit [DecidableEq π] in
/-- Left multiplication by `1 ∈ L₁` is the identity of `Lα`. -/
theorem mulLeftOn_one (h : IsGroupGradedAlgebra 𝒜) (α : π) :
    h.mulLeftOn α ⟨1, h.one_mem⟩ = LinearMap.id :=
  LinearMap.ext fun a => Subtype.ext (one_mul (a : L))

/-- A face with `n = 0` sides (any `n` equal to `0`) gives `Tr (id | L₁)`. -/
theorem cyclicForm_of_eq_zero (h : IsGroupGradedAlgebra 𝒜) {n : ℕ} (hn : n = 0)
    (v : Fin n → L) : h.cyclicForm n v = h.pieceTrace 1 LinearMap.id := by
  subst hn
  exact (cyclicForm_zero h v).trans (congrArg _ (mulLeftOn_one h 1))

/-- Degenerate case: the empty closed surface has state sum `1` (empty products). -/
theorem stateSum_empty (h : IsBiangularAlgebra 𝒜) : h.stateSum emptyData Fin.elim0 = 1 := by
  have : IsEmpty emptyData.Cell := inferInstanceAs (IsEmpty Empty)
  unfold IsBiangularAlgebra.stateSum IsBiangularAlgebra.amplitude
  simp only [TensorPower.algebraMap₀, LinearEquiv.symm_symm, List.ofFn_zero, List.prod_nil, mul_one,
    LinearMap.mulRight_one, LinearMap.id_comp, DirectSum.component_comp_lof_same, LinearMap.comp_id,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, PiTensorProduct.lift.tprod,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  exact Fintype.prod_empty _

/-- Characterisation (`τ(S²) = dim L₁`): the sphere with one face and no edge has state sum
`η (1, 1) = Tr (id | L₁)`. -/
theorem stateSum_sphere (h : IsBiangularAlgebra 𝒜) :
    h.stateSum sphereData Fin.elim0 = h.toIsGroupGradedAlgebra.pieceTrace 1 LinearMap.id := by
  have : Unique sphereData.Cell := inferInstanceAs (Unique Unit)
  unfold IsBiangularAlgebra.stateSum IsBiangularAlgebra.amplitude
  simp only [TensorPower.algebraMap₀, LinearEquiv.symm_symm, List.ofFn_zero, List.prod_nil, mul_one,
    LinearMap.mulRight_one, LinearMap.id_comp, DirectSum.component_comp_lof_same, LinearMap.comp_id,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, PiTensorProduct.lift.tprod,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fintype.prod_unique]
  exact (cyclicForm_zero h.toIsGroupGradedAlgebra _).trans
    (congrArg _ (mulLeftOn_one h.toIsGroupGradedAlgebra 1))

/-- Test (`τ(S²) = dim L₁`): for `L₁` free, the one-face sphere has state sum `rank L₁`. -/
theorem stateSum_sphere_eq_finrank (h : IsBiangularAlgebra 𝒜) [Module.Free K (𝒜 1)] :
    h.stateSum sphereData Fin.elim0 = Module.finrank K (𝒜 1) := by
  have := h.toIsGroupGradedAlgebra.finite 1
  rw [stateSum_sphere, IsGroupGradedAlgebra.pieceTrace, LinearMap.projectiveTrace,
    ← LinearMap.trace_eq_contract', LinearMap.trace_id]

/-- Degenerate case: closed flag data without edges have only zero-sided faces, so the state sum is
`η (1, 1) ^ #cells = Tr (id | L₁) ^ #cells`. -/
theorem stateSum_of_edgeless (h : IsBiangularAlgebra 𝒜) (d : FlagData 0 0 0) (g : Fin 0 → π) :
    h.stateSum d g =
      h.toIsGroupGradedAlgebra.pieceTrace 1 LinearMap.id ^ Fintype.card d.Cell := by
  have hs : ∀ c, d.sides c = 0 := fun c => by
    by_contra hc
    rcases d.flag ⟨c, ⟨0, Nat.pos_of_ne_zero hc⟩⟩ with i | ⟨i, -⟩ | i <;> exact i.elim0
  unfold IsBiangularAlgebra.stateSum IsBiangularAlgebra.amplitude
  simp only [TensorPower.algebraMap₀, LinearEquiv.symm_symm, List.ofFn_zero, List.prod_nil, mul_one,
    LinearMap.mulRight_one, LinearMap.id_comp, DirectSum.component_comp_lof_same, LinearMap.comp_id,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, PiTensorProduct.lift.tprod,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_congr rfl fun c _ => cyclicForm_of_eq_zero h.toIsGroupGradedAlgebra (hs c) _,
    Finset.prod_const, Finset.card_univ]

/-- Flag data of the sphere as one face folded along one edge: the two sides of the face are the
two slots `(0, 0)`, `(0, 1)` of the edge. -/
def foldedSphereData : FlagData 0 1 0 where
  Cell := Unit
  sides := fun _ => 2
  flag :=
    { toFun := fun p => .inr (.inl (0, p.2))
      invFun := Sum.elim (fun i => i.elim0) (Sum.elim (fun p => ⟨(), p.2⟩) fun i => i.elim0)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := by
        rintro (i | ⟨i, j⟩ | i)
        · exact i.elim0
        · rw [Fin.fin_one_eq_zero i]; rfl
        · exact i.elim0 }

/-- Characterisation (a closed state sum with an interior edge): one face folded along one edge
labelled `α` has state sum `pieceTrace α LinearMap.id`, computed from the trace form applied
to the canonical element `bα = Σᵢ pᵢ ⊗ qᵢ` (for `α = 1` this is `τ(S²)` again). -/
theorem stateSum_foldedSphere (h : IsBiangularAlgebra 𝒜) (α : π) :
    h.stateSum foldedSphereData (fun _ => α) =
      h.toIsGroupGradedAlgebra.pieceTrace α LinearMap.id := by
  have : Unique foldedSphereData.Cell := inferInstanceAs (Unique Unit)
  rw [← lift_traceForm_canonicalElement h]
  unfold IsBiangularAlgebra.stateSum IsBiangularAlgebra.amplitude
  simp only [TensorPower.algebraMap₀_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, LinearMap.comp_apply, LinearMap.mulRight_apply, DirectSum.lof_eq_of]
  have h1 : DirectSum.of (fun n => TensorPower K n L) 0
      (GradedMonoid.GOne.one (A := fun n => TensorPower K n L)) = 1 := DirectSum.of_zero_one _
  rw [h1, one_mul (DirectSum.of (fun n => TensorPower K n L) 2 _), ← DirectSum.lof_eq_of K]
  erw [DirectSum.component.lof_self]
  generalize h.canonicalElement α = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply',
      ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, PiTensorProduct.lift.tprod,
      LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, TensorProduct.lid_tmul, map_smul, TensorPower.algebraMap₀,
      LinearEquiv.symm_symm, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one,
      TensorProduct.lift.tmul]
    rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Fintype.prod_unique]
    refine Eq.trans ?_ (cyclicForm_two h.toIsGroupGradedAlgebra α a b)
    change h.toIsGroupGradedAlgebra.cyclicForm 2 _ = _
    congr 1
    funext j
    fin_cases j <;> rfl

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Characterisation: the closed state sum reads the positive slot of each edge, so it equals the
state sum of the inverses of the negative slots (`g_{e⁻¹} = g_e⁻¹`). -/
theorem latticeStateSum_eq_inv (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] {m : ℕ} (P : W.FlagPresentation 0 m 0)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) :
    XSurface.latticeStateSum h P φ g =
      h.stateSum P.toFlagData fun e => (φ (g (P.edge (.inr (.inl (e, 1))))))⁻¹ := by
  have hrev : ∀ ε, g (OrientedEdge.rev ε) = (g ε)⁻¹ := g.map_rev
  simp only [XSurface.latticeStateSum, P.rev_edge, hrev, map_inv, inv_inv]

omit [DecidableEq π] in
/-- Degenerate case `A(∅) = K`: a trivialized 1-manifold without edges has module `K`. -/
theorem latticeModule_of_k_eq_zero {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (hk : t.k = 0) : Nonempty (t.latticeModule 𝒜 φ ≃ₗ[K] K) :=
  have : IsEmpty (cell (univ : Set M.M) 1) := ⟨fun e => (Fin.cast hk (t.edge.symm e)).elim0⟩
  ⟨PiTensorProduct.isEmptyEquiv _⟩

omit [DecidableEq π] in
/-- Characterisation: with one edge `e`, `A(M) = L_{g_e}` for the canonical orientation of `e`. -/
theorem latticeModule_of_k_eq_one {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (hk : t.k = 1) : Nonempty (t.latticeModule 𝒜 φ ≃ₗ[K]
      𝒜 (φ (t.system (t.edge (Fin.cast hk.symm 0), t.positive (t.edge (Fin.cast hk.symm 0)))))) :=
  have : Subsingleton (cell (univ : Set M.M) 1) :=
    ⟨fun _ _ => t.edge.symm.injective (Fin.cast_injective hk (Subsingleton.elim _ _))⟩
  ⟨PiTensorProduct.subsingletonEquiv _⟩

omit [DecidableEq π] in
/-- Characterisation: `A(M ⊔ N) ≅ A(M) ⊗ A(N)` for compatible trivializations. -/
theorem latticeModule_disjointUnion {M N Lm : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set Lm.M)]
    {D : M.DisjointUnion N Lm} {tM : M.Trivialization} {tN : N.Trivialization}
    {tL : Lm.Trivialization} (hD : XManifold.Trivialization.IsDisjointUnion D tM tN tL)
    (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    Nonempty (tL.latticeModule 𝒜 φ ≃ₗ[K]
      TensorProduct K (tM.latticeModule 𝒜 φ) (tN.latticeModule 𝒜 φ)) := by
  obtain ⟨e, hM, hN⟩ := hD
  let S : cell (univ : Set M.M) 1 ⊕ cell (univ : Set N.M) 1 → Submodule K L :=
    Sum.elim (fun b => 𝒜 (φ (tM.system (b, tM.positive b))))
      (fun b => 𝒜 (φ (tN.system (b, tN.positive b))))
  have hS : ∀ s, 𝒜 (φ (tL.system (e.symm s, tL.positive (e.symm s)))) = S s := by
    rintro (b | b)
    · rw [(hM _ b (e.apply_symm_apply _)).2]; rfl
    · rw [(hN _ b (e.apply_symm_apply _)).2]; rfl
  exact ⟨PiTensorProduct.reindex K _ e ≪≫ₗ
    PiTensorProduct.congr (fun s => LinearEquiv.ofEq _ _ (hS s)) ≪≫ₗ
    (PiTensorProduct.tmulEquivDep K (fun s => ↥(S s))).symm⟩

omit [DecidableEq π] in
/-- Degenerate case: a disjoint union with a part `N` without edges has `A(L) ≅ A(M)`. -/
theorem latticeModule_disjointUnion_of_isEmpty {M N Lm : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set Lm.M)]
    {D : M.DisjointUnion N Lm} {tM : M.Trivialization} {tN : N.Trivialization}
    {tL : Lm.Trivialization} (hD : XManifold.Trivialization.IsDisjointUnion D tM tN tL)
    [IsEmpty (cell (univ : Set N.M) 1)] (𝒜 : π → Submodule K L)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    Nonempty (tL.latticeModule 𝒜 φ ≃ₗ[K] tM.latticeModule 𝒜 φ) := by
  obtain ⟨e, hM, -⟩ := hD
  let e' := e.trans (Equiv.sumEmpty _ (cell (univ : Set N.M) 1))
  have hS : ∀ b, 𝒜 (φ (tL.system (e'.symm b, tL.positive (e'.symm b)))) =
      𝒜 (φ (tM.system (b, tM.positive b))) := fun b => by
    have he : e'.symm b = e.symm (.inl b) := rfl
    rw [he, (hM _ b (e.apply_symm_apply _)).2]
  exact ⟨PiTensorProduct.reindex K _ e' ≪≫ₗ
    PiTensorProduct.congr fun b => LinearEquiv.ofEq _ _ (hS b)⟩

/-- Characterisation: base points of a trivialized 1-manifold are vertices. -/
theorem trivialization_basepoints {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) : M.basepoints ⊆ vertices (univ : Set M.M) :=
  t.isCWDecomposition.basepoints_subset

/-- Characterisation: on `M₁` the faces induce the opposite orientation, so the reversed slot
carries the holonomy `g_e` of the trivialization. -/
theorem extends_out_rev {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    {t₀ : W.xBase₀.Trivialization} {t₁ : W.xBase₁.Trivialization} {m : ℕ}
    {P : W.FlagPresentation t₀.k m t₁.k} {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ}
    (hP : P.Extends g) (i : Fin t₁.k) :
    g (OrientedEdge.rev (P.edge (.inr (.inr i)))) =
      t₁.system (t₁.edge i, t₁.positive (t₁.edge i)) := by
  have hrev : ∀ ε, g (OrientedEdge.rev ε) = (g ε)⁻¹ := g.map_rev
  rw [hrev, (hP.2.1 i).2, inv_inv]

/-- Characterisation (§7.4 Step 2): under `P.Extends g` the outgoing copairings of the amplitude are
labelled by `g` on the face-oriented outgoing edges, inverted: the face slot of an outgoing edge `e`
carries `L(Δ, e, g) = L_{g_e}` and the free output `L_{g_e⁻¹}`, the piece of `A(M₁)`. -/
theorem latticeAmplitude_eq_of_extends (h : IsBiangularAlgebra 𝒜)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) {m : ℕ}
    (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _) (hP : P.Extends g) :
    XSurface.latticeAmplitude h t₀ t₁ P φ g =
      PiTensorProduct.map (fun _ => h.toIsGroupGradedAlgebra.proj _) ∘ₗ
        (PiTensorProduct.reindex K (fun _ => L) t₁.edge).toLinearMap ∘ₗ
        h.amplitude P.toFlagData (fun e => φ (g (P.edge (.inr (.inl (e, 0))))))
          (fun i => (φ (g (P.edge (.inr (.inr i)))))⁻¹) ∘ₗ
        (PiTensorProduct.reindex K (fun _ => L) t₀.edge.symm).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ => Submodule.subtype _ := by
  have hout : ∀ i, g (P.edge (.inr (.inr i))) =
      (t₁.system (t₁.edge i, t₁.positive (t₁.edge i)))⁻¹ := fun i => (hP.2.1 i).2
  simp only [hout, map_inv, inv_inv]
  rfl

/-- Degenerate case (closed `W`, §7.3 inside §7.4): when both trivializations have no edges, the
amplitude sends the unit of `A(∅) = K` to the §7.3 state sum `⟨g⟩` of the same presentation times
the unit of `A(∅)`. `Q` is `P` read with `k₀ = k₁ = 0`. -/
theorem latticeAmplitude_closed (h : IsBiangularAlgebra 𝒜)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (h₀ : t₀.k = 0)
    (h₁ : t₁.k = 0) {m : ℕ} (P : W.FlagPresentation t₀.k m t₁.k) (Q : W.FlagPresentation 0 m 0)
    (hPQ : HEq P Q) (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) :
    XSurface.latticeAmplitude h t₀ t₁ P φ g
        (PiTensorProduct.tprod K fun e => (Fin.cast h₀ (t₀.edge.symm e)).elim0) =
      XSurface.latticeStateSum h Q φ g •
        PiTensorProduct.tprod K fun e => (Fin.cast h₁ (t₁.edge.symm e)).elim0 := by
  cases t₀ with | mk _ _ _ k₀ _ _ _ =>
  cases t₁ with | mk d₁ s₁ c₁ k₁ e₁ p₁ hp₁ =>
  dsimp only at h₀ h₁
  subst h₀ h₁
  cases hPQ
  have hT : ∀ f : Fin 0 → L, PiTensorProduct.tprod K f = TensorPower.algebraMap₀ (M := L) 1 :=
    fun f => (PiTensorProduct.isEmptyEquiv (Fin 0)).injective (by
      simp [TensorPower.algebraMap₀, PiTensorProduct.isEmptyEquiv_apply_tprod])
  unfold XSurface.latticeAmplitude XSurface.latticeStateSum IsBiangularAlgebra.stateSum
  simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, hT]
  rw [show (fun i : Fin 0 => φ (s₁ (e₁ i, p₁ (e₁ i)))) = finZeroElim from
    funext fun i => i.elim0]
  obtain ⟨c, hc⟩ : ∃ c : K, h.amplitude Q.toFlagData
      (fun e => φ (g (Q.edge (.inr (.inl (e, 0)))))) finZeroElim (TensorPower.algebraMap₀ 1) =
      TensorPower.algebraMap₀ c := ⟨_, (LinearEquiv.apply_symm_apply _ _).symm⟩
  have hc1 : (TensorPower.algebraMap₀ c : TensorPower K 0 L) = c • TensorPower.algebraMap₀ 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc, LinearEquiv.symm_apply_apply, hc1, map_smul, map_smul, ← hT Fin.elim0,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  congr 2
  funext e
  exact (e₁.symm e).elim0

/-- Characterisation: a word read in the orientation of `W` is in particular a boundary word. -/
theorem isBoundaryWord_of_isOriented {W : Cobordism.{u} 1} [CWComplex (univ : Set W.W)]
    {Δ : cell (univ : Set W.W) 2} {w : List (OrientedEdge (univ : Set W.W))}
    (hw : W.IsOrientedBoundaryWord Δ w) : IsBoundaryWord Δ w := by
  obtain ⟨σ, -, -, p, P, h1, h2, h3, h4, h5, h6, -⟩ := hw
  exact ⟨σ, p, P, h1, h2, h3, h4, h5, h6⟩

/-- Characterisation (Turaev §7.3, face on the right of each side): a boundary word read clockwise
(`θ` decreasing) where the face's characteristic map preserves the orientation of `W` is an
oriented boundary word. -/
theorem isOrientedBoundaryWord_of_strictAnti {W : Cobordism.{u} 1} [CWComplex (univ : Set W.W)]
    {Δ : cell (univ : Set W.W) 2} {w : List (OrientedEdge (univ : Set W.W))}
    (σ : ℝ → Fin 2 → ℝ) (r θ : ℝ → ℝ) (p : W.W) (P : Edgepath (univ : Set W.W) p p)
    (hσ : Continuous σ) (hper : Function.Periodic σ 1) (hinj : InjOn σ (Ico 0 1))
    (hrange : range σ = Metric.sphere 0 1) (hP : ∀ t : unitInterval, P.toPath t = map 2 Δ (σ t))
    (hw : P.steps = w)
    (hpolar : ∀ t, 0 < r t ∧ σ t = ![r t * Real.cos (θ t), r t * Real.sin (θ t)])
    (hθ : StrictAnti θ) (y : Fin 2 → ℝ) (D : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)))
    (hy : y ∈ Metric.ball 0 1)
    (hD : HasFDerivAt (extChartAt (𝓡∂ (1 + 1)) (map 2 Δ y) ∘ map 2 Δ) D y)
    (hpos : 0 < (((W.orientation.sign (map 2 Δ y) : ℤˣ) : ℤ) : ℝ) *
      (D (Pi.single 0 1) 0 * D (Pi.single 1 1) 1 - D (Pi.single 0 1) 1 * D (Pi.single 1 1) 0)) :
    W.IsOrientedBoundaryWord Δ w :=
  ⟨σ, r, θ, p, P, hσ, hper, hinj, hrange, hP, hw, hpolar, y, D, hy, hD, Or.inl ⟨hθ, hpos⟩⟩

omit [DecidableEq π] in
/-- Characterisation: every oriented edge is its own image under the identity. -/
theorem isEdgeImage_id {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C]
    (ε : OrientedEdge C) : IsEdgeImage id ε ε :=
  ⟨ContinuousMap.id _, monotone_id, rfl, rfl, fun _ => rfl⟩

/-- Characterisation: `t.k` is the number of edges of the CW-decomposition. -/
theorem trivialization_k_eq_card {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) : t.k = Nat.card (cell (univ : Set M.M) 1) := by
  rw [← Nat.card_congr t.edge, Nat.card_fin]

/-- Degenerate case: an X-manifold with empty underlying space has a trivialization, without
edges, for any CW structure. -/
theorem exists_trivialization_of_isEmpty {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (hM : IsEmpty M.M) : ∃ t : M.Trivialization, t.k = 0 := by
  have hc : ∀ n, IsEmpty (cell (univ : Set M.M) n) := fun n => ⟨fun i => hM.elim (map n i 0)⟩
  have hv : IsEmpty (vertices (univ : Set M.M)) := ⟨fun v => hM.elim v.1⟩
  have := hc 1
  let g : PiSystem (univ : Set M.M) (FundamentalGroup X x)ᵐᵒᵖ :=
    { toFun := fun ε => (hc 1).elim ε.1
      map_rev := fun ε => (hc 1).elim ε.1
      prod_boundary := fun Δ => (hc 2).elim Δ }
  exact ⟨{ isCWDecomposition := ⟨fun Δ => (hc 2).elim Δ, fun p _ => hM.elim p⟩
           system := g
           isCharacteristic := ⟨M.charMap, ⟨fun v => hv.elim v, fun ε => (hc 1).elim ε.1⟩,
             ContinuousMap.HomotopicRel.refl _⟩
           k := 0
           edge := Equiv.equivOfIsEmpty _ _
           positive := fun _ => true
           isPositive := fun e => (hc 1).elim e }, rfl⟩

/-- Characterisation: `Â(M)` of a trivialized 1-manifold without edges embeds in `K`. -/
theorem latticeHQFT_injective_of_k_eq_zero (h : IsBiangularAlgebra 𝒜)
    (H : LatticeHQFT.{u} h X x) (M : XManifold.{u} X x 1) [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (hk : t.k = 0) : ∃ f : H.space M →ₗ[K] K, Function.Injective f := by
  obtain ⟨e⟩ := latticeModule_of_k_eq_zero t 𝒜 H.fundamentalGroupEquiv.toMonoidHom hk
  exact ⟨e.toLinearMap ∘ₗ H.stateMap M t, e.injective.comp (H.stateMap_injective M t)⟩

/-- If the cylinder amplitude `p(t₀, t₁)` is onto, then `Â(M) = A(M, t₁)`. -/
theorem latticeHQFT_bijective_of_surjective (h : IsBiangularAlgebra 𝒜)
    (H : LatticeHQFT.{u} h X x) (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (m : ℕ)
    (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _) (hP : P.Extends g)
    (hC : ∃ M : XManifold.{u} X x 1, Nonempty (M.Cylinder W))
    (hsurj : Function.Surjective
      (XSurface.latticeAmplitude h t₀ t₁ P H.fundamentalGroupEquiv.toMonoidHom g)) :
    Function.Bijective (H.stateMap _ t₁) :=
  ⟨H.stateMap_injective _ t₁, LinearMap.range_eq_top.1
    ((H.range_stateMap W t₀ t₁ m P g hP hC).trans (LinearMap.range_eq_top.2 hsurj))⟩

/-- Characterisation: for `W` with empty bases, the amplitude of any extending presentation sends
the unit of `A(∅) = K` to `τ̂(W)`, read through `A_∅ ≅ K`, times the unit. -/
theorem latticeHQFT_closed (h : IsBiangularAlgebra 𝒜) (H : LatticeHQFT.{u} h X x)
    (W : XSurface.{u} X x) [CWComplex (univ : Set W.W)]
    [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
    (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (m : ℕ)
    (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _) (hP : P.Extends g) :
    XSurface.latticeAmplitude h t₀ t₁ P H.fundamentalGroupEquiv.toMonoidHom g
        (PiTensorProduct.tprod K fun e => h₀.elim (map 1 e 0)) =
      H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) •
        PiTensorProduct.tprod K fun e => h₁.elim (map 1 e 0) := by
  have := LinearMap.congr_fun (H.stateMap_τ W t₀ t₁ m P g hP) ((H.unitIso _ h₀).symm 1)
  simp only [LinearMap.comp_apply] at this
  rw [H.stateMap_empty _ t₁ h₁, H.stateMap_empty _ t₀ h₀, LinearEquiv.apply_symm_apply,
    one_smul] at this
  exact this.symm

/-- Characterisation: being a lattice TQFT is invariant under isomorphism. -/
theorem isLatticeTQFT_of_iso {K : Type*} [CommRing K] {Z Z' : TQFT.{u} 1 K}
    (e : CategoryTheory.Iso Z Z') (hZ : IsLatticeTQFT Z) : IsLatticeTQFT Z' := by
  obtain ⟨L, _, _, 𝒜, h, H, ⟨i⟩⟩ := hZ
  exact ⟨L, _, _, 𝒜, h, H, ⟨i.trans e⟩⟩

/-- Characterisation: the module of a trivialized 1-manifold under a lattice TQFT embeds
`K`-linearly into `A(M, t) = ⨂_e L`. -/
theorem IsLatticeTQFT.exists_injective {K : Type v} [CommRing K] {Z : TQFT.{u} 1 K}
    (hZ : IsLatticeTQFT Z) :
    ∃ (L : Type v) (_ : Ring L) (_ : Algebra K L) (𝒜 : Unit → Submodule K L)
      (h : IsBiangularAlgebra 𝒜) (H : LatticeHQFT.{u} h PUnit.{1} PUnit.unit),
      ∀ (M : XManifold.{u} PUnit.{1} PUnit.unit 1) [CWComplex (univ : Set M.M)]
        (t : M.Trivialization), ∃ f : Z.space M →ₗ[K]
          t.latticeModule 𝒜 H.fundamentalGroupEquiv.toMonoidHom, Function.Injective f := by
  obtain ⟨L, _, _, 𝒜, h, H, ⟨i⟩⟩ := hZ
  refine ⟨L, _, _, 𝒜, h, H, fun M _ t => ⟨H.stateMap M t ∘ₗ HQFT.Hom.app i.inv M, ?_⟩⟩
  have hid : HQFT.Hom.app i.hom M ∘ₗ HQFT.Hom.app i.inv M = LinearMap.id :=
    congrArg (fun ρ => HQFT.Hom.app ρ M) i.inv_hom_id
  exact (H.stateMap_injective M t).comp
    (Function.LeftInverse.injective fun v => LinearMap.congr_fun hid v)

/-- Characterisation: the closed invariant of a lattice TQFT, read through `A_∅ ≅ K`, is the
lattice amplitude of any extending presentation of the closed surface. -/
theorem IsLatticeTQFT.closed {K : Type v} [CommRing K] {Z : TQFT.{u} 1 K}
    (hZ : IsLatticeTQFT Z) :
    ∃ (L : Type v) (_ : Ring L) (_ : Algebra K L) (𝒜 : Unit → Submodule K L)
      (h : IsBiangularAlgebra 𝒜) (H : LatticeHQFT.{u} h PUnit.{1} PUnit.unit),
      ∀ (W : XSurface.{u} PUnit.{1} PUnit.unit) [CWComplex (univ : Set W.W)]
        [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)]
        (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
        (t₀ : W.xBase₀.Trivialization) (t₁ : W.xBase₁.Trivialization) (m : ℕ)
        (P : W.FlagPresentation t₀.k m t₁.k) (g : PiSystem (univ : Set W.W) _), P.Extends g →
        XSurface.latticeAmplitude h t₀ t₁ P H.fundamentalGroupEquiv.toMonoidHom g
            (PiTensorProduct.tprod K fun e => h₀.elim (map 1 e 0)) =
          Z.unitIso _ h₁ (Z.τ W ((Z.unitIso _ h₀).symm 1)) •
            PiTensorProduct.tprod K fun e => h₁.elim (map 1 e 0) := by
  obtain ⟨L, _, _, 𝒜, h, H, ⟨i⟩⟩ := hZ
  refine ⟨L, _, _, 𝒜, h, H, fun W _ _ _ h₀ h₁ t₀ t₁ m P g hP => ?_⟩
  rw [latticeHQFT_closed h H W h₀ h₁ t₀ t₁ m P g hP]
  congr 1
  have hu₀ := LinearMap.congr_fun (HQFT.Hom.app_unit i.hom W.xBase₀ h₀)
    ((H.unitIso _ h₀).symm 1)
  have hu₁ := LinearMap.congr_fun (HQFT.Hom.app_unit i.hom W.xBase₁ h₁)
    (H.τ W ((H.unitIso _ h₀).symm 1))
  have hτ := LinearMap.congr_fun (HQFT.Hom.app_τ i.hom W) ((H.unitIso _ h₀).symm 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hu₀ hu₁ hτ
  rw [← hu₁, hτ, (LinearEquiv.eq_symm_apply _).2 hu₀]

/-- Distinct 0-cells have distinct points. -/
theorem eq_of_map_zero {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C]
    {v v' : cell C 0} (h : map 0 v ![] = map 0 v' ![]) : v = v' := by
  have hm : ∀ w : cell C 0, map 0 w ![] ∈ openCell 0 w := fun w => by
    convert RelCWComplex.map_zero_mem_openCell (C := C) 0 w
  have := RelCWComplex.eq_of_not_disjoint_openCell (C := C) (n := 0) (j := v) (m := 0) (i := v')
    (Set.not_disjoint_iff.2 ⟨_, hm v, by rw [h]; exact hm v'⟩)
  simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using this

/-- The characteristic map of an edge is injective on the open edge, and open edges are
disjoint. -/
theorem map_one_inj {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C]
    {e e' : cell C 1} {a a' : ℝ} (ha : |a| < 1) (ha' : |a'| < 1)
    (h : map 1 e (fun _ => a) = map 1 e' (fun _ => a')) : e = e' ∧ a = a' := by
  have hb : ∀ b : ℝ, |b| < 1 → (fun _ : Fin 1 => b) ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
    intro b hb
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro _
    simpa only [Real.norm_eq_abs] using hb
  have hee : e = e' := by
    have h1 : map 1 e (fun _ => a) ∈ openCell 1 e := Set.mem_image_of_mem _ (hb a ha)
    have h2 : map 1 e (fun _ => a) ∈ openCell 1 e' := by
      rw [h]
      exact Set.mem_image_of_mem _ (hb a' ha')
    have := RelCWComplex.eq_of_not_disjoint_openCell (C := C) (n := 1) (j := e) (m := 1) (i := e')
      (Set.not_disjoint_iff.2 ⟨_, h1, h2⟩)
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using this
  subst hee
  refine ⟨rfl, ?_⟩
  have hs := RelCWComplex.source_eq (C := C) 1 e
  exact congrFun ((map 1 e).injOn (by rw [hs]; exact hb a ha) (by rw [hs]; exact hb a' ha') h) 0

/-- Characterisation: the constant map is characteristic only for the trivial system. -/
theorem isCharacteristicMap_const {W : Cobordism.{u} 1} {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] {g : PiSystem Γ.carrier (FundamentalGroup X x)ᵐᵒᵖ}
    (hf : Γ.IsCharacteristicMap g (ContinuousMap.const W.W x)) (ε : OrientedEdge Γ.carrier) :
    g ε = 1 := by
  obtain ⟨-, dual, hv, -, hg⟩ := hf
  rw [hg ε]
  have : ((dual ε).path.map (ContinuousMap.const W.W x).continuous).cast (hv _).symm
      (hv _).symm = Path.refl x := by
    ext t
    rfl
  rw [this]
  rfl

/-- Characterisation: under a characteristic map every 1-cell of `T` meets `Γ` in one point. -/
theorem isCharacteristicMap_meets {W : Cobordism.{u} 1} {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] {g : PiSystem Γ.carrier (FundamentalGroup X x)ᵐᵒᵖ}
    {f : C(W.W, X)} (hf : Γ.IsCharacteristicMap g f) (c : OrientedEdge (univ : Set W.W)) :
    ∃ p, closedCell 1 c.1 ∩ Γ.carrier = {p} := by
  obtain ⟨-, dual, -, hd, -⟩ := hf
  obtain ⟨-, p, hp, -⟩ := hd (dual.symm c)
  rw [Equiv.apply_symm_apply] at hp
  exact ⟨p, hp⟩

/-- Characterisation: every oriented edge of `Γ` ending at the vertex of a cell occupies a side
of that cell. -/
theorem exists_side_of_tgt {W : Cobordism.{u} 1} {Γ : W.Skeleton} [CWComplex (univ : Set W.W)]
    {m : ℕ} (P : Cobordism.Skeleton.FlagPresentation Γ m) (c : P.Cell) (e : Fin m) (b : Bool)
    (hε : (OrientedEdge.tgt (C := Γ.carrier) (P.edge e, b) : W.W) = map 0 (P.vertex c) ![]) :
    ∃ j, P.flag ⟨c, j⟩ = .inr (.inl (e, if b then 0 else 1)) := by
  obtain ⟨⟨c', j⟩, hq⟩ : ∃ q, P.flag q = .inr (.inl (e, if b then 0 else 1)) :=
    ⟨_, P.flag.apply_symm_apply _⟩
  obtain ⟨p, hp, ht⟩ := P.incoming c' j
  rw [hq] at hp
  cases hp
  have hd : decide ((if b then (0 : Fin 2) else 1) = 0) = b := by cases b <;> rfl
  dsimp only at ht
  rw [hd, hε] at ht
  have hc := P.vertex.injective (eq_of_map_zero ht)
  subst hc
  exact ⟨j, hq⟩

/-- Characterisation: a characteristic map of a system on a skeleton lives on the dual
CW-decomposition. -/
theorem isCharacteristicMap_isDual {W : Cobordism.{u} 1} {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] {g : PiSystem Γ.carrier (FundamentalGroup X x)ᵐᵒᵖ}
    {f : C(W.W, X)} (hf : Γ.IsCharacteristicMap g f) : Γ.IsDualDecomposition :=
  hf.1

/-- Characterisation (Turaev §8.2, `e*` crosses `e` from right to left): a duality whose dual edge
`ε*` crosses `ε` from left to right (`sign · det (v, w) ≤ 0` for all crossing data) is not an
oriented duality. -/
theorem not_isOrientedDual_of_left_to_right {W : Cobordism.{u} 1} {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] (dual : OrientedEdge Γ.carrier ≃ OrientedEdge (univ : Set W.W))
    (ε : OrientedEdge Γ.carrier)
    (hneg : ∀ (p : W.W) (s t : unitInterval) (v w : EuclideanSpace ℝ (Fin (1 + 1))),
      ((dual ε).path s : W.W) = p → (ε.path t : W.W) = p →
      HasDerivWithinAt (extChartAt (𝓡∂ (1 + 1)) p ∘ ε.path.extend) v (Icc 0 1) t →
      HasDerivWithinAt (extChartAt (𝓡∂ (1 + 1)) p ∘ (dual ε).path.extend) w (Icc 0 1) s →
      (((W.orientation.sign p : ℤˣ) : ℤ) : ℝ) * (v 0 * w 1 - v 1 * w 0) ≤ 0) :
    ¬ Γ.IsOrientedDual dual := by
  intro hd
  obtain ⟨-, p, -, -, -, s, t, v, w, hs, ht, hv, hw, hpos⟩ := hd ε
  exact lt_irrefl 0 (hpos.trans_le (hneg p s t v w hs ht hv hw))

/-- Characterisation: gluing two presentations along the `k` edges of the common base makes those
edges interior, `m = m₀ + m₁ + k`. -/
theorem isGluing_interior {W₀ W₁ W : XSurface.{u} X x} [CWComplex (univ : Set W₀.W)]
    [CWComplex (univ : Set W₁.W)] [CWComplex (univ : Set W.W)]
    {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} {G : XCobordism.Gluing W₀ W₁ W f}
    {k₀ m₀ k m₁ k₁ m : ℕ} {P₀ : W₀.FlagPresentation k₀ m₀ k} {P₁ : W₁.FlagPresentation k m₁ k₁}
    {P : W.FlagPresentation k₀ m k₁} {g₀ : PiSystem (univ : Set W₀.W) (FundamentalGroup X x)ᵐᵒᵖ}
    {g₁ : PiSystem (univ : Set W₁.W) (FundamentalGroup X x)ᵐᵒᵖ}
    {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ}
    (hG : XSurface.FlagPresentation.IsGluing G P₀ P₁ P g₀ g₁ g) : m = m₀ + m₁ + k := by
  obtain ⟨e, h₀, h₁, -⟩ := hG
  have hs₀ : ∀ c, P.sides (e.symm (.inl c)) = P₀.sides c := fun c => by
    simpa only [List.length_ofFn] using (h₀ c).length_eq
  have hs₁ : ∀ c, P.sides (e.symm (.inr c)) = P₁.sides c := fun c => by
    simpa only [List.length_ofFn] using (h₁ c).length_eq
  have hsum : ∑ c, P.sides c = ∑ c, P₀.sides c + ∑ c, P₁.sides c := by
    rw [← Fintype.sum_equiv e.symm (fun s => P.sides (e.symm s)) P.sides (fun _ => rfl),
      Fintype.sum_sum_type]
    simp only [hs₀, hs₁]
  have := flagData_sum_sides P.toFlagData
  have := flagData_sum_sides P₀.toFlagData
  have := flagData_sum_sides P₁.toFlagData
  omega

/-- Characterisation: the skeleton state sum reads `g` on edges directed into their vertex, i.e.
the inverse of `g` on the opposite orientation. -/
theorem skeleton_stateSum_eq_inv (h : IsBiangularAlgebra 𝒜) {W : Cobordism.{u} 1}
    [CWComplex (univ : Set W.W)]
    {Γ : W.Skeleton} {m : ℕ} (P : Cobordism.Skeleton.FlagPresentation Γ m)
    (g : PiSystem Γ.carrier π) :
    P.stateSum h g = h.stateSum P.toFlagData fun e => (g (P.edge e, false))⁻¹ := by
  have hrev : ∀ e, (g (P.edge e, false))⁻¹ = g (P.edge e, true) :=
    fun e => (g.map_rev (P.edge e, false)).symm
  simp only [Cobordism.Skeleton.FlagPresentation.stateSum, hrev]

/-- Degenerate case: for an edgeless skeleton every cell is a zero-sided face `η (1, 1)`, so the
skeleton state sum is `Tr (id | L₁) ^ #vertices`. -/
theorem skeleton_stateSum_of_edgeless (h : IsBiangularAlgebra 𝒜) {W : Cobordism.{u} 1}
    [CWComplex (univ : Set W.W)] {Γ : W.Skeleton} (P : Cobordism.Skeleton.FlagPresentation Γ 0)
    (g : PiSystem Γ.carrier π) :
    P.stateSum h g = h.toIsGroupGradedAlgebra.pieceTrace 1 LinearMap.id ^ Fintype.card P.Cell :=
  stateSum_of_edgeless h P.toFlagData _

/-- The standard traversal of an oriented edge through the characteristic map. -/
theorem path_eq_map {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C] (c : cell C 1)
    (d : Bool) (s : unitInterval) :
    (OrientedEdge.path (C := C) (c, d) s : Y) =
      map 1 c (fun _ => 2 * (bif d then (s : ℝ) else 1 - s) - 1) := by
  cases d <;> rfl

/-- A function continuous and injective on `[-r, r]` has no strict minimum at `0`. -/
theorem not_local_min_of_injOn {G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn G (Icc (-r) r)) (hi : InjOn G (Icc (-r) r)) (h₁ : G 0 < G r)
    (h₂ : G 0 < G (-r)) : False := by
  have hm : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hu : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hi with hmono | hanti
  · exact lt_asymm h₂ (hmono hl hm (by linarith))
  · exact lt_asymm h₁ (hanti hm hu hr)

/-- Characterisation (canonical orientation): the reversed orientation `(e, !positive e)` of an
edge breaks the positivity law at some interior time (at `1/2`: the chart, times its sign, would
have a strict local minimum along the injective edge). -/
theorem not_isPositive_rev {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (e : cell (univ : Set M.M) 1) :
    ¬ ∀ (τ : unitInterval), (0 : ℝ) < τ → (τ : ℝ) < 1 → ∀ᶠ s in 𝓝[>] τ,
      0 < (((M.orientation.sign (OrientedEdge.path (e, !t.positive e) τ) : ℤˣ) : ℤ) : ℝ) *
        (extChartAt (𝓡 1) (OrientedEdge.path (e, !t.positive e) τ)
            (OrientedEdge.path (e, !t.positive e) s) 0 -
          extChartAt (𝓡 1) (OrientedEdge.path (e, !t.positive e) τ)
            (OrientedEdge.path (e, !t.positive e) τ) 0) := by
  intro hrev
  let f : ℝ → M.M := fun r => map 1 e (fun _ => r)
  let p : M.M := f 0
  let c : ℝ := ((M.orientation.sign p : ℤˣ) : ℤ)
  let G : ℝ → ℝ := fun r => c * extChartAt (𝓡 1) p (f r) 0
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : half < 1 := by rw [← Subtype.coe_lt_coe]; norm_num [half]
  have hlaw : ∀ d : Bool, (∀ᶠ s in 𝓝[>] half,
      0 < (((M.orientation.sign (OrientedEdge.path (e, d) half) : ℤˣ) : ℤ) : ℝ) *
        (extChartAt (𝓡 1) (OrientedEdge.path (e, d) half) (OrientedEdge.path (e, d) s) 0 -
          extChartAt (𝓡 1) (OrientedEdge.path (e, d) half)
            (OrientedEdge.path (e, d) half) 0)) →
      ∃ u : ℝ, 1 / 2 < u ∧ ∀ s : ℝ, 1 / 2 < s → s < u →
        G 0 < G (2 * (bif d then s else 1 - s) - 1) := by
    intro d hd
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hhalf).1 hd
    refine ⟨u, hu, fun s hs hsu => ?_⟩
    have hs1 : s ≤ 1 := (hsu.trans_le u.2.2).le
    have := hsub (show (⟨s, by linarith, hs1⟩ : unitInterval) ∈ Ioo half u from ⟨hs, hsu⟩)
    have hp : OrientedEdge.path (C := (univ : Set M.M)) (e, d) half = p := by
      rw [path_eq_map]
      cases d <;> norm_num [half, p, f]
    simp only [mem_ofPred_eq, hp] at this
    rw [path_eq_map] at this
    show c * _ < c * _
    rw [← sub_pos, ← mul_sub]
    exact this
  obtain ⟨u₁, hu₁, h₁⟩ := hlaw _ (t.isPositive e half (by norm_num [half]) (by norm_num [half]))
  obtain ⟨u₂, hu₂, h₂⟩ := hlaw _ (hrev half (by norm_num [half]) (by norm_num [half]))
  have hfc : ContinuousOn f (Icc (-1) 1) := by
    refine (RelCWComplex.continuousOn 1 e).comp (continuous_pi fun _ => continuous_id).continuousOn
      fun r hr => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ => by rw [Real.norm_eq_abs, abs_le]; exact hr
  have hf0 : ContinuousAt f 0 := hfc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf0.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 1) p).mem_nhds (mem_extChartAt_source p)))
  let δ : ℝ := min (min (u₁ - 1 / 2) (u₂ - 1 / 2)) (min (ε / 2) (1 / 2))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by norm_num))
  have hδ₁ : δ ≤ u₁ - 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ u₂ - 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsrc : ∀ r ∈ Icc (-δ) δ, f r ∈ (extChartAt (𝓡 1) p).source := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hsub : Icc (-δ) δ ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hc0 : c ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero _)
  have hGc : ContinuousOn G (Icc (-δ) δ) := by
    refine continuousOn_const.mul ?_
    exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn
      ((continuousOn_extChartAt p).comp (hfc.mono hsub) hsrc)
  have hGi : InjOn G (Icc (-δ) δ) := by
    intro r₁ hr₁ r₂ hr₂ hG
    have h0 : extChartAt (𝓡 1) p (f r₁) 0 = extChartAt (𝓡 1) p (f r₂) 0 :=
      mul_left_cancel₀ hc0 hG
    have hch : extChartAt (𝓡 1) p (f r₁) = extChartAt (𝓡 1) p (f r₂) := by
      ext i
      rw [Subsingleton.elim i 0]
      exact h0
    have hff := (extChartAt (𝓡 1) p).injOn (hsrc r₁ hr₁) (hsrc r₂ hr₂) hch
    refine (map_one_inj ?_ ?_ hff).2 <;> rw [abs_lt]
    · constructor <;> linarith [hr₁.1, hr₁.2]
    · constructor <;> linarith [hr₂.1, hr₂.2]
  have hs : 1 / 2 < 1 / 2 + δ / 2 := by linarith
  have hA := h₁ _ hs (by linarith)
  have hB := h₂ _ hs (by linarith)
  have e₁ : 2 * (1 / 2 + δ / 2) - 1 = δ := by ring
  have e₂ : 2 * (1 - (1 / 2 + δ / 2)) - 1 = -δ := by ring
  generalize t.positive e = b at hA hB
  cases b <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false, e₁,
    e₂] at hA hB
  · exact not_local_min_of_injOn hδ hGc hGi hB hA
  · exact not_local_min_of_injOn hδ hGc hGi hA hB

/-- Characterisation: for a fixed CW structure the canonical orientation is unique. -/
theorem trivialization_positive_unique {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t t' : M.Trivialization) : t.positive = t'.positive := by
  funext e
  by_contra hne
  have h' : t'.positive e = !t.positive e := by
    cases hb : t.positive e <;> cases hb' : t'.positive e <;> simp_all
  exact not_isPositive_rev t e fun τ h0 h1 => h' ▸ t'.isPositive e τ h0 h1

section Inhabitants

/-- Flag data of the cylinder `S¹ × [0, 1]` with the `2 × 1` lattice: two vertices on each
boundary circle, the incoming edges `a₀, a₁` (bottom circle), the outgoing edges `b₀, b₁` (top
circle), the interior edges `v₀, v₁` (the vertical segments) and the two square faces `c = 0, 1`.
Face `c` has the sides `a_c`, `v_{c+1}` (slot `0`), `b_c`, `v_c` (slot `1`); every slot is used
once. -/
def cylinderData : FlagData 2 2 2 where
  Cell := Fin 2
  sides _ := 4
  flag := Equiv.ofBijective
    (fun p : Σ _ : Fin 2, Fin 4 => (![Sum.inl p.1, Sum.inr (Sum.inl (p.1 + 1, 0)),
      Sum.inr (Sum.inr p.1), Sum.inr (Sum.inl (p.1, 1))] : Fin 4 → Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ Fin 2)
      p.2)
    (by decide)

/-- Characterisation on the model: the eight slots of the `2 × 1` lattice, `2 + 2 · 2 + 2`. -/
theorem cylinderData_sum_sides : ∑ c, cylinderData.sides c = 2 + 2 * 2 + 2 :=
  flagData_sum_sides cylinderData

/-- Every module over the zero ring `PUnit` is trivial. -/
theorem subsingleton_of_module_punit (M : Type*) [AddCommMonoid M] [Module PUnit M] :
    Subsingleton M :=
  Module.subsingleton PUnit M

/-- The submodules of a module over the zero ring form a singleton lattice. -/
theorem subsingleton_submodule_punit (M : Type*) [AddCommMonoid M] [Module PUnit M] :
    Subsingleton (Submodule PUnit M) :=
  (Submodule.subsingleton_iff PUnit).2 (Module.subsingleton PUnit M)

attribute [local instance] subsingleton_of_module_punit subsingleton_submodule_punit

/-- Degenerate carrier: the zero ring `PUnit`, graded by the trivial group (one piece, `⊤`). -/
def zeroGrading : Unit → Submodule PUnit PUnit := fun _ => ⊤

/-- The zero ring is a (trivially graded) π-algebra for the trivial group. -/
theorem zeroGrading_isGroupGraded : IsGroupGradedAlgebra zeroGrading where
  independent := fun i => by
    rw [Subsingleton.elim (zeroGrading i) ⊥]
    exact disjoint_bot_left
  iSup_eq_top := Subsingleton.elim _ _
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  projective := fun α => by
    have := Module.Free.of_subsingleton' PUnit (zeroGrading α)
    infer_instance
  finite := fun _ => inferInstance

/-- Degenerate case: the zero ring is a biangular algebra for the trivial group (every trace and
every pairing lives in a trivial module). -/
theorem zeroBiangular : IsBiangularAlgebra zeroGrading where
  toIsGroupGradedAlgebra := zeroGrading_isGroupGraded
  trace_eq := fun _ _ => Subsingleton.elim _ _
  isPerfPair := fun _ =>
    { bijective_left := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      bijective_right :=
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }

/-- `π₁` of the point is trivial (`Unit` is contractible, hence simply connected). -/
def fundamentalGroupUnitMulEquiv (u : Unit) : FundamentalGroup Unit u ≃* Unit := by
  have := uniqueOfSubsingleton (1 : FundamentalGroup Unit u)
  exact MulEquiv.ofUnique

/-- The point is a `K(1, 1)` (as in `Canon.AlgebraicTopology.EilenbergMacLane.KG1.Sanity`). -/
theorem isEilenbergMacLaneOne_unit : IsEilenbergMacLaneOne Unit Unit where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv x := ⟨fundamentalGroupUnitMulEquiv x⟩
  exists_contractible_cover :=
    ⟨Unit, inferInstance, id, .of_discreteTopology id, inferInstance⟩

/-- `π₁(pt, pt)ᵐᵒᵖ ≅ 1`, the identification a lattice HQFT over the point carries. -/
def fundamentalGroupUnitOpMulEquiv : (FundamentalGroup Unit ())ᵐᵒᵖ ≃* Unit := by
  have := uniqueOfSubsingleton (1 : FundamentalGroup Unit ())
  exact MulEquiv.ofUnique

variable (Y : Type) [TopologicalSpace Y] (y : Y) (m : ℕ) (R : Type) [CommRing R]

/-- The trivial HQFT: `A_M = R`, all `f_#` and `τ(W)` the identity (as in
`Canon.AlgebraicTopology.HQFT.Basic.Sanity`, not imported). -/
def trivialHQFT : HQFT.{0} Y y m R where
  space _ := ModuleCat.of R R
  act _ := LinearEquiv.refl R R
  τ _ := LinearMap.id
  projective _ := inferInstanceAs (Module.Projective R R)
  finite _ := inferInstanceAs (Module.Finite R R)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ := (TensorProduct.lid R R).symm
  tensorIso_natural _ _ _ _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_id, LinearMap.id_comp]
  tensorIso_swap _ _ _ _ := by ext; simp
  tensorIso_assoc _ _ _ _ _ _ _ := by ext; simp
  unitIso _ _ := LinearEquiv.refl R R
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.lid_symm_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply, TensorProduct.rid_tmul, one_smul, LinearEquiv.refl_symm]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.lid_symm_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one, LinearEquiv.refl_symm]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [LinearMap.comp_id, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_comp]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy _ _ _ _ _ _ _ _ _ := rfl

/-- It shows the fields are jointly satisfiable and
clears nothing else. -/
def zeroLatticeHQFT : LatticeHQFT.{0} zeroBiangular Unit () where
  toHQFT := trivialHQFT Unit () 1 PUnit
  isEilenbergMacLaneOne := isEilenbergMacLaneOne_unit
  fundamentalGroupEquiv := fundamentalGroupUnitOpMulEquiv
  stateMap := by intros; exact 0
  stateMap_injective := by intros; exact fun _ _ _ => Subsingleton.elim _ _
  range_stateMap := by intros; exact Subsingleton.elim _ _
  stateMap_τ := by intros; exact LinearMap.ext fun _ => Subsingleton.elim _ _
  stateMap_empty := by intros; exact Subsingleton.elim _ _
  stateMap_tensor := by
    intros
    exact LinearMap.ext fun _ => (Module.subsingleton PUnit.{1} _).elim _ _

end Inhabitants

end LatticeSanity

namespace Given_9d5b986f

namespace GivenExample

open HQFT Topology.CWComplex in
def target : Prop :=
  ∃ (M : XManifold.{0} (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) 1)
    (_ : Topology.CWComplex (Set.univ : Set M.M)) (t : M.Trivialization)
    (e : M.M ≃ₜ AddCircle (1 : ℝ)),
    (∀ m, M.charMap m = e m) ∧ M.basepoints = {e.symm 0} ∧ t.k = 1

end GivenExample

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sol

abbrev T := AddCircle (1 : ℝ)
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- linear homeo -/
def L : E1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

lemma L_symm_apply_zero (r : ℝ) : (L.symm r) 0 = r := rfl

/-- base chart -/
def ψ : OpenPartialHomeomorph T ℝ := (AddCircle.openPartialHomeomorphCoe (1:ℝ) (-1/2)).symm

lemma ψ_source : ψ.source = {(↑(-1/2 : ℝ) : T)}ᶜ := rfl
lemma ψ_target : ψ.target = Ioo (-1/2 : ℝ) (-1/2 + 1) := rfl

lemma coe_ψ (z : T) : (↑(ψ z) : T) = z := AddCircle.coe_equivIco

lemma ψ_coe {t : ℝ} (ht : t ∈ Ioo (-1/2 : ℝ) (-1/2 + 1)) : ψ (↑t : T) = t :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) (-1/2)).left_inv ht

def shift (x : T) : T ≃ₜ T where
  toFun y := y - x
  invFun z := z + x
  left_inv y := sub_add_cancel y x
  right_inv z := add_sub_cancel_right z x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def chart (x : T) : OpenPartialHomeomorph T E1 :=
  ((shift x).toOpenPartialHomeomorph.trans ψ).trans
    L.symm.toHomeomorph.toOpenPartialHomeomorph

lemma chart_apply (x y : T) : chart x y = L.symm (ψ (y - x)) := rfl
lemma chart_symm_apply (x : T) (v : E1) : (chart x).symm v = (↑(L v) : T) + x := rfl
lemma mem_chart_source_iff (x y : T)  : y ∈ (chart x).source ↔ y - x ∈ ψ.source := by
  simp [chart, shift]

lemma ψ_coe_add_eventually (a : T) (t₁ : ℝ) (h : ((t₁ : T) + a : T) ∈ ψ.source) :
    ∀ᶠ t : ℝ in 𝓝 t₁, ψ ((t : T) + a) = t + (ψ ((t₁ : T) + a) - t₁) := by
  set c : ℝ := ψ ((t₁ : T) + a) - t₁ with hc
  have hca : (↑c : T) = a := by
    rw [hc, AddCircle.coe_sub, coe_ψ]; abel
  have h1 : t₁ + c ∈ Ioo (-1/2 : ℝ) (-1/2 + 1) := by
    have := ψ.map_source h
    rw [ψ_target] at this
    rw [hc]; convert this using 1; ring
  have h2 : ∀ᶠ t in 𝓝 t₁, t + c ∈ Ioo (-1/2 : ℝ) (-1/2 + 1) :=
    (continuous_id.add continuous_const).continuousAt.eventually (isOpen_Ioo.mem_nhds h1)
  filter_upwards [h2] with t ht
  rw [← hca, ← AddCircle.coe_add, ψ_coe ht]

lemma chart_trans_eventually (x y : T) (v₁ : E1)
    (hv : v₁ ∈ ((chart x).symm.trans (chart y)).source) :
    ∃ c : E1, ∀ᶠ v in 𝓝 v₁, ((chart x).symm.trans (chart y)) v = v + c := by
  have hv2 : (↑(L v₁) : T) + (x - y) ∈ ψ.source := by
    have := hv.2
    rw [mem_preimage, mem_chart_source_iff] at this
    convert this using 1
    show _ = (↑(L v₁) : T) + x - y
    abel
  refine ⟨L.symm (ψ (↑(L v₁) + (x - y)) - L v₁), ?_⟩
  have := (L.continuous.tendsto v₁).eventually (ψ_coe_add_eventually (x - y) (L v₁) hv2)
  filter_upwards [this] with v hv
  show L.symm (ψ ((↑(L v) : T) + x - y)) = _
  rw [add_sub_assoc, hv, map_add, L.symm_apply_apply]

lemma zero_mem_ψ_source : (0 : T) ∈ ψ.source :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) (-1/2)).map_source (x := 0)
    ⟨by norm_num, by norm_num⟩

instance chartedSpaceT : ChartedSpace E1 T where
  atlas := range chart
  chartAt := chart
  mem_chart_source x := by
    rw [mem_chart_source_iff, sub_self]
    exact zero_mem_ψ_source
  chart_mem_atlas x := mem_range_self x

instance isManifoldT : IsManifold (𝓡 1) ∞ T := by
  refine isManifold_of_contDiffOn (𝓡 1) ∞ T ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  intro v₁ hv₁
  obtain ⟨c, hc⟩ := chart_trans_eventually x y v₁ hv₁.1
  have : ContDiffAt ℝ ∞ (fun v : E1 => v + c) v₁ := contDiffAt_id.add contDiffAt_const
  exact (this.congr_of_eventuallyEq hc).contDiffWithinAt

lemma tangentCoordChange_eq_id (x y : T) (hy : y ∈ (chart x).source) :
    tangentCoordChange (𝓡 1) x y y = ContinuousLinearMap.id ℝ E1 := by
  rw [tangentCoordChange_def]
  have hmem : chart x y ∈ ((chart x).symm.trans (chart y)).source := by
    refine ⟨(chart x).map_source hy, ?_⟩
    show (chart x).symm (chart x y) ∈ (chart y).source
    rw [(chart x).left_inv hy]
    exact mem_chart_source E1 y
  obtain ⟨c, hc⟩ := chart_trans_eventually x y (chart x y) hmem
  have hr : range (𝓡 1) = univ := (𝓡 1).range_eq_univ
  rw [hr, fderivWithin_univ]
  show fderiv ℝ (fun v : E1 => ((chart x).symm.trans (chart y)) v) (chart x y) = _
  rw [Filter.EventuallyEq.fderiv_eq hc]
  simp

def orientT : HQFT.ManifoldOrientation (𝓡 1) T where
  sign := fun _ => 1
  eventually_coherent := by
    intro x
    have : ∀ᶠ y in 𝓝 x, y ∈ (chart x).source :=
      (chart x).open_source.mem_nhds (mem_chart_source E1 x)
    filter_upwards [this] with y hy
    rw [tangentCoordChange_eq_id x y hy]
    simp

/-- second base chart, for the 1-cell -/
def ψ₀ : OpenPartialHomeomorph T ℝ := (AddCircle.openPartialHomeomorphCoe (1:ℝ) 0).symm

lemma coe_ψ₀ (z : T) : (↑(ψ₀ z) : T) = z := AddCircle.coe_equivIco
lemma ψ₀_coe {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (0 + 1)) : ψ₀ (↑t : T) = t :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) 0).left_inv ht
lemma coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (0 + 1)) : (↑t : T) ∈ ({(0 : T)}ᶜ : Set T) :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) 0).map_source ht

lemma abs_lt_of_mem_ball {u : Fin 1 → ℝ} (hu : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1) : |u 0| < 1 := by
  have := (pi_norm_lt_iff zero_lt_one).1 (mem_ball_zero_iff.1 hu) 0
  simpa using this

lemma mem_ball_of_abs_lt {r : ℝ} (hr : |r| < 1) : (fun _ : Fin 1 => r) ∈ Metric.ball (0 : Fin 1 → ℝ) 1 :=
  mem_ball_zero_iff.2 ((pi_norm_lt_iff zero_lt_one).2 fun _ => by simpa using hr)

def map1 : PartialEquiv (Fin 1 → ℝ) T where
  toFun u := (((u 0 + 1) / 2 : ℝ) : T)
  invFun z := fun _ => 2 * (ψ₀ z) - 1
  source := Metric.ball 0 1
  target := {(0:T)}ᶜ
  map_source' u hu := by
    have := abs_lt.1 (abs_lt_of_mem_ball hu)
    exact coe_ne_zero ⟨by linarith, by linarith⟩
  map_target' z hz := by
    have h : ψ₀ z ∈ Ioo (0 : ℝ) (0 + 1) := ψ₀.map_source hz
    exact mem_ball_of_abs_lt (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  left_inv' u hu := by
    have := abs_lt.1 (abs_lt_of_mem_ball hu)
    funext i
    rw [Subsingleton.elim i 0, ψ₀_coe ⟨by linarith, by linarith⟩]
    ring
  right_inv' z hz := by
    have : (2 * ψ₀ z - 1 + 1) / 2 = ψ₀ z := by ring
    show (((2 * ψ₀ z - 1 + 1) / 2 : ℝ) : T) = z
    rw [this]; exact coe_ψ₀ z

def map0 : PartialEquiv (Fin 0 → ℝ) T where
  toFun _ := 0
  invFun _ := 0
  source := Metric.ball 0 1
  target := {0}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' u _ := Subsingleton.elim _ _
  right_inv' z hz := hz.symm

def cellT (n : ℕ) : Type := PLift (n < 2)

instance (n : ℕ) : Subsingleton (cellT n) := ⟨fun a b => by cases a; cases b; rfl⟩

def mapT : (n : ℕ) → cellT n → PartialEquiv (Fin n → ℝ) T
  | 0, _ => map0
  | 1, _ => map1
  | (n+2), i => absurd i.down (by omega)

lemma map1_image_ball : map1 '' Metric.ball 0 1 = {(0:T)}ᶜ := map1.image_source_eq_target

lemma map0_image (s : Set (Fin 0 → ℝ)) : map0 '' s ⊆ {(0:T)} := by
  rintro _ ⟨u, -, rfl⟩; rfl

lemma map1_sphere {u : Fin 1 → ℝ} (hu : u ∈ Metric.sphere (0 : Fin 1 → ℝ) 1) : map1 u = 0 := by
  have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have h2 : |u 0| = 1 := by
    apply le_antisymm
    · rw [← h1]; exact norm_le_pi_norm u 0
    · rw [← h1, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; rw [Subsingleton.elim i 0]; exact le_of_eq (Real.norm_eq_abs _)
  show (((u 0 + 1) / 2 : ℝ) : T) = 0
  rcases (abs_eq zero_le_one).1 h2 with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

instance cwT : Topology.CWComplex (univ : Set T) :=
  Topology.CWComplex.mkFinite univ cellT mapT
    (eventually_atTop.2 ⟨2, fun n hn => ⟨fun h => absurd h.down (by omega)⟩⟩)
    (fun n => Finite.of_subsingleton)
    (fun n i => match n, i with
      | 0, _ => rfl
      | 1, _ => rfl
      | (n+2), i => absurd i.down (by omega))
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => ((AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop)).continuousOn
      | (n+2), i => absurd i.down (by omega))
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_pi.2 fun _ =>
          (continuousOn_const.mul ψ₀.continuousOn).sub continuousOn_const
      | (n+2), i => absurd i.down (by omega))
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      match n, i, m, j, hne with
      | 0, i, 0, j, hne => exact absurd (by rw [Subsingleton.elim i j]) hne
      | 1, i, 1, j, hne => exact absurd (by rw [Subsingleton.elim i j]) hne
      | 0, i, 1, j, _ =>
        show Disjoint (map0 '' Metric.ball 0 1) (map1 '' Metric.ball 0 1)
        rw [map1_image_ball]
        exact disjoint_compl_right.mono_left (map0_image _)
      | 1, i, 0, j, _ =>
        show Disjoint (map1 '' Metric.ball 0 1) (map0 '' Metric.ball 0 1)
        rw [map1_image_ball]
        exact disjoint_compl_left.mono_right (map0_image _)
      | (n+2), i, _, _, _ => exact absurd i.down (by omega)
      | _, _, (m+2), j, _ => exact absurd j.down (by omega))
    (fun n i => match n, i with
      | 0, _ => fun u hu => by
          have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
          rw [Subsingleton.elim u 0, norm_zero] at h1
          exact absurd h1 zero_ne_one
      | 1, _ => fun u hu =>
          mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion.2 ⟨⟨by decide⟩, 0, by simp, (map1_sphere hu).symm⟩⟩
      | (n+2), i => absurd i.down (by omega))
    (eq_univ_of_forall fun z => by
      by_cases hz : z = 0
      · exact mem_iUnion₂.2 ⟨0, ⟨by decide⟩, 0, by simp, hz.symm⟩
      · exact mem_iUnion₂.2 ⟨1, ⟨by decide⟩, map1.symm z,
          Metric.ball_subset_closedBall (map1.map_target hz), map1.right_inv hz⟩)

open HQFT Topology.CWComplex

def PT : PointedClosedManifold.{0} 1 where
  M := T
  orientation := orientT
  basepoints := {0}
  existsUnique_basepoint m :=
    ⟨0, ⟨rfl, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩,
      fun p hp => hp.1⟩

def MT : XManifold.{0} T (0 : T) 1 where
  toPointedClosedManifold := PT
  charMap := ContinuousMap.id T
  charMap_basepoint _ hp := hp

lemma vertices_eq (v : vertices (univ : Set T)) : (v : T) = 0 := by
  obtain ⟨i, u, -, hu⟩ := mem_iUnion.1 v.2
  exact hu.symm

lemma zero_mem_vertices : (0 : T) ∈ vertices (univ : Set T) :=
  mem_iUnion.2 ⟨⟨by decide⟩, 0, by simp, rfl⟩

lemma edgeTraversal_apply (e : cell (univ : Set T) 1) (s : unitInterval) :
    edgeTraversal e s = ((s : ℝ) : T) := by
  show (((2 * (s : ℝ) - 1 + 1) / 2 : ℝ) : T) = _
  congr 1; ring

lemma hvT (v : vertices (univ : Set T)) : (ContinuousMap.id T) v = 0 := vertices_eq v

/-- the loop class of an oriented edge -/
def loopT (ε : OrientedEdge (univ : Set T)) : FundamentalGroup T (0 : T) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((ε.path.map (ContinuousMap.id T).continuous).cast (hvT ε.src).symm (hvT ε.tgt).symm))

lemma loopT_rev_true (e : cell (univ : Set T) 1) :
    loopT (OrientedEdge.rev (e, true)) = (loopT (e, true))⁻¹ := by
  rfl

lemma loopT_rev (ε : OrientedEdge (univ : Set T)) : loopT ε.rev = (loopT ε)⁻¹ := by
  obtain ⟨e, b⟩ := ε
  cases b
  · show loopT (e, true) = (loopT (e, false))⁻¹
    have h : loopT (e, false) = (loopT (e, true))⁻¹ := loopT_rev_true e
    rw [h, inv_inv]
  · exact loopT_rev_true e

def sysT : PiSystem (univ : Set T) (FundamentalGroup T (0 : T))ᵐᵒᵖ where
  toFun ε := MulOpposite.op (loopT ε)
  map_rev ε := by rw [loopT_rev, MulOpposite.op_inv]
  prod_boundary Δ := absurd Δ.down (by decide)

lemma ψ_zero : ψ (0 : T) = 0 := ψ_coe (t := 0) ⟨by norm_num, by norm_num⟩

lemma isPositiveT (e : cell (univ : Set T) 1) (t : unitInterval) (_h0 : (0 : ℝ) < t)
    (_h1 : (t : ℝ) < 1) :
    ∀ᶠ s in 𝓝[>] t,
      0 < (((orientT.sign (OrientedEdge.path (e, true) t) : ℤˣ) : ℤ) : ℝ) *
        (extChartAt (𝓡 1) (OrientedEdge.path (e, true) t)
            (OrientedEdge.path (e, true) s) 0 -
          extChartAt (𝓡 1) (OrientedEdge.path (e, true) t)
            (OrientedEdge.path (e, true) t) 0) := by
  have h2 : ∀ᶠ s : unitInterval in 𝓝[>] t, (s : ℝ) < t + 1/2 :=
    ((continuous_subtype_val.tendsto t).eventually (gt_mem_nhds (by linarith))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with s hs hts
  have hts' : (t : ℝ) < s := hts
  show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * ((chart (edgeTraversal e t) (edgeTraversal e s)) 0
    - (chart (edgeTraversal e t) (edgeTraversal e t)) 0)
  rw [edgeTraversal_apply, edgeTraversal_apply, chart_apply, chart_apply, sub_self,
    L_symm_apply_zero, L_symm_apply_zero, ← AddCircle.coe_sub,
    ψ_coe ⟨by linarith, by linarith⟩, ψ_zero]
  simp only [Units.val_one, Int.cast_one, one_mul, sub_zero]
  linarith

lemma isCWDecompositionT : @XManifold.IsCWDecomposition T _ 0 1 MT cwT :=
  @XManifold.IsCWDecomposition.mk T _ 0 1 MT cwT (fun Δ => absurd Δ.down (by decide))
    (by rintro _ rfl; exact zero_mem_vertices)

lemma isCharacteristicT : @XManifold.IsCharacteristic T _ 0 1 MT cwT sysT :=
  ⟨ContinuousMap.id T, ⟨hvT, fun _ => rfl⟩, ContinuousMap.HomotopicRel.refl _⟩

def edgeT : Fin 1 ≃ cell (univ : Set T) 1 :=
  ⟨fun _ => ⟨by decide⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim (α := cellT 1) _ _⟩

def trivT : @XManifold.Trivialization T _ 0 MT cwT :=
  @XManifold.Trivialization.mk T _ 0 MT cwT isCWDecompositionT sysT isCharacteristicT 1 edgeT
    (fun _ => true) isPositiveT

end Sol

namespace GivenExample

theorem solution : GivenExample.target :=
  ⟨Sol.MT, Sol.cwT, Sol.trivT, Homeomorph.refl Sol.T, fun _ => rfl, rfl, rfl⟩

end GivenExample

end

end Given_9d5b986f

