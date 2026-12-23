import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The evaluation pairing of generic fibres

For a module `E` with frames and a line bundle `N` on an integral scheme, the evaluation
`E ⊗ (E^∨ ⊗ N) → N` gives a pairing of generic fibres, perfect on both sides, and the stalks of
`E` and of `E^∨ ⊗ N` are the vectors it carries, against the stalk of the other, into that of `N`.

## Main definitions

* `CurveBridge.fibrePairing`.

## Main results

* `CurveBridge.fibrePairing_toFibre`, `CurveBridge.bijective_fibrePairing`,
  `CurveBridge.bijective_flip_fibrePairing`, `CurveBridge.mem_stalkSubgroup_iff_fibrePairing`,
  `CurveBridge.mem_stalkSubgroup_iff_fibrePairing_flip`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (sectionRes resRing functionals tmul tensorObj dual dualEvalTwist)

variable {X : Scheme.{u}} {E N : X.Modules}

namespace IsFrame

variable {ι : Type*} [Fintype ι] {U : X.Opens} {e : ι → Γ(E, U)}

/-- The frame of the dual twisted by a line, from frames of both. -/
theorem dualTwist (he : IsFrame E e) {η : Γ(N, U)} (hη : IsFrame N fun _ : Fin 1 ↦ η) :
    IsFrame (tensorObj (dual E) N) fun i ↦
      Scheme.Modules.tmul (show Γ(dual E, U) from he.dualFrame i) η :=
  (he.isFrame_dualFrame.tmul hη).reindex (Equiv.prodUnique ι (Fin 1)).symm

end IsFrame

/-- The evaluation on a pair of sections. -/
def evalSection (E N : X.Modules) (U : X.Opens) :
    Γ(tensorObj (dual E) N, U) →ₗ[Γ(X, U)] Γ(E, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  LinearMap.mk₂ Γ(X, U) (fun t m ↦ (dualEvalTwist E N).app U (tmul m t))
    (fun t t' m ↦ by rw [Scheme.Modules.tmul_add_right, map_add])
    (fun r t m ↦ by rw [Scheme.Modules.tmul_smul_right, Scheme.Modules.Hom.app_smul])
    (fun t m m' ↦ by rw [Scheme.Modules.add_tmul_left, map_add])
    (fun r t m ↦ by rw [Scheme.Modules.smul_tmul_left, Scheme.Modules.Hom.app_smul])

/-- The evaluation commutes with restriction. -/
theorem sectionRes_evalSection {U V : X.Opens} (h : V ≤ U) (t : Γ(tensorObj (dual E) N, U))
    (m : Γ(E, U)) :
    sectionRes N h (evalSection E N U t m) =
      evalSection E N V (sectionRes _ h t) (sectionRes E h m) := by
  refine (ConcreteCategory.congr_hom ((dualEvalTwist E N).mapPresheaf.naturality (homOfLE h).op)
    (tmul m t)).symm.trans ?_
  exact congrArg ((dualEvalTwist E N).app V) (Scheme.Modules.res_tmul h m t)

/-- The evaluation on the members of a frame and of the frame of the twisted dual. -/
theorem IsFrame.evalSection_dualTwist {ι : Type*} [Fintype ι] [DecidableEq ι] {U : X.Opens}
    {e : ι → Γ(E, U)} (he : IsFrame E e) (η : Γ(N, U)) (i j : ι) :
    evalSection E N U (Scheme.Modules.tmul (show Γ(dual E, U) from he.dualFrame i) η) (e j) =
      if j = i then η else 0 := by
  refine (dualEvalTwist_app_tmul E N (e j) (he.dualFrame i) η).trans ?_
  have h := he.dualFrame_apply i j ⟨U, le_rfl⟩
  rw [show sectionRes E (le_refl U) (e j) = e j from
    ConcreteCategory.congr_hom (E.presheaf.map_id (op U)) (e j)] at h
  rw [h, ite_smul, one_smul, zero_smul]

variable [AlgebraicGeometry.IsIntegral X]

/-- Frames of both modules on one open around a point. -/
theorem exists_frames_at (hE : HasFrames E) (hN : HasFrames N)
    (hN1 : finrank X.functionField (GenericFibre N) = 1) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (e : Fin n → Γ(E, U)) (η : Γ(N, U)),
      IsFrame E e ∧ IsFrame N fun _ : Fin 1 ↦ η := by
  obtain ⟨A, hA, n, e, he⟩ := hE x
  obtain ⟨B, hB, m, c, hc⟩ := hN x
  have : Nonempty B := ⟨⟨_, hB⟩⟩
  obtain rfl : m = 1 := by
    rw [← hN1, Module.finrank_eq_card_basis hc.fibreBasis, Fintype.card_fin]
  refine ⟨A ⊓ B, ⟨hA, hB⟩, n, _, sectionRes N inf_le_right (c 0), he.restrict inf_le_left, ?_⟩
  convert hc.restrict (inf_le_right : A ⊓ B ≤ B) using 2 with i
  rw [Subsingleton.elim i 0]

/-- The twisted dual has frames. -/
theorem hasFrames_dualTwist (hE : HasFrames E) (hN : HasFrames N)
    (hN1 : finrank X.functionField (GenericFibre N) = 1) : HasFrames (tensorObj (dual E) N) := by
  intro x
  obtain ⟨U, hU, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 x
  exact ⟨U, hU, n, _, he.dualTwist hη⟩

/-- There is a pairing of generic fibres which is the evaluation on sections. -/
theorem exists_fibrePairing (hE : HasFrames E) (hN : HasFrames N)
    (hN1 : finrank X.functionField (GenericFibre N) = 1) :
    ∃ β : GenericFibre (tensorObj (dual E) N) →ₗ[X.functionField]
        GenericFibre E →ₗ[X.functionField] GenericFibre N,
      ∀ (U : X.Opens) [Nonempty U] (t : Γ(tensorObj (dual E) N, U)) (m : Γ(E, U)),
        β (toFibre _ U t) (toFibre E U m) = toFibre N U (evalSection E N U t m) := by
  classical
  obtain ⟨B, hB, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 (genericPoint X)
  have : Nonempty B := ⟨⟨_, hB⟩⟩
  let β := (he.dualTwist hη).fibreBasis.constr X.functionField fun i ↦
    he.fibreBasis.constr X.functionField fun j ↦ if j = i then toFibre N B η else 0
  refine ⟨β, fun U _ t m ↦ ?_⟩
  have : Nonempty (U ⊓ B : X.Opens) := ⟨⟨_, genericPoint_mem U, hB⟩⟩
  have hle : U ⊓ B ≤ B := inf_le_right
  obtain ⟨c, hc⟩ := ((he.dualTwist hη) _ hle).2 (sectionRes _ (inf_le_left : U ⊓ B ≤ U) t)
  obtain ⟨a, ha⟩ := (he _ hle).2 (sectionRes E (inf_le_left : U ⊓ B ≤ U) m)
  rw [← toFibre_res (inf_le_left : U ⊓ B ≤ U) t, ← toFibre_res (inf_le_left : U ⊓ B ≤ U) m,
    ← toFibre_res (inf_le_left : U ⊓ B ≤ U) (evalSection E N U t m)]
  change β (toFibre _ _ (sectionRes _ _ t)) (toFibre _ _ (sectionRes E _ m)) =
    toFibre N _ (sectionRes N _ (evalSection E N U t m))
  rw [sectionRes_evalSection, ← hc, ← ha, IsFrame.toFibre_frameMap, IsFrame.toFibre_frameMap]
  simp only [frameMap, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← IsFrame.fibreBasis_apply he, ← IsFrame.fibreBasis_apply (he.dualTwist hη)]
  simp only [β, Basis.constr_basis, toFibre_smul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
    congrArg _ ?_)
  rw [← sectionRes_evalSection, he.evalSection_dualTwist, toFibre_res]
  split_ifs <;> simp

/-- The pairing of generic fibres given by the evaluation. -/
def fibrePairing (hE : HasFrames E) (hN : HasFrames N)
    (hN1 : finrank X.functionField (GenericFibre N) = 1) :
    GenericFibre (tensorObj (dual E) N) →ₗ[X.functionField]
      GenericFibre E →ₗ[X.functionField] GenericFibre N :=
  (exists_fibrePairing hE hN hN1).choose

variable (hE : HasFrames E) (hN : HasFrames N)
  (hN1 : finrank X.functionField (GenericFibre N) = 1)

/-- On sections the pairing is the evaluation. -/
theorem fibrePairing_toFibre {U : X.Opens} [Nonempty U] (t : Γ(tensorObj (dual E) N, U))
    (m : Γ(E, U)) :
    fibrePairing hE hN hN1 (toFibre _ U t) (toFibre E U m) =
      toFibre N U (evalSection E N U t m) :=
  (exists_fibrePairing hE hN hN1).choose_spec U t m

/-- The pairing in the bases of frames. -/
theorem fibrePairing_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {U : X.Opens} [Nonempty U]
    {e : ι → Γ(E, U)} (he : IsFrame E e) {η : Γ(N, U)} (hη : IsFrame N fun _ : Fin 1 ↦ η)
    (i j : ι) :
    fibrePairing hE hN hN1 ((he.dualTwist hη).fibreBasis i) (he.fibreBasis j) =
      if j = i then hη.fibreBasis 0 else 0 := by
  rw [IsFrame.fibreBasis_apply, IsFrame.fibreBasis_apply, IsFrame.fibreBasis_apply,
    fibrePairing_toFibre, he.evalSection_dualTwist]
  split_ifs <;> simp

/-- Pairing with a member of the frame takes out a coordinate. -/
theorem fibrePairing_apply_basis {ι : Type*} [Fintype ι] {U : X.Opens} [Nonempty U]
    {e : ι → Γ(E, U)} (he : IsFrame E e) {η : Γ(N, U)} (hη : IsFrame N fun _ : Fin 1 ↦ η)
    (v : GenericFibre (tensorObj (dual E) N)) (j : ι) :
    fibrePairing hE hN hN1 v (he.fibreBasis j) =
      (he.dualTwist hη).fibreBasis.repr v j • hη.fibreBasis 0 := by
  classical
  conv_lhs => rw [← (he.dualTwist hη).fibreBasis.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    fibrePairing_basis hE hN hN1 he hη, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- Pairing a member of the frame of the twisted dual takes out a coordinate. -/
theorem fibrePairing_basis_apply {ι : Type*} [Fintype ι] {U : X.Opens} [Nonempty U]
    {e : ι → Γ(E, U)} (he : IsFrame E e) {η : Γ(N, U)} (hη : IsFrame N fun _ : Fin 1 ↦ η)
    (u : GenericFibre E) (i : ι) :
    fibrePairing hE hN hN1 ((he.dualTwist hη).fibreBasis i) u =
      he.fibreBasis.repr u i • hη.fibreBasis 0 := by
  classical
  conv_lhs => rw [← he.fibreBasis.sum_repr u]
  simp only [map_sum, map_smul, fibrePairing_basis hE hN hN1 he hη, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The pairing of generic fibres is perfect on the side of the twisted dual.** -/
theorem bijective_fibrePairing : Function.Bijective (fibrePairing hE hN hN1) := by
  obtain ⟨U, hU, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 (genericPoint X)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  constructor
  · intro v w h
    refine (he.dualTwist hη).fibreBasis.ext_elem fun j ↦
      smul_left_injective X.functionField (hη.fibreBasis.ne_zero 0) ?_
    change _ • _ = _ • _
    rw [← fibrePairing_apply_basis hE hN hN1 he hη, ← fibrePairing_apply_basis hE hN hN1 he hη, h]
  · intro φ
    refine ⟨(he.dualTwist hη).fibreBasis.equivFun.symm fun j ↦
      hη.fibreBasis.repr (φ (he.fibreBasis j)) 0, he.fibreBasis.ext fun j ↦ ?_⟩
    rw [fibrePairing_apply_basis hE hN hN1 he hη, ← Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    simpa using hη.fibreBasis.sum_repr (φ (he.fibreBasis j))

/-- **The pairing of generic fibres is perfect on the side of the module.** -/
theorem bijective_flip_fibrePairing : Function.Bijective (fibrePairing hE hN hN1).flip := by
  obtain ⟨U, hU, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 (genericPoint X)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  constructor
  · intro v w h
    refine he.fibreBasis.ext_elem fun i ↦
      smul_left_injective X.functionField (hη.fibreBasis.ne_zero 0) ?_
    change _ • _ = _ • _
    rw [← fibrePairing_basis_apply hE hN hN1 he hη, ← fibrePairing_basis_apply hE hN hN1 he hη]
    exact LinearMap.congr_fun h _
  · intro φ
    refine ⟨he.fibreBasis.equivFun.symm fun i ↦
      hη.fibreBasis.repr (φ ((he.dualTwist hη).fibreBasis i)) 0,
      (he.dualTwist hη).fibreBasis.ext fun i ↦ ?_⟩
    rw [LinearMap.flip_apply, fibrePairing_basis_apply hE hN hN1 he hη, ← Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    simpa using hη.fibreBasis.sum_repr (φ ((he.dualTwist hη).fibreBasis i))

/-- The pairing carries stalks into stalks. -/
theorem fibrePairing_mem_stalkSubgroup {x : X} {v : GenericFibre (tensorObj (dual E) N)}
    (hv : v ∈ stalkSubgroup (tensorObj (dual E) N) x) {u : GenericFibre E}
    (hu : u ∈ stalkSubgroup E x) : fibrePairing hE hN hN1 v u ∈ stalkSubgroup N x := by
  obtain ⟨A, hA, t, rfl⟩ := mem_stalkSubgroup.mp hv
  obtain ⟨B, hB, m, rfl⟩ := mem_stalkSubgroup.mp hu
  have : Nonempty A := ⟨⟨_, hA⟩⟩
  have : Nonempty B := ⟨⟨_, hB⟩⟩
  have : Nonempty (A ⊓ B : X.Opens) := ⟨⟨_, hA, hB⟩⟩
  rw [← toFibre_res (inf_le_left : A ⊓ B ≤ A) t, ← toFibre_res (inf_le_right : A ⊓ B ≤ B) m,
    fibrePairing_toFibre]
  exact toFibre_mem_stalkSubgroup _ ⟨hA, hB⟩

/-- The stalk of the twisted dual, by the pairing. -/
theorem mem_stalkSubgroup_iff_fibrePairing {x : X}
    {v : GenericFibre (tensorObj (dual E) N)} :
    v ∈ stalkSubgroup (tensorObj (dual E) N) x ↔
      ∀ u ∈ stalkSubgroup E x, fibrePairing hE hN hN1 v u ∈ stalkSubgroup N x := by
  refine ⟨fun hv u hu ↦ fibrePairing_mem_stalkSubgroup hE hN hN1 hv hu, fun h ↦ ?_⟩
  obtain ⟨U, hU, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 x
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  refine ((he.dualTwist hη).mem_stalkSubgroup_iff hU).mpr fun j ↦ ?_
  have hj := h (he.fibreBasis j) (he.fibreBasis_apply j ▸ toFibre_mem_stalkSubgroup (e j) hU)
  rw [fibrePairing_apply_basis hE hN hN1 he hη, hη.mem_stalkSubgroup_iff hU] at hj
  simpa [-IsFrame.fibreBasis_apply] using hj 0

/-- The stalk of the module, by the pairing. -/
theorem mem_stalkSubgroup_iff_fibrePairing_flip {x : X} {u : GenericFibre E} :
    u ∈ stalkSubgroup E x ↔ ∀ v ∈ stalkSubgroup (tensorObj (dual E) N) x,
      fibrePairing hE hN hN1 v u ∈ stalkSubgroup N x := by
  refine ⟨fun hu v hv ↦ fibrePairing_mem_stalkSubgroup hE hN hN1 hv hu, fun h ↦ ?_⟩
  obtain ⟨U, hU, n, e, η, he, hη⟩ := exists_frames_at hE hN hN1 x
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  refine (he.mem_stalkSubgroup_iff hU).mpr fun i ↦ ?_
  have hi := h ((he.dualTwist hη).fibreBasis i)
    ((he.dualTwist hη).fibreBasis_apply i ▸ toFibre_mem_stalkSubgroup _ hU)
  rw [fibrePairing_basis_apply hE hN hN1 he hη, hη.mem_stalkSubgroup_iff hU] at hi
  simpa [-IsFrame.fibreBasis_apply] using hi 0

end ClassicalLanglands.CurveBridge

end
