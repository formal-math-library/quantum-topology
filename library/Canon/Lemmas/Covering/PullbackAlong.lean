/-
The pull-back of a covering map along a continuous map.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The pull-back of a covering map

The fibre product of a covering map `p : W → X` with a continuous map `q : Y → X` is a covering of
`Y` by the first projection, with the fibres of `p`.  When `q` is proper so is the second
projection.

## Main results

* `IsCoveringMap.pullback_fst`: the first projection is a covering map.
* `IsProperMap.pullback_snd`: the second projection is proper.
-/

open Set Topology

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {p : W → X} {q : Y → X}

/-- The first projection of the fibre product with a covering map is a covering map. -/
theorem IsCoveringMap.pullback_fst (hp : IsCoveringMap p) (hq : Continuous q) :
    IsCoveringMap fun z : {z : Y × W // q z.1 = p z.2} => z.1.1 := by
  intro y
  obtain ⟨hd, U, hyU, hU, -, H, hH⟩ := hp (q y)
  have hH' : ∀ u i, p (H.symm (u, i)) = u := fun u i => by
    have h := hH (H.symm (u, i))
    rw [H.apply_symm_apply] at h
    exact h.symm
  have hmem : ∀ z : {z : Y × W // q z.1 = p z.2}, q z.1.1 ∈ U → z.1.2 ∈ p ⁻¹' U := fun z h => by
    rwa [mem_preimage, ← z.2]
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {q y})
    ⟨hd, q ⁻¹' U, hyU, hU.preimage hq,
      (hU.preimage hq).preimage (continuous_fst.comp continuous_subtype_val),
      { toFun := fun z => (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z.1 z.2⟩).2)
        invFun := fun u => ⟨⟨(u.1.1, (H.symm (⟨q u.1.1, u.1.2⟩, u.2) : W)),
          (hH' ⟨q u.1.1, u.1.2⟩ u.2).symm⟩, u.1.2⟩
        left_inv := fun z => ?_
        right_inv := fun u => ?_
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    have h1 : (⟨q z.1.1.1, z.2⟩ : U) = (H ⟨z.1.1.2, hmem z.1 z.2⟩).1 := Subtype.ext <| by
      rw [hH]; exact z.1.2
    dsimp only
    rw [h1]
    exact congrArg Subtype.val (H.symm_apply_apply _)
  · refine Prod.ext rfl ?_
    dsimp only
    rw [H.apply_symm_apply]

/-- The second projection of the fibre product with a proper map is proper. -/
theorem IsProperMap.pullback_snd [T2Space X] (hp : Continuous p) (hq : IsProperMap q) :
    IsProperMap fun z : {z : Y × W // q z.1 = p z.2} => z.1.2 := by
  have h : IsProperMap (Prod.map q (id : W → W)) := hq.prodMap isProperMap_id
  have hcl : IsClosed {u : X × W | u.1 = p u.2} :=
    isClosed_eq continuous_fst (hp.comp continuous_snd)
  have h1 : IsProperMap fun z : {z : Y × W // q z.1 = p z.2} =>
      (⟨(q z.1.1, z.1.2), z.2⟩ : ↥{u : X × W | u.1 = p u.2}) :=
    isProperMap_of_comp_of_inj ((hq.continuous.prodMap continuous_id).comp
      continuous_subtype_val |>.subtype_mk _) continuous_subtype_val
      (h.restrict (hcl.preimage h.continuous)) Subtype.val_injective
  have h2 : IsProperMap fun u : ↥{u : X × W | u.1 = p u.2} => u.1.2 := by
    let e : ↥{u : X × W | u.1 = p u.2} ≃ₜ W :=
      { toFun := fun u => u.1.2
        invFun := fun w => ⟨(p w, w), rfl⟩
        left_inv := fun u => Subtype.ext (Prod.ext u.2.symm rfl)
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.isProperMap
  exact h2.comp h1
