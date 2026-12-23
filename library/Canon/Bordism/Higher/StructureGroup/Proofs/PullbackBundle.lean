import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Pullbacks of principal bundles

The pairs of a point of a space and a point of a principal bundle over the same point of the base
form a principal bundle over the space.

## Main results

* `CobordismGeneral.StructureGroup.isPrincipalBundle_pullback`: the pullback is a principal
  bundle.
-/

open Bundle Topology Set

namespace CobordismGeneral.StructureGroup

variable {G E B X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace X] [MulAction G E] {pr : E → B}

/-- The group acts on a pullback of a principal bundle through the bundle coordinate. -/
@[instance_reducible]
def pullbackAction (h : IsPrincipalBundle G pr) (f : X → B) :
    MulAction G {q : X × E // pr q.2 = f q.1} where
  smul g q := ⟨(q.1.1, g • q.1.2), (h.map_smul g q.1.2).trans q.2⟩
  one_smul q := Subtype.ext (Prod.ext rfl (one_smul G q.1.2))
  mul_smul g g' q := Subtype.ext (Prod.ext rfl (mul_smul g g' q.1.2))

/-- The pullback of a principal bundle along a continuous map is a principal bundle. -/
theorem isPrincipalBundle_pullback (h : IsPrincipalBundle G pr) (f : C(X, B)) :
    letI := pullbackAction h f
    IsPrincipalBundle G fun q : {q : X × E // pr q.2 = f q.1} => q.1.1 := by
  classical
  intro x
  obtain ⟨e, hx, he⟩ := h (f x)
  let sec : X → {q : X × E // pr q.2 = f q.1} := fun y =>
    ⟨(y, (h.surjective (f y)).choose), (h.surjective (f y)).choose_spec⟩
  let inv : X × G → {q : X × E // pr q.2 = f q.1} := fun z =>
    if hz : f z.1 ∈ e.baseSet then
      ⟨(z.1, e.toOpenPartialHomeomorph.symm (f z.1, z.2)), e.proj_symm_apply' hz⟩
    else sec z.1
  have hinv : ∀ z : X × G, ∀ hz : f z.1 ∈ e.baseSet, inv z =
      ⟨(z.1, e.toOpenPartialHomeomorph.symm (f z.1, z.2)), e.proj_symm_apply' hz⟩ :=
    fun z hz => dif_pos hz
  have hsrc : ∀ q : {q : X × E // pr q.2 = f q.1}, f q.1.1 ∈ e.baseSet → q.1.2 ∈ e.source :=
    fun q hq => e.mem_source.2 (q.2 ▸ hq)
  have hcoord : ContinuousOn (fun q : {q : X × E // pr q.2 = f q.1} => (e q.1.2).2)
      {q | f q.1.1 ∈ e.baseSet} :=
    ContinuousOn.snd (e.toOpenPartialHomeomorph.continuousOn_toFun.comp
      (continuous_snd.comp continuous_subtype_val).continuousOn hsrc)
  refine ⟨{
    toFun := fun q => (q.1.1, (e q.1.2).2)
    invFun := inv
    source := {q | f q.1.1 ∈ e.baseSet}
    target := (f ⁻¹' e.baseSet) ×ˢ univ
    map_source' := fun q hq => ⟨hq, mem_univ _⟩
    map_target' := fun z hz => by
      change f (inv z).1.1 ∈ e.baseSet
      rw [hinv z hz.1]
      exact hz.1
    left_inv' := fun q hq => by
      rw [hinv (q.1.1, _) hq]
      refine Subtype.ext (Prod.ext rfl ?_)
      change e.toOpenPartialHomeomorph.symm (f q.1.1, (e q.1.2).2) = q.1.2
      rw [← q.2]
      exact e.symm_apply_mk_proj (hsrc q hq)
    right_inv' := fun z hz => by
      rw [hinv z hz.1]
      obtain ⟨y, g⟩ := z
      change (y, (e (e.toOpenPartialHomeomorph.symm (f y, g))).2) = (y, g)
      rw [e.apply_symm_apply' hz.1]
    open_source := e.open_baseSet.preimage
      (f.continuous.comp (continuous_fst.comp continuous_subtype_val))
    open_target := (e.open_baseSet.preimage f.continuous).prod isOpen_univ
    continuousOn_toFun := ((continuous_fst.comp continuous_subtype_val).continuousOn).prodMk
      hcoord
    continuousOn_invFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine ContinuousOn.congr (f := fun z : X × G =>
        (z.1, e.toOpenPartialHomeomorph.symm (f z.1, z.2))) ?_ fun z hz => ?_
      · exact continuousOn_fst.prodMk (e.toOpenPartialHomeomorph.continuousOn_symm.comp
          ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun z hz => e.mem_target.2 hz.1)
      · change (inv z).1 = _
        rw [hinv z hz.1]
    baseSet := f ⁻¹' e.baseSet
    open_baseSet := e.open_baseSet.preimage f.continuous
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun q _ => rfl }, hx, fun q hq g => ?_⟩
  refine ⟨hq, ?_⟩
  change (q.1.1, (e (g • q.1.2)).2) = (q.1.1, (e q.1.2).2 * g⁻¹)
  rw [(he q.1.2 (hsrc q hq) g).2]

end CobordismGeneral.StructureGroup
