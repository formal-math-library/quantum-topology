/-
Cappings of equivalent cobordisms.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique

/-!
# Cappings and the presenting tangle

A manifold which is a cube capped with a ball is also every equivalent cube capped with a ball.
A tangle without components presents its own manifold, so whatever it presents has its cappings.

## Main results

* `FiniteTypeFoundations.Cobordism.IsCappedBy.congr`.
* `FiniteTypeFoundations.BottomTopTangle.Presents.equivalent_toCobordism`.
-/

open Set Topology TopManifold AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- **Equivalent cubes have the same cappings.** -/
theorem Cobordism.IsCappedBy.congr {M M' : Cobordism 0 0}
    {N : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N) (he : M.Equivalent M') :
    M'.IsCappedBy N := by
  obtain ⟨i, j, hi, hj, hu, hb, hs, U, ψ, hψ, hU, hne, hemb, hsm, hpres, hcl⟩ := h
  obtain ⟨F, hF, hFo⟩ := he
  have hM := M.isTopologicalManifold
  have hM' := M'.isTopologicalManifold
  have := hM.t2Space
  have := hM'.t2Space
  have := regularSpace_of_manifold hM'
  let i' : C(M'.carrier, N.carrier) := i.comp (F.symm : C(M'.carrier, M.carrier))
  have hr : range i' = range i := F.symm.surjective.range_comp i
  have hp : i' '' range M'.param = i '' range M.param := by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun p => congrArg i (F.symm_apply_eq.2 (hF p).symm))
  have hc : ContinuousOn (F ∘ ψ) U := F.continuous.comp_continuousOn hψ
  have hemb' : IsOpenEmbedding (U.domRestrict (F ∘ ψ)) := F.isOpenEmbedding.comp hemb
  have hinj : InjOn ψ U := injOn_iff_injective.2 hemb.injective
  have hFU : IsOpenEmbedding ((univ : Set M.carrier).domRestrict F) :=
    F.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hcar := (preservesOn_iff hM hM' isOpen_univ hFU).1 hFo
  refine ⟨i', j, hi.comp F.symm.isEmbedding, hj, by rw [hr, hu], by rw [hr, hb, hp], by rw [hr, hs],
    U, F ∘ ψ, hc, hU, hne, hemb', hsm.congr fun q _ => congrArg i (F.symm_apply_apply _),
    fun q hq => (hpres q hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => congrArg i (F.symm_apply_apply (ψ z)).symm),
    fun q hq => ?_⟩
  obtain ⟨hm, hq'⟩ := hcl q hq
  rw [localClass_eq M.orientation ⟨ψ q, hm⟩] at hq'
  have hm' : F (ψ q) ∈ manifoldInterior 3 M'.carrier :=
    (mem_manifoldInterior_iff_of_embedding isOpen_univ hFU (mem_univ _)).2 hm
  refine ⟨hm', ?_⟩
  rw [localClass_eq M'.orientation ⟨(F ∘ ψ) q, hm'⟩]
  exact (hasSimplexClass_iff_carries hc (F.injective.comp_injOn hinj) hU Subset.rfl hq _).2
    (((hasSimplexClass_iff_carries hψ hinj hU Subset.rfl hq _).1 hq').comp
      (hcar (ψ q) (mem_univ _) hm))

/-- **A tangle without components presents only its own manifold.** -/
theorem BottomTopTangle.Presents.equivalent_toCobordism {T : BottomTopTangle 0 0}
    {M : Cobordism 0 0} (h : T.Presents M) : T.toCobordism.Equivalent M := by
  refine Presents.equivalent ?_ h
  have hext : T.exterior = univ := by simp [exterior]
  refine ⟨ContinuousMap.id _, IsEmbedding.id, by simp [hext], fun _ => rfl,
    fun q q' e => by rw [show q' = q from Subtype.ext e]; rfl, fun i => i.elim0, ?_,
    fun i => i.elim0⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine Or.inl ⟨⟨modelTop 0 0 x, ?_, rfl⟩, hext ▸ mem_univ _⟩
    show ((x : Space) + vertical) 2 = 1
    rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨i, -⟩
    · simp [vertical, h]
    · exact i.elim0
  · rintro _ (⟨⟨p, hp, rfl⟩, -⟩ | hy)
    · have hp2 : (p : Space) 2 = 1 := hp
      have hc := (mem_modelSurface_zero.1 p.2).1
      refine ⟨squarePoint ((p : Space) 0) ((p : Space) 1), congrArg T.param (Subtype.ext ?_)⟩
      refine (coe_facePoint true (abs_le.1 hc.1) (abs_le.1 hc.2.1)).trans ?_
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [faceHeight, hp2]
    · obtain ⟨a, -, -⟩ := mem_iUnion₂.1 hy
      exact isEmptyElim a

end FiniteTypeFoundations

end
