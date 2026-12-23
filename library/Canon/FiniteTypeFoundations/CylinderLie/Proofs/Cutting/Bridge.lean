/-
Claspers in interior pieces read in the other part of the library, with gluings unchanged outside a compact
set.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Clasper.Incidence
import Canon.Bridge.Proofs.Clasper.Model.ForthCarried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EqOff
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Clasper.YSurgery

/-!
# Claspers and gluings in the two parts of the library

A clasper over star charts has the link of a clasper of the other part of the library up to a diffeomorphism
which is the identity outside a compact set, and conversely.  A gluing of surgery on circle tubes
is a topological regluing along the solid tori that agree with them.

## Main results

* `FiniteTypeFoundations.Cutting.isTopologicalRegluing_of_gluing`
* `FiniteTypeFoundations.Cutting.exists_toOtherClasper_gluing`, `exists_otherClasper`: to the other
  part of the library.
* `FiniteTypeFoundations.Cutting.exists_starClasper_gluing`: and back.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Clasper Canon.Clasper

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}

omit [T2Space N] in
/-- A gluing of surgery on circle tubes is a topological regluing along solid tori which agree
with them on the closed unit torus. -/
theorem isTopologicalRegluing_of_gluing {ι : Type*} {τ : ι → Circle × ℂ → M}
    {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) {κ : ι → ℝ × ℂ → M}
    (hκ : ∀ i t w, ‖w‖ ≤ 1 → κ i (t, w) = τ i (Circle.exp t, w)) :
    IsTopologicalRegluing κ ψ (fun i => Manifold3.reversedCover (σ i)) ∧
      IsOpenSolidTori κ ∧ IsCompact (GraphClasper.tubeCores κ) := by
  have hcores : GraphClasper.tubeCores κ = ⋃ i, Canon.coreCircle (τ i) := by
    rw [← Canon.tubeCores_solidTorusCover τ]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    exact hκ i t 0 (by simp)
  have h := g.isFramedSurgery.2
  have hrev : ∀ i, IsOpenMap (Manifold3.reversedCover (σ i)) := fun i =>
    IsLocalHomeomorph.isOpenMap (IsLocalDiffeomorph.isLocalHomeomorph fun q =>
      Manifold3.isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i) q)
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hT : IsOpenMap fun q : ℝ × ℂ => ((Circle.exp q.1, q.2) : Circle × ℂ) :=
    isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id
  have hTc : Continuous fun q : ℝ × ℂ => ((Circle.exp q.1, q.2) : Circle × ℂ) := by fun_prop
  have := g.link.finite
  have hC : IsCompact (⋃ i, Canon.coreCircle (τ i)) := isCompact_iUnion fun i =>
    isCompact_range ((g.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))
  refine ⟨⟨?_, ⟨fun i => ⟨(h.2.2.2.1 i).continuousOn, (hrev i).domRestrict hU⟩, h.2.2.2.2.2.1⟩,
    ?_, ?_, fun i t θ r hr => ?_⟩, ⟨fun i => ⟨?_, ?_⟩, fun i i' q hq q' hq' => ?_⟩, hcores ▸ hC⟩
  · rw [hcores]
    refine .of_continuous_injective_isOpenMap g.contMDiffOn.continuousOn.domRestrict
      g.injOn.injective ?_
    exact IsOpenMap.of_nhds_le fun p => by
      obtain ⟨Φ, hp, hΦ⟩ := g.isLocalDiffeomorphAt p.2
      have e : ψ =ᶠ[𝓝 (p : M)] Φ := eventuallyEq_of_mem (Φ.open_source.mem_nhds hp) hΦ
      show 𝓝 (ψ p) ≤ _
      rw [show ((⋃ i, Canon.coreCircle (τ i))ᶜ.domRestrict ψ) = ψ ∘ Subtype.val from rfl,
        ← Filter.map_map, hC.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.map_nhds_eq,
        Filter.map_congr e, e.eq_of_nhds]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hp).ge
  · simpa only [hcores, ← Canon.tubeCores_solidTorusCover τ] using h.2.2.2.2.2.2.1
  · simpa only [hcores, ← Canon.tubeCores_solidTorusCover τ] using h.2.2.2.2.2.2.2.1
  · rw [hκ i t _ (by simp [abs_of_pos hr.1, hr.2.le])]
    exact h.2.2.2.2.2.2.2.2 i t θ r hr
  · exact ((g.link.tube i).isOpenEmbedding.continuous.comp hTc).continuousOn.congr fun q hq =>
      hκ i q.1 q.2 (mem_ball_zero_iff.1 hq.2).le
  · have e : ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ i) =
        ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict
          (fun q : ℝ × ℂ => τ i (Circle.exp q.1, q.2)) :=
      funext fun q => hκ i q.1.1 q.1.2 (mem_ball_zero_iff.1 q.2.2).le
    rw [e]
    exact ((g.link.tube i).isOpenEmbedding.isOpenMap.comp hT).domRestrict hU
  · rw [hκ i q.1 q.2 (mem_ball_zero_iff.1 hq.2).le, hκ i' q'.1 q'.2 (mem_ball_zero_iff.1 hq'.2).le]
    exact g.link.isFramedTubes.2.2.2 i i' q ⟨trivial, mem_closedBall_zero_iff.2
      (mem_ball_zero_iff.1 hq.2).le⟩ q' ⟨trivial, mem_closedBall_zero_iff.2
      (mem_ball_zero_iff.1 hq'.2).le⟩

section Atlas

variable {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The solid tori of an atlas agree on the closed unit torus with tubes of a framed link. -/
theorem exists_circleTubes (hχ : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ τ : Fin ne × Bool → Circle × ℂ → M, Canon.IsFramedLinkTubes o.toOther τ ∧
      ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := hχ.exists_tube isDiscCompression_discCompress
  have hl := T.isFramedLinkTubes_circleTube (o := o) hTo
  refine ⟨fun i => T.circleTube (e.symm i),
    ⟨fun i => hl.tube _, fun _ _ hij => hl.disjoint (e.symm.injective.ne hij), inferInstance⟩,
    fun x t w hw => ?_⟩
  show T (e.symm (ends x)) (_, w) = _
  rw [hT, e.apply_symm_apply, ends.symm_apply_apply,
    placeTube_of_norm_le_one _ isDiscCompression_discCompress x _ hw]
  refine congrArg (fun p => χ (endConstituent x) (slotRot (endSlot x) p))
    (stdTube_eq_of_exp_eq ?_ w)
  rw [← Circle.coe_exp t, ← Circle.coe_exp, Circle.exp_arg]

end Atlas

omit [T2Space N] in
/-- A gluing on a framed link gives one on its image under a diffeomorphism which is the identity
outside a compact set, with the same map outside a compact set. -/
theorem exists_gluing_image {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N}
    {ψ : M → N} (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ)
    (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hD : Canon.IsOrientationPreserving o.toOther o.toOther D)
    {K : Set M} (hK : IsCompact K) (hfix : ∀ x ∉ K, D x = x) :
    ∃ ψ', Canon.IsFramedSurgeryGluing o.toOther o'.toOther (fun i => D ∘ τ i) σ ψ' ∧
      ψ' =ᶠ[cocompact M] ψ :=
  ⟨_, g.comp_diffeomorph D hD, eventuallyEq_of_mem hK.compl_mem_cocompact fun x hx =>
    congrArg ψ ((congrArg D.symm (hfix x hx)).symm.trans (D.symm_apply_apply x))⟩

/-- **A connected allowable clasper over star charts is read as one of the other part of the library**, and a
gluing on its tubes as one on that clasper, with the same map outside a compact set. -/
theorem exists_toOtherClasper_gluing {G : GraphClasper o (∅ : Set M)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hχ : IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} (hl : Canon.IsFramedLinkTubes o.toOther τ)
    (hτ : ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    let P := hχ.toOtherClasper ModelBridge.forthModel
    P.IsConnected ∧ P.IsAllowable ∧
      ∀ {N : Type} [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        {o' : Manifold.Orientation (𝓡 3) N} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
        {ψ : M → N}, Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ →
        ∃ ρ σ' ψ', P.IsSurgeryLink ρ ∧
          Canon.IsFramedSurgeryGluing o.toOther o'.toOther ρ σ' ψ' ∧
          ψ' =ᶠ[cocompact M] ψ := by
  intro P
  obtain ⟨Φ, hor, -, -, ⟨K, hK, -, hfix⟩, hcar⟩ :=
    hχ.exists_isCarriedLink_toOtherClasper ModelBridge.forthModel hl hτ
  let e := constituentEquiv G.numLeaves G.numDiskLeaves G.numNodes
  have hconn := hχ.connected_incidenceGraph hc
  have hsame : ∀ v w, P.InSameComponent v w := fun v w =>
    (G.inSameComponent_iff_reachable P (e := e)
      (fun v w _ => hχ.adjacent_toOtherClasper_iff _ v w) v w).2 (hconn.preconnected _ _)
  refine ⟨⟨?_, hsame⟩, ⟨fun v hv => ?_, fun v => ?_⟩, fun {N} _ _ _ _ {o'} {σ ψ} g => ?_⟩
  · obtain ⟨c⟩ := hconn.nonempty
    exact (e.symm c).pos
  · replace hv : kindOf (e v) = .diskLeaf := hv
    rcases hev : e v with l | d | u
    · simp [kindOf, hev] at hv
    · exact (Fin.cast ha.1 d).elim0
    · simp [kindOf, hev] at hv
  · refine ⟨e.symm (Sum.inr (Sum.inr ⟨0, ha.numNodes_pos hc.nonempty⟩)), hsame _ _, ?_⟩
    show kindOf (e (e.symm _)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨ψ₁, g₁, h₁⟩ := exists_gluing_image g Φ hor hK hfix
  obtain ⟨ρ, hρ, -⟩ := P.exists_canonicalLink
  obtain ⟨σ₂, ψ₂, g₂, h₂⟩ := exists_gluing_eventuallyEq g₁ hcar.core hcar.plane
    hρ.1 (fun x => (hρ.2 x).2.1) (eventually_plane hρ)
  exact ⟨ρ, σ₂, ψ₂, hρ, g₂, h₂.trans h₁⟩

/-- A connected allowable clasper over star charts with its solid tori is read as one of the other
part of the library. -/
theorem exists_otherClasper {G : GraphClasper o (∅ : Set M)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (h : G.IsSurgeryTube U κ) :
    ∃ (τ : Fin G.numEdges × Bool → Circle × ℂ → M) (P : Canon.GraphClasper o.toOther),
      Canon.IsFramedLinkTubes o.toOther τ ∧
      (∀ i t w, ‖w‖ ≤ 1 → κ i (t, w) = τ i (Circle.exp t, w)) ∧
      P.IsConnected ∧ P.IsAllowable ∧ P.numNodes = G.numNodes ∧
      ∀ {N : Type} [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        {o' : Manifold.Orientation (𝓡 3) N} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
        {ψ : M → N}, Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ →
        ∃ ρ σ' ψ', P.IsSurgeryLink ρ ∧
          Canon.IsFramedSurgeryGluing o.toOther o'.toOther ρ σ' ψ' ∧
          ψ' =ᶠ[cocompact M] ψ := by
  obtain ⟨ends, twist, χ, hχ, -, hκ⟩ := h
  obtain ⟨τ, hl, hτ⟩ := exists_circleTubes hχ
  obtain ⟨h1, h2, h3⟩ := exists_toOtherClasper_gluing hc ha hχ hl hτ
  refine ⟨τ, _, hl, fun i t w hw => ?_, h1, h2, hχ.numNodes_toOtherClasper _, h3⟩
  obtain ⟨x, rfl⟩ := ends.surjective i
  rw [hτ x t w hw, hκ x t w hw]

omit [T2Space N] in
/-- **A connected allowable clasper of the other part of the library is read over star charts**, and a gluing
on it as one on its tubes, with the same map outside a compact set. -/
theorem exists_starClasper_gluing {P : Canon.GraphClasper o.toOther} (hc : P.IsConnected)
    (ha : P.IsAllowable) {ρ : Fin P.numEdges × Bool → Circle × ℂ → M}
    {σ : Fin P.numEdges × Bool → Circle × ℂ → N} {ψ : M → N} (hρ : P.IsSurgeryLink ρ)
    (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther ρ σ ψ) :
    ∃ (G : GraphClasper o (∅ : Set M)) (U : Set M) (τ : Fin G.numEdges × Bool → Circle × ℂ → M)
      (σ' : Fin G.numEdges × Bool → Circle × ℂ → N) (ψ' : M → N),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = P.numNodes ∧
        G.numEdges = P.numEdges ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
        Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ' ψ' ∧
        ψ' =ᶠ[cocompact M] ψ := by
  obtain ⟨m, hm⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨G, U, τ, D, e, h1, h2, h3, -, h5, -, h7, hor, hcar⟩ :=
    ModelBridge.backModel.exists_starClasper hm P hc ha
  let τ' : Fin P.numEdges × Bool → Circle × ℂ → M := fun x => D ∘ τ (e.symm x)
  have hl : Canon.IsFramedLinkTubes o.toOther τ' :=
    { tube := fun x => (hcar.link.tube _).comp_of_subset (subset_univ _) D.injective.injOn
        (fun p _ => D.isLocalDiffeomorph p) fun p _ => hor p
      disjoint := fun x y hxy => by
        show Disjoint (range (D ∘ τ (e.symm x))) (range (D ∘ τ (e.symm y)))
        simp only [range_comp]
        exact (disjoint_image_iff D.injective).2 (hcar.link.disjoint (e.symm.injective.ne hxy))
      finite := inferInstance }
  obtain ⟨σ₁, ψ₁, g₁, hψ₁⟩ := exists_gluing_eventuallyEq g (fun x => (hρ.2 x).2.1)
    (eventually_plane hρ) hl
    (fun x => by simpa only [τ', e.apply_symm_apply] using hcar.core (e.symm x))
    fun x z => by simpa only [τ', comp_apply, e.apply_symm_apply] using hcar.plane (e.symm x) z
  have g₂ := (g₁.comp_diffeomorph D.symm hor.symm_diffeomorph).reindex e
  have he : ((fun x => D.symm ∘ τ' x) ∘ e) = τ := funext fun x => funext fun p => by
    show D.symm (D (τ (e.symm (e x)) p)) = τ x p
    rw [D.symm_apply_apply, e.symm_apply_apply]
  rw [he] at g₂
  have he₂ := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at he₂
  refine ⟨G, U, τ, _, _, h1, h2, h3, by omega, h5, g₂, ?_⟩
  filter_upwards [hψ₁, P.isCompact_region.compl_mem_cocompact] with x hx hxK
  exact (congrArg ψ₁ (h7 x hxK)).trans hx

end FiniteTypeFoundations.Cutting

end
