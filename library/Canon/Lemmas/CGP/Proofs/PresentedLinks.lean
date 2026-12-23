/-
The framed links of the surgery presentations of a ribbon graph.
-/
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Bridge.Proofs.CGP.PresentationTriple.Core
import Canon.Lemmas.Checks.Proofs.IntegralDehnSurgery
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryFraming
import Canon.Lemmas.Links3.Proofs.Kirby.Surgery

/-!
# The framed links that present a ribbon graph

A surgery presentation of a ribbon graph in a closed oriented 3-manifold is a framed link of the
3-sphere, on which surgery gives the manifold, with a ribbon graph in its complement that goes to
the given one.  Every framed link on which surgery gives the manifold occurs, up to isotopy: the
graph is moved off the new cores and pulled back to the complement of the link.

## Main results

* `CGP.isSurgeryManifold_iff_exists_isSurgeryPresentation`
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open Metric

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}

open Canon in
/-- **The framed links that present a ribbon graph.**  Let `T` be a ribbon graph in the oriented
3-manifold `(M, o)`.  Surgery on a framed link `K` of the 3-sphere gives `(M, o)` exactly when `T`
has a surgery presentation along a link isotopic to `K`, with the framings of `K`: these are the
linking numbers of the components with the parallels of the tube. -/
theorem isSurgeryManifold_iff_exists_isSurgeryPresentation
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : RibbonGraphB.InManifold C o) :
    Kirby.IsSurgeryManifold K M o ↔
      ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
          RibbonGraphB.Boundary.empty)
        (κ : Fin n → Fin Λ.graph.ribbons), IsSurgeryPresentation Tb φ Λ κ T ∧
          K.toLink.IsotopicB L ∧ ∀ i, (Tb.corePair i).sphereLinkingNumber 0 1 = K.framing i := by
  constructor
  · intro h
    have h : Kirby.IsSurgery K M o := h
    have : T2Space M := by
      obtain ⟨-, T', -, e, -⟩ := h
      have := Kirby.Trace.t2Space (Kirby.attachingMap T') (Kirby.continuous_attachingMap T')
      exact e.symm.t2Space
    have := h.compactSpace
    have := h.connectedSpace
    obtain ⟨P, rfl⟩ := T.exists_graph_eq
    obtain ⟨X₀, e, he⟩ := exists_smallModel o
    have he' : (Manifold.Orientation.ofOther X₀.orientation).Preserves o e := by
      rwa [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofOther]
    -- the link, moved off the point at infinity
    obtain ⟨K₀, hK₀⟩ := K.toLink.exists_isotopic_toSphere
    obtain ⟨F, eF, hF⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨K₀, K.framing⟩
    obtain rfl : n = F.numComponents := Fin.equiv_iff_eq.1 ⟨eF⟩
    have hKF : K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F eF).toSphere := by
      rw [hF]
      exact Knot.IntFramedLink.isotopicB_of_toLink hK₀ fun _ => rfl
    obtain ⟨τ, ψ₁, σ₁, hτ, g₁⟩ := (Published3.Links.Surgery.isIntegralSurgery_iff_isSurgery
      F.toLink F.framingNumber eF X₀.orientation).2
        ((h.of_diffeomorphic ⟨e.symm, he'.diffeomorph_symm⟩).of_isotopicB hKF)
    obtain ⟨R⟩ := P.diagram.exists_realisation
    set G₀ := R.embedded P.diagram.colourLabelling (P.isEmbeddingOn_comp e.symm)
      P.support_subset_nhd P.diagram.not_isFree_empty with hG₀
    have hK : e '' G₀.1.image = P.graph.support := by
      rw [hG₀, R.image_embedded, P.support_graph, image_image]
      exact image_congr fun p _ => e.apply_symm_apply _
    -- the graph moves off the new cores and the point at infinity
    let k : Fin F.numComponents ⊕ Unit → ℝ → X₀.carrier :=
      Sum.elim (fun i t => σ₁ i (t, 0)) fun _ _ => ψ₁ SphereThree.northPole
    have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
      rintro (i | -)
      · exact fun t => ContMDiffAt.comp (g := σ₁ i) t
          (g₁.solid_localDiffeomorph i (t, 0)).contMDiffAt
          ((contDiff_id.prodMk contDiff_const).contMDiff t)
      · exact contMDiff_const
    have hclosed : IsClosed (⋃ j, range (k j)) := by
      refine isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_
      rcases j with i | _
      · exact Periodic.compact_of_continuous (fun t => g₁.solid_periodic i t 0) one_ne_zero
          (hk (.inl i)).continuous
      · simp only [k, Sum.elim_inr, range_const]
        exact isCompact_singleton
    obtain ⟨f, hf, hd⟩ := G₀.1.exists_isIsotopicToIdIn_disjoint_image hk hclosed subset_rfl
      isOpen_univ (subset_univ _)
    obtain ⟨D, rfl⟩ := hf.exists_diffeomorph
    have g₂ := g₁.postcomp_diffeomorph D.symm
      hf.isCompactlyIsotopicToId.isOrientationPreserving.symm_diffeomorph
    have hoff : ∀ j t, D.symm (k j t) ∉ G₀.1.image := fun j t hm =>
      disjoint_left.1 hd ⟨_, hm, D.apply_symm_apply _⟩ (mem_iUnion.2 ⟨j, t, rfl⟩)
    obtain ⟨G, hdis, hcar⟩ := g₂.exists_isCarriedBy G₀.1 G₀.2 (fun i t => hoff (.inl i) t)
      (hoff (.inr ()) 0)
    obtain ⟨a, ha, v, e₁, Φ, ψ', Lk, Tb, Λ, κ, hpres, hc, hψ, hΛ, -⟩ :=
      exists_presentation_of_covered he P hτ g₂ fun q hq => by
        have hm : P.chart q ∈ e '' G₀.1.image := by
          rw [hK, P.support_graph]
          exact mem_image_of_mem _ hq
        rw [← hcar.image_eq] at hm
        obtain ⟨_, ⟨x, hx, rfl⟩, hxq⟩ := hm
        exact ⟨x, fun hxL => hdis.notMem_of_mem_left hxL hx, hxq⟩
    -- the motion of the link onto the annuli respects the framings
    set A := Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1
    have hc' : ∀ i t, Φ.toFun 1 (F.curve i t) = A.curve (e₁ i) t := fun i t =>
      (hc i t).trans (hΛ (e₁ i) t).symm
    obtain ⟨τ', σ', hτ', hg'⟩ := hpres.exists_gluing_copy he
    have hA := SpatialFramedLink.framingNumber_eq_of_isotopy (F := F) (G := A) e₁ Φ
      (fun _ => CircleReparam.id) hc' fun i =>
        Published3.Links.areFramingsHomotopic_of_isSurgeryGluing hτ g₂ hτ' hg' (Φ.smooth_at 1)
          (Φ.smooth_inv_at 1) (Φ.left_inv 1)
          (fun x hx => (e.symm_apply_apply _).trans (hψ x hx)) (hc' i)
    obtain ⟨-, -, -, -, -, hfn⟩ := hpres.exists_tubeFraming
    refine ⟨_, Tb.sublink (eF.trans e₁).toEmbedding, _, Λ, κ ∘ eF.trans e₁,
      DGGPR.isSurgeryPresentation_sublink _ hpres, hK₀.trans ?_, fun i => ?_⟩
    · obtain rfl : Knot.Link.ofPeriodOne F.toLink eF = K₀ := congrArg Knot.IntFramedLink.toLink hF
      have h₁ := (Knot.Link.isotopicB_ofPeriodOne (L := Knot.Link.ofPeriodOne F.toLink eF)
        (M := A.toLink) (eF.trans e₁) Φ (fun _ => CircleReparam.id) fun i t => by
          refine Eq.trans (congrArg (Φ.toFun 1) ?_) (hc' (eF i) t)
          exact congrArg (F.curve (eF i)) (inv_mul_cancel_left₀ (by positivity) t)).toSphere
      convert h₁ using 1
      exact congrArg (fun L : Knot.Link (𝓡 3) _ _ => L.sublink (eF.trans e₁).toEmbedding)
        hpres.link_eq
    · exact (hfn (e₁ (eF i))).symm.trans ((hA (eF i)).trans
        (congrFun (congrArg Knot.IntFramedLink.framing hF) i))
  · rintro ⟨L, Tb, φ, Λ, κ, h, hK, hf⟩
    exact Kirby.IsSurgery.of_isotopicB
      (Checks.IntegralDehnSurgery.isSurgeryManifold_of_isOrientedDehnSurgery
        h.1.isOrientedDehnSurgery fun i => add_zero _)
      (Knot.IntFramedLink.isotopicB_of_toLink
        (L' := ⟨L, fun i => (Tb.corePair i).sphereLinkingNumber 0 1⟩) hK hf).symm

end CGP
