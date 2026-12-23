/-
Which circles a destabilisation of a link in a thickened surface may cut along.
-/
import Canon.Lemmas.Checks.Virtual.CurveCapping
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Virtual.TorusIrreducible
import Canon.Lemmas.Virtual.UnorientedMoves
import Canon.Manifold.Orientation.ModelChange

/-!
# The circle of a vertical destabilisation

A destabilisation cuts the surface of a link along a circle which misses the projection of the
link, and caps the two sides.  If the circle separates its component of the surface, each of the
two parts has to contain part of the projection.  For `Virtual.SurfaceLink` this condition is not
part of the move: it comes from the link of the result, which meets every component of its
surface.  We show that it is the only condition.

## Main results

* `Checks.VerticalCut.exists_isCutAlong_iff`: the surface can be cut along a circle off the
  projection exactly when the circle does not separate its component or leaves part of the
  projection in every part of it.
* `Checks.VerticalCut.exists_isVerticalDestabilisation_iff`: a link has a vertical destabilisation
  exactly when there is such a circle.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open scoped Manifold ContDiff
open Virtual Virtual.SurfaceLink

noncomputable section

namespace Checks.VerticalCut

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- A closed oriented manifold over any model is diffeomorphic to one over Euclidean space. -/
theorem exists_closedOrientedManifold {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
    (hE : Module.finrank ℝ E = n) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] (o : Orientation I M) :
    ∃ (X : ClosedOrientedManifold n) (e : M ≃ₘ^∞⟮I, 𝓡 n⟯ X.carrier),
      o.Preserves X.orientation e := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  let ψ := (interiorModel I).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ∀ k : WithTop ℕ∞, ContMDiffOn I (𝓡 n) k ψ ψ.source := fun k =>
    contMDiffOn_of_model_eq ψ.continuousOn L.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl
  have hψ' : ∀ k : WithTop ℕ∞, ContMDiffOn (𝓡 n) I k ψ.symm ψ.target := fun k =>
    contMDiffOn_of_model_eq ψ.continuousOn_symm L.symm.contDiff.contDiffOn (subset_univ _)
      fun x hx => I.right_inv (interior_subset hx.2)
  have h : ∀ x : M, chartAt H x x ∈ ψ.source := fun x =>
    ⟨chartAt_mem_source_interiorModel I M x, mem_univ _⟩
  have := ModelChange.isManifold I (𝓡 n) (hψ ∞) (hψ' ∞) M h
  exact ⟨{ carrier := ModelChange ψ M h, orientation := ModelChange.orientation (hψ 1) (hψ' 1) o },
    ModelChange.diffeomorph I (𝓡 n) (hψ ∞) (hψ' ∞) M h,
    ModelChange.preserves_equiv (hψ 1) (hψ' 1) o⟩

/-- A circle of a surface, moved to another surface, is a loop of period one. -/
theorem isLoop_knot {P : SurfaceLink} (c : Knot.Link P.model P.S 1) {X : ClosedOrientedManifold 2}
    (e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ X.carrier) :
    Skein.KCF.IsLoop (𝓡 2) (fun t : ℝ => e (c 0 (2 * Real.pi * t))) ∧
      range (fun t : ℝ => e (c 0 (2 * Real.pi * t))) = e '' c.carrier := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨(e.contMDiff.comp (c.contMDiff 0)).comp (contDiff_const.mul contDiff_id).contMDiff,
    fun t => ?_, fun t => Surface.CircleImmersion.mfderiv_comp_mul_ne_zero
      (e.contMDiff.comp (c.contMDiff 0)) hπ fun h => ?_, fun t t' h => ?_,
    fun _ => BoundarylessManifold.isInteriorPoint⟩, ?_⟩
  · simp only [mul_add, mul_one]
    rw [c.periodic 0]
  · refine c.mfderiv_ne_zero 0 (2 * Real.pi * t) (ContinuousLinearMap.ext fun v => ?_)
    rw [mfderiv_comp _ (e.contMDiff.mdifferentiableAt (by simp))
      ((c.contMDiff 0).mdifferentiableAt (by simp))] at h
    exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective
      ((DFunLike.congr_fun h v).trans (map_zero _).symm)
  · obtain ⟨-, k, hk⟩ := c.injective (e.injective h)
    refine ⟨-k, mul_left_cancel₀ hπ ?_⟩
    push_cast
    linarith
  · ext y
    simp only [Knot.Link.carrier, mem_range, mem_image, mem_iUnion]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨0, _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      rw [Subsingleton.elim i 0]
      exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ hπ]⟩

/-- A partial diffeomorphism of surfaces that is defined on the projection of a link moves the
link, at the same heights. -/
theorem exists_movedLink {P : SurfaceLink} {A : ClosedOrientedManifold 2}
    (g : PartialDiffeomorph P.model (𝓡 2) P.S A.carrier ∞)
    (hg : ∀ i t, (P.link i t).1 ∈ g.source) :
    ∃ L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (A.carrier × unitInterval) P.n,
      ∀ i t, L i t = (g (P.link i t).1, (P.link i t).2) := by
  have hloc : ∀ i t, IsLocalDiffeomorphAt (P.model.prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (Prod.map g id) (P.link i t) := fun i t =>
    IsLocalDiffeomorphAt.prodMap ⟨g, hg i t, fun _ _ => rfl⟩
      ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph _)
  exact ⟨{
    toFun := fun i t => Prod.map g id (P.link i t)
    contMDiff' := fun i t => (hloc i t).contMDiffAt.comp t (P.link.contMDiff i t)
    periodic' := fun i t => congrArg (Prod.map g id) (P.link.periodic i t)
    mfderiv_ne_zero' := fun i t h => P.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => by
      change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) (Prod.map g id ∘ P.link i) t = 0 at h
      rw [mfderiv_comp t ((hloc i t).mdifferentiableAt (by simp))
        ((P.link.contMDiff i).mdifferentiableAt (by simp))] at h
      exact ((hloc i t).mfderivToContinuousLinearEquiv (by simp)).injective
        ((DFunLike.congr_fun h v).trans (map_zero _).symm))
    injective' := fun i j s t h => P.link.injective
      (Prod.ext (g.toPartialEquiv.injOn (hg i s) (hg j t) (Prod.ext_iff.1 h).1)
        (Prod.ext_iff.1 h).2) }, fun _ _ => rfl⟩

/-- **Cutting is allowed** when every part of the surface cut along the circle contains part of the
projection. -/
theorem exists_isCutAlong (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
    (hc : ∀ i t, (P.link i t).1 ∉ c.carrier)
    (h : ∀ x ∉ c.carrier, ∃ i t, (P.link i t).1 ∈ connectedComponentIn c.carrierᶜ x) :
    ∃ (Q : SurfaceLink) (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (hn : P.n = Q.n),
      IsCutAlong P Q c g ∧
        ∀ i t, Q.link (Fin.cast hn i) t = (g (P.link i t).1, (P.link i t).2) := by
  obtain ⟨X, e, he⟩ := exists_closedOrientedManifold P.finrank_eq P.orientation
  obtain ⟨hγ, hγr⟩ := isLoop_knot c e
  obtain ⟨A, g, D, hgs, hgo, hDl, hDi, hgt⟩ := exists_capped X hγ
  rw [hγr] at hgs
  let G : PartialDiffeomorph P.model (𝓡 2) P.S A.carrier ∞ := e.toPartialDiffeomorph.trans g
  have hGs : G.source = c.carrierᶜ := by
    ext x
    show x ∈ univ ∩ e ⁻¹' g.source ↔ _
    rw [hgs]
    simp
  have hGt : G.target = (D false '' closedBall 0 1 ∪ D true '' closedBall 0 1)ᶜ := by
    rw [← hgt]
    show g.target ∩ g.symm ⁻¹' univ = g.target
    simp
  obtain ⟨L, hL⟩ := exists_movedLink G fun i t => hGs ▸ hc i t
  have hDs : ∀ k, IsSmoothDisc (𝓡 2) (D k '' closedBall 0 1) := fun k =>
    ⟨D k, (hDl k).contMDiff,
      fun x y hxy => (Prod.ext_iff.1 (hDi (a₁ := (k, x)) (a₂ := (k, y)) hxy)).2,
      fun z => ((hDl k z).mfderivToContinuousLinearEquiv (by simp)).injective, rfl⟩
  have hmeets : ∀ x : A.carrier × unitInterval, ∃ i t, L i t ∈ connectedComponent x := by
    intro x
    -- a point of the component outside the discs
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ G.target, y ∈ connectedComponent x.1 := by
      by_cases hx : x.1 ∈ G.target
      · exact ⟨_, hx, mem_connectedComponent⟩
      obtain ⟨k, w, hw⟩ : ∃ k w, D k w = x.1 := by
        rw [hGt, notMem_compl_iff] at hx
        rcases hx with ⟨w, -, hw⟩ | ⟨w, -, hw⟩ <;> exact ⟨_, w, hw⟩
      obtain ⟨v, hv⟩ : ∃ v : E₂, ‖v‖ = 2 := exists_norm_eq E₂ zero_le_two
      refine ⟨D k v, ?_, ?_⟩
      · rw [hGt]
        rintro (⟨u, hu, hue⟩ | ⟨u, hu, hue⟩) <;>
        · obtain rfl := (Prod.ext_iff.1 (hDi (a₁ := (_, u)) (a₂ := (k, v)) hue)).2
          rw [mem_closedBall_zero_iff, hv] at hu
          norm_num at hu
      · rw [← hw]
        exact (isPreconnected_range (hDl k).contMDiff.continuous).subset_connectedComponent
          (mem_range_self w) (mem_range_self v)
    obtain ⟨i, t, hit⟩ := h (G.symm y) (by
      have := G.map_target hy
      rwa [hGs] at this)
    refine ⟨i, t, (isPreconnected_connectedComponent.prod isPreconnected_univ
      ).subset_connectedComponent (x := x) (s := connectedComponent x.1 ×ˢ univ)
      ⟨mem_connectedComponent, trivial⟩ ⟨?_, trivial⟩⟩
    rw [hL, connectedComponent_eq hyx]
    have hsub : connectedComponentIn c.carrierᶜ (G.symm y) ⊆ G.source := by
      rw [hGs]
      exact connectedComponentIn_subset _ _
    refine (isPreconnected_connectedComponentIn.image G
      (G.contMDiffOn_toFun.continuousOn.mono hsub)).subset_connectedComponent
      ⟨G.symm y, mem_connectedComponentIn (hGs ▸ G.map_target hy), G.right_inv hy⟩ ⟨_, hit, rfl⟩
  refine ⟨{ E := E₂
            H := E₂
            model := 𝓡 2
            finrank_eq := by simp
            S := A.carrier
            orientation := A.orientation
            n := P.n
            link := L
            mem_interior := fun i t => by rw [hL]; exact P.mem_interior i t
            meets := hmeets }, G, rfl, ⟨hGs, ⟨_, _, hDs false, hDs true, ?_, hGt⟩, fun x hx => ?_⟩,
    hL⟩
  · rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hxy⟩
    exact Bool.false_ne_true (Prod.ext_iff.1 (hDi (a₁ := (false, x)) (a₂ := (true, y)) hxy.symm)).1
  · have hx' : e x ∈ g.source := hx.2
    exact (hgo _ hx').comp (he x) ((g.contMDiffOn_toFun.contMDiffAt
      (g.open_source.mem_nhds hx')).mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))

/-- A point off the circle lies in a part of the cut surface that meets the projection, in the form
of the source: a circle that separates its component leaves part of the projection on each side. -/
theorem forall_meets_iff (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
    (hc : ∀ i t, (P.link i t).1 ∉ c.carrier) :
    (∀ x ∉ c.carrier, ∃ i t, (P.link i t).1 ∈ connectedComponentIn c.carrierᶜ x) ↔
      (¬ IsPreconnected (connectedComponent (c 0 0) \ c.carrier) →
        ∀ x ∈ connectedComponent (c 0 0) \ c.carrier, ∃ i t,
          (P.link i t).1 ∈ connectedComponentIn (connectedComponent (c 0 0) \ c.carrier) x) := by
  set S' := connectedComponent (c 0 0)
  -- the projection meets each component of the surface
  have hmeets : ∀ x : P.S, ∃ i t, (P.link i t).1 ∈ connectedComponent x := fun x => by
    obtain ⟨i, t, h⟩ := P.meets (x, 0)
    exact ⟨i, t, continuous_fst.image_connectedComponent_subset (x, (0 : unitInterval))
      ⟨_, h, rfl⟩⟩
  have hcS : c.carrier ⊆ S' := by
    rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    rw [Subsingleton.elim i 0]
    exact (isPreconnected_range (c.contMDiff 0).continuous).subset_connectedComponent
      (mem_range_self 0) (mem_range_self t)
  constructor
  · rintro h - x ⟨hxS, hxc⟩
    obtain ⟨i, t, hit⟩ := h x hxc
    have hx : x ∈ connectedComponentIn c.carrierᶜ x := mem_connectedComponentIn hxc
    have hsub : connectedComponentIn c.carrierᶜ x ⊆ S' \ c.carrier := fun y hy =>
      ⟨by rw [show S' = connectedComponent x from connectedComponent_eq hxS]
          exact isPreconnected_connectedComponentIn.subset_connectedComponent hx hy,
        connectedComponentIn_subset _ _ hy⟩
    exact ⟨i, t, isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hsub hit⟩
  · intro h x hxc
    have hdiff : S' \ c.carrier ⊆ c.carrierᶜ := fun y hy => hy.2
    by_cases hxS : x ∈ S'
    · by_cases hpre : IsPreconnected (S' \ c.carrier)
      · obtain ⟨i, t, hit⟩ := hmeets (c 0 0)
        exact ⟨i, t, hpre.subset_connectedComponentIn ⟨hxS, hxc⟩ hdiff ⟨hit, hc i t⟩⟩
      · obtain ⟨i, t, hit⟩ := h hpre x ⟨hxS, hxc⟩
        exact ⟨i, t, connectedComponentIn_mono x hdiff hit⟩
    · obtain ⟨i, t, hit⟩ := hmeets x
      have hsub : connectedComponent x ⊆ c.carrierᶜ := fun y hy hyc => hxS <| by
        rw [show S' = connectedComponent y from connectedComponent_eq (hcS hyc),
          ← connectedComponent_eq hy]
        exact mem_connectedComponent
      exact ⟨i, t, isPreconnected_connectedComponent.subset_connectedComponentIn
        mem_connectedComponent hsub hit⟩

/-- **The condition on the circle of a destabilisation.** Let a circle on the surface miss the
projection of the link. The surface can be cut along the circle and capped, with the link kept,
exactly when the circle does not separate its component or leaves part of the projection in every
part of it. -/
theorem exists_isCutAlong_iff (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
    (hc : ∀ i t, (P.link i t).1 ∉ c.carrier) :
    (∃ (Q : SurfaceLink) (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (hn : P.n = Q.n),
      IsCutAlong P Q c g ∧
        ∀ i t, Q.link (Fin.cast hn i) t = (g (P.link i t).1, (P.link i t).2)) ↔
      (¬ IsPreconnected (connectedComponent (c 0 0) \ c.carrier) →
        ∀ x ∈ connectedComponent (c 0 0) \ c.carrier, ∃ i t,
          (P.link i t).1 ∈ connectedComponentIn (connectedComponent (c 0 0) \ c.carrier) x) := by
  rw [← forall_meets_iff P c hc]
  refine ⟨fun ⟨Q, g, hn, hcut, hlink⟩ x hx => ?_, exists_isCutAlong P c hc⟩
  by_contra! hno
  obtain ⟨X, e, -⟩ := exists_closedOrientedManifold P.finrank_eq P.orientation
  have : LocallyConnectedSpace X.carrier := ChartedSpace.locallyConnectedSpace E₂ X.carrier
  have : LocallyConnectedSpace P.S := e.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have hC : IsClosed c.carrier := (isCompact_iUnion fun i => c.isCompact_range_component i).isClosed
  have hopen : ∀ y, IsOpen (connectedComponentIn c.carrierᶜ y) := fun y =>
    hC.isOpen_compl.connectedComponentIn
  refine false_of_isCutAlong_of_disjoint hcut (K := P.link.carrier) ?_
    (image_carrier_of_forall hn hlink) (hopen x) ⟨x, mem_connectedComponentIn hx⟩
    (disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy) (fun y hy => ?_) ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    exact hc i t
  · by_cases hyc : y ∈ c.carrier
    · exact Or.inr hyc
    · obtain ⟨z, hz, hzx⟩ := mem_closure_iff.1 hy _ (hopen y) (mem_connectedComponentIn hyc)
      rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
      exact Or.inl (mem_connectedComponentIn hyc)
  · rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    exact hno i t

/-- **Vertical destabilisations exist** exactly for the links whose projection misses a circle
that does not separate its component or leaves part of the projection in every part of it. -/
theorem exists_isVerticalDestabilisation_iff (P : SurfaceLink) :
    (∃ Q, IsVerticalDestabilisation P Q) ↔ ∃ c : Knot.Link P.model P.S 1,
      (∀ i t, (P.link i t).1 ∉ c.carrier) ∧
        (¬ IsPreconnected (connectedComponent (c 0 0) \ c.carrier) →
          ∀ x ∈ connectedComponent (c 0 0) \ c.carrier, ∃ i t,
            (P.link i t).1 ∈ connectedComponentIn (connectedComponent (c 0 0) \ c.carrier) x) := by
  constructor
  · rintro ⟨Q, c, g, hn, hcut, hc, hlink⟩
    exact ⟨c, hc, (exists_isCutAlong_iff P c hc).1 ⟨Q, g, hn, hcut, hlink⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨Q, g, hn, hcut, hlink⟩ := (exists_isCutAlong_iff P c hc).2 h
    exact ⟨Q, c, g, hn, hcut, hc, hlink⟩

end Checks.VerticalCut
