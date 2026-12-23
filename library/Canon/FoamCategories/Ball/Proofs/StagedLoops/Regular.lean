/-
Runs of a family of links with regular projection are carried steps.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places
import Canon.Lemmas.FloerLinks.PlanarStep.Motion

/-!
# Runs with regular projection

While the projection of a moving link stays regular, one diagram draws all the links, moved along
by homeomorphisms of the plane.  A point that stays over double points keeps its crossing and one
that stays away from them keeps its free arc, so the run is a planar event that carries the marks
and the tracked pieces.

## Main results

* `FloerLinks.Sweep.exists_placed_step`: a placed drawing goes along such an isotopy.
* `FloerLinks.Sweep.exists_isPlacedAt_of_regular`: places are kept along such a run.
* `FloerLinks.Sweep.isCarriedBetween_of_regular`: **regular runs are carried.**
-/

noncomputable section

open GlFoam FoamCat Knot Set Diagram
open FoamCat.DrawingCode (IsDouble)
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- What at all times is one of finitely many moving points that never meet stays the same one. -/
theorem eq_of_forall_exists_eq {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {S : Set ℝ} (hS : IsPreconnected S) {g : ℝ → X} (hg : ContinuousOn g S) {c : ι → ℝ → X}
    (hc : ∀ i, ContinuousOn (c i) S) (hne : ∀ t ∈ S, Function.Injective fun i => c i t)
    (hmem : ∀ t ∈ S, ∃ i, g t = c i t) {i : ι} {a : ℝ} (ha : a ∈ S) (hi : g a = c i a) {b : ℝ}
    (hb : b ∈ S) : g b = c i b := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have hcl : ∀ j, IsClosed {t : S | g t = c j t} := fun j =>
    isClosed_eq hg.domRestrict (hc j).domRestrict
  have hcompl : {t : S | g t = c i t}ᶜ = ⋃ j : {j // j ≠ i}, {t : S | g t = c j t} := by
    ext t
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hmem t t.2
      exact ⟨j, fun e => h (e ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ h
      exact hji (hne t t.2 (hj.symm.trans h))
  have hopen : IsOpen {t : S | g t = c i t} :=
    isClosed_compl_iff.1 (hcompl ▸ isClosed_iUnion_of_finite fun j => hcl j)
  have hu := IsClopen.eq_univ ⟨hcl i, hopen⟩ ⟨⟨a, ha⟩, hi⟩
  exact (eq_univ_iff_forall.1 hu ⟨b, hb⟩ :)

/-- Solutions of a continuous family of increasing equations depend continuously on the time. -/
theorem continuousOn_of_strictMono {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hmono : ∀ t, StrictMono (φ t)) {S : Set ℝ} {c s : ℝ → ℝ} (hc : ContinuousOn c S)
    (hs : ∀ t ∈ S, φ t (s t) = c t) : ContinuousOn s S := by
  intro t₀ ht₀
  have hval : ∀ r, ContinuousWithinAt (fun t => φ t r) S t₀ := fun r =>
    (hφ.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h : φ t₀ r < c t₀ := hs t₀ ht₀ ▸ hmono t₀ hr
    filter_upwards [(hval r).eventually_lt (hc t₀ ht₀) h, self_mem_nhdsWithin] with t ht htS
    rw [← hs t htS] at ht
    exact (hmono t).lt_iff_lt.1 ht
  · have h : c t₀ < φ t₀ r := hs t₀ ht₀ ▸ hmono t₀ hr
    filter_upwards [(hc t₀ ht₀).eventually_lt (hval r) h, self_mem_nhdsWithin] with t ht htS
    rw [← hs t htS] at ht
    exact (hmono t).lt_iff_lt.1 ht

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A placed drawing goes along** an isotopy with regular projection on which the marks stay
over double points and the tracked points away from them. -/
theorem exists_placed_step (hN : 2 ≤ N) (f : Link.Isotopy L L') (h₀ : f.toFun 0 = L)
    (h₁ : f.toFun 1 = L')
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (f.toFun t))
    {A : α → Fin n} {μ : α → ℝ → ℝ} (hμ : ∀ e, ContinuousOn (μ e) (Icc 0 1))
    (hdouble : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, IsDouble (f.toFun t) (f.toFun t (A e) (μ e t)))
    {C : P → Fin n} {τ : P → ℝ → ℝ} (hτ : ∀ p, ContinuousOn (τ p) (Icc 0 1))
    (hfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ¬ IsDouble (f.toFun t) (f.toFun t (C p) (τ p t)))
    {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings} {π : P → a.diagram.Piece}
    (ha : IsPlacedAt a m π (fun e => (A e, μ e 0)) fun p => (C p, τ p 0)) :
    ∃ (b : SameLink.Drawing L') (m' : α → Fin b.diagram.numCrossings)
      (π' : P → b.diagram.Piece),
      IsPlacedAt b m' π' (fun e => (A e, μ e 1)) (fun p => (C p, τ p 1)) ∧
        IsCarriedIsotopy N k a b m m' π π' f := by
  obtain ⟨D, h, hu, hap, hd⟩ := a
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i => f.contDiff_apply i
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := PlanarStep.exists_planeMotion hsm hreg
  have hend : ∀ i s, f.toFun 1 i s = L' i s := fun i s => by rw [h₁]
  have hd₀ : Draws D (f.toFun 0) h := h₀.symm ▸ hd
  have hdraws : ∀ t ∈ Icc (0 : ℝ) 1, Draws D (f.toFun t) (h.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hd₀ (fun i => (hsm i).continuous) hreg hG hG0 hφ hφc hφ0 hGF ht
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a point moving along the link moves continuously over the plane
  have hproj : ∀ i {s : ℝ → ℝ}, ContinuousOn s (Icc 0 1) →
      ContinuousOn (fun t => planeProj (f.toFun t i (s t))) (Icc 0 1) := fun i s hs =>
    (show Continuous planeProj by unfold planeProj; fun_prop).comp_continuousOn
      ((hsm i).continuous.comp_continuousOn (continuousOn_id.prodMk hs))
  obtain ⟨hm, hπ⟩ := ha
  refine ⟨⟨D, h.trans (G 1), hu, hap, h₁ ▸ hdraws 1 h11⟩, m, π, ⟨fun e q hq => ?_, fun p => ?_⟩, ?_⟩
  · -- the mark keeps its crossing
    choose q' hq' using fun c : Fin D.numCrossings => Placement.exists_crossPoint (D := D) c
    have hkeep := eq_of_forall_exists_eq isPreconnected_Icc (hproj (A e) (hμ e))
      (c := fun c t => G t (h (q' c)))
      (fun c => (hG.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun t _ c c' he => Placement.crossPoint_injective (hq' c).1
        (((G t).injective.comp h.injective) he ▸ (hq' c').1))
      (fun t ht => by
        obtain ⟨hx, y, hy, hne, hxy⟩ := hdouble t ht e
        obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double (hdraws t ht) hx hy hne.symm
          hxy.symm
        exact ⟨c, by rw [← Placement.crossPoint_unique hc (hq' c).1]; exact
          ((h.trans (G t)).apply_symm_apply _).symm⟩)
      (i := m e) h01 (by rw [hG0, h₀]; exact (hm e _ (hq' _).1).symm) h11
    rw [Placement.crossPoint_unique hq (hq' (m e)).1]
    exact hkeep.symm.trans (congrArg planeProj (hend (A e) (μ e 1)))
  · -- the tracked point keeps its free arc
    obtain ⟨e, he, hpe, z, hz, hzx⟩ := hπ p
    choose s hs using fun t => (hφ t (C p)).surjective (τ p t)
    have hsc : ContinuousOn s (Icc 0 1) := continuousOn_of_strictMono (hφc (C p))
      (fun t => (hφ t (C p)).strictMono) (hτ p) fun t _ => hs t
    have hs0 : s 0 = τ p 0 := by rw [← hs 0, hφ0]
    have hmove : ∀ t ∈ Icc (0 : ℝ) 1, G t (planeProj (f.toFun 0 (C p) (s t))) =
        planeProj (f.toFun t (C p) (τ p t)) := fun t ht => by rw [hGF t ht, hs t]
    have hpath : JoinedIn (h '' freeSupport D) (planeProj (f.toFun 0 (C p) (τ p 0)))
        (planeProj (f.toFun 0 (C p) (s 1))) := by
      refine JoinedIn.ofLine (f := fun t => planeProj (f.toFun 0 (C p) (s t))) ?_ (by rw [hs0]) rfl
        ?_
      · exact ((show Continuous planeProj by unfold planeProj; fun_prop).comp
          ((hsm (C p)).continuous.comp (continuous_const.prodMk continuous_id))).comp_continuousOn
          hsc
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨w, hw, hwe⟩ := (planeProj_mem_image_freeSupport
        (⟨D, h.trans (G t), hu, hap, hdraws t ht⟩ : SameLink.Drawing (f.toFun t))).2 (hfree t ht p)
      exact ⟨w, hw, (G t).injective (hwe.trans (hmove t ht).symm)⟩
    refine ⟨e, he, hpe, z, hz, ?_⟩
    show JoinedIn (h.trans (G 1) '' freeSupport D) (G 1 (h z))
      (planeProj (L' (C p) (τ p 1)))
    rw [← hend, ← hmove 1 h11, show ⇑(h.trans (G 1)) = G 1 ∘ h from rfl, image_comp]
    rw [h₀] at hpath ⊢
    exact (hzx.trans hpath).map (G 1).continuous
  · -- the planar event
    choose e he hpe z hz hzx using hπ
    obtain ⟨F, hF, -⟩ := exists_isotopyMap_refl (N := N) hu
    have hp := isPowerNormal_of_isTracingMap hN hF
    have hc := (isCarried_of_isTracingMap hF (m := m) (m' := m) (fun _ => rfl)
      (π := fun p => .inl (e p)) (π' := fun p => .inl (e p))
      fun p => ⟨isThinPiece_of_isPlain hu (he p), isThinPiece_of_isPlain hu (he p),
        (image_id' _).subset⟩).move
      (fun p => slidesTo_of_passages hu (hpe p))
      fun p => slidesTo_one_symm (slidesTo_of_passages hu (hpe p))
    refine ⟨F, hc, hp, fun S hS => ?_⟩
    let a₀ : SameLink.Drawing L := ⟨D, h, hu, hap, hd⟩
    let b₀ : SameLink.Drawing L' := ⟨D, h.trans (G 1), hu, hap, h₁ ▸ hdraws 1 h11⟩
    have hT : (f.track (Equiv.refl _) fun _ _ => rfl).IsTrackOf f := f.isTrackOf_track _ _
    refine Ball.isMovieMap_of_isotopicB (IsMovieMap.event (X := a₀.toDrawnLink)
      (Y := b₀.toDrawnLink) (S := f.track (Equiv.refl _) fun _ _ => rfl)
      (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, f.toFun, fun t => h.trans (G t),
        hF.isIsotopyMap, rfl, ⟨hsm, fun t _ x => Iff.rfl⟩, hG.comp (continuous_fst.prodMk
          (h.continuous.comp continuous_snd)), hdraws, fun x _ => hG0 (h x), fun x _ => rfl⟩)
      (LinkCobordism.SameFrames.refl _).isotopicB) ?_
    exact Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self f) hS hT

variable {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y : ℝ} {A : α → Fin n}
  {μ : α → ℝ → ℝ} {C : P → Fin n} {τ : P → ℝ → ℝ}

/-- **Places are kept along a run with regular projection**, by a carried step. -/
theorem exists_isPlacedAt_of_regular (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hxy : x ≤ y)
    (hreg : ∀ u ∈ Icc x y, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u))
    (hμ : ∀ e, ContinuousOn (μ e) (Icc x y))
    (hdouble : ∀ u ∈ Icc x y, ∀ e, IsDouble (Q u) (Q u (A e) (μ e u)))
    (hτ : ∀ p, ContinuousOn (τ p) (Icc x y))
    (hfree : ∀ u ∈ Icc x y, ∀ p, ¬ IsDouble (Q u) (Q u (C p) (τ p u)))
    {a : SameLink.Drawing (Q x)} {m : α → Fin a.diagram.numCrossings} {π : P → a.diagram.Piece}
    (ha : IsPlacedAt a m π (fun e => (A e, μ e x)) fun p => (C p, τ p x)) :
    ∃ (b : SameLink.Drawing (Q y)) (m' : α → Fin b.diagram.numCrossings)
      (π' : P → b.diagram.Piece),
      IsPlacedAt b m' π' (fun e => (A e, μ e y)) (fun p => (C p, τ p y)) ∧
        IsCarriedIsotopy N k a b m m' π π' (Link.Isotopy.alongTo hQ rfl rfl) := by
  let w : ℝ → ℝ := fun t => x + Link.Isotopy.profile t • (y - x)
  have hw : ∀ t, w t ∈ Icc x y := fun t => by
    obtain ⟨h₀, h₁⟩ := Link.Isotopy.profile_mem_Icc t
    simp only [w, smul_eq_mul, mem_Icc]
    constructor <;> nlinarith
  have hwc : ContinuousOn w (Icc 0 1) := (continuous_const.add
    (Link.Isotopy.contDiff_profile.continuous.smul continuous_const)).continuousOn
  have hw0 : w 0 = x := by simp [w, Link.Isotopy.profile_of_le]
  have hw1 : w 1 = y := by simp [w, Link.Isotopy.profile_of_ge (t := 1) (by norm_num)]
  obtain ⟨b, m', π', hb, hstep⟩ := exists_placed_step (k := k) hN
    (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) (congrArg Q hw0)
    (congrArg Q hw1) (fun t _ => hreg _ (hw t)) (μ := fun e t => μ e (w t))
    (fun e => (hμ e).comp hwc fun t _ => hw t) (fun t _ => hdouble _ (hw t))
    (τ := fun p t => τ p (w t)) (fun p => (hτ p).comp hwc fun t _ => hw t)
    (fun t _ => hfree _ (hw t)) (a := a) (m := m) (π := π) (by rw [hw0]; exact ha)
  exact ⟨b, m', π', by rwa [hw1] at hb, hstep⟩

/-- **A run with regular projection is carried** between the marks that stay over double points
and the tracked points that stay away from them. -/
theorem isCarriedBetween_of_regular (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hxy : x ≤ y)
    (hreg : ∀ u ∈ Icc x y, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u))
    (hμ : ∀ e, ContinuousOn (μ e) (Icc x y))
    (hdouble : ∀ u ∈ Icc x y, ∀ e, IsDouble (Q u) (Q u (A e) (μ e u)))
    (hτ : ∀ p, ContinuousOn (τ p) (Icc x y))
    (hfree : ∀ u ∈ Icc x y, ∀ p, ¬ IsDouble (Q u) (Q u (C p) (τ p u))) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      (fun e => (A e, μ e x)) (fun e => (A e, μ e y)) (fun p => (C p, τ p x))
      (fun p => (C p, τ p y)) := fun a b m m' π π' ha hb => by
  obtain ⟨b₀, m₀, π₀, hb₀, hstep⟩ :=
    exists_isPlacedAt_of_regular (k := k) hN hQ hxy hreg hμ hdouble hτ hfree ha
  exact IsCarriedBetween.of_drawings hN hQ ha hb₀ hstep ha hb

end FloerLinks.Sweep

end
