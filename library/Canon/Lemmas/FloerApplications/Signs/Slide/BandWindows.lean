/-
Windows beside the arc of a slide, and the potential of its thin band.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandJump
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerAnalysis.Diag.Regions

/-!
# The windows of a thin slide

Circles `a` miss the arc of a slide and cross the circles before it.  There are windows and far
points beside the arc, among them two points over and under its middle and one of every region,
and a neighbourhood of the arc off `a` and their compact set.  For small parameters the thin
family cuts a region only along the arc, so a function that is constant off the three families
changes between far points of one region by the potential of the band.

## Main results

* `FarFloer.Signs.exists_bandWindows`: the windows, the neighbourhood and the potential.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- **The geometry of a matched slide.**  Windows of `(a, B.coreCurve)` beside the arc with the
given far points, a neighbourhood `U` of the arc off them and `a`, and a function `side`: for
small `ν` the two times of the band are off `a` and the cores, and across it the functions that
are constant off the three families change by `side` times the change of their jumps there. -/
theorem exists_bandWindows {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    {W : Set S} (hW : W.Finite)
    (hWoff : W ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) :
    ∃ (Q Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ)
      (q : S → ZMod 4 → S) (U : Set ℂ) (side : S → ℤ),
      W ⊆ Q ∧ IsWindowData a B.coreCurve Q Kw circ lo hi ch q ∧ IsOpen U ∧
      segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧
      Disjoint (B.chart '' U) (circleSet a) ∧ Disjoint (B.chart '' U) Kw ∧
      ∃ ν₀ > 0, ∀ ν η, IsThinParam B ν η → ν < ν₀ → IsCurveFamily (thinFamily B ν η) →
        Disjoint (circleSet (thinFamily B ν η)) Kw →
        (thinFamily B ν η B.slid (Circle.exp (-bandAngle B η)) ∉
            circleSet a ∪ circleSet B.coreCurve ∧
          thinFamily B ν η B.slid (Circle.exp (bandAngle B η)) ∉
            circleSet a ∪ circleSet B.coreCurve) ∧
        ∀ f : S → ℤ,
          (∀ u ∈ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \ circleSet (thinFamily B ν η),
            ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet B.coreCurve)) \
              circleSet (thinFamily B ν η)) u, f u' = f u) →
          ∀ m n : ℤ, HasJump f (thinFamily B ν η B.slid) (bandAngle B η) m →
          HasJump f (thinFamily B ν η B.slid) (-bandAngle B η) n →
          ∀ u ∈ Q, ∀ v ∈ Q,
            v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet B.coreCurve)) u →
            f v - f u = (side v - side u) * (m - n) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set σ := segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft with hσ
  set A := B.chart '' σ with hA
  set T := univ \ (circleSet a ∪ circleSet B.coreCurve) with hT
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  have hTo : IsOpen T := isOpen_univ.sdiff ((hclosed ha).union (hclosed hb))
  -- far points off the arc in every region
  obtain ⟨E₀, hE₀, -, hE₀off, hE₀meet⟩ :=
    Diag.exists_finite_meetsEveryRegion ha hb hab finite_empty (empty_disjoint _)
  have hunion : T = (⋃ k, range (a k) ∪ range (B.coreCurve k))ᶜ := by
    rw [hT, iUnion_union_distrib, ← compl_eq_univ_sdiff]
    rfl
  have hmove : ∀ e ∈ E₀, ∃ e', e' ∈ T \ A ∧ e' ∈ connectedComponentIn T e := fun e he => by
    have heT : e ∈ T := by
      rw [hunion]; exact fun h => disjoint_left.1 hE₀off he h
    obtain ⟨x, hx, hxA⟩ := (dense_compl_realSegment B.isDisc
      ((segment_subset_window B).trans B.window_subset)).inter_open_nonempty _
      hTo.connectedComponentIn ⟨e, mem_connectedComponentIn heT⟩
    exact ⟨x, ⟨connectedComponentIn_subset _ _ hx, hxA⟩, hx⟩
  choose! mv hmv hmv' using hmove
  set E := W ∪ mv '' E₀ with hE
  have hEoff : E ⊆ T \ A := by
    rintro x (hx | ⟨e, he, rfl⟩)
    exacts [hWoff hx, hmv e he]
  have hEmeet : ∀ x ∈ T, (connectedComponentIn T x ∩ E).Nonempty := fun x hx => by
    obtain ⟨e, he, hex⟩ := hE₀meet x (by rwa [hunion] at hx)
    have hex' : e ∈ connectedComponentIn T x := by rw [hunion]; exact hex
    refine ⟨mv e, ?_, Or.inr ⟨e, he, rfl⟩⟩
    rw [connectedComponentIn_eq hex']
    exact hmv' e he
  set U₀ := B.window ∩ (B.domain ∩ B.chart ⁻¹' (circleSet a)ᶜ) with hU₀
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, U, τ, s, hEQ, hfar, hUo, hσU, haU, hKU, hτ, hτδ, hmseg, hs⟩ :=
    exists_slideFarData (U₀ := U₀) ha hb hab (B.isOpen_window.inter
      (B.isDisc.contMDiffOn.continuousOn.isOpen_inter_preimage B.isDisc.isOpen
        (hclosed ha).isOpen_compl))
      (fun z hz => ⟨segment_subset_window B hz, B.window_subset (segment_subset_window B hz),
        fun h => disjoint_left.1 haA (mem_image_of_mem _ hz) h⟩)
      (disjoint_left.2 fun x ⟨z, hz, e⟩ hx => hz.2.2 (e.symm ▸ hx))
      (hW.union (hE₀.image _)) hEoff hEmeet
  have hout : 0 < outWidth B := by
    unfold outWidth
    linarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
      B.shape.keptRight_lt]
  refine ⟨Q, Kw, circ, lo, hi, ch, q, U, -s, fun x hx => hEQ (Or.inl hx), hfar, hUo, hσU,
    haU, hKU, (τ / outWidth B) ^ 2, by positivity, fun ν η P hν hc hcK => ?_⟩
  have hlow : √ν * outWidth B < τ :=
    (lt_div_iff₀ hout).1 ((Real.sqrt_lt' (by positivity)).2 hν)
  refine ⟨notMem_bandAngle P hτδ hlow hmseg, fun f hf m n hm hn u hu v hv huv => ?_⟩
  rw [hs _ hcK f hf u hu v hv huv, sub_eq_of_thinBand P ha hb hc hτδ hlow hmseg hf hm hn,
    Pi.neg_apply, Pi.neg_apply]
  ring

end FarFloer.Signs
