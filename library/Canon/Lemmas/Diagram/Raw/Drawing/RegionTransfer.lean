/-
Carrying the regions of one drawing to those of another by a map of points.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionPoints

/-!
# Carrying regions from one drawing to another

A map of the plane that is continuous outside a compact set `K` and carries the complement of a
drawing and `K` into the complement of a second drawing carries regions to regions, provided `K`
neither separates nor meets the drawing in a disconnected set.  It is a map of the values: the
winding numbers of the image depend only on those of the point.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.exists_valueMap`;
* `Diagram.RawPD.ComplexDrawing.eventually_mem_of_tendsto`: an image of the points next to a curve
  lies on the side of its direction.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {A' : P'.ComplexDrawing o' k'}

/-- The points that approach a simple point of a curve in the direction `w` lie where the points
next to it in that direction lie. -/
theorem eventually_mem_of_tendsto {i : Fin k} {t : ℝ} (hs : A.IsSimple i t) {w : ℂ}
    (hw : cross (A.velocity i t) w ≠ 0) {s : Set ℂ}
    (hcomp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ → ∀ x ∈ S, ∀ y ∈ S, x ∈ s → y ∈ s)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * w ∈ s) {f : ℝ → ℂ}
    (hf : Tendsto (fun ε : ℝ => (f ε - A.curve i t) / ε) (𝓝[>] 0) (𝓝 w)) :
    ∀ᶠ ε in 𝓝[>] 0, f ε ∈ s := by
  obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ := A.exists_thin_region hs hw
  obtain ⟨ε₀, hε₀, hεI⟩ := (h.and (Ioo_mem_nhdsGT hR)).exists
  filter_upwards [Ioo_mem_nhdsGT hR, hf.eventually (Metric.ball_mem_nhds w hη)] with ε hε hb
  rw [dist_eq_norm] at hb
  refine hcomp T hTpre hTsub _ (hT t (by simpa using hη) w (by simpa using hη) ε₀ hεI) _ ?_ hε₀
  have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  simpa [mul_div_cancel₀ _ hne] using hT t (by simpa using hη) _ hb ε hε

namespace PartData

variable {ι ι' : Type} {L L' : ℕ} (M : A.PartData ι L) (M' : A'.PartData ι' L')

/-- The winding numbers about the parts of a drawing are constant on connected sets off it. -/
theorem partWinding_eq_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : ∀ i, Disjoint S (M.partSet i)) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    (fun i => M.partWinding i x) = fun i => M.partWinding i y :=
  funext fun i => M.isPieceFamily.eq_of_isPreconnected i S hS (hsub i) x hx y hy

/-- The winding numbers next to a dart, along points approaching its arc from the right. -/
theorem eventually_eq_sideValue_of_tendsto [DecidableEq ι] [Finite ι] {d : P.Dart} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (A.len d)) {w : ℂ}
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) {f : ℝ → ℂ}
    (hf : Tendsto (fun ε : ℝ => (f ε - A.curve (A.comp d) (A.par d + o.sgn d * θ)) / ε)
      (𝓝[>] 0) (𝓝 w)) :
    ∀ᶠ ε in 𝓝[>] 0, (∀ i, f ε ∉ M.partSet i) ∧ (fun i => M.partWinding i (f ε)) =
        M.sideValue d := by
  refine eventually_mem_of_tendsto (A := A)
    (s := {q | (∀ i, q ∉ M.partSet i) ∧ (fun i => M.partWinding i q) = M.sideValue d})
    (A.isSimple_arc d hθ) (fun h => ?_) (fun S hS hsub x hx y hy hxs => ?_) ?_ hf
  · rw [cross_real_mul_left, h, mul_zero] at hw
    exact lt_irrefl 0 hw
  · have hd : ∀ i, Disjoint S (M.partSet i) := fun i =>
      disjoint_left.2 fun q hq hq' => hsub hq (M.partSet_subset_support i hq')
    exact ⟨fun i h => (hd i).le_bot ⟨hy, h⟩,
      (M.partWinding_eq_of_isPreconnected hS hd hy hx).trans hxs.2⟩
  · exact (M.eventually_partWinding_eq_sideValue hθ hw).mono fun ε h => ⟨h.1, funext h.2⟩

/-- **A map of points off the two drawings gives a map of the regions.**  `h` is continuous off
the first drawing and the compact set `K` and goes off the second drawing; `K` does not separate
the plane and meets the first drawing in a connected set.  Then the winding numbers of `h x` about
the second drawing are a function of those of `x` about the first. -/
theorem exists_valueMap [Finite ι] {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) (hconn : IsPreconnected ((⋃ i, M.partSet i) ∩ K)) (h : ℂ → ℂ)
    (hcont : ContinuousOn h ((⋃ i, M.partSet i) ∪ K)ᶜ)
    (hmaps : ∀ x, (∀ i, x ∉ M.partSet i) → x ∉ K → ∀ i, h x ∉ M'.partSet i) :
    ∃ g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ),
      ∀ x, (∀ i, x ∉ M.partSet i) → x ∉ K →
        g (fun i => M.partWinding i x) = fun i => M'.partWinding i (h x) := by
  classical
  refine ⟨fun v => if hv : ∃ x, (∀ i, x ∉ M.partSet i) ∧ x ∉ K ∧
      (fun i => M.partWinding i x) = v then fun i => M'.partWinding i (h hv.choose) else 0,
    fun x hx hxK => ?_⟩
  have hv : ∃ y, (∀ i, y ∉ M.partSet i) ∧ y ∉ K ∧
      (fun i => M.partWinding i y) = fun i => M.partWinding i x := ⟨x, hx, hxK, rfl⟩
  beta_reduce
  rw [dif_pos hv]
  obtain ⟨hy, hyK, hyx⟩ := hv.choose_spec
  set y := hv.choose
  have h1 : x ∈ connectedComponentIn (⋃ i, M.partSet i)ᶜ y :=
    M.mem_connectedComponentIn_of_partWinding_eq hy hx fun i => congrFun hyx i
  have h2 : x ∈ connectedComponentIn Kᶜ y :=
    hKc.subset_connectedComponentIn hyK (subset_refl _) hxK
  have h3 := Jordan.mem_connectedComponentIn_union
    (isCompact_iUnion fun i => M.isPieceFamily.isCompact i) hK hconn h1 h2
  set C := connectedComponentIn ((⋃ i, M.partSet i) ∪ K)ᶜ y
  have hy' : y ∈ C := mem_connectedComponentIn (show y ∈ ((⋃ i, M.partSet i) ∪ K)ᶜ from
    fun h => h.elim (fun h => let ⟨i, hi⟩ := mem_iUnion.1 h; hy i hi) hyK)
  refine M'.partWinding_eq_of_isPreconnected (isPreconnected_connectedComponentIn.image h
    (hcont.mono (connectedComponentIn_subset _ _))) (fun i => disjoint_left.2 ?_)
    (mem_image_of_mem h hy') (mem_image_of_mem h h3)
  rintro _ ⟨z, hz, rfl⟩
  have hz' := connectedComponentIn_subset _ _ hz
  exact hmaps z (fun i h => hz' (.inl (mem_iUnion.2 ⟨i, h⟩))) (fun h => hz' (.inr h)) i

end PartData

end Diagram.RawPD.ComplexDrawing

end
