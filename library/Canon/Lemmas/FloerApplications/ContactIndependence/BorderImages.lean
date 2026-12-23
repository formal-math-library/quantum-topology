/-
Representatives that are images at the border, and systems of orientations that orient them alike.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.ContactIndependence.StripLogarithm
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Images at the border of the strip

The orientation of a Cauchy-Riemann operator over a disc is determined by the boundary of the disc
and by the frames there.  So a map `F` of manifolds compares the orientations of two representatives
as soon as the second is the image of the first on the edges of the strip and near its ends.

## Main definitions

* `Supplements.ContactIndependence.IsBorderImage`: images on the edges and near the ends.
* `Supplements.ContactIndependence.OrientsImages`: systems that orient such images alike.

## Main result

* `Supplements.ContactIndependence.isBorderImage_of_forall`: a representative that is the image
  wherever the first one is in an open set around the tori.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence

noncomputable section

namespace Supplements.ContactIndependence

variable {d d' : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace Y] [ChartedSpace (Fin d' → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y]

/-- At the point `p` the representative `r'` is the image of `r` under the map `F`: its map takes
the image of the value, and on the coordinates along `κ` its frame is the image of that of `r`. -/
def IsImageAt (F : X → Y) (κ : Fin d ↪ Fin d') (r : StripRep d X) (r' : StripRep d' Y)
    (p : ℝ × ℝ) : Prop :=
  r'.map p = F (r.map p) ∧ ∀ v, r'.frame p (extendCoord κ v) = (show Fin d' → ℂ from
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F (r.map p) (r.frame p v))

/-- The representative `r'` is the image of `r` *at the border*: on both edges of the strip, and at
late times at both ends. -/
def IsBorderImage (F : X → Y) (κ : Fin d ↪ Fin d') (r : StripRep d X) (r' : StripRep d' Y) : Prop :=
  (∀ t : ℝ, IsImageAt F κ r r' (0, t) ∧ IsImageAt F κ r r' (1, t)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ : ℤˣ, ∀ᶠ t : ℝ in atTop, IsImageAt F κ r r' (s, ((σ : ℤ) : ℝ) * t)

/-- The system `o'` *orients images* under `F` as `o` orients the representatives: for an image at
the border whose operator splits off that of the first representative, an extended framing has the
sign of the framing. -/
def OrientsImages (F : X → Y) {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) Y)} {Tα Tβ : Set X} {Tα' Tβ' : Set Y}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) Y)
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop :=
  ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Tα' ∩ Tβ')), F x = x' → F y = y' →
    ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (φ' : WhitneyClass Tα' Tβ' (x' : Y) y')
      (κ : Fin d ↪ Fin d') (r : StripRep d X) (r' : StripRep d' Y) (b : StripBorder d),
      r.IsOver φ → r'.IsOver φ' → IsBorderImage F κ r r' →
      IsSplitOff κ (r.operator J) (r'.operator J') →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      (extendBorder κ b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
        (stripForms d') →
        o'.sign φ' J' r' (extendBorder κ b) = o.sign φ J r b

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
  {r' : StripRep d' Y} {F : X → Y} {κ : Fin d ↪ Fin d'} {U : Set X}

/-- At an end the map tends to its end along every line. -/
theorem tendsto_map_end (hr : r.IsOver φ) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => r.map (s, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 z) := by
  obtain ⟨R, -, hR, -, hm, -⟩ := exists_rep_end hr he
  have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) z).tendsto.comp
    (tendsto_of_endLimit hm hs)
  rw [extChartAt_to_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop R] with t ht
  refine (extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (hR _ ⟨hs, mem_univ _⟩ ?_)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using ht

/-- At late times at both ends the map is in an open set around the tori. -/
theorem eventually_map_mem (hU : IsOpen U) (hα : Tα ⊆ U) (hr : r.IsOver φ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (σ : ℤˣ) : ∀ᶠ t : ℝ in atTop, r.map (s, ((σ : ℤ) : ℝ) * t) ∈ U := by
  have key : ∃ z ∈ U, r.HasEnd z σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨y, hα (mem_inter_of_isOver hr).2.1, hr.2.2.2.2.2.2⟩
    · exact ⟨x, hα (mem_inter_of_isOver hr).1.1, hr.2.2.2.2.2.1⟩
  obtain ⟨z, hz, he⟩ := key
  exact (tendsto_map_end hr he hs).eventually (hU.mem_nhds hz)

omit [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] in
/-- **Images over an open set** around the tori are images at the border. -/
theorem isBorderImage_of_forall (hU : IsOpen U) (hα : Tα ⊆ U) (hβ : Tβ ⊆ U) (hr : r.IsOver φ)
    (h : ∀ p ∈ strip, r.map p ∈ U → IsImageAt F κ r r' p) : IsBorderImage F κ r r' :=
  ⟨fun t => ⟨h _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (hβ (map_edge_mem hr t).2),
    h _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (hα (map_edge_mem hr t).1)⟩, fun _ hs σ =>
      (eventually_map_mem hU hα hr hs σ).mono fun _ ht => h _ ⟨hs, mem_univ _⟩ ht⟩

omit [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] in
/-- Maps that agree around the tori have the same images at the border. -/
theorem IsBorderImage.congr {G : X → Y} (h : IsBorderImage F κ r r') (hU : IsOpen U) (hα : Tα ⊆ U)
    (hβ : Tβ ⊆ U) (hFG : EqOn F G U) (hr : r.IsOver φ) : IsBorderImage G κ r r' := by
  have key : ∀ {p}, r.map p ∈ U → IsImageAt F κ r r' p → IsImageAt G κ r r' p := fun hp hi =>
    ⟨hi.1.trans (hFG hp), fun v => by
      rw [hi.2 v, (hFG.eventuallyEq_of_mem (hU.mem_nhds hp)).mfderiv_eq]
      rfl⟩
  exact ⟨fun t => ⟨key (hβ (map_edge_mem hr t).2) (h.1 t).1, key (hα (map_edge_mem hr t).1)
    (h.1 t).2⟩, fun s hs σ => (h.2 s hs σ).mp ((eventually_map_mem hU hα hr hs σ).mono
      fun _ => key)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] in
/-- **The boundary of an image**: discs whose representatives are images at the border have
boundaries that are images. -/
theorem IsBorderImage.eq_on_circle {Tα' Tβ' : Set Y} {x' y' : Y} (h : IsBorderImage F κ r r')
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    {v : C(closedBall (0 : ℂ) 1, Y)} (hv : IsWhitneyDisk Tα' Tβ' x' y' v) (hx : F x = x')
    (hy : F y = y') (hru : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hrv : ∀ p ∈ strip, r'.map p = diskExtension v (stripPoint p)) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) : v z = F (u z) := by
  by_cases hI : (z : ℂ) = Complex.I
  · rw [hv.2.1 z hI, hu.2.1 z hI, hy]
  by_cases hnI : (z : ℂ) = -Complex.I
  · rw [hv.1 z hnI, hu.1 z hnI, hx]
  set t := (stripInv (z : ℂ)).im
  have key : ∀ s : ℝ, (stripInv (z : ℂ)).re = s → s ∈ Icc (0 : ℝ) 1 →
      r.map (s, t) = u z ∧ r'.map (s, t) = v z := fun s hs hs' => by
    have h1 : stripPoint (s, t) = z := by
      refine Eq.trans ?_ (stripMap_stripInv_of_ne hz.le hnI hI)
      rw [stripPoint, stripMap, ← hs, show ((stripInv (z : ℂ)).re : ℂ) + Complex.I * (t : ℂ) =
        stripInv z by rw [mul_comm]; exact Complex.re_add_im _]
      ring_nf
    rw [hru _ ⟨hs', mem_univ _⟩, hrv _ ⟨hs', mem_univ _⟩, h1, diskExtension, dif_pos z.2,
      diskExtension, dif_pos z.2]
    exact ⟨rfl, rfl⟩
  rcases lt_trichotomy (z : ℂ).re 0 with hr | hr | hr
  · obtain ⟨h1, h2⟩ := key 0 (re_stripInv_eq_zero hz hr) ⟨le_rfl, zero_le_one⟩
    rw [← h1, ← h2, (h.1 t).1.1]
  · have h1 := Complex.normSq_apply (z : ℂ)
    rw [Complex.normSq_eq_norm_sq, hz, hr, one_pow, zero_mul, zero_add] at h1
    rcases mul_self_eq_one_iff.1 h1.symm with hi | hi
    exacts [absurd (Complex.ext hr hi) hI, absurd (Complex.ext (by simp [hr]) (by simp [hi])) hnI]
  · obtain ⟨h1, h2⟩ := key 1 (re_stripInv_eq_one hz hr) ⟨zero_le_one, le_rfl⟩
    rw [← h1, ← h2, (h.1 t).2.1]

end Supplements.ContactIndependence

end
