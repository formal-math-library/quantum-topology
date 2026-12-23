/-
The symmetry of order three of the standard pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Half
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.LocalDegree

/-!
# Turning the standard pair of pants

The standard pair of pants has an orientation-preserving self-homeomorphism which permutes its
three circles cyclically, with their lowest points, and carries the standard seams onto
themselves.  Composed with a standard chart it gives a standard chart of the same pair of pants
with another boundary circle on the outside.

## Main results

* `BordismPresentation.GenusZero.exists_pantsRotation`.
* `BordismPresentation.GenusZero.exists_axialPantsRotation`: it commutes with conjugation and has
  given values on the circles.
* `BordismPresentation.GenusZero.exists_axialPantsRotation_eqOn_seamTriangle`: it is moreover affine
  on the triangle of the standard seams.
-/

open Set Metric
open scoped Topology

noncomputable section

namespace BordismPresentation.GenusZero

open Surface Surface.Planar

/-- The part of the standard pair of pants on its three circles. -/
theorem pants_boundary_eq :
    holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles =
      sphere 0 2 ∪ sphere (-1) (1 / 2) ∪ sphere 1 (1 / 2) := by
  have hc := PantsModel.circles_eq
  ext z
  rw [← PantsModel.carrier_eq, ← PantsModel.inner_eq, PantsModel.pants.mem_sdiff_inner]
  simp [PantsModel.pants, Fin.exists_fin_succ, or_assoc]

theorem conj_mem_pants_iff {z : ℂ} :
    ((starRingEnd ℂ) z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles) ∧
      ((starRingEnd ℂ) z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles) := by
  have h : ∀ a : ℝ, ‖(starRingEnd ℂ) z - (a : ℂ)‖ = ‖z - (a : ℂ)‖ := fun a => by
    rw [show (starRingEnd ℂ) z - (a : ℂ) = (starRingEnd ℂ) (z - (a : ℂ)) by simp,
      Complex.norm_conj]
  have h1 : ‖(starRingEnd ℂ) z - 1‖ = ‖z - 1‖ := by simpa using h 1
  have h2 : ‖(starRingEnd ℂ) z + 1‖ = ‖z + 1‖ := by simpa using h (-1)
  constructor <;>
    simp [holedDisc, openHoledDisc, pantsHoles, dist_eq_norm, h1, h2]

/-- The symmetry of the boundary permutes the three circles and the three real segments and
commutes with conjugation on the circles. -/
theorem boundaryTurn_boundary {z : ℂ} :
    (z ∈ holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles →
      boundaryTurn z ∈ holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles ∧
        boundaryTurn ((starRingEnd ℂ) z) = (starRingEnd ℂ) (boundaryTurn z) ∧
        boundaryTurn (boundaryTurn (boundaryTurn z)) = z) ∧
      (z ∈ axisPart → boundaryTurn z ∈ axisPart) := by
  constructor
  · intro hz
    rw [pants_boundary_eq] at hz ⊢
    simp only [mem_union, mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz ⊢
    have hc : ∀ a : ℝ, ‖(starRingEnd ℂ) z - (a : ℂ)‖ = ‖z - (a : ℂ)‖ := fun a => by
      rw [show (starRingEnd ℂ) z - (a : ℂ) = (starRingEnd ℂ) (z - (a : ℂ)) by simp,
        Complex.norm_conj]
    rcases hz with (h | h) | h
    · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.2 h
      obtain ⟨e₂, n₂⟩ := (boundaryTurn_circles _).1 n
      refine ⟨Or.inr n, ?_, ?_⟩
      · rw [((boundaryTurn_circles _).2.2 (by rw [Complex.norm_conj]; exact h)).1, e]
        simp [map_ofNat]
      · rw [((boundaryTurn_circles _).2.1 n₂).1, e₂, e]
        simp [map_ofNat]
        ring
    · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.1 h
      obtain ⟨e₂, n₂⟩ := (boundaryTurn_circles _).2.2 n
      refine ⟨Or.inl (Or.inl n), ?_, ?_⟩
      · rw [((boundaryTurn_circles _).2.1 (by simpa [h] using hc (-1))).1, e]
        simp [map_ofNat]
      · rw [((boundaryTurn_circles _).1 n₂).1, e₂, e]
        simp [map_ofNat]
        ring
    · obtain ⟨e, n⟩ := (boundaryTurn_circles z).1 h
      obtain ⟨e₂, n₂⟩ := (boundaryTurn_circles _).2.1 n
      refine ⟨Or.inl (Or.inr n), ?_, ?_⟩
      · rw [((boundaryTurn_circles _).1 (by simpa [h] using hc 1)).1, e]
        simp [map_ofNat]
      · rw [((boundaryTurn_circles _).2.2 n₂).1, e₂, e]
        simp [map_ofNat]
        ring
  · rintro ⟨x, (hx | hx) | hx, rfl⟩
    · exact ⟨_, Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ((boundaryTurn_ofReal x).1 hx).symm⟩
    · exact ⟨_, Or.inl (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩),
        ((boundaryTurn_ofReal x).2.1 hx).symm⟩
    · exact ⟨_, Or.inl (Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
        ((boundaryTurn_ofReal x).2.2 hx).symm⟩

theorem convex_seamTriangle : Convex ℝ seamTriangle := by
  intro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ s t hs ht hst
  have hle : |s * p.re + t * q.re| ≤ s * |p.re| + t * |q.re| := by
    rcases abs_cases (s * p.re + t * q.re) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      nlinarith [le_abs_self p.re, neg_le_abs p.re, le_abs_self q.re, neg_le_abs q.re]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] <;> nlinarith

theorem seamTurn_image_segment (p q : ℂ) :
    seamTurn '' segment ℝ p q = segment ℝ (seamTurn p) (seamTurn q) := by
  rw [segment_eq_image, segment_eq_image, image_image]
  refine image_congr fun t _ => ?_
  apply Complex.ext <;> simp [seamTurn] <;> ring

theorem seamTurn_points :
    seamTurn outerPoint = rightPoint ∧ seamTurn rightPoint = leftPoint ∧
      seamTurn leftPoint = outerPoint := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [seamTurn, outerPoint, leftPoint, rightPoint]

theorem points_mem_seamTriangle :
    outerPoint ∈ seamTriangle ∧ rightPoint ∈ seamTriangle ∧ leftPoint ∈ seamTriangle := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [outerPoint, leftPoint, rightPoint]

/-- The affine map of the triangle preserves orientation. -/
theorem isOrientationPreservingAt_seamTurn (x : ℂ) : IsOrientationPreservingAt seamTurn x := by
  set L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨-z.re / 2 - z.im, 3 / 4 * z.re - z.im / 2⟩
      map_add' := fun z w => by apply Complex.ext <;> simp <;> ring
      map_smul' := fun c z => by apply Complex.ext <;> simp <;> ring } with hL
  have hdet : 0 < L.det := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
    norm_num
  have h := ContinuousLinearMap.isOrientationPreservingAt_of_det_pos
    (LinearMap.toContinuousLinearMap L) (by simpa using hdet) x
  have e : seamTurn =
      (fun y : ℂ => y + (⟨-1, -(3 / 2)⟩ : ℂ)) ∘ LinearMap.toContinuousLinearMap L := by
    ext z
    apply Complex.ext <;> simp [seamTurn, hL] <;> ring
  rw [e]
  exact (isOrientationPreservingAt_add_right _ _).comp h

/-- **The axial symmetry of order three of the standard pair of pants, affine on the triangle of
the seams.**  An orientation-preserving homeomorphism of the standard pair of pants onto itself
commutes with conjugation, keeps the upper half plane, is the given symmetry on the three circles
and affine on the triangle of the standard seams, and so carries the seams to themselves. -/
theorem exists_axialPantsRotation_eqOn_seamTriangle :
    ∃ ρ : ℂ → ℂ, ContinuousOn ρ (holedDisc 2 pantsHoles) ∧
      BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
      (∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt ρ z) ∧
      (∀ z ∈ holedDisc 2 pantsHoles, ρ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ρ z) ∧
        (0 < z.im → 0 < (ρ z).im)) ∧
      EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles) ∧
      EqOn ρ seamTurn seamTriangle ∧
      (fun s => ρ '' s) '' standardSeams = standardSeams := by
  classical
  obtain ⟨f, hfc, hfb, hft, hfκ⟩ := exists_halfTurn
  set P := holedDisc 2 pantsHoles with hP
  set O := openHoledDisc 2 pantsHoles with hO
  set σ := (starRingEnd ℂ) with hσ
  set ρ : ℂ → ℂ := fun z => if z.im ≤ 0 then f z else σ (f (σ z)) with hρ
  have hlow : ∀ z, z.im ≤ 0 → ρ z = f z := fun z h => if_pos h
  have haxe : axisPart ⊆ lowerEdge := fun z hz => mem_lowerEdge.2 (Or.inr hz)
  have hrim : ∀ z, z ∈ P \ O → z.im ≤ 0 → z ∈ lowerEdge := fun z hz h => by
    rw [hP, hO, pants_boundary_eq] at hz
    simp only [mem_union, mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz
    exact mem_lowerEdge.2 (Or.inl ⟨h, by tauto⟩)
  -- a point of the lower half over a point of the edge
  have hback : ∀ z ∈ lowerHalf, f z ∈ lowerEdge →
      z = boundaryTurn (boundaryTurn (f z)) := fun z hz h => by
    obtain ⟨m1, -⟩ := boundaryTurn_lowerEdge h
    obtain ⟨m2, -⟩ := boundaryTurn_lowerEdge m1
    refine hfb.injOn hz m2.1 ?_
    rw [hfκ m2, (boundaryTurn_lowerEdge h).2]
  have haxis : ∀ z ∈ lowerHalf, (f z).im = 0 ↔ z.im = 0 := by
    intro z hz
    constructor
    · intro h
      have hm : f z ∈ axisPart := axisPart_eq.symm.subset ⟨hfb.mapsTo hz, h⟩
      rw [hback z hz (haxe hm)]
      exact (axisPart_eq.subset
        (boundaryTurn_boundary.2 (boundaryTurn_boundary.2 hm))).2
    · intro h
      have hm : z ∈ axisPart := axisPart_eq.symm.subset ⟨hz, h⟩
      rw [hfκ (haxe hm)]
      exact (axisPart_eq.subset (boundaryTurn_boundary.2 hm)).2
  have hupp : ∀ z ∈ P, 0 ≤ z.im → σ z ∈ lowerHalf ∧ ρ z = σ (f (σ z)) := by
    intro z hz h
    refine ⟨⟨conj_mem_pants_iff.1.2 hz, by simpa [hσ] using h⟩, ?_⟩
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [hlow z h0.ge]
      have hze : σ z = z := Complex.ext (by simp [hσ]) (by simp [hσ, ← h0])
      rw [hze]
      exact (Complex.conj_eq_iff_im.2 ((haxis z ⟨hz, h0.ge⟩).2 h0.symm)).symm
    · exact if_neg (not_le.2 h0)
  have hcont : ContinuousOn ρ P := by
    have hcov : P = lowerHalf ∪ {z | z ∈ P ∧ 0 ≤ z.im} := by
      ext z
      simp only [lowerHalf, mem_union, mem_ofPred_eq]
      exact ⟨fun h => (le_total z.im 0).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
    have hclosed : IsClosed P := by
      rw [hP, ← PantsModel.carrier_eq]
      exact PantsModel.pants.isClosed_carrier
    rw [hcov]
    refine (hfc.congr fun z hz => hlow z hz.2).union_of_isClosed ?_
      (hclosed.inter (isClosed_le Complex.continuous_im continuous_const))
      (hclosed.inter (isClosed_le continuous_const Complex.continuous_im))
    refine (Complex.continuous_conj.comp_continuousOn (hfc.comp
      Complex.continuous_conj.continuousOn fun z hz => (hupp z hz.1 hz.2).1)).congr
      fun z hz => (hupp z hz.1 hz.2).2
  have hconj : ∀ z ∈ P, ρ (σ z) = σ (ρ z) := fun z hz => by
    rcases le_total z.im 0 with h | h
    · obtain ⟨-, e⟩ := hupp (σ z) (conj_mem_pants_iff.1.2 hz) (by simpa [hσ] using h)
      rw [e, hlow z h]
      simp [hσ]
    · obtain ⟨m, e⟩ := hupp z hz h
      rw [e, hlow _ m.2]
      simp [hσ]
  have hneg : ∀ z ∈ P, z.im < 0 → (ρ z).im < 0 := fun z hz h => by
    rw [hlow z h.le]
    exact lt_of_le_of_ne (hfb.mapsTo ⟨hz, h.le⟩).2 fun e => h.ne ((haxis z ⟨hz, h.le⟩).1 e)
  have hpos : ∀ z ∈ P, 0 < z.im → 0 < (ρ z).im := fun z hz h => by
    have := hneg (σ z) (conj_mem_pants_iff.1.2 hz) (by simpa [hσ] using h)
    rw [hconj z hz] at this
    simpa [hσ] using this
  have hbij : BijOn ρ P P := by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun y hy => ?_⟩
    · rcases le_total z.im 0 with h | h
      · rw [hlow z h]; exact (hfb.mapsTo ⟨hz, h⟩).1
      · obtain ⟨m, e⟩ := hupp z hz h
        rw [e]; exact conj_mem_pants_iff.1.2 (hfb.mapsTo m).1
    · have same : ∀ {a b : ℂ}, a ∈ P → a.im ≤ 0 → b ∈ P → b.im ≤ 0 → ρ a = ρ b → a = b :=
        fun ha ha' hb hb' e =>
          hfb.injOn ⟨ha, ha'⟩ ⟨hb, hb'⟩ (by rwa [hlow _ ha', hlow _ hb'] at e)
      by_cases h1 : z.im ≤ 0 <;> by_cases h2 : w.im ≤ 0
      · exact same hz h1 hw h2 e
      · have h3 := hpos w hw (not_le.1 h2)
        rw [← e, hlow z h1] at h3
        exact absurd (hfb.mapsTo ⟨hz, h1⟩).2 (not_le.2 h3)
      · have h3 := hpos z hz (not_le.1 h1)
        rw [e, hlow w h2] at h3
        exact absurd (hfb.mapsTo ⟨hw, h2⟩).2 (not_le.2 h3)
      · exact (starRingEnd ℂ).injective (same (conj_mem_pants_iff.1.2 hz)
          (by simpa [hσ] using (not_le.1 h1).le) (conj_mem_pants_iff.1.2 hw)
          (by simpa [hσ] using (not_le.1 h2).le) (by rw [hconj z hz, hconj w hw, e]))
    · rcases le_total y.im 0 with h | h
      · obtain ⟨z, hz, e⟩ := hfb.surjOn ⟨hy, h⟩
        exact ⟨z, hz.1, (hlow z hz.2).trans e⟩
      · obtain ⟨z, hz, e⟩ := hfb.surjOn (show σ y ∈ lowerHalf from
          ⟨conj_mem_pants_iff.1.2 hy, by simpa [hσ] using h⟩)
        exact ⟨σ z, conj_mem_pants_iff.1.2 hz.1, by
          rw [hconj z hz.1, hlow z hz.2, e]; simp [hσ]⟩
  have hκ : EqOn ρ boundaryTurn (P \ O) := fun z hz => by
    rcases le_total z.im 0 with h | h
    · rw [hlow z h]
      exact hfκ (hrim z hz h)
    · obtain ⟨m, e⟩ := hupp z hz.1 h
      have hm : σ z ∈ P \ O := ⟨m.1, fun h' => hz.2 (conj_mem_pants_iff.2.1 h')⟩
      rw [e, hfκ (hrim _ hm m.2), (boundaryTurn_boundary.1 hz).2.1]
      simp [hσ]
  have hκ3 : ∀ y ∈ P \ O, boundaryTurn (boundaryTurn (boundaryTurn y)) = y :=
    fun y hy => (boundaryTurn_boundary.1 hy).2.2
  have hbd : ∀ z ∈ P, z ∈ P \ O ↔ ρ z ∈ P \ O := fun z hz => by
    refine ⟨fun h => hκ h ▸ (boundaryTurn_boundary.1 h).1, fun h => ?_⟩
    obtain ⟨m1, -⟩ := boundaryTurn_boundary.1 h
    obtain ⟨m2, -⟩ := boundaryTurn_boundary.1 m1
    exact hbij.injOn hz m2.1 (by rw [hκ m2, hκ3 _ h]) ▸ m2
  have hOP : O ⊆ P := by
    rw [hP, hO, ← PantsModel.carrier_eq, ← PantsModel.inner_eq]
    exact PantsModel.pants.inner_subset_carrier
  have hopen : BijOn ρ O O := by
    refine ⟨fun z hz => ?_, hbij.injOn.mono hOP, fun y hy => ?_⟩
    · by_contra hc
      exact ((hbd z (hOP hz)).2 ⟨hbij.mapsTo (hOP hz), hc⟩).2 hz
    · obtain ⟨z, hz, e⟩ := hbij.surjOn (hOP hy)
      refine ⟨z, ?_, e⟩
      by_contra hc
      exact ((hbd z hz).1 ⟨hz, hc⟩).2 (e ▸ hy)
  -- seams
  have htri : ∀ z ∈ seamTriangle, ρ z = seamTurn z := fun z hz => by
    rw [hlow z (by linarith [hz.2.2]), hft z hz]
  obtain ⟨tO, tR, tL⟩ := points_mem_seamTriangle
  obtain ⟨eO, eR, eL⟩ := seamTurn_points
  have hseg : ∀ {p q : ℂ}, p ∈ seamTriangle → q ∈ seamTriangle →
      ρ '' segment ℝ p q = segment ℝ (seamTurn p) (seamTurn q) := fun hp hq => by
    rw [← seamTurn_image_segment]
    exact image_congr fun z hz => htri z (convex_seamTriangle.segment_subset hp hq hz)
  have hseams : (fun s => ρ '' s) '' standardSeams = standardSeams := by
    simp only [standardSeams, image_insert_eq, image_singleton, hseg tL tR, hseg tL tO,
      hseg tR tO, eO, eR, eL]
    rw [segment_symm ℝ outerPoint leftPoint, segment_symm ℝ outerPoint rightPoint]
    ext s
    simp only [mem_insert_iff, mem_singleton_iff, segment_symm ℝ leftPoint rightPoint]
    tauto
  refine ⟨ρ, hcont, hbij, hopen, fun z hz => ?_, fun z hz => ⟨hconj z hz, hpos z hz⟩, hκ, htri,
    hseams⟩
  set z₀ : ℂ := ⟨0, -1⟩ with hz₀
  have hU : {w : ℂ | |w.re| < 1 / 4 ∧ -(5 / 4) < w.im ∧ w.im < -(3 / 4)} ∈ 𝓝 z₀ := by
    refine IsOpen.mem_nhds ?_ (by norm_num [hz₀])
    exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have heq : seamTurn =ᶠ[𝓝 z₀] ρ := Filter.eventuallyEq_of_mem hU fun w ⟨a, b, c⟩ =>
    (htri w ⟨by linarith, by linarith, by linarith⟩).symm
  have hz₀O : z₀ ∈ O := by
    rw [hO, Planar.mem_openHoledDisc_pants]
    norm_num [hz₀, Complex.norm_def, Complex.normSq_apply]
    all_goals rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hopenO : IsOpen O := hO ▸ PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by rw [Complex.finrank_real_complex]) hopenO (hcont.mono hOP) hopen.injOn
    (hO ▸ PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner) subset_rfl hz₀O hz
    ((isOrientationPreservingAt_seamTurn z₀).congr heq)

/-- **The axial symmetry of order three of the standard pair of pants.**  An orientation-preserving
homeomorphism of the standard pair of pants onto itself commutes with conjugation, keeps the
upper half plane, carries the standard seams to themselves, and on the three circles translates
the right hole to the left one and turns the left one to the outer circle and that to the right
one by reflected scalings. -/
theorem exists_axialPantsRotation :
    ∃ ρ : ℂ → ℂ, ContinuousOn ρ (holedDisc 2 pantsHoles) ∧
      BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
      (∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt ρ z) ∧
      (∀ z ∈ holedDisc 2 pantsHoles, ρ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (ρ z) ∧
        (0 < z.im → 0 < (ρ z).im)) ∧
      EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles) ∧
      (fun s => ρ '' s) '' standardSeams = standardSeams := by
  obtain ⟨ρ, hc, hb, hbo, ho, hconj, hκ, -, hs⟩ := exists_axialPantsRotation_eqOn_seamTriangle
  exact ⟨ρ, hc, hb, hbo, ho, hconj, hκ, hs⟩

/-- A map with the given values on the three circles permutes the circles and their lowest points
cyclically. -/
theorem image_circles_of_eqOn_boundaryTurn {ρ : ℂ → ℂ}
    (hκ : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles)) :
    ρ '' sphere 0 2 = sphere 1 (1 / 2) ∧ ρ '' sphere 1 (1 / 2) = sphere (-1) (1 / 2) ∧
      ρ '' sphere (-1) (1 / 2) = sphere 0 2 ∧
      ρ outerPoint = rightPoint ∧ ρ rightPoint = leftPoint ∧ ρ leftPoint = outerPoint := by
  have hsub : ∀ z, z ∈ sphere (0 : ℂ) 2 ∨ z ∈ sphere (-1 : ℂ) (1 / 2) ∨
      z ∈ sphere (1 : ℂ) (1 / 2) → z ∈ holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles :=
    fun z hz => by
      rw [pants_boundary_eq]
      simp only [mem_union]
      tauto
  have key : ∀ (a b : ℂ) (r r' : ℝ) (h : ℂ → ℂ),
      (∀ z ∈ sphere a r, ρ z = boundaryTurn z ∧ boundaryTurn z ∈ sphere b r') →
      (∀ y ∈ sphere b r', h y ∈ sphere a r ∧ boundaryTurn (h y) = y) →
      ρ '' sphere a r = sphere b r' := fun a b r r' h h1 h2 => subset_antisymm
    (by rintro _ ⟨z, hz, rfl⟩; rw [(h1 z hz).1]; exact (h1 z hz).2)
    fun y hy => ⟨h y, (h2 y hy).1, by rw [(h1 _ (h2 y hy).1).1, (h2 y hy).2]⟩
  have nO : ∀ z ∈ sphere (0 : ℂ) 2, boundaryTurn z ∈ sphere (1 : ℂ) (1 / 2) := fun z hz => by
    rw [mem_sphere_iff_norm]
    exact ((boundaryTurn_circles z).2.2 (mem_sphere_zero_iff_norm.1 hz)).2
  have nR : ∀ z ∈ sphere (1 : ℂ) (1 / 2), boundaryTurn z ∈ sphere (-1 : ℂ) (1 / 2) :=
    fun z hz => by
      rw [mem_sphere_iff_norm, sub_neg_eq_add]
      exact ((boundaryTurn_circles z).1 (mem_sphere_iff_norm.1 hz)).2
  have nL : ∀ z ∈ sphere (-1 : ℂ) (1 / 2), boundaryTurn z ∈ sphere (0 : ℂ) 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm]
    refine ((boundaryTurn_circles z).2.1 ?_).2
    rwa [mem_sphere_iff_norm, sub_neg_eq_add] at hz
  obtain ⟨pO, pR, pL⟩ := boundaryTurn_points
  refine ⟨key _ _ _ _ (boundaryTurn ∘ boundaryTurn)
      (fun z hz => ⟨hκ (hsub z (Or.inl hz)), nO z hz⟩)
      (fun y hy => ⟨nL _ (nR _ hy),
        (boundaryTurn_boundary.1 (hsub y (Or.inr (Or.inr hy)))).2.2⟩),
    key _ _ _ _ (boundaryTurn ∘ boundaryTurn)
      (fun z hz => ⟨hκ (hsub z (Or.inr (Or.inr hz))), nR z hz⟩)
      (fun y hy => ⟨nO _ (nL _ hy), (boundaryTurn_boundary.1 (hsub y (Or.inr (Or.inl hy)))).2.2⟩),
    key _ _ _ _ (boundaryTurn ∘ boundaryTurn)
      (fun z hz => ⟨hκ (hsub z (Or.inr (Or.inl hz))), nL z hz⟩)
      (fun y hy => ⟨nR _ (nO _ hy), (boundaryTurn_boundary.1 (hsub y (Or.inl hy))).2.2⟩),
    (hκ (hsub _ (Or.inl ?_))).trans pO, (hκ (hsub _ (Or.inr (Or.inr ?_)))).trans pR,
    (hκ (hsub _ (Or.inr (Or.inl ?_)))).trans pL⟩
  · simp [outerPoint]
  · simp [rightPoint]
  · rw [mem_sphere_iff_norm, leftPoint,
      show (-1 : ℂ) - Complex.I / 2 - -1 = -(Complex.I / 2) by ring]
    simp

/-- **The symmetry of order three of the standard pair of pants.**  There is an
orientation-preserving homeomorphism of the standard pair of pants onto itself which carries the
outer circle to the right hole, the right one to the left one and the left one to the outer
circle, lowest points to lowest points, and the standard seams to themselves. -/
theorem exists_pantsRotation :
    ∃ ρ : ℂ → ℂ, ContinuousOn ρ (holedDisc 2 pantsHoles) ∧
      BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
      (∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt ρ z) ∧
      ρ '' sphere 0 2 = sphere 1 (1 / 2) ∧ ρ '' sphere 1 (1 / 2) = sphere (-1) (1 / 2) ∧
      ρ '' sphere (-1) (1 / 2) = sphere 0 2 ∧
      ρ outerPoint = rightPoint ∧ ρ rightPoint = leftPoint ∧ ρ leftPoint = outerPoint ∧
      (fun s => ρ '' s) '' standardSeams = standardSeams := by
  obtain ⟨ρ, hc, hb, hbo, ho, -, hκ, hs⟩ := exists_axialPantsRotation
  obtain ⟨c0, c1, c2, v0, v1, v2⟩ := image_circles_of_eqOn_boundaryTurn hκ
  exact ⟨ρ, hc, hb, hbo, ho, c0, c1, c2, v0, v1, v2, hs⟩

end BordismPresentation.GenusZero
