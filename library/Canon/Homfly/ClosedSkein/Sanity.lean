/-
Tests for the framed Homfly skein of link diagrams in a plane surface.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.BoxCircle
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Homfly.EmptyPart
import Canon.Lemmas.Homfly.Annulus.TurnedLoop
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Homfly.WritheForm

/-!
# Tests for the skein of link diagrams in a plane surface

A trivial circle in the plane is `(v⁻¹ - v) / z` times the empty diagram, two linear forms show
that the skein is not zero, and over a planar surface the skein is `Homfly.SurfaceSkein` without
marked points.
-/

namespace Homfly.ClosedSkeinSanity

noncomputable section

open Set AxisStrands PlaneCircle
open scoped ContDiff

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

lemma isChartIn_id : IsChartIn (thickening (univ : Set ℂ)) id :=
  ⟨Skein.isOrientedBall_id, fun p _ => by simp [thickening]⟩

/-- The trivial circle in the plane. -/
abbrev circleLink : ClosedLink univ :=
  ⟨circle, isSurfaceTangle_circle⟩

lemma empty_points : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ :=
  (points_eq_empty_iff _).2 ⟨rfl, rfl⟩

lemma circle_points : circleLink.1.points = trivialCircle :=
  points_circle

lemma trivialCircle_in_cube {q} (hq : q ∈ trivialCircle) : q.1 ∈ Skein.standardBall :=
  mem_standardBall_of_mem_points (points_circle.symm ▸ hq)

/-- The relation of a trivial circle: `z` times the circle is `v⁻¹ - v` times the empty diagram,
and when `z` is invertible the circle has the value `(v⁻¹ - v) / z`. -/
theorem circle_relation :
    z • ClosedSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ =
        ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) ∧
      ∀ w : Rˣ, (w : R) = z → ClosedSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ =
        (((↑v⁻¹ : R) - v) * ↑w⁻¹) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  have hmem : Finsupp.single (Quot.mk _ (ClosedLink.empty univ)) ((↑v⁻¹ : R) - v) -
      Finsupp.single (Quot.mk _ circleLink) z ∈ circleRelators (univ : Set ℂ) v z := by
    refine ⟨id, _, _, isChartIn_id, ?_, ?_, ?_, rfl⟩
    · show _ ∩ _ = _
      rw [empty_points]
      simp
    · show _ ∩ _ = _
      rw [circle_points]
      simp
    · show _ \ _ = _ \ _
      rw [empty_points, circle_points]
      ext q
      simpa using fun hq => trivialCircle_in_cube hq
  have h : z • ClosedSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
    symm
    rw [← sub_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
    simpa [Finsupp.smul_single] using hmem
  refine ⟨h, fun w hw => ?_⟩
  subst hw
  rw [mul_comm, mul_smul, ← h, smul_smul, Units.inv_mul, one_smul]

/-- If `v⁻¹ = v`, the empty diagram is no multiple of the circle, so the skein of the plane is not
zero and a circle can vanish. -/
theorem empty_ne_smul_circle [Nontrivial R] (hv : v⁻¹ = v) (s : R) :
    ClosedSkein.mk x v z (ClosedLink.empty univ) ≠
      s • ClosedSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ := fun h => by
  have hle : Submodule.span R (skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z ∪
      circleRelators univ v z) ≤
      LinearMap.ker (Finsupp.linearCombination R (emptyIndicator R _)) := by
    refine Submodule.span_le.2 ?_
    rintro w (hw | ⟨φ, T, T', -, -, h', -, rfl⟩)
    · exact LinearMap.mem_ker.2 (linearCombination_emptyIndicator_skeinRelators hw)
    · have e2 : T'.1.points ≠ ∅ := by
        refine points_ne_empty_of_shows h' ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩,
          trivialCircle_in_cube ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩⟩
      simp [emptyIndicator_of_ne_empty, e2, hv]
  have h1 := hle ((Submodule.Quotient.eq _).1 (h.trans
    (Submodule.Quotient.mk_smul _ _ _).symm))
  simp [emptyIndicator_of_eq_empty, emptyIndicator_of_ne_empty, empty_points,
    (show circleLink.1.points ≠ ∅ from fun hc =>
      one_ne_zero ((points_eq_empty_iff _).1 hc).2)] at h1

/-- For `v = x` and `z = x⁻¹ - x` one linear form takes the value `1` on every framed link, so no
link is zero. -/
theorem exists_augmentation (F : Set ℂ) (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    ∃ φ : ClosedSkein F x v z →ₗ[R] R, ∀ L, φ (ClosedSkein.mk x v z L) = 1 :=
  exists_augmentationForm x v z F hv hz

/-- Over a planar surface without marked points the skein here is `Homfly.SurfaceSkein`, class to
class. -/
theorem exists_equiv_surfaceSkein (F : Set ℂ) (hF : Knot.IsPlanarSurface F ∨ F = univ) :
    ∃ f : SurfaceSkein F ∅ ∅ hF (by simp) (by simp) x v z ≃ₗ[R] ClosedSkein F x v z,
      ∀ L : ClosedLink F, f (SurfaceSkein.mk hF (by simp) (by simp) x v z L) =
        ClosedSkein.mk x v z L :=
  ⟨LinearEquiv.refl R (ClosedSkein F x v z), fun _ => rfl⟩

/-- A link has no arcs, and its curves lie over the interior of the surface: over a set without
interior there is only the empty one. The circle is a link of one component over the plane, the
empty link has none. -/
theorem closedLink_components :
    (∀ (F : Set ℂ) (L : ClosedLink F), L.1.1 = 0) ∧
      (∀ (F : Set ℂ) (L : ClosedLink F), interior F = ∅ → L.1.2.1 = 0) ∧
      IsSurfaceTangle univ ∅ ∅ circle ∧ circle.2.1 = 1 ∧
      ¬ (∃ L : ClosedLink {0}, L.1 = circle) ∧
      ∀ F : Set ℂ, (ClosedLink.empty F).1.1 = 0 ∧ (ClosedLink.empty F).1.2.1 = 0 := by
  have h2 : ∀ (F : Set ℂ) (L : ClosedLink F), interior F = ∅ → L.1.2.1 = 0 := fun F L hF => by
    obtain ⟨-, -, -, -, -, -, hc, -, -, -⟩ := L.2
    by_contra h
    have := hc ⟨0, Nat.pos_of_ne_zero h⟩ 0
    simp [thickening, hF] at this
  refine ⟨fun F L => ?_, h2, isSurfaceTangle_circle, rfl, ?_, fun F => ⟨rfl, rfl⟩⟩
  · obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := L.2
    by_contra hm
    have h0 : (L.1.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩).1 0 ∈ onPlane '' (∅ : Set ℂ) :=
      h ▸ mem_range_self (f := fun i => (L.1.2.2.1 i).1 0) _
    simp at h0
  · rintro ⟨L, hL⟩
    have h := h2 {0} L (interior_singleton 0)
    rw [hL] at h
    exact one_ne_zero h

/-- What fails to be a link: the circle over a disc of radius `1 / 2`, two copies of one circle
over the plane, and the circle with its velocity as the field over the plane. -/
theorem closedLink_nonexamples :
    (¬ ∃ L : ClosedLink (Metric.closedBall (0 : ℂ) (1 / 2)), L.curves = circle) ∧
      (¬ ∃ L : ClosedLink univ, L.curves = ⟨0, 2, Fin.elim0, fun _ => circle.2.2.2 (0 : Fin 1)⟩) ∧
      ¬ ∃ L : ClosedLink univ, L.curves = ⟨0, 1, Fin.elim0, fun _ =>
        ((circle.2.2.2 (0 : Fin 1)).1, deriv (circle.2.2.2 (0 : Fin 1)).1)⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨L, hL⟩ <;> have h := L.2 <;>
    rw [show L.1 = _ from hL] at h <;>
    obtain ⟨-, hc, -, hi, -, -, hd, -, -, -⟩ := h
  · have h := hd (0 : Fin 1) 0
    rw [thickening, mem_preimage, interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mem_ball_zero_iff] at h
    have h1 := (Complex.abs_re_le_norm _).trans_lt h
    simp [circle, shadow, Knot.unknotCurve] at h1
    norm_num at h1
  · exact absurd (hi (0 : Fin 2) (1 : Fin 2) 0 (by simp) 0 (by simp) rfl).1 (by decide)
  · exact ((hc (0 : Fin 1)).2.2.2.2 0).2 1 (one_smul ℝ _).symm

/-- The closures of a crossing, of its opposite and of two straight strands satisfy the crossing
relation. -/
theorem crossing_relation :
    ∃ Tp Tm Tz : ClosedLink univ,
      Quot.mk _ Tp = AnnulusLoop.braidClass (n := 2) (F := univ) (fun _ _ _ => by simp)
        (Braid.BraidGroup.σ (0 : Fin 1)) ∧
      Quot.mk _ Tm = AnnulusLoop.braidClass (n := 2) (F := univ) (fun _ _ _ => by simp)
        (Braid.BraidGroup.σ (0 : Fin 1))⁻¹ ∧
      Quot.mk _ Tz = AnnulusLoop.braidClass (n := 2) (F := univ) (fun _ _ _ => by simp) 1 ∧
      (↑x⁻¹ : R) • ClosedSkein.mk x v z Tp - (x : R) • ClosedSkein.mk x v z Tm =
        z • ClosedSkein.mk x v z Tz := by
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    AnnulusLoop.exists_crossing_triple (n := 2) (F := univ) (hF := fun _ _ _ => by simp)
      (0 : Fin 1) 1
  rw [mul_one] at ep em
  refine ⟨Tp, Tm, Tz, ep, em, ez, sub_eq_zero.1 ?_⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
    ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ?_⟩)))
  simp [Finsupp.smul_single]

/-- A closed curve whose field makes one positive turn is `x v⁻¹` times the curve with the
vertical field. -/
theorem curl_relation :
    ∃ T T' : ClosedLink univ, T.1.2.1 = 1 ∧ T'.1.2.1 = 1 ∧
      (∀ j j' t, (T.1.2.2.2 j).1 t = (T'.1.2.2.2 j').1 t ∧ (T'.1.2.2.2 j').2 t = vertical) ∧
      ClosedSkein.mk x v z T = ((x : R) * ↑v⁻¹) • ClosedSkein.mk x v z T' := by
  have hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior (univ : Set ℂ) := fun _ _ _ => by simp
  have h : Braid.IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ _ => 1) (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
  have hα := AnnulusLoop.isTurning_stdTurning (1 : Equiv.Perm (Fin 1)) fun _ => 1
  have hf : ∀ k : Fin 1, ∃! c : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩,
    ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩, rfl, rfl, fun j j' t => ?_, ?_⟩
  · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨rfl, rfl⟩
  · have e := AnnulusLoop.proj_turnedClass (hF := hF) x v z h hα
    rw [← AnnulusLoop.mk_eq_turnedClass (hF := hF) h hα
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩)
        (AnnulusLoop.points_turnedCurves h hα hf),
      ← AnnulusLoop.mk_eq_loopClass (hF := hF) h
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩)
        (AnnulusLoop.points_curves h hf)] at e
    simp [ClosedSkein.proj] at e
    exact e

/-- For `z = v⁻¹ - v` one linear form takes every link to `(x v⁻¹)` to the power of its writhe, so
the handedness of the crossings, the direction of the curl and the value of the circle fit
together. -/
theorem exists_writhe_form (F : Set ℂ) (hz : z = (↑v⁻¹ : R) - v) :
    ∃ f : ClosedSkein F x v z →ₗ[R] R,
      ∀ L, f (ClosedSkein.mk x v z L) = (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R) :=
  exists_writheForm x v hz

/-- For invertible `z` a linear form on the skein of the plane is `1` on the empty diagram, which
is therefore not a torsion class. -/
theorem exists_plane_form (hz : IsUnit z) :
    ∃ f : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R,
      f (ClosedSkein.mk x v z (ClosedLink.empty univ)) = 1 :=
  ⟨planeValue x v hz, planeValue_empty x v hz⟩

/-- Isotopic links represent one element of the skein. -/
theorem mk_eq_of_isotopic {F : Set ℂ} (L L' : ClosedLink F)
    (h : FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅) L L') :
    ClosedSkein.mk x v z L = ClosedSkein.mk x v z L' :=
  congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) (Quot.sound h)

/-- The empty diagram of any region has no points. -/
theorem empty_points_region (F : Set ℂ) : (ClosedLink.empty F).1.points = ∅ :=
  (points_eq_empty_iff _).2 ⟨rfl, rfl⟩

/-- The links lie over the interior of the region: over the empty region there is the empty link
alone. -/
theorem points_of_empty_region (L : ClosedLink (∅ : Set ℂ)) : L.1.points = ∅ := by
  obtain ⟨⟨m, n, a, c⟩, -, -, -, -, -, -, hC, hI, -, -⟩ := L
  refine (points_eq_empty_iff _).2 ⟨?_, ?_⟩
  · by_contra hm
    have h : (a ⟨0, Nat.pos_of_ne_zero hm⟩).1 0 ∈ onPlane '' (∅ : Set ℂ) :=
      hI ▸ mem_range_self (f := fun i => (a i).1 0) _
    simp at h
  · by_contra hn
    simpa [thickening] using hC ⟨0, Nat.pos_of_ne_zero hn⟩ 0

/-- Over the empty region there is one link. -/
theorem subsingleton_empty_region : Subsingleton (ClosedLink (∅ : Set ℂ)) := by
  refine ⟨fun L L' => Subtype.ext ?_⟩
  have h := points_of_empty_region L
  have h' := points_of_empty_region L'
  rw [points_eq_empty_iff] at h h'
  obtain ⟨⟨m, n, a, c⟩, hL⟩ := L
  obtain ⟨⟨m', n', a', c'⟩, hL'⟩ := L'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  obtain rfl : a = a' := funext fun i => i.elim0
  obtain rfl : c = c' := funext fun i => i.elim0
  rfl

/-- The circle relation in the skein of the square: an unknot is worth `v⁻¹ - v` of the empty
diagram once multiplied by `z`, though nothing else is in the square. -/
theorem circle_relation_box :
    z • ClosedSkein.mk x v z (F := PlanarAlgebra.standardBox 0)
        ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩ =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty _) := by
  obtain ⟨hT, hT', hag⟩ := BoxUnknot.unknotCurves_isCircle
  have hmem : Finsupp.single (Quot.mk _ (ClosedLink.empty (PlanarAlgebra.standardBox 0)))
        ((↑v⁻¹ : R) - v) -
      Finsupp.single (Quot.mk _ (⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩ :
        ClosedLink (PlanarAlgebra.standardBox 0))) z ∈
      circleRelators (PlanarAlgebra.standardBox 0) v z :=
    ⟨BoxUnknot.centreChart, ClosedLink.empty _, ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩,
      BoxUnknot.isChartIn_centreChart, hT, hT', hag, rfl⟩
  symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
  simpa [Finsupp.smul_single] using hmem

/-- The core of the annulus is not a trivial circle: it is no multiple of the empty diagram. -/
theorem core_ne_smul_empty (c : ℚ) :
    ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ)
        (F := Metric.closedBall (0 : ℂ) 2 \ Metric.ball 0 1)
        ⟨_, isSurfaceTangle_core⟩ ≠
      c • ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ)
        (ClosedLink.empty _) :=
  Annulus.mk_coreCircle_ne_smul_empty c

/-- For invertible `z` the skein of the plane is spanned by the empty diagram: every link, however
it lies in space, is a multiple of it. -/
theorem plane_spanned (hz : IsUnit z) (a : ClosedSkein (univ : Set ℂ) x v z) :
    ∃ c : R, a = c • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  obtain ⟨u, hu⟩ := hz
  induction a using ClosedSkein.induction_mk with
  | zero => exact ⟨0, (zero_smul R _).symm⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c + d, (add_smul c d _).symm⟩
  | smul r D =>
    obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty x v z (z' := ((u⁻¹ : Rˣ) : R))
      (by rw [← hu, Units.inv_mul]) D
    exact ⟨r * c, by rw [hc, smul_smul]⟩

end

end Homfly.ClosedSkeinSanity
