/-
Tests for drawn links.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match
import Canon.Lemmas.FoamCategories.Lasagna.DrawnObstructions
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FoamCategories.Lasagna.SharedCorner
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent

/-!
# Tests for drawn links

* The circle, the unknot with a positive kink, and the empty link are drawn links.
* A drawn diagram covers exactly the projection of its link.
* A diamond run against the circle is not drawn on it, nor is one carried onto it by a mirror.
* A curl of writhe minus one is not drawn on the knot whose curl has writhe one.
* A circle is not a drawing of two circles, nor of a knot whose projection stops.
* A circle of colour two underlies no drawn link.
* A diagram of colour one in which two crossings share a corner has crossings that are not apart,
  so it underlies no drawn link.
* Any two drawings of one link have the same code and isomorphic homology in every bidegree.
* Any two drawings of one link differ by an isotopy of the plane and a renumbering of crossings,
  whose map is a movie map of the product cobordism; for the circle with its chart turned by any
  angle this map is the identity.
-/

noncomputable section

namespace FoamCat.DrawnLinkTest

open Real GlFoam Knot
open scoped Manifold ContDiff

open DrawnCurves

/-- The diamond is drawn on the plane circle, whatever its colour. -/
theorem draws_diamond (k : ℕ) (hk : 0 < k) :
    Draws (diamond true k hk) Knot.unknot circleChart :=
  DrawnExamples.draws_circle k hk

/-- The curl of writhe one is drawn on the knot with the heights `cos t + a` over the
figure-eight: only the order of the heights at the crossing counts. -/
theorem draws_curl : ∀ a : ℝ, Draws (Witness.curl true 1 one_pos) (Knot.kinkKnot a) curlChart :=
  DrawnExamples.draws_curl

/-- There is a drawn circle: four segments, no crossing, one component, the plane circle. -/
theorem exists_drawn_circle : ∃ A : DrawnLink, A.diagram.numEdges = 4 ∧
    A.diagram.numCrossings = 0 ∧ A.numComponents = 1 ∧
    ∃ i, ∀ t, A.link i t 0 = cos t ∧ A.link i t 1 = sin t :=
  ⟨DrawnExamples.circle, rfl, rfl, rfl, (0 : Fin 1), fun t => by
    simp [DrawnExamples.circle, Knot.unknot, Knot.unknotCurve]⟩

/-- There is a drawn knot with one crossing, and that crossing is positive. -/
theorem exists_drawn_curl : ∃ A : DrawnLink, A.diagram.numCrossings = 1 ∧ A.numComponents = 1 ∧
    ∀ c, A.diagram.IsPositive c :=
  ⟨DrawnExamples.curl, rfl, rfl, fun c => by
    simp [DrawnExamples.curl, DrawnDiagram.IsPositive, det2]⟩

/-- There is an empty drawn link. -/
theorem exists_drawn_empty : ∃ A : DrawnLink, A.diagram.numEdges = 0 ∧ A.numComponents = 0 :=
  ⟨DrawnExamples.empty, rfl, rfl⟩

/-- The placed diagram and the projection of the link are the same set. -/
theorem image_diagramSupport (A : DrawnLink) :
    A.chart '' diagramSupport A.diagram = planeProj '' A.link.carrier := by
  obtain ⟨-, -, comp, u, hu, -, hcover, -⟩ := A.draws
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨_, Set.mem_iUnion.2 ⟨comp e, u e s, rfl⟩, (hu e).2.2 s hs⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨e, s, hs, he⟩ := hcover i θ
    refine ⟨_, Set.mem_iUnion.2 ⟨e, ?_⟩, (((hu e).2.2 s hs).symm).trans (congrArg _ he.symm)⟩
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩

/-- A diamond run clockwise is not drawn on the anticlockwise circle. -/
theorem not_draws_clockwise :
    ¬ Draws (diamond false 1 one_pos) Knot.unknot circleChart := by
  rintro ⟨-, -, comp, u, hu, -⟩
  exact not_increasing_clockwise _ _ (hu (0 : Fin 4)).1 (hu (0 : Fin 4)).2.1
    (hu (0 : Fin 4)).2.2

/-- A diamond is not placed by a mirror. -/
theorem not_draws_mirrored :
    ¬ Draws (diamond false 1 one_pos) Knot.unknot (circleChart.trans flipY) :=
  fun h => not_isotopic_flip h.1

/-- The curl of writhe minus one is not drawn on the knot whose curl has writhe one. -/
theorem not_draws_negative_curl :
    ¬ Draws (Witness.curl false 1 one_pos) (Knot.kinkKnot 0) curlChart := by
  rintro ⟨-, -, comp, u, hu, -, -, hover⟩
  have h0 := cos_eq_curlParam false (e := 0) (Or.inl rfl) (comp (0 : Fin 6)) (u (0 : Fin 6))
    (hu (0 : Fin 6)).1 (hu (0 : Fin 6)).2.2
  have h3 := cos_eq_curlParam false (e := 3) (Or.inr rfl) (comp (3 : Fin 6)) (u (3 : Fin 6))
    (hu (3 : Fin 6)).1 (hu (3 : Fin 6)).2.2
  have := hover (0 : Fin 1) (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (by simp [AffineMap.lineMap_apply_module', Prod.ext_iff]; norm_num)
  have hc := kinkKnot_crossing 0 (comp (0 : Fin 6)) (comp (3 : Fin 6))
  simp only [Knot.kinkKnot_apply_two] at this hc
  simp at this
  simp only [one_div] at h0 h3 hc
  linarith

/-- One drawn circle does not draw two circles. -/
theorem not_draws_unlink :
    ¬ Draws (diamond true 1 one_pos) (Knot.unlink 2) circleChart := by
  rintro ⟨-, -, comp, u, hu, -, hcover, -⟩
  obtain ⟨e, s, hs, he⟩ := hcover (1 : Fin 2) 0
  have hp := (hu e).2.2 s hs
  rw [← he] at hp
  have hx := congrArg Prod.fst (hp.trans (circleChart_lineMap e hs))
  simp [planeProj, Knot.unlink, Knot.unlinkCurve] at hx
  linarith [cos_le_one (π / 2 * ((e : ℕ) + s))]

/-- A knot whose projection stops has no drawing. -/
theorem not_draws_stall : ¬ Draws (diamond true 1 one_pos) stallKnot circleChart :=
  fun h => not_isProjectionOf_stallKnot h.2.1

/-- Every drawn link carries the colour one throughout. -/
theorem colour_eq_one : ∀ (A : DrawnLink) (e : Fin A.diagram.numEdges), A.diagram.colour e = 1 :=
  fun A e => A.uncoloured e

/-- A diamond of colour two underlies no drawn link. -/
theorem not_exists_coloured : ¬ ∃ A : DrawnLink, A.diagram = diamond true 2 two_pos := by
  rintro ⟨A, hA⟩
  have h := A.uncoloured
  rw [hA] at h
  exact absurd (h (0 : Fin 4)) (by simp)

/-- Two crossings that share a corner are not apart: there one crossing segment follows another. -/
theorem not_crossingsApart_sharedCorner : ¬ CrossingsApart sharedCorner := by
  intro h
  rcases h (0 : Fin 11) (1 : Fin 11) rfl with hp | hp
  · exact (hp (0 : Fin 2)).1 rfl
  · exact (hp (1 : Fin 2)).1 rfl

/-- No drawn link has a diagram with two crossings that share a corner, though the diagram has
colour one throughout. -/
theorem not_exists_sharedCorner :
    sharedCorner.IsUncoloured ∧ ¬ ∃ A : DrawnLink, A.diagram = sharedCorner :=
  ⟨fun _ => rfl, fun ⟨A, hA⟩ => not_crossingsApart_sharedCorner (hA ▸ A.apart)⟩

/-- The diamond is drawn on the circle under its chart turned by any angle, the same points of the
circle being reached at shifted parameters. -/
theorem draws_turnedChart (a : ℝ) :
    Draws (diamond true 1 one_pos) Knot.unknot (circleChart.trans (planeTurn a)) := by
  obtain ⟨-, hP, comp, u, hu, hjoin, hall, -⟩ := draws_diamond 1 one_pos
  have hval : ∀ (i : Fin 1) (θ : ℝ),
      Knot.unknot i (θ + a) = verticalTurn a (Knot.unknot i θ) := fun i θ => by
    ext j
    fin_cases j <;>
      simp [Knot.unknot, Knot.unknotCurve, verticalTurn_apply, Real.cos_add, Real.sin_add]
    ring
  refine ⟨(draws_turn (draws_diamond 1 one_pos) a).1, hP, comp, fun e s => u e s + a,
    fun e => ⟨(hu e).1.add continuousOn_const, fun s hs t ht h => by
      linarith [(hu e).2.1 hs ht h], fun s hs => ?_⟩,
    fun e e' h => by rw [hval, hval, hjoin e e' h], fun i θ => ?_, fun c => c.elim0⟩
  · rw [hval, planeProj_verticalTurn, (hu e).2.2 s hs]
    rfl
  · obtain ⟨e, s, hs, he⟩ := hall i (θ - a)
    exact ⟨e, s, hs, by rw [hval, ← he, ← hval, sub_add_cancel]⟩

/-- The circle with its chart turned by the angle `a`. -/
def turnedCircle (a : ℝ) : DrawnLink where
  diagram := diamond true 1 one_pos
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := Knot.unknot
  chart := circleChart.trans (planeTurn a)
  draws := draws_turnedChart a

/-- The choice of the placement is harmless: between the circle and the same circle with its chart
turned by any angle the identity is a movie map of the product cobordism. -/
theorem placement_harmless : ∀ (N : ℕ) (k : Type) [CommRing k] (a : ℝ),
    IsMovieMap N k DrawnExamples.circle (turnedCircle a)
      (LinkCobordism.cylinder DrawnExamples.circle.link) LinearMap.id := by
  intro N k _ a
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) DrawnExamples.circle.uncoloured
  refine .event (X := DrawnExamples.circle) (Y := turnedCircle a)
    (E := LinkCobordism.cylinder DrawnExamples.circle.link)
    (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => DrawnExamples.circle.link,
      fun t => circleChart.trans (planeTurn (t * a)), hF.isIsotopyMap,
      (homologyMap_eq_id k F hid).symm, ⟨fun i => ?_, fun t _ x => Iff.rfl⟩, ?_,
      fun t _ => draws_turnedChart (t * a), fun x _ => ?_, fun x _ => ?_⟩)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
      fun V φ hφ => hφ⟩
  · exact (contMDiff_iff_contDiff.1 (DrawnExamples.circle.link.contMDiff i)).comp contDiff_snd
  · simp only [planeTurn_apply, Homeomorph.trans_apply]
    fun_prop
  · show planeTurn (0 * a) (circleChart x) = circleChart x
    rw [zero_mul, planeTurn_zero]
  · show planeTurn (1 * a) (circleChart x) = planeTurn a (circleChart x)
    rw [one_mul]

/-- Of any drawn link and any other diagram placed on the projection of the same link, whatever
the polygons and the charts: an isotopy of the plane carries one diagram onto the other and
matches their crossings, and the map of that isotopy is a movie map of the product cobordism. So
the drawing is unique up to planar isotopy and renumbering. -/
theorem placement_unique : ∀ (A : DrawnLink) (D : DrawnDiagram) (hu : D.IsUncoloured)
    (ha : CrossingsApart D) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hD : Draws D A.link h),
    ∃ (ψ : PlaneIsotopy) (σ : Fin A.diagram.numCrossings ≃ Fin D.numCrossings),
      ψ.toFun 1 '' diagramSupport A.diagram = diagramSupport D ∧
      (∀ c p, Placement.IsCrossPoint A.diagram c p →
        Placement.IsCrossPoint D (σ c) (ψ.toFun 1 p)) ∧
      ∀ (N : ℕ) (k : Type) [CommRing k] (F : GradedChainMap N A.diagram D 0),
        IsIsotopyMap ψ σ F →
          IsMovieMap N k A ⟨D, hu, ha, A.numComponents, A.link, h, hD⟩
            (LinkCobordism.cylinder A.link) (F.homologyMap k) := by
  intro A D hu ha h hD
  obtain ⟨ψ, σ, hψ, hsupp, hσ⟩ := Placement.exists_renumbering A.draws hD
  refine ⟨ψ, σ, hsupp, hσ, fun N k _ F hF => ?_⟩
  refine .event (X := A) (Y := ⟨D, hu, ha, A.numComponents, A.link, h, hD⟩)
    (E := LinkCobordism.cylinder A.link)
    (Or.inl ⟨ψ, σ, F, fun _ => A.link, fun _ => A.chart, hF, rfl,
      ⟨fun i => ?_, fun t _ x => Iff.rfl⟩, A.chart.continuous.comp continuous_snd,
      fun t _ => A.draws, fun x _ => rfl, fun x _ => (hψ x).symm⟩)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
      fun V φ hφ => hφ⟩
  exact (contMDiff_iff_contDiff.1 (A.link.contMDiff i)).comp contDiff_snd

/-- The choice of drawing is harmless for every link: drawn links on one link, whatever their
diagrams and charts, have the same code and isomorphic homology in every bidegree. -/
theorem drawing_harmless : ∀ (A : DrawnLink) (D : DrawnDiagram) (hu : D.IsUncoloured)
    (ha : CrossingsApart D) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hD : Draws D A.link h),
    let B : DrawnLink := ⟨D, hu, ha, A.numComponents, A.link, h, hD⟩
    Nonempty (DrawnDiagram.CodeMatch A.diagram B.diagram) ∧
      ∀ (N : ℕ) (k : Type) [CommRing k] (i j : ℤ),
        Nonempty (A.diagram.specialHomology N ℤ k i j ≃ₗ[k] B.diagram.specialHomology N ℤ k i j) :=
  fun A _ hu _ _ hD => ⟨DrawingCode.nonempty_codeMatch A.draws hD,
    fun N k _ i j => A.draws.nonempty_specialHomology_equiv hD A.uncoloured hu N k i j⟩

end FoamCat.DrawnLinkTest

end
