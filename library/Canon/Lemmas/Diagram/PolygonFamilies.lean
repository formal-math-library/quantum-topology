/-
Families of one or two explicit polygons, their diagrams without crossings, a rotation, and the
ambient isotopy of all knots with the trivial diagram.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonWitness
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.FibrewiseIsotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Families of explicit polygons

The polygonal links of `Canon.Diagram.Polygonal` are families of vertex lists.  This file treats
the families with one or two members and the explicit lists of
`Canon.Lemmas.Diagram.PolygonWitness`.

* `Knot.ambientIsotopic_image_rotX`: every subset of `ℝ³` is ambient isotopic to its image under
  a rotation about the first coordinate axis; `Knot.rotX_pi_div_two_apply`: the quarter turn is
  `(x, y, z) ↦ (x, -z, y)`.
* `Diagram.polygonCarrier_single`: the link of a family with one member is that polygon.
* `Diagram.polygonCarrier_map`: an affine map of space carries the link of a family to the link
  of the mapped vertices.
* `Diagram.isDiagramOfPolygons_triangle`, `Diagram.isDiagramOfPolygons_turnedQuad`,
  `Diagram.isDiagramOfPolygons_triangle_farTriangle`: links whose diagram has no crossings.
* `Diagram.ambientIsotopic_skewQuad_turnedQuad`: the skew quadrilateral, whose shadow crosses
  itself once, is ambient isotopic to a quadrilateral whose shadow has no crossing.
* `Diagram.PD.IsDiagramOfPolygons.ambientIsotopic_of_trivial`: all polygonal knots with the
  trivial diagram are ambient isotopic; `…ambientIsotopic_circle_of_trivial`: each is ambient
  isotopic to the unit circle of the horizontal plane.
* `Diagram.PD.IsDiagramOfPolygons.mirror`: the reflection in the horizontal plane carries a link
  with diagram `D` to a link with the mirror image of `D` as its diagram.
-/

open Set

open scoped ContDiff

namespace Knot

/-- The rotation about the first coordinate axis depends continuously on the angle and the
point. -/
theorem continuous_rotX_apply :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => rotX p.1 p.2 :=
  (contDiff_rotX_comp (X := ℝ × EuclideanSpace ℝ (Fin 3)) contDiff_fst contDiff_snd).continuous

/-- Every subset of `ℝ³` is ambient isotopic to its image under a rotation about the first
coordinate axis: turn the space gradually up to the angle `θ`. -/
theorem ambientIsotopic_image_rotX (K : Set (EuclideanSpace ℝ (Fin 3))) (θ : ℝ) :
    AmbientIsotopic K (rotX θ '' K) := by
  refine ⟨fun t => (rotX ((t : ℝ) * θ)).toHomeomorph, ?_, ?_, ?_⟩
  · have h : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin 3) => ((p.1 : ℝ) * θ, p.2) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    exact continuous_rotX_apply.comp h
  · ext x
    simp [rotX_zero]
  · simp

/-- The quarter turn about the first coordinate axis sends `(x, y, z)` to `(x, -z, y)`. -/
theorem rotX_pi_div_two_apply (p : EuclideanSpace ℝ (Fin 3)) :
    rotX (Real.pi / 2) p = !₂[p 0, -p 2, p 1] := by
  rw [rotX_apply]
  simp

end Knot

namespace Diagram

open PolygonWitness

variable {n : ℕ}

/-- The link of a family with one member is the closed polygon of that member. -/
theorem polygonCarrier_single (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    polygonCarrier (m := fun _ : Fin 1 => n) (fun _ => w) =
      Knot.polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  rw [polygonCarrier_eq_iUnion]
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨_, hj⟩ => hj, fun hx => ⟨0, hx⟩⟩

/-- An affine map of space carries the link of a family of vertex lists onto the link of the
mapped vertices. -/
theorem polygonCarrier_map {k : ℕ} {m : Fin k → ℕ}
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    polygonCarrier (fun j i => f (v j i)) = f '' polygonCarrier v := by
  unfold polygonCarrier
  rw [Set.image_image]
  apply Set.image_congr
  rintro ⟨⟨j, i⟩, s⟩ -
  simp [polygonPoint, Knot.polygonPath, AffineMap.apply_lineMap]

/-- If no two points of a polygon have the same shadow, the vertical projection of the family
with this one member is injective. -/
theorem shadow_injOn_single (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (h : ∀ (i i' : Fin (n + 1)) (s s' : ℝ), s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      Knot.polygonPath w (i, s) 0 = Knot.polygonPath w (i', s') 0 →
      Knot.polygonPath w (i, s) 1 = Knot.polygonPath w (i', s') 1 → i = i' ∧ s = s') :
    InjOn (fun p => polygonShadow (polygonPoint (m := fun _ : Fin 1 => n) (fun _ => w) p))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨⟨j, i⟩, s⟩ ⟨-, hs⟩ ⟨⟨j', i'⟩, s'⟩ ⟨-, hs'⟩ hp
  obtain rfl : j = j' := Subsingleton.elim _ _
  have h0 := congrArg Prod.fst hp
  have h1 := congrArg Prod.snd hp
  obtain ⟨rfl, rfl⟩ := h i i' s s' hs hs' h0 h1
  rfl

/-- If no two points of the union of two polygons have the same shadow, the vertical projection
of the family of the two polygons is injective. -/
theorem shadow_injOn_pair (w w' : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (h : ∀ (i i' : Fin (n + 1)) (s s' : ℝ), s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      Knot.polygonPath w (i, s) 0 = Knot.polygonPath w (i', s') 0 →
      Knot.polygonPath w (i, s) 1 = Knot.polygonPath w (i', s') 1 → i = i' ∧ s = s')
    (h' : ∀ (i i' : Fin (n + 1)) (s s' : ℝ), s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      Knot.polygonPath w' (i, s) 0 = Knot.polygonPath w' (i', s') 0 →
      Knot.polygonPath w' (i, s) 1 = Knot.polygonPath w' (i', s') 1 → i = i' ∧ s = s')
    (hne : ∀ (i i' : Fin (n + 1)) (s s' : ℝ), s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      Knot.polygonPath w (i, s) 0 ≠ Knot.polygonPath w' (i', s') 0) :
    InjOn (fun p => polygonShadow (polygonPoint (m := fun _ : Fin 2 => n) ![w, w'] p))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨⟨j, i⟩, s⟩ ⟨-, hs⟩ ⟨⟨j', i'⟩, s'⟩ ⟨-, hs'⟩ hp
  have h0 := congrArg Prod.fst hp
  have h1 := congrArg Prod.snd hp
  fin_cases j <;> fin_cases j'
  · obtain ⟨rfl, rfl⟩ := h i i' s s' hs hs' h0 h1
    rfl
  · exact absurd h0 (hne i i' s s' hs hs')
  · exact absurd h0.symm (hne i' i s' s hs' hs)
  · obtain ⟨rfl, rfl⟩ := h' i i' s s' hs hs' h0 h1
    rfl

/-- There is a code without crossings with any given number of loops. -/
theorem exists_pd_loops (l : ℕ) : ∃ D : PD, D.numCrossings = 0 ∧ D.loops = l :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, l⟩, rfl, rfl⟩

/-- The flat triangle has as its diagram every code with no crossings and one loop. -/
theorem isDiagramOfPolygons_triangle {D : PD} (h0 : D.numCrossings = 0) (hl : D.loops = 1) :
    D.IsDiagramOfPolygons (m := fun _ : Fin 1 => 2) fun _ => triangle :=
  PD.isDiagramOfPolygons_of_shadow_injOn h0 hl (shadow_injOn_single triangle triangle_shadow)

/-- The turned quadrilateral has as its diagram every code with no crossings and one loop. -/
theorem isDiagramOfPolygons_turnedQuad {D : PD} (h0 : D.numCrossings = 0) (hl : D.loops = 1) :
    D.IsDiagramOfPolygons (m := fun _ : Fin 1 => 3) fun _ => turnedQuad :=
  PD.isDiagramOfPolygons_of_shadow_injOn h0 hl (shadow_injOn_single turnedQuad turnedQuad_shadow)

/-- Two flat triangles far apart have as their diagram every code with no crossings and two
loops. -/
theorem isDiagramOfPolygons_triangle_farTriangle {D : PD} (h0 : D.numCrossings = 0)
    (hl : D.loops = 2) :
    D.IsDiagramOfPolygons (m := fun _ : Fin 2 => 2) ![triangle, farTriangle] :=
  PD.isDiagramOfPolygons_of_shadow_injOn h0 hl
    (shadow_injOn_pair triangle farTriangle triangle_shadow farTriangle_shadow
      triangle_farTriangle_shadow)

/-- The turned quadrilateral is the skew quadrilateral after a quarter turn about the first
coordinate axis. -/
theorem turnedQuad_eq_rotX (i : Fin 4) : turnedQuad i = Knot.rotX (Real.pi / 2) (skewQuad i) := by
  rw [Knot.rotX_pi_div_two_apply]
  ext c
  fin_cases i <;> fin_cases c <;> simp [turnedQuad, skewQuad]

/-- The skew quadrilateral, whose shadow crosses itself once, is ambient isotopic to the turned
quadrilateral, whose shadow has no crossing: turn the space about the first coordinate axis. -/
theorem ambientIsotopic_skewQuad_turnedQuad :
    Knot.AmbientIsotopic (polygonCarrier (m := fun _ : Fin 1 => 3) fun _ => skewQuad)
      (polygonCarrier (m := fun _ : Fin 1 => 3) fun _ => turnedQuad) := by
  have h := polygonCarrier_map (m := fun _ : Fin 1 => 3)
    ((Knot.rotX (Real.pi / 2)).toLinearEquiv.toLinearMap.toAffineMap) fun _ => skewQuad
  have e : (fun (_ : Fin 1) (i : Fin 4) =>
      (Knot.rotX (Real.pi / 2)).toLinearEquiv.toLinearMap.toAffineMap (skewQuad i)) =
      fun _ => turnedQuad := by
    funext _ i
    exact (turnedQuad_eq_rotX i).symm
  rw [e] at h
  rw [h]
  exact Knot.ambientIsotopic_image_rotX _ _

/-! ### Knots with the trivial diagram -/

namespace PD

variable {k k' : ℕ} {m : Fin k → ℕ} {m' : Fin k' → ℕ} {D D' : PD}
  {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- A polygonal link whose diagram is trivial, a single loop without crossings, is one closed
polygon with an injective vertical projection. -/
theorem IsDiagramOfPolygons.exists_polygon_of_trivial (h : D.IsDiagramOfPolygons v)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    ∃ (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)),
      InjOn (fun q => (Knot.polygonPath w q 0, Knot.polygonPath w q 1))
        (univ ×ˢ Ico (0 : ℝ) 1) ∧
      polygonCarrier v = Knot.polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  obtain rfl : k = 1 := (h.loops_eq h0).symm.trans h1
  refine ⟨m 0, v 0, ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨i', s'⟩ ⟨-, hs'⟩ e
    have e' : polygonShadow (polygonPoint v (⟨0, i⟩, s)) =
        polygonShadow (polygonPoint v (⟨0, i'⟩, s')) := e
    have key := h.shadow_injOn h0 (x₁ := (⟨0, i⟩, s)) ⟨mem_univ _, hs⟩ (x₂ := (⟨0, i'⟩, s'))
      ⟨mem_univ _, hs'⟩ e'
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at key
    exact Prod.ext key.1 key.2
  · rw [polygonCarrier_eq_iUnion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hj
    · exact fun hx => ⟨0, hx⟩

/-- All polygonal knots with the trivial diagram, a single loop without crossings, are ambient
isotopic. -/
theorem IsDiagramOfPolygons.ambientIsotopic_of_trivial (h : D.IsDiagramOfPolygons v)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) (h' : D'.IsDiagramOfPolygons v')
    (h0' : D'.numCrossings = 0) (h1' : D'.loops = 1) :
    Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') := by
  obtain ⟨n, w, hw, e⟩ := h.exists_polygon_of_trivial h0 h1
  obtain ⟨n', w', hw', e'⟩ := h'.exists_polygon_of_trivial h0' h1'
  rw [e, e']
  exact Knot.ambientIsotopic_of_injOn_shadow hw hw'

/-- A polygonal knot with the trivial diagram is ambient isotopic to the unit circle of the
horizontal plane of height `0`. -/
theorem IsDiagramOfPolygons.ambientIsotopic_circle_of_trivial (h : D.IsDiagramOfPolygons v)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    Knot.AmbientIsotopic (polygonCarrier v)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  obtain ⟨n, w, hw, e⟩ := h.exists_polygon_of_trivial h0 h1
  rw [e]
  exact Knot.ambientIsotopic_circle_of_injOn_shadow hw

/-- The reflection of space in the horizontal plane carries a polygonal link with diagram `D` to
a polygonal link with the mirror image of `D` as its diagram. -/
theorem IsDiagramOfPolygons.mirror (h : D.IsDiagramOfPolygons v) :
    D.mirror.IsDiagramOfPolygons fun j i => Knot.mirrorMap (v j i) := by
  have hpt : ∀ p, polygonPoint (fun j i => Knot.mirrorMap (v j i)) p =
      Knot.mirrorMap (polygonPoint v p) := by
    rintro ⟨⟨j, i⟩, s⟩
    simp only [polygonPoint, Knot.polygonPath]
    exact (AffineMap.apply_lineMap Knot.mirrorMap.toLinearEquiv.toLinearMap.toAffineMap _ _ _).symm
  have hsh : ∀ p, polygonShadow (polygonPoint (fun j i => Knot.mirrorMap (v j i)) p) =
      polygonShadow (polygonPoint v p) := by
    intro p
    rw [hpt]
    rfl
  have hz : ∀ p, polygonPoint (fun j i => Knot.mirrorMap (v j i)) p 2 = -polygonPoint v p 2 := by
    intro p
    rw [hpt]
    rfl
  have hturn : ∀ e f, polygonTurn (fun j i => Knot.mirrorMap (v j i)) e f = polygonTurn v e f :=
    fun e f => rfl
  obtain ⟨hinj, a, b, ε, hab, hc, hall, hd, hl⟩ := h
  refine ⟨?_, a, b, ε, hab, ?_, ?_, ?_, hl⟩
  · intro p hp q hq e
    rw [hpt, hpt] at e
    exact hinj hp hq (Knot.mirrorMap.injective e)
  · intro c
    obtain ⟨ha, hb, hs, ht, ho⟩ := hc c
    refine ⟨ha, hb, ?_, ?_, ?_⟩
    · rw [hsh, hsh]
      exact hs
    · rw [hturn]
      exact ht
    · rw [hz, hz]
      have hne : polygonPoint v (a c) 2 ≠ polygonPoint v (b c) 2 := by
        intro e2
        have hpq : polygonPoint v (a c) = polygonPoint v (b c) := by
          ext i
          fin_cases i
          · exact congrArg Prod.fst hs
          · exact congrArg Prod.snd hs
          · exact e2
        have := hinj ⟨mem_univ _, Ioo_subset_Ico_self ha⟩ ⟨mem_univ _, Ioo_subset_Ico_self hb⟩ hpq
        have h' : Sum.elim a b (Sum.inl c) = Sum.elim a b (Sum.inr c) := this
        exact Sum.inl_ne_inr (hab h')
      have hm : D.mirror.oddOver c = !D.oddOver c := rfl
      rw [hm]
      constructor
      · intro h1
        have h2 : ¬ polygonPoint v (a c) 2 < polygonPoint v (b c) 2 := fun h3 => by
          rw [ho.2 h3] at h1
          exact absurd h1 (by decide)
        have h3 := lt_of_le_of_ne (not_lt.1 h2) hne.symm
        linarith
      · intro h1
        have h2 : ¬ D.oddOver c = true := fun h3 => by
          have := ho.1 h3
          linarith
        simpa using h2
  · intro p hp q hq hne e
    rw [hsh, hsh] at e
    exact hall p hp q hq hne e
  · intro d
    exact hd d

end PD

end Diagram
