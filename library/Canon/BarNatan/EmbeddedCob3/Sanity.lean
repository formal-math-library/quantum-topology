/-
Tests for the category of smoothings and embedded cobordisms.
-/
import Canon.BarNatan.CylinderCobordism.Sanity
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.LevelSurface
import Canon.Lemmas.BarNatan.SaddleSurface
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the category `Cob³(B)`

Examples of objects: the empty smoothing, a round loop, the real diameter of the disc.  Examples
of morphisms: the identities, which are the curtains; a cap, from the empty smoothing to the
loop; a cup, from the loop to the empty smoothing; a round sphere, from the empty smoothing to
itself; the curtain over the diameter together with a sphere; a saddle between the two
smoothings of a crossing, with four boundary points.  The sphere is not the identity of
the empty smoothing, the cap followed by the cup is not the identity of the empty smoothing, the
cup followed by the cap is not the identity of the loop, and the curtain with a sphere is not the
identity of the diameter.

Things that fail: a round hemisphere is a cobordism but is not vertical near the disc that it
meets; the cap has its circle at the bottom, so it is no morphism from the loop to the empty
smoothing; for an infinite set of boundary points, or one off the unit circle, there is no
object.

Properties: the objects are the smoothings; the identity is the class of the curtain and the
composite the class of the stack; two surfaces are the same morphism exactly when a
boundary-preserving isotopy carries one to the other, and then they agree near the two discs,
meet the same vertical lines of the wall, and are both empty or both connected if one is; an
isotopy that fixes the boundary of the cylinder pointwise, as for the cobordisms of
`Canon.BarNatan.CylinderCobordism`, and is the identity near the two discs preserves the
boundary.
-/

namespace BarNatan

namespace EmbeddedCob3

open Set Metric CategoryTheory CylinderCobordism LevelSurface CylinderModels
open scoped ContDiff

variable {B : Set ℂ}

/-! ### Objects -/

/-- The curve of the object that a smoothing is. -/
theorem curve_of (T : Set ℂ) (h : IsSmoothing B T) : curve (of T h) = T :=
  rfl

/-- The curve of an object of `Cob³(B)` is a smoothing with boundary `B`. -/
theorem isSmoothing_curve (S : EmbeddedCob3 B) : IsSmoothing B (curve S) :=
  Smoothing.isSmoothing S

/-- Every object is the object of its curve. -/
theorem of_curve (S : EmbeddedCob3 B) : of (curve S) (isSmoothing_curve S) = S :=
  rfl

/-- An object is determined by its curve. -/
theorem eq_of_curve_eq {S S' : EmbeddedCob3 B} (h : curve S = curve S') : S = S' :=
  Subtype.ext h

/-- The curve of an object lies in the closed unit disc and meets the unit circle exactly in
the set `B`. -/
theorem curve_inter_sphere (S : EmbeddedCob3 B) :
    curve S ⊆ closedBall (0 : ℂ) 1 ∧ curve S ∩ sphere (0 : ℂ) 1 = B :=
  ⟨(isSmoothing_curve S).2.2.1, (isSmoothing_curve S).2.2.2.2⟩

/-- For an infinite set of boundary points there is no object. -/
theorem isEmpty_of_infinite (hB : B.Infinite) : IsEmpty (EmbeddedCob3 B) :=
  ⟨fun S => hB (isSmoothing_curve S).1⟩

/-- If the set `B` does not lie on the unit circle there is no object. -/
theorem isEmpty_of_not_subset_sphere (hB : ¬ B ⊆ sphere (0 : ℂ) 1) : IsEmpty (EmbeddedCob3 B) :=
  ⟨fun S => hB fun z hz => by
    have h := (curve_inter_sphere S).2 ▸ hz
    exact h.2⟩

/-- Example.  The empty curve is an object of `Cob³(∅)`. -/
theorem exists_curve_eq_empty : ∃ S : EmbeddedCob3 ∅, curve S = ∅ :=
  ⟨of ∅ isSmoothing_empty, rfl⟩

/-- The real diameter of the disc is not the curve of an object of `Cob³(∅)`: it has two
boundary points. -/
theorem curve_ne_diameter (S : EmbeddedCob3 ∅) :
    curve S ≠ {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} := by
  intro h
  have h1 : (1 : ℂ) ∈ curve S ∩ sphere (0 : ℂ) 1 := by
    rw [h]
    exact ⟨⟨by simp, by simp⟩, by simp⟩
  rw [(curve_inter_sphere S).2] at h1
  exact h1

/-- The empty smoothing, an object of `Cob³(∅)`. -/
def emptyObj : EmbeddedCob3 ∅ :=
  of ∅ isSmoothing_empty

/-- The round loop of radius `1 / 2`, an object of `Cob³(∅)`. -/
def loopObj : EmbeddedCob3 ∅ :=
  of (sphere (0 : ℂ) (1 / 2)) isSmoothing_loop

/-- The real diameter of the disc, an object of `Cob³(B)` for the two boundary points `1` and
`-1`. -/
def arcObj : EmbeddedCob3 {1, -1} :=
  of {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} isSmoothing_diameter

/-- The empty smoothing and the loop are different objects. -/
theorem emptyObj_ne_loopObj : emptyObj ≠ loopObj := by
  intro h
  have h1 : (1 / 2 : ℂ) ∈ curve loopObj := by
    show (1 / 2 : ℂ) ∈ sphere (0 : ℂ) (1 / 2)
    rw [mem_sphere_iff_norm, sub_zero]
    norm_num
  rw [← h] at h1
  exact h1

/-! ### Surfaces that are vertical near the two discs -/

/-- The empty surface is vertical near the two discs. -/
theorem isVertical_empty : IsVertical ∅ :=
  ⟨1, one_pos, fun _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩

/-- The union of two sets that are vertical near the two discs is vertical near the two
discs. -/
theorem IsVertical.union {C C' : Set (ℂ × ℝ)} (h : IsVertical C) (h' : IsVertical C') :
    IsVertical (C ∪ C') := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
  · exact or_congr ((h z t).1 h0 (h1.trans_le (min_le_left _ _)))
      ((h' z t).1 h0 (h1.trans_le (min_le_right _ _)))
  · exact or_congr ((h z t).2 (lt_of_le_of_lt (by linarith [min_le_left ε ε']) h0) h1)
      ((h' z t).2 (lt_of_le_of_lt (by linarith [min_le_right ε ε']) h0) h1)

/-- Example.  The cap, the cup and the round sphere are vertical near the two discs. -/
theorem isVertical_cap : IsVertical (surface capProfile) :=
  exists_collar_cap

theorem isVertical_cup : IsVertical (surface cupProfile) :=
  exists_collar_cup

theorem isVertical_sphere : IsVertical (surface sphereProfile) :=
  exists_collar_sphere

/-- The round sphere about the point `(i / 2, 1 / 2)` does not come near the two discs. -/
theorem isVertical_roundSphere :
    IsVertical {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} := by
  have key : ∀ (z : ℂ) (t : ℝ),
      (z, t) ∈ {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} →
        1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
    intro z t h
    have h' : ‖z - Complex.I / 2‖ ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 := h
    have := sq_nonneg ‖z - Complex.I / 2‖
    constructor <;> nlinarith
  refine ⟨1 / 4, by norm_num, fun z t => ⟨fun _ ht => ⟨fun h => ?_, fun h => ?_⟩,
    fun ht _ => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · linarith [(key z t h).1]
  · have := (key z 0 h).1
    norm_num at this
  · linarith [(key z t h).2]
  · have := (key z 1 h).2
    norm_num at this

/-- A round hemisphere that hangs from the top disc is a cobordism from the empty curve to the
loop, but it is not vertical near the top disc: below its rim the levels shrink. -/
theorem not_isVertical_hemisphere :
    ¬ IsVertical {q : ℂ × ℝ | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} := by
  rintro ⟨ε, hε, h⟩
  have hmem : ((1 / 2 : ℂ), (1 : ℝ)) ∈
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 + (q.2 - 1) ^ 2 = 1 / 4} := by
    refine ⟨(mem_solidCylinder_iff _ _).2 (by norm_num), ?_⟩
    show ‖(1 / 2 : ℂ)‖ ^ 2 + ((1 : ℝ) - 1) ^ 2 = 1 / 4
    norm_num
  have ht : 1 - ε < 1 - min ε 1 / 2 := by
    have := min_le_left ε 1
    have := lt_min hε one_pos
    linarith
  have ht' : 1 - min ε 1 / 2 ≤ 1 := by
    have := lt_min hε one_pos
    linarith
  have h2 := ((h (1 / 2) (1 - min ε 1 / 2)).2 ht ht').2 hmem
  have h3 : ‖(1 / 2 : ℂ)‖ ^ 2 + (1 - min ε 1 / 2 - 1) ^ 2 = 1 / 4 := h2.2
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4] at h3
  have h5 := lt_min hε one_pos
  nlinarith

/-! ### Stacks and curtains -/

/-- The curtain over a curve stacked on itself is the curtain. -/
theorem stack_curtain_curtain (S : Set ℂ) : stack (curtain S) (curtain S) = curtain S := by
  ext ⟨z, t⟩
  rw [mem_stack, mem_curtain, mem_curtain, mem_curtain]
  constructor
  · rintro (⟨hz, h0, h1⟩ | ⟨hz, h0, h1⟩)
    · exact ⟨hz, by linarith, by linarith⟩
    · exact ⟨hz, by linarith, by linarith⟩
  · rintro ⟨hz, h0, h1⟩
    rcases le_total t (1 / 2) with h | h
    · exact Or.inl ⟨hz, by linarith, by linarith⟩
    · exact Or.inr ⟨hz, by linarith, by linarith⟩

/-- The curtain over the empty curve is empty. -/
theorem curtain_empty : curtain (∅ : Set ℂ) = ∅ :=
  empty_prod

/-- The curtain over the real diameter of the disc is the part of the solid cylinder over the
real axis. -/
theorem curtain_diameter :
    curtain {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} =
      {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} := by
  ext ⟨z, t⟩
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- In a stack the upper set is seen in the upper half and the lower set in the lower half: the
point at the level `3 / 4` lies in the stack of the cap on the empty surface exactly when the
point at the level `1 / 2` lies in the cap, and no point at the level `1 / 4` does. -/
theorem mem_stack_cap_empty (z : ℂ) :
    ((z, (3 / 4 : ℝ)) ∈ stack (surface capProfile) ∅ ↔ (z, (1 / 2 : ℝ)) ∈ surface capProfile) ∧
      (z, (1 / 4 : ℝ)) ∉ stack (surface capProfile) ∅ := by
  have e : (2 : ℝ) * (3 / 4) - 1 = 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [mem_stack, e]
    exact ⟨fun h => h.resolve_left (notMem_empty _), Or.inr⟩
  · rw [mem_stack]
    rintro (h | h)
    · exact notMem_empty _ h
    · have := (mem_surface.1 h).1.2.1
      norm_num at this

/-! ### Isotopies that preserve the boundary -/

/-- An isotopy that preserves the boundary carries a nonempty set to a nonempty set. -/
theorem BoundaryIsotopic.nonempty_iff {C C' : Set (ℂ × ℝ)} (h : BoundaryIsotopic C C') :
    C.Nonempty ↔ C'.Nonempty := by
  obtain ⟨H, ε, -, -, -, -, rfl⟩ := h
  exact image_nonempty.symm

/-- No boundary-preserving isotopy carries a round sphere to the empty surface. -/
theorem not_boundaryIsotopic_sphere_empty : ¬ BoundaryIsotopic (surface sphereProfile) ∅ :=
  fun h => Set.not_nonempty_empty (h.nonempty_iff.1 ⟨_, south_pole_mem⟩)

/-- Sets in the cylinder that a boundary-preserving isotopy relates agree near the two discs:
the isotopy is the identity there.  In particular they have the same bottom and top edges. -/
theorem BoundaryIsotopic.exists_collar {C C' : Set (ℂ × ℝ)} (h : BoundaryIsotopic C C')
    (hC : C ⊆ solidCylinder) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → (p ∈ C ↔ p ∈ C') := by
  obtain ⟨H, ε, hε, -, hs, -, rfl⟩ := h
  obtain ⟨G, -, -, -, hinv⟩ := hs 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨ε, hε, fun p hp hc => ⟨fun h => ⟨p, h, (hinv p hp).2.2.2 hc⟩, ?_⟩⟩
  rintro ⟨q, hq, hqp⟩
  have h1 : G p = q := by
    rw [← hqp]
    exact (hinv q (hC hq)).1
  have h2 : G p = p := by
    have := (hinv p hp).1
    rwa [(hinv p hp).2.2.2 hc] at this
  rw [← h2, h1]
  exact hq

/-- Sets in the cylinder that a boundary-preserving isotopy relates have the same bottom edge
and the same top edge. -/
theorem BoundaryIsotopic.edges {C C' : Set (ℂ × ℝ)} (h : BoundaryIsotopic C C')
    (hC : C ⊆ solidCylinder) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((z, (0 : ℝ)) ∈ C ↔ (z, (0 : ℝ)) ∈ C') ∧ ((z, (1 : ℝ)) ∈ C ↔ (z, (1 : ℝ)) ∈ C') := by
  obtain ⟨ε, hε, h⟩ := h.exists_collar hC
  exact ⟨h _ ((mem_solidCylinder_iff _ _).2 ⟨hz, le_rfl, zero_le_one⟩) (Or.inl hε),
    h _ ((mem_solidCylinder_iff _ _).2 ⟨hz, zero_le_one, le_rfl⟩) (Or.inr (by linarith))⟩

/-- Sets in the cylinder that a boundary-preserving isotopy relates meet the same vertical lines
of the side wall: the isotopy moves the points of the wall vertically. -/
theorem exists_mem_wall_iff_of_boundaryIsotopic (C C' : Set (ℂ × ℝ))
    (h : BoundaryIsotopic C C') (hC : C ⊆ solidCylinder) (z : ℂ) (hz : ‖z‖ = 1) :
    (∃ t, (z, t) ∈ C) ↔ ∃ t, (z, t) ∈ C' := by
  obtain ⟨H, ε, hε, -, hs, -, rfl⟩ := h
  obtain ⟨G, -, hHm, -, hinv⟩ := hs 1 ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨t, ht⟩
    have h1 : (H 1 (z, t)).1 = z := ((hinv _ (hC ht)).2.2.1 hz).1
    exact ⟨(H 1 (z, t)).2, ⟨(z, t), ht, Prod.ext h1 rfl⟩⟩
  · rintro ⟨t, q, hq, hqp⟩
    have hp : (z, t) ∈ solidCylinder := hqp ▸ hHm (hC hq)
    have h1 : G (z, t) = q := by
      rw [← hqp]
      exact (hinv q (hC hq)).1
    have h2 : (G (z, t)).1 = z := ((hinv _ hp).2.2.1 hz).2
    refine ⟨q.2, ?_⟩
    have h3 : q = (z, q.2) := Prod.ext (by rw [← h1, h2]) rfl
    rw [← h3]
    exact hq

/-- A boundary-preserving isotopy carries a connected set in the cylinder to a connected
set. -/
theorem BoundaryIsotopic.isPreconnected {C C' : Set (ℂ × ℝ)} (h : BoundaryIsotopic C C')
    (hC : C ⊆ solidCylinder) (hc : IsPreconnected C) : IsPreconnected C' := by
  obtain ⟨H, ε, -, hH, -, -, rfl⟩ := h
  have hcont : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p))
      (continuous_const.prodMk continuous_id).continuousOn
      fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  exact hc.image _ (hcont.mono hC)

/-- An isotopy of the solid cylinder that fixes its boundary pointwise, as in
`CylinderCobordism.Isotopic`, and is moreover the identity near the two discs shows both
relations: the surfaces are the same cobordism in the cylinder and the same morphism. -/
theorem isotopic_and_boundaryIsotopic {C C' : Set (ℂ × ℝ)} {H G : ℝ → ℂ × ℝ → ℂ × ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hH : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder))
    (hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => G x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (H s) solidCylinder solidCylinder ∧
      MapsTo (G s) solidCylinder solidCylinder ∧
      (∀ p ∈ solidCylinder, G s (H s p) = p ∧ H s (G s p) = p) ∧
      ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → H s p = p)
    (h0 : ∀ p ∈ solidCylinder, H 0 p = p) (h1 : H 1 '' C = C') :
    Isotopic C C' ∧ BoundaryIsotopic C C' := by
  refine ⟨⟨H, G, hH, hG, hs, h0, h1⟩, H, ε, hε, hH, fun s hs' => ?_, h0, h1⟩
  obtain ⟨hHm, hGm, hinv, hfix⟩ := hs s hs'
  refine ⟨G s, hG.comp (f := fun p : ℂ × ℝ => (s, p))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨hs', hp⟩, hHm, hGm,
    fun p hp => ⟨(hinv p hp).1, (hinv p hp).2, fun hw => ?_, hc s hs' p hp⟩⟩
  have h2 : H s p = p := hfix p hp (Or.inl hw)
  have h3 : G s p = p := by
    have := (hinv p hp).1
    rwa [h2] at this
  exact ⟨by rw [h2], by rw [h3]⟩

/-! ### Morphisms -/

/-- The identity of an object is the class of the curtain over its curve. -/
theorem id_eq_homMk (S : EmbeddedCob3 B) :
    𝟙 S = homMk (curtain (curve S)) (isCobordism_curtain (isSmoothing_curve S))
      (isVertical_curtain (curve S)) :=
  rfl

/-- The composite of two morphisms is the class of the stack of their surfaces, the first on top
of the second. -/
theorem homMk_comp_homMk {S S' S'' : EmbeddedCob3 B} {C D : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S') (curve S) C) (hCv : IsVertical C)
    (hD : IsCobordism B (curve S'') (curve S') D) (hDv : IsVertical D) :
    homMk C hC hCv ≫ homMk D hD hDv =
      homMk (stack C D) (isCobordism_stack hC hCv hD hDv)
        (isVertical_stack hC.2.2.2.1 hD.2.2.2.1 hCv hDv) :=
  rfl

/-- Two surfaces are the same morphism exactly when a boundary-preserving isotopy carries one to
the other. -/
theorem homMk_eq_homMk_iff {S S' : EmbeddedCob3 B} {C C' : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C)
    (hC' : IsCobordism B (curve S') (curve S) C') (hv' : IsVertical C') :
    homMk C hC hv = homMk C' hC' hv' ↔ BoundaryIsotopic C C' :=
  Quotient.eq

/-- A surface is the identity of an object exactly when a boundary-preserving isotopy carries it
to the curtain over the curve of the object. -/
theorem homMk_eq_id_iff {S : EmbeddedCob3 B} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S) (curve S) C) (hv : IsVertical C) :
    homMk C hC hv = 𝟙 S ↔ BoundaryIsotopic C (curtain (curve S)) :=
  Quotient.eq

/-- Every morphism from `S` to `S'` is the class of a surface, a compact surface in the cylinder
whose top edge is the curve of `S` and whose bottom edge is the curve of `S'`. -/
theorem exists_homMk_eq {S S' : EmbeddedCob3 B} (f : S ⟶ S') :
    ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C),
      homMk C hC hv = f ∧ IsCompact C ∧ (∀ z, (z, (1 : ℝ)) ∈ C ↔ z ∈ curve S) ∧
        ∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ curve S' :=
  Quotient.inductionOn f fun C =>
    ⟨C.1, C.2.1, C.2.2, rfl, C.2.1.2.2.1, C.2.1.2.2.2.2.2.2.1, C.2.1.2.2.2.2.2.1⟩

/-! ### Examples of morphisms -/

/-- Example.  **The cap**, a morphism from the empty smoothing to the loop: its surface closes
up above the loop, which is its bottom edge. -/
def capHom : emptyObj ⟶ loopObj :=
  homMk (surface capProfile) isCobordism_cap isVertical_cap

/-- Example.  **The cup**, a morphism from the loop to the empty smoothing. -/
def cupHom : loopObj ⟶ emptyObj :=
  homMk (surface cupProfile) LevelSurface.isCobordism_cup isVertical_cup

/-- Example.  **The round sphere**, a morphism from the empty smoothing to itself. -/
def sphereHom : emptyObj ⟶ emptyObj :=
  homMk (surface sphereProfile) isCobordism_sphere isVertical_sphere

/-- The surface of the cap has its circle in the bottom disc, so it is not a cobordism with the
loop as its top edge: it does not give a morphism from the loop to the empty smoothing. -/
theorem not_isCobordism_cap_reversed :
    ¬ IsCobordism ∅ (curve emptyObj) (curve loopObj) (surface capProfile) := by
  intro h
  have h1 : ((1 / 2 : ℂ), (0 : ℝ)) ∈ surface capProfile := by
    rw [mem_surface, capProfile_of_le (by norm_num)]
    norm_num
  exact (h.2.2.2.2.2.1 (1 / 2)).1 h1

/-- The round sphere is not the identity of the empty smoothing: no isotopy carries the empty
surface to a sphere. -/
theorem sphereHom_ne_id : sphereHom ≠ 𝟙 emptyObj := by
  intro h
  have h1 : BoundaryIsotopic (surface sphereProfile) (curtain (curve emptyObj)) :=
    (homMk_eq_id_iff (S := emptyObj) isCobordism_sphere isVertical_sphere).1 h
  have h2 : (curtain (curve emptyObj)).Nonempty := h1.nonempty_iff.1 ⟨_, south_pole_mem⟩
  rw [show curve emptyObj = ∅ from rfl, curtain_empty] at h2
  exact Set.not_nonempty_empty h2

/-- The cap followed by the cup, a closed surface, is not the identity of the empty
smoothing. -/
theorem capHom_comp_cupHom_ne_id : capHom ≫ cupHom ≠ 𝟙 emptyObj := by
  intro h
  have h1 : BoundaryIsotopic (stack (surface capProfile) (surface cupProfile))
      (curtain (curve emptyObj)) :=
    (homMk_eq_id_iff (S := emptyObj)
      (isCobordism_stack isCobordism_cap isVertical_cap LevelSurface.isCobordism_cup
        isVertical_cup)
      (isVertical_stack isCobordism_cap.2.2.2.1 LevelSurface.isCobordism_cup.2.2.2.1
        isVertical_cap isVertical_cup)).1 h
  have h3 : ((1 / 2 : ℂ), (0 : ℝ)) ∈ surface capProfile := by
    rw [mem_surface, capProfile_of_le (by norm_num)]
    norm_num
  have h4 : ((1 / 2 : ℂ), (1 / 2 : ℝ)) ∈ stack (surface capProfile) (surface cupProfile) := by
    rw [mem_stack]
    right
    have e : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [e]
    exact h3
  have h2 : (curtain (curve emptyObj)).Nonempty := h1.nonempty_iff.1 ⟨_, h4⟩
  rw [show curve emptyObj = ∅ from rfl, curtain_empty] at h2
  exact Set.not_nonempty_empty h2

/-- The cup followed by the cap, two discs, is not the identity of the loop, an annulus: the
curtain over the loop is connected and the two discs are not. -/
theorem cupHom_comp_capHom_ne_id : cupHom ≫ capHom ≠ 𝟙 loopObj := by
  intro h
  have hsubs : stack (surface cupProfile) (surface capProfile) ⊆ solidCylinder :=
    stack_subset LevelSurface.isCobordism_cup.2.2.2.1 isCobordism_cap.2.2.2.1
  have h1 : BoundaryIsotopic (curtain (curve loopObj))
      (stack (surface cupProfile) (surface capProfile)) :=
    ((homMk_eq_id_iff (S := loopObj)
      (isCobordism_stack LevelSurface.isCobordism_cup isVertical_cup isCobordism_cap
        isVertical_cap)
      (isVertical_stack LevelSurface.isCobordism_cup.2.2.2.1 isCobordism_cap.2.2.2.1
        isVertical_cup isVertical_cap)).1 h).symm hsubs
  have hconn : IsPreconnected (curtain (curve loopObj)) :=
    (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ)
      (1 / 2)).prod isPreconnected_Icc
  have hpre := h1.isPreconnected (curtain_subset isSmoothing_loop.2.2.1) hconn
  have hlow : ∀ z : ℂ, (z, (1 : ℝ)) ∉ surface capProfile := fun z hz => by
    rw [mem_surface, capProfile_of_ge (by norm_num)] at hz
    have := sq_nonneg ‖z‖
    linarith [hz.2]
  have hup : ∀ z : ℂ, (z, (0 : ℝ)) ∉ surface cupProfile := fun z hz => by
    rw [mem_surface, cupProfile, capProfile_of_ge (by norm_num)] at hz
    have := sq_nonneg ‖z‖
    linarith [hz.2]
  have hsub : stack (surface cupProfile) (surface capProfile) ⊆
      {q : ℂ × ℝ | q.2 < 1 / 2} ∪ {q : ℂ × ℝ | 1 / 2 < q.2} := by
    rintro ⟨z, t⟩ hq
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · exact Or.inl ht
    · exfalso
      rw [ht, mem_stack] at hq
      have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [e1, sub_self] at hq
      exact hq.elim (hlow z) (hup z)
    · exact Or.inr ht
  have h3 : ((1 / 2 : ℂ), (0 : ℝ)) ∈ surface capProfile := by
    rw [mem_surface, capProfile_of_le (by norm_num)]
    norm_num
  have h4 : ((1 / 2 : ℂ), (1 : ℝ)) ∈ surface cupProfile := by
    rw [mem_surface, cupProfile, capProfile_of_le (by norm_num)]
    norm_num
  have hne : (stack (surface cupProfile) (surface capProfile) ∩
      {q : ℂ × ℝ | q.2 < 1 / 2}).Nonempty := by
    refine ⟨((1 / 2 : ℂ), (0 : ℝ)), ?_, show (0 : ℝ) < 1 / 2 by norm_num⟩
    rw [mem_stack]
    left
    rw [mul_zero]
    exact h3
  have hne' : (stack (surface cupProfile) (surface capProfile) ∩
      {q : ℂ × ℝ | 1 / 2 < q.2}).Nonempty := by
    refine ⟨((1 / 2 : ℂ), (1 : ℝ)), ?_, show (1 / 2 : ℝ) < 1 by norm_num⟩
    rw [mem_stack]
    right
    have e : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [e]
    exact h4
  obtain ⟨q, -, hq1, hq2⟩ := hpre {q | q.2 < 1 / 2} {q | 1 / 2 < q.2}
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd) hsub
    hne hne'
  exact lt_asymm (show q.2 < 1 / 2 from hq1) (show 1 / 2 < q.2 from hq2)

/-- The cap squeezed into the lower half of the cylinder, with the empty curtain on top, is
another surface than the cap, yet the same morphism: a boundary-preserving isotopy, which moves
the levels of the cylinder, carries one to the other. -/
theorem stack_curtain_cap :
    stack (curtain ∅) (surface capProfile) ≠ surface capProfile ∧
      BoundaryIsotopic (stack (curtain ∅) (surface capProfile)) (surface capProfile) := by
  refine ⟨fun h => ?_, boundaryIsotopic_stack_curtain_left isCobordism_cap isVertical_cap⟩
  have h1 : ((0 : ℂ), (1 / 2 : ℝ)) ∈ surface capProfile := by
    rw [mem_surface, capProfile_of_ge (by norm_num)]
    norm_num
  have h2 : ((0 : ℂ), (1 / 4 : ℝ)) ∈ stack (curtain ∅) (surface capProfile) := by
    rw [mem_stack]
    left
    have e : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    rw [e]
    exact h1
  rw [h, mem_surface, capProfile_of_le le_rfl] at h2
  have h3 := h2.2
  norm_num at h3

/-- Example.  **A curtain.**  The identity of the diameter is the class of the part of the
solid cylinder over the real axis, the identity cobordism of an arc. -/
theorem id_arcObj :
    𝟙 arcObj = homMk {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0}
      CylinderCobordism.isCobordism_curtain (curtain_diameter ▸ isVertical_curtain _) := by
  refine (homMk_eq_homMk_iff (S := arcObj) (S' := arcObj)
    (isCobordism_curtain (isSmoothing_curve arcObj)) (isVertical_curtain _)
    CylinderCobordism.isCobordism_curtain (curtain_diameter ▸ isVertical_curtain _)).2 ?_
  rw [show curve arcObj = {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} from rfl,
    curtain_diameter]
  exact BoundaryIsotopic.refl _

/-- Example.  The curtain over the diameter together with a round sphere beside it is a
morphism from the diameter to itself other than the identity: the curtain is connected, and the
curtain with the sphere is not. -/
theorem exists_hom_arcObj_ne_id : ∃ f : arcObj ⟶ arcObj, f ≠ 𝟙 arcObj := by
  have hv : IsVertical ({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) :=
    IsVertical.union (curtain_diameter ▸ isVertical_curtain _) isVertical_roundSphere
  refine ⟨homMk _ isCobordism_curtain_union_roundSphere hv, fun h => ?_⟩
  have h1 := ((homMk_eq_id_iff (S := arcObj) isCobordism_curtain_union_roundSphere hv).1 h).symm
    isCobordism_curtain_union_roundSphere.2.2.2.1
  rw [show curve arcObj = {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} from rfl,
    curtain_diameter] at h1
  have hconv : Convex ℝ (solidCylinder ∩ imFst ⁻¹' {0}) :=
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1)).inter
      ((convex_singleton (0 : ℝ)).linear_preimage (imFst : ℂ × ℝ →ₗ[ℝ] ℝ))
  have hpre := h1.isPreconnected (fun q hq => hq.1) hconv.isPreconnected
  have hsub : {q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} ⊆
      {q : ℂ × ℝ | q.1.im < 1 / 8} ∪ {q : ℂ × ℝ | 1 / 8 < q.1.im} := by
    rintro q (hq | hq)
    · left
      have h2 : q.1.im = 0 := hq.2
      show q.1.im < 1 / 8
      rw [h2]
      norm_num
    · right
      have h2 := (lt_of_sqDist_le (le_of_eq hq)).2.2.2
      show 1 / 8 < q.1.im
      linarith
  have hne : (({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) ∩
      {q : ℂ × ℝ | q.1.im < 1 / 8}).Nonempty := by
    refine ⟨(0, 0), Or.inl ⟨(mem_solidCylinder_iff 0 0).2 (by simp), by simp⟩, ?_⟩
    show ((0 : ℂ), (0 : ℝ)).1.im < 1 / 8
    norm_num
  have hne' : (({q : ℂ × ℝ | q ∈ solidCylinder ∧ q.1.im = 0} ∪
      {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}) ∩
      {q : ℂ × ℝ | 1 / 8 < q.1.im}).Nonempty := by
    refine ⟨(Complex.I / 2, 3 / 4), Or.inr ?_, ?_⟩
    · show ‖Complex.I / 2 - Complex.I / 2‖ ^ 2 + ((3 / 4 : ℝ) - 1 / 2) ^ 2 = 1 / 16
      rw [sub_self, norm_zero]
      norm_num
    · show 1 / 8 < (Complex.I / 2).im
      simp
      norm_num
  obtain ⟨q, -, hq1, hq2⟩ := hpre {q | q.1.im < 1 / 8} {q | 1 / 8 < q.1.im}
    (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)) hsub hne hne'
  exact lt_asymm (show q.1.im < 1 / 8 from hq1) (show 1 / 8 < q.1.im from hq2)

/-! ### A saddle -/

/-- Example.  One smoothing of the crossing of the two diameters along the axes, with the four
boundary points `1`, `-1`, `i` and `-i`: the two arcs `2 x y = -(1 - ‖z‖ ^ 2) / 4`, which run
through the quadrants where `x y < 0`. -/
def crossNegObj : EmbeddedCob3 {1, -1, Complex.I, -Complex.I} :=
  of {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = -(1 / 4) * (1 - ‖z‖ ^ 2)}
    (isSmoothing_saddleLevel (by norm_num) (by norm_num))

/-- Example.  The other smoothing of the crossing: the two arcs `2 x y = (1 - ‖z‖ ^ 2) / 4`,
which run through the quadrants where `x y > 0`. -/
def crossPosObj : EmbeddedCob3 {1, -1, Complex.I, -Complex.I} :=
  of {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = 1 / 4 * (1 - ‖z‖ ^ 2)}
    (isSmoothing_saddleLevel (by norm_num) (by norm_num))

/-- The point `(4 + i) / 7` lies on the second smoothing of the crossing and not on the
first. -/
theorem mem_curve_crossPosObj :
    (⟨4 / 7, 1 / 7⟩ : ℂ) ∈ curve crossPosObj ∧ (⟨4 / 7, 1 / 7⟩ : ℂ) ∉ curve crossNegObj := by
  have hn : ‖(⟨4 / 7, 1 / 7⟩ : ℂ)‖ ^ 2 = 17 / 49 := by
    rw [← re_mul_re_add_im_mul_im]
    norm_num
  constructor
  · refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have h0 := norm_nonneg (⟨4 / 7, 1 / 7⟩ : ℂ)
      nlinarith
    · show 2 * (4 / 7 : ℝ) * (1 / 7) = 1 / 4 * (1 - ‖(⟨4 / 7, 1 / 7⟩ : ℂ)‖ ^ 2)
      rw [hn]
      norm_num
  · intro h
    have h2 : 2 * (4 / 7 : ℝ) * (1 / 7) = -(1 / 4) * (1 - ‖(⟨4 / 7, 1 / 7⟩ : ℂ)‖ ^ 2) := h.2
    rw [hn] at h2
    norm_num at h2

/-- The two smoothings of the crossing are different objects. -/
theorem crossNegObj_ne_crossPosObj : crossNegObj ≠ crossPosObj := fun h =>
  mem_curve_crossPosObj.2 (h ▸ mem_curve_crossPosObj.1)

/-- Example.  **The saddle**, a morphism between the two smoothings of the crossing: from the
arcs through the quadrants where `x y > 0`, its top edge, to the arcs through the quadrants where
`x y < 0`, its bottom edge.  Its surface is `2 x y = σ t (1 - ‖z‖ ^ 2)` with a profile `σ` that
is `-1 / 4` near the bottom disc, `1 / 4` near the top disc and `t - 1 / 2` near the height
`1 / 2`. -/
def saddleHom : crossPosObj ⟶ crossNegObj :=
  homMk (SaddleSurface.surface SaddleSurface.saddleProfile)
    (SaddleSurface.isCobordism_saddle (isSmoothing_saddleLevel (by norm_num) (by norm_num))
      (isSmoothing_saddleLevel (by norm_num) (by norm_num)))
    SaddleSurface.exists_collar_saddle

/-- The level of the saddle at the height `1 / 2` is the pair of the two diameters of the disc
along the axes: there the two arcs of a smoothing of the crossing meet, at the origin, and part
into the two arcs of the other smoothing. -/
theorem mem_saddle_half (z : ℂ) :
    (z, (1 / 2 : ℝ)) ∈ SaddleSurface.surface SaddleSurface.saddleProfile ↔
      ‖z‖ ≤ 1 ∧ z.re * z.im = 0 :=
  SaddleSurface.mem_surface_saddleProfile_half z

/-- The saddle is not a product over either of its two edges: the origin lies on its level at
the height `1 / 2`, and on neither smoothing of the crossing. -/
theorem zero_mem_saddle_half :
    ((0 : ℂ), (1 / 2 : ℝ)) ∈ SaddleSurface.surface SaddleSurface.saddleProfile ∧
      (0 : ℂ) ∉ curve crossNegObj ∧ (0 : ℂ) ∉ curve crossPosObj := by
  refine ⟨(mem_saddle_half 0).2 (by simp), fun h => ?_, fun h => ?_⟩
  · have h2 : 2 * (0 : ℂ).re * (0 : ℂ).im = -(1 / 4) * (1 - ‖(0 : ℂ)‖ ^ 2) := h.2
    norm_num at h2
  · have h2 : 2 * (0 : ℂ).re * (0 : ℂ).im = 1 / 4 * (1 - ‖(0 : ℂ)‖ ^ 2) := h.2
    norm_num at h2

end EmbeddedCob3

end BarNatan
