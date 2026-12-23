import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.VerticalComposite

/-!
# Framed bordisms with one surface and several lengths

The conditions on framed 2-bordisms do not mention lengths, so the surface of a framed bordism is
a 2-bordism between any two bordisms which have that surface.

## Main definitions

* `CobordismLow.FramedBordism.withLength`: a bordism with a larger length and the same surface.
* `CobordismLow.FramedBordism.cylinder`: the sheet of given length, between one object and
  itself.
* `CobordismLow.FramedTwoBordism.reshape`: a 2-bordism read between bordisms with the same
  surfaces as its ends.
* `CobordismLow.FramedTwoBordism.shape`: the cylinder on a surface read between two bordisms
  which have it.
-/

open Set Filter Topology

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y Z : FramedPoints}

namespace FramedBordism

/-- A bordism with a larger length and the same surface. -/
def withLength (M : FramedBordism X Y) (L : ℝ) (hL : M.length ≤ L) : FramedBordism X Y where
  length := L
  toSurface := M.toSurface
  length_nonneg := M.length_nonneg.trans hL
  isHeightInvariant := M.isHeightInvariant
  isCompact_slab := M.isCompact_line 0 L
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    exact ⟨δ, hδ, hX, hY.mono fun q (hq : L - δ < q.2.1) ↦
      show M.length - δ < q.2.1 by linarith⟩

/-- Lengthening keeps the surface. -/
@[simp]
theorem toSurface_withLength (M : FramedBordism X Y) (L : ℝ) (hL : M.length ≤ L) :
    (M.withLength L hL).toSurface = M.toSurface :=
  rfl

/-- The length of a lengthened bordism. -/
@[simp]
theorem length_withLength (M : FramedBordism X Y) (L : ℝ) (hL : M.length ≤ L) :
    (M.withLength L hL).length = L :=
  rfl

/-- The sheet of `X` as a bordism of length `L` from `X` to itself. -/
abbrev cylinder (X : FramedPoints) (L : ℝ) (hL : 0 ≤ L) : FramedBordism X X :=
  (FramedBordism.id X).withLength L hL

/-- Lengthening by nothing changes nothing. -/
@[simp]
theorem withLength_length (M : FramedBordism X Y) (h : M.length ≤ M.length) :
    M.withLength M.length h = M :=
  rfl

/-- A composite of two sheets of one object has the sheet as its surface. -/
theorem cylinder_comp_toSurface (X : FramedPoints) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((cylinder X a ha).comp (cylinder X b hb)).toSurface = X.sheet := by
  refine eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 a with h | h
  · exact agreeOn_comp_of_le (cylinder X a ha) (cylinder X b hb) q h
  · have e := agreeOn_comp_of_gt (cylinder X a ha) (cylinder X b hb) q h
    rw [show (cylinder X b hb).toSurface = X.sheet from rfl, X.translate_sheet] at e
    exact e

/-- Two sheets of one object in a row are one sheet of the total length. -/
theorem cylinder_comp_cylinder (X : FramedPoints) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cylinder X a ha).comp (cylinder X b hb) = cylinder X (a + b) (add_nonneg ha hb) :=
  FramedBordism.ext rfl (cylinder_comp_toSurface X ha hb)

end FramedBordism

namespace FramedTwoBordism

variable {M M' M'' N N' : FramedBordism X Y}

/-- A 2-bordism read between bordisms with the same surfaces as its ends. -/
def reshape (S : FramedTwoBordism M N) (hM : M.toSurface = M'.toSurface)
    (hN : N.toSurface = N'.toSurface) : FramedTwoBordism M' N' where
  toSurface := S.toSurface
  isCompact_inter := S.isCompact_inter
  exists_bottom := hM ▸ S.exists_bottom
  exists_top := hN ▸ S.exists_top
  exists_left := S.exists_left
  exists_right := S.exists_right

/-- The cylinder on a surface, read between two bordisms which have that surface. -/
def shape (M M' : FramedBordism X Y) (h : M.toSurface = M'.toSurface) : FramedTwoBordism M M' :=
  (FramedTwoBordism.id M).reshape rfl h

/-- A 2-bordism is a vertical composite of itself and a shape cylinder. -/
theorem isVertComp_shape_right (S : FramedTwoBordism M N) (h : N.toSurface = N'.toSurface) :
    IsVertComp S (shape N N' h) (S.reshape rfl h) := by
  obtain ⟨b, hb⟩ := S.exists_top
  refine ⟨0, b, b + 1, lt_add_one b, hb, ?_, .refl _ _, ?_⟩
  · rw [translate_zero]
    exact .refl _ _
  · rw [translate_zero]
    change AgreeOn _ S.toSurface N.toSurface
    exact hb

/-- Two shape cylinders compose to a shape cylinder. -/
theorem isVertComp_shape_shape (h : M.toSurface = M'.toSurface)
    (h' : M'.toSurface = M''.toSurface) :
    IsVertComp (shape M M' h) (shape M' M'' h') (shape M M'' (h.trans h')) :=
  isVertComp_shape_right (shape M M' h) h'

end FramedTwoBordism

end CobordismLow
