/-
The maps of the segment induced by squeezing a cylinder along a shrunk collar of one end.
-/
import Canon.Lemmas.Bordism.CylinderChart
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Squeezing the segment along a shrunk collar of an end

Squeezing the cylinder `[0, 1] × X` into itself along the collar of one of its ends, cut down to
the height `δ`, and filling the room so made by another copy of the cylinder, moves the segment
coordinate only.  This file names the four maps of the segment `[0, 1]` which arise, for a
function `Φ` of the line (the shift of the squeeze) and a function `β` (the reparametrisation of
the copy which fills the room):

* `BordismB.segmentSqueezeOut δ Φ` and `BordismB.segmentFillOut δ β`, for the end `1`;
* `BordismB.segmentSqueezeIn δ Φ` and `BordismB.segmentFillIn δ β`, for the end `0`.

They are the maps by which the sides of a bordism between bordisms are glued when a cylinder is
glued to its target or to its source.
-/

open scoped ContDiff Topology Manifold
open Set Function Manifold

noncomputable section

namespace BordismB

variable {δ : ℝ} {X : Type}

/-- The self-map of the segment `[0, 1]` which moves the collar of the end `1`, cut down to the
height `δ`, along itself by the function `Φ` of the collar coordinate, and fixes the rest of the
segment. -/
def segmentSqueezeOut (δ : ℝ) (Φ : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (collarTwist (shrunkCollar (cylinderOutCollar Unit) δ) Φ (u, ())).1

/-- The self-map of the segment `[0, 1]` which sends `u` to the point of the collar of the end
`1`, cut down to the height `δ`, with collar coordinate `1 - β u`. -/
def segmentFillOut (δ : ℝ) (β : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (shrunkCollar (cylinderOutCollar Unit) δ (cylinderChartDown β Unit (u, ()))).1

/-- The self-map of the segment `[0, 1]` which moves the collar of the end `0`, cut down to the
height `δ`, along itself by the function `Φ` of the collar coordinate, and fixes the rest of the
segment. -/
def segmentSqueezeIn (δ : ℝ) (Φ : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (collarTwist (shrunkCollar (cylinderInCollar Unit) δ) Φ (u, ())).1

/-- The self-map of the segment `[0, 1]` which sends `u` to the point of the collar of the end
`0`, cut down to the height `δ`, with collar coordinate `β u`. -/
def segmentFillIn (δ : ℝ) (β : ℝ → ℝ) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  (shrunkCollar (cylinderInCollar Unit) δ (cylinderChartUp β Unit (u, ()))).1

/-- The twist of the shrunk collar of the end `{1} × X` of the cylinder acts on the segment
coordinate only, by `segmentSqueezeOut`. -/
theorem collarTwist_shrunkCollar_cylinderOutCollar (hδ : 0 < δ) (Φ : ℝ → ℝ)
    (w : Icc (0 : ℝ) 1 × X) :
    collarTwist (shrunkCollar (cylinderOutCollar X) δ) Φ w = (segmentSqueezeOut δ Φ w.1, w.2) := by
  have hinj : ∀ Y : Type, Injective (shrunkCollar (cylinderOutCollar Y) δ) := fun Y =>
    injective_shrunkCollar injective_cylinderOutCollar hδ
  by_cases hw : w ∈ range (shrunkCollar (cylinderOutCollar X) δ)
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply (hinj X)]
    have h : segmentSqueezeOut δ Φ (shrunkCollar (cylinderOutCollar X) δ q).1 =
        (shrunkCollar (cylinderOutCollar Unit) δ (halfLineMap Φ q.1, ())).1 := by
      change (collarTwist (shrunkCollar (cylinderOutCollar Unit) δ) Φ
        (shrunkCollar (cylinderOutCollar Unit) δ (q.1, ()))).1 = _
      rw [collarTwist_apply (hinj Unit)]
    rw [h]
    rfl
  · rw [collarTwist_of_notMem_range hw]
    have hw' : ((w.1, ()) : Icc (0 : ℝ) 1 × Unit) ∉
        range (shrunkCollar (cylinderOutCollar Unit) δ) := by
      rintro ⟨q, hq⟩
      have h1 : (shrunkCollar (cylinderOutCollar Unit) δ q).1 = w.1 := congrArg Prod.fst hq
      exact hw ⟨(q.1, w.2), Prod.ext h1 rfl⟩
    change w = ((collarTwist (shrunkCollar (cylinderOutCollar Unit) δ) Φ (w.1, ())).1, w.2)
    rw [collarTwist_of_notMem_range hw']

/-- The twist of the shrunk collar of the end `{0} × X` of the cylinder acts on the segment
coordinate only, by `segmentSqueezeIn`. -/
theorem collarTwist_shrunkCollar_cylinderInCollar (hδ : 0 < δ) (Φ : ℝ → ℝ)
    (w : Icc (0 : ℝ) 1 × X) :
    collarTwist (shrunkCollar (cylinderInCollar X) δ) Φ w = (segmentSqueezeIn δ Φ w.1, w.2) := by
  have hinj : ∀ Y : Type, Injective (shrunkCollar (cylinderInCollar Y) δ) := fun Y =>
    injective_shrunkCollar injective_cylinderInCollar hδ
  by_cases hw : w ∈ range (shrunkCollar (cylinderInCollar X) δ)
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply (hinj X)]
    have h : segmentSqueezeIn δ Φ (shrunkCollar (cylinderInCollar X) δ q).1 =
        (shrunkCollar (cylinderInCollar Unit) δ (halfLineMap Φ q.1, ())).1 := by
      change (collarTwist (shrunkCollar (cylinderInCollar Unit) δ) Φ
        (shrunkCollar (cylinderInCollar Unit) δ (q.1, ()))).1 = _
      rw [collarTwist_apply (hinj Unit)]
    rw [h]
    rfl
  · rw [collarTwist_of_notMem_range hw]
    have hw' : ((w.1, ()) : Icc (0 : ℝ) 1 × Unit) ∉
        range (shrunkCollar (cylinderInCollar Unit) δ) := by
      rintro ⟨q, hq⟩
      have h1 : (shrunkCollar (cylinderInCollar Unit) δ q).1 = w.1 := congrArg Prod.fst hq
      exact hw ⟨(q.1, w.2), Prod.ext h1 rfl⟩
    change w = ((collarTwist (shrunkCollar (cylinderInCollar Unit) δ) Φ (w.1, ())).1, w.2)
    rw [collarTwist_of_notMem_range hw']

/-- The chart `(u, x) ↦ (1 - β u, x)` followed by the shrunk collar of the end `{1} × X` acts
on the segment coordinate only, by `segmentFillOut`. -/
theorem shrunkCollar_cylinderOutCollar_cylinderChartDown (δ : ℝ) (β : ℝ → ℝ)
    (w : Icc (0 : ℝ) 1 × X) :
    shrunkCollar (cylinderOutCollar X) δ (cylinderChartDown β X w) =
      (segmentFillOut δ β w.1, w.2) :=
  rfl

/-- The chart `(u, x) ↦ (β u, x)` followed by the shrunk collar of the end `{0} × X` acts on the
segment coordinate only, by `segmentFillIn`. -/
theorem shrunkCollar_cylinderInCollar_cylinderChartUp (δ : ℝ) (β : ℝ → ℝ)
    (w : Icc (0 : ℝ) 1 × X) :
    shrunkCollar (cylinderInCollar X) δ (cylinderChartUp β X w) = (segmentFillIn δ β w.1, w.2) :=
  rfl

end BordismB
