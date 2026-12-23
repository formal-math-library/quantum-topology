/-
The vertical gluing of oriented bordisms between bordisms does not depend on the identification
of two stacked segments with one.
-/
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.TwoCylinderUnit
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSides
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SeamDiffeomorph

/-!
# Vertical gluings of oriented bordisms for two identifications of the segments

In a vertical gluing `X` of oriented bordisms `W₁` and `W₂` between bordisms, the sides of `W₁`
and of `W₂`, two copies of the cylinder `[0, 1] × M`, are placed one above the other in the side
of `X` by two maps `κ₁`, `κ₂` of the segment.  This file proves that the gluing does not depend
on these maps, as long as they identify two stacked segments with one, in the sense of the
vertical gluing `Unoriented.BordismB.TwoBordism.IsVGluing` of the underlying bordisms.

The diffeomorphism between two such gluings `X` and `Y` is the one of
`Unoriented.BordismB.TwoBordism.IsVGluing.exists_diffeomorph_of_segments`: the map which respects
the two pieces, followed by two diffeomorphisms of `Y` which move only points of the collars of
the sides.  The first preserves orientation because the inclusions of the pieces do
(`Manifold.Orientation.preserves_of_seam`), the other two because they are the identity outside
the lower part of a collar (`Manifold.Orientation.preserves_of_eq_id_off_collar`).

## Main results

* `BordismB.TwoBordism.IsVerticalGluing.equiv_of_isVGluing_forget`: two vertical gluings of the
  same oriented bordisms are equivalent, for any two identifications of the segments.
* `BordismB.TwoBordism.IsVerticalGluing.equiv_of_cylinder_right`,
  `BordismB.TwoBordism.IsVerticalGluing.equiv_of_cylinder_left`: every vertical gluing of a
  bordism `W` with the cylinder over its target, or over its source, is equivalent to `W`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X Y : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {i₁ : W₁.carrier → Y.carrier} {i₂ : W₂.carrier → Y.carrier}
  {k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- **Vertical gluings of oriented bordisms for two identifications of the segments are
equivalent.**  Let `X` and `Y` be vertical gluings of the oriented bordisms `W₁` and `W₂`.  If
the underlying bordisms are vertical gluings for the pair `k₁`, `k₂` and for the pair `k₁'`,
`k₂'` of maps of the segment, then `X` and `Y` are equivalent. -/
theorem IsVerticalGluing.equiv_of_isVGluing_forget (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : IsVerticalGluing W₁ W₂ Y i₁ i₂)
    (hk : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂)
    (hk' : Unoriented.BordismB.TwoBordism.IsVGluing k₁' k₂' W₁.forget W₂.forget Y.forget i₁ i₂) :
    X.Equiv Y := by
  obtain ⟨ψ, a, b, r, ε, ⟨hψ₁, hψ₂⟩, ⟨haoff, hboff⟩, hε, hs, ht, hin, hout⟩ :=
    hk.exists_diffeomorph_of_segments hk'
  have hψ : X.orientation.Preserves Y.orientation ψ :=
    Manifold.Orientation.preserves_of_seam (J := 𝓡∂ (m + 1)) (A := W₁.carrier)
      (B := W₂.carrier) (X := X.carrier) (X' := Y.carrier) (F := T.carrier)
      (c₁ := W₁.targetCollar) (c₂ := W₂.sourceCollar) (oA := W₁.orientation)
      (oB := W₂.orientation) (j₁ := j₁) (j₂ := j₂) (j₁' := i₁) (j₂' := i₂) (Φ := ψ)
      ψ.isLocalDiffeomorph hψ₁ hψ₂
      h.1.2.2.1.1 (fun y => (h.1.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩) W₁.injective_targetCollar
      h.1.2.2.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (fun a ha => (h'.1.2.2.2.1 a ha).2)
      (fun b hb => (h'.1.2.2.2.2.1 b hb).2)
  have ha : Y.orientation.Preserves Y.orientation a :=
    Y.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) a.isLocalDiffeomorph
      Y.forget.continuous_inCollar Y.injective_inCollar haoff
  have hb : Y.orientation.Preserves Y.orientation b :=
    Y.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) b.isLocalDiffeomorph
      Y.forget.continuous_outCollar Y.injective_outCollar hboff
  exact ⟨(ψ.trans a).trans b, (hψ.diffeomorph_trans ha).diffeomorph_trans hb, ε, hε, hs, ht, hin,
    hout⟩

/-- **The sides of a vertical gluing of oriented bordisms are glued like two stacked segments.**
If `X` is a vertical gluing of the oriented bordisms `W₁` and `W₂`, then the underlying bordisms
are a vertical gluing in the sense of `Unoriented.BordismB.TwoBordism.IsVGluing`, for the maps
`k₁`, `k₂` of the segment which place the sides of `W₁` and `W₂` in the sides of `X`: nothing
need be asked of these maps. -/
theorem IsVerticalGluing.exists_isVGluing_forget (h : IsVerticalGluing W₁ W₂ X j₁ j₂) :
    ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂ := by
  obtain ⟨⟨hc, hi, ⟨hcov, hmeet⟩, hl₁, hl₂, hbi, -⟩, hsrc, htgt, κ₁, κ₂, ε, hε, hM, hN⟩ := h
  exact ⟨κ₁, κ₂, Unoriented.BordismB.TwoBordism.isVGluing_of_side (W₁ := W₁.forget)
    (W₂ := W₂.forget) (X := X.forget) hc hi hcov hmeet (fun a ha => (hl₁ a ha).1)
    (fun b hb => (hl₂ b hb).1) hbi hsrc htgt
    ⟨ε, hε, fun p hp => (hM p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2 hp).1,
      fun p hp => (hM p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2 hp).2,
      fun p hp => (hN p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2 hp).1,
      fun p hp => (hN p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2 hp).2⟩⟩

/-- **A vertical gluing of oriented bordisms is unique up to equivalence.**  Any two vertical
gluings of the same two oriented bordisms are equivalent, whatever the maps of the segment which
place the sides of the two pieces. -/
theorem IsVerticalGluing.equiv (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : IsVerticalGluing W₁ W₂ Y i₁ i₂) : X.Equiv Y := by
  obtain ⟨k₁, k₂, hk⟩ := h.exists_isVGluing_forget
  obtain ⟨k₁', k₂', hk'⟩ := h'.exists_isVGluing_forget
  exact h.equiv_of_isVGluing_forget h' hk hk'

/-- **Every vertical gluing with the cylinder over the target gives back the bordism.**  If `X`
is a vertical gluing of the oriented bordism `W` and the cylinder over its target, and the
underlying bordisms are a vertical gluing for a pair `k₁`, `k₂` of maps of the segment, then
`X` is equivalent to `W`. -/
theorem IsVerticalGluing.equiv_of_cylinder_right {W X : TwoBordism S T}
    {j₁ : W.carrier → X.carrier} {j₂ : (cylinder T).carrier → X.carrier}
    (h : IsVerticalGluing W (cylinder T) X j₁ j₂)
    (hk : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W.forget (cylinder T).forget X.forget
      j₁ j₂) : X.Equiv W := by
  obtain ⟨i₁, i₂, l₁, l₂, h', hl⟩ := W.exists_isVerticalGluing_isVGluing_cylinder_right
  exact h.equiv_of_isVGluing_forget h' hk hl

/-- **Every vertical gluing with the cylinder over the source gives back the bordism.**  If `X`
is a vertical gluing of the cylinder over the source of the oriented bordism `W` and `W`, and
the underlying bordisms are a vertical gluing for a pair `k₁`, `k₂` of maps of the segment,
then `X` is equivalent to `W`. -/
theorem IsVerticalGluing.equiv_of_cylinder_left {W X : TwoBordism S T}
    {j₁ : (cylinder S).carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    (h : IsVerticalGluing (cylinder S) W X j₁ j₂)
    (hk : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ (cylinder S).forget W.forget X.forget
      j₁ j₂) : X.Equiv W := by
  obtain ⟨i₁, i₂, l₁, l₂, h', hl⟩ := W.exists_isVerticalGluing_isVGluing_cylinder_left
  exact h.equiv_of_isVGluing_forget h' hk hl

end TwoBordism

end BordismB
