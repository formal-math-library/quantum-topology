/-
Presentations of one cobordism are related by the relative moves.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# The moves between two surgery presentations

Surgery presentations, in the box of width and height two, of tangles that present equivalent
cobordisms are related by isotopies with fixed ends and by twist moves.  A presentation in any box
is rescaled to one in that box.

Route: each presentation is moved to a regular one, the two with one speed; these are glued onto
one manifold, and two gluings are related by the moves.
Departure: the moves keep the ends, so the moves of Fenn and Rourke are made inside the box.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_rescaled`
* `FiniteTypeFoundations.RelativeKirby.eqvGen_tangleMove_of_presents`
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k k' : ℕ}

/-- **A surgery presentation rescaled to the box of width and height two.** -/
theorem exists_rescaled {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) :
    ∃ S₀ : FramedTangleB (g + f) k, S.IsRescaling S₀ ∧ S₀.width = 2 ∧ S₀.height = 2 ∧
      IsSurgeryOn S₀ B := by
  have hw := S.width_pos
  have hh := S.height_pos
  have hf := FramedTangleB.isIncrDiffeo_const_mul (r := 2 / S.width) (by positivity)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (r := 2 / S.height) (by positivity)
  let S₀ := S.rescale _ _ hf hg (mul_zero _) (mul_zero _)
  have h0w : S₀.width = 2 := div_mul_cancel₀ 2 hw.ne'
  have h0h : S₀.height = 2 := div_mul_cancel₀ 2 hh.ne'
  have hpt : ∀ p : ℝ × ℝ × ℝ, boxToCube S₀.toTangleB
      (2 / S.width * p.1, p.2.1, 2 / S.height * p.2.2) = boxToCube S.toTangleB p := fun p => by
    ext i
    fin_cases i <;> simp [boxToCube, h0w, h0h] <;> ring
  have hvec : ∀ p : ℝ × ℝ × ℝ, boxToCubeLinear S₀.toTangleB
      (2 / S.width * p.1, p.2.1, 2 / S.height * p.2.2) = boxToCubeLinear S.toTangleB p :=
    fun p => by
      ext i
      fin_cases i <;> simp [boxToCubeLinear, h0w, h0h] <;> ring
  have hd : ∀ r x : ℝ, deriv (fun y : ℝ => r * y) x = r := fun r x =>
    ((hasDerivAt_id x).const_mul r).deriv.trans (mul_one r)
  obtain ⟨K, J, ⟨hK, hJ, hrest⟩, hF⟩ := hS
  refine ⟨S₀, FramedTangleB.isRescaling_rescale S hf hg (mul_zero _) (mul_zero _), h0w, h0h,
    K, J, ⟨fun a => ?_, fun j => ?_, hrest⟩, hF⟩
  · have e1 : ∀ t, boxToCube S₀.toTangleB (S₀.arc (finSumFinEquiv a) t) =
        boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t) := fun t => hpt _
    have e2 : ∀ t, boxToCubeLinear S₀.toTangleB (S₀.arcFrame (finSumFinEquiv a) t) =
        boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t) := fun t => by
      refine Eq.trans (congrArg _ ?_) (hvec _)
      simp [S₀, FramedTangleB.rescale, hd]
    simpa only [e1, e2] using hK a
  · have e1 : ∀ t, boxToCube S₀.toTangleB (S₀.circle j t) =
        boxToCube S.toTangleB (S.circle j t) := fun t => hpt _
    have e2 : ∀ t, boxToCubeLinear S₀.toTangleB (S₀.circleFrame j t) =
        boxToCubeLinear S.toTangleB (S.circleFrame j t) := fun t => by
      refine Eq.trans (congrArg _ ?_) (hvec _)
      simp [S₀, FramedTangleB.rescale, hd]
    simpa only [e1, e2] using hJ j

/-- **Surgery presentations of equivalent cobordisms are related by the moves.** -/
theorem eqvGen_tangleMove_of_presents {C C' : Cobordism g f} (he : C.Equivalent C')
    {B B' : BottomTopTangle g f} (hB : B.Presents C) (hB' : B'.Presents C')
    {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'}
    (hS : IsSurgeryOn S B) (hS' : IsSurgeryOn S' B') (hw : S.width = 2)
    (hh : S.height = 2) (hw' : S'.width = 2) (hh' : S'.height = 2) :
    Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  obtain ⟨c₀, hc₀, h₀⟩ := exists_regular hS hw hh
  obtain ⟨c₁, hc₁, h₁⟩ := exists_regular hS' hw' hh'
  have hc : 0 < min c₀ c₁ / 2 := half_pos (lt_min hc₀ hc₁)
  obtain ⟨S₁, K, J, ρ, hm, hr⟩ := h₀ _
    ⟨hc, by linarith [min_le_left c₀ c₁]⟩
  obtain ⟨S₂, K', J', ρ', hm', hr'⟩ := h₁ _
    ⟨hc, by linarith [min_le_right c₀ c₁]⟩
  obtain ⟨M, L, L₂, ψ, ψ₂, θ, hL, hL₂, hg, hg₂, hag⟩ := exists_gluings he hB hB' hr hr'
  exact hm.trans _ _ _ ((eqvGen_of_gluings (hr'.soft.width.trans hr.soft.width.symm)
    (hr'.soft.height.trans hr.soft.height.symm) hL hL₂ hg hg₂ hag).trans _ _ _ hm'.symm)

end FiniteTypeFoundations.RelativeKirby

end
