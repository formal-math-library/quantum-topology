/-
Ignored framings pass forward along merges.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.RadiusSaddleNonzero
import Canon.Bridge.Proofs.Lasagna.Twist.Signs
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Proofs.ForwardRule
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.MergeShell
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# Merges send ignored framings forward

A merge of links off the pole gives, after both ends are moved to vertical mirrors of plane
records, a diagram in the shell whose surface has one saddle of the radius and no component that
meets two components of the upper end.  Its value is not zero, so the forward rule applies.

## Main results

* `Lasagna.Theory.IgnoresFraming.of_isMergeMove`: the merge rule.
-/

open scoped Manifold ContDiff
open Set Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Theory

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **Ignored framings pass forward along merges** in a chart off the pole, between links off
the pole. -/
theorem IgnoresFraming.of_isMergeMove (hA : A.IsKhRTwo)
    {q : Slice → S3} {V : Set Slice} {G : ℝ × ℂ → ℝ} {K K' : SphereLink}
    (hq : range q ⊆ {Knot.spherePole}ᶜ) (hK : K.carrier ⊆ {Knot.spherePole}ᶜ)
    (hK' : K'.carrier ⊆ {Knot.spherePole}ᶜ) (h : SphereLink.IsMergeMove q V G K K')
    (hI : A.IgnoresFraming K) : A.IgnoresFraming K' := by
  have hqp : Knot.spherePole ∉ range q := fun e => hq e rfl
  have hKp : Knot.spherePole ∉ K.carrier := fun e => hK e rfl
  have hKp' : Knot.spherePole ∉ K'.carrier := fun e => hK' e rfl
  obtain ⟨D, F, L, Θ, hD, hL, hΘ, hmap⟩ := exists_planeRecord_of_notMem hKp
  obtain ⟨D', F', L', Θ', hD', hL', hΘ', hmap'⟩ := exists_planeRecord_of_notMem hKp'
  obtain ⟨-, Ξ, -, hi, hΞ⟩ := hΘ.exists_sphereEnd
  obtain ⟨-, Ξ', -, hi', hΞ'⟩ := hΘ'.exists_sphereEnd
  obtain ⟨E, y₀, hb, hpole, hin, hout, hsaddle, hcomp⟩ := Saddle.exists_mergeShell h hqp hKp
    hΘ hΘ' hΞ hΞ' (hmap Ξ hΞ) (hmap' Ξ' hΞ')
  obtain ⟨S, hS⟩ := Diagram.IsShellOf.exists_of_collars (X := (⟨D, F, hD⟩ : DrawnRecord).link)
    (Y := (⟨D', F', hD'⟩ : DrawnRecord).link) hL hL' E hb hpole (δ := 1 / 32) (by norm_num) hin
    hout
  obtain ⟨p, x, hne⟩ := IsKhRTwo.exists_evaluate_ne_zero_of_radiusSaddle (A := A) hA hL hL' hS
    hsaddle
  exact (ignoresFraming_iff_of_isMappedTo hi' (hmap' Ξ' hΞ')).2
    (IgnoresFraming.of_evaluate_ne_zero E (hA.actsBySigns L')
      (fun _ => (ignoresFraming_iff_of_isMappedTo hi (hmap Ξ hΞ)).1 hI) hcomp
      ⟨fun _ => p, fun _ => x, hne⟩)

end Theory

end Lasagna

end
