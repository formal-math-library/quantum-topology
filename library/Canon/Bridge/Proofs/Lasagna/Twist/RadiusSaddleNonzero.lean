/-
Shells with one saddle of the radius act nonzero on Khovanov–Rozansky homology.
-/
import Canon.Bridge.Proofs.Knot.Movie.OneSaddle
import Canon.Bridge.Proofs.Lasagna.Twist.SaddleNonzero
import Canon.Lemmas.Lasagna.Twist.Saddle.CriticalReverse

/-!
# Shells with one saddle of the radius act nonzero

A shell over a cobordism between drawn links whose surface has one saddle of the radius is the
shell over a ribbon cobordism of Euler characteristic minus one each component of which meets the
bottom, so its map is not zero.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_evaluate_ne_zero_of_radiusSaddle`.
-/

open BarNatan
open scoped Manifold

noncomputable section

namespace Lasagna

/-- The cobordism of such a shell has Euler characteristic minus one. -/
theorem Diagram.IsShellOf.eulerCharacteristic_eq_neg_one {X Y : DrawnRecord}
    {S : Knot.LinkCobordism X.link Y.link} {K K' : SphereLink}
    {E : Diagram (fun _ : Unit => K) K'} {y₀ : EuclideanSpace ℝ (Fin 4)} (hE : E.IsShellOf S)
    (h : E.surface.IsRadiusSaddle y₀) :
    AlgebraicTopology.eulerCharacteristic S.surface = -1 := by
  obtain ⟨V, φ, q, hφ, hq, ht, hc, hinj, hpos, hneg, honly⟩ :=
    Diagram.IsShellOf.exists_saddle_chart hE h
  exact S.eulerCharacteristic_eq_neg_one_of_saddle hφ hq ht hc hinj hpos hneg honly

/-- Components in the slab which meet the bottom are components which meet the bottom. -/
private theorem meetsBottom_of_connectedComponentIn {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    (h : ∀ p ∈ S.surface, ∃ q ∈ connectedComponentIn S.surface p, q.2 = 0) : S.MeetsBottom :=
  fun p => by
    obtain ⟨q, hq, hq0⟩ := h p p.2
    rw [connectedComponentIn_eq_image p.2] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨q', hq', hq0⟩

/-- Each component of the cobordism of such a shell meets the bottom. -/
theorem Diagram.IsShellOf.meetsBottom {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    {K K' : SphereLink} {E : Diagram (fun _ : Unit => K) K'} {y₀ : EuclideanSpace ℝ (Fin 4)}
    (hE : E.IsShellOf S) (h : E.surface.IsRadiusSaddle y₀) : S.MeetsBottom :=
  meetsBottom_of_connectedComponentIn fun _ hp =>
    Diagram.IsShellOf.exists_mem_connectedComponentIn_bottom hE h hp

/-- Each component of the reversed cobordism of such a shell meets its bottom. -/
theorem Diagram.IsShellOf.meetsBottom_reverse {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    {K K' : SphereLink} {E : Diagram (fun _ : Unit => K) K'} {y₀ : EuclideanSpace ℝ (Fin 4)}
    (hE : E.IsShellOf S) (h : E.surface.IsRadiusSaddle y₀) : S.reverse.MeetsBottom :=
  meetsBottom_of_connectedComponentIn fun _ hp =>
    Diagram.IsShellOf.exists_mem_connectedComponentIn_bottom_reverse hE h hp

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **A shell with one saddle of the radius acts nonzero**, whatever its framing. -/
theorem Theory.IsKhRTwo.exists_evaluate_ne_zero_of_radiusSaddle (hA : A.IsKhRTwo)
    {X Y : DrawnRecord} {S : Knot.LinkCobordism X.link Y.link} {K L : SphereLink}
    (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    {E : Diagram (fun _ : Unit => K) L} (hE : E.IsShellOf S) {y₀ : EuclideanSpace ℝ (Fin 4)}
    (h : E.surface.IsRadiusSaddle y₀) :
    ∃ (p : ℤ × ℤ) (x : A.space K p), A.evaluate E (fun _ => p) (fun _ => x) ≠ 0 :=
  Theory.IsKhRTwo.exists_evaluate_ne_zero_of_ribbon hA
    (Diagram.IsShellOf.hasRibbonHeight hE h) (Diagram.IsShellOf.meetsBottom hE h)
    (Diagram.IsShellOf.eulerCharacteristic_eq_neg_one hE h) hK hL hE

end Lasagna

end
