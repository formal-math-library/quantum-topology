/-
Proof of the theorem on the Euler number of a pushed-in spanning surface.
-/
import Canon.Knot.GordonLitherland.Statements
import Canon.Lemmas.Knot.GordonLitherland.EulerSum
import Canon.Lemmas.Knot.GordonLitherland.SectionExistence
import Canon.Lemmas.Knot.GordonLitherland.SectionLift

/-!
# The Euler number of a pushed-in spanning surface

## Main results

* `Knot.eulerNumber_eq_neg_half_linkingNumber_doublePushOff_proved`: every push-in has an Euler
  number, and it is minus half the linking number of the link with its double push-off.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **The Euler number of a pushed-in spanning surface is `-lk (L, L^F) / 2`.**

Proves: `Knot.eulerNumber_eq_neg_half_linkingNumber_doublePushOff`.
Route: the transfer numbers are twice the linking numbers with the push-off into the surface
(`Link.IsSpanningSurface.eventually_transferLinkingNumber_eq`).  A section with finitely many
transverse zeros exists by Sard (`Link.IsSpanningSurface.exists_section`,
`exists_isIndexSum_of_section`).  The sum of its indices is the winding of its boundary values,
by Stokes' formula for twisted forms on the surface
(`sum_integral_angVel_eq_two_pi_mul_sum_sign`, `isLocalIndex_pushPoint_iff`); these wind as the
Seifert framing does about the inward direction (`integral_angVel_boundary_eq`), and this winding
is a linking number, as the push-offs along a Seifert surface do not link the link
(`sum_integral_angVel_framing_eq`).
Departures: the closed surface `F' ∪ S` and its self-intersection number are not used; the index
sum is evaluated analytically on the surface in `ℝ³`. -/
theorem eulerNumber_eq_neg_half_linkingNumber_doublePushOff_proved (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) :
    ∃ m : Fin n → Fin n → ℤ,
      (∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) ∧
      (∀ i j k, IsTransferLinkingNumber F (L i) (L j) k → k = m i j) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ e, L.IsEulerNumber F' e) ∧
        ∀ e, L.IsEulerNumber F' e → 2 * e = -∑ i, ∑ j, m i j := by
  obtain ⟨m, hm, hmu⟩ := hF.exists_transferLinkingNumber
  refine ⟨m, hm, hmu, hF.exists_isPushedIn, ?_⟩
  rintro F' ⟨f, hf, hf0, hf01, hfd, rfl⟩
  have hlt : ∀ y ∈ F, f y < 1 := fun y hy => by
    by_cases hyL : y ∈ L.carrier
    · rw [hf0 y hyL]
      exact one_pos
    · exact (hf01 y ⟨hy, hyL⟩).2
  refine ⟨?_, fun e he => hF.two_mul_eulerNumber_eq hf hf0 hlt hfd hm he⟩
  obtain ⟨S, ν, hS⟩ := exists_isOrientedSurface hn L
  obtain ⟨W, U, b, Z, hW, hFW, hU, hb, hUn, hbd, hZ, hZL, hreg⟩ :=
    hF.exists_section hf hf0 (fun p hp => (hf01 p hp).1) hfd hS.2.1
      (fun i t => hS.unit_normal_link i t) contDiff_stereoLam stereoLam_pos
  obtain ⟨e, he⟩ := exists_isIndexSum_of_section hS hF hf hf0 hlt hW hFW hU hb hUn hbd
    (Z.finite_toSet.subset fun x hx => (hZ x).2 hx)
    fun x hx hb0 hU0 => ⟨hZL x ((hZ x).2 ⟨hx, hb0, hU0⟩), hreg x ((hZ x).2 ⟨hx, hb0, hU0⟩)⟩
  exact ⟨e, ⟨F, hF, f, hf, hf0, hf01, hfd, rfl⟩, he⟩

end Knot
