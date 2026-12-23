/-
The corrected count of representations is Walker's invariant: proof.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Walker.BaseCase.Proofs.Value
import Canon.Lemmas.Walker.Exchange.Unique
import Canon.Lemmas.Walker.Proofs.Assembly.Deduction
import Canon.Lemmas.Walker.Proofs.Filling.Realise
import Canon.Lemmas.Walker.Triangle.Proofs.Relation
import Canon.Lescop.Invariant.Proofs.Walker
import Canon.FurtherNotions.Walker.Statements

/-!
# The corrected count of representations is Walker's invariant: proof

Keep one side of a Heegaard splitting and the slopes of the other side on all handles but one.  If
the slopes `a` and `b` on the last handle have the intersection number `1`, then the corrected
counts for `a`, `b` and `a + b` satisfy a relation.  Walker's surgery formula gives the same
relation for the function that it determines.  So the two agree by induction on the order of the
first homology group, because both are twice Casson's invariant on integral homology spheres.

## Main result

* `ComparisonTheorems.Walker.exists_isCorrectedCount_isWalkerInvariant_proved`
-/

open Manifold3
open scoped Manifold

namespace ComparisonTheorems.Walker

/-- **The corrected count of representations is Walker's invariant**: proof of
`ComparisonTheorems.Walker.exists_isCorrectedCount_isWalkerInvariant`.

Route: the function with Walker's surgery formula, its uniqueness and its relation to Lescop's
invariant are `Lescop.lescopInvariant_eq_walker_proved`, and Heegaard splittings exist by
`Canon.exists_heegaardFlow`.  As in Walker's book, some perturbation makes the count possible
(`WordPair.exists_isValue`), and where irreducible classes appear or disappear at a reducible one,
the correction term changes with their number (`compactIntersectionNumber_twist`), so that the
count has one value (`WordPair.IsValue.unique`).
Departures: Walker compares the splittings of a manifold by stabilisation, with the theorem of
Reidemeister and Singer, and then proves the surgery formula for the count.  Here a splitting is
given by words (`exists_hasWords`), and the counts for the slopes `a`, `b` and `a + b` on one handle
satisfy a relation (`exists_isValue_triangle`).  The function with the surgery formula satisfies it
too (`exists_isRealised_of_add`, `exists_isRealised_add`).  An induction on the order of the first
homology group (`WordPair.eq_det_mul_of_triangle`) leads to integral homology spheres, where the
count is twice Casson's invariant (`WordPair.IsValue.eq_of_isIntegralHomologySphere`). -/
theorem exists_isCorrectedCount_isWalkerInvariant_proved :
    ∃ lamW : ∀ M : BordismB.ClosedOrientedManifold 3,
        IsRationalHomologySphere (𝓡 3) M.carrier → ℚ,
      (∀ M hM,
        (∃ (g : ℕ) (W₁ W₂ : Set M.carrier), IsHeegaardSplitting g W₁ W₂) ∧
          ∀ (g : ℕ) (W₁ W₂ : Set M.carrier) (hs : IsHeegaardSplitting g W₁ W₂) (v : ℝ),
            IsCorrectedCount M.orientation hs v ↔ v = lamW M hM) ∧
      (∀ lam, Casson.IsWalkerInvariant lam ↔ lam = lamW) ∧
      ∀ M hM (z : ℚ), Lescop.IsLescopInvariant M z ↔
        lamW M hM = 2 * z / firstHomologyOrder M.carrier := by
  obtain ⟨⟨lamW, hW, hunique⟩, h⟩ := Lescop.lescopInvariant_eq_walker_proved
  refine ⟨lamW, fun M hM => ⟨?_, fun g W₁ W₂ => ?_⟩, fun lam => ⟨hunique lam, fun h => h ▸ hW⟩,
    fun M hM z => ?_⟩
  · let N : Canon.ClosedOrientedManifold 3 := ⟨M.carrier, M.orientation.toOther⟩
    have : ConnectedSpace N.carrier := hM.2.2.2.2.1
    obtain ⟨F⟩ := Canon.exists_heegaardFlow N
    obtain ⟨m⟩ := F.nonempty_middleSurface
    exact ⟨_, _, _, Bridge.isHeegaardSplitting_iff_other.2 (m.isHeegaardSplitting 0)⟩
  · exact isCorrectedCount_iff_eq (fun h hw hw' => hw.unique h hw')
      (fun U _ _ _ _ ha hb hc hab pa pb => exists_isValue_triangle U hab ha hb hc pa pb)
      (fun U _ _ _ _ ha hb hc hab pa pb _ hv => exists_isRealised_of_add hW U ha hb hc hab pa pb hv)
      (fun U _ _ _ _ ha hb hc hab pa pb _ hv => exists_isRealised_add hW U ha hb hc hab pa pb hv)
      (fun M hM _ _ hM' hs _ hw _ hv => hv.eq_of_isIntegralHomologySphere hW M hM hM' hs hw) M hM
  · have : (firstHomologyOrder M.carrier : ℚ) ≠ 0 := by
      have := hM.2.2.2.2.2
      exact_mod_cast Nat.card_pos.ne'
    rw [h lamW hW M hM z, eq_div_iff this, mul_comm]
    constructor <;> intro h <;> linarith

end ComparisonTheorems.Walker
