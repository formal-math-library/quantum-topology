/-
The levels of an integral knot complex whose hooks have rank one modulo every prime.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PointTorsion
import Canon.Lemmas.FloerApplications.LensSpace.Integral.RegionReduction
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseClasses

/-!
# No torsion in the levels

Let the generators lie in the levels `[c - g, c + g]` and let the reductions modulo each prime
of a full knot complex have one dimension of homology on the two axes and on the hooks of the
levels strictly between the ends.  Then over each point there is at most one class modulo every
prime, so the integral homology of each level has no torsion.

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_level_of_hooks`
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module KnotFloer

variable {G : Type*} [Finite G] {A : G → ℤ} {c g : ℤ}
  {D : ∀ l : ℕ, (G × ℤ →₀ ZMod l) →ₗ[ZMod l] (G × ℤ →₀ ZMod l)}

/-- **No torsion in a level**, when the generators lie in `[c - g, c + g]`, the axes and the hooks
strictly between have one dimension of homology modulo every prime, and the integral map on the
level reduces to the entries of the complex. -/
theorem isAddTorsionFree_level_of_hooks (hrange : ∀ x, |A x - c| ≤ g)
    (hD : ∀ (l : ℕ) [Fact l.Prime], D l ∘ₗ D l = 0)
    (hfil : ∀ l p q, D l (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (hU : ∀ l x y a b,
      D l (single (x, a + 1) 1) (y, b + 1) = D l (single (x, a) 1) (y, b))
    (haxes : ∀ (l : ℕ) [Fact l.Prime],
      regionDim (D l) (fun x => A x - c) {p : ℤ × ℤ | p.1 = 0} = 1 ∧
      regionDim (D l) (fun x => A x - c) {p : ℤ × ℤ | p.2 = 0} = 1)
    (hhook : ∀ (l : ℕ) [Fact l.Prime] (s : ℤ), |s| < g →
      regionDim (D l) (fun x => A x - c) {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
    {m : ℤ} {d : ({x // A x = m} →₀ ℤ) →ₗ[ℤ] ({x // A x = m} →₀ ℤ)}
    (hd : ∀ v, d (d v) = 0)
    (hentry : ∀ l x y, D l (single (x.1, 0) 1) (y.1, 0) = ((d (single x 1) y : ℤ) : ZMod l)) :
    IsAddTorsionFree (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) := by
  refine isAddTorsionFree_of_natCard_le hd fun l hl => ?_
  have : Fact l.Prime := ⟨hl⟩
  have hfil' : ∀ p q, D l (single p 1) q ≠ 0 →
      q.2 ≤ p.2 ∧ q.2 + (A q.1 - c) ≤ p.2 + (A p.1 - c) := fun p q h => by
    have := hfil l p q h
    omega
  have hpoint := regionDim_point_le_one_of_hooks (hD l) hfil' (hU l)
    hrange
    (haxes l).1 (haxes l).2 (hhook l) (m - c)
  have hf : Function.Injective fun x : {x // A x = m} => (x.1, (0 : ℤ)) := fun x y h =>
    Subtype.ext (congrArg Prod.fst h)
  have hrange' : regionBasis (fun x => A x - c) {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m - c} =
      (Set.range fun x : {x // A x = m} => (x.1, (0 : ℤ)) : Set (G × ℤ)) := by
    ext ⟨x, a⟩
    simp only [regionBasis, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Subtype.exists,
      exists_prop]
    exact ⟨fun ⟨h1, h2⟩ => ⟨x, by omega, rfl, h1.symm⟩,
      fun ⟨_, h, rfl, h'⟩ => ⟨h'.symm, by omega⟩⟩
  rw [regionDim, hrange', blockRank_range_eq_finrank_reduceMod hf (hentry l),
    Nat.card_range_of_injective hf] at hpoint
  omega

end FarFloer.LensSpace

end
