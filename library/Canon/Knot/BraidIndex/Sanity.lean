/-
Tests for the braid index.
-/
import Canon.Braid.Closure.Sanity
import Canon.Knot.BraidIndex
import Canon.Knot.Standard
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests for `Knot.braidIndex`

The unknot has braid index one, each trefoil two; the index is at least the number of components,
depends only on the oriented link type, and is attained.
-/

namespace Knot

open scoped Manifold

namespace BraidIndexSanity

variable {m n : ℕ}
  {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Property. The number of strands of any braid of which the link is a closure bounds the index
from above. -/
theorem braidIndex_le {β : Braid.BraidGroup n} (h : Braid.IsClosure β L) : braidIndex L ≤ n :=
  Nat.sInf_le ⟨β, h⟩

/-- Property. The index is attained: a link that is a closure of some braid is a closure of a
braid on that many strands. -/
theorem exists_isClosure_braidIndex {β : Braid.BraidGroup n} (h : Braid.IsClosure β L) :
    ∃ γ : Braid.BraidGroup (braidIndex L), Braid.IsClosure γ L :=
  Nat.sInf_mem (s := {k : ℕ | ∃ γ : Braid.BraidGroup k, Braid.IsClosure γ L}) ⟨n, β, h⟩

/-- Property. A closure has at most as many components as the braid has strands. -/
theorem components_le_strands {β : Braid.BraidGroup n} (h : Braid.IsClosure β L) : m ≤ n := by
  obtain ⟨w, L₀, -, ⟨f, hf, -⟩, -⟩ := h
  have hinj : Function.Injective f := fun c c' hcc => by
    obtain ⟨d, -, hd⟩ := hf (f c)
    rw [hd c (Equiv.Perm.SameCycle.refl _ _), hd c' (hcc ▸ Equiv.Perm.SameCycle.refl _ _)]
  simpa using Fintype.card_le_of_injective f hinj

/-- Property. A link that is a closure of a braid has index at least its number of components;
in particular positive when it is not empty. -/
theorem components_le_braidIndex {β : Braid.BraidGroup n} (h : Braid.IsClosure β L) :
    m ≤ braidIndex L := by
  obtain ⟨γ, hγ⟩ := exists_isClosure_braidIndex h
  exact components_le_strands hγ

/-- Property. Equivalent oriented links have the same braid index. -/
theorem braidIndex_eq_of_equivalent (h : L.Equivalent L') : braidIndex L = braidIndex L' := by
  unfold braidIndex
  congr 1
  ext k
  exact ⟨fun ⟨β, hβ⟩ => ⟨β, hβ.of_equivalent h⟩, fun ⟨β, hβ⟩ => ⟨β, hβ.of_equivalent h.symm⟩⟩

/-- Value. The unknot has braid index one. -/
theorem braidIndex_unknot : braidIndex unknot = 1 :=
  le_antisymm (braidIndex_le Braid.ClosureSanity.isClosure_one_unknot)
    (components_le_braidIndex Braid.ClosureSanity.isClosure_one_unknot)

/-- Value. The left trefoil has braid index two, although it has one component. -/
theorem braidIndex_leftTrefoil : braidIndex leftTrefoil = 2 := by
  have h := Braid.ClosureSanity.isClosure_inv_cube_leftTrefoil
  refine le_antisymm (braidIndex_le h) ?_
  by_contra hlt
  obtain ⟨γ, hγ⟩ := exists_isClosure_braidIndex h
  have h1 : braidIndex leftTrefoil = 1 := by
    have := components_le_braidIndex h
    omega
  have key : ∀ (k : ℕ) (γ : Braid.BraidGroup k), k = 1 → Braid.IsClosure γ leftTrefoil → False := by
    intro k γ hk hc
    subst hk
    have : Subsingleton (Braid.BraidGroup 1) := Braid.BraidGroup.subsingleton_of_le_one le_rfl
    rw [Subsingleton.elim γ 1] at hc
    exact Braid.ClosureSanity.not_isClosure_one_leftTrefoil hc
  exact key _ γ h1 hγ

/-- Value. The figure-eight knot has braid index at most three and at least one. -/
theorem braidIndex_figureEight_le : 1 ≤ braidIndex figureEight ∧ braidIndex figureEight ≤ 3 :=
  ⟨components_le_braidIndex Braid.ClosureSanity.isClosure_figureEight,
    braidIndex_le Braid.ClosureSanity.isClosure_figureEight⟩

/-- Value. A link with two components never has braid index one. -/
theorem braidIndex_ne_one
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    {β : Braid.BraidGroup n} (h : Braid.IsClosure β L) : braidIndex L ≠ 1 := by
  have := components_le_braidIndex h
  omega

/-- Value. The empty link is the closure of the braid on no strands and has braid index `0`. -/
theorem braidIndex_empty
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) : braidIndex L = 0 := by
  refine Nat.le_zero.1 (braidIndex_le (β := (1 : Braid.BraidGroup 0)) ?_)
  exact ⟨[], L, map_one _, ⟨Fin.elim0, fun k => k.elim0, fun c => c.elim0⟩, Link.IsotopicB.refl L⟩

/-- Property. By Alexander's theorem every link is a closure of a braid on as many strands as its
index, so the index is never the junk value of an empty infimum. -/
theorem exists_isClosure_of_link {m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ) :
    ∃ γ : Braid.BraidGroup (braidIndex L), Braid.IsClosure γ L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  exact exists_isClosure_braidIndex (hβ.of_isotopic h01.symm)

/-- Property. Every link has index at least its number of components. -/
theorem components_le_braidIndex_link {m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ) :
    m + 1 ≤ braidIndex L := by
  obtain ⟨γ, hγ⟩ := exists_isClosure_of_link L
  exact components_le_braidIndex hγ

/-- Value. The right trefoil has braid index two. -/
theorem braidIndex_rightTrefoil : braidIndex rightTrefoil = 2 := by
  have h := Braid.ClosureSanity.isClosure_cube_rightTrefoil
  refine le_antisymm (braidIndex_le h) ?_
  by_contra hlt
  obtain ⟨γ, hγ⟩ := exists_isClosure_braidIndex h
  have h1 : braidIndex rightTrefoil = 1 := by
    have := components_le_braidIndex h
    omega
  have key : ∀ (k : ℕ) (γ : Braid.BraidGroup k), k = 1 →
      Braid.IsClosure γ rightTrefoil → False := by
    intro k γ hk hc
    subst hk
    have : Subsingleton (Braid.BraidGroup 1) := Braid.BraidGroup.subsingleton_of_le_one le_rfl
    rw [Subsingleton.elim γ 1] at hc
    exact not_isotopic_rightTrefoil_unknot
      (Braid.ClosureSanity.isClosure_one_iff_isotopic_unknot.1 hc)
  exact key _ γ h1 hγ

end BraidIndexSanity

end Knot
