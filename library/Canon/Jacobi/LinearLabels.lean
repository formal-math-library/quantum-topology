import Canon.Jacobi.TangleSpace
import Mathlib.Data.Fintype.BigOperators

/-!
# Legs labelled by linear combinations of variables

A Jacobi diagram some of whose legs carry formal linear combinations of variables stands for a
combination of ordinary diagrams: the labels are expanded multilinearly, one leg at a time.

## Main definitions

* `Jacobi.TangleDiagram.withLabels D i`: the diagram `D` with the variable `i ℓ` on each free
  leg `ℓ`.
* `Jacobi.TangleSpace.ofLabelled k κ D c`: the element denoted by the diagram `D` whose free
  legs carry the combinations `c ℓ`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {X Y : Type}

/-- The free legs of a diagram on the sites `X ⊕ Unit`: the legs at the last site, the ones that
are to be labelled. -/
abbrev FreeLeg (D : TangleDiagram (X ⊕ Unit)) : Type :=
  {ℓ : D.L // ℓ ∈ D.legs (Sum.inr ())}

/-- The diagram `D` with the variable `i ℓ` written on each free leg `ℓ`: the same graph, with
the legs at the sites of `X` where they were, and with the free legs that carry the variable `y`
placed at the colour `y`, in the order in which they were listed. -/
def withLabels [DecidableEq Y] (D : TangleDiagram (X ⊕ Unit)) (i : D.FreeLeg → Y) :
    TangleDiagram (X ⊕ Y) where
  V := D.V
  L := D.L
  graph := D.graph
  legs := Sum.elim (fun x => D.legs (Sum.inl x))
    fun y => ((D.legs (Sum.inr ())).attach.filter fun ℓ => i ℓ = y).map Subtype.val
  legs_nodup := by
    rintro (x | y)
    · exact D.legs_nodup _
    · exact ((List.nodup_attach.mpr (D.legs_nodup _)).filter _).map Subtype.val_injective
  legs_disjoint := by
    have key : ∀ (y : Y) (a : D.L),
        a ∈ ((D.legs (Sum.inr ())).attach.filter fun ℓ => i ℓ = y).map Subtype.val →
          ∃ h : a ∈ D.legs (Sum.inr ()), i ⟨a, h⟩ = y := by
      intro y a ha
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp ha
      exact ⟨ℓ.2, by simpa using (List.mem_filter.mp hℓ).2⟩
    rintro (x | y) (x' | y') hne a ha ha'
    · exact D.legs_disjoint _ _ (fun h => hne (by rw [Sum.inl_injective h])) ha ha'
    · exact D.legs_disjoint _ _ Sum.inl_ne_inr ha (key y' a ha').1
    · exact D.legs_disjoint _ _ Sum.inl_ne_inr ha' (key y a ha).1
    · obtain ⟨h, e⟩ := key y a ha
      obtain ⟨h', e'⟩ := key y' a ha'
      exact hne (by rw [← e, ← e'])
  legs_cover := fun a => by
    obtain ⟨s, hs⟩ := D.legs_cover a
    rcases s with x | u
    · exact ⟨Sum.inl x, hs⟩
    · exact ⟨Sum.inr (i ⟨a, hs⟩), List.mem_map.mpr
        ⟨⟨a, hs⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, by simp⟩, rfl⟩⟩
  linked_leg := D.linked_leg

end TangleDiagram

namespace TangleSpace

variable {X Y : Type}

/-- The element of the space of Jacobi diagrams denoted by a diagram some of whose legs are
labelled by formal linear combinations of variables. The diagram `D` has its legs on a skeleton
with components `X`, of kinds `κ`, or free, at the last site; the free leg `ℓ` carries the
combination `c ℓ` of variables from `Y`. The element is the sum, over all ways `i` of selecting
for each free leg `ℓ` one term `c ℓ (i ℓ) • i ℓ` of its combination, of the product of the
selected coefficients times the class of the diagram in which each free leg `ℓ` is labelled by
the single variable `i ℓ`: the labels are expanded multilinearly, one leg at a time. It lies in
the space of diagrams on the skeleton `X` with free legs coloured by the variables `Y`, which
carry no link relations. When all coefficients are `1`, the element is the sum over all ways of
choosing one variable from the combination of each leg; for the combination `x₁ + ⋯ + xₙ` on
every free leg this is the value on the diagram of the map `Δ^x_{x₁ … xₙ}` of
Bar-Natan–Le–Thurston.

See more: bar-natan-le-thurston-wheels p.16
See more: bar-natan-le-thurston-wheels p.17
See more: bar-natan-le-thurston-wheels p.16
See more: bar-natan-le-thurston-wheels p.17

Convention: the legs that carry combinations are the legs at the last site; a leg with an ordinary label `y` carries the combination `1 • y`; the terms selected are those with a coefficient that is not zero. -/
def ofLabelled (k : Type*) [CommRing k] (κ : X → SiteKind) [DecidableEq Y]
    (D : TangleDiagram (X ⊕ Unit)) (c : D.FreeLeg → Y →₀ k) :
    TangleSpace k (Sum.elim κ fun _ : Y => SiteKind.asterisk) :=
  ∑ i ∈ Fintype.piFinset fun ℓ => (c ℓ).support,
    (∏ ℓ, c ℓ (i ℓ)) • of k _ (D.withLabels i)

end TangleSpace

end Jacobi

end
