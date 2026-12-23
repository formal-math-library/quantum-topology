/-
The multiple covers of the zero section of the resolved conifold.
-/
import Canon.StatementNotions.VirtualClass

/-!
# Multiple covers of the zero section of the resolved conifold

The normal bundle of the zero section `ℙ¹` is `N = O(-1) ⊕ O(-1)`.  A stable map `f` of positive
degree to `ℙ¹` has the obstruction space `H¹(f^* N)`, and the Gromov–Witten invariant of the
threefold is the integral of the Euler class of the bundle `R¹π_* f^* N` of these spaces over the
virtual class of the stable maps to `ℙ¹`.

## Main definitions

* `StatementNotions.GromovWitten.conifoldInvariant`: the rational numbers `N_{g,d}`.
-/

noncomputable section

open GromovWitten

namespace StatementNotions.GromovWitten

/-- The virtual integral at the weights `1`, `0` and `-1` of the torus is a rational number. -/
theorem existsUnique_ratCast_eq_virtualIntegral (g d : ℕ) :
    ∃! q : ℚ, (q : ℂ) = virtualIntegral 1 g d 0 (-1) := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' => Rat.cast_injective (h.trans h'.symm)
  obtain ⟨q, hq, -⟩ := resolvedConifold.existsUnique_map_eq_fixedIntegral (K := ℚ) ![0, -1, 0] g
    (conifoldClass d) ![] ![]
  refine ⟨q, ?_⟩
  rw [virtualIntegral, if_neg one_ne_zero, ← eq_ratCast (Rat.castHom ℂ), hq]
  congr 1
  · refine .trans ?_ (torusWeight_eq_iff.1
      (existsUnique_torusWeight_eq 1 0 (-1)).choose_spec.1).symm
    funext i
    fin_cases i <;> simp
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- The **Gromov–Witten invariant** `N_{g,d}` of the resolved conifold: the degree of the Euler
class of `R¹π_* f^* (O(-1) ⊕ O(-1))` capped with the virtual fundamental class of Behrend and
Fantechi, in the localised equivariant homology of the space of stable maps `f` of genus `g` and
degree `d` to the line.  That it is this degree is proved for all `d ≥ 1`:
`GromovWitten.FixedMaps.conifoldInvariant_eq_degree_cap`.  It is defined as the value by virtual
localisation, an integral over the stable maps that a torus fixes
(`StatementNotions.GromovWitten.conifoldInvariant_eq_obstructionIntegral`), as Fang and Zong define it
on p.9.  No torus gives another value: `GromovWitten.AnyLift.virtualIntegral_eq_conifoldInvariant`.

Convention: the integral over the virtual class is evaluated by virtual localisation for the torus fixing the volume form, the Euler class being given on the fixed loci, with the weights 0, 1 and -1, 0 of the two summands at the two fixed points (p.15); d ≥ 1 is meant, and the value at d = 0 is 0.

The number has the values that Faber and Pandharipande give on p.3
(`StatementNotions.GromovWitten.conifoldInvariant_eq_one_div`,
`StatementNotions.GromovWitten.conifoldInvariant_eq_bernoulli`), and it is the sum on their p.15
(`StatementNotions.GromovWitten.conifoldInvariant_eq_localisation`).  For `(g,d) = (0,2)` and `(1,1)`
it is the integral over the whole space of stable maps
(`StatementNotions.GromovWitten.conifoldInvariant_eq_doubleCovers`,
`StatementNotions.GromovWitten.conifoldInvariant_eq_productIntegral`).  For `(g,d) = (0,1)` it is the
number of stable maps: `StatementNotions.GromovWitten.conifoldInvariant_eq_sum_stableMaps`.

See more: faber-pandharipande-hodge-integrals-gromov p.3
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
See more: faber-pandharipande-hodge-integrals-gromov p.15
See more: fang-zong-topological-recursion-conifold p.9 -/
def conifoldInvariant (g d : ℕ) : ℚ :=
  (existsUnique_ratCast_eq_virtualIntegral g d :
    ∃! q : ℚ, (q : ℂ) = virtualIntegral (t := 1) g d (a := 0) (b := -1)).choose

end StatementNotions.GromovWitten
