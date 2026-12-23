/-
Maps between the complexes on pairs of a generator and a level, and the maps they induce.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# Maps given by coefficients

The differentials of the four flavours send `[x, i]` to a sum of `c x y n • [y, i - n]`.  The maps
between the complexes of two diagrams are given by coefficients in the same way.

## Main definitions

* `FloerAnalysis.levelMap c L`: the linear map with coefficients `c` on the levels in `L`.
* `FloerAnalysis.InducesOnHomology f m`: the map `m` of homology modules is induced by `f`.
-/

open scoped Polynomial

namespace FloerAnalysis

open HeegaardFloer

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- The linear map between the modules on the pairs of a generator and a level in `L` that sends
`[x, i]` to the sum of `c x y (i - j) • [y, j]` over the generators `y` and the levels `j` in
`L`: the rule by which a count `c x y n` of classes of multiplicity `n` at the basepoint gives a
map `[x, i] ↦ ∑ c x y n • [y, i - n]` of the complexes of a flavour.  For one set of generators it
is `HeegaardFloer.levelDifferential`.

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.68
Convention: the sum is zero when infinitely many terms are non-zero, as for levelDifferential; the coefficients are an argument, so this is the formula's rule alone, wider than the source's maps, whose strip or triangle counts `IsContinuationMap` and other predicates put in. -/
noncomputable def levelMap (c : G → G' → ℤ → R) (L : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G' × L →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    ∑ᶠ p' : G' × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))

/-- The linear map `m` between the homology modules of two complexes on pairs of a generator and
a level, with differentials given by the coefficients `cG` and `cG'`, is *induced* by the map `f`
of the complexes: `f` is a chain map that commutes with `U`, and `m` carries the class of every
cycle to the class of its image under `f`, which is a cycle.

See more: ozsvath-szabo-holomorphic-disks p.49 ; ozsvath-szabo-holomorphic-disks p.69
Convention: cycles are those of `HeegaardFloer.levelHomology`, stable under `U`; every class has a cycle, so `f` determines `m`; `f` is any `U`-equivariant chain map, not only one given by counts of strips or triangles, which the predicates using this notion supply. -/
def InducesOnHomology {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R} {L : Set ℤ}
    (f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R))
    (m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L) : Prop :=
  f ∘ₗ levelDifferential cG L = levelDifferential cG' L ∘ₗ f ∧
    f ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ f ∧
    ∀ (v : G × L →₀ R)
      (hv : Module.AEval'.of (lowerLevel R G L) v ∈
        stableCycles (lowerLevel R G L) (levelDifferential cG L)),
      ∃ hfv : Module.AEval'.of (lowerLevel R G' L) (f v) ∈
          stableCycles (lowerLevel R G' L) (levelDifferential cG' L),
        m (Submodule.Quotient.mk ⟨_, hv⟩) = Submodule.Quotient.mk ⟨_, hfv⟩

end FloerAnalysis
