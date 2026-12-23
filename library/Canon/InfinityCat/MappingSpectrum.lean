import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityFoundations.Spectra
import Canon.InfinityFoundations.Yoneda

/-!
# The mapping spectrum functor of a stable infinity-category

For a stable infinity-category `C` the mapping spectra `map (x, y)` form a functor of two
variables `Cᵒᵖ × C ⟶ Sp` that is exact in each variable and whose composite with `Ω^∞` is the
functor of mapping spaces.  It is given here by these two properties.

## Main definitions

* `InfinityCat.IsMappingSpectrumFunctor m`: `m` is a mapping spectrum functor.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A functor `m : Cᵒᵖ × C ⟶ Sp` is a *mapping spectrum functor* of the stable infinity-category
`C` when it is exact, so preserves finite colimits, separately in each variable and its composite
with `Ω^∞` is a mapping space functor of `C`, in the sense that it classifies the left fibration
of twisted arrows.  No other simplicial set `C` has a mapping spectrum functor.

See more: gaitsgory-rozenblyum-vol1 p.104 ; gaitsgory-rozenblyum-vol1 p.97
Convention: the source's mapping spectra are characterised, not chosen: for stable `C` exact means right exact, and an exact functor to spectra is determined by its composite with `Ω^∞`, so this is an equivalent form of the relative inner Hom; `C` is any simplicial set of the universe of spectra that is a stable infinity-category, cocomplete or not, the small stable ones being among them. -/
def IsMappingSpectrumFunctor {C : SSet.{w + 1}}
    (m : C.op ⊗ C ⟶ InfinityFoundations.spectra.{w}) : Prop :=
  (∀ y : C _⦋0⦌, SSet.IsRightExact (lift (𝟙 C.op) (SSet.const y) ≫ m)) ∧
    (∀ x : C.op _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 C) ≫ m)) ∧
    SSet.IsStableCategory C ∧
    InfinityFoundations.IsClassifiedBySpaces (SSet.twistedDiagonal C)
      (m ≫ InfinityFoundations.omegaInfinity.{w})

end InfinityCat
