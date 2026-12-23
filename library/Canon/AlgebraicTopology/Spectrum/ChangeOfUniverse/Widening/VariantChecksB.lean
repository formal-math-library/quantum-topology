import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse

universe u u' v w w'

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

section OldBody

variable {L : Type w'} [TopologicalSpace L] (ι : C(L, LinearIsometrySpace U U'))
  (X : Spectrum.{u, v} (IndexingSet.univ (U := U)))
  (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))

/-- An earlier form of the definition of
Elmendorf's topology on `S(X, Y)`: the finest making continuous
every `h : T → S(X, Y)` with `π ∘ h : T → L` continuous and `t ↦ h(t)` a map `T ⋉ X → Y`, for
every space `T`. -/
def instTopologicalSpaceParamMapSpaceOld : TopologicalSpace (ParamMapSpace ι X Y) :=
  ⨆ (T : Type (max u v w')) (_ : TopologicalSpace T) (h : T → ParamMapSpace ι X Y)
    (hc : Continuous fun t => (h t).1)
    (_ : ∃ g : TwistedHom (ι.comp ⟨fun t => (h t).1, hc⟩) X.obj Y.obj, ∀ t, g.hom t = (h t).2),
    TopologicalSpace.coinduced h ‹_›

end OldBody

attribute [local instance high] instTopologicalSpaceParamMapSpaceOld

/-- As it stood:
Elmendorf's criterion, ⸢if⸣ half: `h : T → S(X, Y)` is continuous when `π ∘ h` is continuous
and `t ↦ h(t)` is a map `T ⋉ X → Y` over `ι ∘ π ∘ h`. -/
theorem continuous_paramMapSpace_of_twistedHom_old {L : Type w} [TopologicalSpace L]
    (ι : C(L, LinearIsometrySpace U U')) (X : Spectrum.{u, v} (IndexingSet.univ (U := U)))
    (Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))) {T : Type (max u v w)}
    [TopologicalSpace T] (h : T → ParamMapSpace ι X Y) (hc : Continuous fun t => (h t).1)
    (g : TwistedHom (ι.comp ⟨fun t => (h t).1, hc⟩) X.obj Y.obj) (hg : ∀ t, g.hom t = (h t).2) :
    Continuous h :=
  continuous_iSup_rng (i := T) <| continuous_iSup_rng (i := ‹_›) <| continuous_iSup_rng (i := h) <|
    continuous_iSup_rng (i := hc) <| continuous_iSup_rng (i := ⟨g, hg⟩) continuous_coinduced_rng

end CoordinateFree
