/-
Functoriality of the maps of decorated cobordisms.
-/
import Canon.Lemmas.CGP.StateMapExists

/-!
# The maps of decorated cobordisms compose

Let `M` from `S` to `T` and `N` from `T` to `U` be decorated cobordisms between decorated
surfaces of any genus.  The map of a gluing of `M` and `N` is the map of `M` followed by that of
`N`, as gluing is associative, the weights with their Maslov indices included.

## Main results

* `CGP.existsUnique_isStateMap`: every decorated cobordism has exactly one map.
* `CGP.IsStateMap.comp_of_isGluing`: functoriality.
* `CGP.existsUnique_isStateMap_comp`: the three maps exist, are unique and compose.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S T U : DecoratedSurface r}

/-- **Every decorated cobordism has exactly one map.** -/
theorem existsUnique_isStateMap (M : DecoratedCobordism S T) :
    ∃! f : StateSpace r S →ₗ[ℂ] StateSpace r T, IsStateMap M f := by
  obtain ⟨f, hf⟩ := exists_isStateMap M
  refine ⟨f, hf, fun g hg => Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W =>
    LinearMap.ext_ring ?_)⟩
  have := W.1.2
  obtain ⟨X, hX⟩ := W.2.exists_isGluing M
  exact (hg _ W.2 X hX).trans (hf _ W.2 X hX).symm

/-- **Functoriality.**  The map of a composite is the composite of the maps. -/
theorem IsStateMap.comp_of_isGluing {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {K : DecoratedCobordism S U}
    {f : StateSpace r S →ₗ[ℂ] StateSpace r T} {g : StateSpace r T →ₗ[ℂ] StateSpace r U}
    {h : StateSpace r S →ₗ[ℂ] StateSpace r U} (hK : M.IsGluing N K) (hf : IsStateMap M f)
    (hg : IsStateMap N g) (hh : IsStateMap K h) : h = g ∘ₗ f := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W ↦ LinearMap.ext_ring ?_)
  have := W.1.2
  obtain ⟨X, hX⟩ := W.2.exists_isGluing M
  obtain ⟨Z, hZ⟩ := X.exists_isGluing N
  exact (hh _ W.2 Z (hX.assoc hK hZ)).trans
    ((hg _ X Z hZ).symm.trans (congrArg g (hf _ W.2 X hX)).symm)

/-- **Composable decorated cobordisms have composable maps.**  Two decorated cobordisms and a
gluing of them have maps, one each, and the map of the gluing is the composite of the other
two. -/
theorem existsUnique_isStateMap_comp (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U) :
    ∃ (K : DecoratedCobordism S U) (f : StateSpace r S →ₗ[ℂ] StateSpace r T)
      (g : StateSpace r T →ₗ[ℂ] StateSpace r U), M.IsGluing N K ∧ IsStateMap M f ∧
        IsStateMap N g ∧ IsStateMap K (g ∘ₗ f) ∧ ∀ h, IsStateMap K h → h = g ∘ₗ f := by
  obtain ⟨K, hK⟩ := M.exists_isGluing N
  obtain ⟨f, hf⟩ := exists_isStateMap M
  obtain ⟨g, hg⟩ := exists_isStateMap N
  obtain ⟨h, hh⟩ := exists_isStateMap K
  exact ⟨K, f, g, hK, hf, hg, IsStateMap.comp_of_isGluing hK hf hg hh ▸ hh,
    fun h' hh' ↦ IsStateMap.comp_of_isGluing hK hf hg hh'⟩

end CGP

end
