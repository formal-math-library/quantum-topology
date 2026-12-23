import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Associative
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Inclusions

/-!
# The tower of operads of little cubes

The ∞-operads of little `k`-cubes, for all `k`, with the products by an interval and the trivial
fibration from little intervals to linear orders, form a tower.

## Main definitions

* `ComplementaryLemmas.LittleCubesTower.tower`: the tower of little cubes.
-/

universe u

open CategoryTheory SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

/-- The identity of a simplicial set is a categorical equivalence. -/
theorem isCategoricalEquivalence_id (X : SSet.{u}) : SSet.IsCategoricalEquivalence (𝟙 X) := by
  intro A
  rw [show A.hoEHomMap (𝟙 X) = 𝟭 _ by
    simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]]
  infer_instance

/-- **The tower of little cubes**: its levels are the ∞-operads of little `k`-cubes. -/
def tower : SSet.LittleCubesTower.{u} where
  operad := LittleCubesOperad.lift
  proj := proj
  isInfinityOperad := isInfinityOperad_proj
  colour k := vertex k 1
  colour_over k := proj_vertex k 1
  colour_unique k x hx := by
    obtain ⟨n, rfl⟩ := exists_eq_vertex x
    obtain rfl : n = 1 := finStarVertex_injective ((proj_vertex k n).symm.trans hx)
    rfl
  operad_zero_arity := card_le_one
  incl := incl
  incl_proj := incl_comp_proj
  incl_inert h e he := by
    rw [isInertOver_proj_iff] at he ⊢
    exact (congrArg (fun f => FinPointed.inert (f.app _ e).down.hom) (incl_comp_proj h)).mpr he
  incl_refl k := inclFunctor.map_id k
  incl_trans h₁ h₂ := (inclFunctor.map_comp (homOfLE h₁) (homOfLE h₂)).symm
  toCubes k := 𝟙 _
  toCubes_proj _ _ _ _ f he := (congrArg _ he).trans (proj_edge f)
  isCategoricalEquivalence_toCubes k := isCategoricalEquivalence_id _
  incl_toCubes k := (Category.comp_id _).trans ((incl_le_succ k).trans (Category.id_comp _).symm)
  toAss := toAss
  toAss_proj := toAss_comp_assProj
  toAss_trivialFibration := trivialFibrations_toAss
  toAss_order _ _ _ _ he := toAss_order he
  assSection := trivialFibrationSection trivialFibrations_toAss
  assSection_toAss := trivialFibrationSection_comp _
  assSection_proj := trivialFibrationSection_comp_proj
  assSection_inert e he := by
    rw [isInertOver_proj_iff]
    exact (congrArg (fun f => FinPointed.inert (f.app _ e).down.hom)
      trivialFibrationSection_comp_proj).mpr he.1

end ComplementaryLemmas.LittleCubesTower

end
