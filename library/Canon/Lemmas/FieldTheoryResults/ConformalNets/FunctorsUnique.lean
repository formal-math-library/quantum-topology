/-
The structure functors of the 3-category of conformal nets are unique.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.UnitFunctors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs

/-!
# The structure functors exist and are unique

For every choice of fusions, vacuum sectors and whiskers there is exactly one functor of each kind.
Its values on objects are the chosen ones, and on morphisms the canonical unitary of standard forms
and Connes fusion leave no choice.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_isVacuumFunctor`: the vertical identity.
* `FieldTheoryResults.ConformalNets.existsUnique_isVerticalFusionFunctor`: vertical composition.
* `FieldTheoryResults.ConformalNets.existsUnique_isLeftWhiskerFunctor`,
  `FieldTheoryResults.ConformalNets.existsUnique_isRightWhiskerFunctor`: the whiskers.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FurtherNotions.ConformalNets (hom_ext_of_map)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Two functors are equal if every morphism has one value under both, up to equalities of the
values of its ends. -/
theorem functor_eq_of_common_value {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (h : ∀ {X Y : C} (f : X ⟶ Y), ∃ (x y : D) (k : x ⟶ y) (a : F.obj X = x) (b : F.obj Y = y)
      (a' : G.obj X = x) (b' : G.obj Y = y), F.map f ≫ eqToHom b = eqToHom a ≫ k ∧
        G.map f ≫ eqToHom b' = eqToHom a' ≫ k) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => ?_) fun X Y f => ?_
  · obtain ⟨_, _, _, a, _, a', _⟩ := h (𝟙 X)
    exact a.trans a'.symm
  · obtain ⟨_, _, k, rfl, rfl, a', b', hF, hG⟩ := h f
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hF
    rw [hF, hG, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Morphisms that agree up to equalities of an object with itself are equal. -/
theorem hom_eq_of_comp_eqToHom {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y} {a : X = X}
    {b : Y = Y} (w : f ≫ eqToHom b = eqToHom a ≫ g) : f = g := by
  simpa using w

variable (O : Operations)

/-- **There is exactly one vertical identity.** -/
theorem existsUnique_isVacuumFunctor : ∃! V : DefectObj ⥤ SectorObj, IsVacuumFunctor O V := by
  refine existsUnique_of_exists_of_unique ⟨_, O.isVacuumFunctor⟩ fun V W hV hW =>
    functor_eq_of_common_value fun {X Y} f => ?_
  obtain ⟨k, a, b, hk, hu, hl, hv⟩ := hV.map_eq (D := X.defect) (D' := Y.defect) f
  obtain ⟨k', a', b', hk', hu', hl', hv'⟩ := hW.map_eq (D := X.defect) (D' := Y.defect) f
  obtain rfl : k = k' := O.vacuumHom_unique hu hl hu' hl' hv hv'
  exact ⟨_, _, k, a, b, a', b', hk, hk'⟩

/-- **There is exactly one vertical composition.** -/
theorem existsUnique_isVerticalFusionFunctor :
    ∃! F : SectorPairs ⥤ SectorObj, IsVerticalFusionFunctor O F := by
  refine existsUnique_of_exists_of_unique ⟨_, O.isVerticalFusionFunctor_vertFunctor⟩
    fun F F' hF hF' => functor_eq_of_common_value fun {X Y} f => ?_
  obtain ⟨⟨A, B, D, E, H⟩, ⟨_, _, _, G, K⟩, e⟩ := X
  obtain ⟨⟨A₁, B₁, D₁, E₁, H₁⟩, ⟨_, _, _, G₁, K₁⟩, e₁⟩ := Y
  cases e
  cases e₁
  have w := hom_eq_of_comp_eqToHom f.w
  obtain ⟨k, a, b, hk, hu, hl, hv⟩ := hF.map_eq f.fst f.snd w
  obtain ⟨k', a', b', hk', hu', hl', hv'⟩ := hF'.map_eq f.fst f.snd w
  obtain rfl : k = k' := hom_ext_of_map (hu.trans hu'.symm) (hl.trans hl'.symm) (hv.unique hv')
  exact ⟨_, _, k, a, b, a', b', hk, hk'⟩

/-- **There is exactly one right whisker.** -/
theorem existsUnique_isRightWhiskerFunctor :
    ∃! F : RightWhiskerPairs ⥤ SectorObj, IsRightWhiskerFunctor O F := by
  refine existsUnique_of_exists_of_unique ⟨_, O.isRightWhiskerFunctor_whiskerRightFunctor⟩
    fun F F' hF hF' => functor_eq_of_common_value fun {X Y} m => ?_
  obtain ⟨⟨A, B, D, D', H⟩, ⟨_, C, E⟩, e⟩ := X
  obtain ⟨⟨A₁, B₁, D₁, D₁', H₁⟩, ⟨_, C₁, E₁⟩, e₁⟩ := Y
  cases e
  cases e₁
  obtain ⟨f, ⟨β, γ, ε⟩, w⟩ := m
  obtain rfl : f.tgt = β := hom_eq_of_comp_eqToHom w
  obtain ⟨k, κ, μ, g, a, b, hk, ⟨hκ, hu⟩, ⟨hμ, hl⟩, hg, hv⟩ := hF.map_eq f γ ε
  obtain ⟨k', κ', μ', g', a', b', hk', ⟨hκ', hu'⟩, ⟨hμ', hl'⟩, hg', hv'⟩ := hF'.map_eq f γ ε
  obtain rfl : κ = κ' := (existsUnique_fusedIso B.isConformal _ _ _ ε).unique hκ hκ'
  obtain rfl : μ = μ' := (existsUnique_fusedIso B.isConformal _ _ _ ε).unique hμ hμ'
  obtain rfl : g = g' := hg.unique hg'
  obtain rfl : k = k' := hom_ext_of_map (hu.trans hu'.symm) (hl.trans hl'.symm) (hv.unique hv')
  exact ⟨_, _, k, a, b, a', b', hk, hk'⟩

/-- **There is exactly one left whisker.** -/
theorem existsUnique_isLeftWhiskerFunctor :
    ∃! F : LeftWhiskerPairs ⥤ SectorObj, IsLeftWhiskerFunctor O F := by
  refine existsUnique_of_exists_of_unique ⟨_, O.isLeftWhiskerFunctor_whiskerLeftFunctor⟩
    fun F F' hF hF' => functor_eq_of_common_value fun {X Y} m => ?_
  obtain ⟨⟨A, B, D⟩, ⟨_, C, E, E', K⟩, e⟩ := X
  obtain ⟨⟨A₁, B₁, D₁⟩, ⟨_, C₁, E₁, E₁', K₁⟩, e₁⟩ := Y
  cases e
  cases e₁
  obtain ⟨⟨α, β, δ⟩, g, w⟩ := m
  obtain rfl : β = g.src := hom_eq_of_comp_eqToHom w
  obtain ⟨k, κ, μ, f, a, b, hk, ⟨hκ, hu⟩, ⟨hμ, hl⟩, hf, hv⟩ := hF.map_eq α g δ
  obtain ⟨k', κ', μ', f', a', b', hk', ⟨hκ', hu'⟩, ⟨hμ', hl'⟩, hf', hv'⟩ := hF'.map_eq α g δ
  obtain rfl : κ = κ' := (existsUnique_fusedIso B.isConformal _ _ δ _).unique hκ hκ'
  obtain rfl : μ = μ' := (existsUnique_fusedIso B.isConformal _ _ δ _).unique hμ hμ'
  obtain rfl : f = f' := hf.unique hf'
  obtain rfl : k = k' := hom_ext_of_map (hu.trans hu'.symm) (hl.trans hl'.symm) (hv.unique hv')
  exact ⟨_, _, k, a, b, a', b', hk, hk'⟩

end FieldTheoryResults.ConformalNets
