import Canon.CategoryTheory.Skeletal.ConventionsSanity
import Canon.CategoryTheory.Skeletal.Conventions.Sanity

example := @CommRingCat.ModulePair.exists_hom_int_rat
example := @CommRingCat.ModulePair.isEmpty_hom_rat_int
noncomputable example := @CommRingCat.ModulePair.isTerminalZero

example := @CategoryTheory.MorphismProperty.isOrthogonalFactorizationSystem_isomorphisms_top
example := @CategoryTheory.MorphismProperty.IsOrthogonalFactorizationSystem.of_comp_left
example :=
  @CategoryTheory.MorphismProperty.not_isOrthogonalFactorizationSystem_isomorphisms_isomorphisms

example := @FintypeCat.isEmpty_of_boundedCard_zero
example := @FintypeCat.cardLE_fin

example := @ModuleCat.Complexes.not_quasiIso_zero_intAtZero
example := @ModuleCat.Complexes.exists_quasiIso_not_isIso

example := @FintypeCat.isEmpty_inj_hom_two_one
example := @FintypeCat.bijective_of_inj_endo
noncomputable example := @FintypeCat.isInitialEmpty
