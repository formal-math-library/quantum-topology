import Canon.Lemmas.Algebra.Homology.DoubleConeResolution
import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque

/-!
# Top hypercohomology of a two-term complex

If the two terms of a complex `E ⟶ E'` in degrees `0` and `1` have flasque resolutions with one
step, compatible with the map, then its second hypercohomology is the cokernel of the two maps
into the global sections of the last sheaf. For a connection on a curve, resolved by generic
values and principal parts, this is the cokernel of the connection on first cohomology.

## Main results

* `ClassicalLanglands.nonempty_hypercohomology_double_equiv_of_isAcyclicClass`.
* `ClassicalLanglands.nonempty_hypercohomology_double_equiv`.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : TopCat.{u}}
  {S T : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)}

/-- A two-term complex, as a bounded below complex. -/
abbrev doublePlus (φ : S ⟶ T) : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  ⟨double φ.τ₁ ShortComplex.twoTerm_rel, 0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => isZero_double_X _ _ i (by omega) (by omega)⟩

/-- **The top hypercohomology of a two-term complex with resolutions in a class adapted to
global sections.** -/
theorem nonempty_hypercohomology_double_equiv_of_isAcyclicClass
    {P : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (hP : (globalSections k X).IsAcyclicClass P) (φ : S ⟶ T) (hS : S.ShortExact)
    (hT : T.ShortExact) (hS₂ : P S.X₂) (hS₃ : P S.X₃) (hT₂ : P T.X₂) (hT₃ : P T.X₃) :
    Nonempty (((hypercohomology k X 2).obj (doublePlus φ) : Type u) ≃ₗ[k]
      ((globalSections k X).obj T.X₃) ⧸
        (LinearMap.range ((globalSections k X).map T.g).hom ⊔
          LinearMap.range ((globalSections k X).map φ.τ₃).hom)) := by
  obtain ⟨a, ha⟩ := ShortComplex.exists_quasiIso_double_shiftCone φ hS hT
  let Tot : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
    ⟨(CochainComplex.mappingCone (ShortComplex.twoTermMap φ))⟦(-1 : ℤ)⟧, -1, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i (hi : i < -1)
      exact (CochainComplex.mappingCone.isZero_X_iff (ShortComplex.twoTermMap φ) (i + -1)).2
        ⟨isZero_double_X _ _ _ (show i + -1 + 1 ≠ 0 by omega) (show i + -1 + 1 ≠ 1 by omega),
          isZero_double_X _ _ _ (show i + -1 ≠ 0 by omega) (show i + -1 ≠ 1 by omega)⟩⟩
  have := isIso_hypercohomology_map_of_quasiIso (k := k) 2
    (ObjectProperty.homMk a : doublePlus φ ⟶ Tot) ha
  have hterm : ∀ (U : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)), P U.X₂ → P U.X₃ →
      ∀ i, P (U.twoTermComplex.X i) := fun U h₂ h₃ i => by
    by_cases h0 : i = 0
    · subst h0
      exact hP.of_iso U.twoTermXIso₀.symm h₂
    by_cases h1 : i = 1
    · subst h1
      exact hP.of_iso U.twoTermXIso₁.symm h₃
    exact hP.of_isZero (isZero_double_X _ _ i h0 h1)
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_isAcyclicClass hP Tot (fun i => hP.of_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (ShortComplex.twoTermMap φ) (i + -1)
      (i + -1 + 1) rfl).symm (hP.biprod (hterm S hS₂ hS₃ _) (hterm T hT₂ hT₃ _))) 2
  obtain ⟨e'⟩ := (globalSections k X).exists_cone_twoTermMap_equiv φ
  let G := globalSections k X
  let j : (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Tot.obj).homology 2) ≅
      (CochainComplex.mappingCone ((G.mapHomologicalComplex _).map
        (ShortComplex.twoTermMap φ))).homology 1 :=
    (HomologicalComplex.homologyFunctor _ _ 2).mapIso
      ((G.mapCochainComplexShiftIso (-1)).app _) ≪≫
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-1 : ℤ) 2 1
      (by omega)).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ 1).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ G)
  exact ⟨(asIso ((hypercohomology k X 2).map
    (ObjectProperty.homMk a : doublePlus φ ⟶ Tot)) ≪≫ e ≪≫ j).toLinearEquiv.trans e'⟩

/-- **The top hypercohomology of a two-term complex with flasque resolutions.** -/
theorem nonempty_hypercohomology_double_equiv (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hS₂ : TopCat.Sheaf.IsFlasque S.X₂) (hS₃ : TopCat.Sheaf.IsFlasque S.X₃)
    (hT₂ : TopCat.Sheaf.IsFlasque T.X₂) (hT₃ : TopCat.Sheaf.IsFlasque T.X₃) :
    Nonempty (((hypercohomology k X 2).obj (doublePlus φ) : Type u) ≃ₗ[k]
      ((globalSections k X).obj T.X₃) ⧸
        (LinearMap.range ((globalSections k X).map T.g).hom ⊔
          LinearMap.range ((globalSections k X).map φ.τ₃).hom)) :=
  nonempty_hypercohomology_double_equiv_of_isAcyclicClass isAcyclicClass_isFlasque φ hS hT
    hS₂ hS₃ hT₂ hT₃

end ClassicalLanglands

end
