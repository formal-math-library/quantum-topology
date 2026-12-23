import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.Algebra.Homology.DoubleConeResolution
import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.MappingCone

/-!
# The long exact sequence of de Rham cohomology

The hypercohomology of a map of sheaves `E ⟶ M`, placed in degrees zero and one, lies in a long
exact sequence between the cohomology of `M` and that of `E`.  For an associated bundle with
connection this is the long exact sequence of the covariant derivative.

## Main definitions

* `LocalSystemCohomology.sheafCohomology`: the cohomology of a sheaf.

## Main results

* `LocalSystemCohomology.exists_exact_hypercohomology_double`.
* `LocalSystemCohomology.exists_exact_deRhamCohomology`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands

universe u

namespace LocalSystemCohomology

variable {R : Type u} [CommRing R] {T : TopCat.{u}}

/-- A sheaf as a complex in degree zero. -/
def singlePlus : TopCat.Sheaf (ModuleCat.{u} R) T ⥤
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) T) :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor _ 0) fun _ => ⟨0, inferInstance⟩

variable (R T) in
/-- The cohomology of a sheaf: the hypercohomology of the complex that it forms in degree zero. -/
def sheafCohomology (n : ℤ) : TopCat.Sheaf (ModuleCat.{u} R) T ⥤ ModuleCat.{u} R :=
  singlePlus ⋙ hypercohomology R T n

/-- Hypercohomology of a complex shifted once to the right. -/
theorem nonempty_hypercohomology_shift_iso
    {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) T)}
    (e : L.obj ≅ K.obj⟦(-1 : ℤ)⟧) {n m : ℤ} (h : n + 1 = m) :
    Nonempty ((hypercohomology R T m).obj L ≅ (hypercohomology R T n).obj K) := by
  obtain ⟨I, a, ha, hI, -⟩ := Functor.exists_quasiIso_to_injectives K
  obtain ⟨p, hp⟩ := I.property
  let L' : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) T) :=
    ⟨I.obj⟦(-1 : ℤ)⟧, p + 1, CochainComplex.isStrictlyGE_shift _ p _ _ (by omega)⟩
  let c := (shiftFunctor (CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) T) ℤ) (-1 : ℤ)).map a.hom
  have hc : QuasiIso c := (CochainComplex.quasiIso_shift_iff _ _).2 ha
  let b : L ⟶ L' := ObjectProperty.homMk (e.hom ≫ c)
  have hb : QuasiIso b.hom := inferInstanceAs (QuasiIso (e.hom ≫ c))
  have := isIso_hypercohomology_map_of_quasiIso (k := R) m b hb
  have := isIso_hypercohomology_map_of_quasiIso (k := R) n a ha
  have hP := isAcyclicClass_isFlasque (k := R) (X := T)
  obtain ⟨i⟩ := nonempty_hypercohomologyIso_of_isAcyclicClass hP I
    (fun j => have := hI j; hP.of_injective _) n
  obtain ⟨i'⟩ := nonempty_hypercohomologyIso_of_isAcyclicClass hP L'
    (fun j => have := hI (j + -1); hP.of_injective (I.obj.X (j + -1))) m
  exact ⟨asIso ((hypercohomology R T m).map b) ≪≫ i' ≪≫
    (HomologicalComplex.homologyFunctor _ _ m).mapIso
      (((globalSections R T).mapCochainComplexShiftIso (-1)).app I.obj) ≪≫
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-1 : ℤ) m n
      (by omega)).app _ ≪≫ i.symm ≪≫ (asIso ((hypercohomology R T n).map a)).symm⟩

/-- An exact sequence stays exact when its middle term is replaced by an isomorphic one. -/
theorem exists_exact_of_iso {A B C C' X Y : ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ C} {d : C ⟶ X}
    {k : X ⟶ Y} (i : C' ≅ C) (h₁ : Function.Exact f g) (h₂ : Function.Exact g d)
    (h₃ : Function.Exact d k) :
    ∃ (α : B ⟶ C') (β : C' ⟶ X),
      Function.Exact f α ∧ Function.Exact α β ∧ Function.Exact β k := by
  refine ⟨g ≫ i.inv, i.hom ≫ d, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (map_eq_zero_iff i.inv.hom i.symm.toLinearEquiv.injective).trans (h₁ y)
  · refine (h₂ (i.hom y)).trans ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, ?_⟩⟩
    · exact (congrArg i.inv hx).trans (i.toLinearEquiv.symm_apply_apply y)
    · exact (i.toLinearEquiv.apply_symm_apply _).symm.trans (congrArg i.hom hx)
  · refine (h₃ y).trans ⟨fun ⟨x, hx⟩ => ⟨i.inv x, ?_⟩, fun ⟨x, hx⟩ => ⟨i.hom x, hx⟩⟩
    exact (congrArg d (i.toLinearEquiv.apply_symm_apply x)).trans hx

/-- **The long exact sequence.**  The hypercohomology of a complex `E ⟶ M` in degrees zero and one
lies between the cohomology of `M` and that of `E`. -/
theorem exists_exact_hypercohomology_double {E M : TopCat.Sheaf (ModuleCat.{u} R) T} (D : E ⟶ M)
    (hD : CochainComplex.plus _
      (HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl)))
    {n m : ℤ} (h : n + 1 = m) :
    ∃ (α : (sheafCohomology R T n).obj M ⟶ (hypercohomology R T m).obj ⟨_, hD⟩)
      (β : (hypercohomology R T m).obj ⟨_, hD⟩ ⟶ (sheafCohomology R T m).obj E),
      Function.Exact ((sheafCohomology R T n).map D) α ∧ Function.Exact α β ∧
        Function.Exact β ((sheafCohomology R T m).map D) := by
  obtain ⟨δ, w₁, w₂, w₃, h₁, h₂, h₃⟩ :=
    exists_exact_hypercohomology_mappingCone (singlePlus.map D) n m h
  obtain ⟨e⟩ := ShortComplex.exists_iso_double_shiftSingleCone D
  obtain ⟨i⟩ := nonempty_hypercohomology_shift_iso (R := R) (T := T) (L := ⟨_, hD⟩)
    (K := Functor.plusCone (singlePlus.map D)) e h
  exact exists_exact_of_iso i ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₁)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₃)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H)

/-- **The long exact sequence of de Rham cohomology.** -/
theorem exists_exact_deRhamCohomology (n : ℤ) :
    let D (i : ℤ) := (sheafCohomology A.toBunPoint.algebra A.space i).map (A.covariantDerivative V)
    ∃ (α : _ ⟶ A.deRhamCohomology V (n + 1)) (β : A.deRhamCohomology V (n + 1) ⟶ _),
      Function.Exact (D n) α ∧ Function.Exact α β ∧ Function.Exact β (D (n + 1)) :=
  exists_exact_hypercohomology_double (A.covariantDerivative V) (A.deRhamComplex V).property rfl

end LocalSystemCohomology
