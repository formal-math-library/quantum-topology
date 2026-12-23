import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Maps of concentrated complexes into K-injective ones

Let `i : K ⟶ C` be a map of cochain complexes with `C` K-injective, `K` exact away from degree `j`
and `i` an isomorphism in degree `j` homology. Then the cohomology of `C` in degree `j` is that of
a map to `C` from an object placed in degree `j`.

## Main results

* `HomologicalComplex.homologyMap_eq_of_f_eq`
* `CochainComplex.exists_single_hom_isIso_homologyMap`
-/

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- In one degree a map in homology depends on the map in that degree alone. -/
theorem homologyMap_eq_of_f_eq {f g : K ⟶ L} (i : ι) [K.HasHomology i] [L.HasHomology i]
    (h : f.f i = g.f i) : homologyMap f i = homologyMap g i := by
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, homologyπ_naturality]
  congr 1
  rw [← cancel_mono (L.iCycles i), cyclesMap_i, cyclesMap_i, h]

end HomologicalComplex

namespace CochainComplex

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] {K C : CochainComplex A ℤ}

/-- The cohomology of a K-injective complex in a degree in which it receives a complex
concentrated there is reached from a single object. -/
theorem exists_single_hom_isIso_homologyMap [C.IsKInjective] (i : K ⟶ C) (j : ℤ)
    (hK : ∀ q, q ≠ j → K.ExactAt q) [IsIso (HomologicalComplex.homologyMap i j)]
    {B : A} (e : B ≅ C.homology j) :
    ∃ g : (HomologicalComplex.single A (ComplexShape.up ℤ) j).obj B ⟶ C,
      IsIso (HomologicalComplex.homologyMap g j) := by
  let _ := HasDerivedCategory.standard A
  have : (DerivedCategory.Q.obj K).IsGE j :=
    (DerivedCategory.isGE_Q_obj_iff K j).2 ((K.isGE_iff j).2 fun q hq => hK q (ne_of_lt hq))
  have : (DerivedCategory.Q.obj K).IsLE j :=
    (DerivedCategory.isLE_Q_obj_iff K j).2 ((K.isLE_iff j).2 fun q hq => hK q (ne_of_gt hq))
  obtain ⟨A₀, ⟨eA⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj K) j
  let eK : DerivedCategory.Q.obj ((HomologicalComplex.single A (ComplexShape.up ℤ) j).obj A₀) ≅
      DerivedCategory.Q.obj K :=
    ((DerivedCategory.singleFunctorIsoCompQ A j).app A₀).symm ≪≫ eA.symm
  obtain ⟨g₀, hg₀⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ C
    (eK.hom ≫ DerivedCategory.Q.map i)
  let H := DerivedCategory.homologyFunctor A j
  let φ := DerivedCategory.homologyFunctorFactors A j
  have hQ : ∀ {P R : CochainComplex A ℤ} (f : P ⟶ R),
      IsIso (H.map (DerivedCategory.Q.map f)) ↔ IsIso (HomologicalComplex.homologyMap f j) :=
    fun f => NatIso.isIso_map_iff φ f
  have := (hQ i).2 inferInstance
  have h₀ : IsIso (HomologicalComplex.homologyMap g₀ j) := (hQ g₀).1 (by
    rw [show DerivedCategory.Q.map g₀ = _ from hg₀, Functor.map_comp]
    infer_instance)
  let s := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) j A₀).symm ≪≫
    asIso (HomologicalComplex.homologyMap g₀ j)
  refine ⟨(HomologicalComplex.single A (ComplexShape.up ℤ) j).map (e ≪≫ s.symm).hom ≫ g₀, ?_⟩
  rw [HomologicalComplex.homologyMap_comp]
  infer_instance

end CochainComplex

end
