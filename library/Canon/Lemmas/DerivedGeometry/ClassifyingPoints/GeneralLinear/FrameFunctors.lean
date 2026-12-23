import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameMaps
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom
import Canon.Lemmas.InfinityCat.CoherentUniversalMorphisms
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Free modules of finite rank between semifree algebras and the family of modules

The mapping objects of free modules of rank `ι` are Kan complexes, free modules give a simplicial
functor out of semifree algebras, and every free module has a universal morphism to it: the
matrix of variables over the algebra with `ι × ι` variables in degree zero adjoined.

## Main definitions and results

* `DerivedGeometry.Frame.functor k ι`, `DerivedGeometry.Frame.inclusion k ι`.
* `DerivedGeometry.Frame.polynomialObj ι R`, `DerivedGeometry.Frame.entryCycle`.
* `DerivedGeometry.Frame.exists_isUniversalHom`: the universal morphisms.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat
open CoherentNerve (sComp constSimplex)

noncomputable section

namespace DerivedGeometry.Frame

variable {k : Type u} [CommRing k] {ι : Type u}

section Kan

variable (R S : {R : CommDGAlgCat.{u} k // IsSemifree R})

variable (ι) in
/-- The simplices of maps of tuples that keep the position. -/
def keepPosition : (tupleMaps (frameTuple ι R) (frameTuple ι S) : SSet.{u}).Subcomplex where
  obj _ := {F | ∀ n θ, (F.1.app n θ).indexHom = 𝟙 _}
  map _ _ hF := fun n _ => hF n _

/-- Keeping the position depends only on a vertex. -/
theorem isComponentwise_keepPosition :
    (keepPosition ι R S).IsComponentwise := fun d F θ hF n φ => by
  have h₁ := indexHom_restrict k F.1 (𝟙 d) φ
  have h₂ := indexHom_restrict k F.1 (𝟙 d) θ
  rw [Category.id_comp] at h₁ h₂
  refine h₁.trans (h₂.symm.trans ?_)
  refine Eq.trans ?_ (hF (op ⦋0⦌) (𝟙 _))
  exact congrArg (fun φ => (F.1.app (op ⦋0⦌) φ).indexHom) (Category.comp_id θ).symm

/-- The simplices of maps of free modules are those of maps of tuples keeping the position. -/
def toKeepPosition : (frameMaps ι R S : SSet.{u}) ⟶ (keepPosition ι R S : SSet.{u}) where
  app _ := ↾fun F => ⟨⟨F.1, F.2.1⟩, F.2.2⟩
  naturality _ _ _ := rfl

variable [Algebra ℚ k]

instance kanComplex_sHom (X Y : (frameModules k ι).Obj) : SSet.KanComplex (sHom X Y) := by
  have hK : SSet.KanComplex (tupleMaps (frameTuple ι X) (frameTuple ι Y) : SSet.{u}) :=
    kanComplex_moduleTuples_hom k (frameTuple ι X) (frameTuple ι Y)
  have := (isComponentwise_keepPosition (ι := ι) X Y).kanComplex
  have hi : IsIso (toKeepPosition (ι := ι) X Y) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
      fun F => ⟨⟨F.1.1, F.1.2, F.2⟩, rfl⟩⟩
  exact @CoherentNerve.AdjoinBottom.kanComplex_of_isIso _ _ (toKeepPosition (ι := ι) X Y) hi _

end Kan

variable (k ι) in
/-- The simplicial functor that sends an algebra to its free module of rank `ι`. -/
def functor : EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (frameModules k ι).Obj where
  obj R := R
  map R S :=
    { app := fun d => ↾fun F =>
        ⟨(((freeFunctor (fun _ : ι => (0 : ℤ))).map R S).app d F).1,
          (((freeFunctor (fun _ : ι => (0 : ℤ))).map R S).app d F).2, fun _ _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    refine tupleSimplex_ext rfl ?_
    exact freeLevel_id (fun _ : ι => (0 : ℤ)) _
  map_comp R S T := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    refine tupleSimplex_ext (Eq.refl ((eComp SSet R S T).app d x).1) ?_
    exact freeLevel_comp (fun _ : ι => (0 : ℤ)) _ _

variable (k ι) in
/-- The free modules among all tuples of modules. -/
def inclusion : EnrichedFunctor SSet.{u} (frameModules k ι).Obj (moduleTuples k).Obj where
  obj R := frameTuple ι R
  map _ _ := SSet.Subcomplex.homOfLE (fun _ _ hF => hF.1)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The free modules in the family of modules are the section of free modules. -/
theorem functor_comp_inclusion :
    CoherentNerve.mapOfEnriched (functor k ι) ≫ CoherentNerve.mapOfEnriched (inclusion k ι) =
      freeSection (fun _ : ι => (0 : ℤ)) :=
  rfl

/-- The algebra part of a simplex of maps of free modules, as a map out of the algebra. -/
def algebraMapPart {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {d : SimplexCategoryᵒᵖ}
    (F : (frameMaps ι R S : SSet.{u}).obj d) : R.1 ⟶ (tensorForms S.1).obj d :=
  mapsUnderFormsEquiv R.1 S.1 d ⟨(algebraPart (frameTuple ι R) (frameTuple ι S)).app d F.1, F.2.1⟩

/-- A simplex is known from its map out of the algebra and its matrix. -/
theorem ext_algebraMapPart {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {d : SimplexCategoryᵒᵖ} {F F' : (frameMaps ι R S : SSet.{u}).obj d}
    (hA : algebraMapPart F = algebraMapPart F') (hM : simplexMatrix F = simplexMatrix F') :
    F = F' :=
  simplex_ext (congrArg Subtype.val ((mapsUnderFormsEquiv R.1 S.1 d).injective hA)) hM

section Universal

variable [Algebra ℚ k] [Fintype ι] [DecidableEq ι] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

variable (ι) in
/-- The cells of `ι × ι` variables of degree zero. -/
@[reducible] def polynomialCells : CellExtension R.1 :=
  CellExtension.ofCycles R.1 (fun _ : ι × ι => 0) (fun _ => 0) (fun _ => zero_mem _)
    (fun _ => map_zero R.1.obj.d)

variable (ι) in
/-- The algebra with `ι × ι` variables of degree zero adjoined. -/
abbrev polynomialObj : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨(polynomialCells ι R).total, (polynomialCells ι R).isSemifree_total R.2⟩

/-- The variable at an entry, as a cycle. -/
def entryCycle (i j : ι) : (polynomialObj ι R).1.zeroCycles :=
  ⟨(polynomialCells ι R).gen (i, j), (polynomialCells ι R).gen_mem (i, j),
    (CellExtension.ofCycles_d_gen _ _ _ _ (i, j)).trans
      (map_zero (polynomialCells ι R).incl.hom.toAlgHom)⟩

/-- The variables as constants at one level of forms. -/
def entryLevel (d : SimplexCategoryᵒᵖ) : Matrix ι ι (levelCycles (polynomialObj ι R) d) :=
  fun i j => CommDGAlgCat.zeroCyclesMap (constants (polynomialObj ι R).1 d) (entryCycle R i j)

variable {R}

omit [Fintype ι] [DecidableEq ι] in
/-- The algebra part of the composite of the universal morphism with a free module of a simplex of
maps. -/
theorem algebraMapPart_sComp_functor
    (η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj (polynomialObj ι R))
    (d : SimplexCategoryᵒᵖ) (hA : algebraMapPart (constSimplex η d) =
      (polynomialCells ι R).incl ≫ constants (polynomialObj ι R).1 d)
    {Z : (semifreeAlgebras k).Obj}
    (g : (sHom (show (semifreeAlgebras k).Obj from polynomialObj ι R) Z).obj d) :
    algebraMapPart (sComp (constSimplex η d) (((functor k ι).map _ Z).app d g)) =
      (polynomialCells ι R).incl ≫ mapsUnderFormsEquiv (polynomialObj ι R).1 Z.1 d g := by
  refine (mapsUnderFormsEquiv_sComp (X := (show (semifreeAlgebras k).Obj from R))
    (Y := polynomialObj ι R) (Z := Z) ⟨(algebraPart (frameTuple ι R)
      (frameTuple ι (polynomialObj ι R))).app _ (constSimplex η d).1,
        (constSimplex η d).2.1⟩ g).trans ?_
  exact (congrArg (· ≫ g.1.app d (𝟙 d)) hA).trans (Category.assoc _ _ _)

/-- The matrix of that composite: the values at the variables. -/
theorem simplexMatrix_sComp_functor
    (η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj (polynomialObj ι R))
    (d : SimplexCategoryᵒᵖ) (hM : simplexMatrix (constSimplex η d) = entryLevel R d)
    {Z : (semifreeAlgebras k).Obj}
    (g : (sHom (show (semifreeAlgebras k).Obj from polynomialObj ι R) Z).obj d) (i j : ι) :
    (simplexMatrix (sComp (constSimplex η d) (((functor k ι).map _ Z).app d g)) i j).1 =
      (mapsUnderFormsEquiv (polynomialObj ι R).1 Z.1 d g).hom.toAlgHom (entryCycle R i j).1 := by
  have h₁ : simplexMatrix (((functor k ι).map _ Z).app d g) = 1 :=
    matrix_freeLevel (R := polynomialObj ι R) (S := Z) (g.1.app d (𝟙 d))
  rw [simplexMatrix_sComp (constSimplex η d) (((functor k ι).map _ Z).app d g)
    (sComp (constSimplex η d) (((functor k ι).map _ Z).app d g)) rfl, h₁, one_mul, hM]
  rfl

variable (R)

/-- **Universal morphisms to free modules.**  The matrix of variables is universal. -/
theorem exists_isUniversalHom :
    ∃ η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj (polynomialObj ι R),
      (∀ d, simplexMatrix (constSimplex η d) = entryLevel R d) ∧
      (∀ d, algebraMapPart (constSimplex η d) =
        (polynomialCells ι R).incl ≫ constants (polynomialObj ι R).1 d) ∧
      CoherentNerve.IsUniversalHom (functor k ι) η := by
  let E := polynomialCells ι R
  let P := polynomialObj ι R
  obtain ⟨F₀, hA₀, hM₀⟩ := exists_simplex (ι := ι) (R := R) (S := P) (d := op ⦋0⦌)
    ((mapsUnderFormsEquiv R.1 P.1 (op ⦋0⦌)).symm (E.incl ≫ constants P.1 (op ⦋0⦌)))
    (entryLevel R (op ⦋0⦌))
  let η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj P :=
    (homEquiv' _ _).symm F₀
  have hη : ∀ d, constSimplex η d =
      (frameMaps ι R P : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op F₀ := fun d =>
    congrArg ((frameMaps ι R P : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op)
      ((homEquiv' (show (frameModules k ι).Obj from R) ((functor k ι).obj P)).apply_symm_apply F₀)
  have hc : ∀ d : SimplexCategoryᵒᵖ, constants P.1 (op ⦋0⦌) ≫
      (tensorForms P.1).map (d.unop.const ⦋0⦌ 0).op = constants P.1 d := fun d =>
    (constIncl P.1).naturality (d.unop.const ⦋0⦌ 0).op |>.symm.trans (Category.id_comp _)
  have hM : ∀ d, simplexMatrix (constSimplex η d) = entryLevel R d := fun d => by
    refine (congrArg simplexMatrix (hη d)).trans ((simplexMatrix_map F₀ _).trans ?_)
    rw [hM₀]
    refine Matrix.ext fun i j => ?_
    exact congrArg (fun f => CommDGAlgCat.zeroCyclesMap f (entryCycle R i j)) (hc d)
  have hA : ∀ d, algebraMapPart (constSimplex η d) = E.incl ≫ constants P.1 d := fun d => by
    have h₀ : algebraMapPart F₀ = E.incl ≫ constants P.1 (op ⦋0⦌) :=
      (congrArg (mapsUnderFormsEquiv R.1 P.1 (op ⦋0⦌)) (Subtype.ext hA₀)).trans
        (Equiv.apply_symm_apply _ _)
    rw [hη]
    refine (mapsUnderFormsEquiv_map (R := R.1) (S := P.1) _
      ⟨(algebraPart (frameTuple ι R) (frameTuple ι P)).app _ F₀.1, F₀.2.1⟩).trans ?_
    exact (congrArg (· ≫ _) h₀).trans ((Category.assoc _ _ _).trans (congrArg (E.incl ≫ ·) (hc d)))
  refine ⟨η, hM, hA, fun Z d => ?_⟩
  let comp := fun g : (sHom (show (semifreeAlgebras k).Obj from P) Z).obj d =>
    sComp (constSimplex η d) (((functor k ι).map P Z).app d g)
  have hAcomp : ∀ g : (sHom (show (semifreeAlgebras k).Obj from P) Z).obj d,
      algebraMapPart (comp g) = E.incl ≫ mapsUnderFormsEquiv P.1 Z.1 d g :=
    algebraMapPart_sComp_functor η d (hA d)
  have hMcomp : ∀ (g : (sHom (show (semifreeAlgebras k).Obj from P) Z).obj d) (i j : ι),
      (simplexMatrix (comp g) i j).1 =
        (mapsUnderFormsEquiv P.1 Z.1 d g).hom.toAlgHom (entryCycle R i j).1 :=
    simplexMatrix_sComp_functor η d (hM d)
  refine ⟨fun g g' e => ?_, fun b => ?_⟩
  · refine (mapsUnderFormsEquiv P.1 Z.1 d).injective ?_
    refine CellExtension.hom_ext (E := E) ?_ fun ij => ?_
    · exact (hAcomp g).symm.trans ((congrArg algebraMapPart e).trans (hAcomp g'))
    · obtain ⟨i, j⟩ := ij
      exact (hMcomp g i j).symm.trans
        ((congrArg (fun F => (simplexMatrix F i j).1) e).trans (hMcomp g' i j))
  · let f : P.1 ⟶ (tensorForms Z.1).obj d :=
      CellExtension.liftCycles (ι := ι × ι) (fun _ => 0) (fun _ => 0) (fun _ => zero_mem _)
        (fun _ => map_zero R.1.obj.d) (algebraMapPart b)
        (y := fun ij => (simplexMatrix b ij.1 ij.2).1) (fun ij => (simplexMatrix b ij.1 ij.2).2.1)
        fun ij => (simplexMatrix b ij.1 ij.2).2.2.trans (map_zero _).symm
    have hf₁ : E.incl ≫ f = algebraMapPart b :=
      ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
        (CellExtension.extend_coeff (E := E) (algebraMapPart b)
          fun ij => (simplexMatrix b ij.1 ij.2).2.1)))
    have hf₂ : ∀ i j, f.hom.toAlgHom (E.gen (i, j)) = (simplexMatrix b i j).1 := fun i j =>
      CellExtension.extend_gen (E := E) (algebraMapPart b)
        (fun ij => (simplexMatrix b ij.1 ij.2).2.1) (i, j)
    refine ⟨(mapsUnderFormsEquiv P.1 Z.1 d).symm f, ext_algebraMapPart ?_ (Matrix.ext fun i j =>
      Subtype.ext ?_)⟩
    · exact (hAcomp _).trans ((congrArg (E.incl ≫ ·) (Equiv.apply_symm_apply _ _)).trans hf₁)
    · exact (hMcomp _ i j).trans ((congrArg (fun φ : P.1 ⟶ _ => φ.hom.toAlgHom _)
        (Equiv.apply_symm_apply _ _)).trans (hf₂ i j))

end Universal

end DerivedGeometry.Frame

end
