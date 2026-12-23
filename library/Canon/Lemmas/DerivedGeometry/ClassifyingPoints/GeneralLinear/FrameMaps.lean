import Canon.DerivedGeometry.DG.Comparison
import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.DG.TupleHom
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitMaps
import Mathlib.Data.Matrix.Mul

/-!
# Maps between free modules of finite rank as matrices

The free modules of rank `ι` in degree zero over semifree algebras, with the maps that keep the
position, form a simplicial category.  A simplex of maps is known from its algebra part and from
the matrix of the cycles that it gives on the generators, every pair of these occurs, and a
composite has as matrix the product of the second matrix with the image of the first.

## Main definitions and results

* `DerivedGeometry.frameModules k ι`: the simplicial category.
* `DerivedGeometry.Frame.matrix`: the matrix of a map of levels, with `matrix_comp`.
* `DerivedGeometry.Frame.simplexMatrix`: the matrix of a simplex of maps, with
  `simplex_ext` and `exists_simplex`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (ι : Type u)

variable {k} in
/-- The free module of rank `ι` in degree zero over a semifree algebra, as a tuple. -/
abbrev frameTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeTuple k :=
  freeSectionTuple (fun _ : ι => (0 : ℤ)) R

variable {k} in
/-- The simplices of maps of free modules that keep the position. -/
def frameMaps (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (sHom (frameTuple ι R).forms (frameTuple ι S).forms).Subcomplex where
  obj d := {F | F ∈ (tupleMaps (frameTuple ι R) (frameTuple ι S)).obj d ∧
    ∀ n θ, (F.app n θ).indexHom = 𝟙 _}
  map f F hF := ⟨(tupleMaps _ _).map f hF.1, fun n _ => hF.2 n _⟩

/-- The simplicial category of free modules of rank `ι` over semifree algebras. -/
def frameModules : SimplicialSubcategory (SimplicialObject (ModuleTuple.{u} k))
    {R : CommDGAlgCat.{u} k // IsSemifree R} where
  obj R := (frameTuple ι R).forms
  hom R S := frameMaps ι R S
  id_mem R := ⟨(moduleTuples k).id_mem (frameTuple ι R), fun _ _ => rfl⟩
  comp_mem {R S T d a b} ha hb :=
    ⟨(moduleTuples k).comp_mem (x := frameTuple ι R) (y := frameTuple ι S) (z := frameTuple ι T)
      ha.1 hb.1, fun n θ => (congrArg₂ (· ≫ ·) (ha.2 n θ) (hb.2 n θ)).trans (Category.id_comp _)⟩

variable {k} in
/-- The cycles of degree zero at a level of forms. -/
abbrev levelCycles (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (d : SimplexCategoryᵒᵖ) :
    Subalgebra k ((tensorForms R.1).obj d).obj.carrier :=
  CommDGAlgCat.zeroCycles ((tensorForms R.1).obj d)

variable {k ι} in
/-- The algebra part of a map of levels, on cycles of degree zero. -/
abbrev cyclesMap {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {d d' : SimplexCategoryᵒᵖ}
    (G : (frameTuple ι R).level d ⟶ (frameTuple ι S).level d') :
    levelCycles R d →ₐ[k] levelCycles S d' :=
  CommDGAlgCat.zeroCyclesMap (A := (tensorForms R.1).obj d) (B := (tensorForms S.1).obj d') G.algHom

namespace Frame

variable {k ι} {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {d d' d'' : SimplexCategoryᵒᵖ}
  (G : (frameTuple ι R).level d ⟶ (frameTuple ι S).level d') (h : G.indexHom = 𝟙 _)

include h in
/-- The position is alone over itself. -/
theorem fibre_eq : fibre G.indexHom (0 : Fin 1) = ({(0 : Fin 1)} : Finset (Fin 1)) :=
  (congrArg (fun α => fibre α (0 : Fin 1)) h).trans (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) (0 : Fin 1))

/-- The image of a generator. -/
def image (j : ι) :
    (((frameTuple ι S).level d').obj (0 : Fin 1)).deg 0 :=
  SemifreeTuple.genValue G (fibre_eq G h) j

/-- The differential of a free module acts on coefficients. -/
theorem level_d_apply (x : ι →₀ ((tensorForms S.1).obj d').obj.carrier) (i : ι) :
    (show ι →₀ ((tensorForms S.1).obj d').obj.carrier from
        (((frameTuple ι S).level d').obj (0 : Fin 1)).d x) i =
      ((tensorForms S.1).obj d').obj.d (x i) :=
  UnitMaps.extendD_apply_of_eq_zero
    (fun _ => Finsupp.mapRange_zero (hf := map_zero _)) x i

/-- A generator has zero differential. -/
theorem d_levelGen (j : ι) :
    (((frameTuple ι R).level d).obj (0 : Fin 1)).d
      ((frameTuple ι R).levelGen d (0 : Fin 1) j).1 = 0 :=
  (((frameTuple ι R).levelModule d (0 : Fin 1)).d_gen j).trans
    (Finsupp.mapRange_zero (hf := map_zero _))

/-- The image of a generator is a cycle. -/
theorem d_image (j : ι) :
    (((frameTuple ι S).level d').obj (0 : Fin 1)).d (image G h j).1 = 0 := by
  refine (ModuleTuple.d_onDegree G (fibre_eq G h) _ _).trans ?_
  refine (congrArg Subtype.val ((congrArg (ModuleTuple.onDegree G (fibre_eq G h) _)
    (Subtype.ext (d_levelGen j) : _ = (0 : (((frameTuple ι R).level d).obj (0 : Fin 1)).deg _))).trans
      (map_zero _))).trans rfl

/-- The matrix of a map of levels that keeps the position: its columns are the images of the
generators. -/
def matrix : Matrix ι ι (levelCycles S d') := fun i j =>
  ⟨(show ι →₀ ((tensorForms S.1).obj d').obj.carrier from (image G h j).1) i,
    (image G h j).2 i,
    (level_d_apply _ i).symm.trans (congrArg
      (fun z : ι →₀ ((tensorForms S.1).obj d').obj.carrier => z i) (d_image G h j))⟩

/-- The entries of the matrix are the coefficients of the images. -/
theorem coe_matrix (i j : ι) :
    (matrix G h i j).1 =
      (show ι →₀ ((tensorForms S.1).obj d').obj.carrier from (image G h j).1) i :=
  rfl

/-- Equal maps have equal matrices. -/
theorem matrix_congr {G' : (frameTuple ι R).level d ⟶ (frameTuple ι S).level d'} (e : G = G')
    (h' : G'.indexHom = 𝟙 _) : matrix G h = matrix G' h' := by
  subst e
  rfl

/-- A map of levels is known from its algebra part and its matrix. -/
theorem hom_ext {G' : (frameTuple ι R).level d ⟶ (frameTuple ι S).level d'}
    (h' : G'.indexHom = 𝟙 _) (hA : G.algHom = G'.algHom) (hM : matrix G h = matrix G' h') :
    G = G' :=
  SemifreeTuple.hom_ext_genValue rfl rfl (fibre_eq G h) (fibre_eq G' h') hA fun j =>
    Subtype.ext (Finsupp.ext fun i => congrArg Subtype.val (congrFun (congrFun hM i) j))

variable [Fintype ι]

/-- A map of levels takes a combination of the generators to the combination of their images. -/
theorem onDegree_apply (u : (((frameTuple ι R).level d).obj (0 : Fin 1)).deg 0) :
    (ModuleTuple.onDegree G (fibre_eq G h) 0 u).1 =
      ∑ j, G.algHom.hom.toAlgHom
          ((show ι →₀ ((tensorForms R.1).obj d).obj.carrier from u.1) j) •
        (image G h j).1 := by
  classical
  let v : ι →₀ ((frameTuple ι R).level d).alg.obj.carrier := u.1
  have hv : ∀ j, v j ∈ ((frameTuple ι R).level d).alg.obj.deg 0 := fun j => u.2 j
  let e : ι → (((frameTuple ι R).level d).obj (0 : Fin 1)).deg 0 := fun j =>
    (frameTuple ι R).levelGen d (0 : Fin 1) j
  let g : ι → (((frameTuple ι R).level d).obj (0 : Fin 1)).deg (0 + 0) := fun j =>
    ⟨v j • (e j).1, (((frameTuple ι R).level d).obj (0 : Fin 1)).smul_mem (hv j) (e j).2⟩
  have key : ∀ j, (ModuleTuple.onDegree G (fibre_eq G h) (0 + 0) (g j)).1 =
      G.algHom.hom.toAlgHom (v j) • (image G h j).1 := fun j =>
    ModuleTuple.onDegree_smul G (fibre_eq G h) 0 (hv j) (e j)
  have hu : ∀ z : (((frameTuple ι R).level d).obj (0 : Fin 1)).deg (0 + 0), z.1 = u.1 →
      z = ∑ j, g j := fun z hz => by
    refine Subtype.ext (hz.trans (Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm))
    refine (Finsupp.univ_sum_single v).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact ((Finsupp.smul_single (v j) j (1 : ((frameTuple ι R).level d).alg.obj.carrier)).trans
      (congrArg (Finsupp.single j) (mul_one (v j)))).symm
  have h0 : ∀ (m : ℤ), (0 : ℤ) = m → ∀ hm : u.1 ∈ (((frameTuple ι R).level d).obj (0 : Fin 1)).deg m,
      (ModuleTuple.onDegree G (fibre_eq G h) 0 u).1 =
        (ModuleTuple.onDegree G (fibre_eq G h) m ⟨u.1, hm⟩).1 := by
    rintro _ rfl hm
    rfl
  have hm : u.1 ∈ (((frameTuple ι R).level d).obj (0 : Fin 1)).deg (0 + 0) := by
    rw [add_zero]
    exact u.2
  refine (h0 _ (add_zero 0).symm hm).trans ?_
  rw [hu ⟨u.1, hm⟩ rfl, map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ => key j

/-- The matrix of a composite is the product with the image of the first matrix. -/
theorem matrix_comp (G' : (frameTuple ι S).level d' ⟶ (frameTuple ι T).level d'')
    (h' : G'.indexHom = 𝟙 _) (h'' : (G ≫ G').indexHom = 𝟙 _) :
    matrix (G ≫ G') h'' =
      matrix G' h' * (matrix G h).map (cyclesMap G') := by
  refine Matrix.ext fun i j => Subtype.ext ?_
  have e : (image (G ≫ G') h'' j).1 =
      (ModuleTuple.onDegree G' (fibre_eq G' h') 0 (image G h j)).1 :=
    congrArg Subtype.val
      (SemifreeTuple.genValue_comp G (fibre_eq G h) G' (fibre_eq G' h') (fibre_eq _ h'') j)
  rw [coe_matrix, e, onDegree_apply G' h' (image G h j), Matrix.mul_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_apply' i).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine Eq.trans ?_ (congrArg Subtype.val (mul_comm (G := levelCycles T d'')
    (cyclesMap G' (matrix G h l j)) (matrix G' h' i l)))
  rfl

omit [Fintype ι] in
/-- A map of levels that only changes the coefficients has the unit matrix. -/
theorem matrix_freeLevel [DecidableEq ι]
    (χ : (tensorForms R.1).obj d ⟶ (tensorForms S.1).obj d) :
    matrix (freeLevel (deg := fun _ : ι => (0 : ℤ)) χ) rfl = 1 := by
  refine Matrix.ext fun i j => Subtype.ext ?_
  refine (coe_matrix _ _ i j).trans ?_
  have e : (image (freeLevel (deg := fun _ : ι => (0 : ℤ)) χ) rfl j).1 =
      (show ι →₀ ((tensorForms S.1).obj d).obj.carrier from Finsupp.single j 1) := by
    let G := freeLevel (R := R) (S := S) (deg := fun _ : ι => (0 : ℤ)) χ
    let x : ∀ c : Fin (frameTuple ι R).index.card, (((frameTuple ι R).level d).obj c).Homog :=
      fun c => ((frameTuple ι R).levelModule d c).gen j
    refine (SemifreeTuple.coe_genValue (X := frameTuple ι R) G (fibre_eq G rfl) j x rfl).trans ?_
    refine (Finsupp.mapRange.addMonoidHom_apply _ _).trans ?_
    exact Finsupp.mapRange_single.trans (congrArg (Finsupp.single j) (map_one χ.hom.toAlgHom))
  rw [e]
  show (Finsupp.single j 1 : ι →₀ ((tensorForms S.1).obj d).obj.carrier) i = _
  rw [Matrix.one_apply, Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

section Simplices

variable {d : SimplexCategoryᵒᵖ} (F : (frameMaps ι R S : SSet.{u}).obj d)

/-- The matrix of a simplex of maps. -/
def simplexMatrix : Matrix ι ι (levelCycles S d) :=
  matrix (F.1.app d (𝟙 d)) (F.2.2 d _)

omit [Fintype ι] in
/-- A simplex of maps is known from its algebra part and its matrix. -/
theorem simplex_ext {F F' : (frameMaps ι R S : SSet.{u}).obj d}
    (hA : (algebraPart (frameTuple ι R) (frameTuple ι S)).app d F.1 =
      (algebraPart (frameTuple ι R) (frameTuple ι S)).app d F'.1)
    (hM : simplexMatrix F = simplexMatrix F') : F = F' :=
  Subtype.ext (tupleSimplex_ext hA (hom_ext _ (F.2.2 d _) (F'.2.2 d _)
    (congrArg (fun ψ => ψ.app d (𝟙 d)) hA) hM))

omit [Fintype ι] in
/-- The matrix of a restricted simplex is the restricted matrix. -/
theorem simplexMatrix_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    simplexMatrix ((frameMaps ι R S : SSet.{u}).map θ F) =
      (simplexMatrix F).map ((cycleAlgebra S.1).map θ).hom := by
  refine Matrix.ext fun i j => Subtype.ext ?_
  exact (congrArg (fun u : (((frameTuple ι S).level d').obj (0 : Fin 1)).deg 0 =>
      (show ι →₀ ((tensorForms S.1).obj d').obj.carrier from u.1) i)
    (genValue_map F.1 θ (fibre_eq _ (F.2.2 d _))
      (fibre_eq _ (((frameMaps ι R S : SSet.{u}).map θ F).2.2 d' _)) j)).trans
    (Finsupp.mapRange_apply (hf := map_zero _))

omit [Fintype ι] in
/-- Every algebra part occurs with every matrix. -/
theorem exists_simplex [Finite ι] (ψ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (M : Matrix ι ι (levelCycles S d)) :
    ∃ F : (frameMaps ι R S : SSet.{u}).obj d,
      (algebraPart (frameTuple ι R) (frameTuple ι S)).app d F.1 = ψ.1 ∧
        simplexMatrix F = M := by
  let P := DGModule.restrictScalars
    (SemifreeTuple.scalarsHom (X := frameTuple ι R) (Z := (frameTuple ι S).level d)
      (ψ.1.app d (𝟙 d))) (((frameTuple ι S).level d).obj (0 : Fin 1))
  let v : ι → (ι →₀ ((tensorForms S.1).obj d).obj.carrier) := fun j =>
    Finsupp.equivFunOnFinite.symm fun i => (M i j).1
  let f : ((frameTuple ι R).obj (0 : Fin 1)).toDGModule ⟶ P :=
    ((frameTuple ι R).obj (0 : Fin 1)).lift (fun j => v j)
      (fun j i => (M i j).2.1) fun j => by
        refine Eq.trans ?_ (map_zero _).symm
        exact Finsupp.ext fun i => (level_d_apply (v j) i).trans (M i j).2.2
  obtain ⟨F, hF, hA, hg⟩ := exists_tupleSimplex_of_hom (X := frameTuple ι R)
    (Y := frameTuple ι S) rfl rfl (0 : Fin 1) (0 : Fin 1) ψ f
  have hI : ∀ n θ, (F.1.app n θ).indexHom = 𝟙 _ := fun n θ => by
    have h₀ : (F.1.app n θ).indexHom = (F.1.app d (𝟙 d)).indexHom := by
      have := indexHom_restrict k F.1 (𝟙 d) θ
      rwa [Category.id_comp] at this
    refine h₀.trans (funext fun c => ?_)
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact mem_fibre.1 (hF.symm ▸ Finset.mem_singleton_self (0 : Fin 1))
  refine ⟨⟨F.1, F.2, hI⟩, hA, Matrix.ext fun i j => Subtype.ext ?_⟩
  exact congrArg (fun z : ι →₀ ((tensorForms S.1).obj d).obj.carrier => z i)
    ((hg j).trans (((frameTuple ι R).obj (0 : Fin 1)).lift_gen _ _ _ j))

/-- The matrix of a composite simplex. -/
theorem simplexMatrix_sComp (F' : (frameMaps ι S T : SSet.{u}).obj d)
    (FF' : (frameMaps ι R T : SSet.{u}).obj d)
    (e : FF'.1 = (sHomComp (frameTuple ι R).forms (frameTuple ι S).forms
      (frameTuple ι T).forms).app d (F.1, F'.1)) :
    simplexMatrix FF' = simplexMatrix F' *
      (simplexMatrix F).map (cyclesMap (R := S) (S := T) (F'.1.app d (𝟙 d))) :=
  (matrix_congr (R := R) (S := T) (G' := (F.1.app d (𝟙 d) ≫ F'.1.app d (𝟙 d) :
        (frameTuple ι R).level d ⟶ (frameTuple ι T).level d))
      (FF'.1.app d (𝟙 d)) (FF'.2.2 d _) (congrArg (fun z => z.app d (𝟙 d)) e)
    ((congrArg₂ (· ≫ ·) (F.2.2 d (𝟙 d)) (F'.2.2 d (𝟙 d))).trans (Category.id_comp _))).trans
      (matrix_comp _ _ _ _ _)

end Simplices

end Frame

end DerivedGeometry

end
