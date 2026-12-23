import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.BaseChange
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Instances
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Transpose
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping

/-!
# The Frobenius isomorphism of mapping spaces

For an odd cell `C = P[e]` of commutative dg algebras, the mapping space from the shifted
restriction of a semifree `C`-module `M` to a semifree `P`-module `N` is the mapping space from
`M` to `N ⊗ C`, as simplicial abelian groups.

* `DerivedGeometry.IsOddCell.levelTranspose`: the bijection on simplices.
* `DerivedGeometry.IsOddCell.mapSpaceTransposeIso`: the isomorphism of mapping spaces.
* `DerivedGeometry.IsOddCell.levelTranspose_levelHom`: it is the transpose on constant simplices.
-/

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat

namespace DerivedGeometry.IsOddCell

open DGModule (LevelHom levelMod levelAlg levelAlgMap pullbackMap restrictLevel mapSpace levelHom)
open SemifreeModule

variable {k : Type u} [CommRing k] {P C : CommDGAlgCat.{u} k} {φ : P ⟶ C} {f : P.obj.carrier}
  {e : C.obj.carrier} (h : IsOddCell φ.hom f e)

/-- The map of levels. -/
noncomputable abbrev levelCellMap (φ : P ⟶ C) (d : SimplexCategoryᵒᵖ) :
    levelAlg P d ⟶ levelAlg C d :=
  (tensorMap φ (𝟙 ((polynomialForms k).obj d))).hom

/-- The cell at a level. -/
noncomputable abbrev levelGen (e : C.obj.carrier) (d : SimplexCategoryᵒᵖ) :
    (levelAlg C d).carrier :=
  ((constIncl C).app d).hom.toAlgHom e

include h in
/-- Every level of an odd cell is an odd cell. -/
theorem level (d : SimplexCategoryᵒᵖ) :
    IsOddCell (levelCellMap φ d) (((constIncl P).app d).hom.toAlgHom f) (levelGen e d) :=
  h.tensor ((polynomialForms k).obj d)

/-- The constants commute with the cell. -/
theorem constIncl_levelCellMap (d : SimplexCategoryᵒᵖ) :
    φ.hom ≫ ((constIncl C).app d).hom = ((constIncl P).app d).hom ≫ levelCellMap φ d := by
  refine DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_)
  exact (congrArg (fun g : P ⟶ (tensorForms C).obj d => g.hom.toAlgHom a)
    (tensorLeft_tensorMap φ (𝟙 ((polynomialForms k).obj d)))).symm

/-- Restriction of levels commutes with the cell. -/
theorem levelAlgMap_levelCellMap {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    levelAlgMap P θ ≫ levelCellMap φ d' = levelCellMap φ d ≫ levelAlgMap C θ := by
  refine DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_)
  have e₁ : tensorMap (𝟙 P) ((polynomialForms k).map θ) ≫ tensorMap φ (𝟙 _) =
      tensorMap φ (𝟙 _) ≫ tensorMap (𝟙 C) ((polynomialForms k).map θ) := by
    rw [← tensorMap_comp, ← tensorMap_comp]
    simp only [Category.id_comp, Category.comp_id]
  exact congrArg (fun g : (tensorForms P).obj d ⟶ (tensorForms C).obj d' => g.hom.toAlgHom a) e₁

variable {M : SemifreeModule C.obj} {N : SemifreeModule P.obj} {d : SimplexCategoryᵒᵖ}

/-- The differential of a level of the restriction is that of the restriction of the level. -/
theorem restrictionD_level (s : M.basis ⊕ M.basis) :
    (h.level d).restrictionD (levelMod M d).differential s =
      (levelMod (h.restriction M) d).differential s :=
  h.restrictionD_baseChange (h.level d) (constIncl_levelCellMap d) rfl M.differential s

/-- The differential of a level of a base change is the base change of that of the level. -/
theorem baseChange_level_differential (j : N.basis) :
    (levelMod (N.baseChange φ.hom) d).differential j =
      ((levelMod N d).differential j).mapRange (levelCellMap φ d).toAlgHom (map_zero _) := by
  refine Finsupp.ext fun l => ?_
  exact congrArg (fun g : P.obj ⟶ levelAlg C d => g.toAlgHom (N.differential j l))
    (constIncl_levelCellMap (φ := φ) d)

/-- The values of the transpose of a simplex. -/
noncomputable def levelTransposeValue (g : LevelHom (h.restriction M) N d) (i : M.basis) :
    N.basis →₀ (levelAlg C d).carrier :=
  combine (φ := levelCellMap φ d) (e := levelGen e d)
    (g.toLinearMap ((levelMod (h.restriction M) d).gen (Sum.inl i)).val)
    (g.toLinearMap ((levelMod (h.restriction M) d).gen (Sum.inr i)).val)

theorem levelTransposeValue_d (g : LevelHom (h.restriction M) N d) (i : M.basis) :
    extendD (levelAlg C d) (levelMod (N.baseChange φ.hom) d).differential
        (h.levelTransposeValue g i) =
      Finsupp.linearCombination (levelAlg C d).carrier (h.levelTransposeValue g)
        ((levelMod M d).differential i) := by
  refine (congrArg (fun δ => extendD (levelAlg C d) δ (h.levelTransposeValue g i))
    (funext (baseChange_level_differential (N := N)))).trans ?_
  refine (h.level d).extendD_combine (levelMod M d).differential (levelMod N d).differential
    (fun s => g.toLinearMap ((levelMod (h.restriction M) d).gen s).val) (fun s => ?_) i
  exact ((levelMod (h.restriction M) d).d_apply_gen g s).trans
    (congrArg (Finsupp.linearCombination _ _) (h.restrictionD_level s).symm)

/-- The transpose of a simplex of maps. -/
noncomputable def levelTranspose (g : LevelHom (h.restriction M) N d) :
    LevelHom M (N.baseChange φ.hom) d :=
  (levelMod M d).lift (h.levelTransposeValue g)
    (fun i => (h.level d).combine_mem N.degree
      (g.map_mem ((levelMod (h.restriction M) d).gen_mem (Sum.inl i)))
      (g.map_mem ((levelMod (h.restriction M) d).gen_mem (Sum.inr i))))
    (h.levelTransposeValue_d g)

theorem levelTranspose_gen (g : LevelHom (h.restriction M) N d) (i : M.basis) :
    (h.levelTranspose g).toLinearMap ((levelMod M d).gen i).val = h.levelTransposeValue g i :=
  (levelMod M d).lift_gen _ _ _ i

theorem fstMap_levelTransposeValue (g : LevelHom (h.restriction M) N d) (i : M.basis) :
    (h.level d).fstMap (h.levelTransposeValue g i) =
      g.toLinearMap ((levelMod (h.restriction M) d).gen (Sum.inl i)).val :=
  (h.level d).fstMap_combine _ _

theorem sndMap_levelTransposeValue (g : LevelHom (h.restriction M) N d) (i : M.basis) :
    (h.level d).sndMap (h.levelTransposeValue g i) =
      g.toLinearMap ((levelMod (h.restriction M) d).gen (Sum.inr i)).val :=
  (h.level d).sndMap_combine _ _

theorem levelTranspose_injective :
    Function.Injective (h.levelTranspose (M := M) (N := N) (d := d)) := fun g g' hg => by
  have key (i : M.basis) : h.levelTransposeValue g i = h.levelTransposeValue g' i := by
    rw [← h.levelTranspose_gen g i, ← h.levelTranspose_gen g' i, hg]
  refine (levelMod (h.restriction M) d).hom_ext fun s => ?_
  rcases s with i | i
  · exact (h.fstMap_levelTransposeValue g i).symm.trans
      ((congrArg (h.level d).fstMap (key i)).trans (h.fstMap_levelTransposeValue g' i))
  · exact (h.sndMap_levelTransposeValue g i).symm.trans
      ((congrArg (h.level d).sndMap (key i)).trans (h.sndMap_levelTransposeValue g' i))

/-- The parts of a simplex of maps into a base change. -/
noncomputable def levelParts (F : LevelHom M (N.baseChange φ.hom) d) :
    M.basis ⊕ M.basis → N.basis →₀ (levelAlg P d).carrier :=
  Sum.elim
    (fun i => (h.level d).fstMap
      (F.toLinearMap ((levelMod M d).gen i).val : N.basis →₀ (levelAlg C d).carrier))
    fun i => (h.level d).sndMap
      (F.toLinearMap ((levelMod M d).gen i).val : N.basis →₀ (levelAlg C d).carrier)

theorem levelParts_mem (F : LevelHom M (N.baseChange φ.hom) d) (s : M.basis ⊕ M.basis) :
    h.levelParts F s ∈ (levelMod N d).degSubgroup ((h.restriction M).degree s) := by
  rcases s with i | i
  · exact fun j => (h.level d).fst_mem (F.map_mem ((levelMod M d).gen_mem i) j)
  · intro j
    show (h.level d).snd _ ∈ (levelAlg P d).deg (M.degree i - 1 - N.degree j)
    rw [sub_right_comm]
    exact (h.level d).snd_mem (F.map_mem ((levelMod M d).gen_mem i) j)

/-- Compatible values in the base change have compatible parts. -/
theorem extendD_levelParts (w : M.basis → N.basis →₀ (levelAlg C d).carrier)
    (hw : ∀ i, extendD (levelAlg C d) (levelMod (N.baseChange φ.hom) d).differential (w i) =
      Finsupp.linearCombination (levelAlg C d).carrier w ((levelMod M d).differential i))
    (s : M.basis ⊕ M.basis) :
    extendD (levelAlg P d) (levelMod N d).differential
        (Sum.elim (fun i => (h.level d).fstMap (w i)) (fun i => (h.level d).sndMap (w i)) s) =
      Finsupp.linearCombination (levelAlg P d).carrier
        (Sum.elim (fun i => (h.level d).fstMap (w i)) fun i => (h.level d).sndMap (w i))
        ((levelMod (h.restriction M) d).differential s) := by
  have hδ : (levelMod (N.baseChange φ.hom) d).differential =
      fun j => ((levelMod N d).differential j).mapRange (levelCellMap φ d).toAlgHom (map_zero _) :=
    funext (baseChange_level_differential (N := N))
  rw [hδ] at hw
  exact ((h.level d).extendD_parts (levelMod M d).differential (levelMod N d).differential
    w hw s).trans (congrArg (Finsupp.linearCombination _ _) (h.restrictionD_level s))

theorem levelParts_d (F : LevelHom M (N.baseChange φ.hom) d) (s : M.basis ⊕ M.basis) :
    extendD (levelAlg P d) (levelMod N d).differential (h.levelParts F s) =
      Finsupp.linearCombination (levelAlg P d).carrier (h.levelParts F)
        ((levelMod (h.restriction M) d).differential s) :=
  h.extendD_levelParts
    (fun i => (F.toLinearMap ((levelMod M d).gen i).val : N.basis →₀ (levelAlg C d).carrier))
    ((levelMod M d).d_apply_gen F) s

/-- **The Frobenius bijection on simplices.** -/
theorem levelTranspose_bijective :
    Function.Bijective (h.levelTranspose (M := M) (N := N) (d := d)) := by
  refine ⟨h.levelTranspose_injective, fun F => ?_⟩
  let G : LevelHom (h.restriction M) N d :=
    (levelMod (h.restriction M) d).lift (N := (levelMod N d).toDGModule) (h.levelParts F)
      (h.levelParts_mem F) (h.levelParts_d F)
  have hG (s : M.basis ⊕ M.basis) := SemifreeModule.lift_gen (levelMod (h.restriction M) d)
    (N := (levelMod N d).toDGModule) (h.levelParts F) (h.levelParts_mem F) (h.levelParts_d F) s
  refine ⟨G, (levelMod M d).hom_ext fun i => ?_⟩
  exact (h.levelTranspose_gen G i).trans ((h.level d).finsupp_ext
    ((h.fstMap_levelTransposeValue G i).trans (hG (Sum.inl i)))
    ((h.sndMap_levelTransposeValue G i).trans (hG (Sum.inr i))))

theorem levelTranspose_add (g g' : LevelHom (h.restriction M) N d) :
    h.levelTranspose (g + g') = h.levelTranspose g + h.levelTranspose g' := by
  refine (levelMod M d).hom_ext fun (i : M.basis) => ?_
  refine (h.levelTranspose_gen _ i).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (h.levelTranspose_gen g i) (h.levelTranspose_gen g' i)).symm)
  exact (h.level d).finsupp_ext
    ((h.fstMap_levelTransposeValue (g + g') i).trans
      ((congrArg₂ (· + ·) (h.fstMap_levelTransposeValue g i).symm
        (h.fstMap_levelTransposeValue g' i).symm).trans ((h.level d).fstMap.map_add _ _).symm))
    ((h.sndMap_levelTransposeValue (g + g') i).trans
      ((congrArg₂ (· + ·) (h.sndMap_levelTransposeValue g i).symm
        (h.sndMap_levelTransposeValue g' i).symm).trans ((h.level d).sndMap.map_add _ _).symm))

/-- The transpose commutes with pulling simplices back. -/
theorem levelTranspose_pullbackMap {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (g : LevelHom (h.restriction M) N d) :
    h.levelTranspose (pullbackMap θ g) = pullbackMap θ (h.levelTranspose g) := by
  refine (levelMod M d').hom_ext fun i => ?_
  refine (h.levelTranspose_gen _ i).trans (Eq.trans ?_
    ((DGModule.pullbackMap_gen θ (h.levelTranspose g) i).trans
      (congrArg (restrictLevel θ (N.baseChange φ.hom)) (h.levelTranspose_gen g i))).symm)
  refine (congrArg₂ (combine (φ := levelCellMap φ d') (e := levelGen e d'))
    (DGModule.pullbackMap_gen θ g (Sum.inl i))
    (DGModule.pullbackMap_gen θ g (Sum.inr i))).trans ?_
  refine Finsupp.ext fun j => ?_
  have hsq := fun a => congrArg (fun t : levelAlg P d ⟶ levelAlg C d' => t.toAlgHom a)
    (levelAlgMap_levelCellMap (φ := φ) θ)
  have he : (levelAlgMap C θ).toAlgHom (levelGen e d) = levelGen e d' :=
    congrArg (fun t : C.obj ⟶ levelAlg C d' => t.toAlgHom e) (DGModule.constIncl_levelAlgMap θ)
  refine Eq.trans ?_ (map_add (levelAlgMap C θ).toAlgHom _ _).symm
  refine congrArg₂ (· + ·) (hsq _) ?_
  refine Eq.trans ?_ (map_mul (levelAlgMap C θ).toAlgHom _ _).symm
  exact congrArg₂ (· * ·) he.symm (hsq _)

/-- **The Frobenius isomorphism of mapping spaces.** -/
noncomputable def mapSpaceTransposeIso (M : SemifreeModule C.obj) (N : SemifreeModule P.obj) :
    mapSpace (h.restriction M) N ≅ mapSpace M (N.baseChange φ.hom) :=
  NatIso.ofComponents
    (fun d => (AddEquiv.ofBijective
      (AddMonoidHom.mk' (h.levelTranspose (M := M) (N := N) (d := d)) h.levelTranspose_add)
      h.levelTranspose_bijective).toAddCommGrpIso)
    fun {_ _} θ => by
      ext g : 2
      exact h.levelTranspose_pullbackMap θ g

/-- On constant simplices it is the transpose of maps of modules. -/
theorem levelTranspose_levelHom (g : (h.restriction M).toDGModule ⟶ N.toDGModule) :
    h.levelTranspose (levelHom g d) = levelHom (h.transpose g) d := by
  refine (levelMod M d).hom_ext fun i => ?_
  refine (h.levelTranspose_gen _ i).trans (Eq.trans ?_ (((DGModule.levelHom_gen (h.transpose g) i).trans
    (congrArg ((N.baseChange φ.hom).toBaseChange ((constIncl C).app d).hom)
      (h.transpose_gen g i))).symm))
  refine (congrArg₂ (combine (φ := levelCellMap φ d) (e := levelGen e d))
    (DGModule.levelHom_gen g (Sum.inl i)) (DGModule.levelHom_gen g (Sum.inr i))).trans ?_
  refine Finsupp.ext fun j => ?_
  have hsq := fun a => congrArg (fun t : P.obj ⟶ levelAlg C d => t.toAlgHom a)
    (constIncl_levelCellMap (φ := φ) d)
  refine Eq.trans ?_ (map_add ((constIncl C).app d).hom.toAlgHom _ _).symm
  refine congrArg₂ (· + ·) (hsq _).symm ?_
  refine Eq.trans ?_ (map_mul ((constIncl C).app d).hom.toAlgHom _ _).symm
  exact congrArg₂ (· * ·) rfl (hsq _).symm

end DerivedGeometry.IsOddCell
