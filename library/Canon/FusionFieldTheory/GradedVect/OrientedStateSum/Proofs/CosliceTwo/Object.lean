import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Completeness
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Total spaces of simplicial families of cartesian targets

A simplicial family of functors from Segal's category to bisimplicial spaces gives a functor to
bisimplicial spaces: the first index runs through the family, the second through the total
simplicial spaces.  When every member is a cartesian target with complete lines, the cells of the
family are Segal in the index of the family, its objects are complete, and the first member is
essentially constant, the result is a symmetric monoidal complete two-fold Segal space.

## Main definitions

* `FusionFieldTheory.CosliceTwo.familyObj T`: the total spaces of a family.

## Main results

* `FusionFieldTheory.CosliceTwo.isSymmetricMonoidalComplete_familyObj`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index Diagram IsTarget model)
open FusionFieldTheory.Codiagonal hiding obj map shapeObj

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The total simplicial spaces at all labels, as a functor of the bisimplicial spaces. -/
def diagramFunctor : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤
    (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) where
  obj := Codiagonal.diagram
  map := Codiagonal.diagramMap
  map_id C := NatTrans.ext (funext fun x ↦ by
    ext l φ
    simp [Codiagonal.diagramMap, Codiagonal.modelMap, Canon.InjectiveReplacement.map_id]
    rfl)
  map_comp α β := NatTrans.ext (funext fun x ↦ by
    ext l φ
    simp [Codiagonal.diagramMap, Codiagonal.modelMap, Canon.InjectiveReplacement.map_comp]
    rfl)

/-- The replacements of bisimplicial spaces, as a functor. -/
def modelFunctor : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ Diagram 2 where
  obj C := model C
  map := Codiagonal.modelMap
  map_id C := by
    simp [Codiagonal.modelMap, Canon.InjectiveReplacement.map_id]
  map_comp α β := by
    simp [Codiagonal.modelMap, Canon.InjectiveReplacement.map_comp]

/-- A label with an index in the family and one in the total space. -/
def entries : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤
    SimplexCategoryᵒᵖ × (SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op)
    (Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙
        (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1 ⋙ lineFunctor).op))

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))

/-- The total spaces of a family: the first index runs through the family. -/
def familyObj : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  Functor.curry.obj (entries ⋙ Functor.uncurry.obj (T ⋙ diagramFunctor))

/-- The cells of a family at one index. -/
abbrev cells (d : Index 2) : SimplicialObject SSet.{0} :=
  (T ⋙ Functor.uncurry).flip.obj d

/-- The cells of the replacements of a family at one index. -/
abbrev modelCells (d : Index 2) : SimplicialObject SSet.{0} :=
  (T ⋙ modelFunctor).flip.obj d

/-- The simplices of one length of the total spaces of a family. -/
abbrev totalCells (r : ℕ) (m : SimplexCategory) : SimplicialObject SSet.{0} :=
  (T ⋙ diagramFunctor).flip.obj (lineIndex r m)

/-- Restriction of the total spaces of a family to a rectangle. -/
def restrictMap (r : ℕ) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    totalCells T r n ⟶ modelCells T (Index.mk r (pairIndex a b)) where
  app j := restrict (T.obj j) r f g h
  naturality _ _ _ := by
    ext l φ
    rfl

/-- The map to the replacements of a family. -/
def unitCells (d : Index 2) : cells T d ⟶ modelCells T d where
  app j := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (T.obj j))).app d
  naturality _ _ u := (NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map (T.map u))) d).symm

section Target

variable {T} (hT : ∀ n, IsTarget (T.obj n))

include hT in
/-- The cells of the replacements of a family of targets are Kan complexes. -/
theorem kanComplex_modelCells (d : Index 2) (n : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((modelCells T d).obj n) :=
  have := CobordismLow.Local.kanComplex_mapSpace_model (hT n) (CobordismLow.Local.corep d)
  Canon.kanComplex_of_iso (CobordismLow.Local.evalModel (T.obj n) d)

/-- The map to the replacements of a family is a levelwise weak equivalence. -/
theorem isWeakEquivalence_unitCells (d : Index 2) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((unitCells T d).app n) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _)

include hT in
/-- The replacements of a family with Segal cells have Segal cells. -/
theorem isSegalSpace_modelCells {d : Index 2} (h : IsSegalSpace (cells T d)) :
    IsSegalSpace (modelCells T d) :=
  (isSegalSpace_iff_of_isWeakEquivalence (unitCells T d)
    (fun _ ↦ isWeakEquivalence_unitCells d _) (fun _ ↦ (hT _).kan d)
    fun _ ↦ kanComplex_modelCells hT d _).1 h

/-- Restriction of the points of the total spaces of a family to the square on a point is an
isomorphism. -/
theorem isIso_restrictMap_zero (r : ℕ) :
    IsIso (restrictMap T r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)) :=
  have : ∀ j, IsIso ((restrictMap T r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)).app j) :=
    fun j ↦ isIso_restrict_zero (T.obj j) r
  NatIso.isIso_of_isIso_app _

include hT in
/-- The simplices of each length of the total spaces of a family are Kan complexes. -/
theorem kanComplex_totalCells (r : ℕ) (m : SimplexCategory) (n : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((totalCells T r m).obj n) :=
  kanComplex_obj (hT n) _

include hT in
/-- The points of the total spaces of a family are a Segal space when its cells are. -/
theorem isSegalSpace_totalCells_zero (r : ℕ) (h : ∀ d, IsSegalSpace (cells T d)) :
    IsSegalSpace (totalCells T r ⦋0⦌) :=
  have := isIso_restrictMap_zero (T := T) r
  (isSegalSpace_iff_of_isWeakEquivalence (restrictMap T r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))
    (fun _ ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ kanComplex_totalCells hT r _ _)
    fun _ ↦ kanComplex_modelCells hT _ _).2 (isSegalSpace_modelCells hT (h _))

include hT in
/-- The arrows of the total spaces of a family are a Segal space when its cells are. -/
theorem isSegalSpace_totalCells_one (r : ℕ) (h : ∀ d, IsSegalSpace (cells T d)) :
    IsSegalSpace (totalCells T r ⦋1⦌) := by
  let f : modelCells T (Index.mk r (pairIndex ⦋1⦌ ⦋0⦌)) ⟶
      modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
    (T ⋙ modelFunctor).flip.map (CobordismLow.Local.vertexIndex r
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)))
  let g : modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌)) ⟶
      modelCells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
    (T ⋙ modelFunctor).flip.map (CobordismLow.Local.vertexIndex r
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
  let a := restrictMap T r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_const_zero _ _)
  let b := restrictMap T r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_const_last _ _)
  have w : a ≫ f = b ≫ g :=
    NatTrans.ext (funext fun j ↦ (isPullback_edge (T.obj j) r).w)
  have hM := fun d ↦ isSegalSpace_modelCells hT (h d)
  have hS := isSegalSpace_hoPullbackFunctor f g (hM _) (hM _) (hM _)
  refine (isSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift w) (fun n ↦ ?_)
    (fun _ ↦ kanComplex_totalCells hT r _ _) hS.1).2 hS
  have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := kanComplex_level (r := r) (hT (op ⦋n⦌)) (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := fibration_levMap_vertex (r := r) (hT (op ⦋n⦌)) 1
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_edge (T.obj (op ⦋n⦌)) r)

include hT in
/-- The simplices of each length of the total spaces of a family of cartesian targets are a Segal
space when the cells of the family are. -/
theorem isSegalSpace_totalCells (hcart : ∀ n, IsCartesian (T.obj n)) (r : ℕ)
    (h : ∀ d, IsSegalSpace (cells T d)) (m : ℕ) : IsSegalSpace (totalCells T r ⦋m⦌) := by
  induction m with
  | zero => exact isSegalSpace_totalCells_zero hT r h
  | succ m ih =>
    let cl := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
    let cr := (T ⋙ diagramFunctor).flip.map (lineMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    let gl := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)))
    let gr := (T ⋙ diagramFunctor).flip.map
      (lineMap r (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl))
    have sq := fun j ↦ (isSegalSpace_total (r := r) (hT j) (hcart j)).2 m 1
    have w : gl ≫ cl = gr ≫ cr := NatTrans.ext (funext fun j ↦ (sq j).w)
    have hS := isSegalSpace_hoPullbackFunctor cl cr ih (isSegalSpace_totalCells_zero hT r h)
      (isSegalSpace_totalCells_one hT r h)
    refine (isSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift w) (fun n ↦ ?_)
      (fun _ ↦ kanComplex_totalCells hT r _ _) hS.1).2 hS
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 m
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 1
    have := (isSegalSpace_total (r := r) (hT (op ⦋n⦌)) (hcart _)).1 0
    exact (sq (op ⦋n⦌)).isWeakEquivalence_lift

include hT in
/-- The points of the total spaces of a family are complete when its objects are. -/
theorem isCompleteSegalSpace_totalCells_zero (r : ℕ)
    (h : IsCompleteSegalSpace (cells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)))) :
    IsCompleteSegalSpace (totalCells T r ⦋0⦌) :=
  have := isIso_restrictMap_zero (T := T) r
  (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (restrictMap T r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))
    (fun _ ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ kanComplex_totalCells hT r _ _)
    fun _ ↦ kanComplex_modelCells hT _ _).2
    ((isCompleteSegalSpace_iff_of_isWeakEquivalence (unitCells T _)
      (fun _ ↦ isWeakEquivalence_unitCells _ _) (fun _ ↦ (hT _).kan _)
      fun _ ↦ kanComplex_modelCells hT _ _).1 h)

end Target

section Constant

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}
  (hC : IsTarget C) (hconst : IsEssentiallyConstant (C.obj (r : SegalGamma)))

include hconst in
/-- The maps of levels of an essentially constant member are weak equivalences. -/
theorem isWeakEquivalence_levMap {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    IsWeakEquivalence (levMap C r f g) := by
  have hu := hconst.isWeakEquivalence_map_op (pairHom f g)
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLevels C r _)
    (((toLevels C r).naturality (pairHom f g).op) ▸ hu.comp (isWeakEquivalence_toLevels C r _))

include hC hconst in
/-- The sides of an arrow of an essentially constant member are weak equivalences. -/
theorem isWeakEquivalence_verEdge : IsWeakEquivalence (verEdge C r) := by
  have := kanComplex_level (r := r) hC (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := kanComplex_level (r := r) hC (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := kanComplex_level (r := r) hC (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := fibration_levMap_vertex (r := r) hC 1
  exact isWeakEquivalence_of_isPullback_fibration (isPullback_edge C r)
    (isWeakEquivalence_levMap hconst _ _)

include hC hconst in
/-- The ends of the arrows of an essentially constant member are weak equivalences. -/
theorem isWeakEquivalence_total_vertex (j : Fin 2) :
    IsWeakEquivalence ((total C r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) := by
  have := isIso_restrict_zero C r
  have h₁ : IsWeakEquivalence ((total C r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))) ?_
    rw [map_restrict]
    refine (congrArg IsWeakEquivalence ?_).mp ((isWeakEquivalence_verEdge hC hconst).comp
      (isWeakEquivalence_levMap hconst (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    exact (restrict_levMap _ _ _ _ _).trans
      (restrict_congr (Category.id_comp _) (by rw [Category.id_comp, Category.comp_id]) _)
  have e : ∀ i : Fin 2, (total C r).σ 0 ≫
      (total C r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := fun i ↦ by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]
  have hσ : IsWeakEquivalence ((total C r).σ 0) :=
    IsWeakEquivalence.of_comp_right h₁ (e 1 ▸ isWeakEquivalence_id _)
  exact IsWeakEquivalence.of_comp_left hσ (e j ▸ isWeakEquivalence_id _)

include hC hconst in
/-- The total simplicial space of an essentially constant cartesian target is essentially
constant. -/
theorem isWeakEquivalence_total_degenerate (hcart : IsCartesian C) (m : ℕ) :
    IsWeakEquivalence ((total C r).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) := by
  induction m with
  | zero =>
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  | succ m ih =>
    have hS := isSegalSpace_total (r := r) hC hcart
    have := hS.1 m
    have := hS.1 1
    have := hS.1 0
    have := hS.1 (m + 1)
    have h₂ := (hS.2 m 1).isWeakEquivalence_lift
    have h₃ := h₂.comp (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
      ((total C r).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (isWeakEquivalence_total_vertex hC hconst 0))
    rw [hoPullback.lift_fst] at h₃
    refine IsWeakEquivalence.of_comp_right h₃ ?_
    rw [← Functor.map_comp, ← op_comp]
    rw [show SimplexCategory.subinterval (n := m + 1) 0 m (by omega) ≫
      SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 from
      Subsingleton.elim _ _]
    exact ih

end Constant

/-- The total spaces of a simplicial family of cartesian targets with complete lines, Segal cells,
complete objects and an essentially constant first member form a symmetric monoidal complete
two-fold Segal space. -/
theorem isSymmetricMonoidalComplete_familyObj (hT : ∀ n, IsTarget (T.obj n))
    (hcart : ∀ n, IsCartesian (T.obj n))
    (hlines : ∀ n (r : ℕ) i, IsCompleteSegalSpace
      (((T.obj n).obj (r : SegalGamma)).slice i (zeroIndex 2)))
    (hsegal : ∀ d, IsSegalSpace (cells T d))
    (hobjects : ∀ r : ℕ, IsCompleteSegalSpace (cells T (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌))))
    (hconst : ∀ r : ℕ, IsEssentiallyConstant ((T.obj (op ⦋0⦌)).obj (r : SegalGamma))) :
    IsSymmetricMonoidalComplete (familyObj T) := by
  let e₀ : ∀ (r : ℕ) (k : Fin 2 → SimplexCategory),
      ((familyObj T).obj (r : SegalGamma)).slice 0 k ≅ totalCells T r (k 1) := fun r k ↦
    NatIso.ofComponents (fun j ↦ Iso.refl ((totalCells T r (k 1)).obj j)) fun {j j'} u ↦ by
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      change ((T ⋙ diagramFunctor).map u).app (lineIndex r (k 1)) ≫
        ((T ⋙ diagramFunctor).obj j').map (lineMap r (𝟙 (k 1))) = _
      rw [show lineMap r (𝟙 (k 1)) = 𝟙 (lineIndex r (k 1)) from rfl, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
  let e₁ : ∀ (r : ℕ) (k : Fin 2 → SimplexCategory),
      ((familyObj T).obj (r : SegalGamma)).slice 1 k ≅ total (T.obj (op (k 0))) r := fun r k ↦
    NatIso.ofComponents (fun j ↦ Iso.refl ((total (T.obj (op (k 0))) r).obj j)) fun {j j'} u ↦ by
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      change ((T ⋙ diagramFunctor).map (𝟙 (op (k 0)))).app (lineIndex r j.unop) ≫
        ((T ⋙ diagramFunctor).obj (op (k 0))).map (lineMap r u.unop) = _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rfl
  have hfold : ∀ r : ℕ, IsNFoldSegal ((familyObj T).obj (r : SegalGamma)) := fun r ↦
    ⟨fun i k ↦ ?_, fun i k l ↦ ?_⟩
  · refine ⟨⟨hfold, fun m k ↦ ?_⟩, fun r ↦ ⟨hfold r, fun k ↦ ?_, fun i k ↦ ?_⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q, k = op q := ⟨k.unop, rfl⟩
      refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
        (Codiagonal.isWeakEquivalence_segalMap_obj (hT (op (q 0))) m (op (lineFunctor.obj (q 1))))
      refine congrArg Pi.lift (funext fun β ↦ ?_)
      change _ = ((T ⋙ diagramFunctor).map (𝟙 (op (q 0)))).app (lineIndex m (q 1)) ≫ _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact (Category.id_comp _).symm
    · exact kanComplex_obj (hT _) _
    · fin_cases i
      · exact IsCompleteSegalSpace.of_iso (e₀ r _).symm
          (isCompleteSegalSpace_totalCells_zero hT r (hobjects r))
      · exact IsCompleteSegalSpace.of_iso (e₁ r _).symm
          (isCompleteSegalSpace_total (hT _) (hcart _) (isSegalSpace_total (hT _) (hcart _))
            (hlines _ r 0) (hlines _ r 1))
  · fin_cases i
    · exact IsSegalSpace.of_iso (e₀ r k).symm
        (isSegalSpace_totalCells hT hcart r hsegal (k 1).len)
    · exact IsSegalSpace.of_iso (e₁ r k).symm (isSegalSpace_total (hT _) (hcart _))
  · fin_cases i
    · change IsWeakEquivalence
        (((T ⋙ diagramFunctor).map (𝟙 (op ⦋0⦌))).app (lineIndex r ⦋0⦌) ≫
          ((T ⋙ diagramFunctor).obj (op ⦋0⦌)).map (lineMap r (SimplexCategory.const (l 1) ⦋0⦌ 0)))
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact isWeakEquivalence_total_degenerate (hT _) (hconst r) (hcart _) (l 1).len
    · have : IsIso ((freezeFunctor (1 : Fin 2) k).map (toZero l)) :=
        (isIso_pi_iff _).2 fun j ↦ by
          fin_cases j <;> exact ⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩
      change IsWeakEquivalence (((familyObj T).obj (r : SegalGamma)).map
        ((freezeFunctor (1 : Fin 2) k).map (toZero l)).op)
      exact isWeakEquivalence_of_isIso _

end FusionFieldTheory.CosliceTwo
