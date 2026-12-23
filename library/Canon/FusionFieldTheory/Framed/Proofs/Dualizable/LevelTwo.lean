/-
Adjoints of the 2-morphisms between semisimple bimodule categories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Cells
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# Adjoints for 2-morphisms

For a presentation of `A`, a 2-morphism of `A⟨1⟩` between 1-morphisms labelled by semisimple
bimodule categories between separable tensor categories has adjoints on both sides.

* `FusionFieldTheory.Dualizable.nonempty_adjunction_twoLabel`: adjunctions of labels.
* `FusionFieldTheory.Dualizable.hasAdjointCells_twoPoint`: adjoints of the labelled 2-morphisms.
* `FusionFieldTheory.Dualizable.hasAdjointCells_two`: adjoints of all of them.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat CobordismGeneral.Algebras CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Dualizable

/-- The index of the cells of degree two, its first entry split off. -/
def succIndexIso :
    cellIndexFunctor 1 2 ⋙ Prod.sectR ⦋1⦌ (Fin 2 → SimplexCategory) ⋙ consFunctor 2 ≅
      cellIndexFunctor 2 3 :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => Iso.refl _
      | ⟨1, _⟩ => Iso.refl _
      | ⟨2, _⟩ => Iso.refl _)
    fun _ => funext fun i => match i with
      | ⟨0, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm
      | ⟨1, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm
      | ⟨2, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm

/-- The cells of the space of 1-morphisms as cells of degree two. -/
def succMap (X : NUpleSimplicialSpace.{0} 3) : (X.curry _⦋1⦌).cells 1 ⟶ X.cells 2 :=
  Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.whiskerRight (NatTrans.op succIndexIso.inv) X))

section TwoFold

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)

/-- The cell of 1-morphisms under an arrow of a 2-fold space. -/
noncomputable def twoFoldCell {x y : Y.Obj} (p : (Y.homSpace x y).Obj) :
    levelPoint (Y.cells 1) 1 :=
  arrCell (n := 0) hY p

/-- Cells with ends near two objects come from arrows between them. -/
theorem exists_twoFoldCell_eq (φ : levelPoint (Y.cells 1) 1) {x y : Y.Obj}
    (h : ∀ i : Fin 2, SSet.π₀.mk (X := Y.core)
      (markObj (n := 0) Y (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) φ)) =
        SSet.π₀.mk (![x, y] i)) :
    ∃ p : (Y.homSpace x y).Obj, twoFoldCell hY p = φ :=
  exists_arrow_of_cell (n := 0) hY φ h

/-- Arrows in one path component have cells in one path component. -/
theorem π₀_twoFoldCell_eq {x y : Y.Obj} {p q : (Y.homSpace x y).Obj}
    (h : SSet.π₀.mk (X := (Y.homSpace x y).core) p = SSet.π₀.mk q) :
    SSet.π₀.mk (twoFoldCell hY p) = SSet.π₀.mk (twoFoldCell hY q) :=
  π₀_arrCell_eq (n := 0) hY h

/-- An arrow whose 1-morphism has adjoints lies over a cell with adjoints. -/
theorem hasAdjointCells_twoFoldCell {x y : Y.Obj} (p : (Y.homSpace x y).Obj)
    {g g' : pt (n := 0) hY y ⟶ pt (n := 0) hY x}
    (a : Bicategory.Adjunction ((arrFunctor (n := 0) hY x y).obj (hoCat.mk p)) g)
    (a' : Bicategory.Adjunction g' ((arrFunctor (n := 0) hY x y).obj (hoCat.mk p))) :
    HasAdjointCells (Y.cells 1) (twoFoldCell hY p) := by
  obtain ⟨ω, hω, e, -⟩ := exists_isAdjunctionCell a
  obtain ⟨ω', hω', -, e'⟩ := exists_isAdjunctionCell a'
  exact HasAdjointCells.map (pinnedι _) ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩

end TwoFold

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- A bimodule category with the class of a semisimple one between separable tensor categories
is semisimple. -/
theorem isSemisimple_of_labelEdge_eq {C D C' D' : FinTensorCat.{0, 0, 1} k}
    (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier) (hC' : IsSeparable k C'.carrier)
    (hD' : IsSeparable k D'.carrier) {M : FinBimodCat k C D} [IsSemisimple M.carrier]
    {M' : FinBimodCat k C' D'} (h : labelEdge P M' = labelEdge P M) : IsSemisimple M'.carrier := by
  have inj : Function.Injective (SSet.mapπ₀ (edgeLevelMap (A.obj (1 : ℕ)))) :=
    (isWeakEquivalence_of_isIso
      ((A.obj (1 : ℕ)).map (columnIndex.hom.app ⦋1⦌).op)).bijective_mapπ₀.1
  obtain ⟨u, v, huv⟩ :=
    exists_iso_of_arrowClass_eq P.complete (oneClass P M) (oneClass P M') (inj h.symm)
  obtain ⟨R, hR⟩ := exists_oneClass_eq P u.hom
  obtain ⟨S, hS⟩ := exists_oneClass_eq P v.hom
  have : IsIso (oneClass P R) := hR ▸ inferInstance
  have : IsIso (oneClass P S) := hS ▸ inferInstance
  have := isSemisimple_of_isIso_oneClass P hC' hC R
  have := isSemisimple_of_isIso_oneClass P hD hD' S
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M S
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite R Q
  have := Separable.isSemisimple_composite hD c
  have := Separable.isSemisimple_composite hC c'
  obtain ⟨e⟩ := (oneClass_eq_iff P (M := Q') (N := M')).1 (by
    rw [oneClass_comp P c', oneClass_comp P c, hR, hS, huv])
  exact Separable.isSemisimple_of_equivalence e

/-- The 2-morphism under the arrow of a bimodule functor. -/
noncomputable def twoPoint {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}
    (g : M ⟶ N) : levelPoint ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).cells 1) 1 :=
  twoFoldCell (isCompleteNFoldSegal_oneHom P C D) (P.two g)

section

variable {C D : FinTensorCat.{0, 0, 1} k} (hC : IsSeparable k C.carrier)
  (hD : IsSeparable k D.carrier) {M N : FinBimodCat k C D} [IsSemisimple M.carrier]
  [IsSemisimple N.carrier]

include hC hD

/-- An adjunction of bimodule functors between semisimple bimodule categories gives one of their
1-morphisms in the homotopy bicategory of the space of 1-morphisms. -/
theorem nonempty_adjunction_twoLabel {f : M ⟶ N} {f' : N ⟶ M} (adj : Bicategory.Adjunction f f') :
    Nonempty (Bicategory.Adjunction ((twoLabelFunctor P M N).obj f)
      ((twoLabelFunctor P N M).obj f')) := by
  let q : Fin 2 → FinBimodCat k C D := ![M, N]
  have hq : ∀ i, IsSemisimple (q i).carrier := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have : ∀ i j, Limits.HasKernels (q i ⟶ q j) := fun i j => hasKernels_hom hC hD
  have : ∀ i j, SplitMonoCategory (q i ⟶ q j) := fun i j => splitMonoCategory_hom hC hD
  exact (twoTransfer P q).nonempty_adjunction
    (fun i j => (exists_simpleBasis_functorCategory hC hD).some) (i₀ := 0) (j₀ := 1)
    (fun y a => FinBimodCat.exists_leftAdjoint_of_isSemisimple _) adj

/-- The 2-morphism of a bimodule functor between semisimple bimodule categories has adjoints. -/
theorem hasAdjointCells_twoPoint (g : M ⟶ N) :
    HasAdjointCells ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).cells 1) (twoPoint P g) := by
  obtain ⟨r, ⟨adj⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple g
  obtain ⟨l, ⟨adj'⟩⟩ := FinBimodCat.exists_leftAdjoint_of_isSemisimple g
  obtain ⟨a⟩ := nonempty_adjunction_twoLabel P hC hD adj
  obtain ⟨a'⟩ := nonempty_adjunction_twoLabel P hC hD adj'
  exact hasAdjointCells_twoFoldCell _ (P.two g) a a'

end

/-- A natural transformation of simplicial spaces at a point moved by two maps. -/
theorem app_map_map_eq {I : Type*} [Category I] {Y Z : I ⥤ SSet.{0}} (α : Y ⟶ Z) {a b c : I}
    (g : a ⟶ b) (h : b ⟶ c) {φ : (Y.obj a) _⦋0⦌} {z : (Z.obj a) _⦋0⦌}
    (e : (α.app a).app (op ⦋0⦌) φ = z) :
    (α.app c).app (op ⦋0⦌) ((Y.map h).app (op ⦋0⦌) ((Y.map g).app (op ⦋0⦌) φ)) =
      (Z.map h).app (op ⦋0⦌) ((Z.map g).app (op ⦋0⦌) z) := by
  subst e
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌) ((Y.map g).app (op ⦋0⦌) φ)) (α.naturality h)
  have h₂ := congrArg (fun t => t.app (op ⦋0⦌) φ) (α.naturality g)
  exact h₁.trans (congrArg ((Z.map h).app (op ⦋0⦌)) h₂)

/-- **The 2-morphisms between semisimple bimodule categories have adjoints.** -/
theorem hasAdjointCells_two (f : levelPoint ((A.obj (1 : ℕ)).cells 2) 1)
    (hf : ∀ i, edgeClass (𝟙 _) (twoEnd i) f ∈ separableEdges P) :
    HasAdjointCells ((A.obj (1 : ℕ)).cells 2) f := by
  let X := A.obj (1 : ℕ)
  choose C D M hC hD hM hMf using hf
  have hMf' : ∀ i, labelEdge P (M i) = SSet.π₀.mk ((X.map (twoEnd i).op).app (op ⦋0⦌) f) :=
    fun i => (hMf i).trans (congrArg SSet.π₀.mk (by rw [A.map_id]; rfl))
  let K : Fin 2 → SimplexCategory := (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)
  let f' : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌ :=
    (X.map (succIndexIso.hom.app (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f
  have hf' : mapPoint (succMap X) f' = f := by
    refine (congrArg (fun t => t.app (op ⦋0⦌) f) (X.map_comp
      (succIndexIso.hom.app (⦋1⦌, ⦋0⦌)).op (succIndexIso.inv.app (⦋1⦌, ⦋0⦌)).op)).symm.trans ?_
    rw [← op_comp, Iso.inv_hom_id_app, op_id, X.map_id]
    rfl
  have app : ∀ {p q r : Fin 3 → SimplexCategory} (u : p ⟶ q) (v : q ⟶ r)
      (z : (X.obj (op r)) _⦋0⦌), (X.map u.op).app (op ⦋0⦌) ((X.map v.op).app (op ⦋0⦌) z) =
        (X.map (u ≫ v).op).app (op ⦋0⦌) z := fun u v z => by
    rw [op_comp, X.map_comp]
    rfl
  let v : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, K) := fun _ => SimplexCategory.const _ _ 0
  obtain ⟨φ, hφ⟩ := exists_homSpace_point P.complete (x := P.obj (C 0)) (y := P.obj (D 0)) f' v
    fun i => by
      refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (X.map (endVertex i).op)) (hMf' 0)).symm.trans
        ((endVertex_edgeClassOf P.complete (oneClass P (M 0)) i).trans ?_))
      · rw [SSet.mapπ₀_mk]
        refine congrArg SSet.π₀.mk ((app _ _ f').trans ((app _ _ f).trans (Eq.trans ?_
          (app _ _ f).symm)))
        exact congrArg (fun w => (X.map (Quiver.Hom.op w)).app (op ⦋0⦌) f) (funext fun j => by
          fin_cases j <;> first | rfl | exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      · fin_cases i <;> rfl
  let Y := oneHom X (P.obj (C 0)) (P.obj (D 0))
  let ι := cellsMap 1 (TCPresentation.homSpaceArrow X (P.obj (C 0)) (P.obj (D 0))) ≫ succMap X
  have hι : mapPoint ι φ = f := (congrArg (mapPoint (succMap X)) hφ).trans hf'
  let a : Fin 2 → Y.Obj := fun j =>
    markObj Y (levelMap (W := Y.cells 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) φ)
  choose M' hM' using fun j => P.one_essSurj (a j)
  have ha : ∀ j, SSet.π₀.mk (X := Y.core) (P.one (M' j)) = SSet.π₀.mk (a j) := fun j =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_oneHom P _ _) _ _).1 (hM' j)
  have hlabel : ∀ j, labelEdge P (M' j) = labelEdge P (M j) := fun j => by
    refine ((congrArg (SSet.mapπ₀ (edgeLevelMap X)) ((arrowClass_homMk P.complete _).trans
      (π₀_mk_app_eq ((TCPresentation.homSpaceArrow X _ _).app (op (zeroIndex 2))) (ha j)))).trans
        (SSet.mapπ₀_mk _ _)).trans (Eq.trans (congrArg SSet.π₀.mk ?_) (hMf' j).symm)
    let ν := (cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
    let α := TCPresentation.homSpaceArrow X (P.obj (C 0)) (P.obj (D 0))
    have nat : (α.app (op (zeroIndex 2))).app (op ⦋0⦌) (a j) =
        ((X.curry _⦋1⦌).map (markIndexHom 0).op).app (op ⦋0⦌)
          (((X.curry _⦋1⦌).map ν.op).app (op ⦋0⦌) f') :=
      app_map_map_eq α ν.op (markIndexHom 0).op hφ
    refine (congrArg ((edgeLevelMap X).app (op ⦋0⦌)) nat).trans ((app _ _ _).trans
      ((app _ _ _).trans ((app _ _ f).trans ?_)))
    exact congrArg (fun w => (X.map (Quiver.Hom.op w)).app (op ⦋0⦌) f) (funext fun i => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  obtain ⟨p, hp⟩ := exists_twoFoldCell_eq
    (isCompleteNFoldSegal_oneHom P (C 0) (D 0)) φ
    (x := P.one (M' 0)) (y := P.one (M' 1)) fun i =>
      (ha i).symm.trans (congrArg SSet.π₀.mk (by fin_cases i <;> rfl))
  obtain ⟨g, hg⟩ := P.two_essSurj p
  have hc := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P _ _) _ _) _ _).1 hg
  have hsemi : ∀ j, IsSemisimple (M' j).carrier := fun j =>
    have := hM j
    isSemisimple_of_labelEdge_eq P (hC j).separable (hD j).separable (hC 0).separable
      (hD 0).separable (hlabel j)
  have := hsemi 0
  have := hsemi 1
  refine (hasAdjointCells_twoPoint P (hC 0).separable (hD 0).separable g).map ι |>.congr ?_
  refine Eq.trans ?_ ((congrArg SSet.π₀.mk (congrArg (mapPoint ι) hp)).trans
    (congrArg SSet.π₀.mk hι))
  exact π₀_mk_app_eq ((ι.app (op ⦋1⦌)).app (op ⦋0⦌)) (π₀_twoFoldCell_eq _ hc)

end FusionFieldTheory.Dualizable
