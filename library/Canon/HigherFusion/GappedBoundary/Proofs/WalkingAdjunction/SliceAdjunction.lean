import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentLocality
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CellExtraction
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.RowHomotopies
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines

/-!
# Adjunctions of slices from adjunction cells

In an injectively fibrant complete 2-fold Segal space a 1-morphism with a right adjoint up to
paths is, up to paths, the value at the point of the left adjoint of an adjunction over the base
between the slices at its ends: the nerve of the two slices reflects the adjunction, and there it
is presented with exact sides.

## Main results

* `HigherFusion.exists_adjunctionOver_slices`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherFusion

open Canon HigherCat HigherCat.Bridge Condensation

/-- One entry is the same as multi-indices with one entry. -/
def constIndexEquiv : SimplexCategory ≌ (Fin 1 → SimplexCategory) where
  functor := constIndex
  inverse := Pi.eval (fun _ : Fin 1 => SimplexCategory) 0
  unitIso := Iso.refl _
  counitIso := NatIso.pi' fun j => eqToIso (by rw [Subsingleton.elim j 0]; rfl)
  functor_unitIso_comp a := by
    funext j
    obtain rfl := Subsingleton.elim j 0
    exact Category.id_comp (𝟙 a)

/-- The indices in one direction are the constant ones. -/
def sliceFunctorConstIso (k : Fin 1 → SimplexCategory) : sliceFunctor 0 k ≅ constIndex :=
  NatIso.pi' (Fin.cases (Iso.refl _) fun j => j.elim0)

instance isIso_planeToCellIndex (p : SimplexCategory × SimplexCategory) :
    IsIso (planeToCellIndex p) :=
  (isIso_pi_iff _).2 fun i => by
    induction i using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 p.1))
    | succ i =>
      obtain rfl := Subsingleton.elim i 0
      exact inferInstanceAs (IsIso (𝟙 p.2))

/-- Paths in a simplicial set have constant label. -/
theorem labelOf_eq_of_π₀_mk_eq {Z : SimplicialObject SSet.{0}} {T : Type}
    (lab : Z ⟶ Bridge.discreteSpace T) {x x' : (Z _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') : labelOf lab x = labelOf lab x' := by
  have e := congrArg (fun c => π₀DiscreteEquiv T (SSet.mapπ₀ (lab.app (op ⦋0⦌)) c)) h
  simp only [SSet.mapπ₀_mk] at e
  exact e

/-- The class of the image of a point under a composite. -/
theorem π₀_mk_app_of_comp {W H X : SSet.{0}} {a : W ⟶ H} {b : H ⟶ X} {q : W ⟶ X}
    (hq : a ≫ b = q) {c : W _⦋0⦌} {w : H _⦋0⦌}
    (h : SSet.mapπ₀ a (SSet.π₀.mk c) = SSet.π₀.mk w) :
    SSet.π₀.mk (q.app (op ⦋0⦌) c) = SSet.π₀.mk (b.app (op ⦋0⦌) w) := by
  subst hq
  have := congrArg (SSet.mapπ₀ b) h
  simp only [SSet.mapπ₀_mk] at this
  exact this

/-- Every arrow between two objects is, up to paths, the value at the point of a map of slices. -/
theorem exists_pointEval_mk_eq {n : ℕ} {B : MultiSimplicialSpace.{0} (n + 1)}
    (hB : IsInjectivelyFibrant B) (hS : IsNUpleSegal (n := n + 1) B)
    (u p : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (k : (MultiSimplex n)ᵒᵖ)
    (e : (((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋1⦌)).obj k) _⦋0⦌)
    (he : SSet.const (X := Δ[0]) e ≫
      CartesianMonoidalCategory.lift
        (((NUpleSimplicialSpace.curry (n := n) B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
        (((NUpleSimplicialSpace.curry (n := n) B).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k) =
      𝟙 Δ[0] ≫ CartesianMonoidalCategory.lift
        ((NUpleSimplicialSpace.objPoint (n := n) B u).app k)
        ((NUpleSimplicialSpace.objPoint (n := n) B p).app k)) :
    ∃ l₀ : ((mapsAlongLevels (sliceOver B u) (sliceOver B p)).obj k) _⦋0⦌,
      SSet.π₀.mk (((sliceInclusion B p).app k).app (op ⦋0⦌)
        (((pointEval B u (sliceOver B p)).app k).app (op ⦋0⦌) l₀)) = SSet.π₀.mk e := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_sliceArrow u p hB hS k).bijective_mapπ₀.2
    (SSet.π₀.mk ((hoPullback.lift he).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨l₀, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨l₀, ?_⟩
  have h₁ : (sliceArrow B u p).app k ≫ hoPullback.fst _ _ =
      (pointEval B u (sliceOver B p) ≫ sliceInclusion B p).app k :=
    hoPullback.lift_fst (NatTrans.congr_app (pointEval_sliceInclusion_ends B u p) k)
  have h₂ := hoPullback.lift_fst he
  exact (π₀_mk_app_of_comp h₁ hc).trans (congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom
    (NatTrans.congr_app h₂ (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)).trans
      (const_app_vertex _ _)))

/-- A map which is a levelwise weak equivalence on spaces of arrows. -/
def IsArrowEquivalence {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (s : X ⟶ Y) : Prop :=
  ∀ p q k, HigherCat.IsWeakEquivalence ((NUpleSimplicialSpace.homSpaceMap (n := n) s p q).app k)

/-- The map from the nerve of slices is a weak equivalence on spaces of arrows. -/
theorem isArrowEquivalence_sliceNerveMap {n : ℕ}
    {B : MultiSimplicialSpace.{0} (n + 1)} (hB : IsInjectivelyFibrant B)
    (hS : IsNUpleSegal (n := n + 1) B) {ι : Type} (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) :
    IsArrowEquivalence (n := n) (sliceNerveMap B y) := fun a b k => by
  obtain ⟨i, rfl⟩ := exists_enrichedNerveObj_eq a
  obtain ⟨j, rfl⟩ := exists_enrichedNerveObj_eq b
  refine isWeakEquivalence_homSpaceMap_enrichedNerve (sliceNerveMap B y) i j k ?_
  have key : ∀ {a b : NUpleSimplicialSpace.Obj (n := n + 1) B}
      (ha : NUpleSimplicialSpace.objMap (sliceNerveMap B y) (enrichedNerveObj i) = a)
      (hb : NUpleSimplicialSpace.objMap (sliceNerveMap B y) (enrichedNerveObj j) = b),
      HigherCat.IsWeakEquivalence ((homToHomSpace i j ≫
        NUpleSimplicialSpace.homSpaceMapOfEq (sliceNerveMap B y) ha hb).app k) →
      HigherCat.IsWeakEquivalence ((homToHomSpace i j ≫ NUpleSimplicialSpace.homSpaceMap
        (sliceNerveMap B y) (enrichedNerveObj i) (enrichedNerveObj j)).app k) := by
    rintro _ _ rfl rfl h
    exact h
  refine key (objMap_sliceNerveMap y i) (objMap_sliceNerveMap y j) ?_
  rw [homToHomSpace_sliceNerveMap]
  exact isWeakEquivalence_sliceArrow (y i) (y j) hB hS k

variable {B : MultiSimplicialSpace.{0} 2}

/-- The slice nerve takes a single map to the arrow at its value at the point. -/
theorem sliceNerveMap_app_mk₁ {ι : Type} (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
    {k : (MultiSimplex 1)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {i j : LevelCat (FamilyOver (slices (B := B) y)) k l} (f : i ⟶ j) :
    ((sliceNerveMap B y).app (op (consIndex 1 k))).app l (ComposableArrows.mk₁ f) =
      ((sliceInclusion B (y j)).app k).app l
        (((pointEval B (y i) (sliceOver B (y j))).app k).app l f) := by
  change act B (relabelIndex (op (consIndex 1 k)))
      (chainSimplex B k l 1 (ComposableArrows.mk₁ f)).1 =
    act B (consShift 0 k) (((pointEval B (y i) (sliceOver B (y j))).app k).app l f).1
  refine (congrArg (act B _) (chainSimplex_one y f)).trans ((act_comp B _ _ _).trans
    (Eq.trans ?_ (congrArg (fun t => act B (consShift 0 k) t.1) (pointEval_app_eq y f)).symm))
  refine congrArg (fun g => act B g _) (funext fun m => ?_)
  induction m using Fin.cases with
  | zero => exact Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))
  | succ m => exact Category.id_comp (𝟙 (k.unop m))

/-- The value at the point of the map over the base of a morphism. -/
theorem rowMap_slicePoint {ι : Type} (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
    {i j : FamilyOver (slices (B := B) y)} (g : ((homRow i j) _⦋0⦌) _⦋0⦌) :
    ((rowMap g).left.app (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))).app (op ⦋0⦌)
        (⟨degenerateAt B (y i) _ _, fun _ h _ => degenerateAt_map B (y i) h.op _⟩ :
          ((slice B (y i)).obj (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))) _⦋0⦌) =
      ((pointEval B (y i) (sliceOver B (y j))).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌) g := by
  refine Eq.trans ?_ (pointEval_app_eq y
    (i := (i : LevelCat (FamilyOver (slices (B := B) y)) (op (constIndex.obj ⦋0⦌)) (op ⦋0⦌)))
    (j := j) g).symm
  refine congrArg ((g.1.app _).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext
    (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun m => ?_))) (degreeZero_ext _ _)))
  induction m using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ m => exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The object of the base at an end of an edge in the first direction. -/
abbrev sliceEdgeEnd (f : (B.obj (op (consIndex 1 (op (constIndex.obj ⦋0⦌))))) _⦋0⦌) (v : Fin 2) :
    (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌ :=
  (B.map (Quiver.Hom.op (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      (fun _ => 𝟙 (⦋0⦌ : SimplexCategory)) :
    (fun _ : Fin 2 => (⦋0⦌ : SimplexCategory)) ⟶
      consIndex 1 (op (constIndex.obj ⦋0⦌))))).app (op ⦋0⦌) f

/-- An edge of the plane of chains, as a cell of the nerve. -/
noncomputable def planeCell {C : Type} [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C]
    (x : ((chainPlane C _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    levelPoint (NUpleSimplicialSpace.cells 1 (enrichedNerve (n := 1) C)) 1 :=
  ((enrichedNerve (n := 1) C).map (inv (planeToCellIndex (⦋1⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

theorem mapPoint_cellsToPlane_planeCell {C : Type}
    [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C] (x : ((chainPlane C _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    mapPoint (cellsToPlane C) (planeCell x) = x := by
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((enrichedNerve (n := 1) C).map_comp (inv (planeToCellIndex (⦋1⦌, ⦋0⦌))).op
      (planeToCellIndex (⦋1⦌, ⦋0⦌)).op) (op ⦋0⦌)) x).symm).trans ?_
  rw [← op_comp, IsIso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The class of a cell of the base is that of the image of an edge of the plane over it. -/
theorem π₀_mk_mapPoint_planeCell {C : Type} [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C]
    (s : enrichedNerve (n := 1) C ⟶ B)
    (x : ((chainPlane C _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 1)
    (h : SSet.π₀.mk ((s.app (op (consIndex 1 (op (constIndex.obj ⦋0⦌))))).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f)) :
    SSet.π₀.mk f = SSet.π₀.mk (mapPoint (cellsMap 1 s) (planeCell x)) := by
  have := congrArg (SSet.mapπ₀ (B.map (inv (planeToCellIndex (⦋1⦌, ⦋0⦌))).op)) h
  simp only [SSet.mapπ₀_mk] at this
  refine Eq.trans ?_ (this.symm.trans (congrArg SSet.π₀.mk ?_))
  · refine congrArg SSet.π₀.mk (Eq.symm ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (B.map_comp (planeToCellIndex (⦋1⦌, ⦋0⦌)).op
        (inv (planeToCellIndex (⦋1⦌, ⦋0⦌))).op) (op ⦋0⦌)) f).symm.trans ?_))
    rw [← op_comp, IsIso.inv_hom_id, op_id, B.map_id]
    rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (s.naturality (inv (planeToCellIndex (⦋1⦌, ⦋0⦌))).op) (op ⦋0⦌)) x).symm

/-- An adjunction cell has a unit and a counit. -/
theorem unitCounitCell_of_isAdjunctionCell {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {ω : levelPoint Y 4} (h : AdmitsAdjoints.IsAdjunctionCell Y ω) : UnitCounitCell Y ω :=
  h

/-- A morphism as an edge of the plane of chains. -/
def rowChain {C : Type} [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C] {a b : C}
    (l : ((homRow a b) _⦋0⦌) _⦋0⦌) : ((chainPlane C _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₁
    (X₀ := levelObj (k := constIndex.op.obj (op ⦋0⦌)) (l := op ⦋0⦌) a) (X₁ := levelObj b) l

/-- A map out of a nerve, on the edges of the plane of chains. -/
def planeEdgeMap {C : Type} [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C]
    (s : enrichedNerve (n := 1) C ⟶ B) :
    (chainPlane C _⦋1⦌) _⦋0⦌ ⟶ B.obj (op (consIndex 1 (op (constIndex.obj ⦋0⦌)))) :=
  s.app (op (consIndex 1 (op (constIndex.obj ⦋0⦌))))

/-- An adjunction cell of the base over a morphism of a category mapping to it is an adjunction of
the category. -/
theorem exists_strictAdjunction_over {C : Type} [EnrichedCategory (NUpleSimplicialSpace.{0} 1) C]
    (hS : ∀ a b : C, IsSegalSpace (homRow a b))
    (hf : ∀ a b : C, IsInjectivelyFibrant (homRow a b))
    (hN : IsNFoldSegal (enrichedNerve (n := 1) C)) (hc : IsCompleteNFoldSegal (n := 2) B)
    (s : enrichedNerve (n := 1) C ⟶ B)
    (hw : IsArrowEquivalence (n := 0 + 1) s)
    {a b : C} (l₀ : ((homRow a b) _⦋0⦌) _⦋0⦌)
    {f : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 1}
    {ω : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells 1 (N := 2) B) ω)
    (e : SSet.π₀.mk (edgeOf _ ω 1 2) = SSet.π₀.mk f)
    (hl₀ : SSet.π₀.mk ((planeEdgeMap s).app (op ⦋0⦌) (rowChain l₀)) =
      SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f)) :
    ∃ (l : ((homRow a b) _⦋0⦌) _⦋0⦌) (r : ((homRow b a) _⦋0⦌) _⦋0⦌),
      Nonempty (StrictAdjunction l r) ∧
        SSet.π₀.mk ((planeEdgeMap s).app (op ⦋0⦌) (rowChain l)) =
          SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f) := by
  obtain ⟨z, hz, hz₁₂, -⟩ := CobordismGeneral.Algebras.exists_isAdjunctionCell_right_of_map
    (n := 0) s hN hc hw (planeCell (rowChain l₀)) hω
    (e.trans (π₀_mk_mapPoint_planeCell s (rowChain l₀) f hl₀))
  have hplane : UnitCounitCell (chainPlane C) (mapPoint (cellsToPlane C) z) :=
    (unitCounitCell_of_isAdjunctionCell hz).map (cellsToPlane C)
  have hedge : SSet.π₀.mk (edgeOf (chainPlane C) (mapPoint (cellsToPlane C) z) 1 2) =
      SSet.π₀.mk (rowChain l₀) := by
    rw [π₀_mk_edgeOf_map, hz₁₂, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (mapPoint_cellsToPlane_planeCell _)
  have hlab := labelOf_eq_of_π₀_mk_eq (planeLabel (C := C) 1) hedge
  obtain ⟨l, r, hA, hl⟩ := exists_strictAdjunction_of_cell (a := a) (b := b) hS hf hplane
    (congrFun hlab 0) (congrFun hlab 1)
  rw [hl] at hedge
  exact ⟨l, r, hA, ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (planeEdgeMap s))
    hedge).trans (SSet.mapπ₀_mk _ _))).trans hl₀⟩

section Slices

variable (hB : IsInjectivelyFibrant B) (hc : IsCompleteNFoldSegal (n := 2) B)
  {ι : Type} (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

include hB hc

theorem isSegalSpace_homRow_slices (a b : FamilyOver (slices (B := B) y)) :
    IsSegalSpace (homRow a b) :=
  IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op
    (sliceFunctorConstIso (fun _ => ⦋0⦌)).symm) (enrichedHom (n := 1) a b))
      ((isNFoldSegal_mapsAlongLevels_slice (y a) (y b) hB hc.1.1 hc.1).1 0 _)

omit hc in
theorem isInjectivelyFibrant_homRow_slices (a b : FamilyOver (slices (B := B) y)) :
    IsInjectivelyFibrant (homRow a b) :=
  (isInjectivelyFibrant_mapsAlongLevels (x := slices (B := B) y a)
    (isInjectiveFibration_sliceProj B (y b) hB)).comp_equivalence constIndexEquiv.op

theorem isNFoldSegal_sliceNerve :
    IsNFoldSegal (enrichedNerve (n := 1) (FamilyOver (slices (B := B) y))) :=
  isNFoldSegal_enrichedNerve
    (fun a b k => kanComplex_mapsAlongLevels_obj (x := slices (B := B) y a)
      (isInjectiveFibration_sliceProj B (y b) hB) hB k)
    fun a b => isNFoldSegal_mapsAlongLevels_slice (y a) (y b) hB hc.1.1 hc.1

omit hB hc in
theorem planeEdgeMap_sliceNerveMap {a b : FamilyOver (slices (B := B) y)}
    (l : ((homRow a b) _⦋0⦌) _⦋0⦌) :
    (planeEdgeMap (sliceNerveMap B y)).app (op ⦋0⦌) (rowChain l) =
      ((sliceInclusion B (y b)).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌)
        (((pointEval B (y a) (sliceOver B (y b))).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌) l) :=
  sliceNerveMap_app_mk₁ y
    (i := levelObj (C := FamilyOver (slices (B := B) y)) (k := op (constIndex.obj ⦋0⦌))
      (l := op ⦋0⦌) a) (j := levelObj b) l

/-- An adjunction cell of the base over a map of slices is an adjunction of the slices. -/
theorem exists_adjunctionOver_map_slices {a b : FamilyOver (slices (B := B) y)}
    {u p : (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌} (hu : y a = u) (hp : y b = p)
    (l₀ : ((mapsAlongLevels (sliceOver B u) (sliceOver B p)).obj
      (op (constIndex.obj ⦋0⦌))) _⦋0⦌)
    {f : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 1}
    {ω : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells 1 (N := 2) B) ω)
    (e : SSet.π₀.mk (edgeOf _ ω 1 2) = SSet.π₀.mk f)
    (hl₀ : SSet.π₀.mk (((sliceInclusion B p).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌)
        (((pointEval B u (sliceOver B p)).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌) l₀)) =
      SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f)) :
    ∃ A : AdjunctionOver (sliceOver B u) (sliceOver B p),
      SSet.π₀.mk (((sliceInclusion B p).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌)
          ((A.left.left.app (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))).app (op ⦋0⦌)
            (⟨degenerateAt B u _ _, fun _ h _ => degenerateAt_map B u h.op _⟩ :
              ((slice B u).obj (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))) _⦋0⦌))) =
        SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f) := by
  subst hu hp
  obtain ⟨l, r, ⟨S⟩, hl⟩ := exists_strictAdjunction_over (isSegalSpace_homRow_slices hB hc y)
    (isInjectivelyFibrant_homRow_slices hB y) (isNFoldSegal_sliceNerve hB hc y) hc
    (sliceNerveMap B y) (isArrowEquivalence_sliceNerveMap (n := 1) hB hc.1.1 y)
    (a := a) (b := b) l₀ hω e
    ((congrArg SSet.π₀.mk (planeEdgeMap_sliceNerveMap y l₀)).trans hl₀)
  exact ⟨S.toAdjunctionOver,
    (congrArg SSet.π₀.mk (congrArg
      (((sliceInclusion B (y b)).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌))
        (rowMap_slicePoint y l))).trans
          ((congrArg SSet.π₀.mk (planeEdgeMap_sliceNerveMap y l)).symm.trans hl)⟩

end Slices

variable (hB : IsInjectivelyFibrant B) (hc : IsCompleteNFoldSegal (n := 2) B)

include hB hc

/-- **A left adjoint is the value at the point of the left adjoint of an adjunction of slices.** -/
theorem exists_adjunctionOver_slices {f : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 1}
    {ω : levelPoint (NUpleSimplicialSpace.cells 1 (N := 2) B) 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells 1 (N := 2) B) ω)
    (e : SSet.π₀.mk (edgeOf _ ω 1 2) = SSet.π₀.mk f) :
    ∃ (u p : (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌)
      (A : AdjunctionOver (sliceOver B u) (sliceOver B p)),
      SSet.π₀.mk (((sliceInclusion B p).app (op (constIndex.obj ⦋0⦌))).app (op ⦋0⦌)
          ((A.left.left.app (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))).app (op ⦋0⦌)
            (⟨degenerateAt B u _ _, fun _ h _ => degenerateAt_map B u h.op _⟩ :
              ((slice B u).obj (op (consIndex 0 (op (constIndex.obj ⦋0⦌))))) _⦋0⦌))) =
        SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f) := by
  let k₀ : (MultiSimplex 1)ᵒᵖ := op (constIndex.obj ⦋0⦌)
  let f' : (B.obj (op (consIndex 1 k₀))) _⦋0⦌ :=
    (B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f
  let u := sliceEdgeEnd f' 0
  let p := sliceEdgeEnd f' 1
  let y : Fin 2 → (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌ := ![u, p]
  have hend : ∀ v : Fin 2,
      SSet.const ((((NUpleSimplicialSpace.curry (n := 1) B).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k₀).app (op ⦋0⦌) f') =
        (NUpleSimplicialSpace.objPoint (n := 1) B (sliceEdgeEnd f' v)).app k₀ := fun v => by
    let E : (fun _ : Fin 2 => (⦋0⦌ : SimplexCategory)) ⟶ consIndex 1 k₀ :=
      Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (fun _ => 𝟙 (⦋0⦌ : SimplexCategory))
    refine congrArg SSet.const (Eq.trans
      (congrArg (fun g : consIndex 0 k₀ ⟶ consIndex 1 k₀ => (B.map g.op).app (op ⦋0⦌) f')
        (show (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 k₀.unop) :
            ((⦋0⦌, k₀.unop) : SimplexCategory × MultiSimplex 1) ⟶ (⦋1⦌, k₀.unop)) =
          toZero (consIndex 0 k₀) ≫ E from funext fun m => ?_))
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (B.map_comp E.op (toZero (consIndex 0 k₀)).op) (op ⦋0⦌)) f'))
    induction m using Fin.cases with
    | zero =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
    | succ m => exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hw : SSet.const (X := Δ[0]) f' ≫
      CartesianMonoidalCategory.lift
        (((NUpleSimplicialSpace.curry (n := 1) B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k₀)
        (((NUpleSimplicialSpace.curry (n := 1) B).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k₀) =
      𝟙 Δ[0] ≫ CartesianMonoidalCategory.lift
        ((NUpleSimplicialSpace.objPoint (n := 1) B u).app k₀)
        ((NUpleSimplicialSpace.objPoint (n := 1) B p).app k₀) := by
    exact (CartesianMonoidalCategory.comp_lift _ _ _).trans ((congrArg₂ _
      ((SSet.const_comp _ _).trans (hend 0)) ((SSet.const_comp _ _).trans (hend 1))).trans
        (Category.id_comp _).symm)
  obtain ⟨l₀, hl₀⟩ := exists_pointEval_mk_eq hB hc.1.1 u p k₀ f' hw
  exact ⟨u, p, exists_adjunctionOver_map_slices hB hc y (a := (0 : Fin 2)) (b := (1 : Fin 2))
    rfl rfl l₀ hω e hl₀⟩

end HigherFusion
