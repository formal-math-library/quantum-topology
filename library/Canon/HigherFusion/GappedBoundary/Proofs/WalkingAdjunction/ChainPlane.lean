import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.HigherCat.Adjoints
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.HomRows
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace

/-!
# The plane of chains

The first two directions of the nerve of a category enriched in simplicial spaces are chains of
morphisms.  A chain knows its objects, and the chains of one morphism between two given objects
project to the morphisms between them.

## Main definitions

* `HigherFusion.chainPlane`: the bisimplicial space of chains.
* `HigherFusion.cellsToPlane`: the cells of the nerve are chains.
* `HigherFusion.planeLabel`: the objects of a chain.
* `HigherFusion.rowProj`: the projection of chains of one morphism to the morphisms.

## Main results

* `HigherFusion.map_eq_map_of_label`: an arrow only sees maps on its component.
* `HigherFusion.label_src_eq_tgt`: arrows join chains with the same objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

section Labels

variable {Z Z' : SimplicialObject SSet.{u}} {T : Type u}
  (lab : Z ⟶ Bridge.discreteSpace T)

/-- The label of a point. -/
abbrev labelOf {k : SimplexCategoryᵒᵖ} {l : SimplexCategoryᵒᵖ} (x : (Z.obj k).obj l) : T :=
  (lab.app k).app l x

/-- A path has constant label. -/
theorem labelOf_path (p : Δ[1] ⟶ Z _⦋0⦌) (i : Fin 2) {x : (Z _⦋0⦌) _⦋0⦌}
    (hp : intervalVertex i ≫ p = SSet.const x) (l : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet).obj l) :
    labelOf lab (p.app l s) = labelOf lab x := by
  have h : p ≫ lab.app (op ⦋0⦌) = SSet.const (Y := discrete.obj T) (labelOf lab x) := by
    refine discrete_hom_ext fun y => ?_
    refine Eq.trans (congrArg (discreteHomEquiv (p ≫ lab.app (op ⦋0⦌)))
      (Subsingleton.elim (SSet.π₀.mk y)
        (SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex i))))) ?_
    refine Eq.trans ?_ (const_app_vertex (Z := discrete.obj T) (labelOf lab x) y).symm
    change (lab.app (op ⦋0⦌)).app _ (p.app _ (SSet.yonedaEquiv (intervalVertex i))) = _
    rw [← SSet.yonedaEquiv_comp, hp, SSet.yonedaEquiv_const]
  exact congrArg (fun φ => φ.app l s) h

/-- The two ends of an arrow have the same label. -/
theorem label_src_eq_tgt (u : HoArrow Z) : labelOf lab u.src = labelOf lab u.tgt := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, -⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm k)
  have ex := (labelOf_path lab p 0 hp₀ _ (SSet.yonedaEquiv (intervalVertex 0))).symm.trans
    (labelOf_path lab p 1 hp₁ _ _)
  have ey := (labelOf_path lab q 0 hq₀ _ (SSet.yonedaEquiv (intervalVertex 0))).symm.trans
    (labelOf_path lab q 1 hq₁ _ _)
  refine ex.symm.trans (Eq.trans ?_ ey)
  have hv : ∀ v : Fin 2,
      labelOf lab ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e) =
        labelOf lab e := fun v =>
    congrArg (fun f => f.app (op ⦋0⦌) e) (lab.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
  exact (hv 0).trans (hv 1).symm

/-- **An arrow only sees maps on the simplices with the label of its source.** -/
theorem map_eq_map_of_label (f g : Z ⟶ Z') (t : T)
    (h : ∀ k l (x : (Z.obj k).obj l), labelOf lab x = t → (f.app k).app l x = (g.app k).app l x)
    (u : HoArrow Z) (hu : labelOf lab u.src = t) : u.map f = u.map g := by
  have ht : labelOf lab u.tgt = t := (label_src_eq_tgt lab u).symm.trans hu
  obtain ⟨x, y, c⟩ := u
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, hk⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm k)
  obtain rfl := SSet.yonedaEquiv.symm_apply_eq.1 hk
  have hp : p ≫ f.app (op ⦋0⦌) = p ≫ g.app (op ⦋0⦌) := SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun s => h _ _ _ ((labelOf_path lab p 1 hp₁ l s).trans hu)
  have hq : q ≫ f.app (op ⦋0⦌) = q ≫ g.app (op ⦋0⦌) := SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun s => h _ _ _ ((labelOf_path lab q 1 hq₁ l s).trans ht)
  have he : labelOf lab e = t := by
    refine Eq.trans ?_ (((labelOf_path lab p 0 hp₀ _
      (SSet.yonedaEquiv (intervalVertex 0))).symm.trans (labelOf_path lab p 1 hp₁ _ _)).trans hu)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) e)
      (lab.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm
  rw [HoArrow.map_mk_pathPoint (f := f) rfl rfl e p q hp₀ hp₁ hq₀ hq₁,
    HoArrow.map_mk_pathPoint (f := g) (h _ _ x hu).symm (h _ _ y ht).symm e p q hp₀ hp₁ hq₀ hq₁]
  exact congrArg (fun φ => (⟨_, _, SSet.π₀.mk (SSet.yonedaEquiv φ)⟩ : HoArrow Z'))
    (mapSpace.pathPoint_ext (h _ _ e he) hp hq _ _ _ _ _ _ _ _)

end Labels

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} 1) C]

variable (C) in
/-- The bisimplicial space of chains of morphisms. -/
abbrev chainPlane : SimplicialObject (SimplicialObject SSet.{u}) :=
  enrichedChainsObject (n := 1) C ⋙ (Functor.whiskeringLeft _ _ _).obj constIndex.op

/-- The multi-index of a pair, as that of the cells. -/
def planeToCellIndex (p : SimplexCategory × SimplexCategory) :
    (consFunctor 1).obj (p.1, constIndex.obj p.2) ⟶ (cellIndexFunctor 1 2).obj p :=
  Fin.cases (𝟙 p.1) fun i => Fin.cases (𝟙 p.2) finZeroElim i

theorem planeToCellIndex_naturality {p p' : SimplexCategory × SimplexCategory} (f : p ⟶ p') :
    (consFunctor 1).map ((f.1, constIndex.map f.2) :
        (p.1, constIndex.obj p.2) ⟶ (p'.1, constIndex.obj p'.2)) ≫ planeToCellIndex p' =
      planeToCellIndex p ≫ (cellIndexFunctor 1 2).map f := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ finZeroElim i) i
  · change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
    simp
  · change f.2 ≫ 𝟙 _ = 𝟙 _ ≫ f.2
    simp

/-- The structure maps of the nerve at the indices of the plane. -/
theorem enrichedNerve_map_planeIndex {p p' : SimplexCategory × SimplexCategory} (f : p ⟶ p') :
    (enrichedNerve (n := 1) C).map ((consFunctor 1).map ((f.1, constIndex.map f.2) :
        (p.1, constIndex.obj p.2) ⟶ (p'.1, constIndex.obj p'.2))).op =
      ((enrichedChainsObject (n := 1) C).map f.1.op).app (op (constIndex.obj p'.2)) ≫
        ((enrichedChainsObject (n := 1) C).obj (op p.1)).map (constIndex.map f.2).op :=
  rfl

/-- The structure maps of the cells, on chains. -/
theorem cellMap_comp_planeToCellIndex {p p' : SimplexCategory × SimplexCategory} (f : p ⟶ p') :
    (enrichedNerve (n := 1) C).map ((cellIndexFunctor 1 2).map f).op ≫
        (enrichedNerve (n := 1) C).map (planeToCellIndex p).op =
      (enrichedNerve (n := 1) C).map (planeToCellIndex p').op ≫
        ((enrichedChainsObject (n := 1) C).map f.1.op).app (op (constIndex.obj p'.2)) ≫
          ((enrichedChainsObject (n := 1) C).obj (op p.1)).map (constIndex.map f.2).op := by
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp _) (enrichedNerve_map_planeIndex f))
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, planeToCellIndex_naturality]

variable (C) in
/-- **The cells of the nerve are chains.** -/
def cellsToPlane : NUpleSimplicialSpace.cells 1 (enrichedNerve (n := 1) C) ⟶ chainPlane C where
  app A :=
    { app := fun K => (enrichedNerve (n := 1) C).map (planeToCellIndex (A.unop, K.unop)).op
      naturality := fun K K' ψ => by
        refine (cellMap_comp_planeToCellIndex
          ((𝟙 A.unop, ψ.unop) : (A.unop, K'.unop) ⟶ (A.unop, K.unop))).trans ?_
        refine congrArg (CategoryStruct.comp _) ?_
        change ((enrichedChainsObject (n := 1) C).map (𝟙 A)).app _ ≫ _ = _
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _ }
  naturality A A' θ := NatTrans.ext (funext fun K => by
    refine (cellMap_comp_planeToCellIndex
      ((θ.unop, 𝟙 K.unop) : (A'.unop, K.unop) ⟶ (A.unop, K.unop))).trans ?_
    refine congrArg (CategoryStruct.comp _) ?_
    have e : (constIndex.map (𝟙 K.unop)).op = 𝟙 (op (constIndex.obj K.unop)) :=
      congrArg Quiver.Hom.op (constIndex.map_id _)
    rw [e, CategoryTheory.Functor.map_id]
    exact Category.comp_id _)

/-- The objects of a chain. -/
def planeLabel (m : ℕ) : (chainPlane C) _⦋m⦌ ⟶ Bridge.discreteSpace (Fin (m + 1) → C) where
  app k :=
    { app := fun l => ↾fun (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) m)
        i => s.obj i
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

section Projection

/-- An object, at an index and a degree. -/
abbrev levelObj (a : C) {k : (Fin 1 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} :
    LevelCat C k l :=
  a

open Classical in
/-- **The projection** of chains of one morphism to the morphisms between two objects, sending
the other chains to a given morphism. -/
noncomputable def rowProj (a b : C) (pt : ((homRow a b) _⦋0⦌) _⦋0⦌) :
    (chainPlane C) _⦋1⦌ ⟶ homRow a b where
  app k :=
    { app := fun l => ↾fun (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1) =>
        if h : s.obj 0 = a ∧ s.obj 1 = b then
          eqToHom (X := levelObj a) h.1.symm ≫ s.map' 0 1 ≫
            eqToHom (Y := levelObj b) h.2
        else ((homRow a b).map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app l
          (((homRow a b) _⦋0⦌).map (SimplexCategory.const l.unop ⦋0⦌ 0).op pt)
      naturality := fun l l' ψ => ConcreteCategory.hom_ext _ _ fun s => by
        let F := LevelCat.map (C := C) (𝟙 (constIndex.op.obj k)) ψ
        have hF : ∀ {x y : LevelCat C (constIndex.op.obj k) l} (f : x ⟶ y),
            F.map f = ((homRow (C := C) x y).obj k).map ψ f := fun f => by
          change ((enrichedHom (n := 1) _ _).map (𝟙 _)).app l' _ = _
          rw [CategoryTheory.Functor.map_id]
          rfl
        by_cases h : (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1).obj 0 = a ∧
            (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1).obj 1 = b
        · refine (dif_pos h).trans (Eq.trans ?_
            (congrArg (((homRow a b).obj k).map ψ) (dif_pos h).symm))
          refine Eq.trans ?_ (hF (x := a) (y := b) _)
          exact ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map F _)
            ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl (eqToHom_map F _))))).symm
        · refine (dif_neg h).trans (Eq.trans ?_
            (congrArg (((homRow a b).obj k).map ψ) (dif_neg h).symm))
          exact (congrArg (((homRow a b).map _).app l')
              (((Functor.map_comp_apply _ _ _ _).symm.trans
            (congrArg (fun t => ((homRow a b) _⦋0⦌).map t pt) (Quiver.Hom.unop_inj
              (SimplexCategory.isTerminalZero.hom_ext _ _)))))).symm.trans
                (NatTrans.naturality_apply ((homRow a b).map _) ψ _) }
  naturality k k' φ := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => by
    let F := LevelCat.map (C := C) (constIndex.op.map φ) (𝟙 l)
    have hF : ∀ {x y : LevelCat C (constIndex.op.obj k) l} (f : x ⟶ y),
        F.map f = ((homRow (C := C) x y).map φ).app l f := fun f => by
      change ((enrichedHom (n := 1) _ _).map _).app l _ = _
      rw [CategoryTheory.Functor.map_id]
      rfl
    by_cases h : (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1).obj 0 = a ∧
        (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1).obj 1 = b
    · refine (dif_pos h).trans (Eq.trans ?_
        (congrArg (((homRow a b).map φ).app l) (dif_pos h).symm))
      refine Eq.trans ?_ (hF (x := a) (y := b) _)
      exact ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map F _)
        ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl (eqToHom_map F _))))).symm
    · refine (dif_neg h).trans (Eq.trans ?_
        (congrArg (((homRow a b).map φ).app l) (dif_neg h).symm))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((homRow a b).map_comp (SimplexCategory.const k.unop ⦋0⦌ 0).op φ) l) _)
      exact congrArg (fun t => ((homRow a b).map t).app l
        (((homRow a b) _⦋0⦌).map (SimplexCategory.const l.unop ⦋0⦌ 0).op pt))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The projection of a chain between the objects. -/
theorem rowProj_eq {a b : C} (pt : ((homRow a b) _⦋0⦌) _⦋0⦌) {k l : SimplexCategoryᵒᵖ}
    (s : ComposableArrows (LevelCat C (constIndex.op.obj k) l) 1) (h₀ : s.obj 0 = a)
    (h₁ : s.obj 1 = b) : ((rowProj a b pt).app k).app l s =
      eqToHom (X := levelObj a) h₀.symm ≫ s.map' 0 1 ≫
        eqToHom (Y := levelObj b) h₁ :=
  dif_pos ⟨h₀, h₁⟩

end Projection

end HigherFusion
