import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping


universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

def twoVertex (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (i : Fin 3)
    (k : Fin m → SimplexCategoryᵒᵖ) : (level X 2).obj k ⟶ (level X 0).obj k :=
  ((curryAt 0 X).map (const ⦋0⦌ ⦋2⦌ i).op).app k

def twoEdge (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (g : ⦋1⦌ ⟶ ⦋2⦌)
    (k : Fin m → SimplexCategoryᵒᵖ) : (level X 2).obj k ⟶ (level X 1).obj k :=
  ((curryAt 0 X).map g.op).app k

theorem face_twoEdge (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (g : ⦋1⦌ ⟶ ⦋2⦌)
    (i : Fin 2) (j : Fin 3) (h : δ (n := 0) i ≫ g = const ⦋0⦌ ⦋2⦌ j)
    (k : Fin m → SimplexCategoryᵒᵖ) (s : (level X 2).obj k) :
    (((curryAt 0 X).map (δ (n := 0) i).op).app k).hom.hom ((twoEdge X g k).hom.hom s) =
      (twoVertex X j k).hom.hom s := by
  rw [twoVertex, ← h, op_comp, Functor.map_comp]
  rfl

theorem degen_map (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (z : X.obj fun _ => op ⦋0⦌) {k k' : Fin m → SimplexCategoryᵒᵖ} (φ : k ⟶ k') :
    ((level X 0).map φ).hom.hom (degen X z k) = degen X z k' := by
  have hz : ∀ {t t' : Fin (m + 1) → SimplexCategoryᵒᵖ} (f : t ⟶ t'),
      fromZero t ≫ f = fromZero t' := fun _ =>
    funext fun _ => Quiver.Hom.unop_inj (eq_const_to_zero _)
  let b := (insertCoordinate 0).map ((𝟙 (op ⦋0⦌), φ) : (op ⦋0⦌, k) ⟶ (op ⦋0⦌, k'))
  have h := X.map_comp (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, k))) b
  rw [hz b] at h
  exact (congrArg (fun g : X.obj _ ⟶ X.obj _ => g.hom.hom z) h).symm

theorem curryAt_map_natural (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    {a b : SimplexCategory} (g : a ⟶ b) {k k' : Fin m → SimplexCategoryᵒᵖ} (φ : k ⟶ k')
    (s : ((curryAt 0 X).obj (op b)).obj k) :
    (((curryAt 0 X).obj (op a)).map φ).hom.hom ((((curryAt 0 X).map g.op).app k).hom.hom s) =
      (((curryAt 0 X).map g.op).app k').hom.hom ((((curryAt 0 X).obj (op b)).map φ).hom.hom s) :=
  (congrArg (fun f => f.hom.hom s) (((curryAt 0 X).map g.op).naturality φ)).symm

abbrev triangleSpace (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) (k : Fin m → SimplexCategoryᵒᵖ) : Type u :=
  {p : C(I, (level X 0).obj k) × (level X 2).obj k × C(I, (level X 0).obj k) ×
      C(I, (level X 0).obj k) //
    p.1 0 = degen X x k ∧ p.1 1 = (twoVertex X 0 k).hom.hom p.2.1 ∧
      p.2.2.1 0 = degen X y k ∧ p.2.2.1 1 = (twoVertex X 1 k).hom.hom p.2.1 ∧
        p.2.2.2 0 = (twoVertex X 2 k).hom.hom p.2.1 ∧ p.2.2.2 1 = degen X z k}

def triangleTop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : (Fin m → SimplexCategoryᵒᵖ) ⥤ TopCat.{u} where
  obj k := TopCat.of (triangleSpace X x y z k)
  map {k k'} φ :=
    TopCat.ofHom
      { toFun := fun p => ⟨(((level X 0).map φ).hom.hom.comp p.1.1,
          ((level X 2).map φ).hom.hom p.1.2.1, ((level X 0).map φ).hom.hom.comp p.1.2.2.1,
          ((level X 0).map φ).hom.hom.comp p.1.2.2.2),
          (congrArg _ p.2.1).trans (degen_map X x φ),
          (congrArg _ p.2.2.1).trans (curryAt_map_natural X _ φ _),
          (congrArg _ p.2.2.2.1).trans (degen_map X y φ),
          (congrArg _ p.2.2.2.2.1).trans (curryAt_map_natural X _ φ _),
          (congrArg _ p.2.2.2.2.2.1).trans (curryAt_map_natural X _ φ _),
          (congrArg _ p.2.2.2.2.2.2).trans (degen_map X z φ)⟩
        continuous_toFun := Continuous.subtype_mk
          (((ContinuousMap.continuous_postcomp _).comp
            (continuous_fst.comp continuous_subtype_val)).prodMk
            ((((level X 2).map φ).hom.hom.continuous.comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
              (((ContinuousMap.continuous_postcomp _).comp (continuous_fst.comp
                (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
                ((ContinuousMap.continuous_postcomp _).comp (continuous_snd.comp
                  (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))))) _ }
  map_id k := by
    ext p <;> simp only [Fin.isValue, Functor.map_id,
      ObjectProperty.FullSubcategory.id_hom, TopCat.hom_id, ContinuousMap.id_comp,
      ContinuousMap.id_apply, Prod.mk.eta, Subtype.coe_eta, ConcreteCategory.hom_ofHom,
      ContinuousMap.coe_mk]
  map_comp φ ψ := by
    ext p <;> simp only [Fin.isValue, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, TopCat.hom_comp, ContinuousMap.comp_assoc,
      ContinuousMap.comp_apply, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]

def triangleObject (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : NFoldSimplicialObject m DeltaGenerated.{u} :=
  triangleTop X x y z ⋙ TopCat.toDeltaGenerated

def triangleFrontTop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : triangleTop X x y z ⟶ homTop X x y where
  app k := TopCat.ofHom
    { toFun := fun p => ⟨(p.1.1, (twoEdge X (δ 2) k).hom.hom p.1.2.1,
        p.1.2.2.1.comp ⟨symm, continuous_symm⟩),
        p.2.1, p.2.2.1.trans (face_twoEdge X _ 1 0 (by decide) k _).symm,
        ((congrArg p.1.2.2.1 symm_zero).trans p.2.2.2.2.1).trans
          (face_twoEdge X _ 0 1 (by decide) k _).symm,
        (congrArg p.1.2.2.1 symm_one).trans p.2.2.2.1⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (((twoEdge X (δ 2) k).hom.hom.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            ((ContinuousMap.continuous_precomp _).comp (continuous_fst.comp
              (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))) _ }
  naturality k k' φ := by
    ext p
    exact Subtype.ext (Prod.ext rfl (Prod.ext (curryAt_map_natural X _ φ _).symm rfl))

def triangleBackTop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : triangleTop X x y z ⟶ homTop X y z where
  app k := TopCat.ofHom
    { toFun := fun p => ⟨(p.1.2.2.1, (twoEdge X (δ 0) k).hom.hom p.1.2.1, p.1.2.2.2),
        p.2.2.2.1, p.2.2.2.2.1.trans (face_twoEdge X _ 1 1 (by decide) k _).symm,
        p.2.2.2.2.2.1.trans (face_twoEdge X _ 0 2 (by decide) k _).symm, p.2.2.2.2.2.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val))).prodMk
          (((twoEdge X (δ 0) k).hom.hom.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val))))) _ }
  naturality k k' φ := by
    ext p
    exact Subtype.ext (Prod.ext rfl (Prod.ext (curryAt_map_natural X _ φ _).symm rfl))

def triangleLongTop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : triangleTop X x y z ⟶ homTop X x z where
  app k := TopCat.ofHom
    { toFun := fun p => ⟨(p.1.1, (twoEdge X (δ 1) k).hom.hom p.1.2.1, p.1.2.2.2),
        p.2.1, p.2.2.1.trans (face_twoEdge X _ 1 0 (by decide) k _).symm,
        p.2.2.2.2.2.1.trans (face_twoEdge X _ 0 2 (by decide) k _).symm, p.2.2.2.2.2.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (((twoEdge X (δ 1) k).hom.hom.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val))))) _ }
  naturality k k' φ := by
    ext p
    exact Subtype.ext (Prod.ext rfl (Prod.ext (curryAt_map_natural X _ φ _).symm rfl))

noncomputable def segalLeg (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) :
    triangleObject X x y z ⟶ Limits.prod (homObject X x y) (homObject X y z) :=
  Limits.prod.lift (Functor.whiskerRight (triangleFrontTop X x y z) TopCat.toDeltaGenerated)
    (Functor.whiskerRight (triangleBackTop X x y z) TopCat.toDeltaGenerated)

def compositeLeg (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) : triangleObject X x y z ⟶ homObject X x z :=
  Functor.whiskerRight (triangleLongTop X x y z) TopCat.toDeltaGenerated

noncomputable def compositionFunctor (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) (hX : levelwiseWeakEquivalences m (segalLeg X x y z)) :
    (levelwiseWeakEquivalences m).Q.obj (Limits.prod (homObject X x y) (homObject X y z)) ⟶
      (levelwiseWeakEquivalences m).Q.obj (homObject X x z) :=
  (Localization.isoOfHom (levelwiseWeakEquivalences m).Q (levelwiseWeakEquivalences m) _ hX).inv ≫
    (levelwiseWeakEquivalences m).Q.map (compositeLeg X x y z)

theorem segalLeg_comp_compositionFunctor (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y z : X.obj fun _ => op ⦋0⦌) (hX : levelwiseWeakEquivalences m (segalLeg X x y z)) :
    (levelwiseWeakEquivalences m).Q.map (segalLeg X x y z) ≫ compositionFunctor X x y z hX =
      (levelwiseWeakEquivalences m).Q.map (compositeLeg X x y z) := by
  rw [compositionFunctor, ← Localization.isoOfHom_hom (levelwiseWeakEquivalences m).Q
    (levelwiseWeakEquivalences m) _ hX, Iso.hom_inv_id_assoc]

end CategoryTheory.NFoldSimplicialObject
