import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Strict
import Canon.HigherCat.LevelwiseHolim.Cone

/-!
# Strict maps into levelwise homotopy limits

Strict maps into the levelwise homotopy limit of a diagram of diagrams are the homotopy limit of
the strict maps into its values.

## Main definitions

* `HigherCat.Bridge.holimDiagram W` and `HigherCat.Bridge.mapHolimIso P W`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat.Bridge

variable {D J : Type} [SmallCategory D] [SmallCategory J]

/-- The levelwise homotopy limit of a diagram of diagrams. -/
def holimDiagram (W : J ⥤ D ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d := coherentNat (𝟙_ (J ⥤ SSet.{u})) (W.flip.obj d)
  map h := coherentNat.postcomp _ (W.flip.map h)
  map_id d := by rw [CategoryTheory.Functor.map_id, coherentNat.postcomp_id]
  map_comp f g := by rw [Functor.map_comp, coherentNat.postcomp_comp]

/-- A cone gives a map to the homotopy limit. -/
def toHolimDiagram {Y : D ⥤ SSet.{u}} {W : J ⥤ D ⥤ SSet.{u}}
    (c : (Functor.const J).obj Y ⟶ W) : Y ⟶ holimDiagram W where
  app d := constToCoherentNat (Y.obj d) ≫
    coherentNat.postcomp _ (Functor.whiskerRight c ((evaluation D SSet.{u}).obj d))
  naturality d d' h := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    funext n σ
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_
    refine (congrArg ((c.app σ.right).app d' |>.app Δ)
      (NatTrans.naturality_apply (Y.map h) (SSet.stdSimplex.objEquiv p.2.2).op z).symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c.app σ.right).naturality h) Δ) _

/-- The strict maps out of a diagram, as a functor of the target. -/
def mapSpaceOut (P : D ⥤ SSet.{u}) : (D ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj Y := Canon.mapSpace P Y
  map g := Canon.mapSpace.postcomp P g

variable {P : D ⥤ SSet.{u}} {W : J ⥤ D ⥤ SSet.{u}} {K : SSet.{u}}

/-- The family of strict maps of a strict map into the homotopy limit. -/
def mapHolimTo (ψ : P ⋙ tensorRight K ⟶ holimDiagram W) :
    CoherentFamily (𝟙_ (J ⥤ SSet.{u})) (W ⋙ mapSpaceOut P) K := fun n σ =>
  { app := fun Δ' => ↾fun p =>
      { app := fun d =>
          { app := fun Δ => ↾fun q => (((ψ.app d).app Δ
              ⟨q.1, K.map (SSet.stdSimplex.objEquiv q.2).op p.2.2⟩).1 n σ).app Δ
                ⟨PUnit.unit, (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv q.2).op p.2.1,
                  genericSimplex Δ⟩
            naturality := fun Δ Δ'' θ => by
              refine ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_
              let g := (SSet.stdSimplex.objEquiv v).op
              refine Eq.trans ?_ (NatTrans.naturality_apply
                (((ψ.app d).app Δ ⟨b, K.map g p.2.2⟩).1 n σ) θ _)
              refine (congrArg₂ (fun (r : (coherentNat (𝟙_ (J ⥤ SSet.{u}))
                  (W.flip.obj d)).obj Δ'') (t : (Δ[n] : SSet.{u}).obj Δ'') =>
                    (r.1 n σ).app Δ'' ⟨PUnit.unit, t, genericSimplex Δ''⟩)
                ((congrArg (fun c => (ψ.app d).app Δ'' ⟨(P.obj d).map θ b, c⟩)
                  (ConcreteCategory.congr_hom (K.map_comp g θ) p.2.2)).trans
                    (NatTrans.naturality_apply (ψ.app d) θ
                      (⟨b, K.map g p.2.2⟩ : (P.obj d ⊗ K).obj Δ)))
                (ConcreteCategory.congr_hom ((Δ[n] : SSet.{u}).map_comp g θ) p.2.1)).trans ?_
              refine congrArg (fun v => (((ψ.app d).app Δ ⟨b, K.map g p.2.2⟩).1 n σ).app Δ''
                ⟨PUnit.unit, (Δ[n] : SSet.{u}).map θ ((Δ[n] : SSet.{u}).map g p.2.1), v⟩) ?_
              exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ''.unop) θ.unop).symm.trans
                ((congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
                  (SSet.stdSimplex.map_objEquiv_symm (𝟙 Δ.unop) θ).symm) }
        naturality := fun d d' h => by
          refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_
          exact congrArg (fun r => (r.1 n σ).app Δ ⟨PUnit.unit,
            (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv v).op p.2.1, genericSimplex Δ⟩)
            (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality h) Δ)
              (⟨b, K.map (SSet.stdSimplex.objEquiv v).op p.2.2⟩ : (P.obj d ⊗ K).obj Δ)) }
    naturality := fun Δ' Δ'' α => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
      refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
        ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_)
      exact congrArg₂ (fun (c : K.obj Δ) (s : (Δ[n] : SSet.{u}).obj Δ) =>
          (((ψ.app d).app Δ ⟨b, c⟩).1 n σ).app Δ ⟨PUnit.unit, s, genericSimplex Δ⟩)
        (ConcreteCategory.congr_hom (K.map_comp α (SSet.stdSimplex.objEquiv v).op) κ).symm
        (ConcreteCategory.congr_hom
          ((Δ[n] : SSet.{u}).map_comp α (SSet.stdSimplex.objEquiv v).op) t).symm }

theorem mapHolimTo_isCoherent (ψ : P ⋙ tensorRight K ⟶ holimDiagram W) :
    (mapHolimTo ψ).IsCoherent := fun k n θ σ => by
  refine SSet.hom_ext fun Δ' => ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_)
  exact ((ψ.app d).app Δ ⟨b, K.map (SSet.stdSimplex.objEquiv v).op κ⟩).2.app_apply θ σ
    PUnit.unit ((Δ[k] : SSet.{u}).map (SSet.stdSimplex.objEquiv v).op t) (genericSimplex Δ)

/-- The strict map into the homotopy limit of a family of strict maps. -/
def mapHolimOf {φ : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) (W ⋙ mapSpaceOut P) K}
    (hφ : φ.IsCoherent) : P ⋙ tensorRight K ⟶ holimDiagram W where
  app d :=
    { app := fun Δ => ↾fun q =>
        ⟨fun n σ =>
          { app := fun Δ' => ↾fun p =>
              (((φ n σ).app Δ' ⟨PUnit.unit, p.2.1,
                K.map (SSet.stdSimplex.objEquiv p.2.2).op q.2⟩).app d).app Δ'
                ⟨(P.obj d).map (SSet.stdSimplex.objEquiv p.2.2).op q.1, genericSimplex Δ'⟩
            naturality := fun Δ' Δ'' α => by
              refine ConcreteCategory.hom_ext _ _ fun ⟨x, t, v⟩ => ?_
              let g := (SSet.stdSimplex.objEquiv v).op
              refine (congrArg₂ (fun (c : K.obj Δ'') (b : (P.obj d).obj Δ'') =>
                  (((φ n σ).app Δ'' ⟨PUnit.unit, (Δ[n] : SSet.{u}).map α t, c⟩).app d).app Δ''
                    ⟨b, genericSimplex Δ''⟩)
                (ConcreteCategory.congr_hom (K.map_comp g α) q.2)
                (ConcreteCategory.congr_hom ((P.obj d).map_comp g α) q.1)).trans ?_
              refine (congrArg (fun s => (s.app d).app Δ''
                  ⟨(P.obj d).map α ((P.obj d).map g q.1), genericSimplex Δ''⟩)
                (NatTrans.naturality_apply (φ n σ) α
                  (⟨PUnit.unit, t, K.map g q.2⟩ :
                    ((𝟙_ (J ⥤ SSet.{u})).obj σ.left ⊗ Δ[n] ⊗ K).obj Δ'))).trans ?_
              refine Eq.trans ?_ (NatTrans.naturality_apply
                (((φ n σ).app Δ' ⟨PUnit.unit, t, K.map g q.2⟩).app d) α _)
              refine congrArg (fun v => (((φ n σ).app Δ' ⟨PUnit.unit, t, K.map g q.2⟩).app d).app
                Δ'' ⟨(P.obj d).map α ((P.obj d).map g q.1), v⟩) ?_
              exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ''.unop) α.unop).symm.trans
                ((congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
                  (SSet.stdSimplex.map_objEquiv_symm (𝟙 Δ'.unop) α).symm) },
          fun k n θ σ => by
            refine SSet.hom_ext fun Δ' => ConcreteCategory.hom_ext _ _ fun ⟨x, t, v⟩ => ?_
            exact congrArg (fun s => (s.app d).app Δ'
              ⟨(P.obj d).map (SSet.stdSimplex.objEquiv v).op q.1, genericSimplex Δ'⟩)
              (hφ.app_apply θ σ PUnit.unit t (K.map (SSet.stdSimplex.objEquiv v).op q.2))⟩
      naturality := fun Δ Δ'' θ => by
        refine ConcreteCategory.hom_ext _ _ fun q => Subtype.ext ?_
        refine funext fun n => funext fun σ => SSet.hom_ext fun Δ' =>
          ConcreteCategory.hom_ext _ _ fun ⟨x, t, v⟩ => ?_
        exact congrArg₂ (fun (c : K.obj Δ') (b : (P.obj d).obj Δ') =>
            (((φ n σ).app Δ' ⟨PUnit.unit, t, c⟩).app d).app Δ' ⟨b, genericSimplex Δ'⟩)
          (ConcreteCategory.congr_hom (K.map_comp θ (SSet.stdSimplex.objEquiv v).op) q.2).symm
          (ConcreteCategory.congr_hom ((P.obj d).map_comp θ
            (SSet.stdSimplex.objEquiv v).op) q.1).symm }
  naturality d d' h := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun q => Subtype.ext ?_
    refine funext fun n => funext fun σ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨x, t, v⟩ => ?_
    let g := (SSet.stdSimplex.objEquiv v).op
    refine (congrArg (fun b => (((φ n σ).app Δ' ⟨PUnit.unit, t, K.map g q.2⟩).app d').app Δ'
      ⟨b, genericSimplex Δ'⟩) (NatTrans.naturality_apply (P.map h) g q.1).symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((φ n σ).app Δ' ⟨PUnit.unit, t, K.map g q.2⟩).naturality h) Δ')
        (⟨(P.obj d).map g q.1, genericSimplex Δ'⟩ :
          (P.obj d ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ')

/-- Strict maps into the homotopy limit are families of strict maps. -/
def mapHolimEquiv (P : D ⥤ SSet.{u}) (W : J ⥤ D ⥤ SSet.{u}) (K : SSet.{u}) :
    (P ⋙ tensorRight K ⟶ holimDiagram W) ≃
      {φ : CoherentFamily (𝟙_ (J ⥤ SSet.{u})) (W ⋙ mapSpaceOut P) K // φ.IsCoherent} where
  toFun ψ := ⟨mapHolimTo ψ, mapHolimTo_isCoherent ψ⟩
  invFun φ := mapHolimOf φ.2
  left_inv ψ := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_)
    refine funext fun n => funext fun σ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨x, t, v⟩ => ?_
    let g : Δ ⟶ Δ' := (SSet.stdSimplex.objEquiv v).op
    refine (congrArg₂ (fun (c : K.obj Δ') (s : (Δ[n] : SSet.{u}).obj Δ') =>
        (((ψ.app d).app Δ' ⟨(P.obj d).map g b, c⟩).1 n σ).app Δ'
          ⟨PUnit.unit, s, genericSimplex Δ'⟩)
      (K.map_id_apply Δ' (K.map g κ)) ((Δ[n] : SSet.{u}).map_id_apply Δ' t)).trans ?_
    refine (congrArg (fun r => (r.1 n σ).app Δ' (⟨PUnit.unit, t, genericSimplex Δ'⟩ :
        ((𝟙_ (J ⥤ SSet.{u})).obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ'))
      (NatTrans.naturality_apply (ψ.app d) g (⟨b, κ⟩ : (P.obj d ⊗ K).obj Δ))).trans ?_
    exact congrArg (fun v => (((ψ.app d).app Δ ⟨b, κ⟩).1 n σ).app Δ' ⟨PUnit.unit, t, v⟩)
      ((SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) g.unop).symm.trans
        ((congrArg _ (Category.id_comp g.unop)).trans (Equiv.symm_apply_apply _ v)))
  right_inv φ := by
    refine Subtype.ext (funext fun n => funext fun σ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_)
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_)
    let g : Δ' ⟶ Δ := (SSet.stdSimplex.objEquiv v).op
    refine (congrArg₂ (fun (c : K.obj Δ) (b : (P.obj d).obj Δ) =>
        (((φ.1 n σ).app Δ ⟨PUnit.unit, (Δ[n] : SSet.{u}).map g t, c⟩).app d).app Δ
          ⟨b, genericSimplex Δ⟩)
      (K.map_id_apply Δ (K.map g κ)) ((P.obj d).map_id_apply Δ b)).trans ?_
    refine (congrArg (fun s => (s.app d).app Δ ⟨b, genericSimplex Δ⟩)
      (NatTrans.naturality_apply (φ.1 n σ) g
        (⟨PUnit.unit, t, κ⟩ : ((𝟙_ (J ⥤ SSet.{u})).obj σ.left ⊗ Δ[n] ⊗ K).obj Δ'))).trans ?_
    exact congrArg (fun v => (((φ.1 n σ).app Δ' ⟨PUnit.unit, t, κ⟩).app d).app Δ ⟨b, v⟩)
      ((SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ.unop) g.unop).symm.trans
        ((congrArg _ (Category.id_comp g.unop)).trans (Equiv.symm_apply_apply _ v)))

/-- Strict maps into the homotopy limit are the homotopy limit of the strict maps. -/
def mapHolimIso (P : D ⥤ SSet.{u}) (W : J ⥤ D ⥤ SSet.{u}) :
    Canon.mapSpace P (holimDiagram W) ≅ coherentNat (𝟙_ (J ⥤ SSet.{u})) (W ⋙ mapSpaceOut P) :=
  NatIso.ofComponents
    (fun l => (mapHolimEquiv P W (SSet.stdSimplex.obj l.unop)).toIso) fun _ => rfl

/-- A strict map followed by a cone is the cone of the composites. -/
theorem toHolimDiagram_mapHolimIso {Y : D ⥤ SSet.{u}} (c : (Functor.const J).obj Y ⟶ W) :
    Canon.mapSpace.postcomp P (toHolimDiagram c) ≫ (mapHolimIso P W).hom =
      constToCoherentNat (Canon.mapSpace P Y) ≫
        coherentNat.postcomp _ (Functor.whiskerRight c (mapSpaceOut P)) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ψ => Subtype.ext ?_
  refine funext fun n => funext fun σ => SSet.hom_ext fun Δ' =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => NatTrans.ext (funext fun d =>
      SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_)
  refine congrArg (((c.app σ.right).app d).app Δ) ?_
  refine ((Y.obj d).map_id_apply Δ _).trans ?_
  rfl

end HigherCat.Bridge
