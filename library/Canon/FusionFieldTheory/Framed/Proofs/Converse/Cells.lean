/-
The bar construction read in the lines, and images of adjunction cells.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Line
import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing

/-!
# The bar construction read in the lines

The first two directions of the bar construction of a 3-fold object over Segal's category are the
lines of its values, and a natural family of functors between homotopy categories carries
adjunction cells to adjunction cells.

* `FusionFieldTheory.barLineMap`: the bar construction read in the lines.
* `FusionFieldTheory.exists_adjunctionData_map`: images of adjunction cells.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLow

namespace FusionFieldTheory

/-- The index of a level of the bar construction as an index of a line. -/
def barLineIndexIso :
    cellIndexFunctor 1 4 ⋙
        Functor.pi' (fun j : Fin 3 => Pi.eval (fun _ : Fin 4 => SimplexCategory) j.succ) ≅
      CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.sectL SimplexCategory (zeroIndex 2) ⋙
        consFunctor 2 :=
  NatIso.ofComponents (fun _ => CategoryTheory.Pi.isoMk fun j => eqToIso (match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl))
    fun _ => funext fun j => match j with
      | ⟨0, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm
      | ⟨1, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm
      | ⟨2, _⟩ => (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)

/-- The first two directions of the bar construction, read in the lines. -/
def barLineMap : (deloopingSpace A).cells 1 ⟶ DualLink.barSpace (A ⋙ lineFunctor 2) where
  app a :=
    { app := fun b => (A.obj (SegalGamma.ofSimplex.obj a)).map
        ((barLineIndexIso.app (a.unop, b.unop)).inv).op
      naturality := fun b b' g => by
        change (((A.map (SegalGamma.ofSimplex.map (𝟙 a))).app _) ≫
            (A.obj (SegalGamma.ofSimplex.obj a)).map ((cellIndexFunctor 1 4 ⋙
              Functor.pi' fun j : Fin 3 => Pi.eval (fun _ : Fin 4 => SimplexCategory) j.succ).map
                (Prod.mkHom (𝟙 a.unop) g.unop)).op) ≫
            (A.obj (SegalGamma.ofSimplex.obj a)).map
              ((barLineIndexIso.app (a.unop, b'.unop)).inv).op =
          (A.obj (SegalGamma.ofSimplex.obj a)).map
              ((barLineIndexIso.app (a.unop, b.unop)).inv).op ≫
            (A.obj (SegalGamma.ofSimplex.obj a)).map ((Prod.sectL SimplexCategory (zeroIndex 2) ⋙
              consFunctor 2).map g.unop).op
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        exact congrArg (fun t => (A.obj (SegalGamma.ofSimplex.obj a)).map t.op)
          (barLineIndexIso.inv.naturality (Prod.mkHom (𝟙 a.unop) g.unop)).symm }
  naturality a a' f := by
    refine NatTrans.ext (funext fun b => ?_)
    change (((A.map (SegalGamma.ofSimplex.map f)).app _) ≫
        (A.obj (SegalGamma.ofSimplex.obj a')).map ((cellIndexFunctor 1 4 ⋙
          Functor.pi' fun j : Fin 3 => Pi.eval (fun _ : Fin 4 => SimplexCategory) j.succ).map
            (Prod.mkHom f.unop (𝟙 b.unop))).op) ≫
        (A.obj (SegalGamma.ofSimplex.obj a')).map
          ((barLineIndexIso.app (a'.unop, b.unop)).inv).op =
      (A.obj (SegalGamma.ofSimplex.obj a)).map ((barLineIndexIso.app (a.unop, b.unop)).inv).op ≫
        (A.map (SegalGamma.ofSimplex.map f)).app _
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← NatTrans.naturality]
    refine congrArg (fun t => (A.obj (SegalGamma.ofSimplex.obj a)).map (Quiver.Hom.op t) ≫
      (A.map (SegalGamma.ofSimplex.map f)).app _) ?_
    refine (barLineIndexIso.inv.naturality (Prod.mkHom f.unop (𝟙 b.unop))).symm.trans ?_
    exact (congrArg (· ≫ _) ((Prod.sectL SimplexCategory (zeroIndex 2) ⋙
      consFunctor 2).map_id _)).trans (Category.id_comp _)

/-- The arrow of an object goes to its point. -/
theorem barLineMap_deloopingArrow (x : (A.obj (1 : ℕ)).Obj) :
    (((barLineMap A).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (deloopingArrow A x) =
      (A.obj (1 : ℕ)).objZero x := by
  have h : (A.obj (1 : ℕ)).map
        (toZero fun j : Fin 3 => (cellIndexFunctor 1 4).obj (⦋1⦌, ⦋0⦌) j.succ).op ≫
      (A.obj (1 : ℕ)).map (barLineIndexIso.app (⦋1⦌, ⦋0⦌)).inv.op =
      (A.obj (1 : ℕ)).map (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op :=
    ((A.obj (1 : ℕ)).map_comp _ _).symm.trans
      (congrArg (fun t => (A.obj (1 : ℕ)).map t) (congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)))
  exact congrArg (fun t => t.app (op ⦋0⦌) x) h

section Push

variable {P Q : SegalGamma ⥤ Cat.{v, u}}
  (Φ : ∀ m : ℕ, gammaLevel P m ⥤ gammaLevel Q m)
  (hΦ : ∀ {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k),
    gammaPr P g ⋙ Φ k = Φ m ⋙ gammaPr Q g)

include hΦ

/-- A morphism between two images of one object, as one between the images of its image. -/
def pushHom {m k : ℕ} {W : gammaLevel P m} {g g' : @Quiver.Hom SegalGamma _ m k}
    (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W) :
    (gammaPr Q g).obj ((Φ m).obj W) ⟶ (gammaPr Q g').obj ((Φ m).obj W) :=
  eqToHom (Functor.congr_obj (hΦ g) W).symm ≫ (Φ k).map f ≫
    eqToHom (Functor.congr_obj (hΦ g') W)

/-- Pushing keeps identities. -/
theorem pushHom_id {m k : ℕ} {W : gammaLevel P m} (g : @Quiver.Hom SegalGamma _ m k) :
    pushHom Φ hΦ (𝟙 ((gammaPr P g).obj W)) = 𝟙 _ := by
  simp [pushHom]

/-- Pushing keeps composites. -/
theorem pushHom_comp {m k : ℕ} {W : gammaLevel P m} {g g' g'' : @Quiver.Hom SegalGamma _ m k}
    (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W)
    (f' : (gammaPr P g').obj W ⟶ (gammaPr P g'').obj W) :
    pushHom Φ hΦ (f ≫ f') = pushHom Φ hΦ f ≫ pushHom Φ hΦ f' := by
  simp [pushHom]

/-- Pushing commutes with taking images. -/
theorem pushHom_image {m k l : ℕ} {W : gammaLevel P m} {g g' : @Quiver.Hom SegalGamma _ m k}
    (d : @Quiver.Hom SegalGamma _ k l) {c c' : @Quiver.Hom SegalGamma _ m l}
    (hc : g ≫ d = c) (hc' : g' ≫ d = c')
    (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W) :
    pushHom Φ hΦ (DualLink.image P d hc hc' f) =
      DualLink.image Q d hc hc' (pushHom Φ hΦ f) := by
  have e := Functor.congr_hom (hΦ d) f
  simp only [Functor.comp_map] at e
  simp [pushHom, DualLink.image, SegalDiagram.cmp, eqToHom_map, e]

/-- A natural family of functors carries adjunction cells to adjunction cells, the whiskered
unit and counit to their images. -/
theorem exists_adjunctionData_map {W : gammaLevel P 4} (c : DualLink.AdjunctionData P W) :
    ∃ c' : DualLink.AdjunctionData Q ((Φ 4).obj W),
      (DualLink.face 0 c'.C : (gammaPr Q (DualLink.edge 1 1)).obj ((Φ 4).obj W) ⟶
          (gammaPr Q (DualLink.edge 1 3)).obj ((Φ 4).obj W)) =
        pushHom Φ hΦ (DualLink.face 0 c.C) ∧
      (DualLink.face 2 c'.D : (gammaPr Q (DualLink.edge 0 2)).obj ((Φ 4).obj W) ⟶
          (gammaPr Q (DualLink.edge 2 2)).obj ((Φ 4).obj W)) =
        pushHom Φ hΦ (DualLink.face 2 c.D) := by
  refine ⟨
    { T := ⟨pushHom Φ hΦ c.T.hom, pushHom Φ hΦ c.T.inv,
        by rw [← pushHom_comp, c.T.hom_inv_id, pushHom_id],
        by rw [← pushHom_comp, c.T.inv_hom_id, pushHom_id]⟩
      A := pushHom Φ hΦ c.A
      B := pushHom Φ hΦ c.B
      C := pushHom Φ hΦ c.C
      D := pushHom Φ hΦ c.D
      face_A := ?_
      face_B := ?_
      face_C := ?_
      face_D := ?_
      unit_eq := ?_
      counit_eq := ?_
      left_triangle := ?_
      right_triangle := ?_ },
    (pushHom_image Φ hΦ _ _ _ _).symm, (pushHom_image Φ hΦ _ _ _ _).symm⟩
  all_goals simp only [DualLink.face, ← pushHom_image, ← pushHom_comp]
  · exact (congrArg (pushHom Φ hΦ) c.face_A).trans (pushHom_id Φ hΦ _)
  · exact (congrArg (pushHom Φ hΦ) c.face_B).trans (pushHom_id Φ hΦ _)
  · exact (congrArg (pushHom Φ hΦ) c.face_C).trans (pushHom_id Φ hΦ _)
  · exact (congrArg (pushHom Φ hΦ) c.face_D).trans (pushHom_id Φ hΦ _)
  · exact congrArg (pushHom Φ hΦ) c.unit_eq
  · exact congrArg (pushHom Φ hΦ) c.counit_eq
  · exact (congrArg (pushHom Φ hΦ) c.left_triangle).trans (pushHom_id Φ hΦ _)
  · exact (congrArg (pushHom Φ hΦ) c.right_triangle).trans (pushHom_id Φ hΦ _)

end Push

/-- The functors out of the lines form a natural family. -/
theorem fromLine_gammaPr {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {m k : ℕ}
    (g : @Quiver.Hom SegalGamma _ m k) :
    gammaPr (hoDiagram (A ⋙ lineFunctor 2)) g ⋙ fromLine (A.obj k) =
      fromLine (A.obj m) ⋙ gammaPr (hoDiagram A) g :=
  (fromLine_naturality (A.map g)).symm

end FusionFieldTheory
