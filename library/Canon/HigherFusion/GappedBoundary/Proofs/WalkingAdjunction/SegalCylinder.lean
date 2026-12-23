import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.Cotensor
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.EdgeHom

/-!
# Homotopies between maps of Segal spaces

A map out of the product of a simplicial space with the discrete interval is a homotopy between two
maps. Its values at the points are edges, natural in the homotopy category, and it gives homotopies
of the cotensors by any simplicial set.

## Main definitions

* `HigherFusion.cylinderSimplex`: the simplices of a homotopy at the points.
* `HigherFusion.cotensorCylinder`: the homotopy of cotensors.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion

variable {X X' Y Y' : SimplicialSpace.{u}} {P : SSet.{u}} {a b : ℕ}

/-- The section of the product with a discrete shape at a vertex of it. -/
def pointSection (X : SimplicialSpace.{u}) (p : P _⦋0⦌) : X ⟶ X ⊗ discreteSpace P where
  app k := lift (𝟙 _) (SSet.const (P.map (SimplexCategory.const k.unop ⦋0⦌ 0).op p))
  naturality k k' g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Prod.ext ?_ ?_
    · rfl
    change P.map (SimplexCategory.const k'.unop ⦋0⦌ 0).op p =
      P.map g (P.map (SimplexCategory.const k.unop ⦋0⦌ 0).op p)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun θ : k'.unop ⟶ ⦋0⦌ ↦ P.map θ.op p) (Subsingleton.elim _ _)

/-- The simplices of a map out of the product with a discrete simplex at the degenerate
simplices of the points. -/
def cylinderSimplex (u : X ⊗ discreteSpace Δ[a] ⟶ Y) : X _⦋0⦌ ⟶ Y _⦋a⦌ :=
  lift (X.degeneracy ⦋a⦌) (SSet.const (Y := (discreteSpace Δ[a]).obj (op ⦋a⦌))
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))) ≫ u.app (op ⦋a⦌)

/-- Faces of the simplices are those of the restricted map. -/
theorem cylinderSimplex_map (u : X ⊗ discreteSpace Δ[b] ⟶ Y) (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    cylinderSimplex u ≫ Y.map θ.op =
      cylinderSimplex (X ◁ discreteSpaceMap (SSet.stdSimplex.map θ) ≫ u) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let z : ((X ⊗ discreteSpace (Δ[b] : SSet.{u})).obj (op ⦋b⦌)).obj l :=
    ((X.degeneracy ⦋b⦌).app l x, (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[b] : SSet.{u}) _⦋b⦌))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality θ.op) l) z).symm.trans ?_
  refine congrArg ((u.app (op ⦋a⦌)).app l) (Prod.ext ?_ ?_)
  · change (X.map θ.op).app l ((X.degeneracy ⦋b⦌).app l x) = (X.degeneracy ⦋a⦌).app l x
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun η : (⦋a⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (X.map η.op).app l x)
      (Subsingleton.elim _ _)
  · exact SSet.stdSimplex.objEquiv.injective
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- The vertices of the simplices. -/
theorem cylinderSimplex_vertex (u : X ⊗ discreteSpace Δ[a] ⟶ Y) (i : Fin (a + 1)) :
    cylinderSimplex u ≫ Y.vertex ⦋a⦌ i =
      (pointSection X (SSet.stdSimplex.obj₀Equiv.symm i) ≫ u).app (op ⦋0⦌) := by
  rw [cylinderSimplex_map]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg ((u.app _).app l) (Prod.ext ?_ ?_)
  · change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app l x = x
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id]
    rfl
  · refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    rfl

theorem cylinderSimplex_comp (u : X ⊗ discreteSpace Δ[a] ⟶ Y) (g : Y ⟶ Y') :
    cylinderSimplex (u ≫ g) = cylinderSimplex u ≫ g.app (op ⦋a⦌) :=
  rfl

theorem cylinderSimplex_whiskerRight (f : X' ⟶ X) (u : X ⊗ discreteSpace Δ[a] ⟶ Y) :
    cylinderSimplex (f ▷ discreteSpace Δ[a] ≫ u) = f.app (op ⦋0⦌) ≫ cylinderSimplex u := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact congrArg (fun w ↦ (u.app _).app l (w, _))
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op) l) x)

/-- The strength of a cotensor. -/
noncomputable def ihomStrength (K A S : SSet.{u}) :
    (ihom K).obj A ⊗ S ⟶ (ihom K).obj (A ⊗ S) :=
  curry (lift (K ◁ fst _ _ ≫ (ihom.ev K).app A) (snd _ _ ≫ snd _ _))

theorem ihomStrength_naturality (K : SSet.{u}) {A A' S S' : SSet.{u}} (f : A ⟶ A') (g : S ⟶ S') :
    ((ihom K).map f ⊗ₘ g) ≫ ihomStrength K A' S' = ihomStrength K A S ≫ (ihom K).map (f ⊗ₘ g) := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_natural_right, ihomStrength, ihomStrength, uncurry_curry,
    uncurry_curry]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  · simp

theorem lift_ihomStrength (K : SSet.{u}) {W A S : SSet.{u}} (g : W ⟶ A) (s : S _⦋0⦌) :
    lift ((ihom K).map g) (SSet.const s) ≫ ihomStrength K A S =
      (ihom K).map (lift g (SSet.const s)) := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, ihomStrength, uncurry_curry, uncurry_eq]
  have nat := (ihom.ev K).naturality (lift g (SSet.const s))
  dsimp at nat
  rw [nat]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  · simp

/-- The map out of the product with a discrete shape, on cotensors. -/
noncomputable def cotensorCylinder (K : SSet.{u}) (u : X ⊗ discreteSpace P ⟶ Y) :
    (X ⋙ ihom K) ⊗ discreteSpace P ⟶ Y ⋙ ihom K where
  app k := ihomStrength K (X.obj k) _ ≫ (ihom K).map (u.app k)
  naturality k k' g := by
    change ((ihom K).map (X.map g) ⊗ₘ (discreteSpace P).map g) ≫ _ ≫ _ =
      (_ ≫ _) ≫ (ihom K).map (Y.map g)
    rw [← Category.assoc, ihomStrength_naturality, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (((ihom K).map_comp _ _).symm.trans
      ((congrArg (ihom K).map (u.naturality g)).trans ((ihom K).map_comp _ _)))

theorem cotensorCylinder_comp (K : SSet.{u}) (u : X ⊗ discreteSpace P ⟶ Y) (g : Y ⟶ Y') :
    cotensorCylinder K (u ≫ g) = cotensorCylinder K u ≫ Functor.whiskerRight g (ihom K) :=
  NatTrans.ext (funext fun k ↦
    (congrArg (_ ≫ ·) ((ihom K).map_comp (u.app k) (g.app k))).trans (Category.assoc _ _ _).symm)

theorem cotensorCylinder_whiskerRight (K : SSet.{u}) (f : X' ⟶ X)
    (u : X ⊗ discreteSpace P ⟶ Y) :
    cotensorCylinder K (f ▷ discreteSpace P ≫ u) =
      Functor.whiskerRight f (ihom K) ▷ discreteSpace P ≫ cotensorCylinder K u := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  change _ ≫ (ihom K).map (f.app k ▷ _ ≫ u.app k) = (ihom K).map (f.app k) ▷ _ ≫ _ ≫ _
  rw [← tensorHom_id, ← tensorHom_id, ← Category.assoc _ (ihomStrength K _ _),
    ihomStrength_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) ((ihom K).map_comp _ _)

theorem cotensorCylinder_whiskerLeft (K : SSet.{u}) {Q : SSet.{u}} (c : Q ⟶ P)
    (u : X ⊗ discreteSpace P ⟶ Y) :
    cotensorCylinder K (X ◁ discreteSpaceMap c ≫ u) =
      (X ⋙ ihom K) ◁ discreteSpaceMap c ≫ cotensorCylinder K u := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  change _ ≫ (ihom K).map (X.obj k ◁ _ ≫ u.app k) = (ihom K).obj (X.obj k) ◁ _ ≫ _ ≫ _
  rw [← id_tensorHom, ← id_tensorHom, ← (ihom K).map_id (X.obj k),
    ← Category.assoc _ (ihomStrength K _ _), ihomStrength_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) ((ihom K).map_comp _ _)

/-- The ends of a homotopy of cotensors. -/
theorem pointSection_cotensorCylinder (K : SSet.{u}) (p : P _⦋0⦌)
    (u : X ⊗ discreteSpace P ⟶ Y) :
    pointSection (X ⋙ ihom K) p ≫ cotensorCylinder K u =
      Functor.whiskerRight (pointSection X p ≫ u) (ihom K) := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  change lift (𝟙 _) (SSet.const _) ≫ _ ≫ _ = (ihom K).map (_ ≫ _)
  rw [← (ihom K).map_id (X.obj k), ← Category.assoc]
  exact (congrArg (· ≫ _) (lift_ihomStrength K _ _)).trans ((ihom K).map_comp _ _).symm

/-- The simplices of a homotopy of cotensors. -/
theorem cylinderSimplex_cotensorCylinder (K : SSet.{u}) (u : X ⊗ discreteSpace Δ[a] ⟶ Y) :
    cylinderSimplex (cotensorCylinder K u) = (ihom K).map (cylinderSimplex u) := by
  change lift _ (SSet.const _) ≫ _ ≫ _ = (ihom K).map (_ ≫ _)
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) (lift_ihomStrength K _ _)).trans ((ihom K).map_comp _ _).symm

end HigherFusion
