/-
A strict homomorphism from the free symmetric monoidal bicategory is determined by its values at the
generating cells.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Evaluation
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Cells

/-!
# Strict homomorphisms from the free symmetric monoidal bicategory

A strict homomorphism that keeps every operation has the value of a formal composite determined by
its values at the generating cells.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- The inverses of equal invertible 2-cells are equal. -/
theorem cell₂_inv {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {e : f ≅ g} {e' : f' ≅ g'} (h : cell₂ e.hom = cell₂ e'.hom) : cell₂ e.inv = cell₂ e'.inv := by
  obtain rfl := cell₁_src (cell₂_src h)
  obtain rfl := cell₁_tgt (cell₂_src h)
  obtain rfl := cell₁_inj (cell₂_src h)
  obtain rfl := cell₁_inj (cell₂_tgt h)
  rw [Iso.ext (cell₂_inj h)]

namespace CellTypes

variable {X : CellTypes}

/-- A formal tensor product, as an object of the free symmetric monoidal bicategory. -/
abbrev free₀ (a : X.Word) : X.free.carrier := a

/-- A formal composite of 1-cells, as a 1-cell of the free symmetric monoidal bicategory. -/
abbrev free₁ {a b : X.Word} (f : X.Path₁ a b) : free₀ a ⟶ free₀ b := f

/-- The 2-cell of the free symmetric monoidal bicategory given by a formal composite. -/
abbrev free₂ {a b : X.Word} {f g : X.Path₁ a b} (p : X.Path₂ f g) : free₁ f ⟶ free₁ g :=
  Quot.mk _ p

namespace Map

variable {N : SymmetricMonoidalBicat.{0, 0, 0}} (φ : X.Map (.ofBicat N))
  (F : StrictPseudofunctor X.free.carrier N.carrier)

/-- The strict homomorphism `F` has given values at the generating cells. -/
structure IsExtension : Prop where
  keepsOperations : KeepsOperations (M := X.free) F
  obj (a : X.Obj) : F.obj (free₀ (.of a)) = φ.val₀ (.of a)
  map {a b : X.Obj} (f : X.Hom a b) : cell₁ (F.map (free₁ (.of f))) = cell₁ (φ.val₁ (.of f))
  map₂ {a b : X.Obj} {f g : X.Hom a b} (η : X.Hom₂ f g) :
    cell₂ (F.map₂ (free₂ (.of η))) = cell₂ (φ.val₂ (.of η))

namespace IsExtension

variable {φ F} (hF : φ.IsExtension F)

include hF

theorem obj_eq (a : X.Word) : F.obj (free₀ a) = φ.val₀ a := by
  induction a with
  | of a => exact hF.obj a
  | unit => exact hF.1.unit
  | tensor a b ha hb => exact (hF.1.tensorObj _ _).trans (congrArg₂ N.tensor.tensorObj ha hb)

theorem pair_eq (a b : X.Word) : (F.obj (free₀ a), F.obj (free₀ b)) = (φ.val₀ a, φ.val₀ b) :=
  Prod.ext (hF.obj_eq a) (hF.obj_eq b)

theorem triple_eq (a b c : X.Word) : ((F.obj (free₀ a), F.obj (free₀ b)), F.obj (free₀ c)) =
    ((φ.val₀ a, φ.val₀ b), φ.val₀ c) :=
  Prod.ext (hF.pair_eq a b) (hF.obj_eq c)

theorem map_eq {a b : X.Word} (f : X.Path₁ a b) : cell₁ (F.map (free₁ f)) = cell₁ (φ.val₁ f) := by
  induction f with
  | of f => exact hF.map f
  | id a => exact (cell₁_map_id F _).trans (congrArg (fun a => cell₁ (𝟙 a)) (hF.obj_eq a))
  | comp f g hf hg => exact (cell₁_map_comp F (free₁ f) (free₁ g)).trans (cell₁_comp hf hg)
  | tensor f g hf hg =>
    exact (hF.1.tensorHom _ _).trans (congrArg₂ (fun c d : Σ a b : N.carrier, a ⟶ b =>
      cell₁ (N.tensor.tensorHom c.2.2 d.2.2)) hf hg)
  | assoc a b c =>
    exact (hF.1.associator.hom_app ((free₀ a, free₀ b), free₀ c)).trans
      (congrArg (fun x => cell₁ (N.tensor.associator.hom.app x)) (hF.triple_eq a b c))
  | assocInv a b c =>
    exact (hF.1.associator.inv_app ((free₀ a, free₀ b), free₀ c)).trans
      (congrArg (fun x => cell₁ (N.tensor.associator.inv.app x)) (hF.triple_eq a b c))
  | left a =>
    exact (hF.1.leftUnitor.hom_app (free₀ a)).trans
      (congrArg (fun x => cell₁ (N.unit.leftUnitor.hom.app x)) (hF.obj_eq a))
  | leftInv a =>
    exact (hF.1.leftUnitor.inv_app (free₀ a)).trans
      (congrArg (fun x => cell₁ (N.unit.leftUnitor.inv.app x)) (hF.obj_eq a))
  | right a =>
    exact (hF.1.rightUnitor.hom_app (free₀ a)).trans
      (congrArg (fun x => cell₁ (N.unit.rightUnitor.hom.app x)) (hF.obj_eq a))
  | rightInv a =>
    exact (hF.1.rightUnitor.inv_app (free₀ a)).trans
      (congrArg (fun x => cell₁ (N.unit.rightUnitor.inv.app x)) (hF.obj_eq a))
  | braid a b =>
    exact (hF.1.braiding.hom_app (free₀ a, free₀ b)).trans
      (congrArg (fun x => cell₁ (N.str.braiding.hom.app x)) (hF.pair_eq a b))
  | braidInv a b =>
    exact (hF.1.braiding.inv_app (free₀ a, free₀ b)).trans
      (congrArg (fun x => cell₁ (N.str.braiding.inv.app x)) (hF.pair_eq a b))

theorem pair₁_eq {a b a' b' : X.Word} (f : X.Path₁ a a') (g : X.Path₁ b b') :
    cell₁ (F.map (free₁ f) ×ₘ F.map (free₁ g)) = cell₁ (φ.val₁ f ×ₘ φ.val₁ g) :=
  cell₁_prod (hF.map_eq f) (hF.map_eq g)

theorem triple₁_eq {a b c a' b' c' : X.Word} (f : X.Path₁ a a') (g : X.Path₁ b b')
    (h : X.Path₁ c c') : cell₁ ((F.map (free₁ f) ×ₘ F.map (free₁ g)) ×ₘ F.map (free₁ h)) =
      cell₁ ((φ.val₁ f ×ₘ φ.val₁ g) ×ₘ φ.val₁ h) :=
  cell₁_prod (hF.pair₁_eq f g) (hF.map_eq h)

theorem cell_eq {a b : X.ops₁.Obj} {f g : X.ops₁.Hom a b} (x : SymCell X.ops₁ f g) :
    cell₂ (F.map₂ (free₂ (.cell x))) = cell₂ (φ.val₂ (.cell x)) := by
  induction x with
  | assoc f g h =>
    exact (cell₂_map₂_associator F (free₁ f) (free₁ g) (free₁ h)).trans
      (cell₂_associator (hF.map_eq f) (hF.map_eq g) (hF.map_eq h))
  | leftUnit f =>
    exact (cell₂_map₂_leftUnitor F (free₁ f)).trans (cell₂_leftUnitor (hF.map_eq f))
  | rightUnit f =>
    exact (cell₂_map₂_rightUnitor F (free₁ f)).trans (cell₂_rightUnitor (hF.map_eq f))
  | tensorId a b =>
    exact (hF.1.tensorId (free₀ a) (free₀ b)).trans
      (congrArg (fun x => cell₂ (N.tensor.tensorIdIso x.1 x.2).hom) (hF.pair_eq a b))
  | tensorComp f f' g g' =>
    exact (hF.1.tensorComp (free₁ f) (free₁ f') (free₁ g) (free₁ g')).trans
      (cell₂_tensorator _ (hF.map_eq f) (hF.map_eq f') (hF.map_eq g) (hF.map_eq g'))
  | assocNat f g h =>
    exact (hF.1.associator.hom_naturality ((free₁ f ×ₘ free₁ g) ×ₘ free₁ h)).trans
      (congrArg (fun c : Σ a b : (N.carrier × N.carrier) × N.carrier, a ⟶ b =>
        cell₂ (N.tensor.associator.hom.naturality c.2.2).hom) (hF.triple₁_eq f g h))
  | assocInvNat f g h =>
    exact (hF.1.associator.inv_naturality ((free₁ f ×ₘ free₁ g) ×ₘ free₁ h)).trans
      (congrArg (fun c : Σ a b : (N.carrier × N.carrier) × N.carrier, a ⟶ b =>
        cell₂ (N.tensor.associator.inv.naturality c.2.2).hom) (hF.triple₁_eq f g h))
  | assocUnit a b c =>
    exact (hF.1.associator.unit_app ((free₀ a, free₀ b), free₀ c)).trans
      (congrArg (fun x => cell₂ (N.tensor.associator.unit.hom.as.app x)) (hF.triple_eq a b c))
  | assocCounit a b c =>
    exact (hF.1.associator.counit_app ((free₀ a, free₀ b), free₀ c)).trans
      (congrArg (fun x => cell₂ (N.tensor.associator.counit.hom.as.app x)) (hF.triple_eq a b c))
  | leftNat f =>
    exact (hF.1.leftUnitor.hom_naturality (free₁ f)).trans
      (congrArg (fun c : Σ a b : N.carrier, a ⟶ b =>
        cell₂ (N.unit.leftUnitor.hom.naturality c.2.2).hom) (hF.map_eq f))
  | leftInvNat f =>
    exact (hF.1.leftUnitor.inv_naturality (free₁ f)).trans
      (congrArg (fun c : Σ a b : N.carrier, a ⟶ b =>
        cell₂ (N.unit.leftUnitor.inv.naturality c.2.2).hom) (hF.map_eq f))
  | leftUnit₂ a =>
    exact (hF.1.leftUnitor.unit_app (free₀ a)).trans
      (congrArg (fun x => cell₂ (N.unit.leftUnitor.unit.hom.as.app x)) (hF.obj_eq a))
  | leftCounit a =>
    exact (hF.1.leftUnitor.counit_app (free₀ a)).trans
      (congrArg (fun x => cell₂ (N.unit.leftUnitor.counit.hom.as.app x)) (hF.obj_eq a))
  | rightNat f =>
    exact (hF.1.rightUnitor.hom_naturality (free₁ f)).trans
      (congrArg (fun c : Σ a b : N.carrier, a ⟶ b =>
        cell₂ (N.unit.rightUnitor.hom.naturality c.2.2).hom) (hF.map_eq f))
  | rightInvNat f =>
    exact (hF.1.rightUnitor.inv_naturality (free₁ f)).trans
      (congrArg (fun c : Σ a b : N.carrier, a ⟶ b =>
        cell₂ (N.unit.rightUnitor.inv.naturality c.2.2).hom) (hF.map_eq f))
  | rightUnit₂ a =>
    exact (hF.1.rightUnitor.unit_app (free₀ a)).trans
      (congrArg (fun x => cell₂ (N.unit.rightUnitor.unit.hom.as.app x)) (hF.obj_eq a))
  | rightCounit a =>
    exact (hF.1.rightUnitor.counit_app (free₀ a)).trans
      (congrArg (fun x => cell₂ (N.unit.rightUnitor.counit.hom.as.app x)) (hF.obj_eq a))
  | braidNat f g =>
    exact (hF.1.braiding.hom_naturality (free₁ f ×ₘ free₁ g)).trans
      (congrArg (fun c : Σ a b : N.carrier × N.carrier, a ⟶ b =>
        cell₂ (N.str.braiding.hom.naturality c.2.2).hom) (hF.pair₁_eq f g))
  | braidInvNat f g =>
    exact (hF.1.braiding.inv_naturality (free₁ f ×ₘ free₁ g)).trans
      (congrArg (fun c : Σ a b : N.carrier × N.carrier, a ⟶ b =>
        cell₂ (N.str.braiding.inv.naturality c.2.2).hom) (hF.pair₁_eq f g))
  | braidUnit a b =>
    exact (hF.1.braiding.unit_app (free₀ a, free₀ b)).trans
      (congrArg (fun x => cell₂ (N.str.braiding.unit.hom.as.app x)) (hF.pair_eq a b))
  | braidCounit a b =>
    exact (hF.1.braiding.counit_app (free₀ a, free₀ b)).trans
      (congrArg (fun x => cell₂ (N.str.braiding.counit.hom.as.app x)) (hF.pair_eq a b))
  | pentagonator a b c d =>
    exact (hF.1.pentagonator (free₀ a) (free₀ b) (free₀ c) (free₀ d)).trans
      (congrArg₂ (fun x y => cell₂ (N.pentagonator.app x.1 x.2 y.1 y.2).hom) (hF.pair_eq a b)
        (hF.pair_eq c d))
  | lambda a b =>
    exact (hF.1.lambda (free₀ a) (free₀ b)).trans
      (congrArg (fun x => cell₂ (N.unitors.lambda x.1 x.2).hom) (hF.pair_eq a b))
  | mu a b =>
    exact (hF.1.mu (free₀ a) (free₀ b)).trans
      (congrArg (fun x => cell₂ (N.unitors.mu x.1 x.2).hom) (hF.pair_eq a b))
  | rho a b =>
    exact (hF.1.rho (free₀ a) (free₀ b)).trans
      (congrArg (fun x => cell₂ (N.unitors.rho x.1 x.2).hom) (hF.pair_eq a b))
  | hexR a b c =>
    exact (hF.1.hexR (free₀ a) (free₀ b) (free₀ c)).trans
      (congrArg (fun x => cell₂ (N.str.hexagonators.hexR x.1.1 x.1.2 x.2).hom)
        (hF.triple_eq a b c))
  | hexS a b c =>
    exact (hF.1.hexS (free₀ a) (free₀ b) (free₀ c)).trans
      (congrArg (fun x => cell₂ (N.str.hexagonators.hexS x.1.1 x.1.2 x.2).hom)
        (hF.triple_eq a b c))
  | syllepsis a b =>
    exact (hF.1.syllepsis (free₀ a) (free₀ b)).trans
      (congrArg (fun x => cell₂ (N.str.syllepsis.app x.1 x.2).hom) (hF.pair_eq a b))

theorem map₂_free₂ {a b : X.Word} {f g : X.Path₁ a b} (p : X.Path₂ f g) :
    cell₂ (F.map₂ (free₂ p)) = cell₂ (φ.val₂ p) := by
  induction p with
  | of η => exact hF.map₂ η
  | id f => exact (congrArg cell₂ (F.map₂_id (free₁ f))).trans (cell₂_id (hF.map_eq f))
  | vcomp η θ hη hθ =>
    exact (congrArg cell₂ (F.map₂_comp (free₂ η) (free₂ θ))).trans (cell₂_comp hη hθ)
  | whiskerLeft f η hη =>
    exact (cell₂_map₂_whiskerLeft F (free₁ f) (free₂ η)).trans (cell₂_whiskerLeft (hF.map_eq f) hη)
  | whiskerRight η h hη =>
    exact (cell₂_map₂_whiskerRight F (free₂ η) (free₁ h)).trans
      (cell₂_whiskerRight hη (hF.map_eq h))
  | tensor η θ hη hθ =>
    exact (hF.1.tensorMap₂ (free₂ η) (free₂ θ)).trans
      (congrArg₂ (fun c d : Σ (a b : N.carrier) (f g : a ⟶ b), f ⟶ g =>
        cell₂ (N.tensor.tensor.map₂
          (c.2.2.2.2 ×ₘ d.2.2.2.2 : c.2.2.1 ×ₘ d.2.2.1 ⟶ c.2.2.2.1 ×ₘ d.2.2.2.1))) hη hθ)
  | cell x => exact hF.cell_eq x
  | cellInv x =>
    exact cell₂_inv (e := F.map₂Iso (SymOps.cellIso X.freeOps_laws₁ x))
      (e' := SymOps.isoOfBicat N (φ.evalCell x)) (hF.cell_eq x)

theorem map₂_eq {a b : X.free.carrier} {f g : a ⟶ b} (η : f ⟶ g) :
    cell₂ (F.map₂ η) = cell₂ (φ.val η) := by
  obtain ⟨p⟩ := η
  exact hF.map₂_free₂ p

end IsExtension

end Map

end CellTypes

end ComplementaryLemmas
