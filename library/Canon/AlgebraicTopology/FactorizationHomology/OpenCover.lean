import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.AlgebraicTopology.FactorizationHomology.Operad
import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.Topology.GDelta.Basic

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace

noncomputable section

namespace TopologicalSpace

variable (X : Type*) [TopologicalSpace X]

/-- `B(X)`: the poset, under inclusion, of open Fσ subsets of `X` (open sets whose complement is
a countable intersection of opens).
See more: Lurie, Higher Algebra, Notation A.9.1.
Catalogue: qt-def-b-x-the-poset-of-open-f-sigma-subsets-of-x. -/
abbrev OpenFσ : Type _ := {U : Opens X // IsGδ (U : Set X)ᶜ}

variable {X} in
/-- Preimage `U ↦ f⁻¹U` along a continuous map, monotone `B(X) → B(X')`.
See more: Lurie, Higher Algebra, p. 1458-1459, prose (unlabeled, following Remark A.9.7).
Catalogue: qt-con-the-comparison-map-phi-x-x-f-psi-x-to-psi-x-r-for-a-map-of-s. -/
def OpenFσ.comap {X' : Type*} [TopologicalSpace X'] (f : C(X', X)) :
    OpenFσ X →o OpenFσ X' where
  toFun U := ⟨Opens.comap f U.1, by
    simpa only [Opens.coe_comap, Set.preimage_compl] using U.2.preimage f.continuous⟩
  monotone' _ _ h := OrderHomClass.mono (Opens.comap f) h

/-- A sequential union: an increasing sequence `X₀ ⊆ X₁ ⊆ ⋯` of open subspaces with union
`X`.
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, §1.1, unnumbered
(p. 9, prose).
Catalogue: qt-def-sequential-union. -/
structure SequentialUnion where
  /-- The open subspace `Xᵢ`. -/
  toFun : ℕ → Opens X
  /-- `Xᵢ ⊆ Xᵢ₊₁`. -/
  monotone : Monotone toFun
  /-- `⋃ Xᵢ = X`. -/
  iSup_eq_top : ⨆ i, toFun i = ⊤

end TopologicalSpace

namespace SSet

variable {S : SSet.{0}}

/-- `Fun_S(A, Y)`: its `n`-simplices are the maps `A × Δⁿ → Y` over `S`.
See more: Lurie, Higher Algebra, Construction A.9.2.
Catalogue: qt-con-the-functor-psi-x-n-a-x-o-to-p-b-x. -/
def overFun (A Y : Over S) : SSet.{0} where
  obj n := {g : A.left ⊗ stdSimplex.obj n.unop ⟶ Y.left // g ≫ Y.hom = fst _ _ ≫ A.hom}
  map f := ↾fun g => ⟨(A.left ◁ SSet.stdSimplex.map f.unop) ≫ g.1, by
    simp only [Category.assoc, g.2, whiskerLeft_fst_assoc]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <| by
    simp only [unop_id, CategoryTheory.Functor.map_id SSet.stdSimplex, whiskerLeft_id,
      Category.id_comp, Subtype.coe_eta, TypeCat.ofHom_apply, id_apply]
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <| by
    simp only [unop_comp, CategoryTheory.Functor.map_comp SSet.stdSimplex, whiskerLeft_comp,
      Category.assoc, TypeCat.ofHom_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

/-- Functoriality of `Fun_S(A, Y)`: restriction along `A' → A`, composition with `Y → Y'`.
See more: Lurie, Higher Algebra, Construction A.9.2.
Catalogue: qt-con-the-functor-psi-x-n-a-x-o-to-p-b-x. -/
def overFunMap {A A' Y Y' : Over S} (k : A' ⟶ A) (φ : Y ⟶ Y') :
    overFun A Y ⟶ overFun A' Y' where
  app _ := ↾fun g => ⟨(k.left ▷ _) ≫ g.1 ≫ φ.left, by
    simp only [Category.assoc, Over.w, g.2, whiskerRight_fst_assoc]⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun g => Subtype.ext <|
    show (k.left ▷ _) ≫ ((A.left ◁ SSet.stdSimplex.map f.unop) ≫ g.1) ≫ φ.left =
      (A'.left ◁ SSet.stdSimplex.map f.unop) ≫ (k.left ▷ _) ≫ g.1 ≫ φ.left by
    simp only [Category.assoc, whisker_exchange_assoc]

/-- `Fun_S(A, Y) ≅ Map_S(A, Y)`: a map `A × Δⁿ → Y` over `S` is the same as an `n`-simplex of the
mapping space `overSHom A Y` of `SSet/S` (the fibre of `sHom A Y → sHom A S` over `A → S`).
See more: Lurie, Higher Algebra, Construction A.9.2.
Catalogue: qt-con-the-functor-psi-x-n-a-x-o-to-p-b-x. -/
def overFunIsoOverSHom (A Y : Over S) : overFun A Y ≅ overSHom A Y :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun g :=
        ⟨{ app m f := ↾fun a => g.1.app m (a, stdSimplex.objEquiv.symm f.unop)
           naturality {m m'} φ f := by
             ext a
             exact types_congr_hom (g.1.naturality φ) (a, stdSimplex.objEquiv.symm f.unop) },
          fun m f => by
            ext a
            exact types_congr_hom (congr_app g.2 m) (a, stdSimplex.objEquiv.symm f.unop)⟩
      invFun σ :=
        ⟨{ app m := ↾fun x => σ.1.app m (stdSimplex.objEquiv x.2).op x.1
           naturality {m m'} φ := by
             ext x
             exact types_congr_hom (σ.1.naturality φ (stdSimplex.objEquiv x.2).op) x.1 },
          by
            ext m x
            exact types_congr_hom (σ.2 m (stdSimplex.objEquiv x.2).op) x.1⟩
      left_inv g := by
        apply Subtype.ext
        ext m ⟨a, x⟩
        rfl
      right_inv σ := by
        apply Subtype.ext
        apply Functor.HomObj.ext
        funext m f
        ext a
        rfl }) fun {n n'} h => by
    ext g
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    ext a
    rfl

end SSet

namespace SSet

variable {P Q R W : SSet.{0}}

/-- Evaluation `R^J → R` of the coherent-isomorphism path object at a vertex of `J`.
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def isoPathEval (R : SSet.{0}) (x : coherentIso.{0} _⦋0⦌) : (ihom coherentIso).obj R ⟶ R :=
  lift (const x) (𝟙 _) ≫ (ihom.ev coherentIso).app R

/-- The homotopy fibre product `P ×ʰ_R Q = P ×_R R^J ×_R Q` for the Joyal model structure
(`J` the nerve of the walking isomorphism).
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def joyalFiberProduct (p : P ⟶ R) (q : Q ⟶ R) : SSet.{0} :=
  pullback (pullback.snd p (isoPathEval R coherentIso.x₀) ≫ isoPathEval R coherentIso.x₁) q

/-- The comparison functor `f : W → P ×ʰ_R Q` of a commuting square (constant paths).
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def joyalFiberProduct.lift {p : P ⟶ R} {q : Q ⟶ R} (a : W ⟶ P) (b : W ⟶ Q)
    (w : a ≫ p = b ≫ q) : W ⟶ joyalFiberProduct p q :=
  pullback.lift (pullback.lift a (b ≫ q ≫ MonoidalClosed.curry (snd _ _)) (by
    rw [w, Category.assoc, Category.assoc, isoPathEval, ← Category.assoc (MonoidalClosed.curry _),
      CartesianMonoidalCategory.comp_lift, comp_const, Category.comp_id,
      show CartesianMonoidalCategory.lift (const coherentIso.x₀ : R ⟶ coherentIso)
          (MonoidalClosed.curry (snd coherentIso R)) =
        CartesianMonoidalCategory.lift (const coherentIso.x₀) (𝟙 R) ≫
          (coherentIso ◁ MonoidalClosed.curry (snd coherentIso R)) by
        simp only [lift_whiskerLeft, Category.id_comp],
      Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      CartesianMonoidalCategory.lift_snd, Category.comp_id])) b
    (by
      rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, isoPathEval,
        ← Category.assoc (MonoidalClosed.curry _), CartesianMonoidalCategory.comp_lift, comp_const,
        Category.comp_id,
        show CartesianMonoidalCategory.lift (const coherentIso.x₁ : R ⟶ coherentIso)
            (MonoidalClosed.curry (snd coherentIso R)) =
          CartesianMonoidalCategory.lift (const coherentIso.x₁) (𝟙 R) ≫
            (coherentIso ◁ MonoidalClosed.curry (snd coherentIso R)) by
          simp only [lift_whiskerLeft, Category.id_comp],
        Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      CartesianMonoidalCategory.lift_snd, Category.comp_id])

/-- The projection `P ×ʰ_R Q → P`.
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def joyalFiberProduct.fst (p : P ⟶ R) (q : Q ⟶ R) : joyalFiberProduct p q ⟶ P :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The projection `P ×ʰ_R Q → R^J` to the path joining the images in `R`.
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def joyalFiberProduct.path (p : P ⟶ R) (q : Q ⟶ R) :
    joyalFiberProduct p q ⟶ (ihom coherentIso).obj R :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The projection `P ×ʰ_R Q → Q`.
See more: Lurie, Higher Algebra, Remark 5.1.3.7.
Catalogue: qt-con-homotopy-fiber-product-s-and-the-comparison-functor-f-recast. -/
def joyalFiberProduct.snd (p : P ⟶ R) (q : Q ⟶ R) : joyalFiberProduct p q ⟶ Q :=
  pullback.snd _ _

end SSet
