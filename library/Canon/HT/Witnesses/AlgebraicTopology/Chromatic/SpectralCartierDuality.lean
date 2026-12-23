/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicTopology.Chromatic.SpectralCartierDuality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.RingTheory.Flat.Basic

universe u v w

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace HT.Witnesses.AlgebraicTopology.Chromatic.SpectralCartierDuality

open AlgebraicGeometry.Spectral


section HoNerve

open SSet

variable (D : Type u) [Category.{v} D]

/-- The functor `ho N(D) ⥤ D`. -/
def toCat : ((truncation 2).obj (nerve D)).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv e)
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp h)

/-- The functor `D ⥤ ho N(D)`. -/
def ofCat : D ⥤ ((truncation 2).obj (nerve D)).HomotopyCategory where
  obj c := Truncated.HomotopyCategory.mk (nerveEquiv.symm c)
  map f := Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  map_id c := by
    rw [nerve.edgeMk_id]
    exact Truncated.HomotopyCategory.homMk_id _
  map_comp f g := (Truncated.HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.toTruncated).symm

theorem toCat_map_homMk {x y : (nerve D) _⦋0⦌} (e : ((truncation 2).obj (nerve D)).Edge x y) :
    (toCat D).map (Truncated.HomotopyCategory.homMk e) = nerve.homEquiv e :=
  Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _

theorem toCat_map_edgeMk {a b : D} (f : a ⟶ b) :
    (toCat D).map (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated) = f :=
  (toCat_map_homMk D _).trans (nerve.homEquiv_edgeMk f)

/-- `ofCat ⋙ toCat ≅ 𝟭`. -/
def ofCatCompToCat : ofCat D ⋙ toCat D ≅ 𝟭 D :=
  NatIso.ofComponents (fun c => Iso.refl c) (fun f =>
    (Category.comp_id _).trans ((toCat_map_edgeMk D f).trans (Category.id_comp f).symm))

/-- `𝟭 ≅ toCat ⋙ ofCat`. -/
def toCatCompOfCat : 𝟭 _ ≅ toCat D ⋙ ofCat D :=
  Truncated.HomotopyCategory.mkNatIso
    (fun x => eqToIso (congrArg Truncated.HomotopyCategory.mk
      (nerveEquiv.symm_apply_apply x).symm))
    (fun x y e => by
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
      obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.ofTruncated e)
      obtain rfl : e = (nerve.edgeMk f).toTruncated := hf.symm
      rw [Functor.id_map, Functor.comp_map]
      erw [toCat_map_edgeMk D f]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `ho N(D) ≌ D`. -/
def hoEquiv : ((truncation 2).obj (nerve D)).HomotopyCategory ≌ D :=
  CategoryTheory.Equivalence.mk (toCat D) (ofCat D) (toCatCompOfCat D) (ofCatCompToCat D)

/-- `ho N(D) ⥤ D` is fully faithful. -/
def ff : (toCat D).FullyFaithful := (hoEquiv D).fullyFaithfulFunctor

/-- `toCat` on `hoFunctor.obj (N D)`, where `SSet.hoObj` lives. -/
def hoToCat : hoFunctor.obj (nerve D) ⥤ D := toCat D

/-- `hoToCat` is fully faithful. -/
def hoFF : (hoToCat D).FullyFaithful := ff D

theorem hoToCat_map_homMk {x y : (nerve D) _⦋0⦌} (e : ((truncation 2).obj (nerve D)).Edge x y) :
    (hoToCat D).map (Truncated.HomotopyCategory.homMk e) = nerve.homEquiv e :=
  toCat_map_homMk D e

theorem hoToCat_map_edgeMk {a b : D} (f : a ⟶ b) :
    (hoToCat D).map (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated) = f :=
  toCat_map_edgeMk D f

end HoNerve

section NerveOp

open SSet

/-- `Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ`, `i ↦ rev i`. -/
def revFunctor (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := Opposite.op i.rev
  map f := (homOfLE (Fin.rev_le_rev.2 (leOfHom f))).op

theorem map_op_eq_of_eq {C : Type u} [Category.{v} C] {E : Type w} [Category.{v} E] {n : ℕ}
    (σ : Fin (n + 1) ⥤ C) (F : Cᵒᵖ ⥤ E) {a b a' b' : Fin (n + 1)} (f : a ⟶ b) (f' : a' ⟶ b')
    (ha : a = a') (hb : b = b') :
    F.map (σ.map f).op = eqToHom (by rw [hb]) ≫ F.map (σ.map f').op ≫ eqToHom (by rw [ha]) := by
  subst ha hb
  simp [Subsingleton.elim f f']

/-- The map `N(C)^op → N(D)` of a functor `F : Cᵒᵖ ⥤ D`, `σ ↦ F ∘ σ^op ∘ rev`. -/
def nerveOpMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : Cᵒᵖ ⥤ D) :
    (nerve C).op ⟶ nerve D where
  app n := ↾fun σ => revFunctor _ ⋙ (opObjEquiv σ : ComposableArrows C _).op ⋙ F
  naturality n m θ := by
    ext σ
    have h (k : Fin ((Opposite.unop m).len + 1)) :
        (SimplexCategory.rev.map θ.unop).toOrderHom k.rev = (θ.unop.toOrderHom k).rev := by
      rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)
    · show F.obj (Opposite.op ((opObjEquiv σ : ComposableArrows C _).obj
        ((SimplexCategory.rev.map θ.unop).toOrderHom i.rev))) =
        F.obj (Opposite.op ((opObjEquiv σ : ComposableArrows C _).obj (θ.unop.toOrderHom i).rev))
      rw [h]
    · exact map_op_eq_of_eq (opObjEquiv σ : ComposableArrows C _) F _ _ (h j) (h i)

end NerveOp

noncomputable section Model

open SSet Opposite TypeCat SimplicialObject.Truncated

/-- The vertex of `Fun(A, B)` named by a map `f : A ⟶ B`. -/
def vtx {A B : SSet.{u}} (f : A ⟶ B) : ((ihom A).obj B) _⦋0⦌ :=
  yonedaEquiv (curry (fst A Δ[0] ≫ f))

/-- `N(C) × N(D) → N(C × D)`. -/
def nerveProd (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- `Fun(N C, N D) → Fun(ho N C, D)` on homotopy categories. -/
def funToCat (C D : Type u) [Category.{v} C] [Category.{v} D] :
    ((truncation 2).obj ((ihom (nerve C)).obj (nerve D))).HomotopyCategory ⥤
      (((truncation 2).obj (nerve C)).HomotopyCategory ⥤ D) :=
  (Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _).flip ⋙
    (Functor.whiskeringRight _ _ _).obj
      (Truncated.mapHomotopyCategory ((truncation 2).map ((ihom.ev (nerve C)).app (nerve D))) ⋙
        toCat D)

open Truncated Truncated.HomotopyCategory in
/-- `curriedInverse` on an edge, at a vertex. -/
theorem curriedInverse_map_homMk_app {X Y : Truncated.{u} 2} {x₀ x₁ : X _⦋0⦌₂} (e : Edge x₀ x₁)
    (y : Y _⦋0⦌₂) :
    ((BinaryProduct.curriedInverse X Y).map (homMk e)).app (mk y) =
      homMk (V := X ⊗ Y) (x₀ := (x₀, y)) (x₁ := (x₁, y)) (e.tensor (.id y)) := by
  unfold BinaryProduct.curriedInverse
  erw [lift_map_homMk]
  rfl

/-- `funToCat` on the vertex of `N F`, at an object. -/
theorem funToCat_obj_obj {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) (c : C) :
    ((funToCat C D).obj (Truncated.HomotopyCategory.mk (vtx (nerveMap F)))).obj
      (Truncated.HomotopyCategory.mk (nerveEquiv.symm c)) = F.obj c := rfl

/-- `funToCat` on the vertex of `N F`, at the edge of a morphism. -/
theorem funToCat_obj_map {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) {c c' : C}
    (g : c ⟶ c') :
    ((funToCat C D).obj (Truncated.HomotopyCategory.mk (vtx (nerveMap F)))).map
      (Truncated.HomotopyCategory.homMk (nerve.edgeMk g)) = F.map g := by
  dsimp only [funToCat, Functor.comp_obj, Functor.flip_obj_map, Functor.whiskeringRight_obj_obj,
    Functor.comp_map]
  erw [curriedInverse_map_homMk_app, Truncated.mapHomotopyCategory_homMk]
  unfold toCat
  erw [Truncated.HomotopyCategory.lift_map_homMk]
  change nerve.homEquiv ((nerve.edgeMk g).map (nerveMap F)) = _
  erw [nerve.homEquiv_apply]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Helper (Yoneda through the homotopy category): if the vertices of `Fun(N C, N(Type))` named by
`Hom(B, -)` and `Hom(B', -)` are isomorphic in the homotopy category, then `B ≅ B'`. -/
theorem nonempty_iso_of_coyoneda {C : Type (v + 1)} [Category.{v} C] {B B' : C}
    (e : SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B)))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B'))))) :
    Nonempty (B ≅ B') := by
  let α := (funToCat C (Type v)).mapIso e
  let b := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (nerveEquiv.symm B)
  let b' := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (nerveEquiv.symm B')
  let x : B ⟶ B' := α.inv.app b' (𝟙 B')
  let y : B' ⟶ B := α.hom.app b (𝟙 B)
  have h₁ := NatTrans.naturality_apply α.hom (Truncated.HomotopyCategory.homMk (nerve.edgeMk x))
    (𝟙 B)
  have h₂ := NatTrans.naturality_apply α.inv (Truncated.HomotopyCategory.homMk (nerve.edgeMk y))
    (𝟙 B')
  erw [funToCat_obj_map, funToCat_obj_map] at h₁ h₂
  refine ⟨⟨x, y, ?_, ?_⟩⟩
  · exact (h₂.symm.trans (congrArg (α.inv.app b) (Category.id_comp y))).trans
      (Iso.hom_inv_id_app_apply α b (𝟙 B))
  · exact (h₁.symm.trans (congrArg (α.hom.app b') (Category.id_comp x))).trans
      (Iso.inv_hom_id_app_apply α b' (𝟙 B'))

variable (R : Type) [CommRing R]

/-- The units functor `B ↦ Bˣ`, written additively, as a `ℤ`-module. -/
def unitsFunctor : CommAlgCat.{0} R ⥤ ModuleCat.{0} ℤ where
  obj B := ModuleCat.of ℤ (Additive Bˣ)
  map f := ModuleCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive.toIntLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The commutative `R`-algebra of a vertex of `N(CAlg_R)`. -/
abbrev algOf (B : (nerve (CommAlgCat.{0} R)) _⦋0⦌) : CommAlgCat.{0} R := nerveEquiv B

/-- Whether `B` is finite flat over `R` depends only on the nerve of the functor `Hom(B, -)`, up to
isomorphism in the homotopy category. -/
theorem finite_flat_of_coyoneda_iso {B B' : CommAlgCat.{0} R}
    (e : SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B)))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B')))))
    (h : Module.Finite R B ∧ Module.Flat R B) : Module.Finite R B' ∧ Module.Flat R B' := by
  obtain ⟨hfin, hflat⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_coyoneda e
  let l := (CommAlgCat.algEquivOfIso i).toLinearEquiv
  exact ⟨Module.Finite.equiv l, Module.Flat.of_linearEquiv l.symm⟩

/-- `R` as an object of `CAlg_R`. -/
abbrev Rc : CommAlgCat.{0} R := CommAlgCat.of R R

/-- Cochains of a discrete space: `X ↦ R^X`, contravariant in `X`. -/
def cochainFunctor : (Type)ᵒᵖ ⥤ CommAlgCat.{0} R where
  obj X := CommAlgCat.of R (X.unop → R)
  map g := CommAlgCat.ofHom (AlgHom.pi fun x => Pi.evalAlgHom R (fun _ => R) (g.unop x))

/-- Evaluation `R^X → R` at a point `x`. -/
def evalAt {X : Type} (x : X) : CommAlgCat.of R (X → R) ⟶ Rc R :=
  CommAlgCat.ofHom (Pi.evalAlgHom R (fun _ : X => R) x)

/-- A map of hom-sets is bijective if it is, after two fully faithful functors, an
equivalence. -/
theorem bijective_of_fullyFaithful {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {F : C₁ ⥤ D₁} {G : C₂ ⥤ D₂} (hF : F.FullyFaithful)
    (hG : G.FullyFaithful) {X Y : C₁} {P Q : C₂} (φ : (X ⟶ Y) → (P ⟶ Q))
    (e : (F.obj X ⟶ F.obj Y) ≃ (G.obj P ⟶ G.obj Q)) (h : ∀ f, G.map (φ f) = e (F.map f)) :
    Function.Bijective φ := by
  have : φ = hG.preimage ∘ e ∘ F.map :=
    funext fun f => hG.map_injective (by rw [h, Function.comp_apply, Function.comp_apply,
      hG.map_preimage])
  rw [this]
  exact hG.homEquiv.symm.bijective.comp (e.bijective.comp hF.homEquiv.bijective)

/-- An edge of a nerve whose arrow is `g` maps to `g` in the homotopy category. -/
theorem homEquiv_eq_of_arrow_eq {D : Type u} [Category.{v} D] {x y : (nerve D) _⦋0⦌}
    (e : (nerve D).Edge x y) (g : nerveEquiv x ⟶ nerveEquiv y)
    (h : Arrow.mk e.edge.hom = Arrow.mk g) : nerve.homEquiv e = g := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g₀, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact (Arrow.mk_inj _ _).1 h

/-- `Hom(A, R^X) ≃ (X → Hom(A, R))`. -/
def cochainEquiv (A : CommAlgCat.{0} R) (X : Type) :
    (A ⟶ CommAlgCat.of R (X → R)) ≃ (X → (A ⟶ Rc R)) where
  toFun h x := h ≫ evalAt R x
  invFun g := CommAlgCat.ofHom (AlgHom.pi fun x => (g x).hom)
  left_inv h := by ext a; rfl
  right_inv g := by funext x; ext a; rfl

/-- `Hom_R(R^{(X)}, M) ≃ (X → Hom_R(R, M))`. -/
def chainEquiv (X : Type) (M : ModuleCat.{0} R) :
    (ModuleCat.of R (X →₀ R) ⟶ M) ≃ (X → (ModuleCat.of R R ⟶ M)) where
  toFun g x := ModuleCat.ofHom (Finsupp.lsingle (R := R) (M := R) x) ≫ g
  invFun φ := ModuleCat.ofHom (Finsupp.lsum R fun x => (φ x).hom)
  left_inv g := by ext x; simp
  right_inv φ := by funext x; ext; simp

/-- `R` as an object of `Mod_R`. -/
abbrev Rm : ModuleCat.{0} R := ModuleCat.of R R

/-- `Map(f, R) : Hom(A', R) → Hom(A, R)`, precomposition with `f`. -/
def mapToBase {A A' : (nerve (CommAlgCat.{0} R)) _⦋0⦌} (f : SSet.hoObj A ⟶ SSet.hoObj A') :
    SSet.hoObj (X := nerve Type) (nerveEquiv.symm (algOf R A' ⟶ Rc R)) ⟶
      SSet.hoObj (X := nerve Type) (nerveEquiv.symm (algOf R A ⟶ Rc R)) :=
  (hoFF Type).preimage
    (↾fun φ : algOf R A' ⟶ Rc R => (hoToCat (CommAlgCat.{0} R)).map f ≫ φ)

/-- `Map(R, g) : Hom(R, M) → Hom(R, M')`, postcomposition with `g`. -/
def mapFromUnit {M M' : (nerve (ModuleCat.{0} R)) _⦋0⦌} (g : SSet.hoObj M ⟶ SSet.hoObj M') :
    SSet.hoObj (X := nerve Type) (nerveEquiv.symm (Rm R ⟶ nerveEquiv M)) ⟶
      SSet.hoObj (X := nerve Type) (nerveEquiv.symm (Rm R ⟶ nerveEquiv M')) :=
  (hoFF Type).preimage (↾fun φ : Rm R ⟶ nerveEquiv M => φ ≫ (hoToCat _).map g)

theorem mapToBase_comp {A A' A'' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (f : SSet.hoObj A ⟶ SSet.hoObj A') (g : SSet.hoObj A' ⟶ SSet.hoObj A'') :
    mapToBase R (f ≫ g) = mapToBase R g ≫ mapToBase R f := (hoFF Type).map_injective (by
  rw [mapToBase, mapToBase, mapToBase, (hoToCat Type).map_comp, (hoFF Type).map_preimage,
    (hoFF Type).map_preimage, (hoFF Type).map_preimage, (hoToCat (CommAlgCat.{0} R)).map_comp]
  exact congrArg TypeCat.ofHom (funext fun (φ : algOf R A'' ⟶ Rc R) => Category.assoc _ _ _))

theorem mapToBase_id (A : (nerve (CommAlgCat.{0} R)) _⦋0⦌) :
    mapToBase R (𝟙 (SSet.hoObj A)) = 𝟙 _ := (hoFF Type).map_injective (by
  rw [mapToBase, (hoFF Type).map_preimage, (hoToCat Type).map_id,
    (hoToCat (CommAlgCat.{0} R)).map_id]
  exact congrArg TypeCat.ofHom (funext fun (φ : algOf R A ⟶ Rc R) => Category.id_comp φ))

/-- `C*(X; R) = R^X` as a vertex of `N(CAlg_R)`. -/
abbrev cochObj (X : (nerve Type) _⦋0⦌) : (nerve (CommAlgCat.{0} R)) _⦋0⦌ :=
  (nerveOpMap (cochainFunctor R)).app _ (opObjEquiv.symm X)

/-- The unit `η_X : X → Map(R^X, R)`, `x ↦ ev_x`. -/
def unitMap (X : (nerve Type) _⦋0⦌) :
    SSet.hoObj X ⟶
      SSet.hoObj (X := nerve Type) (nerveEquiv.symm (algOf R (cochObj R X) ⟶ Rc R)) :=
  (hoFF Type).preimage (↾fun x : nerveEquiv X => evalAt R x)

theorem unitMap_bijective (A : (nerve (CommAlgCat.{0} R)) _⦋0⦌) (X : (nerve Type) _⦋0⦌) :
    Function.Bijective fun f : SSet.hoObj A ⟶ SSet.hoObj (cochObj R X) =>
      unitMap R X ≫ mapToBase R f := by
  refine bijective_of_fullyFaithful (hoFF (CommAlgCat.{0} R)) (hoFF Type) _
    ((cochainEquiv R (algOf R A) (nerveEquiv X)).trans TypeCat.homEquiv.symm) fun f => ?_
  rw [CategoryTheory.Functor.map_comp, mapToBase, unitMap, (hoFF Type).map_preimage,
    (hoFF Type).map_preimage]
  rfl

theorem comp_evalAt {a b : Type} (f : a ⟶ b) (x : a) :
    (cochainFunctor R).map f.op ≫ evalAt R x = evalAt R (f x) := by
  ext φ
  rfl

/-- The unit `X → Map(R, R^{(X)})`, `x ↦ (r ↦ r • x)`. -/
def chainsUnit (X : (nerve Type) _⦋0⦌) :
    SSet.hoObj X ⟶ SSet.hoObj (X := nerve Type)
      (nerveEquiv.symm (Rm R ⟶ nerveEquiv ((nerveMap (ModuleCat.free R)).app _ X))) :=
  (hoFF Type).preimage
    (↾fun x : nerveEquiv X => ModuleCat.ofHom (Finsupp.lsingle (R := R) (M := R) x))

theorem chainsUnit_bijective (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) (X : (nerve Type) _⦋0⦌) :
    Function.Bijective fun g : SSet.hoObj ((nerveMap (ModuleCat.free R)).app _ X) ⟶
        SSet.hoObj M => chainsUnit R X ≫ mapFromUnit R g := by
  refine bijective_of_fullyFaithful (hoFF (ModuleCat.{0} R)) (hoFF Type) _
    ((chainEquiv R (nerveEquiv X) (nerveEquiv M)).trans TypeCat.homEquiv.symm) fun g => ?_
  rw [CategoryTheory.Functor.map_comp, mapFromUnit, chainsUnit, (hoFF Type).map_preimage,
    (hoFF Type).map_preimage]
  rfl

theorem mapFromUnit_id (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) :
    mapFromUnit R (𝟙 (SSet.hoObj M)) = 𝟙 _ := (hoFF Type).map_injective (by
  rw [mapFromUnit, (hoFF Type).map_preimage, (hoToCat Type).map_id,
    (hoToCat (ModuleCat.{0} R)).map_id]
  exact congrArg TypeCat.ofHom (funext fun (φ : Rm R ⟶ nerveEquiv M) => Category.comp_id φ))

theorem mapFromUnit_comp {M M' M'' : (nerve (ModuleCat.{0} R)) _⦋0⦌}
    (g : SSet.hoObj M ⟶ SSet.hoObj M') (h : SSet.hoObj M' ⟶ SSet.hoObj M'') :
    mapFromUnit R (g ≫ h) = mapFromUnit R g ≫ mapFromUnit R h := (hoFF Type).map_injective (by
  rw [mapFromUnit, mapFromUnit, mapFromUnit, (hoToCat Type).map_comp, (hoFF Type).map_preimage,
    (hoFF Type).map_preimage, (hoFF Type).map_preimage, (hoToCat (ModuleCat.{0} R)).map_comp]
  exact congrArg TypeCat.ofHom (funext fun (φ : Rm R ⟶ nerveEquiv M) =>
    (Category.assoc _ _ _).symm))

/-- The point `id_R : pt → Map(R, R)`. -/
def pointUnit : SSet.hoObj (X := nerve Type) (nerveEquiv.symm PUnit) ⟶
    SSet.hoObj (X := nerve Type) (nerveEquiv.symm (Rm R ⟶ Rm R)) :=
  (hoFF Type).preimage (↾fun _ : PUnit => 𝟙 (Rm R))

/-- `N(Cᵒᵖ) → Fun(N C, N(Type))`, `B ↦ Hom(B, -)`. -/
def coyonedaMap (C : Type 1) [Category.{0} C] : nerve Cᵒᵖ ⟶ (ihom (nerve C)).obj (nerve Type) :=
  curry (nerveProd C Cᵒᵖ ≫ nerveMap (CategoryTheory.Prod.swap C Cᵒᵖ ⋙ Functor.uncurry.obj coyoneda))

theorem coyonedaMap_app (C : Type 1) [Category.{0} C] (B : C) :
    (coyonedaMap C).app (op ⦋0⦌) (nerveEquiv.symm (op B) : (nerve Cᵒᵖ) _⦋0⦌) =
      vtx (nerveMap (coyoneda.obj (op B))) := by
  rw [show (coyonedaMap C).app (op ⦋0⦌) (nerveEquiv.symm (op B) : (nerve Cᵒᵖ) _⦋0⦌) =
      yonedaEquiv (yonedaEquiv.symm (nerveEquiv.symm (op B) : (nerve Cᵒᵖ) _⦋0⦌) ≫
        coyonedaMap C) by
    rw [yonedaEquiv_comp]
    exact congrArg _ (Equiv.apply_symm_apply _ _).symm]
  unfold vtx coyonedaMap
  rw [← curry_natural_left]
  congr 2
  ext n x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  ext φ
  exact congrArg (· ≫ _) (Category.id_comp _)

end Model

end HT.Witnesses.AlgebraicTopology.Chromatic.SpectralCartierDuality

