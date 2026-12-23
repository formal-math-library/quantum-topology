/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicTopology.Chromatic.OrientedDeformation
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace HT.Witnesses.AlgebraicTopology.Chromatic.OrientedDeformation

/-- The functor `Fin (n + 1) ⥤ Fin 2` of an `n`-simplex of `Δ[1]`. -/
def tf {n : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{1}).obj n) : Fin (n.unop.len + 1) ⥤ Fin 2 :=
  (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x)).toFunctor

/-- The map `Δ[1] ⊗ Δ[1] → N(C)` of a square `G : [1] × [1] ⥤ C`. -/
def sqMap {C : Type 1} [Category.{0} C] (G : Fin 2 × Fin 2 ⥤ C) : Δ[1] ⊗ Δ[1] ⟶ nerve C where
  app _ := TypeCat.ofHom fun p => (tf p.1).prod' (tf p.2) ⋙ G
  naturality _ _ _ := rfl

/-- The edge `0 ⟶ 1` of `[1]`. -/
abbrev e01 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The commutative square `t ≫ r = l ≫ b` as a functor `[1] × [1] ⥤ C`, `(i, j) ↦` column `i`
at `j`: column `0` is `l`, column `1` is `r`, row `0` is `t`, row `1` is `b`. -/
def sq {C : Type 1} [Category.{0} C] {X₀₀ X₁₀ X₀₁ X₁₁ : C} (t : X₀₀ ⟶ X₁₀) (l : X₀₀ ⟶ X₀₁)
    (r : X₁₀ ⟶ X₁₁) (b : X₀₁ ⟶ X₁₁) (w : t ≫ r = l ≫ b) : Fin 2 × Fin 2 ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ l) (G := ComposableArrows.mk₁ r) t b
      w.symm))

section
variable {C : Type 1} [Category.{0} C] {X₀₀ X₁₀ X₀₁ X₁₁ : C} (t : X₀₀ ⟶ X₁₀) (l : X₀₀ ⟶ X₀₁)
    (r : X₁₀ ⟶ X₁₁) (b : X₀₁ ⟶ X₁₁) (w : t ≫ r = l ≫ b)

theorem sq_map_row₀ :
    (sq t l r b w).map ((e01, 𝟙 0) : ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 0)) = t := by
  simp [sq]; rfl

theorem sq_map_row₁ :
    (sq t l r b w).map ((e01, 𝟙 1) : ((0 : Fin 2), (1 : Fin 2)) ⟶ (1, 1)) = b := by
  simp [sq]; rfl

theorem sq_map_col₀ :
    (sq t l r b w).map ((𝟙 0, e01) : ((0 : Fin 2), (0 : Fin 2)) ⟶ (0, 1)) = l := by
  simp [sq]; erw [Category.id_comp]; rfl

theorem sq_map_col₁ :
    (sq t l r b w).map ((𝟙 1, e01) : ((1 : Fin 2), (0 : Fin 2)) ⟶ (1, 1)) = r := by
  simp [sq]; erw [Category.id_comp]; rfl

end

/-- `s : Δ¹ × Δ¹ → N(Set)` is (the nerve of) a pullback square of sets. -/
def IsPb (s : Δ[1] ⊗ Δ[1] ⟶ nerve Type) : Prop :=
  ∃ G : Fin 2 × Fin 2 ⥤ Type,
    IsPullback (G.map ((e01, 𝟙 0) : ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 0)))
      (G.map ((𝟙 0, e01) : ((0 : Fin 2), (0 : Fin 2)) ⟶ (0, 1)))
      (G.map ((𝟙 1, e01) : ((1 : Fin 2), (0 : Fin 2)) ⟶ (1, 1)))
      (G.map ((e01, 𝟙 1) : ((0 : Fin 2), (1 : Fin 2)) ⟶ (1, 1))) ∧ sqMap G = s

theorem isPb_snd (e : Δ[1] ⟶ nerve Type) : IsPb (CartesianMonoidalCategory.snd _ _ ≫ e) := by
  obtain ⟨E, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  refine ⟨CategoryTheory.Prod.snd _ _ ⋙ E, ?_, rfl⟩
  change IsPullback (E.map (𝟙 0)) (E.map e01) (E.map e01) (E.map (𝟙 1))
  rw [E.map_id, E.map_id]
  exact IsPullback.id_horiz (E.map e01)

theorem isPb_exists (f g : Δ[1] ⟶ nerve Type)
    (h : f.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      g.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ nerve Type, IsPb s ∧ SSet.ι₁ ≫ s = f ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ s = g := by
  obtain ⟨F, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨G, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  have hobj : F.obj 1 = G.obj 1 := congrArg (fun x : ComposableArrows Type 0 => x.obj 0) h
  let r : G.obj 0 ⟶ F.obj 1 := G.map e01 ≫ eqToHom hobj.symm
  let b : F.obj 0 ⟶ F.obj 1 := F.map e01
  refine ⟨sqMap (sq (pullback.fst r b) (pullback.snd r b) r b pullback.condition),
    ⟨_, ?_, rfl⟩, ?_, ?_⟩
  · rw [sq_map_row₀, sq_map_row₁, sq_map_col₀, sq_map_col₁]
    exact IsPullback.of_hasPullback r b
  · apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₁ rfl rfl ((sq_map_row₁ _ _ _ _ pullback.condition).trans ?_)
    simp [b]
    rfl
  · apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₁ rfl (by exact hobj)
      ((sq_map_col₁ _ _ _ _ pullback.condition).trans ?_)
    simp [r]
    rfl

/-- Pullback squares of sets in `N(Set)`, the ∞-category of `0`-truncated spaces: the nerve of
a pullback square of sets (Lurie, Elliptic Cohomology II, Definition 4.6.5, restricted to
discrete spaces). Identity squares are pullbacks, and every cospan has a pullback square. -/
theorem setPullbacks :
    (∀ e : Δ[1] ⟶ nerve Type, IsPb (CartesianMonoidalCategory.snd _ _ ≫ e)) ∧
    (∀ f g : Δ[1] ⟶ nerve Type,
      f.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
        g.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) →
      ∃ s : Δ[1] ⊗ Δ[1] ⟶ nerve Type, IsPb s ∧ SSet.ι₁ ≫ s = f ∧
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ s = g) :=
  ⟨isPb_snd, isPb_exists⟩

section Classical

open MonoidalClosed AlgebraicGeometry.Spectral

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
  (hoFF Type).preimage (↾fun φ : algOf R A' ⟶ Rc R => (hoToCat _).map f ≫ φ)

/-- `Map(R, g) : Hom(R, M) → Hom(R, M')`, postcomposition with `g`. -/
def mapFromUnit {M M' : (nerve (ModuleCat.{0} R)) _⦋0⦌} (g : SSet.hoObj M ⟶ SSet.hoObj M') :
    SSet.hoObj (X := nerve Type) (nerveEquiv.symm (Rm R ⟶ nerveEquiv M)) ⟶
      SSet.hoObj (X := nerve Type) (nerveEquiv.symm (Rm R ⟶ nerveEquiv M')) :=
  (hoFF Type).preimage (↾fun φ : Rm R ⟶ nerveEquiv M => φ ≫ (hoToCat _).map g)

theorem mapToBase_comp {A A' A'' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (f : SSet.hoObj A ⟶ SSet.hoObj A')
    (g : SSet.hoObj A' ⟶ SSet.hoObj A'') :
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
    SSet.hoObj X ⟶ SSet.hoObj (X := nerve Type)
      (nerveEquiv.symm (algOf R (cochObj R X) ⟶ Rc R)) :=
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

theorem unitMap_naturality {X Y : (nerve Type) _⦋0⦌}
    (g : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (nerve Type)) X Y)
    (g' : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (nerve (CommAlgCat.{0} R)))
      (cochObj R Y) (cochObj R X))
    (hg' : g'.edge = (nerveOpMap (cochainFunctor R)).app _ (opObjEquiv.symm g.edge)) :
    unitMap R X ≫ mapToBase R (A := cochObj R Y) (A' := cochObj R X)
        (SSet.Truncated.HomotopyCategory.homMk g') =
      (show SSet.hoObj X ⟶ SSet.hoObj Y from SSet.Truncated.HomotopyCategory.homMk g) ≫
        unitMap R Y := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective X
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective Y
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.ofTruncated g)
  obtain rfl : g = (nerve.edgeMk f).toTruncated := hf.symm
  have h' : (hoToCat _).map (Truncated.HomotopyCategory.homMk g') =
      (cochainFunctor R).map f.op :=
    (hoToCat_map_homMk _ g').trans (homEquiv_eq_of_arrow_eq (Edge.ofTruncated g') _ (by
      show Arrow.mk (ComposableArrows.hom g'.edge) = _
      rw [hg']
      rfl))
  apply (hoFF Type).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have e1 (c : Type) : (hoToCat Type).map (unitMap R (nerveEquiv.symm c)) =
      TypeCat.ofHom fun x : c => evalAt R x := (hoFF Type).map_preimage _
  have e2 : (hoToCat Type).map (mapToBase R (A := cochObj R (nerveEquiv.symm b))
      (A' := cochObj R (nerveEquiv.symm a)) (SSet.Truncated.HomotopyCategory.homMk g')) =
      TypeCat.ofHom fun φ : algOf R (cochObj R (nerveEquiv.symm a)) ⟶ Rc R =>
        (cochainFunctor R).map f.op ≫ φ := by
    rw [← h']
    exact (hoFF Type).map_preimage _
  rw [e1, e1, e2]
  erw [hoToCat_map_edgeMk]
  ext x
  exact comp_evalAt R f x

theorem pointUnit_bijective (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) :
    Function.Bijective fun g : SSet.hoObj (X := nerve (ModuleCat.{0} R)) (nerveEquiv.symm (Rm R)) ⟶
        SSet.hoObj M => pointUnit R ≫ mapFromUnit R g := by
  refine bijective_of_fullyFaithful (hoFF (ModuleCat.{0} R)) (hoFF Type) _
    ((Equiv.funUnique PUnit (Rm R ⟶ nerveEquiv M)).symm.trans TypeCat.homEquiv.symm) fun g => ?_
  have e3 : (hoToCat Type).map (pointUnit R) = TypeCat.ofHom fun _ : PUnit => 𝟙 (Rm R) :=
    (hoFF Type).map_preimage _
  have e4 : (hoToCat Type).map (mapFromUnit R g) =
      TypeCat.ofHom fun φ : Rm R ⟶ Rm R => φ ≫ (hoToCat _).map g :=
    (hoFF Type).map_preimage _
  refine ((hoToCat Type).map_comp _ _).trans ?_
  rw [e3]
  erw [e4]
  ext u
  exact Category.id_comp _

/-- The one-point set is terminal in the homotopy category of `N(Type)`. -/
theorem nonempty_isTerminal_point :
    Nonempty (IsTerminal (SSet.hoObj (X := nerve Type) (nerveEquiv.symm PUnit))) :=
  ⟨IsTerminal.ofUniqueHom (fun _ => (hoFF Type).preimage (↾fun _ => PUnit.unit))
    fun _ m => (hoFF Type).map_injective (by rw [(hoFF Type).map_preimage]; ext; rfl)⟩

/-- `C*(pt; R) ≅ R`. -/
theorem nonempty_cochainsPointIso :
    Nonempty (SSet.hoObj (cochObj R (nerveEquiv.symm PUnit : (nerve Type) _⦋0⦌)) ≅
      SSet.hoObj (X := nerve (CommAlgCat.{0} R)) (nerveEquiv.symm (Rc R))) := by
  let e : CommAlgCat.of R (PUnit.{1} → R) ≅ Rc R :=
    CommAlgCat.isoMk (AlgEquiv.funUnique (ι := PUnit) (R := R) (S := R))
  exact ⟨(hoFF (CommAlgCat.{0} R)).preimageIso e⟩

/-- The free module on a point is `R`. -/
theorem nonempty_freePointIso :
    Nonempty (ModuleCat.of R (PUnit.{1} →₀ R) ≅ Rm R) := by
  let i : Rm R ⟶ ModuleCat.of R (PUnit.{1} →₀ R) :=
    ModuleCat.ofHom (Finsupp.lsingle (R := R) (M := R) PUnit.unit)
  let p : ModuleCat.of R (PUnit.{1} →₀ R) ⟶ Rm R :=
    (chainEquiv R PUnit (Rm R)).symm fun _ => 𝟙 (Rm R)
  have h₀ := congrFun ((chainEquiv R PUnit (Rm R)).apply_symm_apply fun _ => 𝟙 (Rm R)) PUnit.unit
  have h : i ≫ p = 𝟙 (Rm R) := h₀
  refine ⟨⟨p, i, (chainEquiv R PUnit _).injective (funext fun _ => ?_), h⟩⟩
  change i ≫ p ≫ i = i ≫ 𝟙 _
  exact (Category.assoc i p i).symm.trans (by rw [h, Category.id_comp, Category.comp_id])

/-- `C_*(pt; R) ≅ R`. -/
theorem nonempty_chainsPointIso :
    Nonempty (SSet.hoObj ((nerveMap (ModuleCat.free R)).app _
        (nerveEquiv.symm PUnit : (nerve Type) _⦋0⦌)) ≅
      SSet.hoObj (X := nerve (ModuleCat.{0} R)) (nerveEquiv.symm (Rm R))) := by
  obtain ⟨e⟩ := nonempty_freePointIso R
  exact ⟨(hoFF (ModuleCat.{0} R)).preimageIso e⟩

set_option maxHeartbeats 400000 in
/-- Isomorphic algebras corepresent isomorphic functors. -/
theorem nonempty_iso_corepresented {B B' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (h : Nonempty (SSet.hoObj B ≅ SSet.hoObj B')) :
    Nonempty (SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B))))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B')))))) := by
  obtain ⟨e⟩ := h
  let i : (op (algOf R B) : (CommAlgCat.{0} R)ᵒᵖ) ≅ op (algOf R B') :=
    ((hoToCat _).mapIso e).op.symm
  let j := (hoFF (CommAlgCat.{0} R)ᵒᵖ).preimageIso
    (X := SSet.hoObj (X := nerve (CommAlgCat.{0} R)ᵒᵖ) (nerveEquiv.symm (op (algOf R B))))
    (Y := SSet.hoObj (X := nerve (CommAlgCat.{0} R)ᵒᵖ) (nerveEquiv.symm (op (algOf R B')))) i
  have k := (Truncated.mapHomotopyCategory ((truncation 2).map (coyonedaMap _))).mapIso j
  exact ⟨eqToIso (congrArg SSet.hoObj (coyonedaMap_app _ (algOf R B)).symm) ≪≫ k ≪≫
    eqToIso (congrArg SSet.hoObj (coyonedaMap_app _ (algOf R B')))⟩

/-- The laws of cochains and chains with coefficients in `R`, for the functors `X ↦ R^X` and
`X ↦ R^{(X)}` on discrete spaces. -/
structure CochainLaws : Prop where
  mappingSpaceToBaseMap_id (A : (nerve (CommAlgCat.{0} R)) _⦋0⦌) :
    mapToBase R (𝟙 (SSet.hoObj A)) = 𝟙 _
  mappingSpaceToBaseMap_comp {A A' A'' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (f : SSet.hoObj A ⟶ SSet.hoObj A') (g : SSet.hoObj A' ⟶ SSet.hoObj A'') :
    mapToBase R (f ≫ g) = mapToBase R g ≫ mapToBase R f
  unit_bijective (A : (nerve (CommAlgCat.{0} R)) _⦋0⦌) (X : (nerve Type) _⦋0⦌) :
    Function.Bijective fun f : SSet.hoObj A ⟶ SSet.hoObj (cochObj R X) =>
      unitMap R X ≫ mapToBase R f
  unit_naturality {X Y : (nerve Type) _⦋0⦌}
    (g : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (nerve Type)) X Y)
    (g' : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (nerve (CommAlgCat.{0} R)))
      (cochObj R Y) (cochObj R X))
    (hg' : g'.edge = (nerveOpMap (cochainFunctor R)).app _ (opObjEquiv.symm g.edge)) :
    unitMap R X ≫ mapToBase R (A := cochObj R Y) (A' := cochObj R X)
        (SSet.Truncated.HomotopyCategory.homMk g') =
      (show SSet.hoObj X ⟶ SSet.hoObj Y from SSet.Truncated.HomotopyCategory.homMk g) ≫
        unitMap R Y
  isTerminal_point :
    Nonempty (IsTerminal (SSet.hoObj (X := nerve Type) (nerveEquiv.symm PUnit)))
  cochainsPointIso :
    Nonempty (SSet.hoObj (cochObj R (nerveEquiv.symm PUnit : (nerve Type) _⦋0⦌)) ≅
      SSet.hoObj (X := nerve (CommAlgCat.{0} R)) (nerveEquiv.symm (Rc R)))
  chainsPointIso :
    Nonempty (SSet.hoObj ((nerveMap (ModuleCat.free R)).app _
        (nerveEquiv.symm PUnit : (nerve Type) _⦋0⦌)) ≅
      SSet.hoObj (X := nerve (ModuleCat.{0} R)) (nerveEquiv.symm (Rm R)))
  iso_corepresented {B B' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (h : Nonempty (SSet.hoObj B ≅ SSet.hoObj B')) :
    Nonempty (SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B))))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B'))))))
  mappingSpaceFromUnitMap_id (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) :
    mapFromUnit R (𝟙 (SSet.hoObj M)) = 𝟙 _
  mappingSpaceFromUnitMap_comp {M M' M'' : (nerve (ModuleCat.{0} R)) _⦋0⦌}
    (g : SSet.hoObj M ⟶ SSet.hoObj M') (h : SSet.hoObj M' ⟶ SSet.hoObj M'') :
    mapFromUnit R (g ≫ h) = mapFromUnit R g ≫ mapFromUnit R h
  point_bijective (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) :
    Function.Bijective fun g : SSet.hoObj (X := nerve (ModuleCat.{0} R)) (nerveEquiv.symm (Rm R)) ⟶
        SSet.hoObj M => pointUnit R ≫ mapFromUnit R g
  chains_bijective (M : (nerve (ModuleCat.{0} R)) _⦋0⦌) (X : (nerve Type) _⦋0⦌) :
    Function.Bijective fun g : SSet.hoObj ((nerveMap (ModuleCat.free R)).app _ X) ⟶
        SSet.hoObj M => chainsUnit R X ≫ mapFromUnit R g

set_option maxHeartbeats 400000 in
/-- The `0`-truncated model of cochains over `R`: `C*(X; R) = R^X`, `Mod_R = N(Mod_R)`,
`C_*(X; R) = R^{(X)}` (the free module), `Map(A, R)` the set `Hom(A, R)`, `Map(R, M)` the set
`Hom_R(R, M)`, `pt` the one-point set. -/
theorem cochainModel : CochainLaws R where
  mappingSpaceToBaseMap_id A := mapToBase_id R A
  mappingSpaceToBaseMap_comp f g := mapToBase_comp R f g
  unit_bijective A X := unitMap_bijective R A X
  unit_naturality g g' hg' := unitMap_naturality R g g' hg'
  isTerminal_point := nonempty_isTerminal_point
  cochainsPointIso := nonempty_cochainsPointIso R
  chainsPointIso := nonempty_chainsPointIso R
  iso_corepresented h := nonempty_iso_corepresented R h
  mappingSpaceFromUnitMap_id M := mapFromUnit_id R M
  mappingSpaceFromUnitMap_comp g h := mapFromUnit_comp R g h
  point_bijective M := pointUnit_bijective R M
  chains_bijective M X := chainsUnit_bijective R M X

end Model

section Flat

open SSet Opposite

/-- The vertex `i` of `Δ[1]^op`. -/
abbrev ov (i : Fin 2) : (Δ[1] : SSet.{1}).op _⦋0⦌ :=
  opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i)

/-- The edge of `Δ[1]^op`, from `1` to `0`. -/
abbrev oe : (Δ[1] : SSet.{1}).op _⦋1⦌ := opObjEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[1]))

/-- The arrow of `D` named by `φ : Δ[1]^op → N(D)`: the image of the edge of `Δ[1]^op`, from
`φ(1)` to `φ(0)`. -/
def opArr {D : Type 1} [Category.{0} D] (φ : (Δ[1] : SSet.{1}).op ⟶ nerve D) : Arrow D :=
  Arrow.mk (φ.app (op ⦋1⦌) oe).hom

theorem oe_δ₁ : (Δ[1] : SSet.{1}).op.map (SimplexCategory.δ (1 : Fin 2)).op oe = ov 1 := by
  apply opObjEquiv.injective
  apply (stdSimplex.objEquiv).injective
  ext i
  fin_cases i
  rfl

theorem oe_δ₀ : (Δ[1] : SSet.{1}).op.map (SimplexCategory.δ (0 : Fin 2)).op oe = ov 0 := by
  apply opObjEquiv.injective
  apply (stdSimplex.objEquiv).injective
  ext i
  fin_cases i
  rfl

theorem opArr_left {D : Type 1} [Category.{0} D] (φ : (Δ[1] : SSet.{1}).op ⟶ nerve D) :
    (opArr φ).left = nerveEquiv (φ.app _ (ov 1)) := by
  rw [← oe_δ₁, NatTrans.naturality_apply (φ := φ)]
  rfl

theorem opArr_right {D : Type 1} [Category.{0} D] (φ : (Δ[1] : SSet.{1}).op ⟶ nerve D) :
    (opArr φ).right = nerveEquiv (φ.app _ (ov 0)) := by
  rw [← oe_δ₀, NatTrans.naturality_apply (φ := φ)]
  rfl

theorem Arrow_exists_eq_mk {D : Type 1} [Category.{0} D] (α : Arrow D) {X Y : D}
    (hX : α.left = X) (hY : α.right = Y) : ∃ a : X ⟶ Y, α = Arrow.mk a := by
  subst hX hY
  exact ⟨α.hom, rfl⟩

theorem arrow_map_fin_one {D : Type 1} [Category.{0} D] (w : Fin 1 ⥤ D) {i j : Fin 1}
    (h : i ⟶ j) : Arrow.mk (w.map h) = Arrow.mk (𝟙 (w.obj 0)) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Subsingleton.elim h (𝟙 _), w.map_id]

theorem opArr_const {D : Type 1} [Category.{0} D] (w : (nerve D) _⦋0⦌) :
    opArr (SSet.const w : (Δ[1] : SSet.{1}).op ⟶ nerve D) = Arrow.mk (𝟙 (nerveEquiv w)) :=
  arrow_map_fin_one (D := D) w _

theorem op_const {X Y : SSet.{1}} (y : Y _⦋0⦌) :
    SSet.opFunctor.map (SSet.const y : X ⟶ Y) = SSet.const (opObjEquiv.symm y) := by
  ext n x
  rfl

variable (R : Type) [CommRing R]

/-- `f : A → B` is finite and flat. -/
def FFHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Prop := f.Finite ∧ f.Flat

/-- `f : A → B` is finite flat of degree `d`: finite flat, with `B` of rank `d` at every prime of
`A` (locally free of rank `d`). -/
def DegHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (d : ℕ) : Prop :=
  FFHom f ∧ letI := f.toAlgebra; ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) B p = d

theorem degHom_id (A : Type) [CommRing A] : DegHom (RingHom.id A) 1 := by
  refine ⟨⟨RingHom.Finite.id A, RingHom.Flat.id A⟩, fun p => ?_⟩
  have : Nontrivial A := p.nontrivial
  have h := congrFun (Module.rankAtStalk_self (R := A)) p
  rw [Pi.one_apply] at h
  convert h

/-- In `CAlg_R`: finite flat `R`-algebras are exactly the finite flat maps out of an algebra
`X₁ ≅ R`. -/
theorem ffHom_iff_of_iso {X₁ X₀ : CommAlgCat.{0} R} (a : X₁ ⟶ X₀) (i : X₁ ≅ Rc R) :
    FFHom a.hom.toRingHom ↔ Module.Finite R X₀ ∧ Module.Flat R X₀ := by
  let e : R ≃+* X₁ := (CommAlgCat.algEquivOfIso i).symm.toRingEquiv
  have halg : algebraMap R X₀ = a.hom.toRingHom.comp e.toRingHom := by
    ext r
    change _ = a.hom (i.inv.hom (algebraMap R R r))
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [← RingHom.finite_algebraMap, ← RingHom.flat_algebraMap_iff, halg]
  have hb : (a.hom.toRingHom.comp e.toRingHom).comp e.symm.toRingHom = a.hom.toRingHom := by
    ext x
    simp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨RingHom.finite_respectsIso.2 _ e h1, RingHom.Flat.respectsIso.2 _ e h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← hb]; exact RingHom.finite_respectsIso.2 _ e.symm h1
    · rw [← hb]; exact RingHom.Flat.respectsIso.2 _ e.symm h2

theorem ffHom_congr {α β : Arrow (CommAlgCat.{0} R)} (h : α = β) :
    FFHom α.hom.hom.toRingHom ↔ FFHom β.hom.hom.toRingHom := by
  subst h; rfl

theorem degHom_congr {α β : Arrow (CommAlgCat.{0} R)} (h : α = β) (d : ℕ) :
    DegHom α.hom.hom.toRingHom d ↔ DegHom β.hom.hom.toRingHom d := by
  subst h; rfl

theorem ffHom_congr' {α β : Arrow CommRingCat.{0}} (h : α = β) :
    FFHom α.hom.hom ↔ FFHom β.hom.hom := by
  subst h; rfl

/-- Row `j` of a square `t : (Δ¹ × Δ¹)^op → N(D)`: from `t(1, j)` to `t(0, j)`. -/
abbrev rowArr {D : Type 1} [Category.{0} D] (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve D)
    (j : Fin 2) : Arrow D :=
  opArr (SSet.opFunctor.map (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j))) ≫ t)

/-- Column `i` of a square `t : (Δ¹ × Δ¹)^op → N(D)`: from `t(i, 1)` to `t(i, 0)`. -/
abbrev colArr {D : Type 1} [Category.{0} D] (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve D)
    (i : Fin 2) : Arrow D :=
  opArr (SSet.opFunctor.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1])) ≫ t)

/-- `t` is a pushout square of commutative `R`-algebras: its underlying square of commutative
rings (row one and column one out of `t(1,1)`) is a pushout in `CommRing`; the forgetful functor
`CAlg_R → CommRing` creates pushouts, so these are the pushout squares of `CAlg_R`. -/
def IsPo (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R)) : Prop :=
  ∃ (A B C P : CommRingCat.{0}) (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ P) (k : C ⟶ P),
    IsPushout f g h k ∧
      Arrow.mk f = (forget₂ (CommAlgCat.{0} R) CommRingCat.{0}).mapArrow.obj (rowArr t 1) ∧
      Arrow.mk g = (forget₂ (CommAlgCat.{0} R) CommRingCat.{0}).mapArrow.obj (colArr t 1) ∧
      Arrow.mk h = (forget₂ (CommAlgCat.{0} R) CommRingCat.{0}).mapArrow.obj (colArr t 0) ∧
      Arrow.mk k = (forget₂ (CommAlgCat.{0} R) CommRingCat.{0}).mapArrow.obj (rowArr t 0)

theorem rowArr_ι₁ {D : Type 1} [Category.{0} D] (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve D) :
    rowArr t 1 = opArr (SSet.opFunctor.map (SSet.ι₁ (X := Δ[1])) ≫ t) := rfl

theorem rowArr_ι₀ {D : Type 1} [Category.{0} D] (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve D) :
    rowArr t 0 = opArr (SSet.opFunctor.map (SSet.ι₀ (X := Δ[1])) ≫ t) := rfl

theorem isPo_snd (φ : (Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R)) :
    IsPo R (SSet.opFunctor.map (snd _ _) ≫ φ) := by
  have hrow (j : Fin 2) : rowArr (SSet.opFunctor.map (snd _ _) ≫ φ) j =
      Arrow.mk (𝟙 (nerveEquiv (φ.app _ (ov j)))) := by
    rw [rowArr, ← Category.assoc, ← Functor.map_comp, lift_snd, op_const, SSet.const_comp]
    exact opArr_const _
  have hcol (i : Fin 2) : colArr (SSet.opFunctor.map (snd _ _) ≫ φ) i = opArr φ := by
    rw [colArr, ← Category.assoc, ← Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id,
      Category.id_comp]
  obtain ⟨a, ha⟩ := Arrow_exists_eq_mk (opArr φ) (opArr_left φ) (opArr_right φ)
  let F := forget₂ (CommAlgCat.{0} R) CommRingCat.{0}
  refine ⟨_, _, _, _, 𝟙 _, F.map a, F.map a, 𝟙 _, IsPushout.of_horiz_isIso ⟨by simp⟩, ?_, ?_, ?_,
    ?_⟩
  · rw [hrow]; exact congrArg Arrow.mk (F.map_id _).symm
  · rw [hcol, ha]; rfl
  · rw [hcol, ha]; rfl
  · rw [hrow]; exact congrArg Arrow.mk (F.map_id _).symm

theorem isIso_of_arrow_eq_id {D : Type 1} [Category.{0} D] {X Y Z : D} (f : X ⟶ Y)
    (h : Arrow.mk f = Arrow.mk (𝟙 Z)) : IsIso f := by
  obtain ⟨hX, hY, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  rw [hf]
  infer_instance

/-- `C*(-; R)` of a pullback square of sets whose row one is an identity is a pushout square. -/
theorem isPo_cochains (s : Δ[1] ⊗ Δ[1] ⟶ nerve Type) (Y : (nerve Type) _⦋0⦌) (hs : IsPb s)
    (h₁ : SSet.ι₁ ≫ s = SSet.const Y) :
    IsPo R (SSet.opFunctor.map s ≫ nerveOpMap (cochainFunctor R)) := by
  obtain ⟨G, hpb, rfl⟩ := hs
  let F := forget₂ (CommAlgCat.{0} R) CommRingCat.{0}
  let r (j : Fin 2) := G.map ((e01, 𝟙 j) : ((0 : Fin 2), j) ⟶ (1, j))
  let c (i : Fin 2) := G.map ((𝟙 i, e01) : (i, (0 : Fin 2)) ⟶ (i, 1))
  have hr (j : Fin 2) : rowArr (SSet.opFunctor.map (sqMap G) ≫ nerveOpMap (cochainFunctor R)) j =
      Arrow.mk ((cochainFunctor R).map (r j).op) := rfl
  have hc (i : Fin 2) : colArr (SSet.opFunctor.map (sqMap G) ≫ nerveOpMap (cochainFunctor R)) i =
      Arrow.mk ((cochainFunctor R).map (c i).op) := rfl
  have h1 : Arrow.mk (r 1) = Arrow.mk (𝟙 (nerveEquiv Y)) :=
    (congrArg (fun ψ : Δ[1] ⟶ nerve Type => Arrow.mk (ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))).hom)
      h₁).trans (arrow_map_fin_one (D := Type) Y _)
  have : IsIso (r 1) := isIso_of_arrow_eq_id _ h1
  have : IsIso (r 0) := hpb.isIso_fst_of_isIso
  have hw : c 0 ≫ r 1 = r 0 ≫ c 1 := by
    simp only [r, c, ← Functor.map_comp]
    congr 1
  refine ⟨_, _, _, _, F.map ((cochainFunctor R).map (r 1).op),
    F.map ((cochainFunctor R).map (c 1).op), F.map ((cochainFunctor R).map (c 0).op),
    F.map ((cochainFunctor R).map (r 0).op), IsPushout.of_horiz_isIso ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [← Functor.map_comp, ← op_comp, hw]
  · rw [hr]; rfl
  · rw [hc]; rfl
  · rw [hc]; rfl
  · rw [hr]; rfl

/-- In a pushout square of commutative rings, the cobase change `k` of a finite flat `f` is
finite flat. -/
theorem ffHom_of_isPushout {A B C P : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ P}
    {k : C ⟶ P} (hpo : IsPushout f g h k) (hf : FFHom f.hom) : FFHom k.hom := by
  have := (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff
    (P := @RingHom.Finite)).2 RingHom.finite_isStableUnderBaseChange
  have := (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff
    (P := @RingHom.Flat)).2 RingHom.Flat.isStableUnderBaseChange
  exact ⟨MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (P := RingHom.toMorphismProperty @RingHom.Finite) hpo.flip hf.1,
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (P := RingHom.toMorphismProperty @RingHom.Flat) hpo.flip hf.2⟩

theorem ffHom_row_of_isPo (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R))
    (ht : IsPo R t) (h1 : FFHom (rowArr t 1).hom.hom.toRingHom) :
    FFHom (rowArr t 0).hom.hom.toRingHom := by
  obtain ⟨A, B, C, P, f, g, h, k, hpo, hf, -, -, hk⟩ := ht
  exact (ffHom_congr' hk).1 (ffHom_of_isPushout hpo ((ffHom_congr' hf).2 h1))

/-- The laws of finite flat maps, their degrees and pushout squares in `N(CAlg_R)`, over the
cochains `X ↦ R^X` and the pullback squares of `setPullbacks`. -/
structure FiniteFlatLaws : Prop where
  isFiniteFlatMap_of_hasDegree (φ : (Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R)) (d : ℕ)
    (h : DegHom (opArr φ).hom.hom.toRingHom d) : FFHom (opArr φ).hom.hom.toRingHom
  hasDegree_const (B : (nerve (CommAlgCat.{0} R)) _⦋0⦌) :
    DegHom (opArr (SSet.const B :
      (Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R))).hom.hom.toRingHom 1
  isPushout_snd (φ : (Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R)) :
    IsPo R (SSet.opFunctor.map (snd _ _) ≫ φ)
  isPushout_of_isPullback (s : Δ[1] ⊗ Δ[1] ⟶ nerve Type) (Y : (nerve Type) _⦋0⦌) (hs : IsPb s)
    (h₁ : SSet.ι₁ ≫ s = SSet.const Y) :
    IsPo R (SSet.opFunctor.map s ≫ nerveOpMap (cochainFunctor R))
  isFiniteFlatMap_of_isPushout
    (t : (Δ[1] ⊗ Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R))
    (ht : IsPo R t) (h1 : FFHom (rowArr t 1).hom.hom.toRingHom) :
    FFHom (rowArr t 0).hom.hom.toRingHom
  isFiniteFlatMap_iff (φ : (Δ[1] : SSet.{1}).op ⟶ nerve (CommAlgCat.{0} R))
    (h : Nonempty (SSet.hoObj (X := nerve (CommAlgCat.{0} R)) (φ.app (op ⦋0⦌) (ov 1)) ≅
      SSet.hoObj (X := nerve (CommAlgCat.{0} R)) (nerveEquiv.symm (Rc R)))) :
    FFHom (opArr φ).hom.hom.toRingHom ↔
      Module.Finite R (algOf R (φ.app (op ⦋0⦌) (ov 0))) ∧
        Module.Flat R (algOf R (φ.app (op ⦋0⦌) (ov 0)))

/-- Finite flat maps of commutative `R`-algebras (and their degree, the rank at every prime of
the source), pushout squares of commutative `R`-algebras and pullback squares of sets, over the
`0`-truncated model `C*(X; R) = R^X` of cochains (Lurie, Elliptic Cohomology II, Definition 4.6.5,
in the discrete case: `A = R` a commutative ring, spaces `0`-truncated). -/
theorem finiteFlatness : FiniteFlatLaws R where
  isFiniteFlatMap_of_hasDegree _ _ h := h.1
  hasDegree_const B := (degHom_congr R (opArr_const B).symm 1).1 (degHom_id _)
  isPushout_snd φ := isPo_snd R φ
  isPushout_of_isPullback s Y hs h₁ := isPo_cochains R s Y hs h₁
  isFiniteFlatMap_of_isPushout t ht h1 := ffHom_row_of_isPo R t ht h1
  isFiniteFlatMap_iff φ h := by
    obtain ⟨e⟩ := h
    obtain ⟨a, ha⟩ := Arrow_exists_eq_mk (opArr φ) (opArr_left φ) (opArr_right φ)
    exact (ffHom_congr R ha).trans
      (ffHom_iff_of_iso R a ((hoToCat (CommAlgCat.{0} R)).mapIso e))

/-- `finiteFlatness` over `ℤ`, every parameter concrete. -/
theorem finiteFlatnessInt : FiniteFlatLaws ℤ :=
  finiteFlatness ℤ

end Flat

end Classical

end HT.Witnesses.AlgebraicTopology.Chromatic.OrientedDeformation

