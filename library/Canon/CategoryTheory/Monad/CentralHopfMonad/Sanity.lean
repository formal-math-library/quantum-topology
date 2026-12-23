/-
Tests for centralizers and the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the central Hopf monad

* General properties: the evaluations are a cowedge, coends are unique, the unit is natural, the
  structure maps exist and are unique, and the two lifts give back comparison functors.
* The representations of the group algebra of order two over `ℚ` have a centralizer with
  `Z(𝟙)` of dimension two: it is not the identity functor, its unit and its product are not
  invertible, and the zero cowedge into it is not a coend.
* The lift to the right centre sees the given half-braiding; by the inverse half-braidings it
  makes the centre isomorphic to the right centre and the mirror braiding to the braiding there.
* A braided functor lifts to the right centre as a braided tensor functor over it, by the braiding;
  the right centre of an autonomous category is autonomous, and the lift reflects isomorphisms
  when the functor does.
-/

noncomputable section

namespace CategoryTheory.CentralHopfMonadSanity

open MonoidalCategory Limits Opposite CentralMonad

universe v u

section Bifunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (Z Z' : Centralizer C)

/-- The universal family is dinatural. -/
theorem ι_dinatural (V : C) {X Y : C} (f : X ⟶ Y) :
    (fᘁ ▷ V) ▷ X ≫ Z.ι V X = ((Yᘁ : C) ⊗ V) ◁ f ≫ Z.ι V Y :=
  Cowedge.condition (Z.cowedge V) f

/-- The coends of two centralizers are isomorphic in exactly one way over the legs. -/
theorem exists_iso_legs (V : C) :
    ∃ e : Z.functor.obj V ≅ Z'.functor.obj V, ∀ X, Z.ι V X ≫ e.hom = Z'.ι V X := by
  obtain ⟨e, he⟩ : ∃ e : (Z.cowedge V).pt ≅ (Z'.cowedge V).pt,
      e = (Z.isColimit V).coconePointUniqueUpToIso (Z'.isColimit V) := ⟨_, rfl⟩
  exact ⟨e, fun X => he ▸
    (Z.isColimit V).comp_coconePointUniqueUpToIso_hom (Z'.isColimit V) (WalkingMultispan.right X)⟩

/-- A morphism out of a coend is determined by the legs. -/
theorem legs_jointly_epi {V W : C} (f g : Z.functor.obj V ⟶ W)
    (h : ∀ X, Z.ι V X ≫ f = Z.ι V X ≫ g) : f = g :=
  Z.hom_ext h

/-- The leg at the unit object is natural: it is the unit `V ⟶ Z(V)`. -/
theorem unit_leg_natural {V W : C} (f : V ⟶ W) :
    f ≫ (ρ_ W).inv ≫ ((λ_ W).inv ≫ (rightDualUnitIso C).inv ▷ W) ▷ 𝟙_ C ≫ Z.ι W (𝟙_ C) =
      ((ρ_ V).inv ≫ ((λ_ V).inv ≫ (rightDualUnitIso C).inv ▷ V) ▷ 𝟙_ C ≫ Z.ι V (𝟙_ C)) ≫
        Z.functor.map f := by
  simp only [Category.assoc, Centralizer.ι_map]
  rw [rightUnitor_inv_naturality_assoc]
  simp only [← comp_whiskerRight_assoc, Category.assoc]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]




/-- With duals on one side already, the four equations on the legs have exactly one solution, and
the laws of a monad and of an opmonoidal functor follow from them. -/
theorem structure_laws :
    Nonempty (Unique Z.Structure) ∧ ∀ s : Z.Structure,
      (∀ V, Z.functor.map (s.μ.app V) ≫ s.μ.app V = s.μ.app (Z.functor.obj V) ≫ s.μ.app V) ∧
      (∀ V, s.η.app (Z.functor.obj V) ≫ s.μ.app V = 𝟙 _) ∧
      (∀ V, Z.functor.map (s.η.app V) ≫ s.μ.app V = 𝟙 _) ∧
      (∀ U V W, s.δ (U ⊗ V) W ≫ s.δ U V ▷ Z.functor.obj W ≫ (α_ _ _ _).hom =
        Z.functor.map (α_ U V W).hom ≫ s.δ U (V ⊗ W) ≫ Z.functor.obj U ◁ s.δ V W) ∧
      (∀ V, (λ_ (Z.functor.obj V)).inv =
        Z.functor.map (λ_ V).inv ≫ s.δ (𝟙_ C) V ≫ s.ε ▷ Z.functor.obj V) ∧
      ∀ V, (ρ_ (Z.functor.obj V)).inv =
        Z.functor.map (ρ_ V).inv ≫ s.δ V (𝟙_ C) ≫ Z.functor.obj V ◁ s.ε :=
  ⟨⟨Z.uniqueStructure⟩,
    fun s => ⟨s.μ_assoc, s.η_μ, s.map_η_μ, s.δ_assoc, s.δ_left_counit, s.δ_right_counit⟩⟩

end Bifunctor

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The structure maps exist and are unique. -/
theorem exists_unique_structure (Z : Centralizer C) : Nonempty (Unique Z.Structure) :=
  ⟨Z.uniqueStructure⟩

/-- The multiplication is split by the unit on both sides. -/
theorem unit_mul (V : C) :
    s.η.app (Z.functor.obj V) ≫ s.μ.app V = 𝟙 _ ∧
      Z.functor.map (s.η.app V) ≫ s.μ.app V = 𝟙 _ :=
  ⟨s.η_μ V, s.map_η_μ V⟩





end Rigid

section Lifts

/-- For an adjunction the lift of the right adjoint by the counit is the comparison functor. -/
theorem liftToAlgebra_eq_comparison {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (r : R ⋙ adj.toMonad.toFunctor ⟶ R)
    (hr : ∀ d, r.app d = R.map (adj.counit.app d))
    (hu : ∀ d, adj.toMonad.η.app (R.obj d) ≫ r.app d = 𝟙 _)
    (ha : ∀ d, adj.toMonad.μ.app (R.obj d) ≫ r.app d =
      adj.toMonad.map (r.app d) ≫ r.app d) :
    adj.toMonad.liftToAlgebra R r hu ha = Monad.comparison adj := by
  obtain ⟨app, nat⟩ := r
  obtain rfl : app = fun d => R.map (adj.counit.app d) := funext hr
  rfl

/-- A lift lies over the functor that it lifts. -/
theorem liftToAlgebra_forget {C D : Type u} [Category.{v} C] [Category.{v} D] (T : Monad C)
    (U : D ⥤ C) (r : U ⋙ T.toFunctor ⟶ U) (hu : ∀ d, T.η.app (U.obj d) ≫ r.app d = 𝟙 _)
    (ha : ∀ d, T.μ.app (U.obj d) ≫ r.app d = T.map (r.app d) ≫ r.app d) :
    T.liftToAlgebra U r hu ha ⋙ T.forget = U :=
  rfl

/-- Every functor to modules over `U` is the lift of `U` by its actions. -/
theorem liftToAlgebra_surjective {C D : Type u} [Category.{v} C] [Category.{v} D] (T : Monad C)
    (F : D ⥤ T.Algebra) :
    T.liftToAlgebra (F ⋙ T.forget)
      { app := fun d => (F.obj d).a, naturality := fun _ _ f => (F.map f).h }
      (fun d => (F.obj d).unit) (fun d => (F.obj d).assoc) = F :=
  rfl

/-- The lift determines the actions. -/
theorem liftToAlgebra_injective {C D : Type u} [Category.{v} C] [Category.{v} D] (T : Monad C)
    (U : D ⥤ C) (r r' : U ⋙ T.toFunctor ⟶ U) (hu : ∀ d, T.η.app (U.obj d) ≫ r.app d = 𝟙 _)
    (ha : ∀ d, T.μ.app (U.obj d) ≫ r.app d = T.map (r.app d) ≫ r.app d)
    (hu' : ∀ d, T.η.app (U.obj d) ≫ r'.app d = 𝟙 _)
    (ha' : ∀ d, T.μ.app (U.obj d) ≫ r'.app d = T.map (r'.app d) ≫ r'.app d)
    (h : T.liftToAlgebra U r hu ha = T.liftToAlgebra U r' hu' ha') : r = r' := by
  ext d
  exact eq_of_heq (congr_arg_heq (fun F : D ⥤ T.Algebra => (F.obj d).a) h :)

/-- The lift of the forgetful functor of the centre by the given half-braidings is the
identity. -/
theorem liftToRightCenter_forget {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    MonoidalOpposite.liftToRightCenter
        (unmopFunctor (Center Cᴹᵒᵖ) ⋙ Center.forget Cᴹᵒᵖ ⋙ unmopFunctor C)
        (fun M => M.unmop.2) (fun f Y => f.unmop.comm Y) =
      𝟭 (Center Cᴹᵒᵖ)ᴹᵒᵖ :=
  rfl

/-- The lift of a functor lies over it. -/
theorem liftToRightCenter_over {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u}
    [Category.{v} D] (U : D ⥤ C) (β : ∀ d, HalfBraiding ((U ⋙ mopFunctor C).obj d))
    (hβ : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
      (U ⋙ mopFunctor C).map f ▷ Y ≫ ((β d').β Y).hom =
        ((β d).β Y).hom ≫ Y ◁ (U ⋙ mopFunctor C).map f) :
    MonoidalOpposite.liftToRightCenter U β hβ ⋙ unmopFunctor (Center Cᴹᵒᵖ) ⋙
        Center.forget Cᴹᵒᵖ ⋙ unmopFunctor C = U :=
  rfl

/-- Every functor to the right centre is the lift of the functor under it by its half-braidings. -/
theorem liftToRightCenter_surjective {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u} [Category.{v} D] (F : D ⥤ (Center Cᴹᵒᵖ)ᴹᵒᵖ) :
    MonoidalOpposite.liftToRightCenter
        (F ⋙ unmopFunctor (Center Cᴹᵒᵖ) ⋙ Center.forget Cᴹᵒᵖ ⋙ unmopFunctor C)
        (fun d => (F.obj d).unmop.2) (fun f Y => (F.map f).unmop.comm Y) = F :=
  rfl

/-- The lift determines the half-braidings. -/
theorem liftToRightCenter_injective {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u} [Category.{v} D] (U : D ⥤ C)
    (β β' : ∀ d, HalfBraiding ((U ⋙ mopFunctor C).obj d))
    (hβ : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
      (U ⋙ mopFunctor C).map f ▷ Y ≫ ((β d').β Y).hom =
        ((β d).β Y).hom ≫ Y ◁ (U ⋙ mopFunctor C).map f)
    (hβ' : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
      (U ⋙ mopFunctor C).map f ▷ Y ≫ ((β' d').β Y).hom =
        ((β' d).β Y).hom ≫ Y ◁ (U ⋙ mopFunctor C).map f)
    (h : MonoidalOpposite.liftToRightCenter U β hβ = MonoidalOpposite.liftToRightCenter U β' hβ') :
    β = β' := by
  funext d
  exact eq_of_heq (congr_arg_heq (fun F : D ⥤ (Center Cᴹᵒᵖ)ᴹᵒᵖ => (F.obj d).unmop.2) h :)

/-- A braided category lifts to its right centre by its braiding. -/
theorem exists_lift_braided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    ∃ (β : ∀ X, HalfBraiding ((𝟭 C ⋙ mopFunctor C).obj X))
      (hβ : ∀ {X X' : C} (f : X ⟶ X') (Y : Cᴹᵒᵖ),
        (𝟭 C ⋙ mopFunctor C).map f ▷ Y ≫ ((β X').β Y).hom =
          ((β X).β Y).hom ≫ Y ◁ (𝟭 C ⋙ mopFunctor C).map f),
      ∀ X Y : C, (((MonoidalOpposite.liftToRightCenter (𝟭 C) β hβ).obj X).unmop.2.β
        (MonoidalOpposite.mop Y)).hom.unmop = (β_ Y X).hom :=
  ⟨fun X => ((Center.ofBraided Cᴹᵒᵖ).obj (MonoidalOpposite.mop X)).2,
    fun f Y => ((Center.ofBraided Cᴹᵒᵖ).map f.mop).comm Y, fun X Y => rfl⟩

/-- A functor to the right centre detects the isomorphisms that the functor under it detects. -/
theorem liftToRightCenter_isIso_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u} [Category.{v} D] (U : D ⥤ C) (β : ∀ d, HalfBraiding ((U ⋙ mopFunctor C).obj d))
    (hβ : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
      (U ⋙ mopFunctor C).map f ▷ Y ≫ ((β d').β Y).hom =
        ((β d).β Y).hom ≫ Y ◁ (U ⋙ mopFunctor C).map f) {d d' : D} (f : d ⟶ d') :
    IsIso ((MonoidalOpposite.liftToRightCenter U β hβ).map f) ↔ IsIso (U.map f) := by
  let L := MonoidalOpposite.liftToRightCenter U β hβ
  let G := unmopFunctor (Center Cᴹᵒᵖ) ⋙ Center.forget Cᴹᵒᵖ ⋙ unmopFunctor C
  refine ⟨fun h => inferInstanceAs (IsIso (G.map (L.map f))), fun h => ?_⟩
  have : G.ReflectsIsomorphisms := inferInstance
  have : IsIso (G.map (L.map f)) := h
  exact isIso_of_reflects_iso (L.map f) G

/-- The right centre of an autonomous category is autonomous. -/
theorem rightCenter_autonomous {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] : Nonempty (RigidCategory (Center Cᴹᵒᵖ)ᴹᵒᵖ) := by
  let : RightRigidCategory Cᴹᵒᵖ := MonoidalOpposite.rightRigidCategory C
  let : LeftRigidCategory Cᴹᵒᵖ := TensorCat.leftRigidCategoryMop C
  let : RigidCategory Cᴹᵒᵖ := {}
  let : RigidCategory (Center Cᴹᵒᵖ) :=
    inferInstanceAs (RigidCategory (TensorCat.DrinfeldCenter Cᴹᵒᵖ))
  let : RightRigidCategory (Center Cᴹᵒᵖ)ᴹᵒᵖ := MonoidalOpposite.rightRigidCategory _
  let : LeftRigidCategory (Center Cᴹᵒᵖ)ᴹᵒᵖ := TensorCat.leftRigidCategoryMop _
  exact ⟨{}⟩

/-- A braided functor `G` into a braided category lifts to the right centre by the braiding: the
lift lies over `G`, takes tensor products to tensor products by the maps of `G`, and its braiding
is the braiding of the values of `G`. -/
theorem exists_lift_braidedFunctor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (G : D ⥤ C) [G.Braided] :
    ∃ (β : ∀ d, HalfBraiding ((G ⋙ mopFunctor C).obj d))
      (hβ : ∀ {d d' : D} (f : d ⟶ d') (Y : Cᴹᵒᵖ),
        (G ⋙ mopFunctor C).map f ▷ Y ≫ ((β d').β Y).hom =
          ((β d).β Y).hom ≫ Y ◁ (G ⋙ mopFunctor C).map f),
      let F := MonoidalOpposite.liftToRightCenter G β hβ
      (∀ d d', ∃ e : F.obj d ⊗ F.obj d' ≅ F.obj (d ⊗ d'),
        e.hom.unmop.f.unmop = Functor.LaxMonoidal.μ G d d' ∧
          (β_ (F.obj d) (F.obj d')).hom.unmop.f.unmop = (β_ (G.obj d) (G.obj d')).hom) ∧
      ∀ {d d' : D} (f : d ⟶ d'), (F.map f).unmop.f.unmop = G.map f := by
  refine ⟨fun d => ((Center.ofBraided Cᴹᵒᵖ).obj (MonoidalOpposite.mop (G.obj d))).2,
    fun f Y => ((Center.ofBraided Cᴹᵒᵖ).map (G.map f).mop).comm Y,
    fun d d' => ⟨?_, ?_, ?_⟩, fun f => rfl⟩
  · exact (((Center.ofBraided Cᴹᵒᵖ).mapIso
      (Functor.Monoidal.μIso G d d').mop).symm ≪≫
        (Functor.Monoidal.μIso (Center.ofBraided Cᴹᵒᵖ) _ _).symm).symm.mop
  · change (𝟙 _ ≫ (Functor.LaxMonoidal.μ G d d').mop).unmop = _
    simp
  · rfl

/-- The lift of the identity functor of sets sends `Bool` to a pair over `Bool`. -/
theorem liftToRightCenter_type (β : ∀ X : Type, HalfBraiding ((𝟭 Type ⋙ mopFunctor Type).obj X))
    (hβ : ∀ {X X' : Type} (f : X ⟶ X') (Y : Typeᴹᵒᵖ),
      (𝟭 Type ⋙ mopFunctor Type).map f ▷ Y ≫ ((β X').β Y).hom =
        ((β X).β Y).hom ≫ Y ◁ (𝟭 Type ⋙ mopFunctor Type).map f) :
    ((MonoidalOpposite.liftToRightCenter (𝟭 Type) β hβ).obj Bool).unmop.1.unmop = Bool :=
  rfl

/-- A module structure on a point for the monad `Option`: the lift has the point as carrier. -/
theorem liftToAlgebra_point
    (r : (Functor.const (Discrete PUnit.{1})).obj PUnit.{1} ⋙ (ofTypeMonad Option).toFunctor ⟶
      (Functor.const (Discrete PUnit.{1})).obj PUnit.{1})
    (hu : ∀ d, (ofTypeMonad Option).η.app
      (((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}).obj d) ≫ r.app d = 𝟙 _)
    (ha : ∀ d, (ofTypeMonad Option).μ.app
      (((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}).obj d) ≫ r.app d =
        (ofTypeMonad Option).map (r.app d) ≫ r.app d) :
    (((ofTypeMonad Option).liftToAlgebra
      ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}) r hu ha).obj ⟨⟨⟩⟩).A = PUnit.{1} :=
  rfl

end Lifts

section Mirror

open MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse of a half-braiding is natural. -/
theorem inv_naturality {X : C} (b : HalfBraiding X) {U V : C} (f : U ⟶ V) :
    f ▷ X ≫ (b.β V).inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]

/-- The inverse of a half-braiding is monoidal. -/
theorem inv_monoidal {X : C} (b : HalfBraiding X) (U V : C) :
    (b.β (U ⊗ V)).inv = (α_ U V X).hom ≫ U ◁ (b.β V).inv ≫ (α_ U X V).inv ≫
      (b.β U).inv ▷ V ≫ (α_ X U V).hom := by
  have h : b.β (U ⊗ V) = (α_ X U V).symm ≪≫ whiskerRightIso (b.β U) V ≪≫ α_ U X V ≪≫
      whiskerLeftIso U (b.β V) ≪≫ (α_ U V X).symm := Iso.ext (b.monoidal U V)
  rw [h]
  simp

/-- The inverse of a half-braiding, a half-braiding of the monoidal opposite. -/
def inverseHalfBraiding (M : Center C) :
    HalfBraiding ((Center.forget C ⋙ mopFunctor C).obj M) where
  β Y := (M.2.β Y.unmop).symm.mop
  monoidal U U' := Quiver.Hom.unmop_inj (by
    change (M.2.β (U'.unmop ⊗ U.unmop)).inv =
      (α_ U'.unmop U.unmop M.1).hom ≫ U'.unmop ◁ (M.2.β U.unmop).inv ≫
        (α_ U'.unmop M.1 U.unmop).inv ≫ (M.2.β U'.unmop).inv ▷ U.unmop ≫
          (α_ M.1 U'.unmop U.unmop).hom
    exact inv_monoidal M.2 _ _)
  naturality f := Quiver.Hom.unmop_inj (inv_naturality M.2 f.unmop)

/-- The inverse of a half-braiding of the monoidal opposite, a half-braiding. -/
def inverseRightHalfBraiding (M : Center Cᴹᵒᵖ) : HalfBraiding M.1.unmop where
  β Y := (M.2.β (mop Y)).symm.unmop
  monoidal U U' := by
    apply Quiver.Hom.mop_inj
    change (M.2.β (mop U' ⊗ mop U)).inv = _
    rw [inv_monoidal M.2]
    rfl
  naturality {U U'} f := by
    apply Quiver.Hom.mop_inj
    exact inv_naturality M.2 f.mop

/-- The mirror remark: the inverses of the half-braidings lift the centre isomorphically onto the
right centre, and carry its mirror braiding to the braiding there. -/
theorem exists_lift_mirror :
    ∃ (β : ∀ M : Center C, HalfBraiding ((Center.forget C ⋙ mopFunctor C).obj M))
      (hβ : ∀ {M N : Center C} (f : M ⟶ N) (Y : Cᴹᵒᵖ),
        (Center.forget C ⋙ mopFunctor C).map f ▷ Y ≫ ((β N).β Y).hom =
          ((β M).β Y).hom ≫ Y ◁ (Center.forget C ⋙ mopFunctor C).map f),
      (∀ (M : Center C) (Y : C), ((β M).β (mop Y)).hom.unmop = (M.2.β Y).inv) ∧
      let F := MonoidalOpposite.liftToRightCenter (Center.forget C) β hβ
      (∃ G : (Center Cᴹᵒᵖ)ᴹᵒᵖ ⥤ Center C, F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
      ∀ M N : Center C, (β_ (F.obj M) (F.obj N)).hom.unmop.f.unmop = (β_ N M).inv.f := by
  refine ⟨inverseHalfBraiding, fun {M N} f Y => ?_, fun M Y => rfl, ⟨?_, ?_, ?_⟩, fun M N => ?_⟩
  · apply Quiver.Hom.unmop_inj
    change Y.unmop ◁ f.f ≫ (N.2.β Y.unmop).inv = (M.2.β Y.unmop).inv ≫ f.f ▷ Y.unmop
    rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]
  · exact
      { obj := fun M => ⟨M.unmop.1.unmop, inverseRightHalfBraiding M.unmop⟩
        map := fun {M N} f => ⟨f.unmop.f.unmop, fun Y => by
          apply Quiver.Hom.mop_inj
          change mop Y ◁ f.unmop.f ≫ (N.unmop.2.β (mop Y)).inv =
            (M.unmop.2.β (mop Y)).inv ≫ f.unmop.f ▷ mop Y
          rw [Iso.comp_inv_eq, Category.assoc, f.unmop.comm, Iso.inv_hom_id_assoc]⟩ }
  · rfl
  · rfl
  · exact (IsIso.Iso.inv_hom (N.2.β M.1)).symm

end Mirror

section OneObject

/-- A category with one object `pt`. -/
structure Pt : Type where

/-- The object. -/
abbrev Pt.pt : Pt := ⟨⟩

/-- The endomorphisms of `pt` are the integers modulo two under addition. -/
instance ptCategory : Category Pt where
  Hom _ _ := ZMod 2
  id _ := (0 : ZMod 2)
  comp {_ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  id_comp f := zero_add (M := ZMod 2) f
  comp_id f := add_zero (M := ZMod 2) f
  assoc f g h := add_assoc (G := ZMod 2) f g h

/-- Morphisms can be compared. -/
instance (X Y : Pt) : DecidableEq (X ⟶ Y) := inferInstanceAs (DecidableEq (ZMod 2))

/-- There are two morphisms. -/
instance (X Y : Pt) : Fintype (X ⟶ Y) := inferInstanceAs (Fintype (ZMod 2))

/-- The tensor product of morphisms is the sum. -/
instance ptMonoidal : MonoidalCategory Pt where
  tensorObj _ _ := Pt.pt
  whiskerLeft _ _ _ (f : ZMod 2) := f
  whiskerRight {_ _} (f : ZMod 2) _ := f
  tensorHom {_ _ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  tensorUnit := Pt.pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := add_add_add_comm (G := ZMod 2) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    revert f₁ f₂ f₃
    cases X₁; cases X₂; cases X₃; cases Y₁; cases Y₂; cases Y₃
    decide
  leftUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  rightUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  pentagon W X Y Z := by cases W; cases X; cases Y; cases Z; decide
  triangle X Y := by cases X; cases Y; decide

/-- The only object is its own dual, with zero evaluation and coevaluation. -/
instance ptRigid : RightRigidCategory Pt where
  rightDual X :=
    { rightDual := Pt.pt
      exact :=
        { coevaluation' := (0 : ZMod 2)
          evaluation' := (0 : ZMod 2)
          coevaluation_evaluation' := by cases X; decide
          evaluation_coevaluation' := by cases X; decide } }

/-- The only centralizer of `Pt`: the coend is `pt`, with zero legs. -/
def ptCentralizer : Centralizer Pt where
  cowedge V := Cowedge.mk (F := conjBifunctor V) Pt.pt (fun _ => (0 : ZMod 2)) fun X Y f => by
    revert f; cases V; cases X; cases Y; decide
  isColimit V := Multicofork.IsColimit.mk _ (fun s => Multicofork.π s Pt.pt)
    (fun s j => by cases j; exact zero_add (M := ZMod 2) _)
    fun s m hm => (zero_add (M := ZMod 2) m).symm.trans (hm Pt.pt)

/-- In the category with one object every structure map is zero. -/
theorem pt_structure_values (s : ptCentralizer.Structure) :
    s.μ.app Pt.pt = (0 : ZMod 2) ∧ s.η.app Pt.pt = (0 : ZMod 2) ∧
      s.δ Pt.pt Pt.pt = (0 : ZMod 2) ∧ s.ε = (0 : ZMod 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := s.ι_μ Pt.pt Pt.pt Pt.pt
    revert h
    generalize s.μ.app Pt.pt = a
    change ∀ h : ((0 + (0 + a) : ZMod 2) = (0 + (0 + (0 + 0)) : ZMod 2)), a = (0 : ZMod 2)
    exact fun h => by simpa using h
  · exact (s.η_eq Pt.pt).trans (by decide)
  · have h := s.ι_δ Pt.pt Pt.pt Pt.pt
    revert h
    generalize s.δ Pt.pt Pt.pt = c
    revert c
    decide
  · have h := s.ι_ε Pt.pt
    revert h
    generalize s.ε = d
    revert d
    decide

/-- The functor keeps the action of a morphism: it is not constant on morphisms. -/
theorem pt_functor_map :
    ptCentralizer.functor.map (X := Pt.pt) (Y := Pt.pt) (1 : ZMod 2) = (1 : ZMod 2) := by
  have h := ptCentralizer.ι_map (V := Pt.pt) (W := Pt.pt) (1 : ZMod 2) Pt.pt
  revert h
  change _ → ptCentralizer.map (V := Pt.pt) (W := Pt.pt) (1 : ZMod 2) = (1 : ZMod 2)
  generalize ptCentralizer.map (V := Pt.pt) (W := Pt.pt) (1 : ZMod 2) = r
  revert r
  decide

end OneObject

section GroupAlgebra

open Hopf Hopf.DoubleCenter GroupAlgebraExample

attribute [local instance] rigid

/-- The representations are centralizable. -/
theorem exists_centralizer : Nonempty (Centralizer R) :=
  ⟨sample⟩

/-- The unit representation has dimension one. -/
theorem finrank_unit : Module.finrank ℚ (𝟙_ R).unmop.V = 1 :=
  Module.finrank_self ℚ

/-- The coend of `V` has twice the dimension of `V`, for every centralizer. -/
theorem finrank_obj (Z : Centralizer R) (V : R) :
    Module.finrank ℚ (Z.functor.obj V).unmop.V = 2 * Module.finrank ℚ V.unmop.V :=
  finrank_coend Z V

/-- The coend of the unit object is not the unit object: the centralizer is not the identity. -/
theorem not_iso_unit (Z : Centralizer R) : ¬ Nonempty (Z.functor.obj (𝟙_ R) ≅ 𝟙_ R) := by
  rintro ⟨e⟩
  have h := finrank_eq_of_iso e
  rw [finrank_obj, finrank_unit] at h
  norm_num at h

/-- The unit of the monad is not invertible. -/
theorem not_isIso_unit {Z : Centralizer R} (s : Z.Structure) :
    ¬ IsIso (s.η.app (𝟙_ R)) := fun _ =>
  not_iso_unit Z ⟨(asIso (s.η.app (𝟙_ R))).symm⟩

/-- The multiplication is not invertible. -/
theorem not_isIso_mul {Z : Centralizer R} (s : Z.Structure) :
    ¬ IsIso (s.μ.app (𝟙_ R)) := fun _ => by
  have h := finrank_eq_of_iso (asIso (s.μ.app (𝟙_ R)))
  change Module.finrank ℚ (Z.functor.obj (Z.functor.obj (𝟙_ R))).unmop.V =
    Module.finrank ℚ (Z.functor.obj (𝟙_ R)).unmop.V at h
  rw [finrank_obj, finrank_obj, finrank_unit] at h
  norm_num at h

/-- The half-braiding by the generator, on the constant functor at the trivial representation. -/
def signBraiding (d : Discrete PUnit.{1}) : HalfBraiding
    (((Functor.const (Discrete PUnit.{1})).obj (𝟙_ (FDRep ℚ H)) ⋙
      mopFunctor (FDRep ℚ H)).obj d) :=
  signUnit.2

/-- The lift keeps the given half-braiding: with the generator it is not the unit of the centre. -/
theorem liftToRightCenter_signBraiding :
    ((MonoidalOpposite.liftToRightCenter
        ((Functor.const (Discrete PUnit.{1})).obj (𝟙_ (FDRep ℚ H))) signBraiding
        (by intro d d' f Y; cases d; cases d'; simp [Subsingleton.elim f (𝟙 _)])).obj
          ⟨⟨⟩⟩).unmop ≠ 𝟙_ (Center R) := fun h => by
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp h
  have h1 := congrArg (fun b : HalfBraiding (𝟙_ R) =>
    (b.β (MonoidalOpposite.mop (FDRep.regCoord ℚ GroupAlgebraExample.H))).hom) (eq_of_heq h2)
  change (λ_ _).hom ≫ (signIso regular.unmop).mop.hom ≫ (ρ_ _).inv =
    (λ_ _).hom ≫ (ρ_ _).inv at h1
  refine signIso_regular_ne ?_
  simpa [cancel_epi, cancel_mono_id] using h1

/-- The representations have a centralizer with structure maps. -/
theorem exists_structure : ∃ Z : Centralizer R, Nonempty Z.Structure :=
  ⟨sample, ⟨sample.centralStructure⟩⟩

/-- The zero family into `Z(𝟙)` is a cowedge that is not a coend. -/
theorem not_isColimit_zero (Z : Centralizer R) :
    IsEmpty (IsColimit (Cowedge.mk (F := conjBifunctor (𝟙_ R)) (Z.functor.obj (𝟙_ R))
      (fun _ => (Quiver.Hom.mop (0 : _ ⟶ _)))
      (fun _ _ _ => Quiver.Hom.unmop_inj (Limits.comp_zero.trans Limits.comp_zero.symm)))) := by
  refine ⟨fun h => ?_⟩
  have hid : 𝟙 (Z.functor.obj (𝟙_ R)) = Quiver.Hom.mop 0 :=
    Cowedge.IsColimit.hom_ext h fun X =>
      Quiver.Hom.unmop_inj (Limits.zero_comp.trans Limits.zero_comp.symm)
  have hz : ∀ x : (Z.functor.obj (𝟙_ R)).unmop.V, x = 0 := fun x =>
    congrArg (fun f : Z.functor.obj (𝟙_ R) ⟶ Z.functor.obj (𝟙_ R) =>
      FDRep.underlyingMap f.unmop x) hid
  have : Subsingleton (Z.functor.obj (𝟙_ R)).unmop.V := ⟨fun a b => (hz a).trans (hz b).symm⟩
  have hr := finrank_obj Z (𝟙_ R)
  rw [Module.finrank_zero_of_subsingleton, finrank_unit] at hr
  norm_num at hr

end GroupAlgebra

end CategoryTheory.CentralHopfMonadSanity

end
