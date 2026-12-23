/-
Algebras with equivalent module categories are separable together.
-/
import Canon.Lemmas.Ostrik.RigidAlgebra.RightModules
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.RightModule.Abelian
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.SeparableAlgebra

/-!
# Separability is a Morita invariant

Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, remark after Definition 2.5.2: if
the categories of right modules over two algebras of a semisimple tensor category are equivalent
as module categories, one algebra is separable exactly when the other is.

Let `F` be the equivalence, `M` a module with `F M` the algebra `B`, and `P` the image of `A`. The
action of the separable algebra `A` on `M` has a section that commutes with all maps
`c ⊗ M ⟶ M`, so `B` is a direct summand of `M ⊗ P`, compatibly with the multiplication of `B` on
the left. The module `P` is projective, hence a direct summand of `P ⊗ B`, and `M ⊗ P ⊗ B` maps to
`B ⊗ B` over `B`.

## Main statements

* `Checks.SeparableMorita.isSeparableAlgebra_iff_of_isModuleEquivalent`: separability is invariant
  under equivalence of module categories.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open CategoryTheory.Functor LaxLeftLinear OplaxLeftLinear LeftLinear

namespace Checks.SeparableMorita

open TensorCat TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]

/-- The action of a module as a map of modules. -/
private def actHom (M : RightMod A) : M.X ⊙ₗ regular A ⟶ M :=
  ⟨M.act, by
    change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ M.act = M.act ▷ A ≫ M.act
    rw [Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]⟩

/-- Over a separable algebra the actions of the modules have sections that commute with all maps
of modules `c ⊗ M ⟶ M`. -/
private theorem exists_section (hA : IsSeparableAlgebra A) (M : RightMod A) :
    ∃ i : M ⟶ M.X ⊙ₗ regular A, i ≫ actHom M = 𝟙 M ∧ ∀ (c : C) (b : c ⊙ₗ M ⟶ M),
      b ≫ i = c ⊴ₗ i ≫ (αₗ c M.X (regular A)).inv ≫ b.1 ⊵ₗ regular A := by
  let sec : M.X ⟶ M.X ⊗ A :=
    (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose) ≫ (α_ M.X A A).inv ≫ M.act ▷ A
  have hsec : sec ≫ M.act = 𝟙 M.X := by
    have h : sec ≫ M.act = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose ≫ μ[A]) ≫ M.act := by
      simp only [sec, Category.assoc, MonoidalCategory.whiskerLeft_comp, M.act_mul]
    rw [h, hA.choose_spec.1, Category.comp_id, M.act_one, Iso.inv_hom_id]
  have h1 : M.act ≫ sec = M.X ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ hA.choose) ≫ (α_ A A A).inv ≫
      μ[A] ▷ A) ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
    calc M.act ≫ sec = (ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ (η[A] ≫ hA.choose) ≫
          (α_ (M.X ⊗ A) A A).inv ≫ (M.act ▷ A ≫ M.act) ▷ A := by
          simp only [sec, comp_whiskerRight]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc]
      _ = _ := by
          rw [show M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act by
            rw [M.act_mul, Iso.hom_inv_id_assoc]]
          monoidal
  have hmod : M.act ≫ sec = sec ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] := by
    rw [h1, hA.unit_section_mul_left, ← hA.unit_section_mul_right]
    simp only [sec, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    monoidal
  refine ⟨⟨sec, hmod⟩, hom_ext hsec, fun c b ↦ hom_ext ?_⟩
  change b.1 ≫ sec = c ◁ sec ≫ (α_ c M.X A).inv ≫ b.1 ▷ A
  have hb : b.1 ▷ A ≫ M.act = (α_ c M.X A).hom ≫ c ◁ M.act ≫ b.1 :=
    b.2.symm.trans (Category.assoc _ _ _)
  calc b.1 ≫ sec = (ρ_ (c ⊗ M.X)).inv ≫ (c ⊗ M.X) ◁ (η[A] ≫ hA.choose) ≫
        (α_ (c ⊗ M.X) A A).inv ≫ (b.1 ▷ A ≫ M.act) ▷ A := by
        simp only [sec, comp_whiskerRight]
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc]
    _ = _ := by
        rw [hb]
        simp only [sec]
        monoidal

/-- The action of a module commutes with maps of modules. -/
private theorem actHom_naturality {M N : RightMod A} (f : M ⟶ N) :
    f.1 ⊵ₗ regular A ≫ actHom N = actHom M ≫ f :=
  hom_ext f.2.symm

/-- The action of `A` on `c ⊗ M`. -/
private theorem actHom_actionObj (c : C) (M : RightMod A) :
    actHom (c ⊙ₗ M) = (αₗ c M.X (regular A)).hom ≫ c ⊴ₗ actHom M :=
  rfl

/-- The multiplication slides past a section. -/
private theorem slide {X P : C} {β : B ⊗ X ⟶ X} {g : X ⊗ P ⟶ B} (r : P ⟶ P ⊗ B)
    (h : β ▷ P ≫ g = (α_ B X P).hom ≫ B ◁ g ≫ μ[B]) :
    B ◁ X ◁ r ≫ B ◁ (α_ X P B).inv ≫ B ◁ g ▷ B ≫ (α_ B B B).inv ≫ μ[B] ▷ B =
      (α_ B X P).inv ≫ β ▷ P ≫ X ◁ r ≫ (α_ X P B).inv ≫ g ▷ B := by
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  monoidal

variable {F : RightMod A ⥤ RightMod B} [F.LeftLinear C] [F.Full]

/-- A full module functor carries the separability of `A` to `B` if its values contain the regular
module and the action of `B` on the image of `A` has a section. -/
private theorem of_full (hA : IsSeparableAlgebra A) {M : RightMod A} (e : F.obj M ≅ regular B)
    {r : F.obj (regular A) ⟶ (F.obj (regular A)).X ⊙ₗ regular B} (hr : r ≫ actHom _ = 𝟙 _) :
    IsSeparableAlgebra B := by
  obtain ⟨i, hi, hnat⟩ := exists_section hA M
  let G : M.X ⊙ₗ F.obj (regular A) ⟶ regular B :=
    μₗ F M.X (regular A) ≫ F.map (actHom M) ≫ e.hom
  let S : regular B ⟶ M.X ⊙ₗ F.obj (regular A) := e.inv ≫ F.map i ≫ δₗ F M.X (regular A)
  let g : M.X ⊗ (F.obj (regular A)).X ⟶ B := G.1
  obtain ⟨b, hb⟩ := F.map_surjective (δₗ F B M ≫ B ⊴ₗ e.hom ≫ actHom (regular B) ≫ e.inv)
  let β : B ⊗ M.X ⟶ M.X := b.1
  have hb' : B ⊴ₗ e.inv ≫ μₗ F B M ≫ F.map b = actHom (regular B) ≫ e.inv := by
    rw [hb, μₗ_comp_δₗ_assoc, ← actionHomRight_comp_assoc, e.inv_hom_id, actionHomRight_id,
      Category.id_comp]
  have hG : β ⊵ₗ F.obj (regular A) ≫ G =
      (αₗ B M.X (F.obj (regular A))).hom ≫ B ⊴ₗ G ≫ actHom (regular B) := by
    have h : β ⊵ₗ regular A ≫ actHom M = (αₗ B M.X (regular A)).hom ≫ B ⊴ₗ actHom M ≫ b :=
      (actHom_naturality b).trans (by rw [actHom_actionObj, Category.assoc])
    simp only [G]
    rw [μₗ_naturality_left_assoc, ← F.map_comp_assoc, h, F.map_comp, F.map_comp, Category.assoc,
      Category.assoc, μₗ_associativity_assoc, ← μₗ_naturality_right_assoc, hb, Category.assoc,
      Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id, μₗ_comp_δₗ_assoc]
    simp only [actionHomRight_comp, Category.assoc]
  have hS : actHom (regular B) ≫ S =
      B ⊴ₗ S ≫ (αₗ B M.X (F.obj (regular A))).inv ≫ β ⊵ₗ F.obj (regular A) := by
    have h : b ≫ i = B ⊴ₗ i ≫ (αₗ B M.X (regular A)).inv ≫ β ⊵ₗ regular A := hnat B b
    simp only [S]
    rw [← Category.assoc, ← hb', Category.assoc, Category.assoc, ← F.map_comp_assoc, h, F.map_comp,
      F.map_comp, Category.assoc, Category.assoc, δₗ_naturality_left, ← δₗ_associativity_inv_assoc,
      δₗ_naturality_right_assoc, μₗ_comp_δₗ_assoc]
    simp only [actionHomRight_comp, Category.assoc]
  let T : regular B ⟶ B ⊙ₗ regular B := S ≫ M.X ⊴ₗ r ≫
    (αₗ M.X (F.obj (regular A)).X (regular B)).inv ≫ g ⊵ₗ regular B
  refine ⟨T.1, congrArg Subtype.val (?_ : T ≫ actHom (regular B) = 𝟙 _),
    congrArg Subtype.val (?_ : B ⊴ₗ T ≫ (αₗ B B (regular B)).inv ≫ μ[B] ⊵ₗ regular B =
      actHom (regular B) ≫ T), ?_⟩
  · have h : g ⊵ₗ regular B ≫ actHom (regular B) =
        (αₗ M.X (F.obj (regular A)).X (regular B)).hom ≫ M.X ⊴ₗ actHom (F.obj (regular A)) ≫ G :=
      (actHom_naturality G).trans (by rw [actHom_actionObj, Category.assoc])
    simp only [T, Category.assoc]
    rw [h, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hr, actionHomRight_id,
      Category.id_comp]
    simp only [S, G, Category.assoc]
    rw [δₗ_comp_μₗ_assoc, ← F.map_comp_assoc, hi, F.map_id, Category.id_comp, e.inv_hom_id]
  · have h : β ▷ (F.obj (regular A)).X ≫ g =
        (α_ B M.X (F.obj (regular A)).X).hom ≫ B ◁ g ≫ μ[B] := congrArg Subtype.val hG
    simp only [T]
    rw [← Category.assoc (actHom (regular B)), hS]
    simp only [Category.assoc, actionHomRight_comp]
    congr 1
    exact hom_ext (slide r.1 h)
  · exact T.2.symm

section Abelian

open Limits

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Projective (𝟙_ C)]
  [∀ (Z X Y : C) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (tensorRight Z)]
  {A B : C} [MonObj A] [MonObj B]

/-- An algebra is projective as a module over itself when the unit object is projective. -/
private theorem projective_regular : Projective (regular A) where
  factors {X Y} f e he := by
    have := epi_val e
    refine ⟨(λₗ (regular A)).inv ≫ Projective.factorThru (η[A] ≫ f.1) e.1 ⊵ₗ regular A ≫ actHom X,
      ?_⟩
    have h : (λₗ (regular A)).inv ≫ η[A] ⊵ₗ regular A ≫ actHom (regular A) = 𝟙 _ :=
      hom_ext (by
        change (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] = 𝟙 A
        rw [MonObj.one_mul, Iso.inv_hom_id])
    rw [Category.assoc, Category.assoc, ← actHom_naturality, ← comp_actionHomLeft_assoc,
      Projective.factorThru_comp, comp_actionHomLeft_assoc, actHom_naturality, reassoc_of% h]

private theorem of_isModuleEquivalent
    (h : IsModuleEquivalent k C (RightMod A) (RightMod B)) (hA : IsSeparableAlgebra A) :
    IsSeparableAlgebra B := by
  obtain ⟨F, _, _, _, _⟩ := h
  have : Projective (F.obj (regular A)) :=
    (F.asEquivalence.map_projective_iff _).2 projective_regular
  have (M : RightMod B) : Epi (actHom M) := by
    have h : ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ M.act = 𝟙 M.X := by
      rw [Category.assoc, M.act_one, Iso.inv_hom_id]
    exact (forget B).epi_of_epi_map (SplitEpi.epi ⟨_, h⟩)
  exact of_full hA (F.objObjPreimageIso (regular B))
    (Projective.factorThru_comp (𝟙 _) (actHom (F.obj (regular A))))

/-- **Separability is a Morita invariant**: in an abelian monoidal category with projective unit
object and right exact tensor product, such as a semisimple tensor category, if the right modules
over `A` and over `B` are equivalent module categories, `A` is separable exactly when `B` is. -/
theorem isSeparableAlgebra_iff_of_isModuleEquivalent
    (h : IsModuleEquivalent k C (RightMod A) (RightMod B)) :
    IsSeparableAlgebra A ↔ IsSeparableAlgebra B := by
  refine ⟨of_isModuleEquivalent k h, of_isModuleEquivalent k ?_⟩
  obtain ⟨F, hF, hFa, hFl, _⟩ := h
  let _ : F.asEquivalence.functor.LeftLinear C := hF
  have : F.asEquivalence.functor.Additive := hFa
  have : F.asEquivalence.functor.Linear k := hFl
  exact ⟨F.asEquivalence.inverse, inverseLeftLinear F.asEquivalence,
    Equivalence.inverse_additive _, Equivalence.inverseLinear k _, inferInstance⟩

end Abelian

end Checks.SeparableMorita
