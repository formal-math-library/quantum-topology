/-
Twists and the bimodule maps out of the shifted regular bimodule of a symmetric algebra.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Bimod.HalfBraidingShift
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Twists and maps out of the shifted regular bimodule

Let `A` be an algebra with a non-degenerate invariant form `κ` that is symmetric for a ribbon
structure `θ`.  The left action on `U ⊗ (A ⊗ V)` moves `A` past `U` by `c_{A,U}` and the right
one by `c_{V,A}`, so the two shifts are of opposite type.  A bimodule map from this bimodule to
`A` takes the twist of `U` to that of `V` (`Bimod.twist_comp_restrict_shift`); in particular it
vanishes when the twists are different scalars, which is the invariance under `T` of the torus
partition function.

* `CategoryTheory.Center.revObj U`: the half-braiding by the inverse braiding.
* `Bimod.shiftHom Φ`: the underlying morphism `U ⊗ (A ⊗ V) ⟶ A` of a bimodule map.
* `Bimod.restrictShift Φ`: the restriction of a bimodule map to `U ⊗ V`, by the unit of `A`.
* `TensorCat.IsRibbon.app_whiskerRight_comp_pairing`: the twist is adjoint for every pairing.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object with the half-braiding given by the inverse of the braiding. -/
def revObj (U : C) : Center C :=
  ⟨U, { β := fun Z => (β_ Z U).symm
        monoidal := fun Y Z => by simp
        naturality := fun f => by simp }⟩

end CategoryTheory.Center

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : Mon C}
  {U V : C}

/-- The underlying morphism of a map out of the shifted regular bimodule. -/
def shiftHom (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A) :
    U ⊗ (A.X ⊗ V) ⟶ A.X :=
  Φ.hom

/-- The restriction to `U ⊗ V`, by the unit of `A`, of a map out of the shifted regular
bimodule. -/
def restrictShift (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A) :
    U ⊗ V ⟶ A.X :=
  U ◁ ((λ_ V).inv ≫ η[A.X] ▷ V) ≫ shiftHom Φ

variable (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A)

/-- Left linearity of a map out of the shifted regular bimodule, on its restriction. -/
theorem whiskerLeft_restrictShift_comp_mul :
    A.X ◁ restrictShift Φ ≫ μ[A.X] =
      (α_ A.X U V).inv ≫ (β_ A.X U).hom ▷ V ≫ (α_ U A.X V).hom ≫ shiftHom Φ := by
  have h : ((α_ A.X U (A.X ⊗ V)).inv ≫ (β_ A.X U).hom ▷ (A.X ⊗ V) ≫
      (α_ U A.X (A.X ⊗ V)).hom ≫ U ◁ ((α_ A.X A.X V).inv ≫ μ[A.X] ▷ V)) ≫ shiftHom Φ =
      A.X ◁ shiftHom Φ ≫ μ[A.X] := Φ.left_act_hom
  calc A.X ◁ (U ◁ ((λ_ V).inv ≫ η[A.X] ▷ V) ≫ shiftHom Φ) ≫ μ[A.X]
      = A.X ◁ (U ◁ ((λ_ V).inv ≫ η[A.X] ▷ V)) ≫ (A.X ◁ shiftHom Φ ≫ μ[A.X]) := by simp
    _ = 𝟙 _ ⊗≫ ((A.X ⊗ U) ◁ (η[A.X] ▷ V) ≫ (β_ A.X U).hom ▷ (A.X ⊗ V)) ⊗≫
          U ◁ ((α_ A.X A.X V).inv ≫ μ[A.X] ▷ V) ≫ shiftHom Φ := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A.X U).hom ▷ (𝟙_ C ⊗ V) ≫ (U ⊗ A.X) ◁ (η[A.X] ▷ V)) ⊗≫
          U ◁ ((α_ A.X A.X V).inv ≫ μ[A.X] ▷ V) ≫ shiftHom Φ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (β_ A.X U).hom ▷ V ⊗≫ U ◁ (A.X ◁ η[A.X] ≫ μ[A.X]) ▷ V ⊗≫ shiftHom Φ := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- Right linearity of a map out of the shifted regular bimodule, on its restriction. -/
theorem restrictShift_whiskerRight_comp_mul :
    restrictShift Φ ▷ A.X ≫ μ[A.X] = (α_ U V A.X).hom ≫ U ◁ (β_ V A.X).hom ≫ shiftHom Φ := by
  have h : ((α_ U (A.X ⊗ V) A.X).hom ≫ U ◁ ((α_ A.X V A.X).hom ≫ A.X ◁ (β_ V A.X).hom ≫
      (α_ A.X A.X V).inv ≫ μ[A.X] ▷ V)) ≫ shiftHom Φ = shiftHom Φ ▷ A.X ≫ μ[A.X] :=
    Φ.right_act_hom
  calc (U ◁ ((λ_ V).inv ≫ η[A.X] ▷ V) ≫ shiftHom Φ) ▷ A.X ≫ μ[A.X]
      = (U ◁ ((λ_ V).inv ≫ η[A.X] ▷ V)) ▷ A.X ≫ (shiftHom Φ ▷ A.X ≫ μ[A.X]) := by simp
    _ = 𝟙 _ ⊗≫ U ◁ (η[A.X] ▷ (V ⊗ A.X) ≫ A.X ◁ (β_ V A.X).hom) ⊗≫
          U ◁ (μ[A.X] ▷ V) ≫ shiftHom Φ := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (𝟙_ C ◁ (β_ V A.X).hom ≫ η[A.X] ▷ (A.X ⊗ V)) ⊗≫
          U ◁ (μ[A.X] ▷ V) ≫ shiftHom Φ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ U ◁ (β_ V A.X).hom ⊗≫ U ◁ ((η[A.X] ▷ A.X ≫ μ[A.X]) ▷ V) ⊗≫ shiftHom Φ := by monoidal
    _ = _ := by rw [MonObj.one_mul]; monoidal

/-- A map out of the shifted regular bimodule is determined by its restriction. -/
theorem eq_of_restrictShift_eq
    (Ψ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A)
    (h : restrictShift Φ = restrictShift Ψ) : Φ = Ψ := by
  have h1 := whiskerLeft_restrictShift_comp_mul Φ
  rw [h, whiskerLeft_restrictShift_comp_mul Ψ] at h1
  exact Bimod.hom_ext _ _
    (((cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 h1))).symm)

/-- The centrality of the restriction: multiplying from the left is multiplying from the right
after moving past `U` and `V` by crossings of opposite type. -/
theorem restrictShift_central :
    A.X ◁ restrictShift Φ ≫ μ[A.X] = (α_ A.X U V).inv ≫ (β_ A.X U).hom ▷ V ≫
      (α_ U A.X V).hom ≫ U ◁ (β_ V A.X).inv ≫ (α_ U V A.X).inv ≫
        restrictShift Φ ▷ A.X ≫ μ[A.X] := by
  rw [whiskerLeft_restrictShift_comp_mul, restrictShift_whiskerRight_comp_mul,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]

end Bimod

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The twist is adjoint for every pairing**: twisting either factor before a morphism to the
unit object gives the same morphism. -/
theorem IsRibbon.app_whiskerRight_comp_pairing (hθ : IsRibbon θ) {X Y : C}
    (g : X ⊗ Y ⟶ 𝟙_ C) : θ.hom.app X ▷ Y ≫ g = X ◁ θ.hom.app Y ≫ g := by
  obtain ⟨p, rfl⟩ : ∃ p : X ⟶ (Yᘁ : C), g = p ▷ Y ≫ ε_ Y (Yᘁ : C) := by
    refine ⟨(ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ _ _ _).inv ≫ g ▷ (Yᘁ : C) ≫ (λ_ _).hom, ?_⟩
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ η_ Y (Yᘁ : C) ▷ Y ⊗≫ (g ▷ ((Yᘁ : C) ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y (Yᘁ : C)) ⊗≫
          𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ g := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hn : θ.hom.app X ≫ p = p ≫ θ.hom.app (Yᘁ : C) := (θ.hom.naturality p).symm
  have hm : θ.hom.app (Yᘁ : C) ▷ Y ≫ ε_ Y (Yᘁ : C) =
      (Yᘁ : C) ◁ θ.hom.app Y ≫ ε_ Y (Yᘁ : C) := by
    rw [← hθ.2 Y]
    exact rightAdjointMate_comp_evaluation _
  calc θ.hom.app X ▷ Y ≫ p ▷ Y ≫ ε_ Y (Yᘁ : C)
      = (θ.hom.app X ≫ p) ▷ Y ≫ ε_ Y (Yᘁ : C) := (comp_whiskerRight_assoc _ _ _ _).symm
    _ = (p ≫ θ.hom.app (Yᘁ : C)) ▷ Y ≫ ε_ Y (Yᘁ : C) := by rw [hn]
    _ = p ▷ Y ≫ θ.hom.app (Yᘁ : C) ▷ Y ≫ ε_ Y (Yᘁ : C) := comp_whiskerRight_assoc _ _ _ _
    _ = p ▷ Y ≫ (Yᘁ : C) ◁ θ.hom.app Y ≫ ε_ Y (Yᘁ : C) := congrArg (p ▷ Y ≫ ·) hm
    _ = X ◁ θ.hom.app Y ≫ p ▷ Y ≫ ε_ Y (Yᘁ : C) := (whisker_exchange_assoc _ _ _).symm

end TensorCat

namespace Bimod

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A : Mon C} {U V : C}

/-- The intertwining of twists for any family of endomorphisms that is adjoint for all
pairings and multiplicative up to the double braiding. -/
theorem app_comp_restrictShift_of_adjoint (t : ∀ X : C, X ⟶ X)
    (hadj : ∀ {X Y : C} (g : X ⊗ Y ⟶ 𝟙_ C), t X ▷ Y ≫ g = X ◁ t Y ≫ g)
    (htens : ∀ X Y : C, t (X ⊗ Y) = X ◁ t Y ≫ Pivotal.monodromy X Y ≫ t X ▷ Y)
    (e : A.X ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hb : b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ[A.X] ≫ e) =
      (λ_ A.X).hom ≫ (ρ_ A.X).inv)
    (hsym : t A.X ▷ A.X ≫ (β_ A.X A.X).hom ≫ μ[A.X] ≫ e = μ[A.X] ≫ e)
    (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A) :
    t U ▷ V ≫ restrictShift Φ = U ◁ t V ≫ restrictShift Φ := by
  set f := restrictShift Φ
  -- the form after `f`, with the twist of `A` moved to the free factor
  have hR : f ▷ A.X ≫ μ[A.X] ≫ e =
      (β_ (U ⊗ V) A.X).hom ≫ t A.X ▷ (U ⊗ V) ≫ A.X ◁ f ≫ μ[A.X] ≫ e := by
    conv_lhs => rw [← hsym]
    rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
      whiskerLeft_comp_assoc, ← hadj, whisker_exchange_assoc]
  have hg : A.X ◁ f ≫ μ[A.X] ≫ e =
      (α_ A.X U V).inv ≫ (Pivotal.monodromy A.X U ≫ t A.X ▷ U) ▷ V ≫
        (α_ A.X U V).hom ≫ A.X ◁ f ≫ μ[A.X] ≫ e := by
    conv_lhs => rw [← Category.assoc, restrictShift_central Φ]
    simp only [Category.assoc]
    rw [hR, BraidedCategory.braiding_tensor_left_hom]
    simp [Pivotal.monodromy, comp_whiskerRight]
  -- both twists have the same form against every element of `A`
  have hpair : A.X ◁ (t U ▷ V ≫ f) ≫ μ[A.X] ≫ e = A.X ◁ (U ◁ t V ≫ f) ≫ μ[A.X] ≫ e := by
    rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
    conv_lhs => rw [hg]
    calc _ = (α_ A.X U V).inv ≫ t (A.X ⊗ U) ▷ V ≫
          (α_ A.X U V).hom ≫ A.X ◁ f ≫ μ[A.X] ≫ e := by
            rw [htens]; simp
      _ = (α_ A.X U V).inv ≫ (A.X ⊗ U) ◁ t V ≫
          (α_ A.X U V).hom ≫ A.X ◁ f ≫ μ[A.X] ≫ e := by rw [hadj]
      _ = _ := by simp
  -- non-degeneracy
  have hrec : ∀ p : U ⊗ V ⟶ A.X, p = (λ_ _).inv ≫ b ▷ (U ⊗ V) ≫ (α_ _ _ _).hom ≫
      A.X ◁ (A.X ◁ p ≫ μ[A.X] ≫ e) ≫ (ρ_ A.X).hom := by
    intro p
    symm
    calc _ = 𝟙 _ ⊗≫ (b ▷ (U ⊗ V) ≫ (A.X ⊗ A.X) ◁ p) ⊗≫
          A.X ◁ (μ[A.X] ≫ e) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ p ≫ b ▷ A.X) ⊗≫ A.X ◁ (μ[A.X] ≫ e) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ p ⊗≫ (b ▷ A.X ≫ (α_ _ _ _).hom ≫ A.X ◁ (μ[A.X] ≫ e)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [hb]; monoidal
  rw [hrec (t U ▷ V ≫ f), hrec (U ◁ t V ≫ f), hpair]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Maps out of the shifted regular bimodule intertwine the twists**, when `A` has a
non-degenerate invariant symmetric form. -/
theorem twist_comp_restrict_shift (hθ : IsRibbon θ) (e : A.X ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hb : b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ[A.X] ≫ e) =
      (λ_ A.X).hom ≫ (ρ_ A.X).inv)
    (hsym : θ.hom.app A.X ▷ A.X ≫ (β_ A.X A.X).hom ≫ μ[A.X] ≫ e = μ[A.X] ≫ e)
    (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A) :
    θ.hom.app U ▷ V ≫ restrictShift Φ = U ◁ θ.hom.app V ≫ restrictShift Φ :=
  app_comp_restrictShift_of_adjoint (fun X => θ.hom.app X)
    (fun g => hθ.app_whiskerRight_comp_pairing g)
    (fun X Y => by
      refine (hθ.1 X Y).trans ?_
      rw [tensorHom_def', ← Category.assoc (β_ X Y).hom]
      change Pivotal.monodromy X Y ≫ _ = _
      rw [← Category.assoc, ← Pivotal.monodromy_naturality_right, Category.assoc]
      rfl)
    e b hb hsym Φ

section Vanishing

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

/-- **Invariance under `T`**: there is no non-zero map out of the shifted regular bimodule when
the twists of `U` and `V` are different scalars. -/
theorem shift_hom_eq_zero_of_twist_ne (hθ : IsRibbon θ) (e : A.X ⟶ 𝟙_ C)
    (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hb : b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ[A.X] ≫ e) =
      (λ_ A.X).hom ≫ (ρ_ A.X).inv)
    (hsym : θ.hom.app A.X ▷ A.X ≫ (β_ A.X A.X).hom ≫ μ[A.X] ≫ e = μ[A.X] ≫ e)
    {a c : k} (ha : θ.hom.app U = a • 𝟙 U) (hc : θ.hom.app V = c • 𝟙 V) (hne : a ≠ c)
    (Φ : shift (Center.revObj U) (Center.ofBraidedObj V) (regular A) ⟶ regular A) : Φ = 0 := by
  have h := twist_comp_restrict_shift hθ e b hb hsym Φ
  have h' : a • restrictShift Φ = c • restrictShift Φ :=
    calc a • restrictShift Φ = (a • 𝟙 U) ▷ V ≫ restrictShift Φ := by
          simp [MonoidalLinear.smul_whiskerRight]
      _ = U ◁ (c • 𝟙 V) ≫ restrictShift Φ :=
          ((congrArg (fun p : U ⟶ U => p ▷ V ≫ restrictShift Φ) ha).symm.trans h).trans
            (congrArg (fun p : V ⟶ V => U ◁ p ≫ restrictShift Φ) hc)
      _ = c • restrictShift Φ := by simp [MonoidalLinear.whiskerLeft_smul]
  have h0 : restrictShift Φ = 0 := by
    have h1 : (a - c) • restrictShift Φ = 0 := by rw [sub_smul, h', sub_self]
    rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) (restrictShift Φ), h1, smul_zero]
  refine eq_of_restrictShift_eq Φ 0 (h0.trans ?_)
  exact (Limits.comp_zero).symm

end Vanishing

end Bimod
