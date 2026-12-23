/-
Tests for the centre by right half-braidings.
-/
import Canon.CategoryTheory.Monoidal.Center.Right
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.CategoryTheory.RightCenter
import Canon.Lemmas.CategoryTheory.RightCenterEquivalence
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the centre by right half-braidings

* The half-braiding of `(V, γ)` at `X` runs from `X ⊗ V` to `V ⊗ X`; tensor products and the unit
  lie over those of `C`, the half-braiding of a product is `(V ⊗ δ) (γ ⊗ W)`, and the braiding
  of `(U, γ)` with `(V, δ)` is `δ_U`.
* Inverting half-braidings is an isomorphism with Mathlib's centre; it is strict for tensor
  products and the unit and reverses the braiding.
* The right centre of a rigid category has duals on both sides, over those of the category.
* For super lines there are at least four classes of central objects over two degrees; for lines
  of the trivial group, whose families of natural isomorphisms form `ℂˣ`, there is one.
* A braided category maps to its right centre by its braiding.
* For the symmetric group on three letters, a discrete monoidal category, a transposition has no
  half-braiding, and the right centre is a point.
-/

namespace CategoryTheory.RightCenterSanity

universe v u

open MonoidalCategory MonoidalOpposite TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of an object runs from `X ⊗ V` to `V ⊗ X` and is natural. -/
theorem halfBraiding_natural (M : RightCenter C) {X Y : C} (f : X ⟶ Y) :
    ∃ (γX : X ⊗ M.unmop.1.unmop ≅ M.unmop.1.unmop ⊗ X)
      (γY : Y ⊗ M.unmop.1.unmop ≅ M.unmop.1.unmop ⊗ Y),
      f ▷ M.unmop.1.unmop ≫ γY.hom = γX.hom ≫ M.unmop.1.unmop ◁ f :=
  ⟨(M.unmop.2.β (mop X)).unmop, (M.unmop.2.β (mop Y)).unmop,
    congrArg Quiver.Hom.unmop (M.unmop.2.naturality f.mop)⟩

/-- Tensor products and the unit lie over those of `C`. -/
theorem tensor_over (U V : RightCenter C) :
    (U ⊗ V).unmop.1.unmop = U.unmop.1.unmop ⊗ V.unmop.1.unmop ∧
      (𝟙_ (RightCenter C)).unmop.1.unmop = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- The braiding of `(U, γ)` with `(V, δ)` is `δ_U`. -/
theorem braiding_eq (U V : RightCenter C) :
    (β_ U V).hom.unmop.f.unmop = (V.unmop.2.β U.unmop.1).hom.unmop :=
  rfl

/-- The half-braiding of a tensor product is `(U ⊗ δ) (γ ⊗ V)`. -/
theorem tensor_halfBraiding (U V : RightCenter C) (X : C) :
    ((U ⊗ V).unmop.2.β (mop X)).hom.unmop =
      (α_ X U.unmop.1.unmop V.unmop.1.unmop).inv ≫
        (U.unmop.2.β (mop X)).hom.unmop ▷ V.unmop.1.unmop ≫
          (α_ U.unmop.1.unmop X V.unmop.1.unmop).hom ≫
            U.unmop.1.unmop ◁ (V.unmop.2.β (mop X)).hom.unmop ≫
              (α_ U.unmop.1.unmop V.unmop.1.unmop X).inv := by
  simp

/-- Inverting half-braidings is an isomorphism with the centre by left half-braidings. -/
theorem exists_iso_center :
    ∃ (F : RightCenter C ⥤ Center C) (G : Center C ⥤ RightCenter C),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ :=
  ⟨Center.rightToLeft C, Center.leftToRight C, Center.rightToLeft_leftToRight C,
    Center.leftToRight_rightToLeft C⟩

/-- A braided category maps to its right centre: `X` with the braiding `Y ⊗ X ≅ X ⊗ Y`. -/
theorem exists_of_braided [BraidedCategory C] (X : C) :
    ∃ M : RightCenter C, M.unmop.1.unmop = X ∧
      ∀ Y : C, HEq (M.unmop.2.β (mop Y)).hom.unmop (β_ Y X).hom :=
  ⟨mop ((Center.ofBraided Cᴹᵒᵖ).obj (mop X)), rfl, fun _ => HEq.rfl⟩

/-- A transposition has no right half-braiding. -/
theorem not_exists_swap :
    ¬ ∃ M : RightCenter (Discrete (Equiv.Perm (Fin 3))),
      M.unmop.1.unmop.as = Equiv.swap 0 1 := by
  rintro ⟨⟨⟨⟨⟨σ⟩⟩, b⟩⟩, rfl : σ = Equiv.swap 0 1⟩
  exact absurd (Discrete.eq_of_hom (b.β (mop (Discrete.mk (Equiv.swap 1 2)))).hom.unmop)
    (by decide)

/-- The right centre of the symmetric group on three letters is a point. -/
theorem perm_three :
    ∀ M N : RightCenter (Discrete (Equiv.Perm (Fin 3))), Nonempty (M ≅ N) := by
  have central : ∀ σ : Equiv.Perm (Fin 3), (∀ τ, τ * σ = σ * τ) → σ = 1 := by decide
  rintro ⟨⟨⟨⟨σ⟩⟩, b⟩⟩ ⟨⟨⟨⟨τ⟩⟩, c⟩⟩
  obtain rfl : σ = 1 :=
    central σ fun ρ => Discrete.eq_of_hom (b.β (mop (Discrete.mk ρ))).hom.unmop
  obtain rfl : τ = 1 :=
    central τ fun ρ => Discrete.eq_of_hom (c.β (mop (Discrete.mk ρ))).hom.unmop
  have h : b = c := by
    obtain ⟨β, _, _⟩ := b
    obtain ⟨γ, _, _⟩ := c
    congr
    funext U
    exact Iso.ext (Quiver.Hom.unmop_inj (Subsingleton.elim _ _))
  exact ⟨eqToIso (by rw [h])⟩

section Equivalence

/-- Half-braidings with the same components are equal. -/
theorem halfBraiding_ext {D : Type*} [Category D] [MonoidalCategory D] {X : D}
    {b b' : HalfBraiding X} (h : ∀ U, (b.β U).hom = (b'.β U).hom) : b = b' := by
  obtain ⟨β, _, _⟩ := b
  obtain ⟨β', _, _⟩ := b'
  obtain rfl : β = β' := funext fun U => Iso.ext (h U)
  rfl

/-- Inverting half-braidings keeps the underlying object, sends `γ` to `γ⁻¹`, is strict for
tensor products and the unit, and sends `c_{U,V}` to the inverse of the braiding of Mathlib's
centre. -/
theorem inverse_monoidal :
    ∃ F : RightCenter C ⥤ Center C, F.IsEquivalence ∧
      (∀ M : RightCenter C, (F.obj M).1 = M.unmop.1.unmop ∧
        ∀ X : C, HEq ((F.obj M).2.β X).hom (M.unmop.2.β (mop X)).inv.unmop) ∧
      (∀ U V : RightCenter C, F.obj (U ⊗ V) = F.obj U ⊗ F.obj V) ∧
      F.obj (𝟙_ (RightCenter C)) = 𝟙_ (Center C) ∧
      ∀ U V : RightCenter C,
        HEq (F.map (β_ U V).hom).f (β_ (F.obj V) (F.obj U)).inv.f := by
  refine ⟨Center.rightToLeft C, ?_, fun M => ⟨rfl, fun _ => HEq.rfl⟩, ?_, ?_, ?_⟩
  · exact Functor.IsEquivalence.mk' (Center.leftToRight C)
      (eqToIso (Center.rightToLeft_leftToRight C).symm)
      (eqToIso (Center.leftToRight_rightToLeft C))
  · intro U V
    refine Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun X => ?_))
    let a : X ⊗ U.unmop.1.unmop ≅ U.unmop.1.unmop ⊗ X := (U.unmop.2.β (mop X)).unmop
    let b : X ⊗ V.unmop.1.unmop ≅ V.unmop.1.unmop ⊗ X := (V.unmop.2.β (mop X)).unmop
    change ((((α_ U.unmop.1.unmop V.unmop.1.unmop X).hom ≫ U.unmop.1.unmop ◁ b.inv) ≫
        (α_ U.unmop.1.unmop X V.unmop.1.unmop).inv) ≫ a.inv ▷ V.unmop.1.unmop) ≫
          (α_ X U.unmop.1.unmop V.unmop.1.unmop).hom =
      (α_ U.unmop.1.unmop V.unmop.1.unmop X).hom ≫ U.unmop.1.unmop ◁ b.inv ≫
        (α_ U.unmop.1.unmop X V.unmop.1.unmop).inv ≫ a.inv ▷ V.unmop.1.unmop ≫
          (α_ X U.unmop.1.unmop V.unmop.1.unmop).hom
    simp only [Category.assoc]
  · refine Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun X => ?_))
    rfl
  · intro U V
    refine heq_of_eq ?_
    exact (IsIso.Iso.inv_hom (((Center.rightToLeft C).obj V).2.β U.unmop.1.unmop)).symm

/-- Inverting half-braidings is a monoidal equivalence with Mathlib's centre, its tensorators lying
over identities, and it carries the inverse braiding to the braiding. -/
theorem monoidal_equivalence :
    (Center.leftToRight C).IsEquivalence ∧
      (∀ U V : Center C,
        (Functor.LaxMonoidal.μ (Center.leftToRight C) U V).unmop.f.unmop = 𝟙 (U.1 ⊗ V.1)) ∧
      ∀ U V : Center C,
        (β_ ((Center.leftToRight C).obj U) ((Center.leftToRight C).obj V)).hom ≫
            Functor.LaxMonoidal.μ (Center.leftToRight C) V U ≫
              (Center.leftToRight C).map (β_ V U).hom =
          Functor.LaxMonoidal.μ (Center.leftToRight C) U V :=
  ⟨(Center.leftRightEquivalence C).isEquivalence_functor, Center.leftToRight_μ C,
    Center.leftToRight_braiding C⟩

end Equivalence

section Rigidity

/-- Duals in the monoidal opposite on the other side. -/
local instance leftRigidMop [RightRigidCategory C] : LeftRigidCategory Cᴹᵒᵖ where
  leftDual X :=
    { leftDual := mop ((unmop X)ᘁ : C)
      exact :=
        { coevaluation' := (η_ (unmop X) ((unmop X)ᘁ : C)).mop
          evaluation' := (ε_ (unmop X) ((unmop X)ᘁ : C)).mop
          coevaluation_evaluation' := Quiver.Hom.unmop_inj
            (ExactPairing.evaluation_coevaluation (unmop X) ((unmop X)ᘁ : C))
          evaluation_coevaluation' := Quiver.Hom.unmop_inj
            (ExactPairing.coevaluation_evaluation (unmop X) ((unmop X)ᘁ : C)) } }

/-- An exact pairing seen in the monoidal opposite is an exact pairing of the exchanged pair. -/
theorem exactPairing_mop {D : Type*} [Category D] [MonoidalCategory D] {X Y : D}
    [ExactPairing X Y] : Nonempty (ExactPairing (mop Y) (mop X)) :=
  ⟨{ coevaluation' := (η_ X Y).mop
     evaluation' := (ε_ X Y).mop
     coevaluation_evaluation' := Quiver.Hom.unmop_inj (ExactPairing.evaluation_coevaluation X Y)
     evaluation_coevaluation' :=
       Quiver.Hom.unmop_inj (ExactPairing.coevaluation_evaluation X Y) }⟩

/-- The right centre of a rigid category is rigid: every object has duals on both sides, lying
over the duals of the underlying object. -/
theorem exists_duals [RigidCategory C] (M : RightCenter C) :
    (∃ R : RightCenter C, R.unmop.1.unmop = (M.unmop.1.unmop)ᘁ ∧
        Nonempty (ExactPairing M R)) ∧
      ∃ L : RightCenter C, L.unmop.1.unmop = (ᘁ(M.unmop.1.unmop) : C) ∧
        Nonempty (ExactPairing L M) := by
  let : RightRigidCategory Cᴹᵒᵖ := MonoidalOpposite.rightRigidCategory C
  let : RigidCategory Cᴹᵒᵖ := {}
  let N : DrinfeldCenter Cᴹᵒᵖ := M.unmop
  exact ⟨⟨mop (ᘁN : DrinfeldCenter Cᴹᵒᵖ), rfl, exactPairing_mop (D := DrinfeldCenter Cᴹᵒᵖ) (X := ᘁN) (Y := N)⟩,
    ⟨mop (Nᘁ : DrinfeldCenter Cᴹᵒᵖ), rfl, exactPairing_mop (D := DrinfeldCenter Cᴹᵒᵖ) (X := N) (Y := Nᘁ)⟩⟩

end Rigidity

section Lines

open RibbonBalancedSanity

/-- The half-braiding of the line of degree `g` with the character `a ↦ (-1)^(e a)`. -/
noncomputable def lineHalfBraiding (g e : ZMod 2) :
    HalfBraiding (mop (⟨g⟩ : Ln (ZMod 2))) where
  β U := Iso.mop
    { hom := ofEq (add_comm U.unmop.as g) (sz e U.unmop.as : ℂ)
      inv := ofEq (add_comm g U.unmop.as) (sz e U.unmop.as : ℂ)⁻¹
      hom_inv_id := hom_ext (mul_inv_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _)))
      inv_hom_id := hom_ext (inv_mul_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _))) }
  monoidal U U' := Quiver.Hom.unmop_inj (hom_ext (by simp [sz_add_right, mul_comm]))
  naturality {U U'} f := Quiver.Hom.unmop_inj (hom_ext (by
    rcases deg_cases f.unmop with h | h
    · simp [h, mul_comm]
    · simp [h]))

/-- The object of the right centre given by a degree and a character. -/
noncomputable def lineObj (g e : ZMod 2) : RightCenter (Ln (ZMod 2)) :=
  mop ⟨mop ⟨g⟩, lineHalfBraiding g e⟩

/-- The super lines have at least four isomorphism classes of central objects, though only two
of objects: morphisms of the centre commute with the half-braidings. -/
theorem four_classes :
    ∃ f : Fin 4 → RightCenter (Ln (ZMod 2)), ∀ i j, Nonempty (f i ≅ f j) → i = j := by
  refine ⟨fun i => lineObj (![0, 0, 1, 1] i) (![0, 1, 0, 1] i), fun i j h => ?_⟩
  obtain ⟨t⟩ := h
  have key : ∀ g e g' e' : ZMod 2, (lineObj g e ≅ lineObj g' e') → g = g' ∧ sz e 1 = sz e' 1 := by
    intro g e g' e' t
    have hg : g = g' := as_eq_of_iso
      (X := (⟨g⟩ : Ln (ZMod 2))) (Y := ⟨g'⟩)
      { hom := t.hom.unmop.f.unmop
        inv := t.inv.unmop.f.unmop
        hom_inv_id := congrArg (fun φ => φ.unmop.f.unmop) t.hom_inv_id
        inv_hom_id := congrArg (fun φ => φ.unmop.f.unmop) t.inv_hom_id }
    refine ⟨hg, ?_⟩
    have hc : v t.hom.unmop.f.unmop * (sz e' 1 : ℂ) = (sz e 1 : ℂ) * v t.hom.unmop.f.unmop :=
      congrArg v (congrArg Quiver.Hom.unmop (t.hom.unmop.comm (mop (⟨1⟩ : Ln (ZMod 2)))))
    have hne : v t.hom.unmop.f.unmop ≠ 0 := by
      intro h0
      have h1 : v t.hom.unmop.f.unmop * v t.inv.unmop.f.unmop = 1 :=
        congrArg (fun φ : lineObj g e ⟶ lineObj g e => v φ.unmop.f.unmop) t.hom_inv_id
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [mul_comm] at hc
    exact_mod_cast (mul_right_cancel₀ hne hc).symm
  have h := key _ _ _ _ t
  revert h
  clear t key
  revert i j
  decide

/-- A half-braiding over the lines of the trivial group has scalar one. -/
theorem halfBraiding_scalar (M : RightCenter (Ln (ZMod 1))) (U : (Ln (ZMod 1))ᴹᵒᵖ) :
    v (M.unmop.2.β U).hom.unmop = 1 := by
  have h : v (M.unmop.2.β (U ⊗ U)).hom.unmop =
      v (M.unmop.2.β U).hom.unmop * v (M.unmop.2.β U).hom.unmop := by
    rw [M.unmop.2.monoidal]
    simp [mul_comm]
  have hU : U ⊗ U = U := congrArg mop (congrArg Ln.mk (Subsingleton.elim _ _))
  have h' : v (M.unmop.2.β (U ⊗ U)).hom.unmop = v (M.unmop.2.β U).hom.unmop := by
    rw [hU]
  have hne : v (M.unmop.2.β U).hom.unmop ≠ 0 := by
    intro h0
    have h1 : v (M.unmop.2.β U).hom.unmop * v (M.unmop.2.β U).inv.unmop = 1 :=
      congrArg v (congrArg Quiver.Hom.unmop (M.unmop.2.β U).hom_inv_id)
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_right_eq_self₀.1 (h.symm.trans h') |>.resolve_right hne

/-- Lines of the trivial group: the hexagon leaves a single central object. -/
theorem trivial_lines_point :
    ∀ M N : RightCenter (Ln (ZMod 1)), Nonempty (M ≅ N) := by
  have one := halfBraiding_scalar
  have hd : ∀ X Y : Ln (ZMod 1), X.as = Y.as := fun _ _ => Subsingleton.elim _ _
  have hom : ∀ M N : RightCenter (Ln (ZMod 1)), ∃ f : M ⟶ N, v f.unmop.f.unmop = 1 := fun M N =>
    ⟨Quiver.Hom.mop ⟨(ofEq (hd M.unmop.1.unmop N.unmop.1.unmop) 1).mop, fun U =>
      Quiver.Hom.unmop_inj (hom_ext (by simp [one]))⟩, rfl⟩
  intro M N
  obtain ⟨f, hf⟩ := hom M N
  obtain ⟨f', hf'⟩ := hom N M
  exact ⟨⟨f, f', Quiver.Hom.unmop_inj (Center.ext _ _ (Quiver.Hom.unmop_inj (hom_ext (by
      change v f.unmop.f.unmop * v f'.unmop.f.unmop = 1
      rw [hf, hf', one_mul])))),
    Quiver.Hom.unmop_inj (Center.ext _ _ (Quiver.Hom.unmop_inj (hom_ext (by
      change v f'.unmop.f.unmop * v f.unmop.f.unmop = 1
      rw [hf, hf', one_mul]))))⟩⟩

/-- On lines of the trivial group compatibility with tensor products leaves one half-braiding
among the natural families, whose scalars are arbitrary. -/
theorem subsingleton_trivial_lines : Subsingleton (RightCenter (Ln (ZMod 1))) := by
  constructor
  rintro ⟨⟨⟨⟨a⟩⟩, b⟩⟩ ⟨⟨⟨⟨a'⟩⟩, b'⟩⟩
  obtain rfl : a = a' := Subsingleton.elim _ _
  refine congrArg mop (Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun U => ?_)))
  exact Quiver.Hom.unmop_inj (hom_ext ((halfBraiding_scalar ⟨⟨_, b⟩⟩ U).trans
    (halfBraiding_scalar ⟨⟨_, b'⟩⟩ U).symm))

end Lines

/-- The symmetric group on three letters has one central object. -/
theorem subsingleton_perm_three :
    Subsingleton (RightCenter (Discrete (Equiv.Perm (Fin 3)))) := by
  have central : ∀ σ : Equiv.Perm (Fin 3), (∀ τ, τ * σ = σ * τ) → σ = 1 := by decide
  constructor
  rintro ⟨⟨⟨⟨σ⟩⟩, b⟩⟩ ⟨⟨⟨⟨τ⟩⟩, c⟩⟩
  obtain rfl : σ = 1 :=
    central σ fun ρ => Discrete.eq_of_hom (b.β (mop (Discrete.mk ρ))).hom.unmop
  obtain rfl : τ = 1 :=
    central τ fun ρ => Discrete.eq_of_hom (c.β (mop (Discrete.mk ρ))).hom.unmop
  exact congrArg mop (Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun U =>
    Quiver.Hom.unmop_inj (Subsingleton.elim _ _))))

end CategoryTheory.RightCenterSanity
