import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Theory
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

noncomputable section

universe w v u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- An isomorphism of monoidal categories: a monoidal equivalence (`MonoidalEquivalence`) whose
functor is also an isomorphism of the underlying categories (Mathlib's `Functor.IsIso`: full,
faithful and bijective on objects, with strict inverse `Functor.strictInv`).
See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Remark 2.8.6, unnumbered.
Catalogue: qt-def-isomorphism-of-monoidal-categories. -/
structure MonoidalIsomorphism (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] extends MonoidalEquivalence C D where
  /-- The functor is an isomorphism of categories. -/
  [isIso : toEquivalence.functor.IsIso]

attribute [instance] MonoidalIsomorphism.isIso

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The conjugation functor `Ad_X : A ↦ (X ⊗ A) ⊗ Y` for an exact pairing `(X, Y)`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.60.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
def conjugation (X Y : C) : C ⥤ C := tensorLeft X ⋙ tensorRight Y

section Conjugation

variable (X Y : C) [ExactPairing X Y]

/-- See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.60.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
def conjugationμ (A B : C) : ((X ⊗ A) ⊗ Y) ⊗ ((X ⊗ B) ⊗ Y) ⟶ (X ⊗ (A ⊗ B)) ⊗ Y :=
  𝟙 _ ⊗≫ X ◁ A ◁ (ε_ X Y ▷ B ▷ Y) ⊗≫ 𝟙 _

/-- The unit of `Ad_X`: `η : 𝟙 ⟶ X ⊗ X⁻¹`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.60.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
def conjugationε : 𝟙_ C ⟶ (X ⊗ 𝟙_ C) ⊗ Y := η_ X Y ⊗≫ 𝟙 _

/-- `Ad_X` is lax monoidal for every exact pairing.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.60.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
instance conjugation.laxMonoidal : (conjugation X Y).LaxMonoidal where
  ε := conjugationε X Y
  μ := conjugationμ X Y
  μ_natural_left {A A'} f B := by
    dsimp [conjugation, conjugationμ]
    calc _ = 𝟙 _ ⊗≫ X ◁ (f ▷ _ ≫ A' ◁ (ε_ X Y ▷ B ▷ Y)) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A ◁ (ε_ X Y ▷ B ▷ Y) ≫ f ▷ _) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  μ_natural_right {B B'} A g := by
    dsimp [conjugation, conjugationμ]
    calc _ = 𝟙 _ ⊗≫ X ◁ A ◁ (((Y ⊗ X) ◁ g ≫ ε_ X Y ▷ B') ▷ Y) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ A ◁ ((ε_ X Y ▷ B ≫ 𝟙_ C ◁ g) ▷ Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  associativity A B D := by
    dsimp [conjugation, conjugationμ]
    calc _ = 𝟙 _ ⊗≫ X ◁ A ◁ ((ε_ X Y ▷ (B ⊗ ((Y ⊗ X) ⊗ D)) ≫
          𝟙_ C ◁ B ◁ (ε_ X Y ▷ D)) ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ A ◁ (((Y ⊗ X) ◁ B ◁ (ε_ X Y ▷ D) ≫
          ε_ X Y ▷ (B ⊗ (𝟙_ C ⊗ D))) ▷ Y) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = _ := by monoidal
  left_unitality A := by
    dsimp [conjugation, conjugationμ, conjugationε]
    calc _ = 𝟙 _ ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ A ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ A ▷ Y ⊗≫ 𝟙 _ :=
          by
          rw [ExactPairing.evaluation_coevaluation]
      _ = _ := by monoidal
  right_unitality A := by
    dsimp [conjugation, conjugationμ, conjugationε]
    calc _ = 𝟙 _ ⊗≫ X ◁ A ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ A ◁ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ :=
          by
          rw [ExactPairing.coevaluation_evaluation]
      _ = _ := by monoidal

/-- For invertible `X` (`η`, `ε` invertible) `Ad_X` is a monoidal functor.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.60.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
instance conjugation.monoidal [IsIso (η_ X Y)] [IsIso (ε_ X Y)] :
    (conjugation X Y).Monoidal :=
  have : IsIso (Functor.LaxMonoidal.ε (conjugation X Y)) := by
    change IsIso (conjugationε X Y); unfold conjugationε monoidalComp; infer_instance
  have : ∀ A B, IsIso (Functor.LaxMonoidal.μ (conjugation X Y) A B) := fun A B => by
    change IsIso (conjugationμ X Y A B); unfold conjugationμ monoidalComp; infer_instance
  .ofLaxMonoidal _

end Conjugation

variable (C)

/-- `X₁ ⊗ ⋯ ⊗ Xₙ₊₁ ≅ X₁ ⊗ (X₂ ⊗ ⋯ ⊗ Xₙ₊₁)`, the prepending isomorphism.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def tupleConsIso : (n : ℕ) → (X : Fin (n + 1) → C) →
    (tensorTupleFunctor C (n + 1)).obj X ≅ X 0 ⊗ (tensorTupleFunctor C n).obj fun i => X i.succ
  | 0, X => (ρ_ (X 0)).symm
  | _ + 1, _ => Iso.refl _

/-- `X₁ ⊗ ⋯ ⊗ Xₙ₊₁ ≅ (X₁ ⊗ ⋯ ⊗ Xₙ) ⊗ Xₙ₊₁`, the appending isomorphism.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def tupleSnocIso : (n : ℕ) → (X : Fin (n + 1) → C) →
    (tensorTupleFunctor C (n + 1)).obj X ≅
      (tensorTupleFunctor C n).obj (fun i => X i.castSucc) ⊗ X (Fin.last n)
  | 0, X => (λ_ (X 0)).symm
  | 1, _ => Iso.refl _
  | n + 2, X =>
      whiskerLeftIso (X 0) (tupleSnocIso (n + 1) fun i => X i.succ) ≪≫ (α_ _ _ _).symm

/-- The tuple with entries `i`, `i + 1` (from `0`; the last pair if out of range) fused.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def mergeTuple : (n : ℕ) → ℕ → (Fin (n + 2) → C) → Fin (n + 1) → C
  | 0, _, X => Fin.cons (X 0 ⊗ X 1) fun j => X j.succ.succ
  | _ + 1, 0, X => Fin.cons (X 0 ⊗ X 1) fun j => X j.succ.succ
  | n + 1, i + 1, X => Fin.cons (X 0) (mergeTuple n i fun j => X j.succ)

/-- The associativity isomorphism identifying the tensor products of a tuple and of its fusion.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def mergeIso : (n i : ℕ) → (X : Fin (n + 2) → C) →
    (tensorTupleFunctor C (n + 2)).obj X ≅
      (tensorTupleFunctor C (n + 1)).obj (mergeTuple C n i X)
  | 0, _, _ => Iso.refl _
  | n + 1, 0, X =>
      (α_ (X 0) (X 1) ((tensorTupleFunctor C (n + 1)).obj fun j => X j.succ.succ)).symm
  | n + 1, i + 1, X => whiskerLeftIso (X 0) (mergeIso n i fun j => X j.succ)

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Families `(g_X)` of endomorphisms of `X₁ ⊗ ⋯ ⊗ Xₙ`, one for each `n`-tuple of objects.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
abbrev DavydovYetterFamily (n : ℕ) : Type _ :=
  ∀ X : Fin n → C, (tensorTupleFunctor C n).obj X ⟶ (tensorTupleFunctor C n).obj X

/-- The tangent cochains `Cⁿ`: the natural families (`End(X₁ ⊗ ⋯ ⊗ Xₙ)` as a functor of
`X`).
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def davydovYetterCochains (n : ℕ) : Submodule k (DavydovYetterFamily C n) where
  carrier := {g | ∀ ⦃X X' : Fin n → C⦄ (f : X ⟶ X'),
    g X ≫ (tensorTupleFunctor C n).map f = (tensorTupleFunctor C n).map f ≫ g X'}
  add_mem' ha hb _ _ f := by
    simp only [Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add, ha f, hb f]
  zero_mem' _ _ f := by
    simp only [Pi.zero_apply, Limits.zero_comp, Limits.comp_zero]
  smul_mem' c g hg _ _ f := by
    simp only [Pi.smul_apply, Linear.smul_comp, Linear.comp_smul, hg f]

/-- The face `f₀`, `g ↦ id_{X₁} ⊗ g_{X₂…}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def consFace (n : ℕ) : DavydovYetterFamily C n →ₗ[k] DavydovYetterFamily C (n + 1) :=
  LinearMap.pi fun X =>
    (Linear.homCongr k (tupleConsIso C n X).symm (tupleConsIso C n X).symm).toLinearMap ∘ₗ
      (tensorLeft (X 0)).mapLinearMap k ∘ₗ LinearMap.proj fun i : Fin n => X i.succ

/-- The face `fₙ₊₁`, `g ↦ g_{X₁…Xₙ} ⊗ id_{Xₙ₊₁}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def snocFace (n : ℕ) : DavydovYetterFamily C n →ₗ[k] DavydovYetterFamily C (n + 1) :=
  LinearMap.pi fun X =>
    (Linear.homCongr k (tupleSnocIso C n X).symm (tupleSnocIso C n X).symm).toLinearMap ∘ₗ
      (tensorRight (X (Fin.last n))).mapLinearMap k ∘ₗ
        LinearMap.proj fun i : Fin n => X i.castSucc

/-- The face `fᵢ₊₁`, `g ↦ g_{…, Xᵢ₊₁ ⊗ Xᵢ₊₂, …}` (entries `i`, `i + 1` from `0`
fused).
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def mergeFace (n i : ℕ) :
    DavydovYetterFamily C (n + 1) →ₗ[k] DavydovYetterFamily C (n + 2) :=
  LinearMap.pi fun X =>
    (Linear.homCongr k (mergeIso C n i X).symm (mergeIso C n i X).symm).toLinearMap ∘ₗ
      LinearMap.proj (mergeTuple C n i X)

/-- The differential `δⁿ = Σ_{k=0}^{n+1} (-1)ᵏ fₖ : Cⁿ → Cⁿ⁺¹`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Definition E.15.
Catalogue: qt-def-tangent-complex. -/
def davydovYetterDifferential :
    (n : ℕ) → DavydovYetterFamily C n →ₗ[k] DavydovYetterFamily C (n + 1)
  | 0 => consFace C k 0 - snocFace C k 0
  | m + 1 => consFace C k (m + 1) +
      ∑ i ∈ Finset.range (m + 1), (-1 : k) ^ (i + 1) • mergeFace C k m i +
      (-1 : k) ^ (m + 2) • snocFace C k (m + 1)

/-- The `n`-cocycles `Ker δⁿ ∩ Cⁿ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, Eq. (238).
Catalogue: qt-con-davydov-yetter-cohomology. -/
def davydovYetterCocycles (n : ℕ) : Submodule k (DavydovYetterFamily C n) :=
  LinearMap.ker (davydovYetterDifferential C k n) ⊓ davydovYetterCochains C k n

/-- The `n`-coboundaries `Im δⁿ⁻¹` (zero for `n = 0`).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, Eq. (238).
Catalogue: qt-con-davydov-yetter-cohomology. -/
def davydovYetterCoboundaries : (n : ℕ) → Submodule k (DavydovYetterFamily C n)
  | 0 => ⊥
  | n + 1 => (davydovYetterCochains C k n).map (davydovYetterDifferential C k n)

variable {C} [Linear ℂ C]

/-- A first-order deformation of the moves `F`, `α`, `β`: natural directions `f`, `a`, `b`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
structure InfinitesimalDeformation where
  /-- The direction of `F`. -/
  assoc : leftAssocTensor C ⟶ rightAssocTensor C
  /-- The direction of `α`. -/
  rightUnit : 𝟭 C ⟶ tensorRight (𝟙_ C)
  /-- The direction of `β`. -/
  leftUnit : 𝟭 C ⟶ tensorLeft (𝟙_ C)

/-- The component `f_{xyz} : (x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z)` of the direction of `F`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
abbrev InfinitesimalDeformation.f (d : InfinitesimalDeformation (C := C)) (x y z : C) :
    (x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z) := d.assoc.app (x, y, z)

/-- The components `a_x : x ⟶ x ⊗ 𝟙`, `b_x : x ⟶ 𝟙 ⊗ x` of the directions of `α`, `β`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
abbrev InfinitesimalDeformation.a (d : InfinitesimalDeformation (C := C)) (x : C) :
    x ⟶ x ⊗ 𝟙_ C :=
  d.rightUnit.app x

@[inherit_doc InfinitesimalDeformation.a]
abbrev InfinitesimalDeformation.b (d : InfinitesimalDeformation (C := C)) (x : C) :
    x ⟶ 𝟙_ C ⊗ x :=
  d.leftUnit.app x

variable (F : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z))
  (αm : ∀ X : C, X ⟶ X ⊗ 𝟙_ C) (βm : ∀ X : C, X ⟶ 𝟙_ C ⊗ X)

/-- Permissible: the pentagon and triangle equations hold for `F + t f`, `α + t a`, `β + t b`
to first order in `t` (the `t`-coefficients, on splitting vectors of simple total charge).
Tested only on maps `ψ` out of simple objects: vacuous if `C` has no simple objects, and may be
weaker than the full equations if `C` is not semisimple (Kitaev's regime is semisimple). Contrast
`CategoryTheory.MonoidalCategory.InfinitesimalDeformation.IsTrivial`, which states full equations.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
structure InfinitesimalDeformation.IsPermissible (d : InfinitesimalDeformation (C := C)) :
    Prop where
  /-- The `t`-coefficient of the pentagon equation for `F + t f` (product rule: one term for each
  of the three `F`-moves on the left and each of the two on the right). -/
  pentagon (x y z w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ ((x ⊗ y) ⊗ z) ⊗ w) :
    ψ ≫ (d.f x y z ▷ w ≫ (F x (y ⊗ z) w).hom ≫ x ◁ (F y z w).hom +
      (F x y z).hom ▷ w ≫ d.f x (y ⊗ z) w ≫ x ◁ (F y z w).hom +
      (F x y z).hom ▷ w ≫ (F x (y ⊗ z) w).hom ≫ x ◁ d.f y z w) =
    ψ ≫ (d.f (x ⊗ y) z w ≫ (F x y (z ⊗ w)).hom +
      (F (x ⊗ y) z w).hom ≫ d.f x y (z ⊗ w))
  /-- The `t`-coefficient of triangle (a), Eq. (181): `(α + t a) ▷ w` then `F + t f` is
  `x ◁ (β + t b)`. -/
  middle (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ (d.a x ▷ w ≫ (F x (𝟙_ C) w).hom + αm x ▷ w ≫ d.f x (𝟙_ C) w) =
      ψ ≫ x ◁ d.b w
  /-- The `t`-coefficient of triangle (b): a trivial branch attached by `β + t b` on the left. -/
  left (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ (d.b x ▷ w ≫ (F (𝟙_ C) x w).hom + βm x ▷ w ≫ d.f (𝟙_ C) x w) =
      d.b u.1.out ≫ 𝟙_ C ◁ ψ
  /-- The `t`-coefficient of triangle (c), a trivial branch attached by `α + t a` on the right;
  the derivative of `(F + t f)⁻¹` is `-F⁻¹ f F⁻¹`. -/
  right (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ (x ◁ d.a w ≫ (F x w (𝟙_ C)).inv -
      x ◁ αm w ≫ (F x w (𝟙_ C)).inv ≫ d.f x w (𝟙_ C) ≫ (F x w (𝟙_ C)).inv) =
      d.a u.1.out ≫ ψ ▷ 𝟙_ C

/-- The component `g_{xy} : x ⊗ y ⟶ x ⊗ y` of an endomorphism `g` of the tensor functor (a gauge
direction), typed at `x ⊗ y`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
abbrev gaugeComponent (g : tensor C ⟶ tensor C) (x y : C) : x ⊗ y ⟶ x ⊗ y := g.app (x, y)

/-- Trivial: the first-order effect of a gauge change `Γ = 1 + t g` (`g` natural on `X ⊗ Y`)
and phase `γ = 1 + t c`: `f = F (g_{x,yz} + x ◁ g_{yz}) - (g_{xy,z} + g_{xy} ▷ z) F`,
`a = c α + α g`, `b = c β + β g`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6, p. 89.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
def InfinitesimalDeformation.IsTrivial (d : InfinitesimalDeformation (C := C)) : Prop :=
  ∃ (g : tensor C ⟶ tensor C) (c : ℂ),
    (∀ x y z : C, d.f x y z =
      (F x y z).hom ≫ (gaugeComponent g x (y ⊗ z) + x ◁ gaugeComponent g y z) -
        (gaugeComponent g (x ⊗ y) z + gaugeComponent g x y ▷ z) ≫ (F x y z).hom) ∧
    (∀ x : C, d.a x = c • αm x + αm x ≫ gaugeComponent g x (𝟙_ C)) ∧
    ∀ x : C, d.b x = c • βm x + βm x ≫ gaugeComponent g (𝟙_ C) x

/-- An isomorphism (gauge equivalence) from the fusion theory `(F', α', β')` to `(F, α, β)`
on `C`: unitary `Γ_{ab}` on `a ⊗ b` (acting on `V_c^{ab}` by `ψ ↦ ψ Γ`) and a phase `γ` with
Eqs. (239)–(240).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6.1, Eqs. (239)-(242).
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
structure FusionGaugeEquivalence [DaggerCategory C]
    (F' : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z))
    (αm' : ∀ X : C, X ⟶ X ⊗ 𝟙_ C) (βm' : ∀ X : C, X ⟶ 𝟙_ C ⊗ X) where
  /-- The basis change `Γ`. -/
  Γ : tensor C ≅ tensor C
  /-- The phase `γ`. -/
  γ : ℂ
  /-- Each `Γ_{xy}` is unitary. -/
  unitary (x y : C) : IsUnitary (Γ.hom.app (x, y))
  /-- The phase has modulus one. -/
  norm_γ : ‖γ‖ = 1
  /-- Eq. (239), on splitting vectors `ψ ∈ V_u^{(xy)z}` of simple total charge `u`:
  `Γ_{xy,z} (Γ_{xy} ▷ z) F = F' Γ_{x,yz} (x ◁ Γ_{yz})`. Vacuous if `C` has no simple objects;
  may be weaker than the full equation if `C` is not semisimple (Kitaev's regime is semisimple). -/
  assoc (x y z : C) (u : SimpleClass C) (ψ : u.1.out ⟶ (x ⊗ y) ⊗ z) :
    ψ ≫ Γ.hom.app (x ⊗ y, z) ≫ Γ.hom.app (x, y) ▷ z ≫ (F x y z).hom =
      ψ ≫ (F' x y z).hom ≫ Γ.hom.app (x, y ⊗ z) ≫ x ◁ Γ.hom.app (y, z)
  /-- Eq. (240) for `α`: `α_x = γ α'_x Γ_{x1}`. -/
  rightUnit (x : C) : αm x = γ • (αm' x ≫ Γ.hom.app (x, 𝟙_ C))
  /-- Eq. (240) for `β`: `β_x = γ β'_x Γ_{1x}`. -/
  leftUnit (x : C) : βm x = γ • (βm' x ≫ Γ.hom.app (𝟙_ C, x))

/-- Eq. (241): with braidings `R`, `R'`, the gauge equivalence intertwines them.
Tested only on maps `ψ` out of simple objects: vacuous if `C` has none, and may be weaker than the
full equation if `C` is not semisimple (Kitaev's regime is semisimple).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.6.1, Eqs. (239)-(242).
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
def FusionGaugeEquivalence.IsBraided [DaggerCategory C] {F' αm' βm'}
    (e : FusionGaugeEquivalence F αm βm F' αm' βm') (R R' : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X) :
    Prop :=
  ∀ (x y : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ y),
    ψ ≫ e.Γ.hom.app (x, y) ≫ (R x y).hom = ψ ≫ (R' x y).hom ≫ e.Γ.hom.app (y, x)

end MonoidalCategory

end CategoryTheory
