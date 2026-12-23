import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.RingHom.Etale

/-!
# One-forms under étale homomorphisms

The one-forms of an algebra are functorial. Along an étale homomorphism a frame of the one-forms
stays a frame, and one-forms glue if functions do.

## Main definitions

* `ComplementaryLemmas.DeRham.formsMap`: the image of one-forms under a homomorphism of algebras.

## Main results

* `ComplementaryLemmas.DeRham.bijective_smul_formsMap`: frames stay frames.
* `ComplementaryLemmas.DeRham.existsUnique_formsMap_eq`: one-forms glue.
-/

open KaehlerDifferential TensorProduct

namespace ComplementaryLemmas.DeRham

variable {R A B₀ B₁ B : Type*} [CommRing R] [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
  [Algebra R A] [Algebra R B₀] [Algebra R B₁] [Algebra R B]

/-- The image of one-forms under a homomorphism of algebras. -/
noncomputable def formsMap (f : A →ₐ[R] B) : Ω[A⁄R] →ₗ[R] Ω[B⁄R] :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  (KaehlerDifferential.map R R A B).restrictScalars R

/-- The image of the differential of a function. -/
theorem formsMap_D (f : A →ₐ[R] B) (a : A) : formsMap f (D R A a) = D R B (f a) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  exact map_D R R A B a

/-- The image of a multiple of a one-form. -/
theorem formsMap_smul (f : A →ₐ[R] B) (a : A) (w : Ω[A⁄R]) :
    formsMap f (a • w) = f a • formsMap f w := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  exact map_smul (KaehlerDifferential.map R R A B) a w

/-- One-forms are functorial. -/
theorem formsMap_formsMap (g : B₀ →ₐ[R] B) (f : A →ₐ[R] B₀) (w : Ω[A⁄R]) :
    formsMap g (formsMap f w) = formsMap (g.comp f) w := by
  have hw : w ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; simp only [formsMap_D]; rfl
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [formsMap_smul, hx]; rfl

/-- A frame of the one-forms stays a frame under étale homomorphisms. -/
theorem bijective_smul_formsMap {f : A →ₐ[R] B} (hf : f.toRingHom.Etale) {w : Ω[A⁄R]}
    (hw : Function.Bijective fun a : A => a • w) :
    Function.Bijective fun b : B => b • formsMap f w := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : Algebra.Etale A B := hf
  let e : A ≃ₗ[A] Ω[A⁄R] := .ofBijective (LinearMap.toSpanSingleton A _ w) hw
  let e' : B ≃ₗ[B] Ω[B⁄R] := (AlgebraTensorModule.rid A B B).symm.trans
    ((AlgebraTensorModule.congr (.refl B B) e).trans (tensorKaehlerEquivOfFormallyEtale R A B))
  have he (b : B) : e' b = b • formsMap f w := by
    change mapBaseChange R A B (b ⊗ₜ ((1 : A) • w)) = _
    rw [one_smul, mapBaseChange_tmul]
    rfl
  exact (funext he : ⇑e' = _) ▸ e'.bijective

section Glue

variable [Algebra A B₀] [Algebra A B₁] [Algebra A B] [Algebra B₀ B] [Algebra B₁ B]
  [IsScalarTower R A B₀] [IsScalarTower R A B₁] [IsScalarTower R A B] [IsScalarTower A B₀ B]
  [IsScalarTower A B₁ B] [IsScalarTower R B₀ B] [IsScalarTower R B₁ B]

omit [Algebra A B₁] [Algebra B₁ B] in
private theorem map_map (w : Ω[A⁄R]) : map R R B₀ B (map R R A B₀ w) = map R R A B w := by
  have : (map R R B₀ B).restrictScalars A ∘ₗ map R R A B₀ = map R R A B :=
    Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun a => by
      change map R R B₀ B (map R R A B₀ (D R A a)) = map R R A B (D R A a)
      rw [map_D, map_D, map_D, ← IsScalarTower.algebraMap_apply]
  exact congr($this w)

private theorem existsUnique_map_eq [Algebra.FormallyEtale A B₀] [Algebra.FormallyEtale A B₁]
    [Algebra.FormallyEtale A B] [Module.Flat A B]
    (hinj : ∀ a : A, algebraMap A B₀ a = 0 → algebraMap A B₁ a = 0 → a = 0)
    (hglue : ∀ b₀ b₁, algebraMap B₀ B b₀ = algebraMap B₁ B b₁ →
      ∃ a, algebraMap A B₀ a = b₀ ∧ algebraMap A B₁ a = b₁)
    (hsurj : ∀ b, ∃ b₀ b₁, algebraMap B₀ B b₀ - algebraMap B₁ B b₁ = b)
    {w₀ : Ω[B₀⁄R]} {w₁ : Ω[B₁⁄R]} (h : map R R B₀ B w₀ = map R R B₁ B w₁) :
    ∃! w : Ω[A⁄R], map R R A B₀ w = w₀ ∧ map R R A B₁ w = w₁ := by
  let f : A →ₗ[A] B₀ × B₁ := (Algebra.linearMap A B₀).prod (Algebra.linearMap A B₁)
  let g : B₀ × B₁ →ₗ[A] B := (IsScalarTower.toAlgHom A B₀ B).toLinearMap ∘ₗ .fst A B₀ B₁ -
    (IsScalarTower.toAlgHom A B₁ B).toLinearMap ∘ₗ .snd A B₀ B₁
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha =>
    hinj a congr(($ha).1) congr(($ha).2)
  have hg : Function.Surjective g := fun b => by
    obtain ⟨b₀, b₁, h⟩ := hsurj b
    exact ⟨(b₀, b₁), h⟩
  have hfg : Function.Exact f g := fun b => by
    constructor
    · intro hb
      obtain ⟨a, h₀, h₁⟩ := hglue b.1 b.2 (sub_eq_zero.1 hb)
      exact ⟨a, Prod.ext h₀ h₁⟩
    · rintro ⟨a, rfl⟩
      refine sub_eq_zero.2 ?_
      exact (IsScalarTower.algebraMap_apply A B₀ B a).symm.trans
        (IsScalarTower.algebraMap_apply A B₁ B a)
  -- the one-forms on the pieces are the tensor products with the one-forms of `A`
  let e := prodLeft A A B₀ B₁ Ω[A⁄R]
  have key (z : (B₀ × B₁) ⊗[A] Ω[A⁄R]) : mapBaseChange R A B (g.rTensor _ z) =
      map R R B₀ B (mapBaseChange R A B₀ (e z).1) -
        map R R B₁ B (mapBaseChange R A B₁ (e z).2) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add]; abel
    | tmul b w =>
      rw [LinearMap.rTensor_tmul, mapBaseChange_tmul]
      change _ = map R R B₀ B (mapBaseChange R A B₀ (b.1 ⊗ₜ w)) -
        map R R B₁ B (mapBaseChange R A B₁ (b.2 ⊗ₜ w))
      rw [mapBaseChange_tmul, mapBaseChange_tmul, map_smul, map_smul, map_map, map_map]
      change (algebraMap B₀ B b.1 - algebraMap B₁ B b.2) • _ = _
      rw [sub_smul, algebraMap_smul, algebraMap_smul]
  have hinj' : Function.Injective (f.rTensor Ω[A⁄R]) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg _
  let E₀ := tensorKaehlerEquivOfFormallyEtale R A B₀
  let E₁ := tensorKaehlerEquivOfFormallyEtale R A B₁
  have hz : g.rTensor _ (e.symm (E₀.symm w₀, E₁.symm w₁)) = 0 := by
    apply (tensorKaehlerEquivOfFormallyEtale R A B).injective
    rw [map_zero]
    refine (key _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg₂ _ (congrArg _ (E₀.apply_symm_apply _))
      (congrArg _ (E₁.apply_symm_apply _))).trans (sub_eq_zero.2 h)
  have hmap (w : Ω[A⁄R]) : e (f.rTensor _ (1 ⊗ₜ w)) = (1 ⊗ₜ w, 1 ⊗ₜ w) := by
    change ((algebraMap A B₀ 1) ⊗ₜ[A] w, (algebraMap A B₁ 1) ⊗ₜ[A] w) = _
    rw [map_one, map_one]
  have hE₀ (w : Ω[A⁄R]) : E₀ (1 ⊗ₜ w) = map R R A B₀ w :=
    (mapBaseChange_tmul _ _ _ _ _).trans (one_smul _ _)
  have hE₁ (w : Ω[A⁄R]) : E₁ (1 ⊗ₜ w) = map R R A B₁ w :=
    (mapBaseChange_tmul _ _ _ _ _).trans (one_smul _ _)
  obtain ⟨y, hy⟩ := (rTensor_exact Ω[A⁄R] hfg hg _).1 hz
  obtain ⟨w, rfl⟩ := (TensorProduct.lid A Ω[A⁄R]).symm.surjective y
  obtain ⟨hy₀, hy₁⟩ := Prod.mk.inj
    ((hmap w).symm.trans ((congrArg e hy).trans (e.apply_symm_apply _)))
  have hw₀ : map R R A B₀ w = w₀ := by
    rw [← hE₀, hy₀, E₀.apply_symm_apply]
  have hw₁ : map R R A B₁ w = w₁ := by
    rw [← hE₁, hy₁, E₁.apply_symm_apply]
  refine ⟨w, ⟨hw₀, hw₁⟩, fun w' ⟨h₀, h₁⟩ => (TensorProduct.lid A Ω[A⁄R]).symm.injective
    (hinj' (e.injective ((hmap w').trans (.trans ?_ (hmap w).symm))))⟩
  exact Prod.ext (E₀.injective (by rw [hE₀, hE₀, h₀, hw₀]))
    (E₁.injective (by rw [hE₁, hE₁, h₁, hw₁]))

end Glue

/-- **One-forms glue** on two étale pieces if functions do and if every function on the common part
of the pieces is a difference of functions on them. -/
theorem existsUnique_formsMap_eq {f₀ : A →ₐ[R] B₀} {f₁ : A →ₐ[R] B₁} {f : A →ₐ[R] B}
    {g₀ : B₀ →ₐ[R] B} {g₁ : B₁ →ₐ[R] B} (hf₀ : f₀.toRingHom.Etale) (hf₁ : f₁.toRingHom.Etale)
    (hf : f.toRingHom.Etale) (hg₀ : g₀.comp f₀ = f) (hg₁ : g₁.comp f₁ = f)
    (hglue : ∀ {b₀ b₁}, g₀ b₀ = g₁ b₁ → ∃! a, f₀ a = b₀ ∧ f₁ a = b₁)
    (hsurj : ∀ b, ∃ b₀ b₁, g₁ b₁ - g₀ b₀ = b) {w₀ : Ω[B₀⁄R]} {w₁ : Ω[B₁⁄R]}
    (h : formsMap g₀ w₀ = formsMap g₁ w₁) : ∃! w, formsMap f₀ w = w₀ ∧ formsMap f₁ w = w₁ := by
  let := f₀.toRingHom.toAlgebra
  let := f₁.toRingHom.toAlgebra
  let := g₀.toRingHom.toAlgebra
  let := g₁.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R A B₀ := .of_algebraMap_eq fun r => (f₀.commutes r).symm
  have : IsScalarTower R A B₁ := .of_algebraMap_eq fun r => (f₁.commutes r).symm
  have : IsScalarTower R B₀ B := .of_algebraMap_eq fun r => (g₀.commutes r).symm
  have : IsScalarTower R B₁ B := .of_algebraMap_eq fun r => (g₁.commutes r).symm
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower A B₀ B := .of_algebraMap_eq fun r => congr($hg₀.symm r)
  have : IsScalarTower A B₁ B := .of_algebraMap_eq fun r => congr($hg₁.symm r)
  have : Algebra.Etale A B₀ := hf₀
  have : Algebra.Etale A B₁ := hf₁
  have : Algebra.Etale A B := hf
  refine existsUnique_map_eq (fun a h₀ h₁ => ?_) (fun b₀ b₁ hb => (hglue hb).exists)
    (fun b => ?_) h
  · exact (hglue (b₀ := 0) (b₁ := 0) (by rw [map_zero, map_zero])).unique ⟨h₀, h₁⟩
      ⟨map_zero _, map_zero _⟩
  · obtain ⟨b₀, b₁, hb⟩ := hsurj (-b)
    exact ⟨b₀, b₁, by rw [← neg_neg b, ← hb]; exact (neg_sub _ _).symm⟩

end ComplementaryLemmas.DeRham
