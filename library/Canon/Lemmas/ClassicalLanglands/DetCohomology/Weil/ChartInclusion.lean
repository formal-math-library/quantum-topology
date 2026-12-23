import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistScalar
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Inclusions of Čech complexes of two charts

A map of overlap modules carrying charts into charts is a map of the Čech complexes. If it is
injective and the charts of the target generate modulo its image it is an inclusion whose cokernel
has cohomology in degree `0` only. When the cokernel on one chart maps bijectively to that on the
overlap, that cohomology is the cokernel on the other chart.

## Main statements

* `DetCohomology.Weil.cechInclusion`, `DetCohomology.Weil.classesSnd`,
  `DetCohomology.Weil.classesFst`.
* `DetCohomology.Inclusion.Classes.map`, `DetCohomology.Inclusion.Classes.twistScalar_map`.
-/

open Module

universe u v

namespace DetCohomology

variable {R : Type u} [CommRing R]

namespace Inclusion.Classes

variable {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {I : Inclusion d d'} {T T' : Type*} [AddCommGroup T]
  [Module R T] [AddCommGroup T'] [Module R T']

/-- The identification with an isomorphic module. -/
def map (P : Classes I T) (e : T ≃ₗ[R] T') : Classes I T' where
  cls := e.toLinearMap.comp P.cls
  surjective := e.surjective.comp P.surjective
  ker x := by simp [P.ker]

/-- The scalar of a twist does not see an isomorphism of the cokernel. -/
theorem twistScalar_map (P : Classes I T) (e : T ≃ₗ[R] T') {n : ℕ} (a : Res d) (b : Res d')
    (β : Basis (Fin n) R T) : (P.map e).twistScalar a b (β.map e) = P.twistScalar a b β := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  rw [P.twistScalar_eq b hF, (P.map e).twistScalar_eq b (F := F) fun j ↦ ?_]
  obtain ⟨h, h'⟩ := hF j
  exact ⟨h, by simp [map, h']⟩

end Inclusion.Classes

namespace Weil

variable {M M' : Type v} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {M₀ M₁ : Submodule R M} {M₀' M₁' : Submodule R M'}

/-- The Čech complex of two charts. -/
def cech (M₀ M₁ : Submodule R M) : M₀ × M₁ →ₗ[R] M :=
  M₀.subtype.coprod M₁.subtype

@[simp]
theorem cech_apply (x : M₀ × M₁) : cech M₀ M₁ x = x.1 + x.2 :=
  rfl

/-- The inclusion of Čech complexes of an injective map of overlap modules. -/
def cechInclusion (σ : M →ₗ[R] M') (h₀ : ∀ x ∈ M₀, σ x ∈ M₀') (h₁ : ∀ x ∈ M₁, σ x ∈ M₁')
    (hσ : Function.Injective σ) (hgen : LinearMap.range σ ⊔ M₀' ⊔ M₁' = ⊤) :
    Inclusion (cech M₀ M₁) (cech M₀' M₁') where
  i₀ := (σ.restrict h₀).prodMap (σ.restrict h₁)
  i₁ := σ
  comm x := (map_add σ x.1.1 x.2.1).symm
  injective₀ x y h := by
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq, Subtype.ext_iff] at h
    exact Prod.ext (Subtype.ext (hσ h.1)) (Subtype.ext (hσ h.2))
  injective₁ := hσ
  surjective₁ m := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hgen ▸ Submodule.mem_top : m ∈ _)
    obtain ⟨-, ⟨w, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨w, (⟨x, hx⟩, ⟨z, hz⟩), by simp [add_assoc]⟩

variable {σ : M →ₗ[R] M'} {h₀ : ∀ x ∈ M₀, σ x ∈ M₀'} {h₁ : ∀ x ∈ M₁, σ x ∈ M₁'}
  {hσ : Function.Injective σ} {hgen : LinearMap.range σ ⊔ M₀' ⊔ M₁' = ⊤}

theorem mem_comap_iff {x : M₀' × M₁'} :
    x ∈ Submodule.comap (cech M₀' M₁') (LinearMap.range (cechInclusion σ h₀ h₁ hσ hgen).i₁) ↔
      (x.1 : M') + x.2 ∈ LinearMap.range σ :=
  Iff.rfl

/-- The image of the second chart, as a submodule of the second chart of the target. -/
abbrev image₁ (σ : M →ₗ[R] M') (M₁ : Submodule R M) (M₁' : Submodule R M') : Submodule R M₁' :=
  (M₁.map σ).comap M₁'.subtype

/-- When the cokernel on the first chart maps bijectively to that on the overlap, the cohomology
of the cokernel is the cokernel on the second chart. -/
def classesSnd (hsurj : LinearMap.range σ ⊔ M₀' = ⊤)
    (hker : ∀ y, σ y ∈ M₀' → y ∈ M₀) :
    (cechInclusion σ h₀ h₁ hσ hgen).Classes (M₁' ⧸ image₁ σ M₁ M₁') where
  cls := (image₁ σ M₁ M₁').mkQ ∘ₗ LinearMap.snd R M₀' M₁' ∘ₗ Submodule.subtype _
  surjective := by
    rintro ⟨x⟩
    obtain ⟨-, ⟨w, rfl⟩, y, hy, h⟩ := Submodule.mem_sup.1
      (hsurj ▸ Submodule.mem_top : (x : M') ∈ LinearMap.range σ ⊔ M₀')
    exact ⟨⟨(-⟨y, hy⟩, x), w, by simp [cech_apply, cechInclusion, ← h]⟩, rfl⟩
  ker := by
    rintro ⟨⟨x₀, x₁⟩, w, hw⟩
    simp only [cechInclusion, cech_apply] at hw
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      have : σ (w - y) = x₀ := by rw [map_sub, hw, hyx, add_sub_cancel_right]
      exact ⟨(⟨w - y, hker _ (this ▸ x₀.2)⟩, ⟨y, hy⟩),
        Prod.ext (Subtype.ext this) (Subtype.ext hyx)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z.2, z.2.2, by simpa [cechInclusion] using congrArg (fun p ↦ (p.2 : M')) hz⟩

/-- When the cokernel on the second chart maps bijectively to that on the overlap, the cohomology
of the cokernel is the cokernel on the first chart, with the opposite sign. -/
def classesFst (hsurj : LinearMap.range σ ⊔ M₁' = ⊤)
    (hker : ∀ y, σ y ∈ M₁' → y ∈ M₁) :
    (cechInclusion σ h₀ h₁ hσ hgen).Classes (M₀' ⧸ image₁ σ M₀ M₀') where
  cls := -((image₁ σ M₀ M₀').mkQ ∘ₗ LinearMap.fst R M₀' M₁' ∘ₗ Submodule.subtype _)
  surjective := by
    rintro ⟨x⟩
    obtain ⟨-, ⟨w, rfl⟩, y, hy, h⟩ := Submodule.mem_sup.1
      (hsurj ▸ Submodule.mem_top : (x : M') ∈ LinearMap.range σ ⊔ M₁')
    refine ⟨⟨(-x, ⟨y, hy⟩), -w, by simp [cech_apply, cechInclusion, ← h]⟩, ?_⟩
    simp
    rfl
  ker := by
    rintro ⟨⟨x₀, x₁⟩, w, hw⟩
    simp only [cechInclusion, cech_apply] at hw
    simp only [LinearMap.neg_apply, neg_eq_zero, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      have : σ (w - y) = x₁ := by rw [map_sub, hw, hyx, add_sub_cancel_left]
      exact ⟨(⟨y, hy⟩, ⟨w - y, hker _ (this ▸ x₁.2)⟩),
        Prod.ext (Subtype.ext hyx) (Subtype.ext this)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z.1, z.1.2, by simpa [cechInclusion] using congrArg (fun p ↦ (p.1 : M')) hz⟩

/-- When both cokernels map bijectively to that on the overlap, the two identifications agree
there. -/
theorem map_classesFst_eq (hs₀ : LinearMap.range σ ⊔ M₀' = ⊤) (hk₀ : ∀ y, σ y ∈ M₀' → y ∈ M₀)
    (hs₁ : LinearMap.range σ ⊔ M₁' = ⊤) (hk₁ : ∀ y, σ y ∈ M₁' → y ∈ M₁) {T : Type*}
    [AddCommGroup T] [Module R T] (q : M' →ₗ[R] T) (hq : ∀ y, q (σ y) = 0)
    (e₀ : (M₀' ⧸ image₁ σ M₀ M₀') ≃ₗ[R] T) (he₀ : ∀ x : M₀', e₀ (Submodule.Quotient.mk x) = q x)
    (e₁ : (M₁' ⧸ image₁ σ M₁ M₁') ≃ₗ[R] T) (he₁ : ∀ x : M₁', e₁ (Submodule.Quotient.mk x) = q x) :
    (classesFst (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs₁ hk₁).map e₀ =
      (classesSnd hs₀ hk₀).map e₁ := by
  have : ((classesFst (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs₁ hk₁).map e₀).cls =
      ((classesSnd hs₀ hk₀).map e₁).cls := by
    refine LinearMap.ext fun ⟨⟨x₀, x₁⟩, w, hw⟩ ↦ ?_
    simp only [cechInclusion, cech_apply] at hw
    simp only [Inclusion.Classes.map, classesFst, classesSnd, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.neg_apply, Submodule.coe_subtype, LinearMap.fst_apply,
      LinearMap.snd_apply, Submodule.mkQ_apply, map_neg, he₀, he₁]
    rw [neg_eq_iff_add_eq_zero, ← map_add, ← hw, hq]
  generalize (classesFst (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs₁ hk₁).map e₀ = P at *
  generalize (classesSnd (h₀ := h₀) (h₁ := h₁) (hσ := hσ) (hgen := hgen) hs₀ hk₀).map e₁ = Q at *
  obtain ⟨_, _, _⟩ := P
  obtain ⟨_, _, _⟩ := Q
  subst this
  rfl

end Weil

end DetCohomology
