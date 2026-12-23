/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Families of tensor products with their braiding

Labelled objects and morphisms of a braided monoidal category form tensor products, with the
braiding, when one family of isomorphisms from `F x ⊗ G x` to `K x` carries the tensor products of
two labelled morphisms, and the braidings, to the third ones.  This file lifts such families along an
equivalence to pairs of objects, moves them along a fully faithful braided functor, and finds when
the braiding of a vector space with itself is the identity.

## Main results

* `Checks.exists_squares_of_iso_tensor`: tensor products and braidings, lifted along an equivalence
  to pairs.
* `Checks.exists_iso_tensor_map_iff`: their images under a fully faithful braided functor.
* `Checks.comp_eq_id_of_braiding`: the exchange is an involution.
* `Checks.tmul_comm_iff_rank_le_one`: the factors of the tensors in `V ⊗ V` commute exactly when `V`
  is at most one-dimensional.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Checks

section Squares

variable {W V : Type*} [Category W] [Category V] [MonoidalCategory V] [BraidedCategory V]

/-- Labelled objects and morphisms of `V` that form tensor products, with the braiding, are up to
isomorphisms of the objects the images of objects and morphisms of `W`, when `Φ₁` and `Φ₂` give an
equivalence of `W` with the pairs of objects of `V`, the tensor product of `Φ₁` and `Φ₂` is `Φ₃`
through `τ`, and `σ` exchanges `Φ₁` and `Φ₂` compatibly with the braiding. -/
theorem exists_squares_of_iso_tensor {Φ₁ Φ₂ Φ₃ : W ⥤ V} {σ : W ⥤ W}
    {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p} {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p}
    {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p} [(Φ₁.prod' Φ₂).IsEquivalence]
    (τ : Φ₁.prod' Φ₂ ⋙ tensor V ≅ Φ₃)
    (hβ : ∀ p : W, (β_ (Φ₁.obj p) (Φ₂.obj p)).hom ≫
      (eqToHom (h₁ p).symm ⊗ₘ eqToHom (h₂ p).symm) ≫ τ.hom.app (σ.obj p) ≫ eqToHom (h₃ p) =
        τ.hom.app p)
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G K : T → V}
    {Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x')} {Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')}
    {Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
    {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    (φ : ∀ x, F x ⊗ G x ≅ K x)
    (hnat : ∀ {x x' : T} (s : S x x'), (Fm s ⊗ₘ Gm s) ≫ (φ x').hom = (φ x).hom ≫ Km s)
    (hflip : ∀ β : B, (β_ (F (l β)) (G (l β))).hom ≫ (Fb β ⊗ₘ Gb β) ≫ (φ (r β)).hom =
      (φ (l β)).hom ≫ Kb β) :
    ∃ (t : T → W) (a : ∀ x, Φ₁.obj (t x) ≅ F x) (b : ∀ x, Φ₂.obj (t x) ≅ G x)
      (c : ∀ x, Φ₃.obj (t x) ≅ K x),
      (∀ {x x' : T} (s : S x x'), ∃ u : t x ⟶ t x',
        Φ₁.map u ≫ (a x').hom = (a x).hom ≫ Fm s ∧ Φ₂.map u ≫ (b x').hom = (b x).hom ≫ Gm s ∧
          Φ₃.map u ≫ (c x').hom = (c x).hom ≫ Km s) ∧
      ∀ β : B, ∃ e : σ.obj (t (l β)) ⟶ t (r β),
        Φ₁.map e ≫ (a (r β)).hom = eqToHom (h₁ _) ≫ (b (l β)).hom ≫ Fb β ∧
          Φ₂.map e ≫ (b (r β)).hom = eqToHom (h₂ _) ≫ (a (l β)).hom ≫ Gb β ∧
            Φ₃.map e ≫ (c (r β)).hom = eqToHom (h₃ _) ≫ (c (l β)).hom ≫ Kb β := by
  let P := Φ₁.prod' Φ₂
  let i : ∀ x, P.obj (P.objPreimage (F x, G x)) ≅ (F x, G x) := fun x => P.objObjPreimageIso _
  let a : ∀ x, Φ₁.obj (P.objPreimage (F x, G x)) ≅ F x := fun x =>
    (CategoryTheory.Prod.fst V V).mapIso (i x)
  let b : ∀ x, Φ₂.obj (P.objPreimage (F x, G x)) ≅ G x := fun x =>
    (CategoryTheory.Prod.snd V V).mapIso (i x)
  have hτ : ∀ {p q : W} (u : p ⟶ q),
      Φ₃.map u = τ.inv.app p ≫ (Φ₁.map u ⊗ₘ Φ₂.map u) ≫ τ.hom.app q :=
    fun {p q} u => by
      have h : (Φ₁.map u ⊗ₘ Φ₂.map u) ≫ τ.hom.app q = τ.hom.app p ≫ Φ₃.map u := τ.hom.naturality u
      rw [h]
      simp
  have hσ : ∀ p : W, eqToHom (h₃ p) ≫ τ.inv.app p ≫ (β_ (Φ₁.obj p) (Φ₂.obj p)).hom =
      τ.inv.app (σ.obj p) ≫ (eqToHom (h₁ p) ⊗ₘ eqToHom (h₂ p)) := fun p => by
    calc _ = eqToHom (h₃ p) ≫ τ.inv.app p ≫ ((β_ (Φ₁.obj p) (Φ₂.obj p)).hom ≫
          (eqToHom (h₁ p).symm ⊗ₘ eqToHom (h₂ p).symm) ≫ τ.hom.app (σ.obj p) ≫ eqToHom (h₃ p)) ≫
            eqToHom (h₃ p).symm ≫ τ.inv.app (σ.obj p) ≫ (eqToHom (h₁ p) ⊗ₘ eqToHom (h₂ p)) := by
          simp
      _ = _ := by
          rw [hβ]
          simp
  refine ⟨fun x => P.objPreimage (F x, G x), a, b,
    fun x => (τ.app _).symm ≪≫ (a x ⊗ᵢ b x) ≪≫ φ x, fun {x x'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, hu⟩ := P.map_surjective
      (((a x).hom ≫ Fm s ≫ (a x').inv, (b x).hom ≫ Gm s ≫ (b x').inv) :
        P.obj (P.objPreimage (F x, G x)) ⟶ P.obj (P.objPreimage (F x', G x')))
    have hu₁ : Φ₁.map u = (a x).hom ≫ Fm s ≫ (a x').inv := congrArg Prod.fst hu
    have hu₂ : Φ₂.map u = (b x).hom ≫ Gm s ≫ (b x').inv := congrArg Prod.snd hu
    refine ⟨u, by simp [hu₁], by simp [hu₂], ?_⟩
    have hs := hnat s
    rw [hτ, hu₁, hu₂]
    simp [← hs]
  · obtain ⟨e, he⟩ := P.map_surjective
      ((eqToHom (h₁ _) ≫ (b (l β)).hom ≫ Fb β ≫ (a (r β)).inv,
        eqToHom (h₂ _) ≫ (a (l β)).hom ≫ Gb β ≫ (b (r β)).inv) :
        P.obj (σ.obj (P.objPreimage (F (l β), G (l β)))) ⟶ P.obj (P.objPreimage (F (r β), G (r β))))
    have he₁ : Φ₁.map e = _ := congrArg Prod.fst he
    have he₂ : Φ₂.map e = _ := congrArg Prod.snd he
    refine ⟨e, by simp [he₁], by simp [he₂], ?_⟩
    have hs := hflip β
    rw [hτ, he₁, he₂]
    simp [← hs, reassoc_of% hσ (P.objPreimage (F (l β), G (l β)))]

end Squares

/-- A fully faithful braided functor keeps and reflects families of tensor products with the
braiding. -/
theorem exists_iso_tensor_map_iff {V W : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [Category W] [MonoidalCategory W] [BraidedCategory W] (Φ : V ⥤ W)
    [Φ.Braided] [Φ.Full] [Φ.Faithful] {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
    {F G K : T → V} {Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x')}
    {Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')} {Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x')}
    {Fb : ∀ b : B, G (l b) ⟶ F (r b)} {Gb : ∀ b : B, F (l b) ⟶ G (r b)}
    {Kb : ∀ b : B, K (l b) ⟶ K (r b)} :
    (∃ φ : ∀ x, F x ⊗ G x ≅ K x,
      (∀ {x x' : T} (s : S x x'), (Fm s ⊗ₘ Gm s) ≫ (φ x').hom = (φ x).hom ≫ Km s) ∧
        ∀ b : B, (β_ (F (l b)) (G (l b))).hom ≫ (Fb b ⊗ₘ Gb b) ≫ (φ (r b)).hom =
          (φ (l b)).hom ≫ Kb b) ↔
      ∃ φ : ∀ x, Φ.obj (F x) ⊗ Φ.obj (G x) ≅ Φ.obj (K x),
        (∀ {x x' : T} (s : S x x'),
          (Φ.map (Fm s) ⊗ₘ Φ.map (Gm s)) ≫ (φ x').hom = (φ x).hom ≫ Φ.map (Km s)) ∧
          ∀ b : B, (β_ (Φ.obj (F (l b))) (Φ.obj (G (l b)))).hom ≫
            (Φ.map (Fb b) ⊗ₘ Φ.map (Gb b)) ≫ (φ (r b)).hom = (φ (l b)).hom ≫ Φ.map (Kb b) := by
  have key : ∀ φ : ∀ x, F x ⊗ G x ≅ K x,
      ((∀ {x x' : T} (s : S x x'), (Fm s ⊗ₘ Gm s) ≫ (φ x').hom = (φ x).hom ≫ Km s) ↔
        ∀ {x x' : T} (s : S x x'), (Φ.map (Fm s) ⊗ₘ Φ.map (Gm s)) ≫
          (Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (φ x')).hom =
            (Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (φ x)).hom ≫ Φ.map (Km s)) ∧
      ((∀ b : B, (β_ (F (l b)) (G (l b))).hom ≫ (Fb b ⊗ₘ Gb b) ≫ (φ (r b)).hom =
          (φ (l b)).hom ≫ Kb b) ↔
        ∀ b : B, (β_ (Φ.obj (F (l b))) (Φ.obj (G (l b)))).hom ≫
          (Φ.map (Fb b) ⊗ₘ Φ.map (Gb b)) ≫
            (Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (φ (r b))).hom =
              (Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (φ (l b))).hom ≫ Φ.map (Kb b)) := by
    intro φ
    constructor
    · refine forall_congr' fun x => forall_congr' fun x' => forall_congr' fun s => ?_
      rw [← Φ.map_injective.eq_iff, ← cancel_epi (Functor.LaxMonoidal.μ Φ (F x) (G x))]
      simp
    · refine forall_congr' fun b => ?_
      rw [← Φ.map_injective.eq_iff, ← cancel_epi (Functor.LaxMonoidal.μ Φ (F (l b)) (G (l b)))]
      simp
  constructor
  · rintro ⟨φ, h, h'⟩
    exact ⟨_, (key φ).1.1 h, (key φ).2.1 h'⟩
  · rintro ⟨ψ, h, h'⟩
    have hψ : ∀ x, ψ x = Functor.Monoidal.μIso Φ _ _ ≪≫
        Φ.mapIso (Φ.preimageIso ((Functor.Monoidal.μIso Φ _ _).symm ≪≫ ψ x)) := fun x => by
      ext
      simp
    obtain ⟨φ, rfl⟩ : ∃ φ : ∀ x, F x ⊗ G x ≅ K x,
        (fun x => Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (φ x)) = ψ :=
      ⟨_, (funext hψ).symm⟩
    exact ⟨φ, (key φ).1.2 h, (key φ).2.2 h'⟩

/-- In a symmetric monoidal category the exchanges of `X ⊗ Y` with `X' ⊗ Y'` given by mutually
inverse morphisms are mutually inverse. -/
theorem comp_eq_id_of_braiding {V : Type*} [Category V] [MonoidalCategory V] [SymmetricCategory V]
    {X Y X' Y' P P' : V} {φ : X ⊗ Y ≅ P} {φ' : X' ⊗ Y' ≅ P'} {f : X ⟶ Y'} {g : Y ⟶ X'}
    {f' : Y' ⟶ X} {g' : X' ⟶ Y} {k : P ⟶ P'} {k' : P' ⟶ P}
    (h : (β_ X Y).hom ≫ (g ⊗ₘ f) ≫ φ'.hom = φ.hom ≫ k)
    (h' : (β_ X' Y').hom ≫ (f' ⊗ₘ g') ≫ φ.hom = φ'.hom ≫ k') (hf : f ≫ f' = 𝟙 X)
    (hg : g ≫ g' = 𝟙 Y) : k ≫ k' = 𝟙 P := by
  rw [← cancel_epi φ.hom, ← reassoc_of% h, ← h', Category.comp_id,
    BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc,
    tensorHom_comp_tensorHom_assoc, hf, hg, id_tensorHom_id, Category.id_comp]

/-- The factors of the tensors in `V ⊗ V` commute exactly when `V` is at most one-dimensional. -/
theorem tmul_comm_iff_rank_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (∀ u v : V, v ⊗ₜ[K] u = u ⊗ₜ[K] v) ↔ Module.rank K V ≤ 1 := by
  constructor
  · intro h
    by_cases h₀ : ∀ v : V, v = 0
    · exact rank_le_one_iff.2 ⟨0, fun v => ⟨0, by rw [h₀ v, smul_zero]⟩⟩
    obtain ⟨v₀, hv₀⟩ := not_forall.1 h₀
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K v₀).1 hv₀)
    refine rank_le_one_iff.2 ⟨v₀, fun v => ⟨(f v₀)⁻¹ * f v, ?_⟩⟩
    have h' := congrArg (TensorProduct.lift (LinearMap.lsmul K V ∘ₗ f)) (h v₀ v)
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply] at h'
    rw [mul_smul, h', inv_smul_smul₀ hf]
  · intro h u v
    obtain ⟨v₀, h₀⟩ := rank_le_one_iff.1 h
    obtain ⟨a, rfl⟩ := h₀ u
    obtain ⟨b, rfl⟩ := h₀ v
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_comm a b]

end Checks
