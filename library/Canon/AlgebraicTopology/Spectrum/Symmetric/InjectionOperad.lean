import Canon.AlgebraicTopology.Operad.Basic
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Degree
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.IterMul
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Laws
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.NaiveMap
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Universal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
noncomputable section
attribute [local instance high] Finsupp.module Submodule.Quotient.module
universe u

/-- `M(r)`, the injections `ω × r → ω`; `M(0)` is a point and `M(1) ≅ M`.
See more: Schwede, Symmetric spectra, Exercise E.I.68, unnumbered introductory paragraphs.
Catalogue: ht-con-injection-operad. -/
abbrev InjectionOperad (r : ℕ) : Type := ℕ × Fin r ↪ ℕ

/-- `h₁ + ⋯ + hᵣ : ω × r → ω × r`, `(a, i) ↦ (hᵢ a, i)`: `Mʳ` acts on `M(r)` by `ϕ ∘ (h₁ + ⋯ + hᵣ)`.
See more: Schwede, Symmetric spectra, Exercise E.I.68, unnumbered introductory paragraphs.
Catalogue: ht-con-injection-operad. -/
def InjectionOperad.blockMap {r : ℕ} (h : Fin r → InjectionMonoid) : ℕ × Fin r ↪ ℕ × Fin r :=
  ⟨fun p ↦ ((h p.2).1 p.1, p.2), by
    rintro ⟨a, i⟩ ⟨b, j⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    rw [(show Function.Injective (h i).1 from (h i).2) e₁]⟩

/-- `f ∈ M` is admissible for `ϕ ∈ M(r)` at levels `d`: `f(d₁ + ⋯ + d_{i-1} + a) = ϕ(a, i)`.
See more: Schwede, Symmetric spectra, Exercise E.I.64(ii) and (E.I.66).
Catalogue: ht-con-pairing-of-naive-homotopy-groups-parametrized-by-an-injectio. -/
def InjectionOperad.Extends {r : ℕ} (ϕ : InjectionOperad r) (d : Fin r → ℕ)
    (f : InjectionMonoid) : Prop :=
  ∀ i (a : Fin (d i)), f.1 (finSigmaFinEquiv ⟨i, a⟩) = ϕ (a, i)

/-- The discrete injection operad: `relabel e ϕ (a, j) = ϕ(a, e⁻¹ j)`, `1(a, 1) = a`,
`γ(ϕ; f) = ϕ ∘ Σfᵢ`.
See more: Schwede, Symmetric spectra, Exercise E.I.68, unnumbered introductory paragraphs.
Catalogue: ht-con-injection-operad. -/
def Operad.Data.injection : Operad.Data.{0} where
  ops := InjectionOperad
  top _ := ⊥
  uniqueZero := inferInstanceAs (Unique (ℕ × Fin 0 ↪ ℕ))
  one := (Equiv.prodUnique ℕ (Fin 1)).toEmbedding
  relabel e ϕ := Function.Embedding.trans (Equiv.prodCongrRight fun _ ↦ e.symm).toEmbedding ϕ
  comp js ϕ d := Function.Embedding.trans ⟨fun p ↦ ((d (finSigmaFinEquiv.symm p.2).1)
      (p.1, (finSigmaFinEquiv.symm p.2).2), (finSigmaFinEquiv.symm p.2).1),
    (show Function.Injective fun q : ℕ × (Σ i, Fin (js i)) ↦ ((d q.2.1) (q.1, q.2.2), q.2.1) by
      rintro ⟨a, i, x⟩ ⟨b, j, y⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((d i).injective h₁)
      rfl).comp (Function.injective_id.prodMap finSigmaFinEquiv.symm.injective)⟩ ϕ
  continuous_relabel _ := continuous_bot
  continuous_comp _ := by
    let _ (n : ℕ) : TopologicalSpace (InjectionOperad n) := ⊥
    have (n : ℕ) : DiscreteTopology (InjectionOperad n) := ⟨rfl⟩
    exact continuous_of_discreteTopology

namespace InjectionMonoid
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (ρ : Representation ℤ InjectionMonoid V) (σ : Representation ℤ InjectionMonoid W)

/-- Relations `ϕ ∘ (h₁ + h₂) ⊗ v ⊗ w = ϕ ⊗ h₁v ⊗ h₂w` of `ℤM(2) ⊗_{M×M} (V ⊗ W)` in `M(2) →₀ V ⊗ W`.
See more: Schwede, Symmetric spectra, Exercise E.I.70, unnumbered introductory paragraph and part (i).
Catalogue: ht-con-box-product-of-m-modules. -/
def boxRelations : Submodule ℤ (InjectionOperad 2 →₀ V ⊗[ℤ] W) :=
  Submodule.span ℤ {t | ∃ (ϕ : InjectionOperad 2) (h₁ h₂ : InjectionMonoid) (v : V) (w : W),
    t = .single ((InjectionOperad.blockMap ![h₁, h₂]).trans ϕ) (v ⊗ₜ w) -
      .single ϕ (ρ h₁ v ⊗ₜ σ h₂ w)}

/-- The box product `V ⊠ W = ℤM(2) ⊗_{M×M} (V ⊗ W)` of `M`-modules.
See more: Schwede, Symmetric spectra, Exercise E.I.70, unnumbered introductory paragraph and part (i).
Catalogue: ht-con-box-product-of-m-modules. -/
abbrev BoxProduct : Type _ := (InjectionOperad 2 →₀ V ⊗[ℤ] W) ⧸ boxRelations ρ σ

/-- The `M`-action on `V ⊠ W`, `f · [ϕ ⊗ x] = [f ∘ ϕ ⊗ x]`.
See more: Schwede, Symmetric spectra, Exercise E.I.70, unnumbered introductory paragraph and part (i).
Catalogue: ht-con-box-product-of-m-modules. -/
def BoxProduct.rep : Representation ℤ InjectionMonoid (BoxProduct ρ σ) where
  toFun f := (boxRelations ρ σ).mapQ (boxRelations ρ σ)
    (Finsupp.lmapDomain _ ℤ fun ϕ ↦ Function.Embedding.trans ϕ f.toEmbedding)
    (Submodule.span_le.2 fun t ⟨ϕ, h₁, h₂, v, w, ht⟩ ↦ Submodule.mem_comap.2 (Submodule.subset_span
      ⟨Function.Embedding.trans ϕ f.toEmbedding, h₁, h₂, v, w, by
        subst ht
        simp only [map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl⟩))
  map_one' := Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ϕ t ↦ by
    show (Submodule.Quotient.mk (Finsupp.mapDomain (Function.Embedding.trans · (toEmbedding 1))
      (Finsupp.single ϕ t)) : BoxProduct ρ σ) = Submodule.Quotient.mk (Finsupp.single ϕ t)
    rw [Finsupp.mapDomain_single]; rfl)
  map_mul' f g := Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ϕ t ↦ by
    show (Submodule.Quotient.mk (Finsupp.mapDomain (Function.Embedding.trans · (f * g).toEmbedding)
      (Finsupp.single ϕ t)) : BoxProduct ρ σ) = Submodule.Quotient.mk (Finsupp.mapDomain
        (Function.Embedding.trans · f.toEmbedding) (Finsupp.mapDomain
          (Function.Embedding.trans · g.toEmbedding) (Finsupp.single ϕ t)))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]; rfl)
end InjectionMonoid

/-- `∧ : Hom(A, X) ∧ Hom(B, Y) → Hom(A ∧ B, X ∧ Y)`, adjoint to `ev ∧ ev` after the middle swap.
See more: Schwede, Symmetric spectra, §5.3, unnumbered (eq. (5.21)).
Catalogue: ht-con-bifunctoriality-of-the-smash-product-with-mapping-spaces-and. -/
def CategoryTheory.MonoidalClosed.ihomTensor {D : Type*} [Category D] [MonoidalCategory D]
    [BraidedCategory D] [MonoidalClosed D] (A B X Y : D) :
    (ihom A).obj X ⊗ (ihom B).obj Y ⟶ (ihom (A ⊗ B)).obj (X ⊗ Y) :=
  curry (tensorμ A B _ _ ≫ ((ihom.ev A).app X ⊗ₘ (ihom.ev B).app Y))

namespace ComplementaryLemmas

open Multimorphism

section Product

variable {r : ℕ} (X : Fin r → SymmetricSpectrum.{u})

/-- The product `x₁ ⋯ xᵣ` of homotopy classes `xᵢ ∈ π_{dᵢ}(Xⁱ_{nᵢ})`: the class of
`i ∘ (x₁ ∧ ⋯ ∧ xᵣ)` in `π_{d₁ + ⋯ + dᵣ}(X¹ ∧ ⋯ ∧ Xʳ)_{n₁ + ⋯ + nᵣ}`, where `i` is the universal
multimorphism. The sign that (E.I.65) leaves open is not part of it; see `multiPairing`.
See more: Schwede, Symmetric spectra, Exercise E.I.64, unnumbered introductory paragraph and (E.I.65).
Catalogue: ht-con-product-of-unstable-homotopy-classes-of-symmetric-spectra. -/
def unstableProduct (d n : Fin r → ℕ)
    (x : ∀ i, HomotopyGroup (Fin (d i)) ((X i).X (n i)) ((X i).base (n i))) :
    HomotopyGroup (Fin (∑ i, d i)) ((smash X).X (∑ i, n i)) ((smash X).base (∑ i, n i)) :=
  Quotient.finLiftOn x (fun p ↦ ⟦((universal X).mulRep (k := fun i ↦ d i - n i)
    fun i ↦ ⟨n i, d i, (sub_add_cancel _ _).symm, p i⟩).loop⟧) fun p q h ↦ Quotient.sound <| by
      obtain ⟨l, hl, e⟩ := (universal X).mulRep_homotopic
        (fun i ↦ (sub_add_cancel (d i : ℤ) (n i)).symm) h
      obtain rfl := eq_of_heq (LoopRep.mk.inj e).2.2
      exact hl

/-- The pairing `ϕ_* : π̂_{k₁}X¹ × ⋯ × π̂_{kᵣ}Xʳ → π̂_{k₁ + ⋯ + kᵣ}(X¹ ∧ ⋯ ∧ Xʳ)` for an injection
`ϕ ∈ M(r)`: `ϕ_*([x₁], …, [xᵣ]) = (−1)^{∑_{i < j} dᵢkⱼ} f · [x₁ ⋯ xᵣ]` for classes `xᵢ` at the
levels `dᵢ` and each `f ∈ M` that is admissible for `ϕ` at `d`. For `r = 2` this is (E.I.66), for
`r = 1` the action of `M`.
See more: Schwede, Symmetric spectra, Exercise E.I.64(ii), (E.I.66) and Exercise E.I.69(i).
Catalogue: ht-con-n-ary-pairing-of-naive-homotopy-groups-for-an-injection-oper,
ht-con-pairing-of-naive-homotopy-groups-parametrized-by-an-injectio. -/
def multiPairing (ϕ : InjectionOperad r) (k : Fin r → ℤ) :
    MultilinearMap ℤ (fun i ↦ (X i).naiveHomotopyGroup (k i))
      ((smash X).naiveHomotopyGroup (∑ i, k i)) :=
  (universal X).pairing ϕ k

end Product

section Ring

variable (R : SymmetricRingSpectrum.{u})

/-- The iterated multiplication `μ⁽ʳ⁾ : R ∧ ⋯ ∧ R → R` of a symmetric ring spectrum, for `r = 0` the
unit map.
See more: Schwede, Symmetric spectra, Exercise E.I.69(iii)-(iv).
Catalogue: ht-con-algebra-structure-over-the-injection-operad-on-the-naive-hom. -/
def iteratedMul (r : ℕ) :
    smash (fun _ : Fin r ↦ SymmetricRingSpectrum.forgetToSpectrum.obj R) ⟶
      SymmetricRingSpectrum.forgetToSpectrum.obj R :=
  (iterMulMultimorphism R r).desc

/-- The operations `ϕ_* : π̂_{k₁}R × ⋯ × π̂_{kᵣ}R → π̂_{k₁ + ⋯ + kᵣ}R` for `ϕ ∈ M(r)`, the pairing
followed by `μ⁽ʳ⁾`. They make `π̂_*R` a graded algebra over the injection operad; the operation for
`r = 0` is the unit `1 ∈ π̂₀R`.
See more: Schwede, Symmetric spectra, Exercise E.I.69(iii)-(iv).
Catalogue: ht-con-algebra-structure-over-the-injection-operad-on-the-naive-hom. -/
def ringPairing {r : ℕ} (ϕ : InjectionOperad r) (k : Fin r → ℤ) :
    MultilinearMap ℤ
      (fun i ↦ (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i))
      ((SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (∑ i, k i)) :=
  (naiveMap (iteratedMul R r) _).toIntLinearMap.compMultilinearMap (multiPairing _ ϕ k)

end Ring

section Box

variable (X : Fin 2 → SymmetricSpectrum.{u}) (k : Fin 2 → ℤ)

/-- The pairing `ϕ_* : π̂_kX ⊗ π̂_lY → π̂_{k + l}(X ∧ Y)` of two factors, (E.I.66).
See more: Schwede, Symmetric spectra, Exercise E.I.64(ii) and (E.I.66).
Catalogue: ht-con-pairing-of-naive-homotopy-groups-parametrized-by-an-injectio. -/
def phiPairing (ϕ : InjectionOperad 2) :
    (X 0).naiveHomotopyGroup (k 0) ⊗[ℤ] (X 1).naiveHomotopyGroup (k 1) →ₗ[ℤ]
      (smash X).naiveHomotopyGroup (∑ i, k i) :=
  have h₀ (x x' y) : Function.update (Fin.cons x (Fin.cons y finZeroElim) :
      ∀ i, (X i).naiveHomotopyGroup (k i)) 0 x' = Fin.cons x' (Fin.cons y finZeroElim) :=
    Fin.update_cons_zero ..
  have h₁ (x y y') : Function.update (Fin.cons x (Fin.cons y finZeroElim) :
      ∀ i, (X i).naiveHomotopyGroup (k i)) 1 y' = Fin.cons x (Fin.cons y' finZeroElim) :=
    funext fun i ↦ by fin_cases i <;> rfl
  TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun x y ↦ multiPairing X ϕ k (Fin.cons x (Fin.cons y finZeroElim)))
    (fun x x' y ↦ by
      rw [← h₀ 0, MultilinearMap.map_update_add, h₀, h₀])
    (fun a x y ↦ by
      rw [← h₀ 0, MultilinearMap.map_update_smul, h₀])
    (fun x y y' ↦ by
      rw [← h₁ _ 0, MultilinearMap.map_update_add, h₁, h₁])
    fun a x y ↦ by
      rw [← h₁ _ 0, MultilinearMap.map_update_smul, h₁])

/-- The map `(π̂_kX) ⊠ (π̂_lY) → π̂_{k + l}(X ∧ Y)` of `M`-modules, `[ϕ ⊗ x ⊗ y] ↦ ϕ_*(x, y)`.
See more: Schwede, Symmetric spectra, Exercise E.I.70(ii).
Catalogue: ht-con-comparison-map-from-the-box-product-of-naive-homotopy-groups. -/
def boxComparison :
    InjectionMonoid.BoxProduct (injectionRep (X 0) (k 0)) (injectionRep (X 1) (k 1)) →ₗ[ℤ]
      (smash X).naiveHomotopyGroup (∑ i, k i) :=
  (InjectionMonoid.boxRelations (injectionRep (X 0) (k 0)) (injectionRep (X 1) (k 1))).liftQ
    (Finsupp.lsum ℤ fun ϕ ↦ phiPairing X k ϕ) (Submodule.span_le.2 (by
      rintro _ ⟨ϕ, h₁, h₂, v, w, rfl⟩
      have h := (universal X).pairing_injectionRep ϕ ![h₁, h₂]
        ((InjectionOperad.blockMap ![h₁, h₂]).trans ϕ) (fun _ _ ↦ rfl) (k := k)
        (Fin.cons v (Fin.cons w finZeroElim))
      have e : (fun i ↦ injectionRep (X i) (k i) (![h₁, h₂] i)
          ((Fin.cons v (Fin.cons w finZeroElim) : ∀ i, (X i).naiveHomotopyGroup (k i)) i)) =
          Fin.cons (injectionRep (X 0) (k 0) h₁ v)
            (Fin.cons (injectionRep (X 1) (k 1) h₂ w) finZeroElim) :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [e] at h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lsum_single]
      exact sub_eq_zero.2 h.symm))

end Box

end ComplementaryLemmas
