import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionOperad
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Commutative
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.OperadLaw
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SmashNone
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SmashOne
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SphereUnit
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.UnitLaw
import Mathlib.CategoryTheory.Monoidal.Closed.Types

namespace InjectionOperad.Sanity

universe u

open CategoryTheory MonoidalCategory ComplementaryLemmas ComplementaryLemmas.Multimorphism
open scoped TensorProduct

noncomputable section

attribute [local instance high] Finsupp.module Submodule.Quotient.module

/-- `ϕ(a, i) = 3a + i`, an element of `M(3)`. -/
def triple : InjectionOperad 3 :=
  ⟨fun p ↦ 3 * p.1 + p.2, fun p q h ↦ by
    simp only at h
    have := p.2.2
    have := q.2.2
    have h₁ : p.1 = q.1 := by omega
    exact Prod.ext h₁ (Fin.ext (by omega))⟩

/-- `relabel e ϕ (a, j) = ϕ(a, e⁻¹ j)`: for the 3-cycle `e = (0 1 2)` and `ϕ(a, i) = 3a + i`,
`relabel e ϕ (0, 0) = ϕ(0, 2) = 2` (`ϕ(a, e j)` would give `1`).
Catalogue: ht-con-injection-operad. -/
theorem relabel_finRotate_triple :
    (show InjectionOperad 3 from Operad.Data.injection.relabel (finRotate 3) triple) (0, 0) = 2 :=
  rfl

/-- `γ(ϕ; f₁, …, fₖ)` sends the `a`-th point of block `i` to `ϕ(fᵢ(a, x), i)`.
Catalogue: ht-con-injection-operad. -/
theorem injection_comp_apply {k : ℕ} (js : Fin k → ℕ) (ϕ : InjectionOperad k)
    (d : ∀ i, InjectionOperad (js i)) (i : Fin k) (x : Fin (js i)) (a : ℕ) :
    (show InjectionOperad (∑ i, js i) from Operad.Data.injection.comp js ϕ d)
      (a, finSigmaFinEquiv ⟨i, x⟩) = ϕ ((d i) (a, x), i) := by
  show ϕ ((d (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)).1)
    (a, (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)).2),
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)).1) = _
  rw [Equiv.symm_apply_apply]

/-- The unit law `γ(1; c) = c`, pointwise.
Catalogue: ht-con-injection-operad. -/
theorem injection_one_comp {j : ℕ} (c : InjectionOperad j) (x : Fin j) (a : ℕ) :
    (show InjectionOperad (∑ _ : Fin 1, j) from Operad.Data.injection.comp (fun _ : Fin 1 ↦ j)
      Operad.Data.injection.one (fun _ ↦ c)) (a, finSigmaFinEquiv ⟨0, x⟩) = c (a, x) :=
  (injection_comp_apply (fun _ : Fin 1 ↦ j) Operad.Data.injection.one (fun _ ↦ c) 0 x a).trans rfl

section Box

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (ρ : Representation ℤ InjectionMonoid V) (σ : Representation ℤ InjectionMonoid W)

/-- The balancing: `[ϕ ∘ (h₁ + h₂) ⊗ v ⊗ w] = [ϕ ⊗ h₁v ⊗ h₂w]` in `V ⊠ W`.
Catalogue: ht-con-box-product-of-m-modules. -/
theorem box_balanced (ϕ : InjectionOperad 2) (h₁ h₂ : InjectionMonoid) (v : V) (w : W) :
    (Submodule.Quotient.mk (Finsupp.single ((InjectionOperad.blockMap ![h₁, h₂]).trans ϕ)
      (v ⊗ₜ w)) : InjectionMonoid.BoxProduct ρ σ) =
      Submodule.Quotient.mk (Finsupp.single ϕ (ρ h₁ v ⊗ₜ σ h₂ w)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨ϕ, h₁, h₂, v, w, rfl⟩)

/-- `M` acts on `V ⊠ W` through `M(2)`: `f · [ϕ ⊗ t] = [f ∘ ϕ ⊗ t]`.
Catalogue: ht-con-box-product-of-m-modules. -/
theorem box_rep_mk (f : InjectionMonoid) (ϕ : InjectionOperad 2) (t : V ⊗[ℤ] W) :
    InjectionMonoid.BoxProduct.rep ρ σ f (Submodule.Quotient.mk (Finsupp.single ϕ t)) =
      Submodule.Quotient.mk (Finsupp.single (ϕ.trans f.toEmbedding) t) := by
  show Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single ϕ t)) = _
  rw [Finsupp.mapDomain_single]

/-- `0 ⊠ W = 0`.
Catalogue: ht-con-box-product-of-m-modules. -/
theorem box_subsingleton [Subsingleton V] : Subsingleton (InjectionMonoid.BoxProduct ρ σ) := by
  have ht : ∀ t : V ⊗[ℤ] W, t = 0 := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul v w => rw [Subsingleton.elim v 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have hf : ∀ x : InjectionOperad 2 →₀ V ⊗[ℤ] W, x = 0 := fun x ↦ by
    ext ϕ; exact ht _
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (InjectionMonoid.boxRelations ρ σ) a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (InjectionMonoid.boxRelations ρ σ) b
  rw [hf a, hf b]

end Box

/-- `ϕ(a, i) = 2a + i`, an element of `M(2)`. -/
def interleave : InjectionOperad 2 :=
  ⟨fun p ↦ 2 * p.1 + p.2, fun p q h ↦ by
    simp only at h
    have := p.2.2
    have := q.2.2
    have h₁ : p.1 = q.1 := by omega
    exact Prod.ext h₁ (Fin.ext (by omega))⟩

/-- `ℤ ⊠ ℤ ≠ 0` for the trivial module `ℤ`: the class of `ϕ ⊗ 1 ⊗ 1` is nonzero (the augmentation
`[ϕ ⊗ a ⊗ b] ↦ ab` kills the relations).
Catalogue: ht-con-box-product-of-m-modules. -/
theorem box_trivial_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single interleave ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) :
      InjectionMonoid.BoxProduct (Representation.trivial ℤ InjectionMonoid ℤ)
        (Representation.trivial ℤ InjectionMonoid ℤ)) ≠ 0 := by
  set L : (InjectionOperad 2 →₀ ℤ ⊗[ℤ] ℤ) →ₗ[ℤ] ℤ :=
    (TensorProduct.lid ℤ ℤ).toLinearMap ∘ₗ Finsupp.lsum ℤ (fun _ ↦ LinearMap.id)
  have hL : ∀ p t, L (Finsupp.single p t) = TensorProduct.lid ℤ ℤ t := fun p t ↦ by
    show TensorProduct.lid ℤ ℤ (Finsupp.lsum ℤ (fun _ ↦ LinearMap.id) (Finsupp.single p t)) = _
    exact congrArg _ (Finsupp.lsum_single ℤ _ p t)
  have hle : InjectionMonoid.boxRelations (Representation.trivial ℤ InjectionMonoid ℤ)
      (Representation.trivial ℤ InjectionMonoid ℤ) ≤ LinearMap.ker L := by
    unfold InjectionMonoid.boxRelations
    rw [Submodule.span_le]
    rintro _ ⟨ϕ, h₁, h₂, a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    erw [hL, hL]
    simp only [TensorProduct.lid_tmul, Int.zsmul_eq_mul, Representation.isTrivial_def,
      LinearMap.id_coe, id_eq, sub_self]
  intro h
  have := congrArg (Submodule.liftQ _ L hle) h
  erw [Submodule.liftQ_apply, hL] at this
  simp only [TensorProduct.lid_tmul, Int.zsmul_eq_mul, mul_one, map_zero, one_ne_zero] at this

/-- Every `ϕ ∈ M(r)` admits an admissible `f ∈ M` at all levels, so `ϕ_*` is defined on all
representatives.
Catalogue: ht-con-pairing-of-naive-homotopy-groups-parametrized-by-an-injectio. -/
theorem exists_extends {r : ℕ} (ϕ : InjectionOperad r) (d : Fin r → ℕ) :
    ∃ f, InjectionOperad.Extends ϕ d f :=
  exists_admissible ϕ d

section Pairings

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {k : Fin r → ℤ}

/-- The product of the classes of loops `pᵢ` is the class of `t ↦ i(p₁(t₁), …, pᵣ(tᵣ))`, where `i`
is the universal multimorphism. -/
theorem exists_unstableProduct_eq (d n : Fin r → ℕ)
    (p : ∀ i, GenLoop (Fin (d i)) ((X i).X (n i)) ((X i).base (n i))) :
    ∃ q : GenLoop (Fin (∑ i, d i)) ((smash X).X (∑ i, n i)) ((smash X).base (∑ i, n i)),
      unstableProduct X d n (fun i ↦ ⟦p i⟧) = ⟦q⟧ ∧ ∀ t, q t =
        (universal X).map n _ rfl fun i ↦ p i fun a ↦ t (finSigmaFinEquiv ⟨i, a⟩) :=
  ⟨((universal X).mulRep (k := fun i ↦ d i - n i) fun i ↦
    ⟨n i, d i, (sub_add_cancel _ _).symm, p i⟩).loop,
    congrFun (congrFun (Quotient.finLiftOn_mk p) _) _, fun _ ↦ rfl⟩

/-- The formula (E.I.66), for `r` factors: `ϕ_*([p₁], …, [pᵣ])` is
`(−1)^{∑_{i < j} dᵢkⱼ} f · [p₁ ⋯ pᵣ]` for each `f` that is admissible for `ϕ` at the levels `dᵢ`. -/
theorem multiPairing_cls (ϕ : InjectionOperad r) (p : ∀ i, LoopRep (X i) (k i))
    {f : InjectionMonoid} (hf : InjectionOperad.Extends ϕ (fun i ↦ (p i).level) f) :
    multiPairing X ϕ k (fun i ↦ (p i).cls) =
      ((∑ i, ∑ j, if i < j then ((p i).level : ℤ) * k j else 0).negOnePow : ℤ) •
        injectionRep _ _ f ((universal X).mulRep p).cls :=
  (universal X).pairing_cls ϕ p f hf

/-- The relation `g · ϕ_*(x₁, …, xᵣ) = (gϕ)_*(x₁, …, xᵣ)` of E.I.64(iii). -/
theorem injectionRep_multiPairing (ϕ : InjectionOperad r) (g : InjectionMonoid)
    (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    injectionRep _ _ g (multiPairing X ϕ k x) =
      multiPairing X (Function.Embedding.trans ϕ g.toEmbedding) k x :=
  (universal X).injectionRep_pairing ϕ g x

/-- The relation `ϕ_*(h₁ · x₁, …, hᵣ · xᵣ) = (ϕ(h₁ + ⋯ + hᵣ))_*(x₁, …, xᵣ)` of E.I.64(iii). -/
theorem multiPairing_injectionRep (ϕ : InjectionOperad r) (h : Fin r → InjectionMonoid)
    (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    multiPairing X ϕ k (fun i ↦ injectionRep (X i) (k i) (h i) (x i)) =
      multiPairing X ((InjectionOperad.blockMap h).trans ϕ) k x :=
  (universal X).pairing_injectionRep ϕ h _ (fun _ _ ↦ rfl) x

/-- For `r = 1` the pairing is the action of the injection monoid, under `∧(A) ≅ A`. -/
theorem naiveMap_multiPairing_one (A : SymmetricSpectrum.{u}) (ϕ : InjectionOperad 1)
    (k : Fin 1 → ℤ) (x : ∀ i, A.naiveHomotopyGroup (k i)) (f : InjectionMonoid)
    (hf : ∀ a, f.1 a = ϕ (a, 0)) :
    naiveMap (smashOneIso A).hom _ (multiPairing (fun _ ↦ A) ϕ k x) =
      degreeCast A (Fin.sum_univ_one k).symm (injectionRep A (k 0) f (x 0)) := by
  rw [← single_pairing ϕ x f hf, ← universal_comp_desc (single A), comp_pairing]
  rfl

variable (R : SymmetricRingSpectrum.{u})

/-- The operation `ϕ_*` of a symmetric ring spectrum is the pairing under its multiplication. -/
theorem ringPairing_apply (ϕ : InjectionOperad r) (k : Fin r → ℤ)
    (x : ∀ i, (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i)) :
    ringPairing R ϕ k x = (iterMulMultimorphism R r).pairing ϕ k x := by
  rw [← universal_comp_desc (iterMulMultimorphism R r), comp_pairing]
  rfl

/-- The operation without inputs is the unit `1 ∈ π̂₀R`. -/
theorem ringPairing_zero (ϕ : InjectionOperad 0) (k : Fin 0 → ℤ)
    (x : ∀ i, (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i)) :
    ringPairing R ϕ k x = degreeCast _ (Fin.sum_univ_zero k).symm (ringOne R) :=
  (ringPairing_apply R ϕ k x).trans (iterMul_zero_pairing R ϕ k x)

/-- The operation without inputs is not zero for the sphere spectrum. -/
theorem ringPairing_sphere_ne_zero (ϕ : InjectionOperad 0) :
    ringPairing SymmetricRingSpectrum.sphereSpectrum ϕ finZeroElim finZeroElim ≠ 0 := by
  rw [ringPairing_zero]
  exact fun h ↦ ringOne_sphere_ne_zero h

variable {R}

/-- The unit law: if all inputs but the `i`-th one are the unit, then `ϕ_*` is the action of the
injection `a ↦ ϕ(a, i)` on that input. -/
theorem ringPairing_of_unit (i : Fin r) (hk : ∀ j, j ≠ i → k j = 0) (ϕ : InjectionOperad r)
    (x : ∀ i, (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i))
    (hx : ∀ j (hj : j ≠ i), degreeCast _ (hk j hj) (x j) = ringOne R) (f : InjectionMonoid)
    (hf : ∀ a, f.1 a = ϕ (a, i)) :
    ringPairing R ϕ k x =
      degreeCast _ (Fintype.sum_eq_single i hk).symm (injectionRep _ (k i) f (x i)) :=
  (ringPairing_apply R ϕ k x).trans (iterMul_pairing_of_unit i hk ϕ x hx f hf)

/-- The naive homotopy groups of a symmetric ring spectrum are an algebra over the injection operad:
`ϕ_*((ψ₁)_*x₁, …, (ψᵣ)_*xᵣ) = γ(ϕ; ψ₁, …, ψᵣ)_*(x₁, …, xᵣ)`. -/
theorem ringPairing_comp {s : Fin r → ℕ} {k : ∀ i, Fin (s i) → ℤ} (ϕ : InjectionOperad r)
    (ψ : ∀ i, InjectionOperad (s i))
    (x : ∀ i j, (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i j)) :
    ringPairing R ϕ _ (fun i ↦ ringPairing R (ψ i) (k i) (x i)) =
      degreeCast _ (sum_row k) (ringPairing R (Operad.Data.injection.comp s ϕ ψ) _
        fun q ↦ x (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) := by
  simp only [ringPairing_apply]
  exact (iterMul_pairing_pairing ϕ ψ _ (fun a i j ↦ injection_comp_apply s ϕ ψ i j a) x).trans
    (congrArg _ (ringPairing_apply ..).symm)

/-- For a commutative symmetric ring spectrum the algebra is symmetric: a permutation `τ` of the
inputs gives the Koszul sign. -/
theorem ringPairing_perm (hR : ∀ a b (x : R.R a) (y : R.R b),
      R.act (a + b) (Equiv.Perm.blockShuffle a b) (R.μ a b (a + b) rfl x y) =
        R.μ b a (a + b) (Nat.add_comm b a) y x) (τ : Equiv.Perm (Fin r)) (ϕ : InjectionOperad r)
    (x : ∀ i, (SymmetricRingSpectrum.forgetToSpectrum.obj R).naiveHomotopyGroup (k i)) :
    ringPairing R (show InjectionOperad r from Operad.Data.injection.relabel τ.symm ϕ)
        (fun j ↦ k (τ j)) (fun j ↦ x (τ j)) =
      (koszulSign k τ : ℤ) • degreeCast _ (Equiv.sum_comp τ k).symm (ringPairing R ϕ k x) := by
  rw [ringPairing_apply, ringPairing_apply]
  exact iterMul_pairing_perm hR τ ϕ _ (fun _ _ ↦ rfl) x

section Box

variable (X : Fin 2 → SymmetricSpectrum.{u}) (k : Fin 2 → ℤ)

/-- The comparison map takes `[ϕ ⊗ x ⊗ y]` to `ϕ_*(x, y)`. -/
theorem boxComparison_mk (ϕ : InjectionOperad 2) (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    boxComparison X k (Submodule.Quotient.mk (Finsupp.single ϕ (x 0 ⊗ₜ x 1))) =
      multiPairing X ϕ k x := by
  refine (Finsupp.lsum_single ℤ (fun ϕ ↦ phiPairing X k ϕ) ϕ (x 0 ⊗ₜ x 1)).trans
    (congrArg (multiPairing X ϕ k) (funext fun i ↦ ?_))
  fin_cases i <;> rfl

/-- The comparison map is a map of `M`-modules. -/
theorem boxComparison_rep (g : InjectionMonoid)
    (z : InjectionMonoid.BoxProduct (injectionRep (X 0) (k 0)) (injectionRep (X 1) (k 1))) :
    boxComparison X k (InjectionMonoid.BoxProduct.rep _ _ g z) =
      injectionRep _ _ g (boxComparison X k z) := by
  refine LinearMap.congr_fun (f := boxComparison X k ∘ₗ InjectionMonoid.BoxProduct.rep _ _ g)
    (g := injectionRep _ _ g ∘ₗ boxComparison X k) (Submodule.linearMap_qext _
      (Finsupp.lhom_ext fun ϕ t ↦ ?_)) z
  induction t using TensorProduct.induction_on with
  | zero => simp only [Finsupp.single_zero, map_zero]
  | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
  | tmul x y =>
    have h := boxComparison_mk X k ϕ (Fin.cons x (Fin.cons y finZeroElim))
    have h' := boxComparison_mk X k (ϕ.trans g.toEmbedding) (Fin.cons x (Fin.cons y finZeroElim))
    exact (congrArg _ (box_rep_mk _ _ g ϕ (x ⊗ₜ y))).trans (h'.trans
      ((injectionRep_multiPairing ϕ g _).symm.trans (congrArg _ h.symm)))

end Box

end Pairings

/-- In `Type`, `Hom(A, X) × Hom(B, Y) → Hom(A × B, X × Y)` is `(f, g) ↦ ((a, b) ↦ (f a, g b))`.
Catalogue: ht-con-bifunctoriality-of-the-smash-product-with-mapping-spaces-and. -/
theorem ihomTensor_types (A B X Y : Type) (f : A ⟶ X) (g : B ⟶ Y) (a : A) (b : B) :
    (show A ⊗ B ⟶ X ⊗ Y from MonoidalClosed.ihomTensor A B X Y
      (show (ihom A).obj X ⊗ (ihom B).obj Y from (f, g))) (show A ⊗ B from (a, b)) =
      (show X ⊗ Y from (f a, g b)) := rfl

/-- `Hom(A, X) ⊗ Hom(B, Y) → Hom(A ⊗ B, X ⊗ Y)` is natural in `X` and `Y`.
Catalogue: ht-con-bifunctoriality-of-the-smash-product-with-mapping-spaces-and. -/
theorem ihomTensor_natural {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    [MonoidalClosed D] (A B : D) {X Y X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    MonoidalClosed.ihomTensor A B X Y ≫ (ihom (A ⊗ B)).map (f ⊗ₘ g) =
      ((ihom A).map f ⊗ₘ (ihom B).map g) ≫ MonoidalClosed.ihomTensor A B X' Y' := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.ihomTensor, MonoidalClosed.ihomTensor, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← Category.assoc, tensorμ_natural_right, Category.assoc,
    Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ihom.ev_naturality,
    ihom.ev_naturality]

end

end InjectionOperad.Sanity
