/-
The antipode of a topological Hopf algebra reverses products.
-/
import Canon.Lemmas.Hadic.Antipode

/-!
# The antipode reverses products

Let `A` be a topological Hopf algebra over `k⟦X⟧`, with coproduct `Δ`, counit `ε` and antipode
`S`, the tensor products being completed.  The linear maps from `A` to itself form an algebra for
the convolution product, and `S` is the inverse of the identity in it.

## Main results

* `Checks.HadicHopf.convolution_assoc`: the convolution product is associative.
* `Checks.HadicHopf.antipode_mul`: `S(x y) = S(y) S(x)`.
-/

open PowerSeries Hadic
open scoped TensorProduct

namespace Checks.HadicHopf

variable {k : Type*} [CommRing k]

section General

variable {A B C T : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] [Ring C]
  [Algebra k⟦X⟧ C] [Ring T] [Algebra k⟦X⟧ T]

/-- The linear map `b ↦ b ⊗̂ c` from `B` to `B ⊗̂ C`. -/
noncomputable def tmulRight (c : C) : B →ₗ[k⟦X⟧] completedTensor k B C :=
  (toCompletion k (B ⊗[k⟦X⟧] C)).toLinearMap ∘ₗ (TensorProduct.mk k⟦X⟧ B C).flip c

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The linear map `B ⊗̂ C → A` that sends `b ⊗̂ c` to `f(b) g(c)`. -/
noncomputable def mulMapOn (f : B →ₗ[k⟦X⟧] A) (g : C →ₗ[k⟦X⟧] A) :
    completedTensor k B C →ₗ[k⟦X⟧] A :=
  completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f g)

theorem mulMapOn_tmul (f : B →ₗ[k⟦X⟧] A) (g : C →ₗ[k⟦X⟧] A) (b : B) (c : C) :
    mulMapOn f g (tmul k b c) = f b * g c :=
  completionLinearLift_toCompletion k _ _

theorem mulMapOn_comul_left (m : T →ₗ[k⟦X⟧] A) (h : A →ₗ[k⟦X⟧] A) (Δ : A →ₐ[k⟦X⟧] T)
    (y : completedTensor k A A) :
    mulMapOn m h (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) y) =
      mulMap k (m ∘ₗ Δ.toLinearMap) h y := by
  have e : mulMapOn m h ∘ₗ (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap =
      mulMap k (m ∘ₗ Δ.toLinearMap) h :=
    completedTensor_linearMap_ext k fun a b =>
      (mulMapOn_tmul m h (Δ a) b).trans (mulMap_tmul (m ∘ₗ Δ.toLinearMap) h a b).symm
  exact LinearMap.congr_fun e y

theorem mulMapOn_comul_right (f : A →ₗ[k⟦X⟧] A) (m : T →ₗ[k⟦X⟧] A) (Δ : A →ₐ[k⟦X⟧] T)
    (y : completedTensor k A A) :
    mulMapOn f m (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ y) =
      mulMap k f (m ∘ₗ Δ.toLinearMap) y := by
  have e : mulMapOn f m ∘ₗ (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).toLinearMap =
      mulMap k f (m ∘ₗ Δ.toLinearMap) :=
    completedTensor_linearMap_ext k fun a b =>
      (mulMapOn_tmul f m a (Δ b)).trans (mulMap_tmul f (m ∘ₗ Δ.toLinearMap) a b).symm
  exact LinearMap.congr_fun e y

/-- A product of three factors does not depend on the bracketing. -/
theorem mulMapOn_assoc {T' : Type*} [Ring T'] [Algebra k⟦X⟧ T']
    (α : completedTensor k T A →ₐ[k⟦X⟧] completedTensor k A T') {t : A → A → T} {t' : A → A → T'}
    (hT : ∀ φ ψ : T →ₗ[k⟦X⟧] A, (∀ a b, φ (t a b) = ψ (t a b)) → φ = ψ)
    (hα : ∀ a b c, α (tmul k (t a b) c) = tmul k a (t' b c)) {f g h : A →ₗ[k⟦X⟧] A}
    {m : T →ₗ[k⟦X⟧] A} {m' : T' →ₗ[k⟦X⟧] A} (hm : ∀ a b, m (t a b) = f a * g b)
    (hm' : ∀ b c, m' (t' b c) = g b * h c) (w : completedTensor k T A) :
    mulMapOn f m' (α w) = mulMapOn m h w := by
  have e : mulMapOn f m' ∘ₗ α.toLinearMap = mulMapOn m h := by
    refine completedTensor_linearMap_ext k fun z c => ?_
    have e1 : (mulMapOn f m' ∘ₗ α.toLinearMap) ∘ₗ tmulRight c =
        LinearMap.mulRight k⟦X⟧ (h c) ∘ₗ m := by
      refine hT _ _ fun a b => ?_
      have h1 : mulMapOn f m' (α (tmul k (t a b) c)) = m (t a b) * h c := by
        rw [hα, mulMapOn_tmul, hm', hm, mul_assoc]
      exact h1
    exact (LinearMap.congr_fun e1 z).trans (mulMapOn_tmul m h z c).symm
  exact LinearMap.congr_fun e w

end General

section Convolution

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The convolution product `x ↦ ∑ f(x₁) g(x₂)` of two linear maps. -/
noncomputable def convolution (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (f g : A →ₗ[k⟦X⟧] A) :
    A →ₗ[k⟦X⟧] A :=
  mulMap k f g ∘ₗ Δ.toLinearMap

theorem convolution_apply (f g : A →ₗ[k⟦X⟧] A) (x : A) :
    convolution Δ f g x = mulMap k f g (Δ x) :=
  rfl

/-- Convolution is associative when the coproduct is coassociative. -/
theorem convolution_assoc (hΔ : IsCoassociative k A Δ) (f g h : A →ₗ[k⟦X⟧] A) :
    convolution Δ (convolution Δ f g) h = convolution Δ f (convolution Δ g h) := by
  refine LinearMap.ext fun x => ?_
  have h1 := mulMapOn_comul_left (mulMap k f g) h Δ (Δ x)
  have h2 := mulMapOn_comul_right f (mulMap k g h) Δ (Δ x)
  have h3 := mulMapOn_assoc (completedTensorAssoc k A) (t := tmul k) (t' := tmul k)
    (fun _ _ => completedTensor_linearMap_ext k) (completedTensorAssoc_tmul k A)
    (mulMap_tmul f g) (mulMap_tmul g h) (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ x))
  exact h1.symm.trans (h3.symm.trans
    ((congrArg (mulMapOn f (mulMap k g h)) (IsCoassociative.apply k hΔ x)).trans h2))

end Convolution

section Antipode

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The unit of the convolution product, `x ↦ ε(x) 1`. -/
noncomputable def unitCounit (ε : A →ₐ[k⟦X⟧] k⟦X⟧) : A →ₗ[k⟦X⟧] A :=
  Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
theorem unitCounit_apply (x : A) : unitCounit ε x = algebraMap k⟦X⟧ A (ε x) :=
  rfl

theorem convolution_unitCounit (h : IsBialgebra k Δ ε) (f : A →ₗ[k⟦X⟧] A) :
    convolution Δ f (unitCounit ε) = f := by
  have e : mulMap k f (unitCounit ε) = f ∘ₗ mulMap k LinearMap.id (unitCounit ε) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, mulMap_tmul, mulMap_tmul, unitCounit_apply, LinearMap.id_apply,
        ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
  exact LinearMap.ext fun x => (LinearMap.congr_fun e (Δ x)).trans
    (congrArg f (h.mulMap_comul_counit x))

theorem unitCounit_convolution (h : IsBialgebra k Δ ε) (f : A →ₗ[k⟦X⟧] A) :
    convolution Δ (unitCounit ε) f = f := by
  have e : mulMap k (unitCounit ε) f = f ∘ₗ mulMap k (unitCounit ε) LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, mulMap_tmul, mulMap_tmul, unitCounit_apply, LinearMap.id_apply,
        ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  exact LinearMap.ext fun x => (LinearMap.congr_fun e (Δ x)).trans
    (congrArg f (h.mulMap_counit_comul x))

/-- A linear map `f` with `f ∗ id = g` is `g ∗ S`. -/
theorem eq_convolution_antipode (h : IsAntipode k Δ ε S) {f g : A →ₗ[k⟦X⟧] A}
    (hf : convolution Δ f LinearMap.id = g) : f = convolution Δ g S := by
  have e : convolution Δ LinearMap.id S = unitCounit ε := LinearMap.ext h.mul_comul_antipode
  rw [← hf, convolution_assoc h.isBialgebra.coassoc, e, convolution_unitCounit h.isBialgebra]

theorem mulMap_mul_inr (f : A →ₗ[k⟦X⟧] A) (w : completedTensor k A A) (d : A) :
    mulMap k f LinearMap.id (w * inr k A A d) = mulMap k f LinearMap.id w * d := by
  have e : mulMap k f LinearMap.id ∘ₗ LinearMap.mulRight k⟦X⟧ (inr k A A d) =
      LinearMap.mulRight k⟦X⟧ d ∘ₗ mulMap k f LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      have h1 : tmul k a b * inr k A A d = tmul k a (b * d) :=
        (tmul_mul_tmul k a 1 b d).trans (congrArg (fun s => tmul k s (b * d)) (mul_one a))
      have h2 : mulMap k f LinearMap.id (tmul k a b * inr k A A d) =
          mulMap k f LinearMap.id (tmul k a b) * d := by
        rw [h1, mulMap_tmul, mulMap_tmul, LinearMap.id_apply, LinearMap.id_apply, mul_assoc]
      exact h2
  exact LinearMap.congr_fun e w

theorem mulMap_mul_inl (f : A →ₗ[k⟦X⟧] A) (w : completedTensor k A A) (c : A) :
    mulMap k f LinearMap.id (w * inl k A A c) =
      mulMap k (f ∘ₗ LinearMap.mulRight k⟦X⟧ c) LinearMap.id w := by
  have e : mulMap k f LinearMap.id ∘ₗ LinearMap.mulRight k⟦X⟧ (inl k A A c) =
      mulMap k (f ∘ₗ LinearMap.mulRight k⟦X⟧ c) LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      have h1 : tmul k a b * inl k A A c = tmul k (a * c) b :=
        (tmul_mul_tmul k a c b 1).trans (congrArg (tmul k (a * c)) (mul_one b))
      have h2 : mulMap k f LinearMap.id (tmul k a b * inl k A A c) =
          mulMap k (f ∘ₗ LinearMap.mulRight k⟦X⟧ c) LinearMap.id (tmul k a b) := by
        rw [h1, mulMap_tmul, mulMap_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply]
      exact h2
  exact LinearMap.congr_fun e w

/-- The antipode law for a product: `∑ S(x₁ y) x₂ = ε(x) S(y)`. -/
theorem mulMap_comul_mul_inl (h : IsAntipode k Δ ε S) (x y : A) :
    mulMap k S LinearMap.id (Δ x * inl k A A y) = ε x • S y := by
  let P : A →ₗ[k⟦X⟧] A :=
    mulMap k S LinearMap.id ∘ₗ LinearMap.mulLeft k⟦X⟧ (Δ x) ∘ₗ (inl k A A).toLinearMap
  have e : mulMap k P LinearMap.id =
      mulMap k S LinearMap.id ∘ₗ LinearMap.mulLeft k⟦X⟧ (Δ x) :=
    completedTensor_linearMap_ext k fun c d => by
      have h1 : Δ x * tmul k c d = Δ x * inl k A A c * inr k A A d :=
        (congrArg (Δ x * ·) (inl_mul_inr k c d).symm).trans (mul_assoc _ _ _).symm
      have h2 : mulMap k P LinearMap.id (tmul k c d) =
          mulMap k S LinearMap.id (Δ x * tmul k c d) := by
        rw [h1, mulMap_mul_inr, mulMap_tmul]
        rfl
      exact h2
  have hP : convolution Δ P LinearMap.id = ε x • unitCounit ε := LinearMap.ext fun z => by
    have h1 : convolution Δ P LinearMap.id z = mulMap k S LinearMap.id (Δ x * Δ z) :=
      LinearMap.congr_fun e (Δ z)
    have h2 : Δ x * Δ z = Δ (x * z) := (map_mul Δ x z).symm
    rw [h1, h2, h.mul_antipode_comul, map_mul, map_mul, LinearMap.smul_apply, unitCounit_apply,
      Algebra.smul_def]
  have h3 : convolution Δ (ε x • unitCounit ε) S = ε x • S := by
    have h4 : mulMap k (ε x • unitCounit ε) S = ε x • mulMap k (unitCounit ε) S :=
      completedTensor_linearMap_ext k fun a b => by
        rw [LinearMap.smul_apply, mulMap_tmul, mulMap_tmul, LinearMap.smul_apply, smul_mul_assoc]
    exact LinearMap.ext fun z => (LinearMap.congr_fun h4 (Δ z)).trans
      (congrArg (ε x • ·) (LinearMap.congr_fun (unitCounit_convolution h.isBialgebra S) z))
  exact LinearMap.congr_fun ((eq_convolution_antipode h hP).trans h3) y

/-- **The antipode reverses products**: `S(x y) = S(y) S(x)`. -/
theorem antipode_mul (h : IsAntipode k Δ ε S) (x y : A) : S (x * y) = S y * S x := by
  have hF : convolution Δ (S ∘ₗ LinearMap.mulRight k⟦X⟧ y) LinearMap.id =
      LinearMap.mulLeft k⟦X⟧ (S y) ∘ₗ unitCounit ε := LinearMap.ext fun z => by
    rw [convolution_apply, ← mulMap_mul_inl, mulMap_comul_mul_inl h, LinearMap.comp_apply,
      unitCounit_apply, LinearMap.mulLeft_apply, ← Algebra.commutes, ← Algebra.smul_def]
  have e : mulMap k (LinearMap.mulLeft k⟦X⟧ (S y) ∘ₗ unitCounit ε) S =
      LinearMap.mulLeft k⟦X⟧ (S y) ∘ₗ mulMap k (unitCounit ε) S :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, mulMap_tmul, mulMap_tmul, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc]
  have h1 := LinearMap.congr_fun (eq_convolution_antipode h hF) x
  have h2 : convolution Δ (LinearMap.mulLeft k⟦X⟧ (S y) ∘ₗ unitCounit ε) S x = S y * S x :=
    (LinearMap.congr_fun e (Δ x)).trans
      (congrArg (S y * ·) (LinearMap.congr_fun (unitCounit_convolution h.isBialgebra S) x))
  exact h1.trans h2

/-- The antipode preserves the unit. -/
theorem antipode_one (h : IsAntipode k Δ ε S) : S 1 = 1 := by
  have h1 : mulMap k S LinearMap.id (Δ 1 * inl k A A 1) = S 1 := by
    rw [mulMap_comul_mul_inl h, map_one, one_smul]
  have h2 : Δ 1 * inl k A A 1 = Δ 1 :=
    (congrArg (Δ 1 * ·) (map_one (inl k A A))).trans (mul_one _)
  rw [← h1, h2, h.mul_antipode_comul, map_one, map_one]

end Antipode

end Checks.HadicHopf
