/-
The second Gelfand–Dickey bracket: it takes functions to functions and has the Jacobi identity.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.ConnectionSpace
import Mathlib.Tactic.LinearCombination

/-!
# The Gelfand–Dickey bracket

The bracket of two functions on a space of connections is `{φ, ψ}(η) = form (∇ u) w`, where `u` and
`w` are gradients of `φ` and `ψ` at the connection `∇ = d/dt + η`. On the space of opers this is the
second Gelfand–Dickey bracket (Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and
Hecke eigensheaves*, 3.7).

* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.IsBracket`: the bracket of two functions.
* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.IsBracket.isRegular`: it is again a function on the
  space of connections.
* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.IsBracket.jacobi`: the Jacobi identity.
-/

namespace ComplementaryLemmas.GelfandDickey.ConnectionSpace

variable {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V] {S : ConnectionSpace k V}
  {φ ψ χ : V → k} {g g' : V → V} {η v : V}

variable (S) in
/-- The function `χ` is the bracket of `φ` and `ψ`: its value at a connection is the pairing of
`∇ u` and `w` for gradients `u` and `w` of `φ` and `ψ`. -/
def IsBracket (φ ψ χ : V → k) : Prop :=
  ∀ η ∈ S.points, ∀ u w, S.IsGradient φ η u → S.IsGradient ψ η w → χ η = S.form (S.nabla η u) w

/-- The pairing `form (∇ u) w` depends polynomially on the connection. -/
theorem form_nabla_mem_polynomialFunctions (u w : V) :
    (fun η => S.form (S.nabla η u) w) ∈ polynomialFunctions S.form := by
  convert add_mem (Subalgebra.algebraMap_mem _ (S.form (S.deriv u) w))
    (apply_mem_polynomialFunctions (B := S.form) ⁅u, w⁆) using 1
  funext η
  rw [nabla_apply, map_add, LinearMap.add_apply, S.form_lie, S.form_symm η]
  rfl

variable (S) in
/-- A common bound for the poles of the brackets and the derivatives of elements with bounded
poles. -/
theorem exists_nabla_mem (R : ℕ) : ∃ K, (∀ x ∈ S.pole R, ∀ y ∈ S.pole R, ⁅x, y⁆ ∈ S.pole K) ∧
    ∀ η ∈ S.pole R, ∀ x ∈ S.pole R, S.nabla η x ∈ S.pole K := by
  obtain ⟨K₁, hK₁⟩ := S.exists_deriv_mem R
  obtain ⟨K₂, hK₂⟩ := S.exists_lie_mem R
  refine ⟨max K₁ K₂, fun x hx y hy => S.pole_mono (le_max_right _ _) (hK₂ x hx y hy),
    fun η hη x hx => add_mem (S.pole_mono (le_max_left _ _) (hK₁ x hx))
      (S.pole_mono (le_max_right _ _) (hK₂ η hη x hx))⟩

/-- On the connections with bounded poles the bracket of two functions is the pairing of polynomial
fields, hence a polynomial. -/
theorem IsGradientField.exists_polynomial (hg : S.IsGradientField φ g)
    (hg' : S.IsGradientField ψ g') (M : ℕ) : ∃ f ∈ polynomialFunctions S.form,
      ∀ η ∈ S.points, η ∈ S.pole M → S.form (S.nabla η (g η)) (g' η) = f η := by
  obtain ⟨R₁, h₁⟩ := hg.exists_bound M
  obtain ⟨R₂, h₂⟩ := hg'.exists_bound M
  obtain ⟨R, hR, hR₁, hR₂⟩ : ∃ R, M ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max M (max R₁ R₂), by omega, by omega, by omega⟩
  obtain ⟨K, -, hK⟩ := S.exists_nabla_mem R
  obtain ⟨G, hG, -, -, -, h₁⟩ := h₁ R hR₁ K
  obtain ⟨G', hG', -, -, -, h₂⟩ := h₂ R hR₂ K
  refine ⟨_, pairing_mem_polynomialFunctions (C := fun η => S.form ∘ₗ S.nabla η)
    form_nabla_mem_polynomialFunctions hG hG', fun η hη hM => ?_⟩
  obtain ⟨-, hgR, h₁⟩ := h₁ η hη hM
  obtain ⟨hGR', -, h₂⟩ := h₂ η hη hM
  have hηR := S.pole_mono hR hM
  rw [LinearMap.comp_apply, S.form_nabla η (G η), h₁ _ (hK η hηR _ hGR'), ← form_nabla,
    S.form_symm, S.form_symm _ (G' η), h₂ _ (hK η hηR _ hgR)]

/-- **The derivative of the bracket** along a tangent vector, in terms of the gradients and the
second derivatives `U` and `U'` of the two functions. -/
theorem IsGradientField.hasLinearTerm [Infinite k] (hg : S.IsGradientField φ g)
    (hg' : S.IsGradientField ψ g') (hη : η ∈ S.points) {U U' : V → V}
    (hU : ∀ w ∈ S.b, ∀ y, HasLinearTerm (fun s : k => S.form (g (η + s • w)) y) (S.form (U w) y))
    (hU' : ∀ w ∈ S.b, ∀ y,
      HasLinearTerm (fun s : k => S.form (g' (η + s • w)) y) (S.form (U' w) y))
    (hv : v ∈ S.b) :
    HasLinearTerm (fun s : k => S.form (S.nabla (η + s • v) (g (η + s • v))) (g' (η + s • v)))
      (S.form ⁅g η, g' η⁆ v - S.form (U v) (S.nabla η (g' η)) +
        S.form (U' v) (S.nabla η (g η))) := by
  obtain ⟨M, hM, hvM⟩ : ∃ M, η ∈ S.pole M ∧ v ∈ S.pole M := by
    obtain ⟨M₁, h₁⟩ := S.exists_mem_pole η
    obtain ⟨M₂, h₂⟩ := S.exists_mem_pole v
    exact ⟨max M₁ M₂, S.pole_mono (le_max_left _ _) h₁, S.pole_mono (le_max_right _ _) h₂⟩
  obtain ⟨R₁, h₁⟩ := hg.exists_bound M
  obtain ⟨R₂, h₂⟩ := hg'.exists_bound M
  obtain ⟨R, hR, hR₁, hR₂⟩ : ∃ R, M ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max M (max R₁ R₂), by omega, by omega, by omega⟩
  obtain ⟨K, hK', hK⟩ := S.exists_nabla_mem R
  obtain ⟨G, -, H, hGH, -, h₁⟩ := h₁ R hR₁ K
  obtain ⟨G', -, H', hGH', -, h₂⟩ := h₂ R hR₂ K
  have hs (s : k) : η + s • v ∈ S.points := add_smul_mem hη hv s
  have hsM (s : k) : η + s • v ∈ S.pole M := add_mem hM ((S.pole M).smul_mem s hvM)
  have hηR := S.pole_mono hR hM
  have hvR := S.pole_mono hR hvM
  have hH : H η v ∈ S.pole R := (hGH η v).mem fun s => (h₁ _ (hs s) (hsM s)).1
  have hH' : H' η v ∈ S.pole R := (hGH' η v).mem fun s => (h₂ _ (hs s) (hsM s)).1
  have hUH {y : V} (hy : y ∈ S.pole K) : S.form (H η v) y = S.form (U v) y :=
    ((hGH η v).map (S.form.flip y)).unique ((hU v hv y).congr (fun s =>
      (h₁ _ (hs s) (hsM s)).2.2 y hy) rfl)
  have hUH' {y : V} (hy : y ∈ S.pole K) : S.form (H' η v) y = S.form (U' v) y :=
    ((hGH' η v).map (S.form.flip y)).unique ((hU' v hv y).congr (fun s =>
      (h₂ _ (hs s) (hsM s)).2.2 y hy) rfl)
  have e (s : k) : S.form (S.nabla (η + s • v) (g (η + s • v))) (g' (η + s • v)) =
      S.form (S.nabla η (G (η + s • v))) (G' (η + s • v)) +
        s • S.form ⁅v, G (η + s • v)⁆ (G' (η + s • v)) := by
    obtain ⟨-, hgR, h₁⟩ := h₁ _ (hs s) (hsM s)
    obtain ⟨hGR', -, h₂⟩ := h₂ _ (hs s) (hsM s)
    have hsR := S.pole_mono hR (hsM s)
    rw [S.form_symm, ← h₂ _ (hK _ hsR _ hgR), S.form_symm, form_nabla, ← h₁ _ (hK _ hsR _ hGR'),
      ← form_nabla, nabla_add_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  refine (((hGH η v).bilin (S.form ∘ₗ S.nabla η) (hGH' η v)).add
    ((hGH η v).bilin (S.form ∘ₗ LieAlgebra.ad k V v) (hGH' η v)).id_smul).congr e ?_
  obtain ⟨hGR, hgR, h₁⟩ := h₁ η hη hM
  obtain ⟨hGR', hgR', h₂⟩ := h₂ η hη hM
  have hA : S.form (S.nabla η (H η v)) (G' η) = -S.form (U v) (S.nabla η (g' η)) := by
    rw [S.form_symm, h₂ _ (hK η hηR _ hH), S.form_symm, form_nabla, hUH (hK η hηR _ hgR')]
  have hB : S.form (S.nabla η (G η)) (H' η v) = S.form (U' v) (S.nabla η (g η)) := by
    rw [form_nabla, h₁ _ (hK η hηR _ hH'), ← form_nabla, S.form_symm, hUH' (hK η hηR _ hgR)]
  have hC : S.form ⁅v, G η⁆ (G' η) = S.form ⁅g η, g' η⁆ v := by
    rw [S.form_symm, h₂ _ (hK' v hvR _ hGR), ← S.form_lie, S.form_symm,
      h₁ _ (hK' _ hgR' v hvR), S.form_lie]
  simp only [zero_smul, add_zero, LinearMap.comp_apply, LieAlgebra.ad_apply, hA, hB, hC]
  ring

/-- The gradients are orthogonal to the infinitesimal gauge transformations; this is the derivative
of that condition. -/
theorem IsGradientField.form_nabla_gauge [Infinite k] (hg : S.IsGradientField φ g)
    (hη : η ∈ S.points) {U : V → V}
    (hU : ∀ w ∈ S.b, ∀ y, HasLinearTerm (fun s : k => S.form (g (η + s • w)) y) (S.form (U w) y))
    (hv : v ∈ S.b) {x : V} (hx : x ∈ S.n) :
    S.form (U v) (S.nabla η x) = -S.form (g η) ⁅v, x⁆ := by
  have h := ((hU v hv (S.nabla η x)).add (hU v hv ⁅v, x⁆).id_smul).unique
    ((HasLinearTerm.const 0).congr (fun s => ?_) rfl)
  · simpa only [zero_smul, add_zero] using eq_neg_of_add_eq_zero_left h
  · have h' := (S.mem_b _).1 (hg.isGradient (add_smul_mem hη hv s)).nabla_mem x hx
    rw [S.form_symm, form_nabla, neg_eq_zero, nabla_add_smul, map_add, map_smul] at h'
    exact h'

/-- **The gradient of the bracket** of two functions. -/
theorem IsGradientField.isGradient_bracket [Infinite k] (hg : S.IsGradientField φ g)
    (hg' : S.IsGradientField ψ g') (hχ : S.IsBracket φ ψ χ) (hη : η ∈ S.points) {U U' : V → V}
    (hU : ∀ w ∈ S.b, ∀ y, HasLinearTerm (fun s : k => S.form (g (η + s • w)) y) (S.form (U w) y))
    (hUs : ∀ v ∈ S.b, ∀ w ∈ S.b, S.form (U w) v = S.form (U v) w)
    (hU' : ∀ w ∈ S.b, ∀ y,
      HasLinearTerm (fun s : k => S.form (g' (η + s • w)) y) (S.form (U' w) y))
    (hUs' : ∀ v ∈ S.b, ∀ w ∈ S.b, S.form (U' w) v = S.form (U' v) w) :
    S.IsGradient χ η (⁅g η, g' η⁆ - U (S.nabla η (g' η)) + U' (S.nabla η (g η))) := by
  have hb := (hg.isGradient hη).nabla_mem
  have hb' := (hg'.isGradient hη).nabla_mem
  constructor
  · rw [S.mem_b]
    intro x hx
    have hx' : S.nabla η x ∈ S.b := S.deriv_add_lie_mem hη hx
    rw [S.form_symm, form_nabla, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      hg.form_nabla_gauge hη hU hb' hx, hg'.form_nabla_gauge hη hU' hb hx, ← S.form_lie,
      ← S.form_lie, neg_eq_zero, ← neg_neg (S.form ⁅g η, g' η⁆ _), ← form_nabla, nabla_lie,
      map_add, LinearMap.add_apply, ← lie_skew (g' η), map_neg, LinearMap.neg_apply]
    ring
  · intro v hv
    refine (hg.hasLinearTerm hg' hη hU hU' hv).congr (fun s => ?_) ?_
    · exact hχ _ (add_smul_mem hη hv s) _ _ (hg.isGradient (add_smul_mem hη hv s))
        (hg'.isGradient (add_smul_mem hη hv s))
    · rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hUs v hv _ hb',
        hUs' v hv _ hb]

/-- **The bracket of two functions is a function** on the space of connections. -/
theorem IsBracket.isRegular [Infinite k] (hχ : S.IsBracket φ ψ χ) (hφ : S.IsRegular φ)
    (hψ : S.IsRegular ψ) : S.IsRegular χ := by
  obtain ⟨g, hg⟩ := hφ.exists_isGradientField
  obtain ⟨g', hg'⟩ := hψ.exists_isGradientField
  constructor
  · intro N
    obtain ⟨f, hf, h⟩ := hg.exists_polynomial hg' N
    exact ⟨f, hf, fun η hη hN =>
      (hχ η hη _ _ (hg.isGradient hη) (hg'.isGradient hη)).trans (h η hη hN)⟩
  · intro η hη
    obtain ⟨U, hU, hUs⟩ := hg.exists_hessian hη
    obtain ⟨U', hU', hUs'⟩ := hg'.exists_hessian hη
    exact ⟨_, hg.isGradient_bracket hg' hχ hη hU hUs hU' hUs'⟩

/-- **The Jacobi identity** of the bracket. -/
theorem IsBracket.jacobi [Infinite k] {φ₁ φ₂ φ₃ χ₁ χ₂ χ₃ ω₁ ω₂ ω₃ : V → k}
    (h₁ : S.IsRegular φ₁) (h₂ : S.IsRegular φ₂) (h₃ : S.IsRegular φ₃)
    (hχ₁ : S.IsBracket φ₂ φ₃ χ₁) (hχ₂ : S.IsBracket φ₃ φ₁ χ₂) (hχ₃ : S.IsBracket φ₁ φ₂ χ₃)
    (hω₁ : S.IsBracket φ₁ χ₁ ω₁) (hω₂ : S.IsBracket φ₂ χ₂ ω₂) (hω₃ : S.IsBracket φ₃ χ₃ ω₃)
    (hη : η ∈ S.points) : ω₁ η + ω₂ η + ω₃ η = 0 := by
  obtain ⟨g₁, hg₁⟩ := h₁.exists_isGradientField
  obtain ⟨g₂, hg₂⟩ := h₂.exists_isGradientField
  obtain ⟨g₃, hg₃⟩ := h₃.exists_isGradientField
  obtain ⟨U₁, hU₁, hUs₁⟩ := hg₁.exists_hessian hη
  obtain ⟨U₂, hU₂, hUs₂⟩ := hg₂.exists_hessian hη
  obtain ⟨U₃, hU₃, hUs₃⟩ := hg₃.exists_hessian hη
  have b₁ := (hg₁.isGradient hη).nabla_mem
  have b₂ := (hg₂.isGradient hη).nabla_mem
  have b₃ := (hg₃.isGradient hη).nabla_mem
  rw [hω₁ η hη _ _ (hg₁.isGradient hη) (hg₂.isGradient_bracket hg₃ hχ₁ hη hU₂ hUs₂ hU₃ hUs₃),
    hω₂ η hη _ _ (hg₂.isGradient hη) (hg₃.isGradient_bracket hg₁ hχ₂ hη hU₃ hUs₃ hU₁ hUs₁),
    hω₃ η hη _ _ (hg₃.isGradient hη) (hg₁.isGradient_bracket hg₂ hχ₃ hη hU₁ hUs₁ hU₂ hUs₂)]
  simp only [map_add, map_sub, S.form_symm (S.nabla η _) (U₁ _),
    S.form_symm (S.nabla η _) (U₂ _), S.form_symm (S.nabla η _) (U₃ _)]
  rw [hUs₁ _ b₂ _ b₃, hUs₂ _ b₃ _ b₁, hUs₃ _ b₁ _ b₂]
  have h : S.form (S.nabla η (g₁ η)) ⁅g₂ η, g₃ η⁆ + S.form (S.nabla η (g₂ η)) ⁅g₃ η, g₁ η⁆ +
      S.form (S.nabla η (g₃ η)) ⁅g₁ η, g₂ η⁆ = 0 := by
    rw [form_nabla, nabla_lie, map_add, ← S.form_lie _ (g₃ η), S.form_symm _ (g₁ η),
      S.form_symm _ ⁅g₁ η, g₂ η⁆, S.form_lie (g₁ η)]
    ring
  linear_combination h

end ComplementaryLemmas.GelfandDickey.ConnectionSpace
