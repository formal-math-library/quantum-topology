/-
Tests for the coaction of a gluing module over a multiplicative line bundle.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Comodule
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.Lemmas.FiniteGauge.CocycleLineBundle

/-!
# Tests for gluing modules and their coaction

For `CategoryTheory.Groupoid.MultiplicativeLineBundle.GluingModule` and
`CategoryTheory.Groupoid.MultiplicativeLineBundle.GluingModule.coaction`:

* the components of `Δ x`: at an element `q` and an arrow `f` out of the object under `q`, the
  gluing isomorphism carries the component to the value of `x` at `glue q f`; the other
  components are zero; the norm of that value is the product of the norms of the factors of the
  component, the gluing being isometric;
* the two laws of a right comodule over the coalgebra `A` of the sections of `K`, with the
  comultiplication `comulTotal` and the counit `counit`: the coaction is coassociative and
  counital, hence injective;
* the dimension of the space of sections is the number of elements of the gluing module;
* the action: every arrow acts by a bijection of the fibres, so the counting measure is
  preserved, and the unit vectors of the lines of `K` act on the unit vectors of the lines of the
  module;
* the cylinder: for the gluing module of the arrows of the groupoid the coaction is the
  comultiplication of `A`; for the lines of a cocycle `c` its components are
  `c (g, f)⁻¹ x (g ≫ f)`; over the groupoid of a finite group `Γ` acting on itself by conjugation
  the dimension is `|Γ|²`, and `4` for `ℤ/2`;
* what fails: over the Pauli lines on `ℤ/2 × ℤ/2` no element of a gluing module is fixed by all
  the arrows at its object.
-/

namespace ComoduleSanity

open CategoryTheory TensorProduct Groupoid.MultiplicativeLineBundle

universe u v w t

section Pi

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {φ : ι → Type*} {ψ : κ → Type*}
  [∀ i, AddCommGroup (φ i)] [∀ i, Module ℂ (φ i)] [∀ j, AddCommGroup (ψ j)]
  [∀ j, Module ℂ (ψ j)]

/-- The component at `(i, j)` of a tensor of vectors placed at `(i, j)`. -/
theorem proj_map_single_same (i : ι) (j : κ) :
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) ∘ₗ
      TensorProduct.map (LinearMap.single ℂ φ i) (LinearMap.single ℂ ψ j) = LinearMap.id := by
  rw [← TensorProduct.map_comp, LinearMap.proj_comp_single_same,
    LinearMap.proj_comp_single_same, TensorProduct.map_id]

/-- The component at `(i, j)` of a tensor of vectors placed elsewhere is zero. -/
theorem proj_map_single_of_ne {i i' : ι} {j j' : κ} (h : i' ≠ i ∨ j' ≠ j) :
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) ∘ₗ
      TensorProduct.map (LinearMap.single ℂ φ i') (LinearMap.single ℂ ψ j') = 0 := by
  rw [← TensorProduct.map_comp]
  rcases h with h | h
  · rw [LinearMap.proj_comp_single_ne ℂ φ i i' h.symm, TensorProduct.map_zero_left]
  · rw [LinearMap.proj_comp_single_ne ℂ ψ j j' h.symm, TensorProduct.map_zero_right]

/-- An element of the tensor product of two finite products is the sum of its components. -/
theorem eq_sum_map_single [Fintype ι] [Fintype κ] (s : (∀ i, φ i) ⊗[ℂ] (∀ j, ψ j)) :
    s = ∑ i, ∑ j, TensorProduct.map (LinearMap.single ℂ φ i) (LinearMap.single ℂ ψ j)
      (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.proj_apply, LinearMap.coe_single]
    rw [← Finset.sum_comm]
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    rw [Finset.univ_sum_single, Finset.univ_sum_single]
  | add s t hs ht =>
    conv_lhs => rw [hs, ht]
    simp only [map_add, Finset.sum_add_distrib]

/-- An element of the tensor product of two finite products is determined by its components. -/
theorem tensor_pi_ext [Fintype ι] [Fintype κ] {s t : (∀ i, φ i) ⊗[ℂ] (∀ j, ψ j)}
    (h : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) s =
      TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) t) : s = t := by
  rw [eq_sum_map_single s, eq_sum_map_single t]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]

variable {χ : κ → Type*} [∀ j, AddCommGroup (χ j)] [∀ j, Module ℂ (χ j)]

/-- An element of a triple tensor product of finite products is determined by its components. -/
theorem tensor_pi_ext₃ [Fintype ι] [Fintype κ]
    {s t : (∀ i, φ i) ⊗[ℂ] ((∀ j, ψ j) ⊗[ℂ] (∀ j, χ j))}
    (h : ∀ i j k, TensorProduct.map (LinearMap.proj i)
        (TensorProduct.map (LinearMap.proj j) (LinearMap.proj k)) s =
      TensorProduct.map (LinearMap.proj i)
        (TensorProduct.map (LinearMap.proj j) (LinearMap.proj k)) t) : s = t := by
  have key : ∀ s : (∀ i, φ i) ⊗[ℂ] ((∀ j, ψ j) ⊗[ℂ] (∀ j, χ j)),
      s = ∑ i, ∑ j, ∑ k, TensorProduct.map (LinearMap.single ℂ φ i)
        (TensorProduct.map (LinearMap.single ℂ ψ j) (LinearMap.single ℂ χ k))
        (TensorProduct.map (LinearMap.proj i)
          (TensorProduct.map (LinearMap.proj j) (LinearMap.proj k)) s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x r =>
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul y z =>
        simp only [TensorProduct.map_tmul, LinearMap.proj_apply, LinearMap.coe_single]
        simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
        rw [Finset.univ_sum_single, Finset.univ_sum_single, Finset.univ_sum_single]
      | add r r' hr hr' =>
        rw [TensorProduct.tmul_add]
        conv_lhs => rw [hr, hr']
        simp only [map_add, Finset.sum_add_distrib]
    | add s t hs ht =>
      conv_lhs => rw [hs, ht]
      simp only [map_add, Finset.sum_add_distrib]
  rw [key s, key t]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [h i j k]

end Pi

section General

variable {N : Type u} [Groupoid.{v} N] [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] {K : Groupoid.MultiplicativeLineBundle.{u, v, w} N}
  (M : GluingModule.{u, v, w, t} K) [∀ X : N, Fintype (M.Fiber X)]
  [∀ X : N, DecidableEq (M.Fiber X)]

/-- The components of `Δ x` (Freed–Quinn, p. 21): for an element `q` over `X` and an arrow
`f : X ⟶ Y`, the gluing isomorphism carries the component of `Δ x` at `q` and `f` to the value of
`x` at the glued element. -/
theorem mul_proj_coaction {X Y : N} {q : M.Fiber X} {f : X ⟶ Y} {q' : M.Fiber Y}
    (e : M.glue q f = q') (x : M.Sections) :
    M.mul e (TensorProduct.map (LinearMap.proj (⟨X, q⟩ : Σ X : N, M.Fiber X))
      (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y)) (M.coaction x)) = x ⟨Y, q'⟩ := by
  subst e
  rw [GluingModule.coaction, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single (⟨X, Y, q, f⟩ : Σ X Y : N, M.Fiber X × (X ⟶ Y))]
  · rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      proj_map_single_same, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.proj_apply]
  · rintro ⟨X', Y', q₁, f₁⟩ _ hp
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      proj_map_single_of_ne, LinearMap.zero_apply]
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    apply hp
    cases h1
    cases h2
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The components of `Δ x` at an element over `X` and an arrow whose source is not `X`, which
cannot be glued to the element, are zero. -/
theorem proj_coaction_of_ne {X X' Y : N} (q : M.Fiber X) (f : X' ⟶ Y) (h : X ≠ X')
    (x : M.Sections) :
    TensorProduct.map (LinearMap.proj (⟨X, q⟩ : Σ X : N, M.Fiber X))
      (LinearMap.proj (⟨X', Y, f⟩ : Σ X Y : N, X ⟶ Y)) (M.coaction x) = 0 := by
  rw [GluingModule.coaction, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨X₁, Y₁, q₁, f₁⟩ _
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
    proj_map_single_of_ne, LinearMap.zero_apply]
  by_contra! h'
  obtain ⟨h1, h2⟩ := h'
  exact h ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))

/-- The coaction respects the hermitian metrics of the lines: if the component of `Δ x` at `q`
and `f` is `y ⊗ a`, then the norm of the value of `x` at the glued element is `‖y‖ ‖a‖`. -/
theorem norm_eq_of_proj_coaction_eq_tmul {X Y : N} {q : M.Fiber X} {f : X ⟶ Y}
    {q' : M.Fiber Y} (e : M.glue q f = q') (x : M.Sections) (y : M.line q) (a : K.line f)
    (h : TensorProduct.map (LinearMap.proj (⟨X, q⟩ : Σ X : N, M.Fiber X))
      (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y)) (M.coaction x) = y ⊗ₜ a) :
    ‖x ⟨Y, q'⟩‖ = ‖y‖ * ‖a‖ := by
  rw [← mul_proj_coaction M e x, h, M.norm_mul]

/-- The components of the comultiplication of the coalgebra `A` of the sections of `K`: at
composable arrows `g` and `k`, the value at `g ≫ k` carried back by the gluing of `K`. -/
theorem proj_comulTotal {X Y Z : N} (g : X ⟶ Y) (k : Y ⟶ Z) (a : K.Sections) :
    TensorProduct.map (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨Y, Z, k⟩ : Σ X Y : N, X ⟶ Y)) (K.comulTotal a) =
      (K.mul rfl).symm (a ⟨X, Z, g ≫ k⟩) := by
  rw [Groupoid.MultiplicativeLineBundle.comulTotal, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single (⟨X, Y, Z, g, k⟩ : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z))]
  · rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      proj_map_single_same, LinearMap.id_apply]
    rfl
  · rintro ⟨X', Y', Z', g₁, k₁⟩ _ hp
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      proj_map_single_of_ne, LinearMap.zero_apply]
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    apply hp
    cases h1
    cases h2
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The components of the comultiplication at arrows which are not composable are zero. -/
theorem proj_comulTotal_of_ne {X Y Y' Z : N} (g : X ⟶ Y) (k : Y' ⟶ Z) (h : Y ≠ Y')
    (a : K.Sections) :
    TensorProduct.map (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨Y', Z, k⟩ : Σ X Y : N, X ⟶ Y)) (K.comulTotal a) = 0 := by
  rw [Groupoid.MultiplicativeLineBundle.comulTotal, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨X₁, Y₁, Z₁, g₁, k₁⟩ _
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
    proj_map_single_of_ne, LinearMap.zero_apply]
  by_contra! h'
  obtain ⟨h1, h2⟩ := h'
  exact h ((congrArg (fun s : Σ X Y : N, X ⟶ Y => s.2.1) h1).symm.trans
    (congrArg Sigma.fst h2))

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
  [∀ X : N, Fintype (M.Fiber X)] [∀ X : N, DecidableEq (M.Fiber X)] in
/-- The associativity of the gluing, for tensors which are not pure. -/
theorem mul_map_mul_assoc_symm {X Y Z : N} {q : M.Fiber X} {g : X ⟶ Y} {k : Y ⟶ Z} {h : X ⟶ Z}
    {q₁ : M.Fiber Y} {q₂ : M.Fiber Z} (e₁ : M.glue q g = q₁) (e₂ : M.glue q₁ k = q₂)
    (e : g ≫ k = h) (e' : M.glue q h = q₂) (r : M.line q ⊗[ℂ] (K.line g ⊗[ℂ] K.line k)) :
    M.mul e₂ (TensorProduct.map (M.mul e₁).toLinearMap LinearMap.id
      ((TensorProduct.assoc ℂ (M.line q) (K.line g) (K.line k)).symm r)) =
      M.mul e' (TensorProduct.map LinearMap.id (K.mul e).toLinearMap r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul x r =>
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact M.mul_assoc e₁ e₂ e e' x a b
    | add r r' hr hr' => simp only [tmul_add, map_add, hr, hr']
  | add r r' hr hr' => simp only [map_add, hr, hr']

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
  [∀ X : N, Fintype (M.Fiber X)] [∀ X : N, DecidableEq (M.Fiber X)] in
/-- The associativity of the gluing, read through the inverses of the gluing isomorphisms: two
tensors with the same gluing are carried to the same triple tensor. -/
theorem assoc_map_symm_eq {X Y Z : N} {q : M.Fiber X} {g : X ⟶ Y} {k : Y ⟶ Z} {h : X ⟶ Z}
    {q₁ : M.Fiber Y} {q₂ : M.Fiber Z} (e₁ : M.glue q g = q₁) (e₂ : M.glue q₁ k = q₂)
    (e : g ≫ k = h) (e' : M.glue q h = q₂) (s : M.line q₁ ⊗[ℂ] K.line k)
    (t : M.line q ⊗[ℂ] K.line h) (hst : M.mul e₂ s = M.mul e' t) :
    TensorProduct.assoc ℂ (M.line q) (K.line g) (K.line k)
        (TensorProduct.map (M.mul e₁).symm.toLinearMap LinearMap.id s) =
      TensorProduct.map LinearMap.id (K.mul e).symm.toLinearMap t := by
  have h1 : ∀ t : M.line q ⊗[ℂ] K.line h, TensorProduct.map LinearMap.id (K.mul e).toLinearMap
      (TensorProduct.map LinearMap.id (K.mul e).symm.toLinearMap t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x a => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h2 : ∀ y : M.line q ⊗[ℂ] K.line g ⊗[ℂ] K.line k,
      TensorProduct.map (M.mul e₁).symm.toLinearMap LinearMap.id
        (TensorProduct.map (M.mul e₁).toLinearMap LinearMap.id y) = y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x a => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h3 := mul_map_mul_assoc_symm M e₁ e₂ e e'
    (TensorProduct.map LinearMap.id (K.mul e).symm.toLinearMap t)
  rw [h1, ← hst] at h3
  rw [← (M.mul e₂).injective h3, h2, LinearEquiv.apply_symm_apply]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
  [∀ X : N, Fintype (M.Fiber X)] [∀ X : N, DecidableEq (M.Fiber X)] in
/-- A component of a tensor, followed by a map of the first factor. -/
theorem map_comp_left_apply {V V' W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] [AddCommGroup W] [Module ℂ W] (F : M.Sections →ₗ[ℂ] V) (F' : V →ₗ[ℂ] V')
    (G : K.Sections →ₗ[ℂ] W) (t : M.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (F' ∘ₗ F) G t =
      TensorProduct.map F' LinearMap.id (TensorProduct.map F G t) := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
  [∀ X : N, Fintype (M.Fiber X)] [∀ X : N, DecidableEq (M.Fiber X)] in
/-- A component of a tensor, followed by a map of the second factor. -/
theorem map_comp_right_apply {V W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (F : M.Sections →ₗ[ℂ] V)
    (G : K.Sections →ₗ[ℂ] W) (G' : W →ₗ[ℂ] W') (t : M.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map F (G' ∘ₗ G) t =
      TensorProduct.map LinearMap.id G' (TensorProduct.map F G t) := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- The components of the coaction, as a linear map. -/
theorem proj_comp_coaction {X Y : N} (q : M.Fiber X) (f : X ⟶ Y) :
    TensorProduct.map (LinearMap.proj (⟨X, q⟩ : Σ X : N, M.Fiber X))
        (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y)) ∘ₗ M.coaction =
      (M.mul rfl).symm.toLinearMap ∘ₗ LinearMap.proj (⟨Y, M.glue q f⟩ : Σ X : N, M.Fiber X) :=
  LinearMap.ext fun y => (LinearEquiv.eq_symm_apply _).2 (mul_proj_coaction M rfl y)

/-- The coaction is coassociative (Freed–Quinn, p. 21): applying the coaction twice is the same
as applying the coaction and then the comultiplication of the coalgebra `A` of the sections of
`K`.  This is the first law of a right comodule. -/
theorem coaction_coassoc :
    (TensorProduct.assoc ℂ M.Sections K.Sections K.Sections).toLinearMap ∘ₗ
        M.coaction.rTensor K.Sections ∘ₗ M.coaction =
      K.comulTotal.lTensor M.Sections ∘ₗ M.coaction := by
  refine LinearMap.ext fun x => tensor_pi_ext₃ ?_
  rintro ⟨X', q⟩ ⟨X, Y, g⟩ ⟨Y', Z, k⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [TensorProduct.map_map_assoc, LinearMap.map_rTensor, LinearMap.map_lTensor]
  by_cases hY : Y = Y'
  · subst hY
    have hc : TensorProduct.map (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y))
        (LinearMap.proj (⟨Y, Z, k⟩ : Σ X Y : N, X ⟶ Y)) ∘ₗ K.comulTotal =
        (K.mul rfl).symm.toLinearMap ∘ₗ LinearMap.proj (⟨X, Z, g ≫ k⟩ : Σ X Y : N, X ⟶ Y) :=
      LinearMap.ext fun a => proj_comulTotal g k a
    rw [hc, map_comp_right_apply]
    by_cases hX : X' = X
    · subst hX
      rw [proj_comp_coaction, map_comp_left_apply]
      have e' : M.glue q (g ≫ k) = M.glue (M.glue q g) k := (M.glue_comp q g k).symm
      exact assoc_map_symm_eq M rfl rfl rfl e' _ _
        ((mul_proj_coaction M rfl x).trans (mul_proj_coaction M e' x).symm)
    · rw [proj_coaction_of_ne M q (g ≫ k) hX x, map_zero]
      have hd : TensorProduct.map (LinearMap.proj (⟨X', q⟩ : Σ X : N, M.Fiber X))
          (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y)) ∘ₗ M.coaction = 0 :=
        LinearMap.ext fun y => proj_coaction_of_ne M q g hX y
      rw [hd, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]
  · have hc : TensorProduct.map (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y))
        (LinearMap.proj (⟨Y', Z, k⟩ : Σ X Y : N, X ⟶ Y)) ∘ₗ K.comulTotal = 0 :=
      LinearMap.ext fun a => proj_comulTotal_of_ne g k hY a
    rw [hc, TensorProduct.map_zero_right, LinearMap.zero_apply]
    by_cases hX : X' = X
    · subst hX
      rw [proj_comp_coaction, map_comp_left_apply, proj_coaction_of_ne M (M.glue q g) k hY x,
        map_zero, map_zero]
    · have hd : TensorProduct.map (LinearMap.proj (⟨X', q⟩ : Σ X : N, M.Fiber X))
          (LinearMap.proj (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y)) ∘ₗ M.coaction = 0 :=
        LinearMap.ext fun y => proj_coaction_of_ne M q g hX y
      rw [hd, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The unit vector of a multiplicative line bundle has norm one. -/
theorem norm_unit (K : Groupoid.MultiplicativeLineBundle.{u, v, w} N) (X : N) :
    ‖K.unit X‖ = 1 := by
  have : Nontrivial (K.line (𝟙 X)) :=
    Module.nontrivial_of_finrank_eq_succ (K.line (𝟙 X)).finrank_eq_one
  have h := congrArg norm (K.mul_unit_left (𝟙 X) (K.unit X))
  rw [K.norm_mul] at h
  have h0 : K.unit X ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := exists_ne (0 : K.line (𝟙 X))
    exact ha (by rw [← K.mul_unit_left (𝟙 X) a, h0, zero_tmul, map_zero])
  have hpos := norm_pos_iff.2 h0
  nlinarith

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- A vector of the line of an identity arrow is its inner product with the unit vector times
the unit vector. -/
theorem eq_inner_unit_smul_unit (K : Groupoid.MultiplicativeLineBundle.{u, v, w} N) (X : N)
    (a : K.line (𝟙 X)) : a = inner ℂ (K.unit X) a • K.unit X := by
  have h0 : K.unit X ≠ 0 := fun h => by simpa [h] using norm_unit K X
  obtain ⟨c, rfl⟩ :=
    (finrank_eq_one_iff_of_nonzero' (K.unit X) h0).1 (K.line (𝟙 X)).finrank_eq_one a
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_unit K X]
  simp

/-- The coaction is counital (Freed–Quinn, p. 21): applying the coaction and then the counit of
the coalgebra `A` of the sections of `K` to the second factor gives back the section.  This is
the second law of a right comodule. -/
theorem coaction_counit :
    (TensorProduct.rid ℂ M.Sections).toLinearMap ∘ₗ K.counit.lTensor M.Sections ∘ₗ M.coaction =
      LinearMap.id := by
  refine LinearMap.ext fun x => funext fun ⟨X, q⟩ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have key₁ : ∀ t : M.Sections ⊗[ℂ] K.Sections,
      (TensorProduct.rid ℂ M.Sections (K.counit.lTensor M.Sections t)) ⟨X, q⟩ =
        ∑ X' : N, TensorProduct.rid ℂ (M.line q)
          (TensorProduct.map LinearMap.id (innerₛₗ ℂ (K.unit X'))
            (TensorProduct.map (LinearMap.proj (⟨X, q⟩ : Σ X : N, M.Fiber X))
              (LinearMap.proj (⟨X', X', 𝟙 X'⟩ : Σ X Y : N, X ⟶ Y)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y a =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.map_tmul,
        LinearMap.proj_apply, LinearMap.id_apply]
      rw [Groupoid.MultiplicativeLineBundle.counit, LinearMap.sum_apply, Pi.smul_apply,
        Finset.sum_smul]
      rfl
    | add t t' ht ht' => simp only [map_add, Pi.add_apply, ht, ht', Finset.sum_add_distrib]
  have key₂ : ∀ s : M.line q ⊗[ℂ] K.line (𝟙 X), TensorProduct.rid ℂ (M.line q)
      (TensorProduct.map LinearMap.id (innerₛₗ ℂ (K.unit X)) s) = M.mul (M.glue_id q) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul y a =>
      conv_rhs => rw [eq_inner_unit_smul_unit K X a, TensorProduct.tmul_smul, map_smul,
        M.mul_unit]
      rfl
    | add s s' hs hs' => simp only [map_add, hs, hs']
  rw [key₁, Finset.sum_eq_single X]
  · rw [key₂, mul_proj_coaction M (M.glue_id q) x]
  · intro X' _ hne
    rw [proj_coaction_of_ne M q (𝟙 X') (Ne.symm hne) x, map_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coaction is injective: a section is recovered from its image by the counit. -/
theorem coaction_injective : Function.Injective M.coaction := fun x y h => by
  have hx := LinearMap.congr_fun (coaction_counit M) x
  have hy := LinearMap.congr_fun (coaction_counit M) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, h]

omit [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
  [∀ X : N, DecidableEq (M.Fiber X)] in
/-- The dimension of the space of sections is the number of elements of the gluing module. -/
theorem finrank_sections :
    Module.finrank ℂ M.Sections = Fintype.card (Σ X : N, M.Fiber X) := by
  have : ∀ q : Σ X : N, M.Fiber X, Module.Finite ℂ (M.line q.2) :=
    fun q => Module.finite_of_finrank_eq_succ (M.line q.2).finrank_eq_one
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun q _ => (M.line q.2).finrank_eq_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end General

section Action

variable {N : Type u} [Groupoid.{v} N] {K : Groupoid.MultiplicativeLineBundle.{u, v, w} N}
  (M : GluingModule.{u, v, w, t} K)

/-- An arrow acts by a bijection from the fibre over its source to the fibre over its target,
the inverse arrow acting by the inverse map. -/
theorem glue_bijective {X Y : N} (f : X ⟶ Y) :
    Function.Bijective fun q : M.Fiber X => M.glue q f := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun q => M.glue q (Groupoid.inv f), fun q => ?_,
    fun q => ?_⟩
  · change M.glue (M.glue q f) (Groupoid.inv f) = q
    rw [M.glue_comp, Groupoid.comp_inv, M.glue_id]
  · change M.glue (M.glue q (Groupoid.inv f)) f = q
    rw [M.glue_comp, Groupoid.inv_comp, M.glue_id]

/-- The action preserves the counting measure of the fibres: the fibres over the source and the
target of an arrow have the same number of elements. -/
theorem card_fiber_eq [∀ X : N, Fintype (M.Fiber X)] {X Y : N} (f : X ⟶ Y) :
    Fintype.card (M.Fiber X) = Fintype.card (M.Fiber Y) :=
  Fintype.card_of_bijective (glue_bijective M f)

/-- No gluing module has an element over the source of an arrow and none over its target. -/
theorem not_isEmpty_fiber {X Y : N} (f : X ⟶ Y) (q : M.Fiber X) : ¬ IsEmpty (M.Fiber Y) :=
  fun h => h.false (M.glue q f)

/-- The unit vectors of the lines of `K` act on the unit vectors of the lines of a gluing
module: the gluing of two unit vectors is a unit vector. -/
theorem norm_mul_eq_one {X Y : N} {q : M.Fiber X} {f : X ⟶ Y} {q' : M.Fiber Y}
    (e : M.glue q f = q') {x : M.line q} {a : K.line f} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) :
    ‖M.mul e (x ⊗ₜ a)‖ = 1 := by
  rw [M.norm_mul, hx, ha, mul_one]

end Action

section Regular

variable {N : Type u} [Groupoid.{v} N] [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] (K : Groupoid.MultiplicativeLineBundle.{u, v, w} N)

/-- A section of the lines of `K` over the arrows, as a section of the lines of the gluing
module of the arrows, whose elements over `X` are the arrows into `X`. -/
noncomputable def toRegular : K.Sections →ₗ[ℂ] (GluingModule.regular K).Sections :=
  LinearMap.pi fun q => LinearMap.proj (⟨q.2.1, q.1, q.2.2⟩ : Σ X Y : N, X ⟶ Y)

/-- The cylinder (Freed–Quinn, p. 21): for the gluing module of the arrows of the groupoid, whose
sections are those of `K`, the coaction is the comultiplication of the coalgebra `A` of the
sections of `K`. -/
theorem coaction_regular (a : K.Sections) :
    (GluingModule.regular K).coaction (toRegular K a) =
      TensorProduct.map (toRegular K) LinearMap.id (K.comulTotal a) := by
  refine tensor_pi_ext ?_
  rintro ⟨X, q⟩ ⟨X', Y, f⟩
  rw [← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.comp_id]
  by_cases hX : X = X'
  · subst hX
    exact ((LinearEquiv.eq_symm_apply _).2
      (mul_proj_coaction (GluingModule.regular K) (q := q) (f := f) rfl (toRegular K a))).trans
      (proj_comulTotal q.2 f a).symm
  · exact (proj_coaction_of_ne (GluingModule.regular K) q f hX _).trans
      (proj_comulTotal_of_ne q.2 f hX a).symm

omit [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The space of sections of the gluing module of the arrows has the dimension of the coalgebra
`A`: the number of arrows of the groupoid. -/
theorem finrank_sections_regular :
    Module.finrank ℂ (GluingModule.regular K).Sections = Fintype.card (Σ X Y : N, X ⟶ Y) :=
  (finrank_sections (GluingModule.regular K)).trans
    (Fintype.card_congr ⟨fun q => ⟨q.2.1, q.1, q.2.2⟩, fun f => ⟨f.2.1, f.1, f.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩)

end Regular

section Examples

/-- The twisted case: for the lines of a cocycle `c` on the groupoid, where every line is `ℂ` and
the gluing is `a ⊗ b ↦ c (g, f) a b`, the component of `Δ x` at composable arrows `g` and `f`
is `c (g, f)⁻¹ x (g ≫ f)` times `1 ⊗ 1`: its image under the product `ℂ ⊗ ℂ → ℂ` is
`c (g, f)⁻¹ x (g ≫ f)`. -/
theorem proj_coaction_regular_ofCocycle {N : Type u} [Groupoid.{v} N] [Fintype N]
    [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (c : CircleCocycle N) {W X Y : N} (g : W ⟶ X) (f : X ⟶ Y)
    (x : (GluingModule.regular (ofCocycle c)).Sections) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (LinearMap.proj (⟨X, ⟨W, g⟩⟩ : Σ X : N, (GluingModule.regular (ofCocycle c)).Fiber X))
        (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y))
        ((GluingModule.regular (ofCocycle c)).coaction x)) =
      (c.1 g f : ℂ)⁻¹ • x ⟨Y, ⟨W, g ≫ f⟩⟩ := by
  have hc : (c.1 g f : ℂ) ≠ 0 := Circle.coe_ne_zero _
  exact (eq_inv_smul_iff₀ hc).2
    (mul_proj_coaction (GluingModule.regular (ofCocycle c)) (q := ⟨W, g⟩) (f := f) rfl x)

/-- The arrows of the groupoid of a group `Γ` acting on itself by conjugation are the pairs
`(x, g)`, for the arrow `g : x ⟶ g x g⁻¹`. -/
def conjArrowEquiv (Γ : Type u) [Group Γ] : (Σ X Y : ConjGroupoid Γ, X ⟶ Y) ≃ Γ × Γ where
  toFun f := (f.1.back, ConjAct.ofConjAct f.2.2.val)
  invFun p := ⟨⟨(), p.1⟩, ⟨(), ConjAct.toConjAct p.2 • p.1⟩, ⟨ConjAct.toConjAct p.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩, ⟨g, hg⟩⟩
    change ConjAct Γ at g
    change @HSMul.hSMul (ConjAct Γ) Γ Γ _ g x = y at hg
    subst hg
    rfl
  right_inv _ := rfl

/-- The cylinder over the circle: over the groupoid of a finite group `Γ` acting on itself by
conjugation, whose arrows `(x, g)` are the classes of `Γ`-bundles over the cylinder with holonomy
`x` and parallel transport `g`, the space of sections of the gluing module of the arrows has
dimension `|Γ|²`, as the coalgebra of the circle. -/
theorem finrank_sections_regular_conjGroupoid {Γ : Type u} [Group Γ] [Fintype Γ]
    [DecidableEq Γ] (K : Groupoid.MultiplicativeLineBundle.{u, u, w} (ConjGroupoid Γ)) :
    Module.finrank ℂ (GluingModule.regular K).Sections = Fintype.card Γ ^ 2 :=
  (finrank_sections_regular K).trans (Fintype.card_eq_nat_card.trans
    ((Nat.card_congr (conjArrowEquiv Γ)).trans
      (by rw [Nat.card_prod, Nat.card_eq_fintype_card, sq])))

/-- The cylinder for the group `ℤ/2` and the trivial lines: the space of sections has dimension
four. -/
theorem finrank_sections_regular_zmod_two :
    Module.finrank ℂ
      (GluingModule.regular (trivial (ConjGroupoid (Multiplicative (ZMod 2))))).Sections = 4 :=
  (finrank_sections_regular_conjGroupoid _).trans (by simp [Fintype.card_multiplicative])

/-- What fails: over the Pauli lines on the groupoid of `ℤ/2 × ℤ/2` acting on itself by
conjugation, no element of a gluing module is fixed by all the arrows from the object under it to
itself.  The line of a fixed element would carry an action of the lines of these arrows, and the
gluings of the lines of the arrows `(1, 0)` and `(0, 1)` in the two orders differ by a sign.  So
the arrows cannot act on a one-point set with a line over it: the associativity of the gluing
constrains the gluing modules. -/
theorem pauli_not_fixed (M : GluingModule.{0, 0, 0, 0} pauli)
    {X : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2))} (q : M.Fiber X) :
    ¬ ∀ f : X ⟶ X, M.glue q f = q := by
  intro hfix
  have hx : ∀ g : Multiplicative (ZMod 2 × ZMod 2), ConjAct.toConjAct g • X.back = X.back :=
    fun g => by rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, mul_comm, inv_mul_cancel_left]
  let u : X ⟶ X := ⟨ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)), hx _⟩
  let v : X ⟶ X := ⟨ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)), hx _⟩
  have hc : ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) *
      ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) =
      ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) *
        ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) := by
    rw [← map_mul ConjAct.toConjAct, ← map_mul ConjAct.toConjAct, mul_comm]
  have hvu : v ≫ u = u ≫ v := Subtype.ext hc
  let o : ∀ f : X ⟶ X, pauli.line f := fun _ => (1 : ℂ)
  have e1 : pauli.mul (rfl : u ≫ v = u ≫ v) (o u ⊗ₜ[ℂ] o v) = o (u ≫ v) := by
    change (signCircle (pauliSign (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) : ℂ) * ((1 : ℂ) * 1) = 1
    rw [show pauliSign (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) = 1 by decide, map_one, Circle.coe_one,
      mul_one, mul_one]
  have e2 : pauli.mul hvu (o v ⊗ₜ[ℂ] o u) = -o (u ≫ v) := by
    change (signCircle (pauliSign (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) : ℂ) * ((1 : ℂ) * 1) = -1
    rw [show pauliSign (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) = -1 by decide, signCircle_neg_one,
      mul_one, mul_one]
    simp
  have ho : ∀ f : X ⟶ X, ‖o f‖ = 1 := fun f => norm_one (α := ℂ)
  have : Nontrivial (M.line q) := Module.nontrivial_of_finrank_eq_succ (M.line q).finrank_eq_one
  obtain ⟨y, hy⟩ := exists_ne (0 : M.line q)
  have h1 := M.mul_assoc (hfix u) (hfix v) (rfl : u ≫ v = u ≫ v) (hfix (u ≫ v)) y (o u) (o v)
  have h2 := M.mul_assoc (hfix v) (hfix u) hvu (hfix (u ≫ v)) y (o v) (o u)
  rw [e1] at h1
  rw [e2] at h2
  have key : ∀ f : X ⟶ X, ∃ c : ℂ, ∀ z : M.line q, M.mul (hfix f) (z ⊗ₜ[ℂ] o f) = c • z := by
    intro f
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).1 (M.line q).finrank_eq_one
      (M.mul (hfix f) (y ⊗ₜ[ℂ] o f))
    refine ⟨c, fun z => ?_⟩
    obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' y hy).1 (M.line q).finrank_eq_one z
    rw [← smul_tmul', map_smul, ← hc, smul_comm]
  obtain ⟨a, ha⟩ := key u
  obtain ⟨b, hb⟩ := key v
  obtain ⟨d, hd⟩ := key (u ≫ v)
  rw [ha, hb, hd] at h1
  rw [hb, ha, tmul_neg, map_neg, hd] at h2
  have h3 : d • y = -(d • y) := h1.symm.trans ((smul_comm b a y).trans h2)
  have h4 : d • y = 0 := by
    have h5 : (2 : ℂ) • (d • y) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have h6 := M.norm_mul (hfix (u ≫ v)) y (o (u ≫ v))
  rw [hd, h4, norm_zero, ho, mul_one] at h6
  exact hy (norm_eq_zero.1 h6.symm)

end Examples

end ComoduleSanity
