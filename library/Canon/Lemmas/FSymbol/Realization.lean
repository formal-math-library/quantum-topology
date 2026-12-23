/-
Realisations of multiplicity-free fusion rules inside a linear monoidal category, and the
F-symbols that the associator has in the bases of such a realisation.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Ring
import Canon.Lemmas.FSymbol.Basic

namespace FSymbol

open CategoryTheory MonoidalCategory

universe w v u uS

/-- A realisation of the multiplicity-free fusion rules `N` on the labels `S` in a `k`-linear
monoidal category `C`: objects `X s` whose endomorphisms are scalars (read off by `coeff`) and
which admit no non-zero morphisms between different labels, with basis vectors
`v s t u : X u ⟶ X s ⊗ X t` and dual basis vectors `w s t u : X s ⊗ X t ⟶ X u`, both zero
unless `N s t u`, that decompose `X s ⊗ X t` as the direct sum of the `X u` with `N s t u`. -/
structure Realization (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] (N : S → S → S → Prop) where
  /-- The object carrying the label `s`. -/
  X : S → C
  /-- The basis vector of the channel `u` of `s ⊗ t`. -/
  v : ∀ s t u, X u ⟶ X s ⊗ X t
  /-- The dual basis vector of the channel `u` of `s ⊗ t`. -/
  w : ∀ s t u, X s ⊗ X t ⟶ X u
  /-- The scalar by which an endomorphism of `X s` acts. -/
  coeff : ∀ s, (X s ⟶ X s) → k
  v_eq_zero : ∀ s t u, ¬N s t u → v s t u = 0
  w_eq_zero : ∀ s t u, ¬N s t u → w s t u = 0
  v_w : ∀ s t u, N s t u → v s t u ≫ w s t u = 𝟙 (X u)
  sum_w_v : ∀ s t, ∑ u, w s t u ≫ v s t u = 𝟙 (X s ⊗ X t)
  hom_eq_zero : ∀ s t, s ≠ t → ∀ f : X s ⟶ X t, f = 0
  eq_coeff_smul : ∀ s (f : X s ⟶ X s), f = coeff s f • 𝟙 (X s)
  coeff_smul_id : ∀ s (c : k), coeff s (c • 𝟙 (X s)) = c

namespace Realization

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- The identity of `X s` has coefficient one. -/
theorem coeff_id (s : S) : R.coeff s (𝟙 (R.X s)) = 1 := by
  simpa using R.coeff_smul_id s 1

/-- The zero endomorphism has coefficient zero. -/
theorem coeff_zero (s : S) : R.coeff s 0 = 0 := by
  simpa using R.coeff_smul_id s 0

/-- The coefficient is homogeneous. -/
theorem coeff_smul (s : S) (c : k) (f : R.X s ⟶ R.X s) :
    R.coeff s (c • f) = c * R.coeff s f := by
  conv_lhs => rw [R.eq_coeff_smul s f, smul_smul, R.coeff_smul_id]

/-- The coefficient is additive. -/
theorem coeff_add (s : S) (f g : R.X s ⟶ R.X s) :
    R.coeff s (f + g) = R.coeff s f + R.coeff s g := by
  conv_lhs => rw [R.eq_coeff_smul s f, R.eq_coeff_smul s g, ← add_smul, R.coeff_smul_id]

/-- The coefficient, as a linear map. -/
def coeffₗ (s : S) : (R.X s ⟶ R.X s) →ₗ[k] k where
  toFun := R.coeff s
  map_add' := R.coeff_add s
  map_smul' := R.coeff_smul s

/-- The coefficient of a finite sum. -/
theorem coeff_sum (s : S) {J : Type*} (t : Finset J) (f : J → (R.X s ⟶ R.X s)) :
    R.coeff s (∑ j ∈ t, f j) = ∑ j ∈ t, R.coeff s (f j) :=
  map_sum (R.coeffₗ s) f t

/-- The coefficient of a composite of endomorphisms. -/
theorem coeff_comp (s : S) (f g : R.X s ⟶ R.X s) :
    R.coeff s (f ≫ g) = R.coeff s f * R.coeff s g := by
  conv_lhs => rw [R.eq_coeff_smul s f, R.eq_coeff_smul s g]
  simp [smul_smul, R.coeff_smul_id, mul_comm]

/-- Basis vectors of different channels are orthogonal. -/
theorem v_w_of_ne {s t u u' : S} (h : u ≠ u') : R.v s t u ≫ R.w s t u' = 0 :=
  R.hom_eq_zero u u' h _

/-- A morphism from `X v` to `X s ⊗ X t` is a multiple of the basis vector. -/
theorem eq_coeff_smul_v {s t v : S} (f : R.X v ⟶ R.X s ⊗ R.X t) :
    f = R.coeff v (f ≫ R.w s t v) • R.v s t v := by
  have h : f = ∑ u, (f ≫ R.w s t u) ≫ R.v s t u := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, R.sum_w_v, Category.comp_id]
  rw [Finset.sum_eq_single v] at h
  · conv_lhs => rw [h, R.eq_coeff_smul v (f ≫ R.w s t v)]
    simp
  · intro u _ hu
    rw [R.hom_eq_zero v u (Ne.symm hu) (f ≫ R.w s t u), Limits.zero_comp]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- A morphism from `X s ⊗ X t` to `X v` is a multiple of the dual basis vector. -/
theorem eq_coeff_smul_w {s t v : S} (g : R.X s ⊗ R.X t ⟶ R.X v) :
    g = R.coeff v (R.v s t v ≫ g) • R.w s t v := by
  have h : g = ∑ u, R.w s t u ≫ R.v s t u ≫ g := by
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, R.sum_w_v, Category.id_comp]
  rw [Finset.sum_eq_single v] at h
  · conv_lhs => rw [h, R.eq_coeff_smul v (R.v s t v ≫ g)]
    simp
  · intro u _ hu
    rw [R.hom_eq_zero u v hu (R.v s t u ≫ g), Limits.comp_zero]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The F-symbols of a realisation: `R.fSymbol s t u v x y` is the coefficient of the
right-nested basis vector of the channel `y` in the image under the associator of the
left-nested basis vector of the channel `x`, both for the summand `v` of `s ⊗ t ⊗ u`. -/
def fSymbol (s t u v x y : S) : k :=
  R.coeff v (R.v x u v ≫ R.v s t x ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom ≫
    R.X s ◁ R.w t u y ≫ R.w s y v)

/-- The F-symbols of the inverse associator of a realisation. -/
def fSymbolInv (s t u v y x : S) : k :=
  R.coeff v (R.v s y v ≫ R.X s ◁ R.v t u y ≫ (α_ (R.X s) (R.X t) (R.X u)).inv ≫
    R.w s t x ▷ R.X u ≫ R.w x u v)

omit [MonoidalLinear k C] in
/-- Expansion of a morphism into a right-nested triple tensor product. -/
theorem eq_sum_right {s t u v : S} (f : R.X v ⟶ R.X s ⊗ (R.X t ⊗ R.X u)) :
    f = ∑ y, R.coeff v (f ≫ R.X s ◁ R.w t u y ≫ R.w s y v) •
      (R.v s y v ≫ R.X s ◁ R.v t u y) := by
  have h : f = ∑ y, (f ≫ R.X s ◁ R.w t u y) ≫ R.X s ◁ R.v t u y := by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [← Preadditive.comp_sum, ← whiskerLeft_sum, R.sum_w_v]
    simp
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [R.eq_coeff_smul_v (f ≫ R.X s ◁ R.w t u y)]
  simp

omit [MonoidalLinear k C] in
/-- Expansion of a morphism into a left-nested triple tensor product. -/
theorem eq_sum_left {s t u v : S} (f : R.X v ⟶ (R.X s ⊗ R.X t) ⊗ R.X u) :
    f = ∑ x, R.coeff v (f ≫ R.w s t x ▷ R.X u ≫ R.w x u v) •
      (R.v x u v ≫ R.v s t x ▷ R.X u) := by
  have h : f = ∑ x, (f ≫ R.w s t x ▷ R.X u) ≫ R.v s t x ▷ R.X u := by
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight, R.sum_w_v]
    simp
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [R.eq_coeff_smul_v (f ≫ R.w s t x ▷ R.X u)]
  simp

omit [MonoidalLinear k C] in
/-- The defining equation of the F-symbols: the associator carries the left-nested basis
vector of the channel `x` to the combination of the right-nested basis vectors with the
F-symbols as coefficients. -/
theorem assoc_hom (s t u v x : S) :
    R.v x u v ≫ R.v s t x ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom =
      ∑ y, R.fSymbol s t u v x y • (R.v s y v ≫ R.X s ◁ R.v t u y) := by
  have h := R.eq_sum_right (R.v x u v ≫ R.v s t x ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom)
  simpa only [fSymbol, Category.assoc] using h

omit [MonoidalLinear k C] in
/-- The defining equation of the inverse F-symbols. -/
theorem assoc_inv (s t u v y : S) :
    R.v s y v ≫ R.X s ◁ R.v t u y ≫ (α_ (R.X s) (R.X t) (R.X u)).inv =
      ∑ x, R.fSymbolInv s t u v y x • (R.v x u v ≫ R.v s t x ▷ R.X u) := by
  have h := R.eq_sum_left (R.v s y v ≫ R.X s ◁ R.v t u y ≫ (α_ (R.X s) (R.X t) (R.X u)).inv)
  simpa only [fSymbolInv, Category.assoc] using h

omit [MonoidalLinear k C] in
/-- The F-symbols of a realisation vanish outside the admissible labels. -/
theorem fSymbol_supported : Supported N R.fSymbol := by
  intro s t u v x y h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hN <;> apply h
  · simp [fSymbol, R.v_eq_zero _ _ _ hN, R.coeff_zero]
  · simp [fSymbol, R.v_eq_zero _ _ _ hN, R.coeff_zero]
  · simp [fSymbol, R.w_eq_zero _ _ _ hN, R.coeff_zero]
  · simp [fSymbol, R.w_eq_zero _ _ _ hN, R.coeff_zero]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coefficient picked up along the composite `α_ (s ⊗ t) u w ≫ α_ s t (u ⊗ w)` of the
pentagon. -/
theorem coeff_pentagon_two (s t u w v x y q p : S) :
    R.coeff v (R.v y w v ≫ R.v x u y ▷ R.X w ≫ (R.v s t x ▷ R.X u) ▷ R.X w ≫
      ((α_ (R.X s ⊗ R.X t) (R.X u) (R.X w)).hom ≫ (α_ (R.X s) (R.X t) (R.X u ⊗ R.X w)).hom) ≫
      R.X s ◁ R.X t ◁ R.w u w q ≫ R.X s ◁ R.w t q p ≫ R.w s p v) =
    R.fSymbol x u w v y q * R.fSymbol s t q v x p := by
  have h1 : (R.v s t x ▷ R.X u) ▷ R.X w ≫ (α_ (R.X s ⊗ R.X t) (R.X u) (R.X w)).hom ≫
      (α_ (R.X s) (R.X t) (R.X u ⊗ R.X w)).hom ≫ R.X s ◁ R.X t ◁ R.w u w q =
      (α_ (R.X x) (R.X u) (R.X w)).hom ≫ R.X x ◁ R.w u w q ≫ R.v s t x ▷ R.X q ≫
        (α_ (R.X s) (R.X t) (R.X q)).hom := by
    rw [associator_naturality_left_assoc, ← associator_naturality_right,
      ← whisker_exchange_assoc]
  have h2 : R.v y w v ≫ R.v x u y ▷ R.X w ≫ (α_ (R.X x) (R.X u) (R.X w)).hom ≫
      R.X x ◁ R.w u w q = R.fSymbol x u w v y q • R.v x q v := by
    have h := R.eq_coeff_smul_v (R.v y w v ≫ R.v x u y ▷ R.X w ≫
      (α_ (R.X x) (R.X u) (R.X w)).hom ≫ R.X x ◁ R.w u w q)
    simpa only [fSymbol, Category.assoc] using h
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, Linear.smul_comp, R.coeff_smul]
  rfl

/-- The coefficient picked up along the composite
`α_ s t u ▷ w ≫ α_ s (t ⊗ u) w ≫ s ◁ α_ t u w` of the pentagon. -/
theorem coeff_pentagon_one (s t u w v x y q p : S) :
    R.coeff v (R.v y w v ≫ R.v x u y ▷ R.X w ≫ (R.v s t x ▷ R.X u) ▷ R.X w ≫
      ((α_ (R.X s) (R.X t) (R.X u)).hom ▷ R.X w ≫ (α_ (R.X s) (R.X t ⊗ R.X u) (R.X w)).hom ≫
        R.X s ◁ (α_ (R.X t) (R.X u) (R.X w)).hom) ≫
      R.X s ◁ R.X t ◁ R.w u w q ≫ R.X s ◁ R.w t q p ≫ R.w s p v) =
    ∑ r, R.fSymbol s t u y x r * R.fSymbol s r w v y p * R.fSymbol t u w p r q := by
  have g1 : R.v x u y ▷ R.X w ≫ (R.v s t x ▷ R.X u) ▷ R.X w ≫
      (α_ (R.X s) (R.X t) (R.X u)).hom ▷ R.X w =
      ∑ r, R.fSymbol s t u y x r • (R.v s r y ▷ R.X w ≫ (R.X s ◁ R.v t u r) ▷ R.X w) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, R.assoc_hom, sum_whiskerRight]
    simp
  have g2 : ∀ r, (R.X s ◁ R.v t u r) ▷ R.X w ≫ (α_ (R.X s) (R.X t ⊗ R.X u) (R.X w)).hom ≫
      R.X s ◁ (α_ (R.X t) (R.X u) (R.X w)).hom ≫ R.X s ◁ R.X t ◁ R.w u w q ≫
      R.X s ◁ R.w t q p =
      R.fSymbol t u w p r q • ((α_ (R.X s) (R.X r) (R.X w)).hom ≫ R.X s ◁ R.w r w p) := by
    intro r
    have h := R.eq_coeff_smul_w (R.v t u r ▷ R.X w ≫ (α_ (R.X t) (R.X u) (R.X w)).hom ≫
      R.X t ◁ R.w u w q ≫ R.w t q p)
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h]
    simp [fSymbol]
  simp only [Category.assoc]
  rw [reassoc_of% g1, Preadditive.sum_comp, Preadditive.comp_sum, R.coeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Linear.smul_comp, Category.assoc]
  rw [reassoc_of% (g2 r)]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, R.coeff_smul, fSymbol]
  ring

/-- The F-symbols of a realisation satisfy the pentagon equation. -/
theorem fSymbol_pentagon : Pentagon R.fSymbol := by
  intro s t u w v x y q p
  rw [← R.coeff_pentagon_two, ← R.coeff_pentagon_one, pentagon]

section Inverse

variable [DecidableEq S] [∀ s t u, Decidable (N s t u)]

omit [MonoidalLinear k C] in
/-- Left-nested basis vectors are orthonormal against the left-nested dual basis vectors. -/
theorem coeff_left_left (s t u v x x' : S) :
    R.coeff v (R.v x u v ≫ R.v s t x ▷ R.X u ≫ R.w s t x' ▷ R.X u ≫ R.w x' u v) =
      if x = x' ∧ N s t x ∧ N x u v then 1 else 0 := by
  by_cases hx : x = x'
  · subst hx
    by_cases h1 : N s t x
    · rw [← comp_whiskerRight_assoc, R.v_w _ _ _ h1, id_whiskerRight, Category.id_comp]
      by_cases h2 : N x u v
      · rw [R.v_w _ _ _ h2, R.coeff_id, if_pos ⟨rfl, h1, h2⟩]
      · rw [R.v_eq_zero _ _ _ h2, Limits.zero_comp, R.coeff_zero, if_neg (fun h => h2 h.2.2)]
    · rw [R.v_eq_zero _ _ _ h1, if_neg (fun h => h1 h.2.1)]
      simp [R.coeff_zero]
  · rw [← comp_whiskerRight_assoc, R.v_w_of_ne hx, if_neg (fun h => hx h.1)]
    simp [R.coeff_zero]

omit [MonoidalLinear k C] in
/-- Right-nested basis vectors are orthonormal against the right-nested dual basis vectors. -/
theorem coeff_right_right (s t u v y y' : S) :
    R.coeff v (R.v s y v ≫ R.X s ◁ R.v t u y ≫ R.X s ◁ R.w t u y' ≫ R.w s y' v) =
      if y = y' ∧ N t u y ∧ N s y v then 1 else 0 := by
  by_cases hy : y = y'
  · subst hy
    by_cases h1 : N t u y
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, R.v_w _ _ _ h1,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      by_cases h2 : N s y v
      · rw [R.v_w _ _ _ h2, R.coeff_id, if_pos ⟨rfl, h1, h2⟩]
      · rw [R.v_eq_zero _ _ _ h2, Limits.zero_comp, R.coeff_zero, if_neg (fun h => h2 h.2.2)]
    · rw [R.v_eq_zero _ _ _ h1, if_neg (fun h => h1 h.2.1)]
      simp [R.coeff_zero]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, R.v_w_of_ne hy, if_neg (fun h => hy h.1)]
    simp [R.coeff_zero]

omit [MonoidalLinear k C] in
/-- The F-symbols of the inverse associator are blockwise inverse to the F-symbols. -/
theorem fSymbol_isInverse : IsInverse N R.fSymbol R.fSymbolInv := by
  constructor
  · intro s t u v x x'
    rw [← R.coeff_left_left]
    have h := congrArg (fun f => R.coeff v (f ≫ (α_ (R.X s) (R.X t) (R.X u)).inv ≫
      R.w s t x' ▷ R.X u ≫ R.w x' u v)) (R.assoc_hom s t u v x)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.sum_comp, Linear.smul_comp,
      R.coeff_sum, R.coeff_smul] at h
    rw [h]
    rfl
  · intro s t u v y y'
    rw [← R.coeff_right_right]
    have h := congrArg (fun f => R.coeff v (f ≫ (α_ (R.X s) (R.X t) (R.X u)).hom ≫
      R.X s ◁ R.w t u y' ≫ R.w s y' v)) (R.assoc_inv s t u v y)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.sum_comp, Linear.smul_comp,
      R.coeff_sum, R.coeff_smul] at h
    rw [h]
    rfl

end Inverse

section Unit

/-- The label `e` realises the unit object: `X e` is identified with the unit object by `ε`,
the only channel of `e ⊗ s` and of `s ⊗ e` is `s`, and the basis vectors of these channels are
the inverse unitors. -/
structure IsUnital (e : S) (ε : 𝟙_ C ≅ R.X e) : Prop where
  fusion_left : ∀ s t, N e s t ↔ s = t
  fusion_right : ∀ s t, N s e t ↔ s = t
  v_left : ∀ s, R.v e s s = (λ_ (R.X s)).inv ≫ ε.hom ▷ R.X s
  v_right : ∀ s, R.v s e s = (ρ_ (R.X s)).inv ≫ R.X s ◁ ε.hom

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The F-symbols of a unital realisation satisfy the triangle normalisation. -/
theorem fSymbol_normalized {e : S} {ε : 𝟙_ C ≅ R.X e} (h : R.IsUnital e ε) :
    Normalized N e R.fSymbol := by
  intro s t v hN
  have h1 : R.v s e s ▷ R.X t ≫ (α_ (R.X s) (R.X e) (R.X t)).hom = R.X s ◁ R.v e t t := by
    rw [h.v_right, h.v_left, comp_whiskerRight, Category.assoc, associator_naturality_middle,
      MonoidalCategory.whiskerLeft_comp, ← triangle_assoc_comp_right_inv_assoc]
  rw [fSymbol, reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc,
    R.v_w _ _ _ ((h.fusion_left t t).2 rfl), MonoidalCategory.whiskerLeft_id, Category.id_comp,
    R.v_w _ _ _ hN, R.coeff_id]

end Unit

section Rescale

/-- Rescaling the basis vectors of a realisation by units: `v s t u` is multiplied by
`g s t u` and the dual basis vector `w s t u` by its inverse. -/
def rescale (g : S → S → S → kˣ) : Realization k C N where
  X := R.X
  v s t u := (g s t u : k) • R.v s t u
  w s t u := (((g s t u)⁻¹ : kˣ) : k) • R.w s t u
  coeff := R.coeff
  v_eq_zero s t u h := by rw [R.v_eq_zero s t u h, smul_zero]
  w_eq_zero s t u h := by rw [R.w_eq_zero s t u h, smul_zero]
  v_w s t u h := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, R.v_w s t u h]
    simp
  sum_w_v s t := by
    rw [← R.sum_w_v s t]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
    simp
  hom_eq_zero := R.hom_eq_zero
  eq_coeff_smul := R.eq_coeff_smul
  coeff_smul_id := R.coeff_smul_id

/-- Rescaling the basis vectors changes the F-symbols by the gauge action. -/
theorem rescale_fSymbol (g : S → S → S → kˣ) : (R.rescale g).fSymbol = gauge g R.fSymbol := by
  funext s t u v x y
  simp only [fSymbol, rescale, gauge, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, R.coeff_smul,
    Units.val_mul]
  ring

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A unital realisation stays unital when its basis vectors are rescaled by a unital gauge. -/
theorem IsUnital.rescale {e : S} {ε : 𝟙_ C ≅ R.X e} (h : R.IsUnital e ε)
    {g : S → S → S → kˣ} (hg : UnitalGauge e g) : (R.rescale g).IsUnital e ε where
  fusion_left := h.fusion_left
  fusion_right := h.fusion_right
  v_left s := by
    change (g e s s : k) • R.v e s s = _
    rw [(hg s).1, Units.val_one, one_smul, h.v_left]
    rfl
  v_right s := by
    change (g s e s : k) • R.v s e s = _
    rw [(hg s).2, Units.val_one, one_smul, h.v_right]
    rfl

end Rescale

section Generates

omit [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The realisation generates `C`: every object is the direct sum of a finite list of the
objects `X s`, exhibited by inclusions `ι i` and projections `π i`. -/
def Generates : Prop :=
  ∀ Y : C, ∃ (n : ℕ) (l : Fin n → S) (ι : ∀ i, R.X (l i) ⟶ Y) (π : ∀ i, Y ⟶ R.X (l i)),
    (∀ i, ι i ≫ π i = 𝟙 (R.X (l i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
      ∑ i, π i ≫ ι i = 𝟙 Y

end Generates

end Realization

end FSymbol
