/-
The lowest degree of a graded space of 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.GradedAdjunctionFinite
import Canon.Lemmas.KacMoody.Spanning.EndoFDRec

/-!
# The lowest degree of a graded space of 2-morphisms

In a graded bicategory, write `Grading.VanishBelow f g N` when no nonzero 2-morphism `f ⟶ g` is
homogeneous of a degree below `N`.  When the bicategory is linear over `k`, write
`Grading.IsLowest k f g N` when moreover those of degree `N` are the multiples of one of them,
which may be zero, by scalars in `k`.  Both properties are helpers for proofs: they bound the graded
spaces of 2-morphisms between products of the generators of a Kac–Moody 2-category.

* `Grading.vanishBelow_of_sum_comp_eq_id`, `Grading.isLowest_of_sum_comp_eq_id`: when the
  identity 2-morphism of `f` is a finite sum of 2-morphisms `s t ≫ s' t` through 1-morphisms
  `g t` with every `s t` homogeneous, the two properties pass from the `g t` to `f`; for
  `IsLowest` one index `t₀` carries the lowest degree and the others lie strictly above it.
  The forms of the second with one summand `σ ≫ σ'` set apart are
  `Grading.isLowest_of_comp_add_sum_comp_eq_id_left` and
  `Grading.isLowest_of_comp_add_sum_comp_eq_id_right`.
* `Grading.isLowest_homEquiv₂_iff`, `Grading.isLowest_homEquiv₁_iff`: the property passes along
  the two bijections of an adjunction with homogeneous unit and counit of opposite degrees.
-/

namespace CategoryTheory.Bicategory.Grading

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c d : B}

/-- `VanishBelow f g N`: no nonzero 2-morphism `f ⟶ g` is homogeneous of a degree below `N`. -/
def VanishBelow (f g : a ⟶ b) (N : ℤ) : Prop :=
  ∀ n < N, deg f g n = ⊥

/-- Vanishing below `N` gives vanishing below every `M ≤ N`. -/
theorem VanishBelow.mono {f g : a ⟶ b} {N M : ℤ} (h : VanishBelow f g N) (hM : M ≤ N) :
    VanishBelow f g M :=
  fun n hn => h n (lt_of_lt_of_le hn hM)

/-- A homogeneous 2-morphism of a degree below the bound is zero. -/
theorem VanishBelow.eq_zero {f g : a ⟶ b} {N n : ℤ} (h : VanishBelow f g N) (hn : n < N)
    {x : f ⟶ g} (hx : x ∈ deg f g n) : x = 0 := by
  rw [h n hn] at hx
  exact hx

/-- When the identity 2-morphism of `f` is a finite sum of 2-morphisms `s t ≫ s' t` with every
`s t` homogeneous of degree `d t`, every homogeneous 2-morphism `f ⟶ h` of degree `n` is the
sum of the composites of the `s t` with homogeneous 2-morphisms of degree `n - d t`. -/
theorem exists_eq_sum_comp_of_sum_comp_eq_id {f h : a ⟶ b} {ι : Type*} (T : Finset ι)
    (g : ι → (a ⟶ b)) (d : ι → ℤ) (s : ∀ t, f ⟶ g t) (s' : ∀ t, g t ⟶ f)
    (hs : ∀ t, s t ∈ deg f (g t) (d t)) (hsum : ∑ t ∈ T, s t ≫ s' t = 𝟙 f) {n : ℤ}
    {x : f ⟶ h} (hx : x ∈ deg f h n) :
    ∃ y : ∀ t, g t ⟶ h, (∀ t, y t ∈ deg (g t) h (n - d t)) ∧ x = ∑ t ∈ T, s t ≫ y t := by
  have e : x = ∑ t ∈ T, s t ≫ s' t ≫ x := by
    calc x = 𝟙 f ≫ x := (Category.id_comp x).symm
      _ = (∑ t ∈ T, s t ≫ s' t) ≫ x := by rw [hsum]
      _ = ∑ t ∈ T, s t ≫ s' t ≫ x := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun t _ => Category.assoc _ _ _
  rw [e] at hx
  obtain ⟨y, hy, e'⟩ := exists_homogeneous_of_sum_comp_mem T g d s hs (fun t => s' t ≫ x) hx
  exact ⟨y, hy, e.trans e'⟩

/-- Vanishing below a degree passes to `f` from the 1-morphisms `g t` when the identity
2-morphism of `f` is a finite sum of 2-morphisms `s t ≫ s' t` through the `g t`, with every
`s t` homogeneous of degree `d t`. -/
theorem vanishBelow_of_sum_comp_eq_id {f h : a ⟶ b} {ι : Type*} (T : Finset ι)
    (g : ι → (a ⟶ b)) (d : ι → ℤ) (s : ∀ t, f ⟶ g t) (s' : ∀ t, g t ⟶ f)
    (hs : ∀ t, s t ∈ deg f (g t) (d t)) (hsum : ∑ t ∈ T, s t ≫ s' t = 𝟙 f) {N : ℤ}
    (hv : ∀ t ∈ T, VanishBelow (g t) h (N - d t)) : VanishBelow f h N := by
  intro n hn
  refine (eq_bot_iff).2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_comp_of_sum_comp_eq_id T g d s s' hs hsum hx
  refine (AddSubgroup.mem_bot).2 (Finset.sum_eq_zero fun t ht => ?_)
  rw [(hv t ht).eq_zero (by omega) (hy t), Limits.comp_zero]

variable (k : Type*) [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]

/-- `IsLowest k f g N`: no nonzero 2-morphism `f ⟶ g` is homogeneous of a degree below `N`, and
those of degree `N` are the multiples of one of them by scalars in `k`.  That one may be zero: then
`N` is a lower bound of the degrees of the nonzero 2-morphisms, but not one of these degrees. -/
def IsLowest (f g : a ⟶ b) (N : ℤ) : Prop :=
  VanishBelow f g N ∧ ∃ x₀ ∈ deg f g N, ∀ x ∈ deg f g N, ∃ r : k, x = r • x₀

variable {k}

/-- The lowest degree passes to `f` from the 1-morphisms `g t` when the identity 2-morphism of
`f` is a finite sum of 2-morphisms `s t ≫ s' t` through the `g t`, with every `s t` homogeneous
of degree `d t`: one index `t₀` has the lowest degree `N - d t₀`, and for the other indices the
2-morphisms from `g t` vanish in the degrees up to `N - d t`. -/
theorem isLowest_of_sum_comp_eq_id {f h : a ⟶ b} {ι : Type*} (T : Finset ι)
    (g : ι → (a ⟶ b)) (d : ι → ℤ) (s : ∀ t, f ⟶ g t) (s' : ∀ t, g t ⟶ f)
    (hs : ∀ t, s t ∈ deg f (g t) (d t)) (hsum : ∑ t ∈ T, s t ≫ s' t = 𝟙 f) {N : ℤ} (t₀ : ι)
    (h₀ : IsLowest k (g t₀) h (N - d t₀))
    (hv : ∀ t ∈ T, t ≠ t₀ → VanishBelow (g t) h (N - d t + 1)) : IsLowest k f h N := by
  classical
  refine ⟨vanishBelow_of_sum_comp_eq_id T g d s s' hs hsum fun t ht => ?_, ?_⟩
  · by_cases e : t = t₀
    · subst e
      exact h₀.1
    · exact (hv t ht e).mono (by omega)
  · obtain ⟨x₀, hx₀, hgen⟩ := h₀.2
    refine ⟨s t₀ ≫ x₀, mem_of_eq (by ring) (comp_mem (hs t₀) hx₀), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := exists_eq_sum_comp_of_sum_comp_eq_id T g d s s' hs hsum hx
    have h1 : ∑ t ∈ T, s t ≫ y t = ∑ t ∈ T, if t = t₀ then s t₀ ≫ y t₀ else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      by_cases e : t = t₀
      · subst e
        rw [if_pos rfl]
      · rw [if_neg e, (hv t ht e).eq_zero (by omega) (hy t), Limits.comp_zero]
    rw [h1, Finset.sum_ite_eq' T t₀]
    obtain ⟨m, hm⟩ := hgen _ (hy t₀)
    by_cases ht₀ : t₀ ∈ T
    · exact ⟨m, by rw [if_pos ht₀, hm, Linear.comp_smul]⟩
    · exact ⟨0, by rw [if_neg ht₀, zero_smul]⟩

section TwoTerms

variable {f g e h : a ⟶ b} (σ : f ⟶ g) (σ' : g ⟶ f) {d₀ : ℤ} {ι : Type*} (T : Finset ι)
  {d : ι → ℤ} (s : ι → (f ⟶ e)) (s' : ι → (e ⟶ f))

/-- The lowest degree passes to `f` from `g` when the identity 2-morphism of `f` is the sum of
a 2-morphism `σ ≫ σ'` through `g` and of finitely many 2-morphisms `s t ≫ s' t` through `e`,
with `σ` and the `s t` homogeneous, and the 2-morphisms from `e` vanish in the degrees up to
`N - d t`. -/
theorem isLowest_of_comp_add_sum_comp_eq_id_left (hσ : σ ∈ deg f g d₀)
    (hs : ∀ t, s t ∈ deg f e (d t)) (hsum : σ ≫ σ' + ∑ t ∈ T, s t ≫ s' t = 𝟙 f) {N : ℤ}
    (hg : IsLowest k g h (N - d₀)) (he : ∀ t ∈ T, VanishBelow e h (N - d t + 1)) :
    IsLowest k f h N :=
  isLowest_of_sum_comp_eq_id (Finset.insertNone T) (fun o => o.elim g fun _ => e)
    (fun o => o.elim d₀ d) (fun o => match o with | none => σ | some t => s t)
    (fun o => match o with | none => σ' | some t => s' t)
    (fun o => match o with | none => hσ | some t => hs t)
    (by rw [Finset.sum_insertNone]; exact hsum) none hg
    (fun o ho hne => match o, ho, hne with
      | none, _, hne => absurd rfl hne
      | some t, ho, _ => he t (Finset.some_mem_insertNone.1 ho))

/-- The lowest degree passes to `f` from `e` when the identity 2-morphism of `f` is the sum of
a 2-morphism `σ ≫ σ'` through `g` and of finitely many 2-morphisms `s t ≫ s' t` through `e`,
with `σ` and the `s t` homogeneous: the index `t₀` has the lowest degree `N - d t₀`, the
2-morphisms from `g` vanish in the degrees up to `N - d₀`, and for the other indices `t` the
2-morphisms from `e` vanish in the degrees up to `N - d t`. -/
theorem isLowest_of_comp_add_sum_comp_eq_id_right (hσ : σ ∈ deg f g d₀)
    (hs : ∀ t, s t ∈ deg f e (d t)) (hsum : σ ≫ σ' + ∑ t ∈ T, s t ≫ s' t = 𝟙 f) {N : ℤ}
    (hg : VanishBelow g h (N - d₀ + 1)) (t₀ : ι) (he₀ : IsLowest k e h (N - d t₀))
    (he : ∀ t ∈ T, t ≠ t₀ → VanishBelow e h (N - d t + 1)) : IsLowest k f h N :=
  isLowest_of_sum_comp_eq_id (Finset.insertNone T) (fun o => o.elim g fun _ => e)
    (fun o => o.elim d₀ d) (fun o => match o with | none => σ | some t => s t)
    (fun o => match o with | none => σ' | some t => s' t)
    (fun o => match o with | none => hσ | some t => hs t)
    (by rw [Finset.sum_insertNone]; exact hsum) (some t₀) he₀
    (fun o ho hne => match o, ho, hne with
      | none, _, _ => hg
      | some t, ho, hne => he t (Finset.some_mem_insertNone.1 ho) fun e => hne (by rw [e]))

end TwoTerms

/-- The lowest degree passes along a linear map `φ` with a section `ψ`, when `ψ` raises the
degrees by `d` and `φ` lowers the degree `N + d` to `N`. -/
theorem IsLowest.of_retraction {a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (φ : (f ⟶ g) →ₗ[k] (f' ⟶ g')) (ψ : (f' ⟶ g') → (f ⟶ g)) (hφψ : ∀ x, φ (ψ x) = x) {d N : ℤ}
    (hψ : ∀ (n : ℤ) (x : f' ⟶ g'), x ∈ deg f' g' n → ψ x ∈ deg f g (n + d))
    (hφ : ∀ x : f ⟶ g, x ∈ deg f g (N + d) → φ x ∈ deg f' g' N)
    (H : IsLowest k f g (N + d)) : IsLowest k f' g' N := by
  refine ⟨fun n hn => (eq_bot_iff).2 fun x hx => ?_, ?_⟩
  · rw [AddSubgroup.mem_bot, ← hφψ x, H.1.eq_zero (by omega) (hψ n x hx), map_zero]
  · obtain ⟨x₀, hx₀, hgen⟩ := H.2
    refine ⟨φ x₀, hφ x₀ hx₀, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := hgen _ (hψ N x hx)
    exact ⟨r, by rw [← hφψ x, hr, map_smul]⟩

/-- The bijection `(f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)` of an adjunction `l ⊣ r` whose unit is
homogeneous of degree `u` raises the degrees by `u`. -/
theorem homEquiv₂_mem {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {u : ℤ}
    (hu : adj.unit ∈ deg (𝟙 b) (l ≫ r) u) {f : a ⟶ b} {h : a ⟶ c} {n : ℤ} {x : f ≫ l ⟶ h}
    (hx : x ∈ deg (f ≫ l) h n) : adj.homEquiv₂ x ∈ deg f (h ≫ r) (n + u) := by
  rw [Adjunction.homEquiv₂_apply]
  exact mem_of_eq (by ring) (comp_mem (rightUnitor_inv_mem f) (comp_mem (whiskerLeft_mem f hu)
    (comp_mem (associator_inv_mem f l r) (whiskerRight_mem r hx))))

/-- The bijection `(g ⟶ l ≫ h) ≃ (r ≫ g ⟶ h)` of an adjunction `l ⊣ r` whose counit is
homogeneous of degree `e` raises the degrees by `e`. -/
theorem homEquiv₁_mem {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {e : ℤ}
    (he : adj.counit ∈ deg (r ≫ l) (𝟙 c) e) {g : b ⟶ d} {h : c ⟶ d} {n : ℤ} {x : g ⟶ l ≫ h}
    (hx : x ∈ deg g (l ≫ h) n) : adj.homEquiv₁ x ∈ deg (r ≫ g) h (n + e) := by
  rw [Adjunction.homEquiv₁_apply]
  exact mem_of_eq (by ring) (comp_mem (whiskerLeft_mem r hx)
    (comp_mem (associator_inv_mem r l h) (comp_mem (whiskerRight_mem h he)
      (leftUnitor_hom_mem h))))

/-- The bijection `(r ≫ g ⟶ h) ≃ (g ⟶ l ≫ h)` of an adjunction `l ⊣ r` whose unit is
homogeneous of degree `u` raises the degrees by `u`. -/
theorem homEquiv₁_symm_mem {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {u : ℤ}
    (hu : adj.unit ∈ deg (𝟙 b) (l ≫ r) u) {g : b ⟶ d} {h : c ⟶ d} {n : ℤ} {x : r ≫ g ⟶ h}
    (hx : x ∈ deg (r ≫ g) h n) : adj.homEquiv₁.symm x ∈ deg g (l ≫ h) (n + u) := by
  rw [Adjunction.homEquiv₁_symm_apply]
  exact mem_of_eq (by ring) (comp_mem (leftUnitor_inv_mem g)
    (comp_mem (whiskerRight_mem g hu) (comp_mem (associator_hom_mem l r g)
      (whiskerLeft_mem l hx))))

/-- The lowest degree of the 2-morphisms `f ≫ l ⟶ h` is that of the 2-morphisms `f ⟶ h ≫ r`
shifted by `e`, for an adjunction `l ⊣ r` whose counit is homogeneous of degree `e` and whose
unit is homogeneous of degree `-e`. -/
theorem isLowest_homEquiv₂_iff [BicategoryLinear k B] {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)
    {e : ℤ} (hu : adj.unit ∈ deg (𝟙 b) (l ≫ r) (-e)) (he : adj.counit ∈ deg (r ≫ l) (𝟙 c) e)
    {f : a ⟶ b} {h : a ⟶ c} {N : ℤ} :
    IsLowest k (f ≫ l) h (N + e) ↔ IsLowest k f (h ≫ r) N := by
  have hlin : IsLinearMap k (adj.homEquiv₂ : (f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)) :=
    { map_add := homEquiv₂_add adj
      map_smul := fun t x => by
        simp only [Adjunction.homEquiv₂_apply, BicategoryLinear.smul_whiskerRight,
          Linear.comp_smul] }
  let E := adj.homEquiv₂.toLinearEquiv hlin
  exact ⟨IsLowest.of_retraction E.toLinearMap E.symm E.apply_symm_apply
      (fun _ _ hx => homEquiv₂_symm_mem adj he hx)
      fun _ hx => mem_of_eq (by ring) (homEquiv₂_mem adj hu hx),
    fun H => IsLowest.of_retraction (d := -e) E.symm.toLinearMap E E.symm_apply_apply
      (fun _ _ hx => homEquiv₂_mem adj hu hx)
      (fun _ hx => mem_of_eq (by ring) (homEquiv₂_symm_mem adj he hx))
      (by rwa [add_neg_cancel_right])⟩

/-- The lowest degree of the 2-morphisms `r ≫ g ⟶ h` is that of the 2-morphisms `g ⟶ l ≫ h`
shifted by `e`, for an adjunction `l ⊣ r` whose counit is homogeneous of degree `e` and whose
unit is homogeneous of degree `-e`. -/
theorem isLowest_homEquiv₁_iff [BicategoryLinear k B] {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)
    {e : ℤ} (hu : adj.unit ∈ deg (𝟙 b) (l ≫ r) (-e)) (he : adj.counit ∈ deg (r ≫ l) (𝟙 c) e)
    {g : b ⟶ d} {h : c ⟶ d} {N : ℤ} :
    IsLowest k (r ≫ g) h (N + e) ↔ IsLowest k g (l ≫ h) N := by
  have hlin : IsLinearMap k (adj.homEquiv₁ : (g ⟶ l ≫ h) ≃ (r ≫ g ⟶ h)) :=
    { map_add := fun x y => by
        simp only [Adjunction.homEquiv₁_apply, LocallyPreadditive.whiskerLeft_add,
          Preadditive.add_comp]
      map_smul := fun t x => by
        simp only [Adjunction.homEquiv₁_apply, BicategoryLinear.whiskerLeft_smul,
          Linear.smul_comp] }
  let E := adj.homEquiv₁.toLinearEquiv hlin
  exact ⟨IsLowest.of_retraction E.symm.toLinearMap E E.symm_apply_apply
      (fun _ _ hx => homEquiv₁_mem adj he hx)
      fun _ hx => mem_of_eq (by ring) (homEquiv₁_symm_mem adj hu hx),
    fun H => IsLowest.of_retraction (d := -e) E.toLinearMap E.symm E.apply_symm_apply
      (fun _ _ hx => homEquiv₁_symm_mem adj hu hx)
      (fun _ hx => mem_of_eq (by ring) (homEquiv₁_mem adj he hx))
      (by rwa [add_neg_cancel_right])⟩

end CategoryTheory.Bicategory.Grading
