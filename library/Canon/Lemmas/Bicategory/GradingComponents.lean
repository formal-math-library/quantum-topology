/-
Homogeneous components of the 2-morphisms of a graded bicategory.
-/
import Canon.Lemmas.Bicategory.Graded

/-!
# Homogeneous components of 2-morphisms

In a graded bicategory every 2-morphism has a component of each degree.  Hence the entries of an
inverse matrix of 2-morphisms are homogeneous if the entries of the matrix are.

## Main results

* `CategoryTheory.Bicategory.Grading.exists_homogeneous_component`
* `CategoryTheory.Bicategory.Grading.mem_deg_of_column`
* `CategoryTheory.Bicategory.Grading.mem_deg_of_row`
-/

universe u v w

open CategoryTheory Bicategory

/-- Every element `t` of a graded group has a component `t'` of degree `n`: homomorphisms of graded
groups that send `t` to a homogeneous element of the right degree do not distinguish them. -/
theorem DirectSum.IsInternal.exists_degree_component {M : Type u} [AddCommGroup M]
    {A : ℤ → AddSubgroup M} (hA : DirectSum.IsInternal A) (t : M) (n : ℤ) :
    ∃ t' ∈ A n, ∀ {N : Type u} [AddCommGroup N] {B : ℤ → AddSubgroup N} (φ : M →+ N) (e : ℤ),
      DirectSum.IsInternal B → (∀ m, ∀ x ∈ A m, φ x ∈ B (m + e)) → φ t ∈ B (n + e) →
        φ t' = φ t := by
  classical
  let := hA.chooseDecomposition
  refine ⟨decompose A t n, SetLike.coe_mem _, fun {N _ B} φ e hB hφ ht => ?_⟩
  let := hB.chooseDecomposition
  have key (x : M) : φ (decompose A x n) = decompose B (φ x) (n + e) := by
    induction x using DirectSum.Decomposition.inductionOn A with
    | zero => simp
    | homogeneous x =>
      rename_i i
      by_cases hi : i = n
      · subst hi
        rw [decompose_of_mem_same A x.2, decompose_of_mem_same B (hφ _ _ x.2)]
      · rw [decompose_of_mem_ne A x.2 hi, map_zero,
          decompose_of_mem_ne B (hφ _ _ x.2) fun h => hi (add_right_cancel h)]
    | add x y hx hy => simp [hx, hy]
  rw [key, decompose_of_mem_same B ht]

namespace CategoryTheory.Bicategory.Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- Every 2-morphism `η` has a component `θ` of degree `n`: homogeneous 2-morphisms whose composite
with `η` has the right degree have the same composite with `θ`. -/
theorem exists_homogeneous_component (Γ : Grading B) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (n : ℤ) :
    ∃ θ ∈ Γ.deg f g n,
      (∀ {h : a ⟶ b} {s : g ⟶ h} {e : ℤ}, s ∈ Γ.deg g h e → η ≫ s ∈ Γ.deg f h (n + e) →
        θ ≫ s = η ≫ s) ∧
      ∀ {h : a ⟶ b} {s : h ⟶ f} {e : ℤ}, s ∈ Γ.deg h f e → s ≫ η ∈ Γ.deg h g (n + e) →
        s ≫ θ = s ≫ η := by
  obtain ⟨θ, hθ, h1⟩ := (Γ.isInternal f g).exists_degree_component η n
  exact ⟨θ, hθ, fun {h s e} hs hη => h1 (Preadditive.rightComp f s) e (Γ.isInternal f h)
    (fun m x hx => Γ.comp_mem hx hs) hη, fun {h s e} hs hη => h1 (Preadditive.leftComp g s) e
      (Γ.isInternal h g) (fun m x hx => by rw [add_comm]; exact Γ.comp_mem hs hx) hη⟩

/-- Let the column of `σ : f ⟶ g` and `p t : f ⟶ o` have the inverse row of `ψ` and `q t`.  If `σ`
and the `p t` are homogeneous, so are the `q t`. -/
theorem mem_deg_of_column (Γ : Grading B) {a b : B} {f g o : a ⟶ b} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ : f ⟶ g} {ψ : g ⟶ f} {p : ι → (f ⟶ o)} {q : ι → (o ⟶ f)} {e : ι → ℤ}
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ∀ t, q t ≫ σ = 0)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 o else 0) (hσ : σ ∈ Γ.deg f g 0)
    (hp : ∀ t, p t ∈ Γ.deg f o (e t)) (t : ι) : q t ∈ Γ.deg o f (-e t) := by
  obtain ⟨θ, hθ, h4, -⟩ := Γ.exists_homogeneous_component (q t) (-e t)
  have h5 : θ ≫ σ = q t ≫ σ := h4 hσ (by rw [h2]; exact zero_mem _)
  have h6 (s : ι) : θ ≫ p s = q t ≫ p s := h4 (hp s) (by
    rw [h3]
    split_ifs with h
    · subst h
      exact mem_of_eq (by ring) (Γ.id_mem o)
    · exact zero_mem _)
  have h7 (η : o ⟶ f) : η = (η ≫ σ) ≫ ψ + ∑ s, (η ≫ p s) ≫ q s := by
    simp only [Category.assoc, ← Preadditive.comp_sum, ← Preadditive.comp_add, h1,
      Category.comp_id]
  rw [h7 (q t), ← h5]
  simp only [← h6]
  rwa [← h7 θ]

/-- Let the row of `σ : g ⟶ f` and `p t : o ⟶ f` have the inverse column of `ψ` and `q t`.  If `σ`
and the `p t` are homogeneous, so are the `q t`. -/
theorem mem_deg_of_row (Γ : Grading B) {a b : B} {f g o : a ⟶ b} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ : g ⟶ f} {ψ : f ⟶ g} {p : ι → (o ⟶ f)} {q : ι → (f ⟶ o)} {e : ι → ℤ}
    (h1 : ψ ≫ σ + ∑ t, q t ≫ p t = 𝟙 f) (h2 : ∀ t, σ ≫ q t = 0)
    (h3 : ∀ t s, p s ≫ q t = if t = s then 𝟙 o else 0) (hσ : σ ∈ Γ.deg g f 0)
    (hp : ∀ t, p t ∈ Γ.deg o f (e t)) (t : ι) : q t ∈ Γ.deg f o (-e t) := by
  obtain ⟨θ, hθ, -, h4⟩ := Γ.exists_homogeneous_component (q t) (-e t)
  have h5 : σ ≫ θ = σ ≫ q t := h4 hσ (by rw [h2]; exact zero_mem _)
  have h6 (s : ι) : p s ≫ θ = p s ≫ q t := h4 (hp s) (by
    rw [h3]
    split_ifs with h
    · subst h
      exact mem_of_eq (by ring) (Γ.id_mem o)
    · exact zero_mem _)
  have h7 (η : f ⟶ o) : η = ψ ≫ σ ≫ η + ∑ s, q s ≫ p s ≫ η := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← Preadditive.add_comp, h1,
      Category.id_comp]
  rw [h7 (q t), ← h5]
  simp only [← h6]
  rwa [← h7 θ]

/-- If the other entries of a column and of its inverse row are homogeneous, so is the entry `ψ` of
the inverse row. -/
theorem mem_deg_zero_of_column (Γ : Grading B) {a b : B} {f g o : a ⟶ b} {ι : Type*} [Fintype ι]
    {σ : f ⟶ g} {ψ : g ⟶ f} {p : ι → (f ⟶ o)} {q : ι → (o ⟶ f)} {e : ι → ℤ}
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ ∈ Γ.deg g g 0) (h3 : ∀ t, ψ ≫ p t = 0)
    (hσ : σ ∈ Γ.deg f g 0) (hp : ∀ t, p t ∈ Γ.deg f o (e t)) : ψ ∈ Γ.deg g f 0 := by
  obtain ⟨θ, hθ, h4, -⟩ := Γ.exists_homogeneous_component ψ 0
  have h5 : θ ≫ σ = ψ ≫ σ := h4 hσ h2
  have h6 (s : ι) : θ ≫ p s = ψ ≫ p s := h4 (hp s) (by rw [h3]; exact zero_mem _)
  have h7 (η : g ⟶ f) : η = (η ≫ σ) ≫ ψ + ∑ s, (η ≫ p s) ≫ q s := by
    simp only [Category.assoc, ← Preadditive.comp_sum, ← Preadditive.comp_add, h1,
      Category.comp_id]
  rw [h7 ψ, ← h5]
  simp only [← h6]
  rwa [← h7 θ]

end CategoryTheory.Bicategory.Grading
