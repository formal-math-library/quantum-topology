/-
Homotopy equivalence of type D structures is an equivalence relation.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.TypeD
import Mathlib.Tactic.Abel

/-!
# The homotopy category of type D structures

Morphisms of type D structures compose, homotopy is an equivalence relation compatible with
composition, and so homotopy equivalence is an equivalence relation.

## Main results

* `BorderedFloer.TypeDStructure.boundary_mul`: the Leibniz rule for the boundary.
* `BorderedFloer.TypeDStructure.IsMorphism.mul`: composites of morphisms are morphisms.
* `BorderedFloer.TypeDStructure.IsHomotopyEquivalent.trans`: transitivity.
* `BorderedFloer.TypeDStructure.IsHomotopyEquivalent.of_equiv`: relabelled generators.
-/

namespace BorderedFloer

namespace TypeDStructure

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {N N' N'' : TypeDStructure D}

omit [Fintype I] [DecidableEq I] in
/-- In an algebra over the field with two elements an element is its own negative. -/
theorem matrix_add_self {G G' : Type*} (m : Matrix G G' A) : m + m = 0 := by
  ext x y
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  calc m x y + m x y = ((1 : ZMod 2) + 1) • m x y := by rw [add_smul, one_smul]
    _ = 0 := by rw [h, zero_smul]

/-- The boundary of a sum. -/
theorem boundary_add (f g : Matrix N.Gen N'.Gen A) :
    boundary N N' (f + g) = boundary N N' f + boundary N N' g := by
  simp only [boundary, Matrix.mul_add, Matrix.add_mul, Matrix.map_add D.d (map_add D.d)]
  abel

/-- The boundary is a derivation for composition. -/
theorem boundary_mul (f : Matrix N.Gen N'.Gen A) (g : Matrix N'.Gen N''.Gen A) :
    boundary N N'' (f * g) = boundary N N' f * g + f * boundary N' N'' g := by
  have hd : (f * g).map D.d = f.map D.d * g + f * g.map D.d := by
    ext x y
    simp [Matrix.mul_apply, map_sum, D.d_mul, Finset.sum_add_distrib]
  have h := matrix_add_self (f * (N'.δ * g))
  simp only [boundary, hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  calc _ = N.δ * (f * g) + f * (g * N''.δ) + (f.map D.d * g + f * g.map D.d) +
        (f * (N'.δ * g) + f * (N'.δ * g)) := by rw [h, add_zero]
    _ = _ := by abel

/-- A product of maps compatible with the idempotents is compatible. -/
theorem IsCompatible.mul {f : Matrix N.Gen N'.Gen A} {g : Matrix N'.Gen N''.Gen A}
    (hf : IsCompatible N N' f) (hg : IsCompatible N' N'' g) : IsCompatible N N'' (f * g) := by
  intro x y
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h₁ : D.ι (N.idem x) * f x z = f x z := by
    conv_lhs => rw [← hf x z, ← mul_assoc, ← mul_assoc, D.ι_mul_ι, if_pos rfl]
    exact hf x z
  have h₂ : g z y * D.ι (N''.idem y) = g z y := by
    conv_lhs => rw [← hg z y, mul_assoc, D.ι_mul_ι, if_pos rfl]
    exact hg z y
  rw [← mul_assoc, h₁, mul_assoc, h₂]

/-- A composite of morphisms is a morphism. -/
theorem IsMorphism.mul {f : Matrix N.Gen N'.Gen A} {g : Matrix N'.Gen N''.Gen A}
    (hf : IsMorphism N N' f) (hg : IsMorphism N' N'' g) : IsMorphism N N'' (f * g) :=
  ⟨hf.1.mul hg.1, by rw [boundary_mul, hf.2, hg.2, Matrix.zero_mul, Matrix.mul_zero, add_zero]⟩

/-- The identity is a unit on the left. -/
theorem identity_mul {f : Matrix N.Gen N'.Gen A} (hf : IsCompatible N N' f) :
    identity N * f = f := by
  ext x y : 1
  rw [identity, Matrix.diagonal_mul, ← hf x y, ← mul_assoc, ← mul_assoc, D.ι_mul_ι, if_pos rfl]

/-- The identity is a unit on the right. -/
theorem mul_identity {f : Matrix N.Gen N'.Gen A} (hf : IsCompatible N N' f) :
    f * identity N' = f := by
  ext x y : 1
  rw [identity, Matrix.mul_diagonal, ← hf x y, mul_assoc, D.ι_mul_ι, if_pos rfl]

/-- Homotopy is reflexive. -/
theorem IsHomotopic.refl (f : Matrix N.Gen N'.Gen A) : IsHomotopic N N' f f := by
  refine ⟨0, fun x y => by simp, ?_⟩
  rw [sub_self]
  ext x y
  simp [boundary]

/-- Homotopy is symmetric. -/
theorem IsHomotopic.symm {f g : Matrix N.Gen N'.Gen A} (h : IsHomotopic N N' f g) :
    IsHomotopic N N' g f := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [← e, ← neg_sub, neg_eq_iff_add_eq_zero, matrix_add_self]

/-- Homotopy is transitive. -/
theorem IsHomotopic.trans {f g l : Matrix N.Gen N'.Gen A} (h : IsHomotopic N N' f g)
    (h' : IsHomotopic N N' g l) : IsHomotopic N N' f l := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k + k', fun x y => ?_, ?_⟩
  · rw [Matrix.add_apply, mul_add, add_mul, hk x y, hk' x y]
  · rw [boundary_add, ← e, ← e']
    abel

/-- Composing with a morphism in front keeps homotopy. -/
theorem IsHomotopic.mul_left {f : Matrix N.Gen N'.Gen A} {g g' : Matrix N'.Gen N''.Gen A}
    (hf : IsMorphism N N' f) (h : IsHomotopic N' N'' g g') :
    IsHomotopic N N'' (f * g) (f * g') := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨f * k, hf.1.mul hk, by rw [boundary_mul, hf.2, Matrix.zero_mul, zero_add, ← e,
    Matrix.mul_sub]⟩

/-- Composing with a morphism behind keeps homotopy. -/
theorem IsHomotopic.mul_right {f f' : Matrix N.Gen N'.Gen A} {g : Matrix N'.Gen N''.Gen A}
    (h : IsHomotopic N N' f f') (hg : IsMorphism N' N'' g) :
    IsHomotopic N N'' (f * g) (f' * g) := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k * g, hk.mul hg.1, by rw [boundary_mul, hg.2, Matrix.mul_zero, add_zero, ← e,
    Matrix.sub_mul]⟩

/-- Homotopy equivalence is reflexive. -/
theorem IsHomotopyEquivalent.refl (N : TypeDStructure D) : N.IsHomotopyEquivalent N := by
  have e : identity N * identity N = identity N := identity_mul (isMorphism_identity N).1
  exact ⟨identity N, identity N, isMorphism_identity N, isMorphism_identity N,
    e.symm ▸ IsHomotopic.refl _, e.symm ▸ IsHomotopic.refl _⟩

/-- Homotopy equivalence is symmetric. -/
theorem IsHomotopyEquivalent.symm (h : N.IsHomotopyEquivalent N') : N'.IsHomotopyEquivalent N :=
  let ⟨f, g, hf, hg, e, e'⟩ := h
  ⟨g, f, hg, hf, e', e⟩

/-- Homotopy equivalence is transitive. -/
theorem IsHomotopyEquivalent.trans (h : N.IsHomotopyEquivalent N')
    (h' : N'.IsHomotopyEquivalent N'') : N.IsHomotopyEquivalent N'' := by
  obtain ⟨f, g, hf, hg, e, e'⟩ := h
  obtain ⟨f', g', hf', hg', d, d'⟩ := h'
  refine ⟨f * f', g' * g, hf.mul hf', hg'.mul hg, ?_, ?_⟩
  · have h₁ : f * f' * (g' * g) = f * (f' * g' * g) := by simp only [Matrix.mul_assoc]
    have h₂ : f * (identity N' * g) = f * g := by rw [identity_mul hg.1]
    rw [h₁]
    exact (((d.mul_right hg).mul_left hf).trans (h₂ ▸ IsHomotopic.refl _)).trans e
  · have h₁ : g' * g * (f * f') = g' * (g * f * f') := by simp only [Matrix.mul_assoc]
    have h₂ : g' * (identity N' * f') = g' * f' := by rw [identity_mul hf'.1]
    rw [h₁]
    exact (((e'.mul_right hf').mul_left hg').trans (h₂ ▸ IsHomotopic.refl _)).trans d'

/-- Structures that differ by the names of their generators only are homotopy equivalent. -/
theorem IsHomotopyEquivalent.of_equiv (e : N.Gen ≃ N'.Gen) (hi : ∀ x, N'.idem (e x) = N.idem x)
    (hδ : ∀ x y, N'.δ (e x) (e y) = N.δ x y) : N.IsHomotopyEquivalent N' := by
  classical
  let f : Matrix N.Gen N'.Gen A := Matrix.of fun x y => identity N' (e x) y
  let g : Matrix N'.Gen N.Gen A := Matrix.of fun y x => identity N' y (e x)
  have hn := isMorphism_identity N'
  have cf : IsCompatible N N' f := fun x y => by
    simpa [f, hi] using hn.1 (e x) y
  have cg : IsCompatible N' N g := fun y x => by
    simpa [g, hi] using hn.1 y (e x)
  have hδf : N.δ * f = Matrix.of fun x y => (N'.δ * identity N') (e x) y := by
    ext x y
    simp [f, Matrix.mul_apply, ← e.sum_comp, hδ]
  have hfδ : f * N'.δ = Matrix.of fun x y => (identity N' * N'.δ) (e x) y := rfl
  have hδg : N'.δ * g = Matrix.of fun y x => (N'.δ * identity N') y (e x) := rfl
  have hgδ : g * N.δ = Matrix.of fun y x => (identity N' * N'.δ) y (e x) := by
    ext x y
    simp [g, Matrix.mul_apply, ← e.sum_comp, hδ]
  refine ⟨f, g, ⟨cf, ?_⟩, ⟨cg, ?_⟩, ?_, ?_⟩
  · ext x y : 1
    rw [boundary, hδf, hfδ]
    exact congrFun (congrFun hn.2 (e x)) y
  · ext y x : 1
    rw [boundary, hδg, hgδ]
    exact congrFun (congrFun hn.2 y) (e x)
  · have h : f * g = identity N := by
      ext x y : 1
      have h' := congrFun (congrFun (identity_mul hn.1) (e x)) (e y)
      rw [show (f * g) x y = (identity N' * identity N') (e x) (e y) from rfl, h']
      simp [identity, Matrix.diagonal_apply, e.injective.eq_iff, hi]
    exact h ▸ IsHomotopic.refl _
  · have h : g * f = identity N' := by
      refine Eq.trans ?_ (identity_mul hn.1)
      ext x y
      simp [f, g, Matrix.mul_apply, ← e.sum_comp]
    exact h ▸ IsHomotopic.refl _

end TypeDStructure

end BorderedFloer
