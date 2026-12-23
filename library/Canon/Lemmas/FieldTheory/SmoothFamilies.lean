/-
Smooth families in convenient vector spaces and the maps that preserve them.
-/
import Canon.Lemmas.FieldTheory.SmoothBilinear
import Canon.Lemmas.LowDimensionalTopology.Boman.Theorem
import Canon.Lemmas.FurtherNotions.ConvenientFinite

/-!
# Smooth families in convenient vector spaces

A convenient vector space is a differentiable vector space: its smooth families over `ℝⁿ` are those
whose values under the linear forms are smooth.  A linear or bilinear map between such spaces takes
smooth families to smooth families exactly when it takes bounded sets to bounded sets.

## Main results

* `ConvenientCurves.isScalarlyBoundedMap_iff_contDiff`: linear maps.
* `ConvenientCurves.forall_image2_iff_contDiff`: bilinear maps.
-/

open Set
open scoped ContDiff

namespace ConvenientCurves

variable {V W Z ι κ μ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {φ : ι → V → ℝ} {ψ : κ → W → ℝ} {ζ : μ → Z → ℝ} {S : Set V} {T : Set W}

/-- **Bounded bilinear maps are the smooth ones**: they take smooth families over `ℝⁿ` to smooth
families. -/
theorem forall_image2_iff_contDiff (hS : IsConvenientOn φ S) (hT : IsConvenientOn ψ T)
    {m : V → W → Z}
    (hl : ∀ k, ∀ (r : ℝ), ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T,
      ζ k (m (r • x + x') y) = r * ζ k (m x y) + ζ k (m x' y))
    (hr : ∀ k, ∀ (r : ℝ), ∀ x ∈ S, ∀ y ∈ T, ∀ y' ∈ T,
      ζ k (m x (r • y + y')) = r * ζ k (m x y) + ζ k (m x y')) :
    (∀ A ⊆ S, IsScalarlyBounded φ A → ∀ B ⊆ T, IsScalarlyBounded ψ B →
      IsScalarlyBounded ζ (image2 m A B)) ↔
    ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → V) (v : EuclideanSpace ℝ (Fin n) → W),
      (∀ p, u p ∈ S) → (∀ i, ContDiff ℝ ∞ fun p => φ i (u p)) →
      (∀ p, v p ∈ T) → (∀ j, ContDiff ℝ ∞ fun p => ψ j (v p)) →
        ∀ k, ContDiff ℝ ∞ fun p => ζ k (m (u p) (v p)) := by
  have key (k) := forall_bounded_iff_forall_contDiff hS hT (b := fun x y => ζ k (m x y))
    (hl k) (hr k)
  refine ⟨fun h n u v hu hus hv hvs k => ?_, fun h A hA hAb B hB hBb k => ?_⟩
  · refine contDiffOn_univ.1 (LowDimensionalTopology.Boman.contDiffOn_of_curves isOpen_univ fun c hc _ => ?_)
    refine (key k).1 (fun A hA hAb B hB hBb => ?_) (fun t => u (c t)) (fun t => v (c t))
      (fun t => hu _) (fun i => (hus i).comp hc) (fun t => hv _) fun j => (hvs j).comp hc
    exact (h A hA hAb B hB hBb k).imp fun C hC x hx y hy => hC _ (mem_image2_of_mem hx hy)
  · have h3 := (key k).2 (fun u v hu hus hv hvs => ?_) A hA hAb B hB hBb
    · exact h3.imp fun C hC => by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hC x hx y hy
    · have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) => p 0 := by fun_prop
      have h1 := h 1 (fun p => u (p 0)) (fun p => v (p 0)) (fun p => hu _)
        (fun i => (hus i).comp h0) (fun p => hv _) (fun j => (hvs j).comp h0) k
      have h2 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        fun_prop
      simpa [Function.comp_def] using h1.comp h2

/-- **Bounded linear maps are the smooth ones**: they take smooth families over `ℝⁿ` to smooth
families. -/
theorem isScalarlyBoundedMap_iff_contDiff (hS : IsConvenientOn φ S) {f : V → Z}
    (hf : ∀ k, ∀ (r : ℝ), ∀ x ∈ S, ∀ x' ∈ S, ζ k (f (r • x + x')) = r * ζ k (f x) + ζ k (f x')) :
    IsScalarlyBoundedMap φ ζ S f ↔
    ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → V), (∀ p, u p ∈ S) →
      (∀ i, ContDiff ℝ ∞ fun p => φ i (u p)) → ∀ k, ContDiff ℝ ∞ fun p => ζ k (f (u p)) := by
  have hR : IsConvenientOn (fun φ : ({id} : Set (ℝ → ℝ)) => φ.1) univ :=
    FurtherNotions.ConvenientFinite.isConvenientOn (by simp) (by simp)
  have key := forall_image2_iff_contDiff (ζ := fun k (z : ℝ × Z) => z.1 * ζ k z.2)
    (m := fun x r => (r, f x)) hS hR
    (fun k r x hx x' hx' y _ => by simp only [hf k r x hx x' hx']; ring)
    (fun k r x _ y _ y' _ => by simp only [smul_eq_mul]; ring)
  constructor
  · intro h n u hu hus k
    have h1 := key.1 (fun A hA hAb B _ hBb k => ?_) n u (fun _ => 1) hu hus (fun _ => trivial)
      (fun _ => contDiff_const) k
    · simpa using h1
    · obtain ⟨C, hC⟩ := h A hA hAb k
      obtain ⟨C', hC'⟩ := hBb ⟨id, rfl⟩
      refine ⟨|C'| * |C|, ?_⟩
      rintro _ ⟨x, hx, r, hr, rfl⟩
      rw [abs_mul]
      exact mul_le_mul ((hC' r hr).trans (le_abs_self _))
        ((hC _ (mem_image_of_mem f hx)).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · intro h A hA hAb k
    have h1 := key.2 (fun n u v hu hus _ hvs k => (hvs ⟨id, rfl⟩).mul (h n u hu hus k)) A hA hAb {1}
      (subset_univ _) (fun φ => ⟨|φ.1 1|, by simp⟩) k
    refine h1.imp fun C hC => ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using hC _ (mem_image2_of_mem hx rfl)

end ConvenientCurves
