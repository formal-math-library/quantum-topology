/-
Comparison of piecewise affine functions with the same zeros.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Piecewise affine functions with the same zeros are comparable

On a box a piecewise affine function is bounded by a multiple of any non-negative one whose zeros
are among its own: both are affine on the simplices of a common subdivision, and there the bound
needs to hold at the vertices only.

## Main results

* `DefectTQFT.exists_common_affine_subdivision`.
* `DefectTQFT.exists_le_mul_of_zero_imp`.
-/

open Set
open Geometry

namespace DefectTQFT

variable {n : ℕ}

/-- A box has a finite triangulation on whose simplices two given piecewise affine functions are
affine. -/
theorem exists_common_affine_subdivision {f g : (Fin n → ℝ) → ℝ} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) (l u : Fin n → ℝ) :
    ∃ T : SimplicialComplex ℝ (Fin n → ℝ), T.faces.Finite ∧ T.space = Icc l u ∧
      ∀ σ ∈ T.faces, (∃ a : (Fin n → ℝ) →ᵃ[ℝ] ℝ, EqOn f a (convexHull ℝ (σ : Set (Fin n → ℝ)))) ∧
        ∃ b : (Fin n → ℝ) →ᵃ[ℝ] ℝ, EqOn g b (convexHull ℝ (σ : Set (Fin n → ℝ))) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hg.exists_finset
  let D : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
    (A ×ˢ A).image (fun p => p.1 - p.2) ∪ (B ×ˢ B).image fun p => p.1 - p.2
  obtain ⟨T, hT, hsp, hsign⟩ := SimplicialComplex.exists_space_eq_Icc l u D.finite_toSet
  refine ⟨T, hT, hsp, fun σ hσ => ?_⟩
  have key : ∀ (f : (Fin n → ℝ) → ℝ) (A : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)), Continuous f →
      (∀ x, ∃ a ∈ A, f x = a x) → (∀ a ∈ A, ∀ b ∈ A, a - b ∈ D) →
      ∃ a : (Fin n → ℝ) →ᵃ[ℝ] ℝ, EqOn f a (convexHull ℝ (σ : Set (Fin n → ℝ))) := by
    intro f A hfc hA hD
    obtain ⟨G, hG, hEq⟩ := SimplicialComplex.eqOn_convexHull_of_sameSign
      (f := fun x (_ : Unit) => f x) (T.nonempty_of_mem_faces hσ)
      (continuousOn_pi.2 fun _ => hfc.continuousOn)
      (A := A.image fun a => AffineMap.pi fun _ : Unit => a)
      (fun x _ => by
        obtain ⟨a, ha, hfa⟩ := hA x
        exact ⟨_, Finset.mem_image_of_mem _ ha, funext fun _ => hfa⟩)
      (fun P hP Q hQ w => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hP
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hQ
        refine (hsign σ hσ _ (hD a ha b hb)).elim (fun h => Or.inr fun v hv => ?_)
          fun h => Or.inl fun v hv => ?_
        all_goals simpa [sub_nonneg, sub_nonpos] using h v (subset_convexHull ℝ _ hv))
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨a, fun x hx => congrFun (hEq hx) ()⟩
  exact ⟨key f A hf.continuous hA fun a ha b hb => Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(a, b), Finset.mk_mem_product ha hb, rfl⟩),
    key g B hg.continuous hB fun a ha b hb => Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(a, b), Finset.mk_mem_product ha hb, rfl⟩)⟩

/-- On a box, a piecewise affine function that vanishes wherever a non-negative one does is at
most a positive multiple of it. -/
theorem exists_le_mul_of_zero_imp {f g : (Fin n → ℝ) → ℝ} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) {l u : Fin n → ℝ} (hg0 : ∀ x ∈ Icc l u, 0 ≤ g x)
    (hz : ∀ x ∈ Icc l u, g x = 0 → f x = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc l u, f x ≤ M * g x := by
  classical
  obtain ⟨T, hT, hsp, haff⟩ := exists_common_affine_subdivision hf hg l u
  let V : Finset (Fin n → ℝ) := hT.toFinset.biUnion fun σ => σ
  let M : ℝ := 1 + ∑ v ∈ V, |f v / g v|
  have hMpos : 0 < M := by positivity
  refine ⟨M, hMpos, fun x hx => ?_⟩
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 (hsp.symm ▸ hx)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := haff σ hσ
  have hv : ∀ v ∈ σ, a v ≤ M * b v := fun v hv => by
    have hvs : v ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) := subset_convexHull ℝ _ hv
    have hvb : v ∈ Icc l u := hsp ▸ SimplicialComplex.mem_space_iff.2 ⟨σ, hσ, hvs⟩
    rw [← ha hvs, ← hb hvs]
    rcases (hg0 v hvb).eq_or_lt with h | h
    · rw [hz v hvb h.symm, ← h, mul_zero]
    · have hvV : v ∈ V := Finset.mem_biUnion.2 ⟨σ, hT.mem_toFinset.2 hσ, hv⟩
      have h1 : f v / g v ≤ M := by
        have := Finset.single_le_sum (f := fun v => |f v / g v|) (fun _ _ => abs_nonneg _) hvV
        exact (le_abs_self _).trans (this.trans (le_add_of_nonneg_left zero_le_one))
      exact (div_le_iff₀ h).1 h1
  have hconv : Convex ℝ {y | (a - M • b) y ≤ 0} := (convex_Iic (0 : ℝ)).affine_preimage _
  have := convexHull_min (fun v hv' => by simpa [sub_nonpos] using hv v hv') hconv hxσ
  rw [ha hxσ, hb hxσ]
  simpa [sub_nonpos] using this

end DefectTQFT
