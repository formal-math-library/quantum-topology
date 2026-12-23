/-
The fundamental group of a Brieskorn homology sphere.
-/
import Mathlib.GroupTheory.PresentedGroup
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksGroup
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks

/-!
# The fundamental group of a Brieskorn homology sphere

The page that introduces the manifolds `Σ(p₀, p₁, p₂)` gives their fundamental groups by generators
and relations.  The presentation holds for the manifolds of `Manifold3.IsBrieskornManifold`.

## Main results

* `Checks.Brieskorn.nonempty_mulEquiv_fundamentalGroup`: the presentation.
-/

open Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Brieskorn

/-- The relations of the group: the generator `none` is central, the power `p i` of the generator
`i` is the power `-q i` of the central one, and the product of the three generators is trivial. -/
def relations (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) : Set (FreeGroup (Option (Fin 3))) :=
  (Set.range fun i => .of none * .of (some i) * (.of (some i) * .of none)⁻¹) ∪
    (Set.range fun i => .of (some i) ^ p i * .of none ^ q i) ∪
    {.of (some 0) * .of (some 1) * .of (some 2)}

variable {p : Fin 3 → ℕ} {q : Fin 3 → ℤ}

/-- A group with the universal property of the presentation is the presented group. -/
theorem nonempty_mulEquiv_presentedGroup {G : Type} [Group G] {z : G} {y : Fin 3 → G}
    (hr : ∀ i, Commute z (y i) ∧ y i ^ (p i : ℤ) * z ^ (-q i) = 1) (hy : y 0 * y 1 * y 2 = 1)
    (hc : Subgroup.closure (insert z (Set.range y)) = ⊤)
    (hl : ∀ (H : Type) [Group H] (w : H) (x : Fin 3 → H),
      (∀ i, Commute w (x i) ∧ x i ^ (p i : ℤ) * w ^ (-q i) = 1) → x 0 * x 1 * x 2 = 1 →
        ∃ φ : G →* H, φ z = w ∧ ∀ i, φ (y i) = x i) :
    Nonempty (PresentedGroup (relations p q) ≃* G) := by
  let f : Option (Fin 3) → G := fun i => i.elim z⁻¹ y
  have hf : ∀ r ∈ relations p q, FreeGroup.lift f r = 1 := by
    rintro r ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact (hr i).1.inv_left.eq
    · have := (hr i).2
      simpa [f] using this
    · simpa [f] using hy
  have h1 : ∀ r ∈ relations p q, PresentedGroup.mk (relations p q) r = 1 := fun r hr =>
    PresentedGroup.one_of_mem hr
  obtain ⟨φ, hz, hx⟩ := hl (PresentedGroup (relations p q)) (PresentedGroup.of none)⁻¹
    (fun i => PresentedGroup.of (some i)) (fun i => by
      have := h1 _ (.inl (.inl ⟨i, rfl⟩))
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at this
      exact ⟨(show Commute _ _ from this).inv_left,
        by simpa [PresentedGroup.of] using h1 _ (.inl (.inr ⟨i, rfl⟩))⟩)
    (by simpa [PresentedGroup.of] using h1 _ (.inr rfl))
  exact ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) φ
    (PresentedGroup.ext (by
      rintro (_ | i)
      · simp [f, hz]
      · simp [f, hx]))
    (MonoidHom.eq_of_eqOn_dense hc (by
      rintro g (rfl | ⟨i, rfl⟩)
      · simp [f, hz]
      · simp [f, hx]))⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The fundamental group of `Σ(p₀, p₁, p₂)`**, for integers `q` with `p₀ p₁ p₂ ∑ qᵢ / pᵢ = 1`:
there are such `q` exactly if the exponents are pairwise coprime. -/
theorem nonempty_mulEquiv_fundamentalGroup (h : IsBrieskornManifold p M o) (hp : ∀ i, 2 ≤ p i)
    (hq : (∏ i, p i : ℚ) * ∑ i, (q i : ℚ) / p i = 1) (x : M) :
    Nonempty (PresentedGroup (relations p q) ≃* FundamentalGroup M x) := by
  have hp0 : ∀ i, 0 < p i := fun i => by linarith [hp i]
  have hu : ∑ i, q i * brieskornWeight p i = 1 := by
    have h0 : ∀ i, (p i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp0 i).ne'
    have := h0 0; have := h0 1; have := h0 2
    rw [← Int.cast_inj (α := ℚ), Int.cast_one, ← hq]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, brieskornWeight]
    push_cast
    field_simp
  obtain ⟨-, F, hF, hrange, hor⟩ := h
  have : Nonempty M := ⟨x⟩
  obtain ⟨B⟩ := nonempty_seifertBlocks hu hp hrange hF hor
  obtain ⟨hc, x₀, z, y, P⟩ := B.exists_isPresentation (multiplicity_pos hp0)
  obtain ⟨e⟩ := nonempty_mulEquiv_presentedGroup P.relation P.prod_eq_one P.closure_eq_top P.lift
  exact ⟨e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x)⟩

end Checks.Brieskorn
