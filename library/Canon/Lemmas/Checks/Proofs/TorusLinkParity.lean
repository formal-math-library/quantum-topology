/-
The triply graded homology of a torus link lives in even homological degrees.
-/
import Canon.Lemmas.Soergel.LinkInvariance
import Canon.Soergel.Rouquier.Proofs.TorusLinks

/-!
# The parity of the triply graded homology of torus links

Corollary 1.4 of Hogancamp and Mellit, for the homology of the link: it is supported in even
homological degrees, up to the shift that the homology of a link leaves open.

## Main results

* `Checks.SoergelLinkHomology.exists_shift_linearEquiv_HHH`: a triply graded homology of a link is,
  up to a shift, that of every braid that closes to the link, not only of one such braid.
* `Checks.SoergelLinkHomology.exists_subsingleton_of_odd`: the corollary.
-/

open scoped Manifold

namespace Checks.SoergelLinkHomology

open Soergel

variable {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A triply graded homology of a link is, up to a shift of the three gradings, the homology of the
Rouquier complex of every braid word whose braid closes to the link. -/
theorem exists_shift_linearEquiv_HHH {k : Type} [CommRing k] {H : ℤ → ℤ → ℤ → Type}
    [∀ i j l, AddCommGroup (H i j l)] [∀ i j l, Module k (H i j l)] (h : IsLinkHomology k L H)
    {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (H i j l ≃ₗ[k] HHH (rouquierHM k n w) (i + a) (j + b) (l + c)) := by
  obtain ⟨n₀, w₀, a₀, b₀, c₀, hL₀, e₀⟩ := h
  obtain ⟨n₁, w₁, a₁, b₁, c₁, hL₁, e₁⟩ := TorusAssembly.isLinkHomology_HHH_rouquierHM k w hL
  obtain ⟨a, b, c, e⟩ := exists_shift_HHH_of_isClosure k w₀ w₁ hL₀ hL₁
  refine ⟨a₀ + a - a₁, b₀ + b - b₁, c₀ + c - c₁, fun i j l => ?_⟩
  obtain ⟨f⟩ := e₀ i j l
  obtain ⟨g⟩ := e (i + a₀) (j + b₀) (l + c₀)
  obtain ⟨f₁⟩ := e₁ (i + (a₀ + a - a₁)) (j + (b₀ + b - b₁)) (l + (c₀ + c - c₁))
  rw [show i + (a₀ + a - a₁) + a₁ = i + a₀ + a by ring,
    show j + (b₀ + b - b₁) + b₁ = j + b₀ + b by ring,
    show l + (c₀ + c - c₁) + c₁ = l + c₀ + c by ring] at f₁
  exact ⟨(f.trans g).trans f₁.symm⟩

/-- **The parity of torus links** (Hogancamp and Mellit, Corollary 1.4): up to a shift, the triply
graded homology of the torus link `T(p, q)` for `p, q ≥ 0`, the closure of the braid `X_{p,q}`, is
supported in even homological degrees. -/
theorem exists_subsingleton_of_odd {p q : ℕ} (hL : Braid.IsClosure (Braid.blockCrossing p q) L)
    {H : ℤ → ℤ → ℤ → Type} [∀ i j l, AddCommGroup (H i j l)] [∀ i j l, Module ℤ (H i j l)]
    (h : IsLinkHomology ℤ L H) :
    ∃ s : ℤ, ∀ i j l : ℤ, Odd (l + s) → Subsingleton (H i j l) := by
  obtain ⟨w, hw, -⟩ := exists_word_blockCrossing_int p q
  obtain ⟨a, b, c, e⟩ := exists_shift_linearEquiv_HHH h w (hw ▸ hL)
  refine ⟨c, fun i j l hl => ?_⟩
  obtain ⟨f⟩ := e i j l
  have := (finrank_HHH_rouquierHM_blockCrossing_proved p q w hw).2.1 (i + a) (j + b) (l + c) hl
  exact f.toEquiv.subsingleton

end Checks.SoergelLinkHomology
