/-
Cocycles of degree one on simplicial sets.
-/
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Cocycles of degree one on simplicial sets

A function on the edges of a simplicial set is a cocycle if it is additive on triangles. On closed
edges it takes the same values after homotopic maps.

* `FactorizationHomology.AnnulusReversal.IsCocycle`: cocycles.
* `FactorizationHomology.AnnulusReversal.IsCocycle.eq_of_homotopic`: homotopic maps.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FactorizationHomology.AnnulusReversal

variable {A B : SSet.{0}} {f g : A ⟶ B} {G : Type*} [AddCommGroup G]

/-- Homotopic maps of simplicial sets. -/
def Homotopic (f g : A ⟶ B) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g

/-- What is the same at both ends of every edge is the same after homotopic maps. -/
theorem Homotopic.eq {α : Type*} {N : B _⦋0⦌ → α} (hN : ∀ e, N (B.δ 0 e) = N (B.δ 1 e))
    (h : Homotopic f g) (v : A _⦋0⦌) : N (f.app _ v) = N (g.app _ v) := by
  obtain ⟨H, rfl, rfl⟩ := h
  rw [← InfinityCat.δ_one_component, ← InfinityCat.δ_zero_component, hN]

/-- A cocycle of degree one: a function on edges that is additive on triangles. -/
def IsCocycle (c : A _⦋1⦌ → G) : Prop :=
  ∀ σ : A _⦋2⦌, c (A.δ 1 σ) = c (A.δ 2 σ) + c (A.δ 0 σ)

/-- A cocycle can be pulled back. -/
theorem IsCocycle.comp {c : B _⦋1⦌ → G} (hc : IsCocycle c) (f : A ⟶ B) :
    IsCocycle fun e => c (f.app _ e) := fun σ => by
  simp only [SSet.δ_naturality_apply, hc _]

/-- The faces of the two degenerate triangles on an edge. -/
theorem faces_degenerate (e : A _⦋1⦌) :
    A.δ 0 (A.σ 1 e) = A.σ 0 (A.δ 0 e) ∧ A.δ 1 (A.σ 1 e) = e ∧ A.δ 2 (A.σ 1 e) = e ∧
      A.δ 0 (A.σ 0 e) = e ∧ A.δ 1 (A.σ 0 e) = e ∧ A.δ 2 (A.σ 0 e) = A.σ 0 (A.δ 1 e) :=
  ⟨SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e, SSet.δ_comp_σ_self_apply 1 e,
    SSet.δ_comp_σ_succ_apply 1 e, SSet.δ_comp_σ_self_apply 0 e, SSet.δ_comp_σ_succ_apply 0 e,
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e⟩

/-- **Homotopic maps give the same values on closed edges.** -/
theorem IsCocycle.eq_of_homotopic {c : B _⦋1⦌ → G} (hc : IsCocycle c) (h : Homotopic f g)
    {e : A _⦋1⦌} (he : A.δ 0 e = A.δ 1 e) : c (f.app _ e) = c (g.app _ e) := by
  obtain ⟨H, rfl, rfl⟩ := h
  have hc' := hc.comp H
  set i : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))
  have k (a : A _⦋2⦌) (b : (Δ[1] : SSet.{0}) _⦋2⦌) (j : Fin 3) :
      (A ⊗ Δ[1]).δ j (a, b) = (A.δ j a, Δ[1].δ j b) := rfl
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := faces_degenerate e
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := faces_degenerate i
  have h₁ := hc' (A.σ 1 e, Δ[1].σ 0 i)
  have h₂ := hc' (A.σ 0 e, Δ[1].σ 1 i)
  rw [k, k, k, a₁, a₂, a₃, b₄, b₅, b₆] at h₁
  rw [k, k, k, a₄, a₅, a₆, b₁, b₂, b₃] at h₂
  have e₀ : SSet.ι₀.app (op ⦋1⦌) e = (e, Δ[1].σ 0 (Δ[1].δ 1 i)) := by
    rw [InfinityCat.stdSimplex_δ_one_id]
    rfl
  have e₁ : SSet.ι₁.app (op ⦋1⦌) e = (e, Δ[1].σ 0 (Δ[1].δ 0 i)) := by
    rw [InfinityCat.stdSimplex_δ_zero_id]
    rfl
  change c (H.app _ (SSet.ι₀.app _ e)) = c (H.app _ (SSet.ι₁.app _ e))
  rw [e₀, e₁]
  rw [he] at h₁
  exact add_right_cancel (h₁.symm.trans (h₂.trans (add_comm _ _)))

end FactorizationHomology.AnnulusReversal
