import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Basic

/-!
# Functions of the least positive degree
-/

noncomputable section

universe u v w

namespace PositiveGradedBialgebra

variable {k : Type u} {H : Type v} {X : Type w} [Field k] [CommRing H] [Bialgebra k H]
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}

/-- Functions of the smallest positive degree are multiples of a generator. -/
theorem Generators.exists_smul_elem_eq {I : Type*} (G : Generators (k := k) 𝒜 I)
    (hA : IsPositiveGrading deg 𝒜) (hinj : Function.Injective G.degree) {i : I}
    (hi : 0 < deg (G.degree i)) (hmin : ∀ j, deg (G.degree i) ≤ deg (G.degree j)) {h : H}
    (hh : h ∈ 𝒜 (G.degree i)) : ∃ t : k, t • G.elem i = h := by
  have key (x : X) (hx : x ≠ 0) (hd : deg x < deg (G.degree i)) : 𝒜 x = ⊥ := by
    have := G.induction hA (fun y ↦ if y = 0 ∨ deg (G.degree i) ≤ deg y then ⊤ else ⊥) (by simp)
      (fun j ↦ by simp [hmin j]) (fun y z p hp q hq ↦ by
        by_cases hy : y = 0 ∨ deg (G.degree i) ≤ deg y
        · by_cases hz : z = 0 ∨ deg (G.degree i) ≤ deg z
          · rw [if_pos]
            · exact Submodule.mem_top
            rcases hy with rfl | hy
            · simpa using hz
            rcases hz with rfl | hz
            · simpa using Or.inr hy
            right; rw [map_add]; omega
          · rw [if_neg hz, Submodule.mem_bot] at hq
            rw [hq, mul_zero]; exact zero_mem _
        · rw [if_neg hy, Submodule.mem_bot] at hp
          rw [hp, zero_mul]; exact zero_mem _) x
    rw [if_neg fun h ↦ h.elim hx hd.not_ge] at this
    exact le_bot_iff.1 this
  have h₀ : decomposable 𝒜 (G.degree i) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨y, z, hyz, hy, hz, p, hp, q, hq, rfl⟩
    have hsum : deg y + deg z = deg (G.degree i) := by rw [← map_add, hyz]
    by_cases hyd : deg y < deg (G.degree i)
    · rw [key y hy hyd, Submodule.mem_bot] at hp
      rw [hp, zero_mul]
    · rw [key z hz (by omega), Submodule.mem_bot] at hq
      rw [hq, mul_zero]
  have h₁ := G.le_sup _ (G.degree_ne_zero i) hh
  rw [h₀, bot_sup_eq, show {j | G.degree j = G.degree i} = {i} from
    Set.ext fun j ↦ ⟨fun h ↦ hinj h, fun h ↦ congrArg _ h⟩, Set.image_singleton] at h₁
  exact Submodule.mem_span_singleton.1 h₁

end PositiveGradedBialgebra
