/-
Moves of diagrams modulo the kernel of an algebra map.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove

/-!
# Moves modulo the kernel of an algebra map

A move above the colour sequences of a set holds in the image of an algebra map, if below those
sequences the kernel of the map consists of combinations that factor through elements with tops
in the set that the map kills.

## Main results

* `FloerLinks.Webster.RedKLR.IsMove.mem_map_of_mem_map`,
  `FloerLinks.Webster.RedKLR.IsMove.exists_map_sub_mem_map`: the two halves in the image.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v w

open Canon.KLR

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ : I →₀ ℕ} {A : Type w} [Ring A] [Algebra k A]
  (q : KLRAlgebra P μ →ₐ[k] A) {e₀ e₀' ψ : KLRAlgebra P μ}
  {X X' : Submodule k (KLRAlgebra P μ)} {s : Canon.KLR.Seq μ}

/-- Every diagram below `e₀` comes from one below `e₀'`, in the image. -/
theorem IsMove.exists_map_sub_mem_map (hs : IsMove e₀ e₀' ψ X X' s) (z : KLRAlgebra P μ) :
    ∃ z', q (e₀ * z * e P s) - q ψ * q (e₀' * z' * e P s) ∈ X.map q.toLinearMap := by
  obtain ⟨z', hz'⟩ := hs.exists_pre z
  exact ⟨z', _, hz', by simp [map_sub, map_mul]⟩

/-- **Only what is killed goes to what is killed, in the image**, if below the sequences of `S`
the kernel factors through killed elements with tops in `S` and the move holds above `S`. -/
theorem IsMove.mem_map_of_mem_map {S : Set (Canon.KLR.Seq μ)} {G : Set (KLRAlgebra P μ)}
    (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (hleft : ∀ x ∈ X, e₀ * x ∈ X)
    (hψ : e₀ * (ψ * e₀') = ψ * e₀') (hmove : ∀ t ∈ S, IsMove e₀ e₀' ψ X X' t)
    (hG : ∀ g ∈ G, q g = 0 ∧ ∃ t ∈ S, e P t * g = g)
    (hker : ∀ y, q y = 0 → ∀ t ∈ S,
      y * e P t ∈ Submodule.span k {z | ∃ r, ∃ g ∈ G, ∃ r', z = r * g * r' * e P t})
    (hs : s ∈ S) {z : KLRAlgebra P μ}
    (h : q (ψ * (e₀' * z * e P s)) ∈ X.map q.toLinearMap) :
    q (e₀' * z * e P s) ∈ X'.map q.toLinearMap := by
  obtain ⟨m, hm, hqm⟩ := h
  set w := e₀' * z * e P s with hw
  have hy : q (ψ * w - m) = 0 := by
    rw [map_sub, ← hqm, AlgHom.toLinearMap_apply, sub_self]
  have hwe : w * e P s = w := by rw [hw, mul_assoc, e_mul_self]
  have he : e₀ * (ψ * w) = ψ * w := by
    rw [hw, ← mul_assoc ψ, ← mul_assoc ψ, ← mul_assoc, ← mul_assoc, hψ]
  have hsplit : e₀ * (m * e P s) + e₀ * ((ψ * w - m) * e P s) = ψ * w := by
    rw [← mul_add, ← add_mul, add_sub_cancel, mul_assoc ψ, hwe, he]
  have hsup := (hmove s hs).sup hX G fun g hg => by
    obtain ⟨-, t, ht, htg⟩ := hG g hg
    exact ⟨t, hmove t ht, htg⟩
  have hmem : w ∈ X' ⊔ Submodule.span k
      {y | ∃ r, ∃ g ∈ G, ∃ r', y = e₀' * r * g * r' * e P s} := by
    refine hsup.mem_of_mem z ?_
    rw [← hsplit]
    refine add_mem (Submodule.mem_sup_left (hleft _ (hX m hm _))) (Submodule.mem_sup_right ?_)
    have hspan := hker _ hy s hs
    generalize (ψ * w - m) * e P s = u at hspan ⊢
    induction hspan using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, g, hg, r', rfl⟩ := hu
      exact Submodule.subset_span ⟨r, g, hg, r', by simp only [mul_assoc]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu
  obtain ⟨x, hx, y, hy', hxy⟩ := Submodule.mem_sup.1 hmem
  refine ⟨x, hx, ?_⟩
  have hqy : q y = 0 := by
    clear hxy hmem
    induction hy' using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, g, hg, r', rfl⟩ := hu
      rw [map_mul, map_mul, map_mul, (hG g hg).1, mul_zero, zero_mul, zero_mul]
    | zero => exact map_zero q
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul a u _ hu => rw [map_smul, hu, smul_zero]
  rw [AlgHom.toLinearMap_apply, ← hxy, map_add, hqy, add_zero]

end FloerLinks.Webster.RedKLR

end
