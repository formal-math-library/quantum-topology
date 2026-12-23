/-
Four points of the circle moved to the ends of the axes.
-/
import Canon.Lemmas.Jordan.Anticlockwise

/-!
# Four points of the circle

## Main results

* `BorderedFloer.exists_turn`
-/

open Set

namespace BorderedFloer

/-- **Four points of the circle** other than `1` are moved to the ends of the axes by a
homeomorphism that preserves the orientation and puts `1` between the last of them and the first. -/
theorem exists_turn {p : Fin 2 × Fin 2 → Circle} (hp : Function.Injective p) (hp1 : ∀ q, p q ≠ 1) :
    ∃ (ψ : Circle ≃ₜ Circle) (σ : Fin 4 ≃ Fin 2 × Fin 2), Jordan.IsTurn ψ ∧
      ψ 1 = Circle.exp (-(Real.pi / 4)) ∧ ∀ k, ψ (p (σ k)) = Circle.exp (k * (Real.pi / 2)) := by
  have hπ := Real.pi_pos
  have hex : ∀ q, ∃ t ∈ Ioo 0 (2 * Real.pi), Circle.exp t = p q := fun q => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (p q)
    obtain ⟨t, ht, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
    rw [hs] at he
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, he.symm⟩
    rintro rfl
    exact hp1 q (by simpa using he)
  choose t ht hte using hex
  have htinj : Function.Injective t := fun q q' h => hp (by rw [← hte, ← hte, h])
  have hcard : (Finset.univ.image t).card = 4 := by
    rw [Finset.card_image_of_injective _ htinj]
    rfl
  let α := (Finset.univ.image t).orderEmbOfFin hcard
  have hα : ∀ k, ∃ q, t q = α k := fun k => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard k)
    exact ⟨q, hq⟩
  choose τ hτ using hα
  have hτ' : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).2
    ⟨fun k k' h => α.injective (by rw [← hτ, ← hτ, h]), rfl⟩
  obtain ⟨φ, hφ, hφ0, hφα⟩ := Jordan.exists_orderIso_angles (α := α)
    (β := fun k : Fin 4 => Real.pi / 4 + k * (Real.pi / 2)) α.strictMono
    (fun i j hij => by
      have : ((i : ℕ) : ℝ) < j := by exact_mod_cast hij
      simp only
      nlinarith)
    (fun k => hτ k ▸ ht _) (fun k => by
      have h : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
      constructor
      · positivity
      · nlinarith)
  refine ⟨(Circle.homeomorphOfOrderIso φ hφ).trans
    (Homeomorph.mulLeft (Circle.exp (-(Real.pi / 4)))), Equiv.ofBijective τ hτ',
    Jordan.IsTurn.trans ⟨φ, hφ, Circle.homeomorphOfOrderIso_exp φ hφ⟩ (Jordan.isTurn_mulLeft _), ?_,
    fun k => ?_⟩
  · have h := Circle.homeomorphOfOrderIso_exp φ hφ 0
    rw [hφ0, Circle.exp_zero] at h
    simp [h]
  · have h := Circle.homeomorphOfOrderIso_exp φ hφ (α k)
    rw [hφα, ← hτ, hte] at h
    simp only [Homeomorph.trans_apply, Equiv.ofBijective_apply, h, Homeomorph.coe_mulLeft]
    rw [← Circle.exp_add]
    congr 1
    ring

end BorderedFloer
