/-
The twists and a transvection acting on the subgroups of the standard curves and on the pairs.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.CurveElements
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TailTransvection

/-!
# Twists on the subgroups of the standard curves

A twist of the chain moves two curves at most: it keeps the subgroups of the others, and on a
handle it does not meet it carries pairs to products of pairs, since read at that handle it is an
element behind, which carries inner elements to inner elements.  A transvection behind a curve
`c` keeps the subgroups of `c` and of its dual and changes the classes of two further curves.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_transvection_element`: the transvection.
* `FiniteTypeFoundations.JohnsonKernel.exists_admissible_twist`: the twists.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec blockTwist)
open TripleSystem (Curve dual)

variable {g n : ℕ} {G : Type*} [Group G]

/-- Moves keep the handles together. -/
theorem Moves.fst_congr {π : wordStabilizer (n + 2) →* G} {θ : wordStabilizer (n + 2)}
    {σ : Equiv.Perm (Curve (n + 2))} (hθ : Moves π θ σ) {c d : Curve (n + 2)} (h : c.1 = d.1) :
    (σ c).1 = (σ d).1 := by
  rcases TripleSystem.eq_or_eq_dual h with rfl | rfl
  · rfl
  · rw [hθ.apply_dual]; rfl

section Carried

variable (π : wordStabilizer (n + 2) →* G)

/-- The elements behind keep the subgroups of the two curves of the first handle. -/
theorem carries_tail {φ : wordStabilizer (n + 1)} (hφ : φ ∈ twistGroup (n + 1)) (b : Bool) :
    Carries π (tail (n + 1) φ) (0, b) (0, b) := by
  refine carries_of_eq (r := tail (n + 1) φ) (congrArg π ?_)
    (map_tail_twistGroup_mem_normalizer_pushKernel hφ)
  cases b
  · simp [curveLift, handleLift]
  · simp [curveLift, handleLift, (commute_tail_turn φ).eq]

end Carried

variable {π : wordStabilizer (n + 3) →* G}
variable (hπ : ∀ p h (hph : p + h ≤ n + 3), π (blockTwist p h hph) = 1)
  (hker : π.ker ≤ (homologyHom (n + 3)).ker) (hinner : ∀ θ w, Realises θ w → π θ = 1)
include hπ hker hinner

/-- **The transvection.** -/
theorem exists_transvection_element {c d e : Curve (n + 3)} (h1 : c.1 ≠ d.1) (h2 : d.1 ≠ e.1)
    (h3 : c.1 ≠ e.1) : ∃ (r : wordStabilizer (n + 3)) (u u' : ℤ), IsUnit u ∧
      Carries π r c c ∧ Carries π r (dual c) (dual c) ∧
      (∀ x ∈ [c, dual c, dual d, dual e], homologyHom (n + 3) r (curveClass x) = curveClass x) ∧
      homologyHom (n + 3) r (curveClass d) = curveClass d + u • curveClass (dual e) ∧
      homologyHom (n + 3) r (curveClass e) = curveClass e + u' • curveClass (dual d) := by
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 3) (by omega) ![c, d, e] (injective_fst_three h1 h2 h3)
  obtain ⟨φ, hφ, f1, f2, ffix⟩ := exists_transvection_twist n
  set T := tail (n + 2) φ
  have hc : σ c = ((0 : Fin (n + 3)), false) := hσ 0
  have hd : σ d = ((0 : Fin (n + 2)).succ, false) := hσ 1
  have he : σ e = ((1 : Fin (n + 2)).succ, false) := hσ 2
  have hc' : σ (dual c) = ((0 : Fin (n + 3)), true) := by rw [hθ.apply_dual, hc]; rfl
  have hd' : σ (dual d) = ((0 : Fin (n + 2)).succ, true) := by rw [hθ.apply_dual, hd]; rfl
  have he' : σ (dual e) = ((1 : Fin (n + 2)).succ, true) := by rw [hθ.apply_dual, he]; rfl
  have ht0 : ∀ b, homologyHom (n + 3) T (curveClass ((0 : Fin (n + 3)), b)) =
      curveClass ((0 : Fin (n + 3)), b) := fun b => by
    cases b
    · rw [curveClass_withHandle.1, homologyHom_tail, map_zero]
    · rw [curveClass_withHandle.2.1, homologyHom_tail, map_zero]
  have hts : ∀ (i : Fin (n + 2)) b, homologyHom (n + 3) T (curveClass (i.succ, b)) =
      behindVec (homologyHom (n + 2) φ (curveClass (i, b))) := fun i b => by
    rw [curveClass_withHandle.2.2, homologyHom_tail]; rfl
  have key : ∀ x, homologyHom (n + 3) T (curveClass (σ x)) = curveClass (σ x) →
      homologyHom (n + 3) (θ⁻¹ * T * θ) (curveClass x) = curveClass x := fun x hx => by
    obtain ⟨s, -, hs⟩ := hθ.exists_unit x
    rw [homologyHom_mul_apply, homologyHom_mul_apply, hs, map_zsmul, hx, ← hs]
    exact homologyHom_inv_eq rfl
  have key' : ∀ x y, homologyHom (n + 3) T (curveClass (σ x)) =
      curveClass (σ x) + curveClass (σ y) → ∃ u : ℤ, IsUnit u ∧
      homologyHom (n + 3) (θ⁻¹ * T * θ) (curveClass x) = curveClass x + u • curveClass y := by
    intro x y hxy
    obtain ⟨s, hs, hx⟩ := hθ.exists_unit x
    obtain ⟨s', hs', hy⟩ := hθ.inv.exists_unit (σ y)
    rw [show σ⁻¹ (σ y) = y from σ.symm_apply_apply y] at hy
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [homologyHom_mul_apply, homologyHom_mul_apply, hx, map_zsmul, hxy, smul_add, map_add,
      ← hx, homologyHom_inv_eq rfl, map_zsmul, hy, smul_smul]
  obtain ⟨u, hu, eu⟩ := key' d (dual e) (by
    rw [hd, he', hts]
    refine (congrArg behindVec f1).trans ?_
    rw [map_add]
    exact congrArg₂ _ (behindVec_curveClass ((0 : Fin (n + 2)), false))
      (behindVec_curveClass ((1 : Fin (n + 2)), true)))
  obtain ⟨u', -, eu'⟩ := key' e (dual d) (by
    rw [he, hd', hts]
    refine (congrArg behindVec f2).trans ?_
    rw [map_add]
    exact congrArg₂ _ (behindVec_curveClass ((1 : Fin (n + 2)), false))
      (behindVec_curveClass ((0 : Fin (n + 2)), true)))
  have hfix : ∀ i : Fin (n + 2), homologyHom (n + 3) T (curveClass (i.succ, true)) =
      curveClass (i.succ, true) := fun i => by
    rw [hts, show curveClass (i, true) = Pi.single (.inr i) (1 : ℤ) from rfl,
      ffix (.inr i) Sum.inr_ne_inl Sum.inr_ne_inl]
    exact behindVec_curveClass (i, true)
  have hcar : ∀ x b, σ x = ((0 : Fin (n + 3)), b) → Carries π (θ⁻¹ * T * θ) x x := fun x b hx => by
    have h := hθ.inv.carries_conj (x := T) (c := x) (by
      rw [inv_inv, hx]; exact carries_tail π hφ b)
    rwa [inv_inv] at h
  refine ⟨θ⁻¹ * T * θ, u, u', hu, hcar c _ hc, hcar _ _ hc', ?_, eu, eu'⟩
  intro x hx
  refine key x ?_
  fin_cases hx
  · rw [hc]; exact ht0 false
  · rw [hc']; exact ht0 true
  · rw [hd']; exact hfix 0
  · rw [he']; exact hfix 1

/-- **The twists of the chain** move two curves at most and keep the pairs of the other handles
among themselves. -/
theorem exists_admissible_twist
    (hval : ∀ θ : (homologyHom (n + 3)).ker, π θ = 1 → johnsonValue θ = 1)
    {x : wordStabilizer (n + 3)} (hx : (∃ i, x = alpha i ∨ x = beta i) ∨ ∃ k, x = gamma k)
    (k : ℤ) :
    ∃ c₁ c₂ : Curve (n + 3), c₁.1 ≠ c₂.1 ∧
      (∀ c, c ≠ c₁ → c ≠ c₂ → ∀ y ∈ curveSubgroup π c,
        π (x ^ k) * y * (π (x ^ k))⁻¹ ∈ curveSubgroup π c) ∧
      ∀ j, j ≠ c₁.1 → j ≠ c₂.1 → ∀ c : Curve (n + 3), c.1 ≠ j → ∀ y, IsPair π j c y →
        π (x ^ k) * y * (π (x ^ k))⁻¹ ∈
          Subgroup.closure {z | ∃ d : Curve (n + 3), d.1 ≠ j ∧ IsPair π j d z} := by
  have hJ := flip_mem_normalizer π hπ hker hinner
  obtain ⟨θ, σ, x₀, hθ, hx₀, rfl⟩ : ∃ θ σ x₀, Moves π θ σ ∧
      (x₀ = alpha 0 ∨ x₀ = (alpha 0)⁻¹ ∨ x₀ = gamma 0) ∧ x = θ * x₀ * θ⁻¹ := by
    obtain ⟨hA, hB, hC⟩ := exists_moves_twist (π := π) hπ hJ
    rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨θ, σ, h, -, e⟩ := hA i
      exact ⟨θ, σ, _, h, Or.inl rfl, e⟩
    · obtain ⟨θ, σ, h, -, e⟩ := hB i
      exact ⟨θ, σ, _, h, Or.inr (Or.inl rfl), e⟩
    · obtain ⟨θ, σ, h, -, -, e⟩ := hC i
      exact ⟨θ, σ, _, h, Or.inr (Or.inr rfl), e⟩
  rw [conj_zpow]
  have hkeep : ∀ c : Curve (n + 3), c ≠ (0, true) → c ≠ (1, true) → ∀ y ∈ curveSubgroup π c,
      π (x₀ ^ k) * y * (π (x₀ ^ k))⁻¹ ∈ curveSubgroup π c := by
    intro c c0 c1 y hy
    let S : Subgroup (wordStabilizer (n + 3)) :=
      { carrier := {z | Carries π z c c}
        one_mem' := by simp [Carries]
        mul_mem' := fun ha hb => Carries.mul ha hb
        inv_mem' := fun ha => Carries.inv ha }
    suffices h : x₀ ∈ S from Carries.conj_mem (show x₀ ^ k ∈ S from zpow_mem h k) hy
    rcases hx₀ with rfl | rfl | rfl
    exacts [carries_alpha c0, Carries.inv (carries_alpha c0),
      carries_gamma_zero hπ hinner c0 c1]
  have hlift : ∀ j : Fin (n + 3), 2 ≤ (j : ℕ) → ∃ φ : wordStabilizer (n + 2),
      x₀ ^ k * handleLift (n + 1) j = handleLift (n + 1) j * tail (n + 2) φ := by
    intro j hj
    let S : Subgroup (wordStabilizer (n + 3)) := (tail (n + 2)).range.comap
      (MulAut.conj (handleLift (n + 1) (j : ℕ))⁻¹).toMonoidHom
    suffices h : x₀ ∈ S by
      obtain ⟨φ, hφ⟩ := (show x₀ ^ k ∈ S from zpow_mem h k)
      refine ⟨φ, ?_⟩
      rw [hφ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    have mem : ∀ {y φ}, y * handleLift (n + 1) j = handleLift (n + 1) j * tail (n + 2) φ →
        y ∈ S := fun {y φ} h => ⟨φ, by simp [mul_assoc, h]⟩
    have hl : curveLift ((j, false) : Curve (n + 3)) = handleLift (n + 1) j := by simp [curveLift]
    have ha : alpha 0 ∈ S := by
      obtain ⟨φ, -, h⟩ := exists_alpha_zero_mul_curveLift (c := ((j, false) : Curve (n + 3)))
        (fun e => by simp only at e; rw [e] at hj; simp at hj)
      exact mem (hl ▸ h)
    rcases hx₀ with rfl | rfl | rfl
    · exact ha
    · exact inv_mem ha
    · obtain ⟨φ, -, h⟩ := exists_gamma_zero_mul_curveLift (c := ((j, false) : Curve (n + 3))) hj
      exact mem (hl ▸ h)
  refine ⟨σ (0, true), σ (1, true), hθ.fst_ne (by simp), fun c hc1 hc2 y hy => ?_,
    fun j hj1 hj2 c hc y hy => ?_⟩
  · have hc : ∀ z, c ≠ σ z → σ⁻¹ c ≠ z := fun z hz h => hz (by rw [← h]; simp)
    have h1 := (hθ.inv c).1.conj_mem hy
    have h2 := hkeep _ (hc _ hc1) (hc _ hc2) _ h1
    have h3 := (hθ (σ⁻¹ c)).1.conj_mem h2
    rw [show σ (σ⁻¹ c) = c from σ.apply_symm_apply c] at h3
    convert h3 using 1
    simp [mul_assoc]
  · set j' := (σ⁻¹ (j, false)).1 with hj'
    have hjσ : (σ (j', false)).1 = j := by
      rw [hθ.fst_congr (show ((j', false) : Curve (n + 3)).1 = (σ⁻¹ (j, false)).1 from rfl)]
      exact congrArg Prod.fst (σ.apply_symm_apply _)
    have h2 : 2 ≤ (j' : ℕ) := by
      have a : ∀ i, j ≠ (σ (i, true)).1 → j' ≠ i := fun i hi e => hi (by
        rw [← hjσ, e]; exact hθ.fst_congr rfl)
      have a0 : (j' : ℕ) ≠ 0 := fun e => a 0 hj1 (Fin.ext e)
      have a1 : (j' : ℕ) ≠ 1 := fun e => a 1 hj2 (Fin.ext (e.trans (Fin.val_one (n + 1)).symm))
      omega
    obtain ⟨φ, hφ⟩ := hlift j' h2
    obtain ⟨τ, hτ, hτ0⟩ := moves_handleLift (π := π) hπ j'
    obtain ⟨ι, -, hran, hp⟩ := exists_pairHom hπ hker hinner
    set ρ := θ * handleLift (n + 1) j' with hρ
    have hρm : Moves π ρ (σ * τ) := hθ.mul hτ
    have hρ0 : ((σ * τ) ((0 : Fin (n + 3)), false)).1 = j := by
      rw [Equiv.Perm.mul_apply, hτ0]; exact hjσ
    have hzero : ((σ * τ)⁻¹ (j, false)).1 = 0 := by
      rw [hρm.inv.fst_congr (c := ((j, false) : Curve (n + 3)))
        (d := (σ * τ) ((0 : Fin (n + 3)), false)) hρ0.symm]
      exact congrArg Prod.fst ((σ * τ).symm_apply_apply _)
    obtain ⟨a, ha⟩ := hy.conj_mem_range hπ hker hinner hval hp hρm.inv hc hzero
    obtain ⟨b, hb⟩ := hran φ a
    have hx : θ * x₀ ^ k * θ⁻¹ = ρ * tail (n + 2) φ * ρ⁻¹ := by
      rw [hρ, ← mul_inv_eq_iff_eq_mul.2 hφ.symm]
      group
    rw [hx, show π (ρ * tail (n + 2) φ * ρ⁻¹) * y * (π (ρ * tail (n + 2) φ * ρ⁻¹))⁻¹ =
      π ρ * ι b * (π ρ)⁻¹ by rw [hb, ha, map_mul, map_mul, map_inv]; group]
    let C : AddSubgroup (Vec (n + 2)) := Subgroup.toAddSubgroup'
      ((Subgroup.closure {z | ∃ d : Curve (n + 3), d.1 ≠ j ∧ IsPair π j d z}).comap
        ((MulAut.conj (π ρ)).toMonoidHom.comp ι))
    suffices h : b.toAdd ∈ C from h
    rw [pi_eq_sum_univ' b.toAdd]
    refine sum_mem fun i _ => zsmul_mem ?_ _
    obtain ⟨d, hd⟩ := exists_curveClass_eq i
    rw [hd, ← neg_mem_iff]
    obtain ⟨s, hs, h⟩ := (hp d).conj hρm
    rw [hρ0] at h
    have hne : ((σ * τ) (d.1.succ, d.2)).1 ≠ j :=
      hρ0 ▸ hρm.fst_ne (show ((d.1.succ, d.2) : Curve (n + 3)).1 ≠
        (((0 : Fin (n + 3)), false) : Curve (n + 3)).1 from Fin.succ_ne_zero _)
    have hm := Subgroup.subset_closure (G := G)
      (k := {z | ∃ d : Curve (n + 3), d.1 ≠ j ∧ IsPair π j d z}) ⟨_, hne, h⟩
    show π ρ * ι (Multiplicative.ofAdd (-curveClass d)) * (π ρ)⁻¹ ∈ Subgroup.closure _
    rcases Int.isUnit_iff.1 hs with rfl | rfl
    · rwa [zpow_one] at hm
    · rw [zpow_neg, zpow_one] at hm
      exact (Subgroup.inv_mem_iff _).1 hm

end FiniteTypeFoundations.JohnsonKernel

end
