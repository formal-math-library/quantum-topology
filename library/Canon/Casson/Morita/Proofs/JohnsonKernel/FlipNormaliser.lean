/-
The flip normalises the image of the pushes acting trivially; a first bracket in two curves.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.CurveGroups
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerImage
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelGeneration
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushKernel

/-!
# The flip normalises the image of the pushes

Where the twists of blocks and the inner elements die, the conjugates of the pushes by the flip
of the first handle are pushes times inner elements of the handles behind. These commute with
each other and normalise the pushes, so the flip keeps the brackets; for the same reason the
bracket of the first pushes of the handles one and two lies in the subgroup of the curve `a 1`.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.flip_mem_normalizer`
* `FiniteTypeFoundations.JohnsonKernel.map_pushBracket_mem_curveSubgroup`
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA)
open MoritaCore (cl blockTwist)

variable {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 3) →* G)

/-- The images of the inner elements of the handles behind the first. -/
def innerImage : Subgroup G := (innerGroup (n + 2)).map (π.comp (tail (n + 2)))

variable (hπ : ∀ p h (hph : p + h ≤ n + 3), π (blockTwist p h hph) = 1)
include hπ

/-- The inner elements behind commute with each other. -/
theorem commute_innerImage {x y : G} (hx : x ∈ innerImage π) (hy : y ∈ innerImage π) :
    Commute x y := by
  obtain ⟨φ, ⟨v, hv⟩, rfl⟩ := hx
  obtain ⟨θ, ⟨w, hw⟩, rfl⟩ := hy
  exact commute_tail_realiser π hπ hw (by rw [homologyHom_realises hv]; rfl)

variable (hker : π.ker ≤ (homologyHom (n + 3)).ker)
  (hinner : ∀ θ w, Realises θ w → π θ = 1)
include hinner

/-- The pushes of the classes of the handle one are inner elements behind. -/
theorem front_pushes_mem_innerImage :
    π (front (n + 1) pushOneFactors.prod) ∈ innerImage π ∧
      π (front (n + 1) pushTurnedFactors.prod) ∈ innerImage π := by
  obtain ⟨-, -, -, b1, -, -, -, -⟩ := front_values (n := n + 1)
  have h : π (front (n + 1) pushOneFactors.prod) ∈ innerImage π := by
    rw [map_pushOneFactors_eq π hπ hinner]
    refine ⟨_, ?_, rfl⟩
    have := (inferInstance : (innerGroup (n + 2)).Normal).conj_mem _
      (inv_mem (mem_innerGroup.2 ⟨_, realises_handlePush (n + 1)⟩)) (alpha 0)⁻¹
    simpa using this
  refine ⟨h, ?_⟩
  obtain ⟨θ, hθ, e⟩ := h
  refine ⟨beta 0 * θ * (beta 0)⁻¹,
    (inferInstance : (innerGroup (n + 2)).Normal).conj_mem _ hθ _, ?_⟩
  simp only [pushTurnedFactors, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
    map_inv, b1, MonoidHom.comp_apply] at e ⊢
  rw [e, ← Fin.succ_zero_eq_one, ← (tail_alpha_beta _).2]

/-- **The conjugates of the pushes by the flip** are inner elements behind times pushes. -/
theorem flip_conj_pushGen_mem (a : Fin (n + 2) ⊕ Fin (n + 2)) :
    π (flip (n + 2)) * π (pushGen a) * (π (flip (n + 2)))⁻¹ ∈
      innerImage π ⊔ pushImage π := by
  set S := innerImage π ⊔ pushImage π
  obtain ⟨a0, -, b0, -, -, -, hA, hB⟩ := front_values (n := n + 1)
  obtain ⟨hone, hturned⟩ := front_pushes_mem_innerImage π hπ hinner
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n + 1)
  have hS : ∀ (φ : wordStabilizer (n + 2)) {x}, x ∈ S →
      π (tail (n + 2) φ) * x * (π (tail (n + 2) φ))⁻¹ ∈ S := fun φ x h => by
    suffices S ≤ S.comap (MulAut.conj (π (tail (n + 2) φ))).toMonoidHom from this h
    refine sup_le ?_ fun y hy => Subgroup.mem_sup_right
      ((Subgroup.mem_normalizer_iff.1 (map_tail_mem_normalizer π hπ φ) y).1 hy)
    rintro _ ⟨θ, hθ, rfl⟩
    exact Subgroup.mem_sup_left ⟨φ * θ * φ⁻¹,
      (inferInstance : (innerGroup (n + 2)).Normal).conj_mem _ hθ _, by simp⟩
  set J := π (flip (n + 2))
  have hB' : J * π (handlePushB (n + 1)) * J⁻¹ ∈ S := by
    have h := congrArg (π.comp (front (n + 1))) flip_conj_handlePushB
    simp only [MonoidHom.comp_apply, map_mul, map_inv, map_front_blockTwist π hπ, hB, a0, mul_one]
      at h
    have hJ : π (front (n + 1) flipFactors.prod) = J := by
      simp [J, turn, flipFactors, a0, b0, mul_assoc]
    rw [hJ, ← eq_mul_inv_iff_mul_eq] at h
    rw [h]
    have hα : π (alpha 0) ∈ S := Subgroup.mem_sup_right ⟨_, hx, rfl⟩
    exact mul_mem (mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_left hturned))
      (Subgroup.mem_sup_left hone)) (mul_mem hα hα))
      (inv_mem (Subgroup.mem_sup_right ⟨_, (hm 0 (Nat.zero_le _)).2, rfl⟩))
  have hc : ∀ φ : wordStabilizer (n + 2), Commute (π (tail (n + 2) φ)) J := fun φ =>
    ((commute_tail_turn φ).mul_right (commute_tail_turn φ)).map π
  have hA' : J * π (handlePushA (n + 1)) * J⁻¹ ∈ S := by
    have e : handlePushA (n + 1) =
        alpha 1 * handlePushB (n + 1) * (alpha 1)⁻¹ * (handlePushB (n + 1))⁻¹ := by
      rw [(window_conj_handlePush (n := n + 1)).1.2, mul_inv_cancel_right]
    have h := mul_mem (hS (alpha 0) hB') (inv_mem hB')
    rw [(tail_alpha_beta _).1, Fin.succ_zero_eq_one] at h
    have hc1 := hc (alpha 0)
    rw [(tail_alpha_beta _).1, Fin.succ_zero_eq_one] at hc1
    convert h using 1
    calc J * π (handlePushA (n + 1)) * J⁻¹
        = J * π (alpha 1) * π (handlePushB (n + 1)) * (J * π (alpha 1))⁻¹ *
            (J * π (handlePushB (n + 1)) * J⁻¹)⁻¹ := by rw [e]; simp only [map_mul, map_inv]; group
      _ = _ := by rw [← hc1.eq]; group
  have hstep : ∀ (k : Fin (n + 1)) {u : wordStabilizer (n + 3)}, J * π u * J⁻¹ ∈ S →
      J * π (exchange k.succ * u * (exchange k.succ)⁻¹) * J⁻¹ ∈ S := fun k u h => by
    have := hS (exchange k) h
    rw [tail_exchange_blockTwist.1] at this
    have hc1 := hc (exchange k)
    rw [tail_exchange_blockTwist.1] at hc1
    convert this using 1
    calc J * π (exchange k.succ * u * (exchange k.succ)⁻¹) * J⁻¹
        = J * π (exchange k.succ) * π u * (J * π (exchange k.succ))⁻¹ := by
          simp only [map_mul, map_inv]; group
      _ = _ := by rw [← hc1.eq]; group
  rcases a with k | k <;> induction k using Fin.induction with
  | zero => first | exact hA' | exact hB'
  | succ k ih =>
    simp only [pushGen, Sum.elim_inl, Sum.elim_inr, pushA_succ, pushB_succ] at ih ⊢
    exact hstep k ih

include hker in
/-- **The flip normalises the image of the pushes acting trivially.** -/
theorem flip_mem_normalizer :
    π (flip (n + 2)) ∈ Subgroup.normalizer (pushKernel π : Set G) := by
  set J := π (flip (n + 2)) with hJdef
  have hsq : J * J = 1 := by rw [hJdef, ← map_mul, turn_pow_four, hπ]
  have hIN : innerImage π ≤ Subgroup.normalizer (pushImage π : Set G) := by
    rintro _ ⟨θ, -, rfl⟩
    exact map_tail_mem_normalizer π hπ θ
  have hle : (bracketPairs (n + 1)).map π ≤
      (pushKernel π).comap (MulAut.conj J).toMonoidHom := by
    rw [bracketPairs, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    have hga := pushGen_mem (n := n + 1) a
    have hgb := pushGen_mem (n := n + 1) b
    set θ := flip (n + 2) * pushBracket (pushGen a) (pushGen b) * (flip (n + 2))⁻¹
    show J * π _ * J⁻¹ ∈ pushKernel π
    rw [show J * π (pushBracket (pushGen a) (pushGen b)) * J⁻¹ = π θ by simp [θ, J]]
    refine mem_pushKernel_of_homologyHom π hker ?_
      (by simp [θ, homologyHom_pushBracket hga hgb])
    have ha := flip_conj_pushGen_mem π hπ hinner a
    have hb := flip_conj_pushGen_mem π hπ hinner b
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hIN] at ha hb
    obtain ⟨i, hi, u, hu, ea⟩ := ha
    obtain ⟨j, hj, v, hv, eb⟩ := hb
    have hα : π (flip (n + 2)) * π (alpha 0) * (π (flip (n + 2)))⁻¹ = π (alpha 0) := by
      rw [((commute_turn_sq_alpha (n + 2)).map π).eq, mul_inv_cancel_right]
    have hθ : π θ = ⁅i * u, j * v⁆ *
        π (alpha 0) ^ (-2 * MoritaCore.omega (pushVec (pushGen a)) (pushVec (pushGen b))) := by
      show π (flip (n + 2) * _ * (flip (n + 2))⁻¹) = _
      simp only at ea eb
      generalize flip (n + 2) = F at ea eb hα ⊢
      rw [ea, eb, map_mul, map_mul, map_inv, pushBracket, map_mul, map_zpow,
        map_commutatorElement]
      conv_rhs => rw [← hα, conj_zpow]
      group
    rw [hθ]
    refine mul_mem ?_ (zpow_mem (Subgroup.mem_map_of_mem π alpha_push_mem_pushGroup.1) _)
    have hcomm := commute_innerImage π hπ hi hj
    have e : ⁅i * u, j * v⁆ = i * u * i⁻¹ * (i * j * (v * u⁻¹) * (i * j)⁻¹) *
        (j * v⁻¹ * j⁻¹) := by
      have h1 : i * j * i⁻¹ = j := by rw [hcomm.eq, mul_inv_cancel_right]
      conv_rhs => rw [show j * v⁻¹ * j⁻¹ = i * j * i⁻¹ * v⁻¹ * j⁻¹ by rw [h1]]
      group
    rw [e]
    have hN : ∀ {x y : G}, x ∈ innerImage π → y ∈ pushImage π → x * y * x⁻¹ ∈ pushImage π :=
      fun {x y} hx hy => (Subgroup.mem_normalizer_iff.1 (hIN hx) y).1 hy
    exact mul_mem (mul_mem (hN hi hu) (hN (mul_mem hi hj) (mul_mem hv (inv_mem hu))))
      (hN hj (inv_mem hv))
  have hmem : ∀ y ∈ pushKernel π, J * y * J⁻¹ ∈ pushKernel π := by
    rintro _ ⟨w, hw, rfl⟩
    exact hle (map_mem_bracketPairs π hπ hker hw.1 hw.2)
  refine Subgroup.mem_normalizer_iff.2 fun y => ⟨hmem y, fun hy => ?_⟩
  have := hmem _ hy
  rwa [show J * (J * y * J⁻¹) * J⁻¹ = J * J * y * (J * J)⁻¹ by group, hsq, one_mul, inv_one,
    mul_one] at this

include hker in
/-- **The bracket of the first pushes of the handles one and two** lies in the subgroup of
`a 1`. -/
theorem map_pushBracket_mem_curveSubgroup :
    π (pushBracket (pushA 0) (pushA 1)) ∈ curveSubgroup π (1, false) := by
  set E := exchange (0 : Fin (n + 2))
  set T := tail (n + 2) (handlePushA n)
  obtain ⟨a0, -, -, -, hg, he, -, -⟩ := front_values (n := n + 1)
  obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n + 1)
  obtain ⟨hx', hm'⟩ := alpha_push_mem_pushGroup (n := n)
  let C : Subgroup G := (π.comp (tail (n + 2))).range ⊓ Subgroup.centralizer {π T}
  have hC : ∀ φ, Commute (π (tail (n + 2) φ)) (π T) → π (tail (n + 2) φ) ∈ C := fun φ h =>
    ⟨⟨φ, rfl⟩, Subgroup.mem_centralizer_iff.2 fun _ hy => hy ▸ h.eq.symm⟩
  have hCN : C ≤ Subgroup.normalizer (pushImage π : Set G) := by
    rintro _ ⟨⟨φ, rfl⟩, -⟩
    exact map_tail_mem_normalizer π hπ φ
  have hα : π (tail (n + 2) (alpha 0)) ∈ C :=
    hC _ (((commute_alpha_of_mem_pushGroup (hm' 0 (Nat.zero_le _)).1).map _).map π)
  have hone : π (front (n + 1) pushOneFactors.prod) ∈ C := by
    rw [map_pushOneFactors_eq π hπ hinner, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
    refine mul_mem (mul_mem (inv_mem hα) ?_) hα
    rw [map_inv, map_inv]
    refine inv_mem (hC _ (commute_tail_realiser π hπ (realises_handlePush (n + 1)) ?_).symm)
    have hcl : cl (genA (0 : Fin (n + 2))) = classA (n + 1) := by
      ext a
      rcases a with i | i <;> induction i using Fin.cases <;>
        simp [withHandle, genA, Fin.succ_ne_zero]
    have hfix : homologyHom (n + 2) (handlePushA n) (classA (n + 1)) = classA (n + 1) :=
      (homologyHom_pushGroup (hm' 0 (Nat.zero_le _)).1).1
    rw [MoritaCore.cl_inv, map_neg, hcl, hfix]
  have hX : π (front (n + 1) (handlePush 1 * alpha 0)) ∈ pushImage π := by
    rw [map_front_push_eq π hπ]
    have mA : π (handlePushA (n + 1)) ∈ pushImage π := ⟨_, (hm 0 (Nat.zero_le _)).1, rfl⟩
    have mB : π (handlePushB (n + 1)) ∈ pushImage π := ⟨_, (hm 0 (Nat.zero_le _)).2, rfl⟩
    exact mul_mem (mul_mem ⟨_, hx, rfl⟩
      (mul_mem (mul_mem (mul_mem (inv_mem mB) (inv_mem mA)) mB) mA)) ⟨_, hx, rfl⟩
  have hgen : π (E⁻¹ * pushA 0 * E) ∈ C ⊔ pushImage π := by
    have e1 : E⁻¹ * pushA 0 * E = E⁻¹ * gamma 0 * E * alpha 0 := by
      rw [pushA_zero, handlePushA_eq]
      simp only [E, mul_assoc]
      rw [(exchange_mul_first (n + 1)).1]
    have hg' : π (gamma (0 : Fin (n + 2))) ∈ C ⊔ pushImage π := by
      rw [show gamma (0 : Fin (n + 2)) = handlePushA (n + 1) * (alpha 1)⁻¹ by
        rw [handlePushA_eq, mul_inv_cancel_right], map_mul, map_inv, (alpha_turn_one (n + 1)).1]
      exact mul_mem (Subgroup.mem_sup_right ⟨_, (hm 0 (Nat.zero_le _)).1, rfl⟩)
        (inv_mem (Subgroup.mem_sup_left hα))
    rw [e1, map_mul]
    refine mul_mem ?_ (Subgroup.mem_sup_right ⟨_, hx, rfl⟩)
    have h := congrArg (π.comp (front (n + 1))) exchange_inv_conj_gamma_pushes
    simp only [MonoidHom.comp_apply, map_mul, map_inv, map_front_blockTwist π hπ, he, hg, a0,
      inv_one, mul_one, one_mul] at h hX
    simp only [E, map_mul, map_inv]
    rw [h]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_right hX)) (Subgroup.mem_sup_left hone)) hg'
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hCN] at hgen
  obtain ⟨c, hc, u, hu, e0⟩ := hgen
  have hcT : c * π T * c⁻¹ = π T := by
    rw [← Subgroup.mem_centralizer_iff.1 hc.2 _ rfl, mul_inv_cancel_right]
  have hEsq : π E * π E = 1 := by
    have h := congrArg (π.comp (front (n + 1))) exchange_sq
    simpa [map_front_blockTwist π hπ, he] using h
  have hA1 : π (E⁻¹ * pushA 1 * E) = π T := by
    have h := (exchange_inv_conj_tail_push (n := n) 0 (Nat.zero_le _)).1
    rw [show pushA (1 : Fin (n + 2)) = push (handlePushA (n + 1)) (0 + 1) by simp [pushA], ← h]
    simp only [map_mul, map_inv]
    show (π E)⁻¹ * ((π E)⁻¹ * π (tail (n + 2) (push (handlePushA n) 0)) * π E) * π E = _
    rw [inv_eq_of_mul_eq_one_right hEsq, show π E * (π E * π (tail (n + 2) (push (handlePushA n) 0))
      * π E) * π E = π E * π E * π T * (π E * π E) by simp [T, push, mul_assoc], hEsq]
    simp
  have hw : MoritaCore.omega (pushVec (pushA (0 : Fin (n + 2)))) (pushVec (pushA 1)) = 0 := by
    rw [show pushA (0 : Fin (n + 2)) = pushGen (.inl 0) from rfl,
      show pushA (1 : Fin (n + 2)) = pushGen (.inl 1) from rfl, pushVec_pushGen, pushVec_pushGen]
    simp
  have hbr : pushBracket (pushA (n := n + 1) 0) (pushA 1) =
      ⁅pushA (n := n + 1) 0, pushA (n := n + 1) 1⁆ := by
    rw [pushBracket, hw, mul_zero, zpow_zero, mul_one]
  rw [mem_curveSubgroup, show curveLift ((1 : Fin (n + 3)), false) = E by
    simp [curveLift, handleLift, shift, E], ← map_inv, ← map_mul, ← map_mul]
  have hp0 := pushGen_mem (n := n + 1) (.inl 0)
  have hp1 := pushGen_mem (n := n + 1) (.inl 1)
  refine mem_pushKernel_of_homologyHom π hker ?_ (by
    rw [map_mul, map_mul, homologyHom_pushBracket (u := pushA 0) (v := pushA 1) hp0 hp1,
      mul_one, map_inv, inv_mul_cancel])
  rw [hbr, show E⁻¹ * ⁅pushA (n := n + 1) 0, pushA (n := n + 1) 1⁆ * E =
    ⁅E⁻¹ * pushA (n := n + 1) 0 * E, E⁻¹ * pushA (n := n + 1) 1 * E⁆ by group,
    map_commutatorElement, hA1, ← e0,
    show ⁅c * u, π T⁆ = c * (u * (π T * u⁻¹ * (π T)⁻¹)) * c⁻¹ * (c * π T * c⁻¹ * (π T)⁻¹) by
      group, hcT, mul_inv_cancel, mul_one]
  refine (Subgroup.mem_normalizer_iff.1 (hCN hc) _).1 (mul_mem hu ?_)
  exact (Subgroup.mem_normalizer_iff.1
    (map_tail_mem_normalizer π hπ (handlePushA n)) _).1 (inv_mem hu)

end FiniteTypeFoundations.JohnsonKernel

end
