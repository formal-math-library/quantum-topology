import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallPoints

/-!
# Moves which fix the strata

A moved value keeps the stratum of the value at the foot, so moved members have the strata of the
given ones.  Where the members and feet are not moved and the moves fix the folded points and the
vectors of their frames, they fix the vectors over the points of walls, which are combinations of
the frames there; so the moved members are the given ones.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigMove.hasStrataIn_movedMember`
* `CobordismSingularities.Structured.Excision.IsConfigMove.movedMember_eq`
-/

open Set Canon Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {q : Q} {β : Fin m}

namespace IsConfigMove

variable {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

/-- Moved members have no new strata. -/
theorem hasStrataIn_movedMember {S : Set (Fin (k + 1))} (hS : ∀ e (u : ConfigValue X),
    (v q).value e = some u → u.1 ∈ S) {e : Ambient n} {u : ConfigValue X}
    (hu : (movedMember v b foot ψ D q).value e = some u) : u.1 ∈ S := by
  by_cases he : e ∈ (b q).union
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 he
    obtain ⟨u₀, hu₀, -, rfl⟩ := h.eq_moveValue hv hγ hu
    exact hS _ u₀ hu₀
  · exact absurd (hu.symm.trans (if_neg he)) (Option.some_ne_none u)

omit h in
/-- A move which fixes the points and frames of the strata fixes their values. -/
theorem moveValue_eq_self (hk : k ≤ n)
    (hfix : ∀ γ, ∀ z ∈ memberStrata (v q) γ, ψ q (codim z.2) z.1 = z.1 ∧
      ∀ j r, z.2 = mkValue j r → ∀ d, D q j z.1 (r.vec d) = r.vec d)
    {z : Ambient n × ConfigValue X} (hz : z ∈ memberStrata (v q) β) :
    moveValue (ψ q) (D q) z.1 z.2 = z.2 := by
  obtain ⟨x, u⟩ := z
  obtain ⟨c, r, rfl⟩ := exists_mkValue u
  have hvec : (fun d ↦ D q c x (r.vec d)) = r.vec := funext ((hfix β _ hz).2 c r rfl)
  rw [moveValue_mkValue]
  refine congrArg (mkValue c) (Rep.ext rfl hvec (funext fun j' ↦ ?_))
  show _ '' r.walls j' = r.walls j'
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩
  · simp [(hv.frame_memberStrata hk hz).2.2 rfl]
  by_cases hj : j' < (i : ℕ) + 1
  · refine (image_congr fun w hw ↦ ?_).trans (image_id' _)
    obtain ⟨⟨e, U⟩, pt, V⟩ := w
    obtain ⟨rL, r', -, hU, hover, hy⟩ := hv.exists_wallPoint hk hz (j := ⟨j', hj⟩) hw
    have hψ : ψ q j' (pt + x.1, x.2) = (pt + x.1, x.2) := (hfix β _ hy).1
    have hψx : ψ q i.succ x = x := (hfix β _ hz).1
    have hD : D q j' (pt + x.1, x.2)
        ((V, 0) + boxComb ((i : ℕ) + 1) (withRadial k ((i : ℕ) + 1) r.vec) U.2) =
        (V, 0) + boxComb ((i : ℕ) + 1) (withRadial k ((i : ℕ) + 1) r.vec) U.2 := by
      refine LinearMap.eqOn_span (R := ℝ) (g := LinearMap.id) ?_
        (hv.exists_span_wallVector hk hz hover hw hU)
      rintro _ ⟨d, rfl⟩
      exact (hfix β _ hy).2 _ r' rfl d
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (ψ q j' (pt + x.1, x.2)).1 - (ψ q i.succ x).1 = pt
      rw [hψ, hψx, add_sub_cancel_right]
    · show (D q j' (pt + x.1, x.2) ((V, 0) + boxComb ((i : ℕ) + 1) _ U.2) -
        boxComb ((i : ℕ) + 1) (withRadial k ((i : ℕ) + 1) fun d ↦ D q i.succ x (r.vec d)) U.2).1 = V
      rw [hvec]
      simp only [Fin.val_succ]
      rw [hD, add_sub_cancel_right]
  · rw [(hv.walls_memberStrata hk hz).1.empty j' (by omega), image_empty]

/-- **Where nothing moves, nor do the values.** -/
theorem movedMember_eq (hk : k ≤ n) (hb : b q = (v q).base)
    (hfoot : ∀ e ∈ (v q).base.union, foot e q = e)
    (hfix : ∀ γ, ∀ z ∈ memberStrata (v q) γ, ψ q (codim z.2) z.1 = z.1 ∧
      ∀ j r, z.2 = mkValue j r → ∀ d, D q j z.1 (r.vec d) = r.vec d) :
    movedMember v b foot ψ D q = v q := by
  refine FieldMember.ext hb (funext fun e ↦ ?_)
  by_cases he : e ∈ (b q).union
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 he
    obtain ⟨u, hu, hs, hval⟩ := h.exists_value hv hγ
    rw [hval, moveValue_eq_self hv hk hfix hs, ← hu, hfoot e (hb ▸ he)]
  · exact (if_neg he).trans (hv.fieldFamily.value_eq_none q e (hb ▸ he)).symm

end IsConfigMove

end CobordismSingularities.Structured.Excision
