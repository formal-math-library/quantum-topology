import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingStruts
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The identities of top-substantial series

Pairing with the exponential of the struts that join each glued colour to a kept one renames the
glued colours, so the exponential of the struts from `i⁺` to `i⁻` is a unit for the composition.

## Main results

* `DiagramSpace.pairing_comm`: the two factors of a pairing exchanged.
* `DiagramSpace.pairing_expLinks`: pairing with a truncated exponential of struts.
* `TsA.comp_id`, `TsA.id_comp`: the unit laws.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

namespace DiagramSpace

/-- **The pairing is symmetrical.** -/
theorem pairing_comm (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S x y = recolour k Sum.swap (pairing k C' C S y x) := by
  classical
  have hw : (fun z => crossWeight k S (z.map Sum.swap)) = crossWeight k S := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> 
      simp only [Sym2.map_mk, crossWeight_mk] <;> exact if_congr (by simp) rfl rfl
  rw [pairing_eq_wick, pairing_eq_wick, ← wick_recolour_left]
  conv_rhs => rw [← hw, ← wick_recolour_right]
  rw [map_mul (recolour k _), map_mul (recolour k _)]
  simp only [recolour_recolour_apply]
  rw [mul_comm]
  congr 4 <;> (funext z; rcases z with z | z <;> rfl)

variable [Algebra ℚ k] [Fintype S]

variable (k) in
/-- The terms of degree less than `M` of the exponential of the struts that join each glued
colour to a kept one. -/
def expLinks (v : S → C') (M : ℕ) : DiagramSpace k (C' ⊕ S) :=
  ∑ m ∈ Finset.range M, algebraMap ℚ k ((m.factorial : ℚ)⁻¹) • linkStruts k v ^ m

open Classical in
/-- **The pairing with the exponential of the struts** renames the glued colours of a diagram
with few legs. -/
theorem pairing_expLinks (v : S → C') {K M : ℕ} (hM : 2 * K ≤ M)
    (x : DiagramSpace k (C ⊕ S)) :
    pairing k C C' S (degreeTrunc k _ K x) (expLinks k v M) =
      recolour k (Sum.map id v) (degreeTrunc k _ K x) := by
  refine LinearMap.congr_fun
    (f := ((pairing k C C' S).flip (expLinks k v M)).comp (degreeTrunc k _ K))
    (g := (recolour k (Sum.map id v)).toLinearMap.comp (degreeTrunc k _ K))
    (hom_ext fun n L _ _ G c => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply, degreeTrunc_of]
  split_ifs with h
  · have h2 := card_glueLeg_add c
    have hp : Fintype.card (GlueLeg c) ∈ Finset.range M := by
      rw [Finset.mem_range]
      omega
    simp only [expLinks, map_sum, map_smul, pairing_linkStruts_pow, smul_ite, smul_zero,
      Finset.sum_ite_eq, if_pos hp, recolour_of]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_smul]
  · simp

/-- The terms of degree less than `M` of the exponential as a series. -/
theorem truncation_exp (v : S → C') (a : degreePart k (C' ⊕ S) 1) (ha : (a : DiagramSpace k _) =
    linkStruts k v) (M : ℕ) :
    JacobiSeries.truncation (GradedCompletion.exp
      (GradedCompletion.ofHomogeneous (degreePart k (C' ⊕ S)) 1 a)) M = expLinks k v M := by
  simp only [JacobiSeries.truncation, expLinks,
    GradedCompletion.component_exp_ofHomogeneous_one, ha]

end DiagramSpace

namespace JacobiSeries

/-- The projection of a truncation to a degree in its range. -/
theorem degreeProj_truncation (x : JacobiSeries k C) {n N : ℕ} (h : n < N) :
    DiagramSpace.degreeProj n (truncation x N) = GradedCompletion.component _ n x := by
  rw [truncation, map_sum, Finset.sum_eq_single n]
  · exact DiagramSpace.degreeProj_eq_self (GradedCompletion.component_mem n x)
  · exact fun j _ hj => DiagramSpace.degreeProj_eq_zero hj (GradedCompletion.component_mem j x)
  · exact fun hn => absurd (Finset.mem_range.mpr h) hn

end JacobiSeries

namespace TsA

variable [Algebra ℚ k] {g f : ℕ}

/-- The truncations of the identity. -/
theorem truncation_id (g M : ℕ) :
    JacobiSeries.truncation (TsA.id k g).1 M =
      DiagramSpace.expLinks k (_root_.id : Fin g → Fin g) M :=
  DiagramSpace.truncation_exp _root_.id _ rfl M

/-- The truncations of the identity with its two sides exchanged. -/
theorem truncation_swap_id (g M : ℕ) :
    JacobiSeries.truncation (JacobiSeries.recolour k Sum.swap (TsA.id k g).1) M =
      DiagramSpace.expLinks k (_root_.id : Fin g → Fin g) M := by
  rw [JacobiSeries.truncation_recolour, truncation_id]
  simp only [DiagramSpace.expLinks, map_sum, map_smul, map_pow, DiagramSpace.linkStruts,
    DiagramSpace.recolour_strut]
  simp only [Sum.swap_inl, Sum.swap_inr, _root_.id, DiagramSpace.strut_comm (Sum.inr _)]

/-- **The identity is a unit on the right.** -/
theorem comp_id (x : TsA k g f) : comp x (TsA.id k g) = x := by
  refine Subtype.ext ?_
  set X := JacobiSeries.recolour k Sum.swap x.1 with hX'
  have hX : X ∈ JacobiSeries.substantial k (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) x.2
  have key : JacobiSeries.pairing k (Fin f) (Fin g) (Fin g) X (TsA.id k g).1 = X := by
    refine GradedCompletion.ext fun n => ?_
    rw [JacobiSeries.component_pairing_of_lt _ hX (show 4 * n < 2 * (4 * n + 1) by omega),
      ← DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _)
        (JacobiSeries.truncation_mem_substantialPart hX _),
      truncation_id, DiagramSpace.pairing_expLinks _ le_rfl, Sum.map_id_id,
      DiagramSpace.recolour_id_apply, JacobiSeries.degreeTrunc_truncation X (by omega),
      JacobiSeries.degreeProj_truncation X (by omega)]
  change JacobiSeries.recolour k Sum.swap (JacobiSeries.pairing k (Fin f) (Fin g) (Fin g) X _) = _
  rw [key, hX', JacobiSeries.recolour_recolour_apply, Sum.swap_swap_eq, JacobiSeries.recolour_id_apply]

/-- **The identity is a unit on the left.** -/
theorem id_comp (y : TsA k g f) : comp (TsA.id k f) y = y := by
  refine Subtype.ext ?_
  set E := JacobiSeries.recolour k Sum.swap (TsA.id k f).1 with hE'
  have hE : E ∈ JacobiSeries.substantial k (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) (TsA.id k f).2
  have key : JacobiSeries.pairing k (Fin f) (Fin g) (Fin f) E y.1 =
      JacobiSeries.recolour k Sum.swap y.1 := by
    refine GradedCompletion.ext fun n => ?_
    rw [JacobiSeries.component_pairing_of_lt _ hE (show 4 * n < 2 * (4 * n + 1) by omega),
      ← DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
        (JacobiSeries.truncation_mem_substantialPart hE _),
      hE', truncation_swap_id, DiagramSpace.pairing_comm, DiagramSpace.pairing_expLinks _ le_rfl,
      Sum.map_id_id, DiagramSpace.recolour_id_apply,
      JacobiSeries.degreeTrunc_truncation y.1 (by omega), DiagramSpace.degreeProj_recolour,
      JacobiSeries.degreeProj_truncation y.1 (by omega), JacobiSeries.recolour,
      GradedCompletion.component_map]
  change JacobiSeries.recolour k Sum.swap (JacobiSeries.pairing k (Fin f) (Fin g) (Fin f) E _) = _
  rw [key, JacobiSeries.recolour_recolour_apply, Sum.swap_swap_eq, JacobiSeries.recolour_id_apply]

end TsA

end FiniteTypeFoundations

end
