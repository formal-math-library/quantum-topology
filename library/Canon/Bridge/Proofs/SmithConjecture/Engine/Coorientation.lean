/-
Coorientations of acyclic patterns.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Location
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count

/-!
# Coorientations

An acyclic pattern has a coorientation: a side at each point, kept along every arc when the two
edges of the arc ascend and exchanged otherwise, as for a surface without first homology mod 2.

## Main results

* `SmithConjecture.Engine.exists_coorientation`: acyclic patterns are cooriented.
-/

open Finset

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- **Acyclic patterns are cooriented.** -/
theorem exists_coorientation (hP : P.IsAcyclic) :
    ∃ f : Finset V × ℤ → ZMod 2, ∀ F x, P.IsIncidence F x →
      f x + f (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1 := by
  classical
  let w : Finset V × (Finset V × ℤ) → ZMod 2 := fun q =>
    descent q.1 q.2.1 + before q.1 q.2 (P.partner q.1 q.2)
  let φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    ∑ q ∈ P.incidences, w q • (LinearMap.proj (φ := fun _ : Finset V × ℤ => ZMod 2) q.2).comp
      (LinearMap.proj (φ := fun _ : Finset V => Finset V × ℤ → ZMod 2) q.1)
  have hφ : ∀ c, φ c = ∑ q ∈ P.incidences, w q * c q.1 q.2 := fun c => by simp [φ]
  have hw : ∀ F x, P.IsIncidence F x →
      w (F, x) + w (F, P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1 := by
    intro F x hi
    have h := before_add_before (card_of_mem_triangles hi.1) hi.2.2 (P.card_fst hi.2.1)
      hi.partner.2.2 (P.card_fst hi.partner.2.1) hi.partner_ne.symm
    simp only [w, hi.partner_partner]
    rw [← h]
    ring
  have kill : ∀ s ∈ K.tets, ∀ c ∈ P.cyclesIn s, φ c = 0 := by
    intro s hs c hc
    let col := fun x => pointColour s (P.ptsIn s) x
    have hbd : ∑ q ∈ P.incidences, c q.1 q.2 * col q.2 = 0 := by
      rw [Pattern.incidences, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_eq_zero fun x _ => ?_
      dsimp only
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have := congrFun (LinearMap.mem_ker.1 hc.1.2) x
      exact mul_eq_zero_of_left this _
    have hpair : ∑ q ∈ P.incidences, c q.1 q.2 * (w q + col q.2) = 0 := by
      refine Finset.sum_involution (fun q _ => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_
      · rintro ⟨F, x⟩ hq
        have hi := Pattern.mem_incidences.1 hq
        dsimp only
        rw [hc.1.1.2 F x hi, ← mul_add]
        by_cases hFs : F ⊆ s
        · have hcol := Pattern.isClosedIn_ptsIn.side_partner hs hi hFs
            (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩)
          have solve : ∀ a b d e p q : ZMod 2, a + b = d + e + 1 → q + e = p + d + 1 →
              a + p + (b + q) = 0 := by decide
          exact mul_eq_zero_of_right _ (solve _ _ _ _ _ _ (hw F x hi) hcol)
        · exact mul_eq_zero_of_left (hc.2 F x hFs) _
      · rintro ⟨F, x⟩ hq - h
        exact (Pattern.mem_incidences.1 hq).partner_ne (congrArg Prod.snd h)
      · rintro ⟨F, x⟩ hq
        exact Pattern.mem_incidences.2 (Pattern.mem_incidences.1 hq).partner
      · rintro ⟨F, x⟩ hq
        exact Prod.ext rfl (Pattern.mem_incidences.1 hq).partner_partner
    simp only [mul_add, Finset.sum_add_distrib, hbd, add_zero] at hpair
    rw [hφ]
    simpa only [mul_comm] using hpair
  obtain ⟨f, hf⟩ := hP.exists_potential φ kill
  refine ⟨f, fun F x hi => ?_⟩
  rw [← hf F x hi, hφ, ← hw F x hi]
  have harc : {q ∈ P.incidences | q.1 = F ∧ (q.2 = x ∨ q.2 = P.partner F x)} =
      {(F, x), (F, P.partner F x)} := by
    ext ⟨G, z⟩
    simp only [Finset.mem_filter, Pattern.mem_incidences, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl, h | h⟩
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨hi, rfl, Or.inl rfl⟩, ⟨hi.partner, rfl, Or.inr rfl⟩]
  simp only [Pattern.arcChain, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, harc, Finset.sum_pair (by simp [hi.partner_ne.symm])]

end SmithConjecture.Engine
