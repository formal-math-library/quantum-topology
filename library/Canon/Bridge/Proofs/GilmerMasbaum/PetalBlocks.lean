/-
Rows of tangles acting petal by petal.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BlockRow
import Canon.Bridge.Proofs.GilmerMasbaum.TreeForks
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalTurn

/-!
# Rows of tangles acting petal by petal

A row of stable tangles, one on the two bundles of each petal, between the forks and the merges
of the sticks is a multiple of the idempotents of the sticks, which is zero unless the sticks
agree.  Under the idempotents of the upper colours each block of the band is zero from fewer
strands and a multiple of the idempotents from as many.

## Main results

* `Canon.TL.exists_stickMerges_mul_blockRow_mul_stickForks`
* `Canon.TL.exists_projections_mul_petalBlock`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (rightBend leftBend sum_range_eq_bundleSize)

namespace Canon

namespace TL

variable {K : Type*} [Field K] {δ : K}

section Vertex

variable {R : Subring K} {q : Kˣ} {r k : ℕ} {a b s s' : ℕ → ℕ} {L : ℕ → StableTangle δ}

variable (hδR : δ ∈ R) (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R)
  (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hkr : k + 2 ≤ r)
include hδ hq

/-- Between a fork and a merge a morphism is a multiple of the idempotent of the stick, zero
unless the sticks agree. -/
theorem exists_mergeOf_mul_mul_forkOf {a b s s' : ℕ} (hs : truncatedCG k a a s = 1)
    (hs' : truncatedCG k b b s' = 1) {L : StableTangle δ}
    (hL : L ∈ stableHoms δ (a + a) (b + b)) :
    ∃ v : K, (stableStrands δ).mergeOf q b b s' * L * (stableStrands δ).forkOf q a a s =
        v • (stableStrands δ).projection q s ∧ (s' ≠ s → v = 0) := by
  obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex hs
  obtain ⟨x', y', z', ha', hb', hc', hl'⟩ := exists_vertex hs'
  have hP : ∀ c, c ≤ k → (stableStrands δ).projection q c * (stableStrands δ).projection q c =
      (stableStrands δ).projection q c := fun c hc =>
    (stableStrands δ).projection_mul_self hδ hq (by omega)
  have hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0 := by
    intro j _ hj
    rw [show δ = -((q : K) + ((q⁻¹ : Kˣ) : K)) by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ], chebyshevS_eval_neg_eq_qInt]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (hq (j + 1) (by omega) (by omega))
  obtain ⟨f, hf⟩ := mul_mem_stableHoms (mul_mem_stableHoms (mergeOf_mem_stableHoms hδ hs') hL)
    (forkOf_mem_stableHoms (q := q) hδ hs)
  have hX : (stableStrands δ).mergeOf q b b s' * L * (stableStrands δ).forkOf q a a s =
      stableOf ((jonesWenzl δ s).asHom ≫ f ≫ (jonesWenzl δ s').asHom) := by
    rw [← stableOf_mul, ← stableOf_mul, ← projection_stableStrands q hδ,
      ← projection_stableStrands q hδ, hf, StrandShift.mergeOf_eq q _ ha' hb' hc',
      StrandShift.forkOf_eq q _ ha hb hc, StrandShift.merge_eq q _ ha' hb' hc',
      StrandShift.fork_eq q _ ha hb hc]
    simp only [mul_assoc, hP s (by omega)]
    simp only [← mul_assoc, hP s' (by omega)]
  by_cases h : s' = s
  · subst h
    obtain ⟨v, hv⟩ := exists_jonesWenzl_comp_comp_eq_smul hu (show s' < k + 1 by omega) f
    exact ⟨v, by rw [hX, hv, map_smul, projection_stableStrands q hδ], fun h => absurd rfl h⟩
  · exact ⟨0, by rw [hX, jonesWenzl_comp_comp_eq_zero hu (show s < k + 1 by omega)
      (show s' < k + 1 by omega) (Ne.symm h), map_zero, zero_smul], fun _ => rfl⟩

omit hδ hq in
theorem stableOf_bundleIdem_mem_stableHoms (s : ℕ → ℕ) (N : ℕ) :
    stableOf (bundleIdem δ fun i : Fin N => s i) ∈
      stableHoms δ (∑ i ∈ range N, s i) (∑ i ∈ range N, s i) := by
  rw [sum_range_eq_bundleSize (fun i : Fin N => s i) fun i => rfl]
  exact stableOf_mem _

/-- **Sticks through a row.**  A row of blocks between the forks and the merges of two rows of
sticks is a multiple of the idempotents of the sticks, zero unless they agree. -/
theorem exists_stickMerges_mul_blockRow_mul_stickForks : ∀ {N : ℕ},
    (∀ t < N, truncatedCG k (a t) (a t) (s t) = 1) →
    (∀ t < N, truncatedCG k (b t) (b t) (s' t) = 1) →
    (∀ t < N, L t ∈ stableHoms δ (a t + a t) (b t + b t)) →
    ∃ u : K, (stableStrands δ).stickMerges q b s' N *
          (stableStrands δ).blockRow (fun t => b t + b t) L N *
          (stableStrands δ).stickForks q a s N =
        u • stableOf (bundleIdem δ fun i : Fin N => s i) ∧
      ((¬∀ t < N, s' t = s t) → u = 0)
  | 0, _, _, _ => by
    refine ⟨1, ?_, fun h => (h fun t ht => absurd ht t.not_lt_zero).elim⟩
    rw [show stableOf (bundleIdem δ fun i : Fin 0 => s i) = stableOf (𝟙 (TLCat.of δ 0)) from rfl,
      stableOf_id]
    simp [StrandShift.stickMerges, StrandShift.blockRow, StrandShift.stickForks]
  | N + 1, hs, hs', hL => by
    obtain ⟨u, hu, hu0⟩ := exists_stickMerges_mul_blockRow_mul_stickForks (N := N)
      (fun t ht => hs t (by omega)) (fun t ht => hs' t (by omega)) fun t ht => hL t (by omega)
    obtain ⟨v, hv, hv0⟩ := exists_mergeOf_mul_mul_forkOf hδ hq (hs N (by omega))
      (hs' N (by omega)) (hL N (by omega))
    have hmerge : (stableStrands δ).stickMerges q b s' N ∈
        stableHoms δ (∑ t ∈ range N, (b t + b t)) (∑ t ∈ range N, s' t) := by
      clear hu hu0 hv hv0 hs hL
      induction N with
      | zero => exact ⟨𝟙 _, stableOf_id _⟩
      | succ M ih =>
        rw [StrandShift.stickMerges]
        exact mul_mem_stableHoms (pad_mem_stableHoms (k := 0) rfl (by rw [sum_range_succ]; rfl)
            (sh_mem_stableHoms _ (mergeOf_mem_stableHoms hδ (hs' M (by omega)))))
          (pad_mem_stableHoms (k := b M + b M) (sum_range_succ _ M).symm rfl
            (ih fun t ht => hs' t (by omega)))
    obtain ⟨f, hf⟩ := hL N (by omega)
    have hP := stableOf_bundleIdem_mem_stableHoms (δ := δ) s N
    obtain ⟨g, hg⟩ := mul_mem_stableHoms
      (mergeOf_mem_stableHoms (q := q) hδ (hs' N (by omega))) (hL N (by omega))
    have hstep : (stableStrands δ).stickMerges q b s' (N + 1) *
          (stableStrands δ).blockRow (fun t => b t + b t) L (N + 1) *
          (stableStrands δ).stickForks q a s (N + 1) = u •
        ((stableStrands δ).sh (∑ i ∈ range N, s' i)
            ((stableStrands δ).mergeOf q (b N) (b N) (s' N) * L N) *
          (stableOf (bundleIdem δ fun i : Fin N => s i) *
            (stableStrands δ).sh (∑ i ∈ range N, s i)
              ((stableStrands δ).forkOf q (a N) (a N) (s N)))) := by
      simp only [StrandShift.stickMerges, StrandShift.stickForks, StrandShift.blockRow, mul_assoc]
      rw [← mul_assoc ((stableStrands δ).stickMerges q b s' N), ← hf,
        ← sh_mul_of_mem_stableHoms hmerge, hf, ← mul_smul_comm, ← smul_mul_assoc, ← hu]
      simp only [map_mul, mul_assoc]
    by_cases hold : ∀ t < N, s' t = s t
    swap
    · exact ⟨0, by rw [hstep, hu0 hold, zero_smul, zero_smul], fun _ => rfl⟩
    have hlast : (stableStrands δ).sh (∑ i ∈ range N, s i)
          ((stableStrands δ).mergeOf q (b N) (b N) (s' N) * L N) *
        (stableOf (bundleIdem δ fun i : Fin N => s i) *
          (stableStrands δ).sh (∑ i ∈ range N, s i)
            ((stableStrands δ).forkOf q (a N) (a N) (s N))) =
        v • stableOf (bundleIdem δ fun i : Fin (N + 1) => s i) := by
      rw [← mul_assoc, ← hg, sh_mul_of_mem_stableHoms hP, hg, mul_assoc, ← map_mul, hv, map_smul,
        mul_smul_comm, stableOf_bundleIdem_succ hδ s N, projection_stableStrands q hδ,
        ← sh_mul_of_mem_stableHoms hP]
    rw [sum_congr rfl fun i hi => hold i (mem_range.1 hi), hlast, smul_smul] at hstep
    refine ⟨u * v, hstep, fun hne => ?_⟩
    rw [hv0 fun e => hne fun t ht => (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (hold t)
      (by rintro rfl; exact e), mul_zero]

end Vertex

/-! ### The blocks of the band under the idempotents -/

section Idem

variable {q : Kˣ} {k : ℕ} (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
include hδ hq

/-- Under the idempotent the diagrams with a turn above vanish. -/
theorem diagram_comp_jonesWenzl_eq_zero {n m : ℕ} (hm : m ≤ k) (hnm : n ≤ m)
    (D : PlanarMatching n m) (hD : ∀ h : n = m, D.cast h rfl ≠ PlanarMatching.id m) :
    diagram δ D ≫ (jonesWenzl δ m).asHom = 0 := by
  have hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0 := by
    intro j _ hj
    rw [show δ = -((q : K) + ((q⁻¹ : Kˣ) : K)) by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ], chebyshevS_eval_neg_eq_qInt]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (hq (j + 1) (by omega) (by omega))
  have hP := isJonesWenzl_jonesWenzl_of_le (N := k + 1) hu (show m ≤ k + 1 by omega)
  rcases hnm.lt_or_eq with hlt | rfl
  · obtain ⟨x, y, hxy⟩ : ∃ x y : Fin m, D.partner (Sum.inr x) = Sum.inr y := by
      by_contra! h
      have hl : ∀ x : Fin m, ∃ i : Fin n, D.partner (Sum.inr x) = Sum.inl i := fun x => by
        rcases hx : D.partner (Sum.inr x) with i | y
        · exact ⟨i, rfl⟩
        · exact absurd hx (h x y)
      choose f hf using hl
      have hinj : Function.Injective f := fun x y e => by
        have := congrArg D.partner ((hf x).trans ((congrArg Sum.inl e).trans (hf y).symm))
        rw [D.partner_partner, D.partner_partner] at this
        exact Sum.inr_injective this
      have := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at this
      omega
    exact diagram_comp_eq_zero (f := (jonesWenzl δ m).asHom) (fun i => hP.mul_e i) D hxy
  · exact hP.isInternalClasp.mul_diagram D
      (fun e => hD rfl (by rw [e]; rfl))

/-- Under the idempotents of the upper colours the block of the band is zero from fewer strands
and a multiple of the idempotents from as many. -/
theorem exists_projections_mul_petalBlock {n m : ℕ} (hm : m ≤ k) (hnm : n ≤ m) :
    ∃ c : K, (stableStrands δ).projection q m *
          (stableStrands δ).sh m ((stableStrands δ).projection q m) * petalBlock δ n m =
        c • ((stableStrands δ).projection q m *
          (stableStrands δ).sh m ((stableStrands δ).projection q m)) ∧ (n ≠ m → c = 0) := by
  classical
  have hpp : (stableStrands δ).projection q m *
      (stableStrands δ).sh m ((stableStrands δ).projection q m) =
      stableOf (tensorHom δ (jonesWenzl δ m).asHom (jonesWenzl δ m).asHom) := by
    rw [projection_stableStrands q hδ, stableOf_tensorHom]
    exact (sh_mul_of_mem_stableHoms (stableOf_mem _) _).symm
  have hzero : ∀ P : PlanarMatching n m × PlanarMatching n m,
      (∀ h : n = m, P.1.cast h rfl ≠ PlanarMatching.id m ∨ P.2.cast h rfl ≠ PlanarMatching.id m) →
      stableOf (tensorHom δ (jonesWenzl δ m).asHom (jonesWenzl δ m).asHom) *
        stableOf (diagram δ (P.1.tensor P.2)) = 0 := fun P hP => by
    rw [stableOf_mul, ← tensorHom_diagram, tensorHom_comp]
    by_cases h1 : ∀ h : n = m, P.1.cast h rfl ≠ PlanarMatching.id m
    · rw [diagram_comp_jonesWenzl_eq_zero hδ hq hm hnm P.1 h1, zero_tensorHom, map_zero]
    · obtain ⟨h, h1⟩ := not_forall.1 h1
      rw [diagram_comp_jonesWenzl_eq_zero hδ hq hm hnm P.2
        (fun h' => (hP h').resolve_left h1), tensorHom_zero, map_zero]
  rcases hnm.lt_or_eq with hlt | rfl
  · refine ⟨0, ?_, fun _ => rfl⟩
    rw [zero_smul, hpp, petalBlock, Finset.mul_sum]
    exact Finset.sum_eq_zero fun P _ => by
      rw [mul_smul_comm, hzero P fun h => absurd h hlt.ne, smul_zero]
  · refine ⟨(gramMatrix δ (n + n))⁻¹ (rightBend (PlanarMatching.id n))
      (leftBend (PlanarMatching.id n)), ?_, fun h => absurd rfl h⟩
    rw [hpp, petalBlock, Finset.mul_sum,
      Finset.sum_eq_single (PlanarMatching.id n, PlanarMatching.id n)]
    · rw [mul_smul_comm, stableOf_mul, ← tensorHom_diagram, diagram_id, tensorHom_id_id,
        Category.id_comp]
    · intro P _ hP
      rw [mul_smul_comm, hzero P fun _ => ?_, smul_zero]
      exact not_and_or.1 fun e => hP (Prod.ext e.1 e.2)
    · exact fun h => absurd (Finset.mem_univ _) h

end Idem

end TL

end Canon

end
