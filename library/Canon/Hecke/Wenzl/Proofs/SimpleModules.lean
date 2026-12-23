import Canon.Hecke.Wenzl.Statements
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Hecke.Bead.LabelsSimple
import Canon.Lemmas.Hecke.Bead.Radical
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.TraceRadical
import Mathlib.RingTheory.Congruence.Hom

/-!
# Wenzl's labelling of the simple modules

The radical of the trace with the parameter `q ^ k (1 - q) / (1 - q ^ k)` is the kernel of the
representation on the paths of bead configurations; its blocks are indexed by the
`(k, ℓ)`-diagrams, are jointly surjective and branch by deleting one box.
-/

open scoped Real Matrix

namespace HeckeAlgebraB

open KazhdanWenzl YoungDiagram Bead

/-- **Wenzl's labelling of the simple modules.**  For `2 ≤ k < ℓ`, `q = exp (2πi / ℓ)` and the
Markov trace with `tr (x g_n) = z tr x`, `z = q^k (1 - q) / (1 - q^k)`, the quotient of the
Hecke algebra on `n` strands by the radical is semisimple with simple modules indexed by the
`(k, ℓ)`-diagrams with `n` boxes, the row of at most `ℓ - k` boxes being the character `g ↦ q`,
and restriction deletes one box.

Route: Andersen and Ueno read the labels off Blanchet's modular Hecke category (their
Theorem 3.2), whose morphism spaces are dual to each other by a corollary of Turaev. Departure: as
in Wenzl's paper, by the unitary path representation with the coefficients of the orthogonal form
(`HeckeAlgebraB.Bead.rep`); its weighted trace is the Markov trace, so the radical is its kernel
(`HeckeAlgebraB.Bead.radical_iff`); the image is the full block algebra because the
Jucys–Murphy products separate the paths and exchanges join the paths with one end
(`HeckeAlgebraB.Bead.mem_range_rep`); simple modules and exhaustion by
`HeckeAlgebraB.Bead.exists_labelModule_equiv`; branching by `HeckeAlgebraB.Bead.exists_branch`;
the row by `HeckeAlgebraB.Bead.blockRep_T_of_row`. -/
theorem simple_modules_labelled_by_wenzlDiagrams_proved (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ)
    (q : ℂ) (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let z : ℂ := q ^ k * (1 - q) / (1 - q ^ k)
    let D : ℕ → Type := fun n => {μ : YoungDiagram // μ.IsWenzlDiagram k ℓ ∧ μ.card = n}
    q ^ k ≠ 1 ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTraceWithParameter q z tr) ∧
    ∀ tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTraceWithParameter q z tr →
      (∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n), x ∈ traceRadical q k n ↔
        ∀ y, tr (DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
          (fun _ _ h => incl (q - 1) q h) n (x * y)) = 0) ∧
      (∀ n, ∃ I : TwoSidedIdeal (HeckeAlgebraB ℂ (q - 1) q n),
        (I : Set (HeckeAlgebraB ℂ (q - 1) q n)) = traceRadical q k n ∧
          IsSemisimpleRing I.ringCon.Quotient) ∧
      (∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n), x ∈ traceRadical q k n →
        incl (q - 1) q n.le_succ x ∈ traceRadical q k (n + 1)) ∧
      ∃ (d : ∀ n, D n → ℕ)
        (ρ : ∀ (n : ℕ) (μ : D n), HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ]
          Matrix (Fin (d n μ)) (Fin (d n μ)) ℂ),
        (∀ n, Finite (D n) ∧ (∀ μ, 0 < d n μ) ∧
          Function.Surjective (fun x μ => ρ n μ x) ∧
          ∀ x, (∀ μ, ρ n μ x = 0) ↔ x ∈ traceRadical q k n) ∧
        (∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
          [Module (HeckeAlgebraB ℂ (q - 1) q n) V]
          [IsScalarTower ℂ (HeckeAlgebraB ℂ (q - 1) q n) V],
          IsSimpleModule (HeckeAlgebraB ℂ (q - 1) q n) V →
          (∀ x ∈ traceRadical q k n, ∀ v : V, x • v = 0) →
          ∃! μ : D n, ∃ e : (Fin (d n μ) → ℂ) ≃ₗ[ℂ] V,
            ∀ x v, e ((ρ n μ x).mulVec v) = x • e v) ∧
        (∀ n, 1 ≤ n → n ≤ ℓ - k → ∃ μ : D n, μ.1.rowLen 0 = n ∧
          ∀ i : Fin (n - 1), ρ n μ (g _ i) = q • 1) ∧
        ∀ (n : ℕ) (μ : D (n + 1)),
          (incl (q - 1) q n.le_succ).RestrictsToSum (ρ (n + 1) μ)
            (fun ν : {ν : D n // ν.1 ≤ μ.1} => ρ n ν.1) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, ℓ = k + K := ⟨ℓ - k, by omega⟩
  have hK : 0 < K := by omega
  have : NeZero (k + K) := ⟨by omega⟩
  have hl : 3 ≤ k + K := by omega
  have hk1 : 1 ≤ k := by omega
  rw [← root_eq_exp] at hq
  subst hq
  intro g z D
  have hq1 : 1 + root (k + K) ≠ 0 := one_add_root_ne_zero hl
  have hg : ∀ n i, g n i = T (root (k + K) - 1) (root (k + K)) i := fun n i =>
    (T_eq_sub_smul_idem _ hq1 i).symm
  have hz : z = markovParam (k + K) k := by
    simp only [z, markovParam]
    rw [← neg_sub (1 : ℂ) (root (k + K) ^ k), ← neg_sub (1 : ℂ) (root (k + K)), mul_neg,
      neg_div_neg_eq]
  -- the Markov property in the form of the idempotents
  have hmarkov : ∀ (tr : Limit ℂ (root (k + K) - 1) (root (k + K)) →ₗ[ℂ] ℂ) (n : ℕ)
      (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) (n + 1)),
      tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
          z * tr (toLimit _ _ (n + 1) x) ↔
        tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root (k + K)) (Fin.last n))) =
          (root (k + K) - root (k + K) ^ k) / ((1 + root (k + K)) * (1 - root (k + K) ^ k)) *
            tr (toLimit _ _ (n + 1) x) := by
    intro tr n x
    rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
      mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hq1,
      hz, markovParam_eq hl hk1 (by omega)]
    constructor <;> intro h <;> linear_combination -h
  refine ⟨root_pow_ne_one hk1 (by omega), ?_, fun tr htr => ?_⟩
  · obtain ⟨tr, h1, h2, h3⟩ :=
      exists_limit_trace (root (k + K) - 1) (root (k + K)) z
    exact ⟨tr, ⟨⟨h1, h2, _, fun n x => (hmarkov tr n x).1 (h3 n x)⟩, h3⟩,
      fun tr' h' => limit_trace_unique h'.1.1 h'.1.2.1 h'.2 h1 h2 h3⟩
  obtain ⟨hM, hT⟩ := htr
  obtain ⟨h1, h2, -⟩ := id hM
  have h3 := fun n x => (hmarkov tr n x).1 (hT n x)
  have hw : tr (toLimit _ _ 2 (idem (root (k + K)) 0)) =
      (root (k + K) - root (k + K) ^ k) / ((1 + root (k + K)) * (1 - root (k + K) ^ k)) := by
    have h := h3 0 1
    rw [map_one, one_mul, h1, mul_one] at h
    exact h
  have hrad : ∀ n x, x ∈ traceRadical (root (k + K)) k n ↔
      rep hl k n x = 0 := fun n x => by
    refine Iff.trans ?_ (radical_iff hl hk1 (by omega) h1 h2 h3 x)
    rw [mem_traceRadical_iff hq1 hM hw]
    exact forall_congr' fun y => by rw [map_mul]
  -- the alcove labels are the diagrams of the statement
  let toAlc : ∀ n, D n ≃ Alc k (k + K) n := fun n =>
    { toFun := fun μ => ⟨⟨μ.1, μ.2.2, μ.2.1.1⟩, by have := μ.2.1.2; dsimp only; omega⟩
      invFun := fun μ => ⟨μ.1.1, ⟨μ.1.2.2, by
        have := (isAlcove_label μ).2; omega⟩, μ.1.2.1⟩
      left_inv := fun μ => rfl
      right_inv := fun μ => rfl }
  let Φ := blockHom (k := k) (K := K) hl
  have hΦ : ∀ n, Function.Surjective (Φ n) := fun n => blockHom_surjective hl hk hK
  have hker : ∀ n x, Φ n x = 0 ↔ rep hl k n x = 0 := fun n => blockHom_eq_zero_iff hl hk
  refine ⟨fun n x => mem_traceRadical_iff hq1 hM hw, fun n => ?_, fun n x hx => ?_,
    fun n μ => Fintype.card (Fiber (toAlc n μ)),
    fun n μ => finRep hl (toAlc n μ), fun n => ⟨?_, fun μ => ?_, ?_, fun x => ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨TwoSidedIdeal.ofRingCon (RingCon.ker (Φ n).toRingHom), Set.ext fun x => ?_, ?_⟩
    · refine Iff.trans ?_ (((hker n x).trans (hrad n x).symm))
      show Φ n x = Φ n 0 ↔ _
      rw [map_zero]
    · exact (RingCon.quotientKerEquivOfSurjective (Φ n).toRingHom (hΦ n)).symm.isSemisimpleRing
  · rw [hrad] at hx ⊢
    exact (rep_incl_eq_zero_iff hl hk1 (by omega) n.le_succ x).2 hx
  · exact Finite.of_equiv _ (toAlc n).symm
  · have := nonempty_fiber hk hK (toAlc n μ)
    exact Fintype.card_pos
  · intro M
    obtain ⟨x, hx⟩ := hΦ n ((toAlc n).piCongrLeft
      (fun a => Matrix (Fin (Fintype.card (Fiber a))) (Fin (Fintype.card (Fiber a))) ℂ) M)
    exact ⟨x, funext fun μ => (congrFun hx (toAlc n μ)).trans (Equiv.piCongrLeft_apply_apply
      (fun a : Alc k (k + K) n =>
        Matrix (Fin (Fintype.card (Fiber a))) (Fin (Fintype.card (Fiber a))) ℂ) (toAlc n) M μ)⟩
  · rw [hrad, ← hker, funext_iff]
    refine ⟨fun h a => ?_, fun h μ => h _⟩
    obtain ⟨μ, rfl⟩ := (toAlc n).surjective a
    exact h μ
  · intro n V _ _ _ _ hV hann
    obtain ⟨a, ha, hu⟩ := existsUnique_label hl hk hK V hV fun x hx => hann x ((hrad n x).2 hx)
    exact ⟨(toAlc n).symm a, ha, fun ν hν => (toAlc n).injective
      ((hu _ hν).trans ((toAlc n).apply_symm_apply a).symm)⟩
  · intro n hn hnK
    refine ⟨⟨hrow n, ⟨(colLen_hrow_le n).trans hk1, ?_⟩, card_hrow n⟩, rowLen_hrow n, fun i => ?_⟩
    · rw [rowLen_hrow]
      omega
    · rw [hg]
      exact finRep_T_of_row hk _ (colLen_hrow_le n) i
  · intro n μ
    obtain ⟨e, he⟩ := exists_restriction hl hk hK (toAlc (n + 1) μ)
    let sub : {ν : D n // ν.1 ≤ μ.1} ≃
        {ν : Alc k (k + K) n // Alc.edge k (k + K) n ν (toAlc (n + 1) μ)} :=
      (toAlc n).subtypeEquiv fun _ => Iff.rfl
    exact ⟨e.trans (LinearEquiv.piCongrLeft' ℂ _ sub.symm), fun x v ν => he x v (sub ν)⟩

end HeckeAlgebraB
