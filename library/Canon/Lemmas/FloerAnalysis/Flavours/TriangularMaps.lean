/-
Bijective maps of coefficients give isomorphic homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Mathlib.Data.Prod.Lex

/-!
# Triangular maps of the flavours

A map of free modules whose diagonal is made of units and whose other coefficients lower a key
with a well-founded order is bijective.  So coefficients that are triangular in multiplicity zero
are bijective on levels bounded below, as every other multiplicity lowers the level, and those
that are triangular in all multiplicities are bijective on all levels.  When they also commute
with two differentials the homologies are isomorphic linearly over the polynomials: neither
homotopy inverses nor squares of the differentials enter.  This is the form of the continuation
maps of Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, p.52, over any ring.

## Main results

* `FloerAnalysis.FlavourLevels.bijective_of_triangular`: triangular maps of free modules.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_of_triangular`: with finite support, all
  flavours.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_of_triangular_zero`: hat and `+`.
-/

open HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- **A triangular map of free modules is bijective.** -/
theorem bijective_of_triangular {ι κ β : Type*} [Preorder β] (e : ι ≃ κ) (K : κ → β)
    (hwf : WellFounded fun a b : κ => K a < K b) (f : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (hdiag : ∀ i, IsUnit (f (Finsupp.single i 1) (e i)))
    (hlt : ∀ i k, f (Finsupp.single i 1) k ≠ 0 → k = e i ∨ K k < K (e i)) :
    Function.Bijective f := by
  classical
  have hsingle : ∀ (i : ι) (r : R) (k : κ),
      f (Finsupp.single i r) k = r * f (Finsupp.single i 1) k := fun i r k => by
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · by_contra hne
    obtain ⟨i, hi, hmax⟩ := v.support.exists_maximalFor (fun j => K (e j))
      (Finsupp.support_nonempty_iff.2 hne)
    have h0 := DFunLike.congr_fun hv (e i)
    rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.sum, Finset.sum_eq_single_of_mem i hi fun j hj hne' => ?_,
      hsingle] at h0
    · exact Finsupp.mem_support_iff.1 hi ((hdiag i).mul_left_eq_zero.1 h0)
    · rw [hsingle]
      by_contra hc
      rcases hlt j (e i) (right_ne_zero_of_mul hc) with he | h
      · exact hne' (e.injective he).symm
      · exact lt_irrefl _ (h.trans_le (hmax hj h.le))
  · suffices key : ∀ (k : κ) (r : R), Finsupp.single k r ∈ LinearMap.range f by
      induction w using Finsupp.induction_linear with
      | zero => exact zero_mem (LinearMap.range f)
      | add a b ha hb => exact add_mem (s := LinearMap.range f) ha hb
      | single k r => exact key k r
    intro k
    induction k using hwf.induction with
    | _ k ih =>
      intro r
      obtain ⟨i, rfl⟩ := e.surjective k
      obtain ⟨u, hu⟩ := hdiag i
      set v := f (Finsupp.single i (r * ↑u⁻¹))
      have hlead : v (e i) = r := by
        show f (Finsupp.single i (r * ↑u⁻¹)) (e i) = r
        rw [hsingle, ← hu, mul_assoc, Units.inv_mul, mul_one]
      have hrest : v - Finsupp.single (e i) r ∈ LinearMap.range f := by
        rw [← Finsupp.sum_single (v - Finsupp.single (e i) r)]
        refine Submodule.sum_mem _ fun k hk => ?_
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hk
        rcases eq_or_ne k (e i) with rfl | he
        · simp [hlead] at hk
        rw [Finsupp.single_eq_of_ne he, sub_zero] at hk
        refine ih k ((hlt i k fun h0 => hk ?_).resolve_left he) _
        show f (Finsupp.single i (r * ↑u⁻¹)) k = 0
        rw [hsingle, h0, mul_zero]
      exact sub_sub_self v (Finsupp.single (e i) r) ▸ sub_mem ⟨_, rfl⟩ hrest

variable {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {p : G → G' → ℤ → R} {L : Set ℤ}

/-- A bijective chain map given by coefficients gives isomorphic homology. -/
theorem nonempty_linearEquiv_of_bijective [Finite G] [Finite G'] (f : Flavour)
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hp : ∀ x y n, n < 0 → p x y n = 0) (hcL : IsSummable c f.levels)
    (hcL' : IsSummable c' f.levels) (hpL : IsSummable p f.levels)
    (hs : IsSummable (convolve c p) f.levels) (hcomm : convolve p c' = convolve c p)
    (hbij : Function.Bijective (levelMap p f.levels)) :
    Nonempty (levelHomology c f.levels ≃ₗ[R[X]] levelHomology c' f.levels) := by
  have := ordConnected_levels f
  refine nonempty_polynomialHomology_equiv (LinearEquiv.ofBijective _ hbij)
    (fun v => (lowerLevel_levelMap f hpL hp v).symm) fun v => ?_
  show levelMap p f.levels (levelMap c f.levels v) = levelMap c' f.levels (levelMap p f.levels v)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, levelMap_comp hc hp hcL hpL hs,
    levelMap_comp hp hc' hpL hcL' (hcomm ▸ hs), hcomm]

/-- **Triangular chain maps with finite support give isomorphic homology in every flavour.** -/
theorem nonempty_linearEquiv_of_triangular [Finite G] [Finite G'] {α : Type*} [Preorder α]
    {e : G ≃ G'} {E : G' → α} (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c')
    (hp : HasFiniteSupport p) (hcomm : convolve p c' = convolve c p) (htri : IsTriangular e E p)
    (f : Flavour) : Nonempty (levelHomology c f.levels ≃ₗ[R[X]] levelHomology c' f.levels) :=
  nonempty_linearEquiv_of_bijective f hc.neg hc'.neg hp.neg (hc.isSummable _) (hc'.isSummable _)
    (hp.isSummable _) ((hc.convolve hp).isSummable _) hcomm
    (bijective_levelMap_of_isTriangular htri (hp.isSummable _))

/-- **Coefficients triangular in multiplicity zero are bijective on levels bounded below.** -/
theorem bijective_levelMap_of_triangular_zero [Finite G'] {α : Type*} [Preorder α] {e : G ≃ G'}
    {E : G' → α} (hneg : ∀ x y n, n < 0 → p x y n = 0) (hunit : ∀ x, IsUnit (p x (e x) 0))
    (hlt : ∀ x y, p x y 0 ≠ 0 → y = e x ∨ E y < E (e x)) (hL : BddBelow L) :
    Function.Bijective (levelMap p L) := by
  classical
  have hs : IsSummable p L := isSummable_of_bddBelow hneg hL
  obtain ⟨m, hm⟩ := hL
  let K : G' × L → ℕ ×ₗ α := fun q => toLex (((q.2 : ℤ) - m).toNat, E q.1)
  have hwfE : WellFounded fun y y' : G' => E y < E y' :=
    have : IsTrans G' fun y y' => E y < E y' := ⟨fun _ _ _ => lt_trans⟩
    have : Std.Irrefl fun y y' : G' => E y < E y' := ⟨fun _ => lt_irrefl _⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have hwf : WellFounded fun a b : G' × L => K a < K b := by
    refine Subrelation.wf ?_
      (InvImage.wf (fun q : G' × L => (((q.2 : ℤ) - m).toNat, q.1)) (wellFounded_lt.prod_lex hwfE))
    intro a b h
    rcases Prod.Lex.lt_iff.1 h with h | ⟨h, h'⟩
    · exact Prod.Lex.left _ _ h
    · exact Prod.lex_iff.2 (Or.inr ⟨h, h'⟩)
  refine bijective_of_triangular (Equiv.prodCongrLeft fun _ => e) K hwf _
    (fun q => ?_) fun q r hne => ?_
  · obtain ⟨x, i⟩ := q
    simpa [Equiv.prodCongrLeft, levelMap_single_apply hs] using hunit x
  · obtain ⟨x, i⟩ := q
    obtain ⟨y, k⟩ := r
    rw [levelMap_single_apply hs, one_mul] at hne
    rcases lt_trichotomy ((i : ℤ) - k) 0 with h | h | h
    · exact absurd (hneg _ _ _ h) hne
    · obtain rfl : k = i := Subtype.ext (sub_eq_zero.1 h).symm
      rw [h] at hne
      rcases hlt x y hne with rfl | hy
      · exact .inl rfl
      · exact .inr (Prod.Lex.lt_iff.2 (.inr ⟨rfl, hy⟩))
    · refine .inr (Prod.Lex.lt_iff.2 (.inl ?_))
      have := hm k.2
      simp only [K, ofLex_toLex, Equiv.prodCongrLeft_apply]
      omega

/-- **Chain maps triangular in multiplicity zero give isomorphic hat and plus homology.** -/
theorem nonempty_linearEquiv_of_triangular_zero [Finite G] [Finite G'] {α : Type*} [Preorder α]
    {e : G ≃ G'} {E : G' → α} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hp : ∀ x y n, n < 0 → p x y n = 0)
    (hcomm : convolve p c' = convolve c p) (hunit : ∀ x, IsUnit (p x (e x) 0))
    (hlt : ∀ x y, p x y 0 ≠ 0 → y = e x ∨ E y < E (e x)) {f : Flavour}
    (hf : BddBelow f.levels) :
    Nonempty (levelHomology c f.levels ≃ₗ[R[X]] levelHomology c' f.levels) :=
  nonempty_linearEquiv_of_bijective f hc hc' hp (isSummable_of_bddBelow hc hf)
    (isSummable_of_bddBelow hc' hf) (isSummable_of_bddBelow hp hf)
    (isSummable_of_bddBelow (fun x y n hn => by simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]) hf) hcomm
    (bijective_levelMap_of_triangular_zero hp hunit hlt hf)

end FloerAnalysis.FlavourLevels
