import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Chart
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel
import Mathlib.Algebra.Polynomial.Roots

/-!
# Peeling on the `X`-space

A good Laurent polynomial on the `X`-space is an integer combination of the functions `I_A` as
soon as a point of the `A`-space has, with any two points of the `X`-space, a chart in which it
is stable. At a point with positive coordinates the exponent of largest weight of `I_A` is the
coordinate vector, with coefficient one, so the exponent of largest weight can be removed; this
keeps the Newton polytope and removes one of its lattice points.

## Main definitions

* `ConjectureProofs.FGDuality.SpanX.HasCommonStableCharts`: the stable charts that are used.

## Main results

* `ConjectureProofs.FGDuality.SpanX.exists_peel`: one step of the peeling.
* `ConjectureProofs.FGDuality.SpanX.exists_linearCombination_eq`: spanning over the integers.
* `ConjectureProofs.FGDuality.SpanX.hasSpanX`: the statement used by the reduction.
-/

namespace ConjectureProofs.FGDuality.SpanX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- A point of the `A`-space and two points of the `X`-space have a common chart in which both
pairs satisfy the segment criterion. -/
def HasCommonStableCharts : Prop :=
  ∀ a v t : E → ℤ, ∃ u : List E,
    LeftRightNonneg (flips Γ u) (shear (flips Γ u) (tropAChart Γ a u)) (tropXChart Γ v u) ∧
    LeftRightNonneg (flips Γ u) (shear (flips Γ u) (tropAChart Γ a u)) (tropXChart Γ t u)

variable {Γ}

omit [DecidableEq E] in
/-- Finitely many exponents have different weights at some vector with positive entries. -/
theorem exists_pos_injOn_pairing (S : Finset (E → ℤ)) :
    ∃ v : E → ℤ, (∀ e, 0 < v e) ∧ Set.InjOn (pairing v) S := by
  classical
  open Polynomial in
  let p : (E → ℤ) → Polynomial ℤ := fun m =>
    ∑ e, C (m e) * X ^ (Fintype.equivFin E e : ℕ)
  let bad : Finset ℤ := (S ×ˢ S).biUnion fun q => (p (q.1 - q.2)).roots.toFinset
  obtain ⟨N, hN, hbad⟩ := (Set.Ioi_infinite (0 : ℤ)).exists_notMem_finset bad
  refine ⟨fun e => N ^ (Fintype.equivFin E e : ℕ), fun e => pow_pos hN _, ?_⟩
  intro m hm n hn h
  by_contra hne
  apply hbad
  refine Finset.mem_biUnion.2 ⟨(m, n), Finset.mem_product.2 ⟨hm, hn⟩, ?_⟩
  have hp : p (m - n) ≠ 0 := fun h0 => hne <| funext fun e => by
    have := congrArg (fun q => q.coeff (Fintype.equivFin E e : ℕ)) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, Fin.val_inj,
      (Fintype.equivFin E).apply_eq_iff_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.sub_apply] at this
    omega
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  simp only [pairing, mul_comm _ (N ^ _)] at h ⊢
  omega

/-- At a vector with positive entries the coordinates are the only exponent of `I_A` of largest
weight. -/
theorem pairing_lt_coord {l : ATropicalPoint Γ} {v m : E → ℤ} (hv : ∀ e, 0 < v e)
    (hm : m ∈ (iaPoly l).coeff.support) (hne : m ≠ l.coord) :
    pairing v m < pairing v l.coord := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (le_coord_of_mem_support l hm i) (hv i).le)
    ⟨e, Finset.mem_univ e,
      mul_lt_mul_of_pos_left ((le_coord_of_mem_support l hm e).lt_of_ne he) (hv e)⟩

/-- The polynomial of `I_A` in any chart. -/
theorem evalLP_iaPoly_chart (a : E → ℤ) (u : List E) :
    evalLP (xAtlas Γ u)
      (iaPoly (ATropicalPoint.ofCoord (tropAChart Γ a u) : ATropicalPoint (flips Γ u))) =
      canonicalA Γ (ATropicalPoint.ofCoord a) := by
  rw [evalLP_iaPoly _ _ (xAtlas_ne_zero Γ u),
    ← value_ofCoord_xAtlas_eq Γ (ATropicalPoint.ofCoord a) u, coord_ofCoord]

/-- **One step of the peeling.** A non-zero good Laurent polynomial and a function `I_A` have a
combination with a smaller polytope in the first chart. -/
theorem exists_peel (hST : HasCommonStableCharts Γ) {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (xAtlas Γ))
    {P₀ : LPoly E} (hP₀ : evalLP (xAtlas Γ []) P₀ = f) (hne : P₀.coeff.support.Nonempty) :
    ∃ (l : ATropicalPoint Γ) (c : ℤ) (R₀ : LPoly E),
      evalLP (xAtlas Γ []) R₀ = f - c • canonicalA Γ l ∧
      SpanA.polytope R₀ ⊂ SpanA.polytope P₀ := by
  obtain ⟨v, hv, hinj⟩ := exists_pos_injOn_pairing P₀.coeff.support
  obtain ⟨a, ha, hmax⟩ := P₀.coeff.support.exists_max_image (pairing v) hne
  set l : ATropicalPoint Γ := ATropicalPoint.ofCoord a with hl
  set g : FractionRing (MvPolynomial E ℤ) := canonicalA Γ l
  set Q : List E → LPoly E := fun u =>
    iaPoly (ATropicalPoint.ofCoord (tropAChart Γ a u) : ATropicalPoint (flips Γ u))
  have hQ : ∀ u, evalLP (xAtlas Γ u) (Q u) = g := evalLP_iaPoly_chart a
  have hgood : g ∈ goodLaurent (xAtlas Γ) :=
    mem_goodLaurent_of_mem_goodPositive (IA.canonicalA_mem_goodPositive_xAtlas Γ l)
  have hQa : (Q []).coeff a = 1 := by
    have := iaPoly_coeff_coord (ATropicalPoint.ofCoord a : ATropicalPoint Γ)
    rwa [coord_ofCoord] at this
  have hQlt : ∀ n ∈ (Q []).coeff.support, n ≠ a → pairing v n < pairing v a := fun n hn hna => by
    have := pairing_lt_coord (l := (ATropicalPoint.ofCoord a : ATropicalPoint Γ)) hv hn
      (by rwa [coord_ofCoord])
    rwa [coord_ofCoord] at this
  have hQtop : IsTopWeight v (Q []) (pairing v a) := by
    refine ⟨fun n hn => ?_, a, Finsupp.mem_support_iff.2 (by rw [hQa]; exact one_ne_zero), rfl⟩
    rcases eq_or_ne n a with rfl | h
    exacts [le_rfl, (hQlt n hn h).le]
  set c := P₀.coeff a
  have hc : c ≠ 0 := Finsupp.mem_support_iff.1 ha
  set T := pairing v a
  set r := f - c • g
  have hrgood : r ∈ goodLaurent (xAtlas Γ) := sub_mem hf (zsmul_mem hgood c)
  set R₀ := (1 : ℤ) • P₀ - c • Q []
  have heval : ∀ (u : List E) (P R : LPoly E), evalLP (xAtlas Γ u) ((1 : ℤ) • P - c • R) =
      evalLP (xAtlas Γ u) P - c • evalLP (xAtlas Γ u) R := fun u P R => by
    simp only [← evalHom_apply _ (xAtlas_ne_zero Γ u), map_sub, map_zsmul, one_zsmul]
  have hR₀ : evalLP (xAtlas Γ []) R₀ = r := by rw [heval, hP₀, hQ]
  have hR₀v : ∀ n ∈ R₀.coeff.support, pairing v n ≤ T - 1 := by
    intro n hn
    rcases eq_or_ne n a with rfl | hna
    · simp only [R₀, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hn
      exact absurd (by rw [hQa, one_mul, mul_one]; exact sub_self c) hn
    · rcases SpanA.mem_support_smul_sub hn with h | h
      · have h1 : pairing v n ≤ T := hmax n h
        have h2 : pairing v n ≠ T := fun h' => hna (hinj h ha h')
        omega
      · have := hQlt n h hna; omega
  have hbox : ∀ (t : E → ℤ) (s : ℤ), (∀ n ∈ P₀.coeff.support, pairing t n ≤ s) →
      ∀ n ∈ (Q []).coeff.support, pairing t n ≤ s := by
    intro t s hs
    obtain ⟨u, huv, hut⟩ := hST a v t
    obtain ⟨Pu, hPu⟩ := exists_evalLP_xAtlas Γ hf u
    set lu : ATropicalPoint (flips Γ u) := ATropicalPoint.ofCoord (tropAChart Γ a u)
    have hlu : lu.coord = tropAChart Γ a u := coord_ofCoord _
    rw [← hlu] at huv hut
    have hTu : pairing (tropXChart Γ v u) (tropAChart Γ a u) = T := by
      have h1 := isTopWeight_iaPoly lu huv
      rw [hlu] at h1
      exact h1.unique ((isTopWeight_xAtlas Γ (w := []) (u := u) (v := v) hgood (hQ [])
        (Q := Q u) (hQ u)).1 hQtop)
    have hmem : tropAChart Γ a u ∈ Pu.coeff.support := by
      have hR := (forall_pairing_le_xAtlas Γ (w := []) (u := u) hrgood hR₀
        (Q := (1 : ℤ) • Pu - c • Q u) (by rw [List.nil_append, heval, hPu, hQ])).1 hR₀v
      by_contra hnot
      rw [Finsupp.notMem_support_iff] at hnot
      have hQu : (Q u).coeff (tropAChart Γ a u) = 1 := by
        rw [← hlu]; exact iaPoly_coeff_coord lu
      have h2 : pairing (tropXChart Γ v u) (tropAChart Γ a u) ≤ T - 1 := hR _ (by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub,
          AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hnot,
          hQu, mul_zero, mul_one, zero_sub, neg_ne_zero]
        exact hc)
      omega
    have hPt : pairing (tropXChart Γ t u) (tropAChart Γ a u) ≤ s :=
      (forall_pairing_le_xAtlas Γ (w := []) (u := u) hf hP₀ (Q := Pu) hPu).1 hs _ hmem
    refine (forall_pairing_le_xAtlas Γ (w := []) (u := u) hgood (hQ []) (Q := Q u) (hQ u)).2
      fun n hn => ?_
    have := pairing_le_of_leftRightNonneg lu hut hn
    rw [hlu] at this
    exact this.trans hPt
  refine ⟨l, c, R₀, hR₀, fun n hn t s hs => ?_, fun hle => ?_⟩
  · refine hn t s fun k hk => ?_
    rcases SpanA.mem_support_smul_sub hk with h | h
    exacts [hs k h, hbox t s hs k h]
  · have := hle (SpanA.mem_polytope_of_mem_support ha) v (T - 1) hR₀v
    omega

/-- **Spanning on the `X`-space.** Given stable charts, every good Laurent polynomial is an
integer combination of the functions `I_A`. -/
theorem exists_linearCombination_eq (hST : HasCommonStableCharts Γ)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (xAtlas Γ)) :
    ∃ c : ATropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalA Γ) c = f := by
  obtain ⟨P₀, hP₀⟩ := exists_evalLP_xAtlas Γ hf []
  induction hn : (SpanA.polytope P₀).ncard using Nat.strong_induction_on generalizing f P₀ with
  | _ n ih =>
    subst hn
    rcases P₀.coeff.support.eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, by rw [map_zero, ← hP₀, evalLP, Finsupp.sum, h0, Finset.sum_empty]⟩
    obtain ⟨l, k, R₀, hR₀, hlt⟩ := exists_peel hST hf hP₀ hne
    obtain ⟨c, hc⟩ := ih _ (Set.ncard_lt_ncard hlt (SpanA.polytope_finite P₀))
      (sub_mem hf (zsmul_mem
        (mem_goodLaurent_of_mem_goodPositive (IA.canonicalA_mem_goodPositive_xAtlas Γ l)) k))
      R₀ hR₀ rfl
    exact ⟨c + Finsupp.single l k, by
      rw [map_add, hc, Finsupp.linearCombination_single, sub_add_cancel]⟩

/-- Given stable charts, the `X`-space is spanned in the form used by the reduction. -/
theorem hasSpanX (hST : HasCommonStableCharts Γ) : HasSpanX Γ := fun f hf => by
  obtain ⟨c, hc⟩ := exists_linearCombination_eq hST hf
  exact ⟨1, one_pos, c, by rw [hc, Nat.cast_one, one_mul]⟩

end ConjectureProofs.FGDuality.SpanX
