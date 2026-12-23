/-
A model of a curve field over a countable algebraically closed field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.ConstantExtension
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Models over countable fields

In characteristic zero a curve field `K` over an algebraically closed `k` is `k(t, y)`.  For an
algebraically closed subfield `k₀` holding the coefficients of the equation of `y` and of finitely
many given elements, `k₀(t, y)` is a curve field over `k₀` whose independent vectors stay
independent over `k`.

## Main results

* `CurveField.Descent.linearIndependent_of_subfield`, `CurveField.Descent.exists_countable_model`.
-/

open Polynomial IntermediateField

namespace CurveField.Descent

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- An element of a field generated over `k` lies in one generated over finitely many constants. -/
theorem exists_finite_mem_closure {S : Set K} {z : K} (hz : z ∈ IntermediateField.adjoin k S) :
    ∃ C : Set k, C.Finite ∧ z ∈ Subfield.closure (algebraMap k K '' C ∪ S) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, Subfield.subset_closure (Or.inr hx)⟩
  | algebraMap c => exact ⟨{c}, Set.finite_singleton c, Subfield.subset_closure (Or.inl ⟨c, rfl, rfl⟩)⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC, hx⟩ := hx
    obtain ⟨D, hD, hy⟩ := hy
    exact ⟨C ∪ D, hC.union hD, add_mem
      (Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_left)) hx)
      (Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_right)) hy)⟩
  | inv x _ hx =>
    obtain ⟨C, hC, hx⟩ := hx
    exact ⟨C, hC, inv_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, hx⟩ := hx
    obtain ⟨D, hD, hy⟩ := hy
    exact ⟨C ∪ D, hC.union hD, mul_mem
      (Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_left)) hx)
      (Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_right)) hy)⟩

variable (k₀ : Subfield k)

/-- Elements independent over `k₀` are independent over `k₀(t)` inside `k(t)`. -/
theorem eq_zero_of_sum_eq_zero {t : K} (ht : Transcendental k t) {m : ℕ} {e : Fin m → k}
    (he : LinearIndependent k₀ e) {a : Fin m → k₀⟮t⟯}
    (h : ∑ i, algebraMap k K (e i) * (a i : K) = 0) : a = 0 := by
  classical
  choose r s hrs using fun i => (mem_adjoin_simple_iff k₀ (a i : K)).1 (a i).2
  have hev : ∀ p : k₀[X], aeval t p = aeval t (p.map (algebraMap k₀ k)) := fun p => by
    rw [aeval_map_algebraMap]
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  set I := Finset.univ.filter fun i => a i ≠ 0
  have hsI : ∀ i ∈ I, aeval t (s i) ≠ 0 := fun i hi h0 => (Finset.mem_filter.1 hi).2
    (Subtype.ext (by rw [hrs, h0, div_zero]; rfl))
  let R : Fin m → k₀[X] := fun i => if i ∈ I then r i * ∏ j ∈ I.erase i, s j else 0
  have hR : ∀ i, aeval t (R i) = (a i : K) * ∏ j ∈ I, aeval t (s j) := fun i => by
    by_cases hi : i ∈ I
    · simp only [R, if_pos hi, map_mul, map_prod]
      rw [← Finset.mul_prod_erase I _ hi, ← mul_assoc, hrs i, div_mul_cancel₀ _ (hsI i hi)]
    · have : a i = 0 := by simpa [I] using hi
      simp [R, if_neg hi, this]
  have hpoly : ∑ i, C (e i) * (R i).map (algebraMap k₀ k) = 0 := by
    refine by_contra fun hp => ht ⟨_, hp, ?_⟩
    simp only [map_sum, map_mul, aeval_C, ← hev, hR, ← mul_assoc]
    rw [← Finset.sum_mul, h, zero_mul]
  have hzero : ∀ i, R i = 0 := fun i => Polynomial.ext fun l => by
    have h0 := congrArg (fun p : k[X] => p.coeff l) hpoly
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at h0
    rw [coeff_zero]
    refine Fintype.linearIndependent_iff.1 he (fun i => (R i).coeff l) ?_ i
    simp only [Subfield.smul_def, smul_eq_mul]
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hi₀' : i₀ ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have := hR i₀
  rw [hzero, map_zero] at this
  exact mul_ne_zero (fun h0 => hi₀ (Subtype.ext h0)) (Finset.prod_ne_zero_iff.2 hsI) this.symm

/-- The elements of `k₀(t)` lie in `k(t)`. -/
theorem mem_adjoin_of_mem {t z : K} (hz : z ∈ k₀⟮t⟯) : z ∈ k⟮t⟯ := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw => exact subset_adjoin k _ hw
  | algebraMap a => exact k⟮t⟯.algebraMap_mem (a : k)
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | inv _ _ hx => exact inv_mem hx
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

/-- If the equation of `y` over `k(t)` has coefficients in `k₀(t)`, constants independent over
`k₀` are independent over `k₀(t, y)`. -/
theorem eq_zero_of_sum_eq_zero_of_coeff {t y : K} (ht : Transcendental k t)
    (hy : IsIntegral k⟮t⟯ y) (hcoeff : ∀ j, ((minpoly k⟮t⟯ y).coeff j : K) ∈ k₀⟮t⟯) {m : ℕ}
    {e : Fin m → k} (he : LinearIndependent k₀ e) {w : Fin m → K}
    (hw : ∀ j, w j ∈ IntermediateField.adjoin k₀ ({t, y} : Set K))
    (h : ∑ j, algebraMap k K (e j) * w j = 0) : w = 0 := by
  classical
  set P := minpoly k⟮t⟯ y
  obtain ⟨P₀, hP₀, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (P.map (algebraMap k⟮t⟯ K))).2 fun j => ⟨⟨_, hcoeff j⟩, by simp⟩ :
      P.map (algebraMap k⟮t⟯ K) ∈ lifts (algebraMap k₀⟮t⟯ K)) ((minpoly.monic hy).map _)
  have hroot : aeval y P₀ = 0 := by
    rw [aeval_def, ← eval_map, hP₀, eval_map, ← aeval_def, minpoly.aeval]
  have hyE : IsIntegral k₀⟮t⟯ y := ⟨P₀, hmon, hroot⟩
  let pb := IntermediateField.adjoin.powerBasis hyE
  have hdim : pb.dim ≤ P.natDegree := by
    have h1 : (minpoly k₀⟮t⟯ y).natDegree ≤ P₀.natDegree :=
      natDegree_le_natDegree (minpoly.min _ y hmon hroot)
    rw [natDegree_eq_of_degree_eq hdeg, natDegree_map] at h1
    simpa [pb] using h1
  have hexp : ∀ j, ∃ q : k₀⟮t⟯[X], q.natDegree < P.natDegree ∧ aeval y q = w j := fun j => by
    have hwj := hw j
    rw [Set.insert_eq, ← adjoin_adjoin_left, mem_restrictScalars] at hwj
    obtain ⟨q, hq, hwq⟩ := pb.exists_eq_aeval ⟨w j, hwj⟩
    refine ⟨q, hq.trans_le hdim, ?_⟩
    have := congrArg (algebraMap (IntermediateField.adjoin k₀⟮t⟯ {y}) K) hwq
    rw [← aeval_algebraMap_apply] at this
    exact this.symm
  choose q hq hqw using hexp
  let c : Fin P.natDegree → k⟮t⟯ := fun n =>
    ∑ j, algebraMap k k⟮t⟯ (e j) * ⟨_, mem_adjoin_of_mem k₀ ((q j).coeff n).2⟩
  have hc : ∀ n, (c n : K) = ∑ j, algebraMap k K (e j) * ((q j).coeff n : K) := fun n =>
    (map_sum (algebraMap k⟮t⟯ K) _ _).trans (Finset.sum_congr rfl fun j _ => map_mul _ _ _)
  have hc0 : c = 0 := funext <| Fintype.linearIndependent_iff.1 (linearIndependent_pow y) c <| by
    have hq' : ∀ j, w j = ∑ n : Fin P.natDegree, ((q j).coeff n : K) * y ^ (n : ℕ) := fun j => by
      rw [← hqw j, aeval_eq_sum_range' (hq j), Finset.sum_range]
      exact Finset.sum_congr rfl fun n _ => Algebra.smul_def _ _
    rw [← h]
    simp only [Algebra.smul_def, hq', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (c n : K) * y ^ (n : ℕ) = _
    rw [hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hq0 : ∀ j, q j = 0 := fun j => Polynomial.ext fun n => by
    rw [coeff_zero]
    by_cases hn : n < P.natDegree
    · have h0 : (∑ j, algebraMap k K (e j) * ((q j).coeff n : K)) = 0 := by
        rw [← hc ⟨n, hn⟩, hc0]
        rfl
      exact congrFun (eq_zero_of_sum_eq_zero k₀ ht he (a := fun j => (q j).coeff n) h0) j
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hq j) (not_lt.1 hn))
  exact funext fun j => by rw [← hqw j, hq0, map_zero]; rfl

/-- **Independent vectors of `k₀(t, y)` stay independent over `k`**, if the equation of `y` over
`k(t)` has coefficients in `k₀(t)`. -/
theorem linearIndependent_of_subfield {t y : K} (ht : Transcendental k t) (hy : IsIntegral k⟮t⟯ y)
    (hcoeff : ∀ j, ((minpoly k⟮t⟯ y).coeff j : K) ∈ k₀⟮t⟯) {ι : Type*}
    {v : ι → IntermediateField.adjoin k₀ ({t, y} : Set K)} (hv : LinearIndependent k₀ v) :
    LinearIndependent k fun i => (v i : K) := by
  classical
  rw [linearIndependent_iff']
  intro S c hc i hi
  set W := Submodule.span k₀ (c '' ↑S)
  have : FiniteDimensional k₀ W := .span_of_finite k₀ (S.finite_toSet.image c)
  let b := Module.finBasis k₀ W
  let l : ι → Fin (Module.finrank k₀ W) → k₀ := fun i j =>
    if h : i ∈ S then b.repr ⟨c i, Submodule.subset_span ⟨i, h, rfl⟩⟩ j else 0
  have hl : ∀ i ∈ S, ∑ j, (l i j : k) * (b j : k) = c i := fun i hi => by
    have := congrArg W.subtype (b.sum_repr ⟨c i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply, Subfield.smul_def, smul_eq_mul] at this
    simpa only [l, dif_pos hi] using this
  have h0 : (fun j => ∑ i ∈ S, algebraMap k K (l i j : k) * (v i : K)) = 0 := by
    refine eq_zero_of_sum_eq_zero_of_coeff k₀ ht hy hcoeff
      (b.linearIndependent.map' _ (Submodule.ker_subtype _)) (fun j => sum_mem fun i _ => ?_) ?_
    · exact mul_mem (IntermediateField.algebraMap_mem _ (l i j)) (v i).2
    rw [← hc]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Algebra.smul_def, ← hl i hi, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Function.comp_apply, Submodule.subtype_apply]
    ring
  have hl0 : ∀ j, l i j = 0 := fun j => by
    refine linearIndependent_iff'.1 hv S (fun i => l i j) (Subtype.ext ?_) i hi
    simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_smul, ZeroMemClass.coe_zero]
    rw [← show (∑ i ∈ S, algebraMap k K (l i j : k) * (v i : K)) = 0 from congrFun h0 j]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [← hl i hi]
  simp [hl0]

/-- Algebraically independent elements of `k₀(t, y)` stay so over `k`. -/
theorem algebraicIndependent_of_subfield {t y : K} (ht : Transcendental k t)
    (hy : IsIntegral k⟮t⟯ y) (hcoeff : ∀ j, ((minpoly k⟮t⟯ y).coeff j : K) ∈ k₀⟮t⟯) {ι : Type*}
    {x : ι → IntermediateField.adjoin k₀ ({t, y} : Set K)} (hx : AlgebraicIndependent k₀ x) :
    AlgebraicIndependent k fun i => (x i : K) := by
  have h0 := (MvPolynomial.basisMonomials ι k₀).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  have h1 := linearIndependent_of_subfield k₀ ht hy hcoeff h0
  have hmon : ∀ d : ι →₀ ℕ, MvPolynomial.aeval (fun i => (x i : K)) (MvPolynomial.monomial d (1 : k)) =
      ((MvPolynomial.aeval x (MvPolynomial.monomial d (1 : k₀)) :
        IntermediateField.adjoin k₀ ({t, y} : Set K)) : K) := fun d => by
    simp [MvPolynomial.aeval_monomial, Finsupp.prod]
  refine (injective_iff_map_eq_zero _).2 fun p hp => MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  refine hd (linearIndependent_iff'.1 h1 p.support (fun d => p.coeff d) ?_ d
    (MvPolynomial.mem_support_iff.2 hd))
  rw [← hp]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply]
  rw [← hmon, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

/-- **A model over a countable algebraically closed field holding finitely many elements.** -/
theorem exists_countable_model (S : Finset K) :
    ∃ (k₀ : Subfield k) (K₀ : IntermediateField k₀ K), IsAlgClosed k₀ ∧ Countable k₀ ∧
      IsCurveField k₀ K₀ ∧ IsConstantExtension k₀ K₀ k K ∧ ∀ z ∈ S, z ∈ K₀ := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have := finiteDimensional_adjoin (k := k) ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮t⟯ K
  have htop : IntermediateField.adjoin k ({t, y} : Set K) = ⊤ := by
    rw [Set.insert_eq, ← adjoin_adjoin_left, hy, restrictScalars_top]
  have hyi : IsIntegral k⟮t⟯ y := IsIntegral.of_finite k⟮t⟯ y
  set P := minpoly k⟮t⟯ y
  choose Cz hCz hz using fun z : K =>
    exists_finite_mem_closure (htop ▸ IntermediateField.mem_top : z ∈ IntermediateField.adjoin k {t, y})
  choose Cp hCp hp using fun j => exists_finite_mem_closure (P.coeff j).2
  set C : Set k := (⋃ z ∈ S, Cz z) ∪ ⋃ j ∈ P.support, Cp j
  have hCfin : C.Finite := (Set.Finite.biUnion S.finite_toSet fun z _ => hCz z).union
    (Set.Finite.biUnion P.support.finite_toSet fun j _ => hCp j)
  set F := Subfield.closure C
  set L := algebraicClosure F k
  set k₀ := L.toSubfield
  have hCk : ∀ c ∈ C, c ∈ k₀ := fun c hc => L.algebraMap_mem ⟨c, Subfield.subset_closure hc⟩
  set K₀ := IntermediateField.adjoin k₀ ({t, y} : Set K)
  have hsub : ∀ (T : Set K) (D : Set k), D ⊆ C → ∀ z ∈ Subfield.closure (algebraMap k K '' D ∪ T),
      z ∈ IntermediateField.adjoin k₀ T := fun T D hD z hz => by
    refine (Subfield.closure_le.2 ?_ : _ ≤ (IntermediateField.adjoin k₀ T).toSubfield) hz
    rintro _ (⟨c, hc, rfl⟩ | hw)
    · exact IntermediateField.algebraMap_mem _ (⟨c, hCk c (hD hc)⟩ : k₀)
    · exact subset_adjoin k₀ T hw
  have hcoeff : ∀ j, (P.coeff j : K) ∈ k₀⟮t⟯ := fun j => by
    by_cases hj : j ∈ P.support
    · exact hsub {t} (Cp j) (fun c hc => Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, hc⟩)) _ (hp j)
    · rw [notMem_support_iff.1 hj]
      exact zero_mem k₀⟮t⟯
  refine ⟨k₀, K₀, (algebraicClosure.isAlgClosure F k).isAlgClosed, ?_, ?_,
    ⟨fun _ hu => linearIndependent_of_subfield k₀ ht hyi hcoeff hu, ?_⟩, fun z hzS =>
    hsub _ (Cz z) (fun c hc => Or.inl (Set.mem_iUnion₂.2 ⟨z, hzS, hc⟩)) z (hz z)⟩
  · have hF : Cardinal.mk F ≤ Cardinal.aleph0 :=
      (Subfield.cardinalMk_closure_le_max C).trans (max_le hCfin.countable.le_aleph0 le_rfl)
    exact Cardinal.mk_le_aleph0_iff.1
      ((Algebra.IsAlgebraic.cardinalMk_le_max F L).trans (max_le hF le_rfl))
  · have hfg : K₀.FG := ⟨{t, y}, by simp [K₀]⟩
    have := IntermediateField.essFiniteType_iff.2 hfg
    refine ⟨?_⟩
    let t₀ : K₀ := ⟨t, subset_adjoin k₀ _ (Set.mem_insert t _)⟩
    have ht₀ : Transcendental k₀ t₀ := fun ⟨p, hp, hpt⟩ => by
      refine ht ⟨p.map (algebraMap k₀ k), Polynomial.map_ne_zero hp, ?_⟩
      rw [aeval_map_algebraMap]
      have := congrArg (algebraMap K₀ K) hpt
      rwa [← aeval_algebraMap_apply, map_zero] at this
    refine le_antisymm (ciSup_le' fun T => ?_) ?_
    · rw [← IsCurveField.trdeg_eq_one (k := k) (K := K)]
      exact ((algebraicIndependent_of_subfield k₀ ht hyi hcoeff T.2)).cardinalMk_le_trdeg
    · have h := (algebraicIndependent_unique_type_iff (x := fun _ : Unit => t₀)).2 ht₀
      simpa using h.lift_cardinalMk_le_trdeg
  · refine eq_top_iff.2 (htop.symm.le.trans (IntermediateField.adjoin.mono k _ _ ?_))
    exact fun w hw => ⟨⟨w, subset_adjoin k₀ _ hw⟩, rfl⟩

end CurveField.Descent
