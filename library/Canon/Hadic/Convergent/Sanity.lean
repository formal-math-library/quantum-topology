/-
Tests of the closure, the convergent span and the sum of a family in the h-adic topology.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.Basic
import Canon.Lemmas.Hadic.ConvergentSpanCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Tests for `Canon.Hadic.Convergent`

The running example is the module `ℕ → k⟦X⟧` of all sequences of power series. Its finitely
supported sequences form a submodule that is not closed: the closure consists of the
`0`-convergent sequences. The dilated unit sequences `Xⁱ δᵢ` have a convergent span that lies
strictly between their span and the closure of their span; that closure consists of the
sequences `(aᵢ Xⁱ)` with arbitrary coefficients `aᵢ`.

In a module with a topological basis every element is the sum of its coordinates, and the
elements of the convergent span of a rescaled basis have unique coordinates. In a separated and
complete module the convergent span of a family is the topological completion of its span: the
image of the completion of the span.

The closure is the closure for Mathlib's adic topology of the ideal `(X)`, and in a separated
module the sum is Mathlib's unconditional sum for that topology. In every module the sum of a
finite family is its finite sum, also in the Laurent series, where every element is a limit of
every family.
-/

namespace Hadic.ConvergentSanity

open PowerSeries

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-! ### Power series divisible by every power of the variable -/

/-- A power series divisible by every power of `X` is `0`. -/
theorem eq_zero_of_forall_X_pow_dvd {z : k⟦X⟧}
    (hz : ∀ n : ℕ, ∃ y : k⟦X⟧, z = (X ^ n : k⟦X⟧) • y) :
    z = 0 := by
  ext m
  obtain ⟨y, hy⟩ := hz (m + 1)
  rw [hy, smul_eq_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- The constant series `1` is not divisible by `X` when `k` is nontrivial. -/
theorem one_ne_X_pow_mul [Nontrivial k] (y : k⟦X⟧) : (1 : k⟦X⟧) ≠ (X ^ 1 : k⟦X⟧) • y := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [smul_eq_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h0
  simp at h0

/-- The powers of `X` are nonzero when `k` is nontrivial. -/
theorem X_pow_ne_zero [Nontrivial k] (i : ℕ) : (X : k⟦X⟧) ^ i ≠ 0 := fun h => by
  have h0 := congrArg (PowerSeries.coeff i) h
  simp [PowerSeries.coeff_X_pow] at h0

/-- The family `(Xⁱ)` of power series is `0`-convergent. -/
theorem isZeroConvergent_X_pow : IsZeroConvergent k fun i : ℕ => (X : k⟦X⟧) ^ i := fun n =>
  (Set.finite_lt_nat n).subset fun i hi => by
    by_contra hin
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
    exact hi ⟨X ^ d, by simp [pow_add]⟩

/-! ### Closure -/

/-- A submodule is contained in its closure. -/
theorem le_closure (W : Submodule k⟦X⟧ V) : W ≤ closure k W :=
  fun x hx _ => ⟨x, hx, 0, by simp⟩

/-- The closure is monotone. -/
theorem closure_mono {W W' : Submodule k⟦X⟧ V} (h : W ≤ W') : closure k W ≤ closure k W' :=
  fun _ hx n => by
    obtain ⟨w, hw, y, hy⟩ := hx n
    exact ⟨w, h hw, y, hy⟩

/-- The closure of a closure is the closure: the closure is closed. -/
theorem closure_closure (W : Submodule k⟦X⟧ V) : closure k (closure k W) = closure k W := by
  refine le_antisymm (fun x hx n => ?_) (le_closure k _)
  obtain ⟨w, hw, y, hy⟩ := hx n
  obtain ⟨w', hw', y', hy'⟩ := hw n
  exact ⟨w', hw', y + y', by rw [smul_add, ← hy, ← hy']; abel⟩

/-- The closure of `W` is the least closed submodule containing `W`. -/
theorem closure_le_of_closed {W W' : Submodule k⟦X⟧ V} (h : W ≤ W')
    (hW' : closure k W' = W') : closure k W ≤ W' :=
  hW' ▸ closure_mono k h

/-- The whole module is closed. -/
theorem closure_top : closure k (⊤ : Submodule k⟦X⟧ V) = ⊤ :=
  top_le_iff.1 (le_closure k ⊤)

/-- The closure of `0` consists of the elements divisible by every power of `h`. -/
theorem mem_closure_bot_iff (x : V) :
    x ∈ closure k (⊥ : Submodule k⟦X⟧ V) ↔ ∀ n : ℕ, ∃ y : V, x = (X ^ n : k⟦X⟧) • y := by
  constructor
  · intro hx n
    obtain ⟨w, hw, y, hy⟩ := hx n
    rw [(Submodule.mem_bot _).1 hw, sub_zero] at hy
    exact ⟨y, hy⟩
  · intro hx n
    obtain ⟨y, hy⟩ := hx n
    exact ⟨0, Submodule.zero_mem _, y, by rw [sub_zero, hy]⟩

/-- The zero submodule is closed exactly when the module is separated. -/
theorem closure_bot_eq_bot_iff :
    closure k (⊥ : Submodule k⟦X⟧ V) = ⊥ ↔ IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V := by
  rw [Hadic.isHausdorff_span_iff, eq_bot_iff]
  constructor
  · intro h x hx
    exact (Submodule.mem_bot _).1 (h ((mem_closure_bot_iff k x).2 hx))
  · intro h x hx
    exact (Submodule.mem_bot _).2 (h x ((mem_closure_bot_iff k x).1 hx))

/-- In the power series ring the zero ideal is closed. -/
theorem closure_bot_powerSeries : closure k (⊥ : Submodule k⟦X⟧ k⟦X⟧) = ⊥ :=
  (closure_bot_eq_bot_iff k).2 inferInstance

/-- The submodule `hᵐ V` is closed. -/
theorem closure_range_smul (m : ℕ) :
    closure k (LinearMap.range (LinearMap.lsmul k⟦X⟧ V (X ^ m))) =
      LinearMap.range (LinearMap.lsmul k⟦X⟧ V (X ^ m)) := by
  refine le_antisymm (fun x hx => ?_) (le_closure k _)
  obtain ⟨w, ⟨v, rfl⟩, y, hy⟩ := hx m
  exact ⟨v + y, by simp only [LinearMap.lsmul_apply] at hy ⊢; rw [smul_add, ← hy]; abel⟩

/-- The closure is the closure for the `h`-adic topology of the module, the topology in which
the submodules `hⁿ V` form a basis of neighbourhoods of `0`. -/
theorem coe_closure (W : Submodule k⟦X⟧ V) :
    (closure k W : Set V) =
      @_root_.closure V ((Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V) (W : Set V) := by
  let _ : TopologicalSpace k⟦X⟧ := (Ideal.span {(X : k⟦X⟧)}).adicTopology
  let _ : TopologicalSpace V := (Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V
  have hbasis : ∀ x : V, (nhds x).HasBasis (fun _ : ℕ => True)
      fun n => (fun y => x + y) '' ((Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ V) : Set V) :=
    fun x => by
      have h0 := ((Ideal.span {(X : k⟦X⟧)}).ringFilterBasis.moduleFilterBasis
        ((Ideal.span {(X : k⟦X⟧)}).adic_module_basis V)).toAddGroupFilterBasis.nhds_hasBasis x
      constructor
      intro U
      rw [h0.mem_iff]
      constructor
      · rintro ⟨s, ⟨n, rfl⟩, hs⟩
        exact ⟨n, trivial, hs⟩
      · rintro ⟨n, -, hs⟩
        exact ⟨_, ⟨n, rfl⟩, hs⟩
  ext x
  rw [mem_closure_iff_nhds_basis (hbasis x)]
  constructor
  · intro hx n _
    obtain ⟨w, hw, y, hy⟩ := hx n
    refine ⟨w, hw, -((X ^ n : k⟦X⟧) • y), ?_, ?_⟩
    · exact (Submodule.neg_mem_iff _).2 ((Hadic.mem_span_pow_smul_top (X : k⟦X⟧)).2 ⟨y, rfl⟩)
    · change x + -((X ^ n : k⟦X⟧) • y) = w
      rw [← hy]; abel
  · intro hx n
    obtain ⟨w, hw, z, hz, hzw⟩ := hx n trivial
    obtain ⟨y, rfl⟩ := (Hadic.mem_span_pow_smul_top (X : k⟦X⟧)).1 hz
    refine ⟨w, hw, -y, ?_⟩
    change x + (X ^ n : k⟦X⟧) • y = w at hzw
    rw [← hzw, smul_neg]; abel

/-! ### The finitely supported sequences in `ℕ → k⟦X⟧` -/

/-- The submodule of `ℕ → k⟦X⟧` spanned by the unit sequences `δᵢ`: the finitely supported
sequences. -/
noncomputable def finSupp : Submodule k⟦X⟧ (ℕ → k⟦X⟧) :=
  Submodule.span k⟦X⟧ (Set.range fun i : ℕ => (Pi.single i 1 : ℕ → k⟦X⟧))

/-- A sequence in the span of the unit sequences has finite support. -/
theorem finite_support_of_mem_finSupp {f : ℕ → k⟦X⟧} (hf : f ∈ finSupp k) :
    {i | f i ≠ 0}.Finite := by
  refine Submodule.span_induction (p := fun f _ => {i | f i ≠ 0}.Finite) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    refine (Set.finite_singleton j).subset fun i hi => ?_
    by_contra hij
    exact hi (Pi.single_eq_of_ne hij _)
  · exact Set.finite_empty.subset fun i hi => hi rfl
  · intro f g _ _ hf hg
    refine (hf.union hg).subset fun i hi => ?_
    by_contra hcon
    have h1 : f i = 0 := not_not.1 fun h => hcon (Or.inl h)
    have h2 : g i = 0 := not_not.1 fun h => hcon (Or.inr h)
    exact hi (by simp [h1, h2])
  · intro c f _ hf
    refine hf.subset fun i hi hfi => hi ?_
    simp [hfi]

/-- A sequence supported in a finite set is in the span of the unit sequences. -/
theorem sum_single_mem_finSupp (F : Finset ℕ) (f : ℕ → k⟦X⟧) :
    (∑ i ∈ F, f i • (Pi.single i 1 : ℕ → k⟦X⟧)) ∈ finSupp k :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The value at `j` of a finite combination of unit sequences. -/
theorem sum_single_apply (F : Finset ℕ) (f : ℕ → k⟦X⟧) (g : ℕ → k⟦X⟧) (j : ℕ) :
    (∑ i ∈ F, f i • (Pi.single i (g i) : ℕ → k⟦X⟧)) j = if j ∈ F then f j * g j else 0 := by
  classical
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq F j fun i => f i * g i]

/-- The closure of the finitely supported sequences consists of the `0`-convergent sequences:
the finitely supported sequences are not closed, and are not dense. -/
theorem mem_closure_finSupp_iff (f : ℕ → k⟦X⟧) :
    f ∈ closure k (finSupp k) ↔ IsZeroConvergent k f := by
  classical
  constructor
  · intro hf n
    obtain ⟨w, hw, y, hy⟩ := hf n
    refine (finite_support_of_mem_finSupp k hw).subset fun i hi => ?_
    by_contra hwi
    have hwi' : w i = 0 := not_not.1 hwi
    refine hi ⟨y i, ?_⟩
    have := congrFun hy i
    simpa [hwi'] using this
  · intro hf n
    have key : ∀ i, i ∉ (hf n).toFinset → ∃ y : k⟦X⟧, f i = (X ^ n : k⟦X⟧) • y := fun i hi =>
      not_not.1 fun h => hi ((hf n).mem_toFinset.2 h)
    refine ⟨_, sum_single_mem_finSupp k (hf n).toFinset f,
      fun i => if hi : i ∈ (hf n).toFinset then 0 else (key i hi).choose, ?_⟩
    funext i
    rw [Pi.sub_apply, sum_single_apply, Pi.smul_apply]
    by_cases hi : i ∈ (hf n).toFinset
    · rw [if_pos hi, dif_pos hi, mul_one, sub_self, smul_zero]
    · rw [if_neg hi, dif_neg hi, sub_zero]
      exact (key i hi).choose_spec

/-- The sequence `(Xⁱ)` is in the closure of the finitely supported sequences. -/
theorem X_pow_mem_closure_finSupp :
    (fun i : ℕ => (X : k⟦X⟧) ^ i) ∈ closure k (finSupp k) :=
  (mem_closure_finSupp_iff k _).2 (isZeroConvergent_X_pow k)

/-- The sequence `(Xⁱ)` is not finitely supported, when `k` is nontrivial: the submodule of
finitely supported sequences is not closed. -/
theorem X_pow_not_mem_finSupp [Nontrivial k] :
    (fun i : ℕ => (X : k⟦X⟧) ^ i) ∉ finSupp k := fun h =>
  (finite_support_of_mem_finSupp k h).not_infinite
    (Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ =>
      absurd (hb (show b + 1 ∈ {i | (X : k⟦X⟧) ^ i ≠ 0} from X_pow_ne_zero k _)) (by simp))

/-- The constant sequence `1` is not in the closure of the finitely supported sequences, when
`k` is nontrivial: that submodule is not dense. -/
theorem one_not_mem_closure_finSupp [Nontrivial k] :
    (fun _ : ℕ => (1 : k⟦X⟧)) ∉ closure k (finSupp k) := fun h =>
  ((mem_closure_finSupp_iff k _).1 h 1).not_infinite
    (Set.infinite_of_forall_exists_gt fun a => ⟨a + 1, fun ⟨y, hy⟩ => one_ne_X_pow_mul k y hy,
      Nat.lt_succ_self a⟩)

/-! ### Convergent span -/

/-- A family that vanishes outside a finite set has the finite sum as its sum. -/
theorem hasSum_sum (F : Finset ι) (x : ι → V) (hx : ∀ i, i ∉ F → x i = 0) :
    HasSum k x (∑ i ∈ F, x i) := fun _ =>
  ⟨F, fun G hG => ⟨0, by
    rw [Finset.sum_subset hG fun i _ hi => hx i hi, sub_self, smul_zero]⟩⟩

/-- The convergent span contains the span. -/
theorem span_le_convergentSpan (b : ι → V) :
    Submodule.span k⟦X⟧ (Set.range b) ≤ convergentSpan k b := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, fun n => (Set.finite_singleton i).subset fun j hj => ?_, ?_⟩
  · by_contra hji
    exact hj ⟨0, by rw [Pi.single_eq_of_ne hji, smul_zero]⟩
  · have h := hasSum_sum k {i} (fun j => (Pi.single i 1 : ι → k⟦X⟧) j • b j) fun j hj => by
      rw [Pi.single_eq_of_ne (fun h => hj (Finset.mem_singleton.2 h)), zero_smul]
    simpa using h

/-- The convergent span is contained in the closure of the span. -/
theorem convergentSpan_le_closure (b : ι → V) :
    convergentSpan k b ≤ closure k (Submodule.span k⟦X⟧ (Set.range b)) := by
  rintro x ⟨a, -, hx⟩ n
  obtain ⟨F, hF⟩ := hx n
  obtain ⟨y, hy⟩ := hF F subset_rfl
  exact ⟨_, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), y, hy⟩

/-- The convergent span of the zero family is the closure of `0`: the sums are those of the `h`-adic
topology, so in a module that is not separated they are not unique. -/
theorem convergentSpan_zero : convergentSpan k (0 : ι → V) = closure k ⊥ := by
  refine le_antisymm ((convergentSpan_le_closure k _).trans (closure_mono k ?_)) fun x hx => ?_
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.zero_mem _)
  · refine ⟨0, fun n => Set.finite_empty.subset fun i hi => hi ⟨0, by simp⟩, fun n => ?_⟩
    obtain ⟨y, hy⟩ := (mem_closure_bot_iff k x).1 hx n
    exact ⟨∅, fun G _ => ⟨y, by simpa using hy⟩⟩

/-- For a finite family in a separated module the convergent span is the span. -/
theorem convergentSpan_eq_span_of_finite [Finite ι]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] (b : ι → V) :
    convergentSpan k b = Submodule.span k⟦X⟧ (Set.range b) := by
  cases nonempty_fintype ι
  refine le_antisymm ?_ (span_le_convergentSpan k b)
  rintro x ⟨a, -, hx⟩
  have h0 : x - ∑ i, a i • b i = 0 :=
    (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => by
      obtain ⟨F, hF⟩ := hx n
      exact hF Finset.univ (Finset.subset_univ F)
  rw [sub_eq_zero.1 h0]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The convergent span of a topological basis is the whole module. -/
theorem convergentSpan_eq_top {e : ι → V} (he : IsTopologicalBasis k e) :
    convergentSpan k e = ⊤ :=
  top_le_iff.1 fun x _ => by
    obtain ⟨a, ⟨ha, hx⟩, -⟩ := he.existsUnique_coord x
    exact ⟨a, ha, hx⟩

/-- The dilated unit sequences `Xⁱ δᵢ` in `ℕ → k⟦X⟧`. -/
noncomputable def dil (i : ℕ) : ℕ → k⟦X⟧ :=
  Pi.single i (X ^ i)

/-- The convergent span of the dilated unit sequences consists of the sequences `(aᵢ Xⁱ)` with
`(aᵢ)` a `0`-convergent sequence. -/
theorem mem_convergentSpan_dil_iff (f : ℕ → k⟦X⟧) :
    f ∈ convergentSpan k (dil k) ↔
      ∃ a : ℕ → k⟦X⟧, IsZeroConvergent k a ∧ ∀ i, f i = a i * X ^ i := by
  classical
  constructor
  · rintro ⟨a, ha, hf⟩
    refine ⟨a, ha, fun j => ?_⟩
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_X_pow_dvd k fun n => ?_
    obtain ⟨F, hF⟩ := hf n
    obtain ⟨y, hy⟩ := hF (insert j F) (Finset.subset_insert j F)
    refine ⟨y j, ?_⟩
    have h := congrFun hy j
    simp only [dil] at h
    rw [Pi.sub_apply, sum_single_apply, if_pos (Finset.mem_insert_self j F), Pi.smul_apply] at h
    exact h
  · rintro ⟨a, ha, hf⟩
    refine ⟨a, ha, fun n => ⟨(ha n).toFinset, fun G hG => ?_⟩⟩
    have key : ∀ i, i ∉ G → ∃ y : k⟦X⟧, a i = (X ^ n : k⟦X⟧) • y := fun i hi =>
      not_not.1 fun h => hi (hG ((ha n).mem_toFinset.2 h))
    refine ⟨fun i => if hi : i ∈ G then 0 else (key i hi).choose * X ^ i, ?_⟩
    funext i
    simp only [dil]
    rw [Pi.sub_apply, sum_single_apply, Pi.smul_apply]
    by_cases hi : i ∈ G
    · rw [if_pos hi, dif_pos hi, hf i, sub_self, smul_zero]
    · rw [if_neg hi, dif_neg hi, sub_zero, hf i]
      conv_lhs => rw [(key i hi).choose_spec]
      rw [smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The sequence `(X²ⁱ)` is a convergent combination of the dilated unit sequences. -/
theorem X_pow_two_mul_mem_convergentSpan_dil :
    (fun i : ℕ => (X : k⟦X⟧) ^ (2 * i)) ∈ convergentSpan k (dil k) :=
  (mem_convergentSpan_dil_iff k _).2
    ⟨fun i => X ^ i, isZeroConvergent_X_pow k, fun i => by rw [two_mul, pow_add]⟩

/-- The span of the dilated unit sequences consists of finitely supported sequences. -/
theorem span_dil_le_finSupp : Submodule.span k⟦X⟧ (Set.range (dil k)) ≤ finSupp k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have h : dil k i = (X ^ i : k⟦X⟧) • (Pi.single i 1 : ℕ → k⟦X⟧) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [dil]
    · simp [dil, Pi.single_eq_of_ne hji]
  rw [SetLike.mem_coe, h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The sequence `(X²ⁱ)` is not a finite combination of the dilated unit sequences, when `k` is
nontrivial: the convergent span is larger than the span. -/
theorem X_pow_two_mul_not_mem_span_dil [Nontrivial k] :
    (fun i : ℕ => (X : k⟦X⟧) ^ (2 * i)) ∉ Submodule.span k⟦X⟧ (Set.range (dil k)) := fun h =>
  (finite_support_of_mem_finSupp k (span_dil_le_finSupp k h)).not_infinite
    (Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ =>
      absurd (hb (show b + 1 ∈ {i | (X : k⟦X⟧) ^ (2 * i) ≠ 0} from X_pow_ne_zero k _))
        (by simp))

/-- The sequence `(Xⁱ)` is in the closure of the span of the dilated unit sequences. -/
theorem X_pow_mem_closure_span_dil :
    (fun i : ℕ => (X : k⟦X⟧) ^ i) ∈ closure k (Submodule.span k⟦X⟧ (Set.range (dil k))) := by
  classical
  intro n
  refine ⟨∑ i ∈ Finset.range n, (1 : k⟦X⟧) • dil k i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    fun i => if i < n then 0 else X ^ (i - n), ?_⟩
  funext i
  simp only [dil]
  rw [Pi.sub_apply, sum_single_apply, Pi.smul_apply]
  by_cases hi : i < n
  · rw [if_pos (Finset.mem_range.2 hi), if_pos hi, one_mul, sub_self, smul_zero]
  · rw [if_neg fun h => hi (Finset.mem_range.1 h), if_neg hi, sub_zero, smul_eq_mul, ← pow_add,
      Nat.add_sub_cancel' (not_lt.1 hi)]

/-- Every entry of a finite combination of the dilated unit sequences is divisible by the
matching power of `X`. -/
theorem exists_eq_mul_X_pow_of_mem_span_dil {w : ℕ → k⟦X⟧}
    (hw : w ∈ Submodule.span k⟦X⟧ (Set.range (dil k))) (i : ℕ) :
    ∃ c : k⟦X⟧, w i = c * X ^ i := by
  classical
  refine Submodule.span_induction (p := fun w _ => ∃ c : k⟦X⟧, w i = c * X ^ i) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨1, by simp [dil]⟩
    · exact ⟨0, by simp [dil, Pi.single_eq_of_ne hij]⟩
  · exact ⟨0, by simp⟩
  · rintro g g' _ _ ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [Pi.add_apply, hc, hc', add_mul]⟩
  · rintro r g _ ⟨c, hc⟩
    exact ⟨r * c, by rw [Pi.smul_apply, hc, smul_eq_mul, mul_assoc]⟩

/-- The closure of the span of the dilated unit sequences `Xⁱ δᵢ` consists of the sequences
`(aᵢ Xⁱ)` with `(aᵢ)` an arbitrary sequence of power series, determined by the sequence: the
closure is a formal series module on the dilated unit sequences, where the convergent span
allows the `0`-convergent `(aᵢ)` only. -/
theorem mem_closure_span_dil_iff (f : ℕ → k⟦X⟧) :
    f ∈ closure k (Submodule.span k⟦X⟧ (Set.range (dil k))) ↔
      ∃! a : ℕ → k⟦X⟧, ∀ i, f i = a i * X ^ i := by
  classical
  constructor
  · intro hf
    have key : ∀ i, ∃ c : k⟦X⟧, f i = c * X ^ i := fun i => by
      obtain ⟨w, hw, y, hy⟩ := hf i
      obtain ⟨c, hc⟩ := exists_eq_mul_X_pow_of_mem_span_dil k hw i
      refine ⟨c + y i, ?_⟩
      have h := congrFun hy i
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc] at h
      rw [add_mul, mul_comm (y i), ← h]
      abel
    refine ⟨fun i => (key i).choose, fun i => (key i).choose_spec, fun a' ha' => ?_⟩
    funext i
    ext m
    have h := congrArg (PowerSeries.coeff (m + i)) (((key i).choose_spec).symm.trans (ha' i))
    rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mul_X_pow] at h
    exact h.symm
  · rintro ⟨a, hf, -⟩ n
    refine ⟨∑ i ∈ Finset.range n, a i • dil k i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      fun i => if i < n then 0 else a i * X ^ (i - n), ?_⟩
    funext i
    simp only [dil]
    rw [Pi.sub_apply, sum_single_apply, Pi.smul_apply]
    by_cases hi : i < n
    · rw [if_pos (Finset.mem_range.2 hi), if_pos hi, hf i, sub_self, smul_zero]
    · rw [if_neg fun h => hi (Finset.mem_range.1 h), if_neg hi, sub_zero, hf i, smul_eq_mul,
        mul_left_comm, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hi)]

/-- The sequence `(Xⁱ)` is not a convergent combination of the dilated unit sequences, when `k`
is nontrivial: the convergent span is not closed. -/
theorem X_pow_not_mem_convergentSpan_dil [Nontrivial k] :
    (fun i : ℕ => (X : k⟦X⟧) ^ i) ∉ convergentSpan k (dil k) := fun h => by
  obtain ⟨a, ha, hf⟩ := (mem_convergentSpan_dil_iff k _).1 h
  refine (ha 1).not_infinite (Set.infinite_of_forall_exists_gt fun i => ⟨i + 1, ?_,
    Nat.lt_succ_self i⟩)
  rintro ⟨y, hy⟩
  have h1 : PowerSeries.coeff 0 (a (i + 1)) = 1 := by
    have h2 := congrArg (PowerSeries.coeff (0 + (i + 1))) (hf (i + 1))
    rw [PowerSeries.coeff_mul_X_pow] at h2
    rw [← h2]
    simp [PowerSeries.coeff_X_pow]
  rw [hy, smul_eq_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h1
  exact zero_ne_one h1

/-! ### Sums -/

/-- In a separated module a family has at most one sum. -/
theorem hasSum_unique [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V} {s s' : V}
    (h : HasSum k x s) (h' : HasSum k x s') : s = s' := by
  classical
  rw [← sub_eq_zero]
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨F, hF⟩ := h n
  obtain ⟨F', hF'⟩ := h' n
  obtain ⟨y, hy⟩ := hF (F ∪ F') Finset.subset_union_left
  obtain ⟨y', hy'⟩ := hF' (F ∪ F') Finset.subset_union_right
  exact ⟨y - y', by rw [smul_sub, ← hy, ← hy']; abel⟩

/-- **Finite sums.** The sum of a family that vanishes outside a finite set `F` is its finite sum
over `F`, in every module, separated or not. -/
theorem tsum_eq_sum_of_forall_notMem (F : Finset ι) (x : ι → V) (hx : ∀ i, i ∉ F → x i = 0) :
    tsum k x = ∑ i ∈ F, x i := by
  have hs : Function.support x ⊆ F := fun i hi => by_contra fun h => hi (hx i h)
  rw [tsum, if_pos (F.finite_toSet.subset hs), finsum_eq_sum_of_support_subset x hs]

/-- The sum of a finite family is its finite sum, in every module. -/
theorem tsum_eq_sum [Fintype ι] (x : ι → V) : tsum k x = ∑ i, x i :=
  tsum_eq_sum_of_forall_notMem k Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- The value of the sum of a family that has exactly one sum is that sum. -/
theorem tsum_eq_of_forall_eq {x : ι → V} {s : V} (h : HasSum k x s)
    (hu : ∀ t : V, HasSum k x t → t = s) : tsum k x = s := by
  by_cases hf : (Function.support x).Finite
  · have h0 : ∀ i, i ∉ hf.toFinset → x i = 0 := fun i hi => by simpa using hi
    rw [tsum_eq_sum_of_forall_notMem k hf.toFinset x h0]
    exact hu _ (hasSum_sum k hf.toFinset x h0)
  · have hx : ∃! s : V, HasSum k x s := ⟨s, h, hu⟩
    rw [tsum, if_neg hf, dif_pos hx]
    exact hu _ hx.exists.choose_spec

/-- In a separated module the sum of a family that has a sum is that sum. -/
theorem tsum_eq [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V} {s : V}
    (h : HasSum k x s) : tsum k x = s :=
  tsum_eq_of_forall_eq k h fun _ ht => hasSum_unique k ht h

/-- The sum of a family without a sum is `0`. -/
theorem tsum_eq_zero {x : ι → V} (h : ¬ ∃ s : V, HasSum k x s) : tsum k x = 0 := by
  rw [tsum, if_neg fun hf => h ⟨_, hasSum_sum k hf.toFinset x fun i hi => by simpa using hi⟩,
    dif_neg fun hx => h hx.exists]

/-- A family with infinitely many members other than `0` and two different sums, as there are in a
module that is not separated, has the value `0`: no sum is chosen. -/
theorem tsum_eq_zero_of_ne {x : ι → V} (hx : (Function.support x).Infinite) {s t : V}
    (hs : HasSum k x s) (ht : HasSum k x t) (hne : s ≠ t) : tsum k x = 0 := by
  rw [tsum, if_neg hx, dif_neg fun hu => hne (hu.unique hs ht)]

/-- In a module in which every element is divisible by every power of `X` every element is a sum
of every family. The value of the sum is the finite sum for a finite family, and `0` for a family
with infinitely many members other than `0`. -/
theorem tsum_of_forall_divisible [Nontrivial V]
    (hdiv : ∀ (v : V) (n : ℕ), ∃ y : V, v = (X ^ n : k⟦X⟧) • y) (x : ι → V) :
    (∀ s : V, HasSum k x s) ∧ tsum k x = ∑ᶠ i, x i := by
  have hall : ∀ s : V, HasSum k x s := fun s n => ⟨∅, fun G _ => hdiv _ n⟩
  refine ⟨hall, ?_⟩
  by_cases hf : (Function.support x).Finite
  · exact if_pos hf
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rw [tsum_eq_zero_of_ne k hf (hall v) (hall 0) hv, finsum_of_infinite_support hf]

/-- **Laurent series.** In the field of Laurent series over a field, in which the variable is
invertible, every element is a sum of the family with the one member `1`; the value of the sum
is `1`. -/
theorem tsum_one_laurentSeries (K : Type*) [Field K] :
    (∀ s : LaurentSeries K, HasSum K (fun _ : Unit => (1 : LaurentSeries K)) s) ∧
      tsum K (fun _ : Unit => (1 : LaurentSeries K)) = 1 := by
  refine ⟨(tsum_of_forall_divisible K (fun v n => ?_) _).1, by rw [tsum_eq_sum]; simp⟩
  have hX : algebraMap K⟦X⟧ (LaurentSeries K) (X ^ n) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K⟦X⟧ (LaurentSeries K))]
    exact pow_ne_zero n PowerSeries.X_ne_zero
  exact ⟨(algebraMap K⟦X⟧ (LaurentSeries K) (X ^ n))⁻¹ * v, by
    rw [Algebra.smul_def, mul_inv_cancel_left₀ hX]⟩

/-- In a separated module the sum is Mathlib's unconditional sum `∑' i, x i` for Mathlib's adic
topology of the ideal `(X)` on `V`, for every family: the sum when there is one, and `0`
otherwise. -/
theorem tsum_eq_tsum_adic [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] (x : ι → V) :
    tsum k x = @_root_.tsum V ι _ ((Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V) x
      (SummationFilter.unconditional ι) := by
  let _ : TopologicalSpace V := (Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V
  have : T2Space V := t2Space_adicTopology k V
  by_cases hx : ∃ s : V, HasSum k x s
  · obtain ⟨s, hs⟩ := hx
    rw [tsum_eq k hs]
    exact ((hasSum_iff_hasSum_adicTopology k x s).1 hs).tsum_eq.symm
  · rw [tsum_eq_zero k hx]
    exact (tsum_eq_zero_of_not_summable fun ⟨s, hs⟩ =>
      hx ⟨s, (hasSum_iff_hasSum_adicTopology k x s).2 hs⟩).symm

/-- In a complete module every `0`-convergent family has a sum. -/
theorem exists_hasSum [IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V}
    (hx : IsZeroConvergent k x) : ∃ s : V, HasSum k x s := by
  classical
  have hmem : ∀ n i, i ∉ (hx n).toFinset → ∃ y : V, x i = (X ^ n : k⟦X⟧) • y := fun n i hi =>
    not_not.1 fun h => hi ((hx n).mem_toFinset.2 h)
  have hdiv : ∀ (m : ℕ) (G : Finset ι), Disjoint G (hx m).toFinset →
      ∃ y : V, ∑ i ∈ G, x i = (X ^ m : k⟦X⟧) • y := by
    intro m G hG
    choose! y hy using hmem m
    exact ⟨∑ i ∈ G, y i, by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => hy i (Finset.disjoint_left.1 hG hi)⟩
  have hmono : ∀ {m n : ℕ}, m ≤ n → (hx m).toFinset ⊆ (hx n).toFinset := by
    intro m n hmn i hi
    by_contra hin
    obtain ⟨y, hy⟩ := hmem n i hin
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (hx m).mem_toFinset.1 hi ⟨(X ^ d : k⟦X⟧) • y, by rw [hy, smul_smul, pow_add]⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› (f := fun n => ∑ i ∈ (hx n).toFinset, x i)
    (fun {m n} hmn => (Hadic.smodEq_span_pow_iff (X : k⟦X⟧)).2 (by
      obtain ⟨y, hy⟩ := hdiv m ((hx n).toFinset \ (hx m).toFinset) Finset.sdiff_disjoint
      refine ⟨-y, ?_⟩
      rw [smul_neg, ← hy, ← Finset.sum_sdiff (hmono hmn)]
      abel))
  refine ⟨L, fun n => ⟨(hx n).toFinset, fun G hG => ?_⟩⟩
  obtain ⟨z, hz⟩ := (Hadic.smodEq_span_pow_iff (X : k⟦X⟧)).1 (hL n)
  obtain ⟨y, hy⟩ := hdiv n (G \ (hx n).toFinset) Finset.sdiff_disjoint
  refine ⟨-z - y, ?_⟩
  rw [smul_sub, smul_neg, ← hz, ← hy, ← Finset.sum_sdiff hG]
  abel

/-- In a complete separated module the sum of a `0`-convergent family is a sum of the family. -/
theorem hasSum_tsum [IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) V]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V}
    (hx : IsZeroConvergent k x) : HasSum k x (tsum k x) := by
  obtain ⟨s, hs⟩ := exists_hasSum k hx
  rw [tsum_eq k hs]
  exact hs

/-- The geometric series: the powers of `X` have the sum `1 + X + X² + ⋯`. -/
theorem hasSum_X_pow :
    HasSum k (fun i : ℕ => (X : k⟦X⟧) ^ i) (PowerSeries.mk fun _ => (1 : k)) := by
  classical
  intro n
  refine ⟨Finset.range n, fun G hG => ?_⟩
  have hdvd : (X : k⟦X⟧) ^ n ∣ PowerSeries.mk (fun _ => (1 : k)) - ∑ i ∈ G, (X : k⟦X⟧) ^ i := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_X_pow]
    rw [Finset.sum_ite_eq G m fun _ => (1 : k), if_pos (hG (Finset.mem_range.2 hm)), sub_self]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by rw [hc, smul_eq_mul]⟩

/-- The sum of the geometric series is the inverse of `1 - X`. -/
theorem one_sub_X_mul_tsum_X_pow :
    (1 - X) * tsum k (fun i : ℕ => (X : k⟦X⟧) ^ i) = 1 := by
  rw [tsum_eq k (hasSum_X_pow k)]
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  cases m with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

/-- The constant family `1` on `ℕ` has no sum, when `k` is nontrivial. -/
theorem not_hasSum_one [Nontrivial k] (s : k⟦X⟧) :
    ¬ HasSum k (fun _ : ℕ => (1 : k⟦X⟧)) s := fun h => by
  classical
  obtain ⟨F, hF⟩ := h 1
  obtain ⟨j, hj⟩ := F.exists_notMem
  obtain ⟨y, hy⟩ := hF F subset_rfl
  obtain ⟨y', hy'⟩ := hF (insert j F) (Finset.subset_insert j F)
  rw [Finset.sum_insert hj] at hy'
  exact one_ne_X_pow_mul k (y - y') (by rw [smul_sub, ← hy, ← hy']; abel)

/-- The sum of the constant family `1` on `ℕ` is `0`, the value for a family without a sum. -/
theorem tsum_one [Nontrivial k] : tsum k (fun _ : ℕ => (1 : k⟦X⟧)) = 0 :=
  tsum_eq_zero k fun ⟨s, hs⟩ => not_hasSum_one k s hs

/-- The unit sequences `δᵢ` have no sum in the module of all sequences of power series, when `k`
is nontrivial, although in every coordinate only one of them is nonzero: convergence is in the
`h`-adic topology, not coordinate by coordinate. -/
theorem not_hasSum_single [Nontrivial k] (s : ℕ → k⟦X⟧) :
    ¬ HasSum k (fun i : ℕ => (Pi.single i 1 : ℕ → k⟦X⟧)) s := fun h => by
  classical
  obtain ⟨F, hF⟩ := h 1
  obtain ⟨j, hj⟩ := F.exists_notMem
  obtain ⟨y, hy⟩ := hF F subset_rfl
  obtain ⟨y', hy'⟩ := hF (insert j F) (Finset.subset_insert j F)
  rw [Finset.sum_insert hj] at hy'
  have h1 : (Pi.single j 1 : ℕ → k⟦X⟧) = (X ^ 1 : k⟦X⟧) • (y - y') := by
    rw [smul_sub, ← hy, ← hy']; abel
  have h2 := congrFun h1 j
  rw [Pi.single_eq_same, Pi.smul_apply] at h2
  exact one_ne_X_pow_mul k _ h2

/-- The value of the sum on the unit sequences `δᵢ` is `0`, not the constant sequence `1`. -/
theorem tsum_single [Nontrivial k] :
    tsum k (fun i : ℕ => (Pi.single i 1 : ℕ → k⟦X⟧)) = 0 :=
  tsum_eq_zero k fun ⟨s, hs⟩ => not_hasSum_single k s hs

/-- A family and its reindexing along a bijection have the same sums. -/
theorem hasSum_comp_equiv {κ : Type*} (e : κ ≃ ι) {x : ι → V} {s : V} (h : HasSum k x s) :
    HasSum k (fun j => x (e j)) s := fun n => by
  classical
  obtain ⟨F, hF⟩ := h n
  refine ⟨F.map e.symm.toEmbedding, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF (G.map e.toEmbedding) fun i hi => by
    have := hG (Finset.mem_map_of_mem e.symm.toEmbedding hi)
    exact Finset.mem_map.2 ⟨e.symm i, this, by simp⟩
  exact ⟨y, by rw [← hy, Finset.sum_map]; rfl⟩

/-- In a separated module the sum does not depend on the indexing: reindexing a family along a
bijection does not change its sum (nor the value `0` when there is no sum). -/
theorem tsum_comp_equiv [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {κ : Type*} (e : κ ≃ ι)
    (x : ι → V) : tsum k (fun j => x (e j)) = tsum k x := by
  by_cases h : ∃ s : V, HasSum k x s
  · obtain ⟨s, hs⟩ := h
    rw [tsum_eq k hs, tsum_eq k (hasSum_comp_equiv k e hs)]
  · rw [tsum_eq_zero k h, tsum_eq_zero k]
    rintro ⟨s, hs⟩
    refine h ⟨s, ?_⟩
    have := hasSum_comp_equiv k e.symm hs
    simpa using this

/-- In a separated algebra over `k⟦X⟧`, multiplication on the left by a fixed element passes
through the sum of a family that has a sum. -/
theorem tsum_mul_left {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] (a : A) {x : ι → A} {s : A} (h : HasSum k x s) :
    tsum k (fun i => a * x i) = a * tsum k x := by
  rw [tsum_eq k h]
  refine tsum_eq k fun n => ?_
  obtain ⟨F, hF⟩ := h n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF G hG
  exact ⟨a * y, by rw [← Finset.mul_sum, ← mul_sub, hy, mul_smul_comm]⟩

/-- In a separated algebra over `k⟦X⟧`, multiplication on the right by a fixed element passes
through the sum of a family that has a sum. -/
theorem tsum_mul_right {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] (a : A) {x : ι → A} {s : A} (h : HasSum k x s) :
    tsum k (fun i => x i * a) = tsum k x * a := by
  rw [tsum_eq k h]
  refine tsum_eq k fun n => ?_
  obtain ⟨F, hF⟩ := h n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF G hG
  exact ⟨y * a, by rw [← Finset.sum_mul, ← sub_mul, hy, smul_mul_assoc]⟩

/-- In a separated module the sum is additive: for two families that have sums, the sum of the
family `xᵢ + yᵢ` is the sum of the two sums. -/
theorem tsum_add [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x y : ι → V} {s t : V}
    (hx : HasSum k x s) (hy : HasSum k y t) :
    tsum k (fun i => x i + y i) = tsum k x + tsum k y := by
  classical
  rw [tsum_eq k hx, tsum_eq k hy]
  refine tsum_eq k fun n => ?_
  obtain ⟨F, hF⟩ := hx n
  obtain ⟨F', hF'⟩ := hy n
  refine ⟨F ∪ F', fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF G (Finset.union_subset_iff.1 hG).1
  obtain ⟨v, hv⟩ := hF' G (Finset.union_subset_iff.1 hG).2
  exact ⟨u + v, by rw [Finset.sum_add_distrib, smul_add, ← hu, ← hv]; abel⟩

/-- Every power series is the sum of its monomials: the family `aᵢ Xⁱ` has the sum
`a₀ + a₁ X + a₂ X² + ⋯`. -/
theorem tsum_monomial (a : ℕ → k) :
    tsum k (fun i : ℕ => PowerSeries.monomial i (a i)) = PowerSeries.mk a := by
  classical
  refine tsum_eq k fun n => ⟨Finset.range n, fun G hG => ?_⟩
  have hdvd : (X : k⟦X⟧) ^ n ∣ PowerSeries.mk a - ∑ i ∈ G, PowerSeries.monomial i (a i) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq G m fun i => a i, if_pos (hG (Finset.mem_range.2 hm)), sub_self]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by rw [hc, smul_eq_mul]⟩

/-! ### Further values of sums and convergent spans -/

/-- The dilated unit sequences `Xⁱ δᵢ` are a family with a sum in the module of all sequences:
the sequence `(Xⁱ)`. -/
theorem hasSum_dil : HasSum k (dil k) fun i : ℕ => (X : k⟦X⟧) ^ i := by
  classical
  intro n
  refine ⟨Finset.range n, fun G hG => ⟨fun i => if i ∈ G then 0 else X ^ (i - n), ?_⟩⟩
  funext i
  have h := sum_single_apply k G (fun _ => 1) (fun i => (X : k⟦X⟧) ^ i) i
  simp only [one_smul] at h
  simp only [dil]
  rw [Pi.sub_apply, h, Pi.smul_apply]
  by_cases hi : i ∈ G
  · rw [if_pos hi, if_pos hi, one_mul, sub_self, smul_zero]
  · have hni : n ≤ i := not_lt.1 fun hlt => hi (hG (Finset.mem_range.2 hlt))
    rw [if_neg hi, if_neg hi, sub_zero, smul_eq_mul, ← pow_add, Nat.add_sub_cancel' hni]

/-- The sum of the dilated unit sequences `Xⁱ δᵢ`, in the module of all sequences of power
series, is the sequence `(Xⁱ)`: a sum of infinitely many nonzero members, which is not a
convergent combination of them with `0`-convergent coefficients. -/
theorem tsum_dil : tsum k (dil k) = fun i : ℕ => (X : k⟦X⟧) ^ i := by
  classical
  refine tsum_eq_of_forall_eq k (hasSum_dil k) fun s hs => ?_
  funext j
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_X_pow_dvd k fun n => ?_
  obtain ⟨F, hF⟩ := hs n
  obtain ⟨F', hF'⟩ := hasSum_dil k n
  obtain ⟨y, hy⟩ := hF (F ∪ F') Finset.subset_union_left
  obtain ⟨y', hy'⟩ := hF' (F ∪ F') Finset.subset_union_right
  refine ⟨y j - y' j, ?_⟩
  have h := congrFun hy j
  have h' := congrFun hy' j
  rw [Pi.sub_apply, Pi.smul_apply] at h h'
  rw [smul_sub, ← h, ← h']
  abel

/-- The convergent span of the unit sequences `δᵢ` in the module of all sequences of power
series is the submodule of the `0`-convergent sequences. -/
theorem mem_convergentSpan_single_iff (f : ℕ → k⟦X⟧) :
    f ∈ convergentSpan k (fun i : ℕ => (Pi.single i 1 : ℕ → k⟦X⟧)) ↔ IsZeroConvergent k f := by
  classical
  constructor
  · rintro ⟨a, ha, hf⟩
    have hfa : f = a := by
      funext j
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_X_pow_dvd k fun n => ?_
      obtain ⟨F, hF⟩ := hf n
      obtain ⟨y, hy⟩ := hF (insert j F) (Finset.subset_insert j F)
      refine ⟨y j, ?_⟩
      have h := congrFun hy j
      rw [Pi.sub_apply, sum_single_apply, if_pos (Finset.mem_insert_self j F), Pi.smul_apply,
        mul_one] at h
      exact h
    rw [hfa]
    exact ha
  · intro hf
    refine ⟨f, hf, fun n => ⟨(hf n).toFinset, fun G hG => ?_⟩⟩
    have key : ∀ i, i ∉ G → ∃ y : k⟦X⟧, f i = (X ^ n : k⟦X⟧) • y := fun i hi =>
      not_not.1 fun h => hi (hG ((hf n).mem_toFinset.2 h))
    refine ⟨fun i => if hi : i ∈ G then 0 else (key i hi).choose, ?_⟩
    funext i
    rw [Pi.sub_apply, sum_single_apply, Pi.smul_apply]
    by_cases hi : i ∈ G
    · rw [if_pos hi, dif_pos hi, mul_one, sub_self, smul_zero]
    · rw [if_neg hi, dif_neg hi, sub_zero]
      exact (key i hi).choose_spec

/-- The convergent span of the dilated unit sequences is not closed, when `k` is nontrivial. -/
theorem closure_convergentSpan_dil_ne [Nontrivial k] :
    closure k (convergentSpan k (dil k)) ≠ convergentSpan k (dil k) := fun h =>
  X_pow_not_mem_convergentSpan_dil k
    (h ▸ closure_mono k (span_le_convergentSpan k (dil k)) (X_pow_mem_closure_span_dil k))

/-! ### Coordinates: formulas (7) and (8) of the source -/

/-- Formula (7) of the source: in a module with a topological basis `e`, every element `x` is
the sum `∑ xᵢ eᵢ` of a unique `0`-convergent family of coordinates. -/
theorem existsUnique_tsum_coord {e : ι → V} (he : IsTopologicalBasis k e) (x : V) :
    ∃! a : ι → k⟦X⟧, IsZeroConvergent k a ∧ tsum k (fun i => a i • e i) = x := by
  have := he.isAdicComplete.toIsHausdorff
  have := he.isAdicComplete.toIsPrecomplete
  obtain ⟨a, ⟨ha, hx⟩, huniq⟩ := he.existsUnique_coord x
  refine ⟨a, ⟨ha, tsum_eq k hx⟩, fun a' ha' => huniq a' ⟨ha'.1, ?_⟩⟩
  have h := hasSum_tsum k (ha'.1.smul_right k e)
  rwa [ha'.2] at h

/-- Formula (8) of the source: for a topological basis `e` and scalars `c i` that are not zero
divisors, every element of the convergent span `V(c)` of the family `c i • e i` has a unique
presentation `x = ∑ xᵢ (cᵢ eᵢ)` with a `0`-convergent family `(xᵢ)`. -/
theorem existsUnique_coord_of_mem_convergentSpan {e : ι → V} (he : IsTopologicalBasis k e)
    {c : ι → k⟦X⟧} (hc : ∀ i, c i ∈ nonZeroDivisors k⟦X⟧) {x : V}
    (hx : x ∈ convergentSpan k fun i => c i • e i) :
    ∃! a : ι → k⟦X⟧, IsZeroConvergent k a ∧ HasSum k (fun i => a i • c i • e i) x := by
  obtain ⟨a, ha, hax⟩ := hx
  have key : ∀ a' : ι → k⟦X⟧, IsZeroConvergent k a' →
      HasSum k (fun i => a' i • c i • e i) x →
      IsZeroConvergent k (fun i => a' i * c i) ∧ HasSum k (fun i => (a' i * c i) • e i) x :=
    fun a' ha' h' => ⟨fun n => (ha' n).subset fun i hi => by
      by_contra hcon
      obtain ⟨y, hy⟩ := not_not.1 hcon
      exact hi ⟨y * c i, by
        show a' i * c i = _
        rw [hy, smul_eq_mul, smul_eq_mul, mul_assoc]⟩,
      by simpa only [mul_smul] using h'⟩
  refine ⟨a, ⟨ha, hax⟩, fun a' ha' => ?_⟩
  have h1 := (he.existsUnique_coord x).unique (key a' ha'.1 ha'.2) (key a ha hax)
  funext i
  exact (mul_cancel_right_mem_nonZeroDivisors (hc i)).1 (congrFun h1 i)

/-! ### The convergent span as a topological completion -/

/-- The convergent span is the topological completion of the span, in the sense of the source.
Let `V` be separated and complete and let the family `b` span the submodule `W`.  The inclusion
of `W` into `V` extends to exactly one linear map from the `h`-adic completion of `W` to `V`,
and the convergent span of `b` is the image of this map. -/
theorem convergentSpan_eq_range_of_span_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V]
    (b : ι → V) (W : Submodule k⟦X⟧ V) (hW : Submodule.span k⟦X⟧ (Set.range b) = W) :
    ∃ φ : moduleCompletion k W →ₗ[k⟦X⟧] V,
      (∀ w : W, φ (toModuleCompletion k W w) = w) ∧
        (∀ ψ : moduleCompletion k W →ₗ[k⟦X⟧] V,
          (∀ w : W, ψ (toModuleCompletion k W w) = w) → ψ = φ) ∧
        convergentSpan k b = LinearMap.range φ :=
  ⟨moduleCompletionLift k W.subtype, moduleCompletionLift_toModuleCompletion k W.subtype,
    fun ψ hψ => moduleCompletionLift_unique k W.subtype ψ hψ,
    convergentSpan_eq_range_moduleCompletionLift k b W hW⟩

/-- The topological completion of a submodule `W` of a separated and complete module `V`, the
image of the completion of `W` under the extension of the inclusion, is the convergent span of
the family of all elements of `W`. -/
theorem convergentSpan_subtype_eq_range [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V]
    (W : Submodule k⟦X⟧ V) (φ : moduleCompletion k W →ₗ[k⟦X⟧] V)
    (hφ : ∀ w : W, φ (toModuleCompletion k W w) = w) :
    convergentSpan k (fun w : W => (w : V)) = LinearMap.range φ := by
  have h : Set.range (fun w : W => (w : V)) = (W : Set V) := Subtype.range_coe_subtype
  rw [moduleCompletionLift_unique k W.subtype φ hφ]
  exact convergentSpan_eq_range_moduleCompletionLift k _ W (by rw [h, Submodule.span_eq])

end Hadic.ConvergentSanity
