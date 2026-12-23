import Canon.CobordismProgram.Noncompact.Proofs.Maxima.MemberChart
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fields spanning the tangents of the members

Over a compact part of a family there are finitely many fields, smooth along fibres and tangent to
the members, which span the tangents.  They can be chosen so that, at a compact set of critical
points of a function at each of which a curve in the member rises, the sum of the second
derivatives of the function along them is positive.

## Main results

* `CobordismProgram.Maxima.exists_spanningFields`.
* `CobordismProgram.Maxima.exists_positiveFields`.
* `CobordismProgram.Maxima.exists_goodFields`: both at once.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo.Framed (exists_bump)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] {S : Set (E × P)} {d : ℕ}
  {q : E × P}

omit [FiniteDimensional ℝ E] [TopologicalSpace P] [T2Space P] [CompactSpace P] in
/-- A multiple of a tangent field is tangent. -/
theorem IsTangentField.smul {X : E × P → E} (hX : IsTangentField X S) (b : E × P → ℝ) :
    IsTangentField (fun p ↦ b p • X p) S :=
  fun p hp ↦ Submodule.smul_mem _ _ (hX p hp)

/-- A tangent vector at a point extends to a tangent field of small support. -/
theorem exists_tangentField (hS : IsFibrewiseSubmanifold d S) (hq : q ∈ S) {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) {W : Set (E × P)}
    (hW : IsOpen W) (hqW : q ∈ W) :
    ∃ X : E × P → E, IsSmoothAlongFibres X univ ∧ IsTangentField X S ∧ X q = v ∧
      tsupport X ⊆ W := by
  obtain ⟨T, C, hqC, -⟩ := exists_memberChart hS hq
  have hD : IsOpen (W ∩ C.window ∩ C.coords ⁻¹' C.domain) :=
    (hW.inter C.isOpen_window).inter (C.isOpen_domain.preimage C.continuous_coords)
  have hqD : q ∈ W ∩ C.window ∩ C.coords ⁻¹' C.domain := ⟨⟨hqW, hqC⟩, (C.unique q hqC hq).1⟩
  obtain ⟨b, N, hb, -, hbD, -, hqN, hbN⟩ := exists_bump hD hqD
  let X : E × P → E := fun p ↦ b p • fibreDeriv C.sect (C.coords p) (C.proj v)
  have hsupp : tsupport X ⊆ tsupport b :=
    closure_mono fun p hp hb0 ↦ hp (by simp [X, hb0])
  refine ⟨X, IsSmoothAlongFibres.of_local fun p _ ↦ ?_, fun p hp ↦ ?_, ?_,
    fun p hp ↦ (hbD (hsupp hp)).1.1⟩
  · by_cases hp : p ∈ tsupport b
    · refine ⟨_, hD, hbD hp, HigherBord.isSmoothAlongFibres_smul hD (hb.mono (subset_univ _)) ?_⟩
      have h := ((C.smooth.fibreDeriv C.isOpen_domain).comp_left
        (ContinuousLinearMap.apply ℝ E (C.proj v))).comp_right C.isOpen_domain C.proj
      exact h.mono inter_subset_right
    · exact ⟨(tsupport b)ᶜ, (isClosed_tsupport b).isOpen_compl, hp,
        (HigherBord.isSmoothAlongFibres_const (0 : E)).congr (isClosed_tsupport b).isOpen_compl
          fun z hz ↦ by simp [X, image_eq_zero_of_notMem_tsupport hz]⟩
  · by_cases hb0 : b p = 0
    · simp [X, hb0]
    · have hpD := hbD (subset_tsupport _ hb0)
      refine Submodule.smul_mem _ _ ?_
      rw [C.tangent_eq hpD.1.2 hp]
      exact ⟨_, rfl⟩
  · simp [X, hbN hqN, C.fibreDeriv_proj hqC hq hv]

/-- Near a point finitely many tangent fields span the tangents. -/
theorem exists_localFrame (hS : IsFibrewiseSubmanifold d S) (hq : q ∈ S) :
    ∃ (V : Fin d → E × P → E) (N : Set (E × P)), IsOpen N ∧ q ∈ N ∧
      (∀ i, IsSmoothAlongFibres (V i) univ) ∧ (∀ i, IsTangentField (V i) S) ∧
      ∀ p ∈ N, p ∈ S → Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
        Submodule.span ℝ (range fun i ↦ V i p) := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)
  let B : Module.Basis (Fin d) ℝ T :=
    Module.finBasisOfFinrankEq ℝ T (hS.finrank_span_tangentConeAt hq)
  choose V hV hVT hVq _ using fun i ↦ exists_tangentField hS hq (B i).2 isOpen_univ trivial
  have hcont : Continuous fun p i ↦ V i p :=
    continuous_pi fun i ↦ continuousOn_univ.1 (hV i).continuousOn
  have hind : LinearIndependent ℝ fun i ↦ V i q := by
    simp only [hVq]
    exact B.linearIndependent.map' T.subtype T.ker_subtype
  refine ⟨V, (fun p i ↦ V i p) ⁻¹' {f | LinearIndependent ℝ f},
    isOpen_setOfPred_linearIndependent.preimage hcont, hind, hV, hVT, fun p hp hpS ↦ ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_).ge
  · rintro _ ⟨i, rfl⟩
    exact hVT i p hpS
  · rw [hS.finrank_span_tangentConeAt hpS]
    exact (finrank_span_eq_card hp).trans (Fintype.card_fin d)

/-- **Spanning fields.** Over a compact part of the members finitely many tangent fields span the
tangents. -/
theorem exists_spanningFields (hS : IsFibrewiseSubmanifold d S) {K : Set (E × P)}
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → E × P → E), (∀ i, IsSmoothAlongFibres (V i) univ) ∧
      (∀ i, IsTangentField (V i) S) ∧ ∀ p ∈ K,
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
          Submodule.span ℝ (range fun i ↦ V i p) := by
  choose V N hN hqN hV hVT hspan using fun q : K ↦ exists_localFrame hS (hKS q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hN fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hqN _⟩
  refine ⟨t × Fin d, inferInstance, fun i ↦ V i.1 i.2, fun i ↦ hV _ _, fun i ↦ hVT _ _,
    fun p hp ↦ ?_⟩
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (ht hp)
  exact (hspan q p hpq (hKS hp)).trans
    (Submodule.span_mono (range_subset_iff.2 fun i ↦ ⟨(⟨q, hqt⟩, i), rfl⟩))

variable {f : E × P → ℝ}

/-- Where a function is critical and a curve rises, a tangent field has positive second
derivative. -/
theorem exists_field_of_hasRisingCurve (hS : IsFibrewiseSubmanifold d S)
    (hf : IsSmoothAlongFibres f univ) (hq : q ∈ S)
    (hcrit : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0)
    (h : HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ f (e, q.2)) q.1) :
    ∃ X : E × P → E, IsSmoothAlongFibres X univ ∧ IsTangentField X S ∧
      0 < fieldDeriv X (fieldDeriv X f) q := by
  obtain ⟨γ, hγ0, hγS, hγ, hpos⟩ := h
  obtain ⟨T, C, hqC, -⟩ := exists_memberChart hS hq
  have hx : C.coords q ∈ C.domain := (C.unique q hqC hq).1
  let δ : ℝ → T := fun r ↦ C.proj (γ r)
  have hδ : ContDiffAt ℝ ∞ δ 0 := C.proj.contDiff.contDiffAt.comp 0 hγ
  obtain ⟨X, hX, hXT, hXq, -⟩ := exists_tangentField hS hq
    (v := fibreDeriv C.sect (C.coords q) (deriv δ 0))
    (by rw [C.tangent_eq hqC hq]; exact ⟨_, rfl⟩) isOpen_univ trivial
  refine ⟨X, hX, hXT, ?_⟩
  rw [C.fieldDeriv_fieldDeriv_eq hf hX hXT hqC hq hcrit, hXq, C.proj_fibreDeriv hx]
  have hδ0 : δ 0 = (C.coords q).1 := by simp [δ, hγ0, MemberChart.coords]
  have hev : (fun r ↦ f (γ r, q.2)) =ᶠ[𝓝 0] (fun e ↦ C.read f (e, q.2)) ∘ δ := by
    have hw : ∀ᶠ r in 𝓝 (0 : ℝ), (γ r, q.2) ∈ C.window :=
      (hγ.continuousAt.prodMk continuousAt_const).eventually
        (C.isOpen_window.eventually_mem (by simpa [hγ0] using hqC))
    filter_upwards [hw, hγS] with r hr hrS
    exact congrArg f (C.point_coords hr hrS).symm
  have hgat : ContDiffAt ℝ 2 (fun e ↦ C.read f (e, q.2)) (δ 0) := by
    rw [hδ0]
    exact ((C.isSmoothAlongFibres_read hf).1 _ hx).of_le (WithTop.coe_le_coe.2 le_top)
  have h0 : fderiv ℝ (fun e ↦ C.read f (e, q.2)) (δ 0) = 0 := by
    rw [hδ0]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    show fibreDeriv (C.read f) (C.coords q) v = 0
    rw [C.fibreDeriv_read hf hx, C.point_coords hqC hq]
    exact hcrit _ (C.tangent_eq hqC hq ▸ ⟨v, rfl⟩)
  rw [hev.deriv.deriv_eq, deriv_deriv_comp hgat (hδ.of_le (WithTop.coe_le_coe.2 le_top)) h0,
    hδ0] at hpos
  exact hpos

/-- **Positive fields.** At a compact set of critical points at which curves rise, finitely many
tangent fields have positive sum of second derivatives. -/
theorem exists_positiveFields (hS : IsFibrewiseSubmanifold d S)
    (hf : IsSmoothAlongFibres f univ) {C : Set (E × P)} (hC : IsCompact C) (hCS : C ⊆ S)
    (hcrit : ∀ q ∈ C, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0)
    (hrise : ∀ q ∈ C, HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ f (e, q.2)) q.1) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → E × P → E), (∀ i, IsSmoothAlongFibres (V i) univ) ∧
      (∀ i, IsTangentField (V i) S) ∧ ∀ p ∈ C, 0 < secondDeriv V f p := by
  choose X hX hXT hXpos using fun q : C ↦
    exists_field_of_hasRisingCurve hS hf (hCS q.2) (hcrit q q.2) (hrise q q.2)
  have hN : ∀ q : C, IsOpen {p | 0 < fieldDeriv (X q) (fieldDeriv (X q) f) p} := fun q ↦
    isOpen_lt continuous_const (continuousOn_univ.1 (isSmoothAlongFibres_fieldDeriv isOpen_univ
      (hX q) (isSmoothAlongFibres_fieldDeriv isOpen_univ (hX q) hf)).continuousOn)
  choose b N hb hb01 hbN hNo hqN hb1 using fun q : C ↦
    exists_bump (hN q) (show q.1 ∈ {p | 0 < fieldDeriv (X q) (fieldDeriv (X q) f) p} from hXpos q)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover N hNo fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hqN _⟩
  let V : t → E × P → E := fun i p ↦ b i p • X i p
  refine ⟨t, inferInstance, V,
    fun i ↦ HigherBord.isSmoothAlongFibres_smul isOpen_univ (hb _) (hX _),
    fun i ↦ (hXT _).smul _, fun p hp ↦ ?_⟩
  have hterm : ∀ i : t, fieldDeriv (V i) (fieldDeriv (V i) f) p =
      b i p ^ 2 * fieldDeriv (X i) (fieldDeriv (X i) f) p := by
    intro i
    have h1 : fieldDeriv (V i) f = fun z ↦ b i z * fieldDeriv (X i) f z :=
      funext fun z ↦ by simp [V, fieldDeriv]
    have h2 : fieldDeriv (X i) f p = 0 := hcrit p hp _ (hXT i p (hCS hp))
    have h3 : ∀ g, fieldDeriv (V i) g p = b i p * fieldDeriv (X i) g p := fun g ↦ by
      simp [V, fieldDeriv]
    rw [h1, h3, fieldDeriv_mul (hb _) (isSmoothAlongFibres_fieldDeriv isOpen_univ (hX _) hf)
      (mem_univ p), h2]
    ring
  have hnn : ∀ i : t, 0 ≤ fieldDeriv (V i) (fieldDeriv (V i) f) p := fun i ↦ by
    rw [hterm]
    by_cases hbi : b i p = 0
    · simp [hbi]
    · exact mul_nonneg (sq_nonneg _) (le_of_lt (hbN i (subset_tsupport _ hbi)))
  obtain ⟨i, hit, hpi⟩ := mem_iUnion₂.1 (ht hp)
  refine Finset.sum_pos' (fun j _ ↦ hnn j) ⟨⟨i, hit⟩, Finset.mem_univ _, ?_⟩
  have h1 : b i p = 1 := hb1 i hpi
  rw [hterm, h1, one_pow, one_mul]
  exact hbN i (subset_tsupport _ (show b i p ≠ 0 by simp [h1]))

/-- **Good fields.** Over a compact part of the members finitely many tangent fields span, and
they have positive sum of second derivatives at a compact set of critical points at which curves
rise. -/
theorem exists_goodFields (hS : IsFibrewiseSubmanifold d S) (hf : IsSmoothAlongFibres f univ)
    {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) {C : Set (E × P)} (hC : IsCompact C)
    (hCS : C ⊆ S)
    (hcrit : ∀ q ∈ C, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0)
    (hrise : ∀ q ∈ C, HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ f (e, q.2)) q.1) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → E × P → E), (∀ i, IsSmoothAlongFibres (V i) univ) ∧
      (∀ i, IsTangentField (V i) S) ∧
      (∀ p ∈ K, Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
        Submodule.span ℝ (range fun i ↦ V i p)) ∧
      ∀ p ∈ C, 0 < secondDeriv V f p := by
  obtain ⟨α, _, A, hA, hAT, hAspan⟩ := exists_spanningFields hS hK hKS
  obtain ⟨β, _, B, hB, hBT, hBpos⟩ := exists_positiveFields hS hf hC hCS hcrit hrise
  -- choose how much of the spanning fields to add
  have hAc : ContinuousOn (fun p ↦ (|secondDeriv A f p| + 1) / secondDeriv B f p) C :=
    ((((continuousOn_secondDeriv isOpen_univ hA hf).mono (subset_univ _)).abs.add
      continuousOn_const)).div ((continuousOn_secondDeriv isOpen_univ hB hf).mono (subset_univ _))
      fun p hp ↦ (hBpos p hp).ne'
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hAc
  set c : ℝ := 1 / (|M| + 1) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith [abs_nonneg M]
  refine ⟨α ⊕ β, inferInstance, Sum.elim (fun i p ↦ c • A i p) B, ?_, ?_, fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩
  · rintro (i | i)
    exacts [HigherBord.isSmoothAlongFibres_smul isOpen_univ
      (HigherBord.isSmoothAlongFibres_const c) (hA i), hB i]
  · rintro (i | i)
    exacts [(hAT i).smul _, hBT i]
  · refine (hAspan p hp).trans (Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ?_))
    have h := Submodule.smul_mem _ (c⁻¹ : ℝ) (Submodule.subset_span (R := ℝ)
      (mem_range_self (f := fun j ↦ Sum.elim (fun i p ↦ c • A i p) B j p) (Sum.inl i)))
    simpa [inv_smul_smul₀ hc0.ne'] using h
  · have hscale : ∀ i, fieldDeriv (fun z ↦ c • A i z) (fieldDeriv (fun z ↦ c • A i z) f) p =
        c ^ 2 * fieldDeriv (A i) (fieldDeriv (A i) f) p := fun i ↦ by
      have h1 : fieldDeriv (fun z ↦ c • A i z) f =
          fun z ↦ (fun _ : P ↦ c) z.2 * fieldDeriv (A i) f z :=
        funext fun z ↦ by simp [fieldDeriv]
      have h3 : ∀ g, fieldDeriv (fun z ↦ c • A i z) g p = c * fieldDeriv (A i) g p := fun g ↦ by
        simp [fieldDeriv]
      rw [h1, h3, fieldDeriv_param_mul (fun _ : P ↦ c)
        (isSmoothAlongFibres_fieldDeriv isOpen_univ (hA i) hf) (mem_univ p)]
      ring
    have hsum : secondDeriv (Sum.elim (fun i p ↦ c • A i p) B) f p =
        c ^ 2 * secondDeriv A f p + secondDeriv B f p := by
      simp only [secondDeriv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hscale,
        Finset.mul_sum]
    have hb := hBpos p hp
    have h4 := (le_abs_self _).trans ((hM p hp).trans (le_abs_self M))
    rw [div_le_iff₀ hb] at h4
    have h5 : c * (|M| + 1) = 1 := one_div_mul_cancel (by positivity)
    have h6 : c ^ 2 * |secondDeriv A f p| ≤ c * |secondDeriv A f p| := by
      rw [sq, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hc1
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (secondDeriv A f p)) (sq_nonneg c),
      mul_le_mul_of_nonneg_left h4 hc0.le]

end CobordismProgram.Maxima
