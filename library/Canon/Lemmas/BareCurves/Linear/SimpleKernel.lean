/-
Terms of order zero for which the normal operator of a curve has a kernel of dimension one.
-/
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.IndependentSolutions
import Canon.Lemmas.BareCurves.Linear.OpenPart
import Canon.Lemmas.BareCurves.Linear.SectionsWithoutZeros
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface

/-!
# Simple kernels

The normal operator of a curve with Maslov class zero is changed by a term of order zero with
support in a given open set that meets all components of the curve.  For one such term the kernel is
a line, and a second one moves this line out of the range.

## Main results

* `BareCurves.exists_simpleKernel`, `BareCurves.exists_simpleKernel_of_forall`: simple kernels.
* `BareCurves.exists_potential_injective`: operators without a kernel.
-/

open Filter Manifold Module Set SkeinCount SingularInstanton FloerAnalysis.Orientation Topology
open ContinuousLinearMap (IsFredholm)
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Kernels shrink.** A Fredholm operator is changed a little by an operator that carries an
element of the kernel out of the range.  Then the kernel has a smaller dimension. -/
theorem exists_forall_finrank_lt {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L B : W →L[ℝ] V} (hL : IsFredholm L)
    (η : V →L[ℝ] ℝ) {κ : W} (hκ : L κ = 0) (hηκ : η (B κ) ≠ 0) :
    ∃ s : ℝ, ∀ K : Submodule ℝ W, (∀ x ∈ K, L x + s • B x = 0 ∧ η (L x) = 0) →
      finrank ℝ K < finrank ℝ L.ker := by
  obtain ⟨P⟩ := hL.nonempty_fredholmPackage
  let M := P.quasiInverse.comp B
  have hL' (x) : L x = P.equiv (P.decDom.proj x) := DFunLike.congr_fun P.eq_equiv x
  have hP (x) : L (x - P.quasiInverse (L x)) = 0 := by
    have h1 : P.quasiInverse (L x) = P.decDom.proj x := by
      rw [hL' x]
      exact congrArg Subtype.val ((congrArg P.equiv.symm (P.decCodom.X₁.projectionOntoL_apply_left
        P.decCodom.isTopCompl _)).trans (P.equiv.symm_apply_apply _))
    rw [map_sub, h1, hL' (P.decDom.proj x), P.decDom.X₁.projectionOntoL_apply_left, ← hL', sub_self]
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, s ≠ 0 ∧ |s| * ‖M‖ < 1 / 2 ∧
      |s| * (‖η.comp B‖ * (‖M‖ * (2 * ‖κ‖))) < |η (B κ)| := by
    have h1 (c : ℝ) : Tendsto (fun s : ℝ => |s| * c) (𝓝[≠] 0) (𝓝 0) := by
      have h2 : Continuous fun s : ℝ => |s| * c := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (((h1 _).eventually_lt_const (by norm_num)).and
      ((h1 _).eventually_lt_const (abs_pos.2 hηκ)))).exists
  refine ⟨s, fun K hK => ?_⟩
  have hM (x) : ‖s • M x‖ ≤ ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [M.le_opNorm x, abs_nonneg s, norm_nonneg x]
  have hLM (x) (hx : x ∈ K) : x + s • M x ∈ L.ker := by
    have h1 := hP x
    rw [eq_neg_of_add_eq_zero_left (hK x hx).1, map_neg, map_smul, sub_neg_eq_add] at h1
    exact h1
  let Φ : K →ₗ[ℝ] L.ker := ((LinearMap.id + s • M.toLinearMap) ∘ₗ K.subtype).codRestrict _
    fun x => hLM x x.2
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    have h1 : (x : W) + s • M x = 0 := congrArg Subtype.val hx
    have h2 := hM x
    rw [eq_neg_of_add_eq_zero_right h1, norm_neg] at h2
    exact Subtype.ext (norm_le_zero_iff.1 (by linarith))
  have := hL.finite_ker
  have := FiniteDimensional.of_injective Φ hΦ
  refine (LinearMap.finrank_le_finrank_of_injective hΦ).lt_of_ne fun h => ?_
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hΦ ⟨κ, hκ⟩
  have h1 : (x : W) + s • M x = κ := congrArg Subtype.val hx
  have h2 : η (B x) = 0 := by
    have h3 := (hK x x.2).2
    rw [eq_neg_of_add_eq_zero_left (hK x x.2).1, map_neg, map_smul, neg_eq_zero, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hs
  have h3 : ‖(x : W)‖ ≤ 2 * ‖κ‖ := by
    have h4 := norm_sub_norm_le (x : W) (-(s • M x))
    rw [sub_neg_eq_add, h1, norm_neg] at h4
    linarith [hM x]
  refine hs2.not_ge ?_
  rw [← h1, map_add, map_add, h2, zero_add, map_smul, map_smul, smul_eq_mul, abs_mul, h1]
  gcongr
  exact ((η.comp B).le_opNorm _).trans (by gcongr; exact (M.le_opNorm _).trans (by gcongr))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] [ConnectedSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {O : Set S}

/-- A term of order zero with small support for which the equation has a solution that is not
zero. -/
theorem exists_potential_ker (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hd : ∀ p, 2 < finrank ℝ (π p).range) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ R : bundlePotentials J u π, tsupport R.1 ⊆ O ∧ ∃ w : sectionSpace hu π,
      operatorMap hu hπ R.2 w = 0 ∧ ∃ p ∈ O, w.1 p ≠ 0 := by
  have h0 : 0 ∈ bundlePotentials J u π := fun _ _ => (formSpace hu π).zero_mem
  obtain ⟨p, hp, hpi⟩ := ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty _ hO hne
  obtain ⟨K, hK, hpK, hKO⟩ := exists_compact_subset
    (hO.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))) ⟨hp, hpi⟩
  obtain ⟨w, hw, hwK⟩ := exists_section_ne_zero hu hπ hd h0 isOpen_interior
    (fun q => by rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]; exact ⟨p, hpK⟩) hK
    (hKO.trans inter_subset_right)
  have hs : tsupport (-(operatorMap hu hπ h0 w)).1 ⊆ K :=
    closure_minimal (fun q hq => interior_subset (by_contra fun h => hq (by
      change -(operatorMap hu hπ h0 w).1 q = 0
      rw [hw q h, neg_zero]))) hK.isClosed
  obtain ⟨R, hR, hRs, hRw⟩ := exists_bundlePotential_apply_eq hu hπ w.2.1
    (isSmoothAlong_structureAt hu w.2.1) (-(operatorMap hu hπ h0 w)).2 fun q hq => by
      rw [hπ.map_structure, w.2.2.1]
      exact linearIndependent_structureAt hu.isAlmostComplexStructure (u q) (hwK q (hs hq))
  refine ⟨⟨R, hR⟩, hRs.trans (hs.trans (hKO.trans inter_subset_left)), w,
    Subtype.ext (funext fun q => ?_), p, hp, hwK p (interior_subset hpK)⟩
  change (π q).comp (linearisedEquation J u w.1 q) + R q (w.1 q) = 0
  rw [(hRw q).1]
  change _ + -((π q).comp (linearisedEquation J u w.1 q) + 0) = 0
  rw [add_zero, add_neg_cancel]

/-- **Forms with small support that are not in the range**: if the index is zero and the kernel is
not, then a functional kills the range, but not all forms with support in an open set. -/
theorem exists_functional_apply_ne_zero (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (hF : FiniteDimensional ℝ (operatorMap hu hπ hA).ker)
    (hi : (operatorMap hu hπ hA).index = 0) {κ : sectionSpace hu π}
    (hκ : operatorMap hu hπ hA κ = 0) (hκ0 : κ ≠ 0) :
    ∃ η : formSpace hu π →ₗ[ℝ] ℝ, (∀ w, η (operatorMap hu hπ hA w) = 0) ∧
      ∀ O : Set S, IsOpen O → O.Nonempty → ∃ f : formSpace hu π, tsupport f.1 ⊆ O ∧ η f ≠ 0 := by
  have h1 : (operatorMap hu hπ hA).range < ⊤ := lt_top_iff_ne_top.2 fun h => by
    rw [LinearMap.index_of_surjective (LinearMap.range_eq_top.1 h), Nat.cast_eq_zero,
      Submodule.finrank_eq_zero] at hi
    exact hκ0 ((Submodule.eq_bot_iff _).1 hi κ hκ)
  obtain ⟨η, hη0, hη⟩ := Submodule.exists_le_ker_of_lt_top _ h1
  refine ⟨η, fun w => hη ⟨w, rfl⟩, fun O hO hne => ?_⟩
  by_contra! H
  refine hη0 (LinearMap.ext fun f => ?_)
  obtain ⟨w, hw, -, h, hh, hhO, hwh⟩ := exists_bundleOperator_add_eq_of_finite hu hπ hA hO
    (fun q => by rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]; exact hne)
    finite_empty f.2
  rw [show f = operatorMap hu hπ hA ⟨w, hw⟩ + ⟨h, hh⟩ from
    Subtype.ext (funext fun p => (hwh p).symm), map_add, H ⟨h, hh⟩ hhO, add_zero]
  exact hη ⟨_, rfl⟩

omit [ConnectedSpace S] in
/-- The kernels of the operators have finite dimensions. -/
theorem finiteDimensional_ker_operatorMap (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) : FiniteDimensional ℝ (operatorMap hu hπ hA).ker := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hL, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  obtain ⟨e⟩ := R.exists_kerEquiv (D₀ := operatorMap hu hπ hA) (hL ⟨A, hA⟩).1 fun _ => rfl
  have := (hL ⟨A, hA⟩).2.finite_ker
  exact e.symm.finiteDimensional

omit [ConnectedSpace S] in
/-- **Kernels of a smaller dimension.** If a term of order zero carries an element of the kernel out
of the range, then adding a multiple of this term makes the kernel smaller. -/
theorem exists_finrank_ker_add_lt (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) {Q : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hQ : Q ∈ bundlePotentials J u π) {κ : sectionSpace hu π} (hκ : operatorMap hu hπ hA κ = 0)
    {η : formSpace hu π →ₗ[ℝ] ℝ} (hη : ∀ w, η (operatorMap hu hπ hA w) = 0)
    (hηκ : η ⟨fun p => Q p (κ.1 p), hQ κ.1 κ.2.1⟩ ≠ 0) :
    ∃ (s : ℝ) (hs : A + s • Q ∈ bundlePotentials J u π),
      finrank ℝ (operatorMap hu hπ hs).ker < finrank ℝ (operatorMap hu hπ hA).ker := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hL, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  have hAQ (s : ℝ) : A + s • Q ∈ bundlePotentials J u π := fun w hw =>
    (formSpace hu π).add_mem (hA w hw) ((formSpace hu π).smul_mem s (hQ w hw))
  have hD (s w) : operatorMap hu hπ (hAQ s) w =
      operatorMap hu hπ hA w + s • ⟨fun p => Q p (w.1 p), hQ w.1 w.2.1⟩ :=
    Subtype.ext (funext fun p => (add_assoc _ _ _).symm)
  obtain ⟨ℓ, hℓ⟩ := R.exists_functional_eq (hL ⟨A, hA⟩).1 (hL ⟨A, hA⟩).2 (fun _ => rfl) hη
  have hLA (w) : L ⟨A, hA⟩ (R.emb w) = R.tgt (operatorMap hu hπ hA w) := (hL ⟨A, hA⟩).1.comm w
  let B := L ⟨A + (1 : ℝ) • Q, hAQ 1⟩ - L ⟨A, hA⟩
  have hB (w) : B (R.emb w) = R.tgt ⟨fun p => Q p (w.1 p), hQ w.1 w.2.1⟩ := by
    have h1 : L ⟨A + (1 : ℝ) • Q, hAQ 1⟩ (R.emb w) = R.tgt (operatorMap hu hπ (hAQ 1) w) :=
      (hL ⟨_, hAQ 1⟩).1.comm w
    rw [sub_apply, h1, hLA, hD, map_add, add_sub_cancel_left, one_smul]
  obtain ⟨s, hs⟩ := exists_forall_finrank_lt (B := B) (hL ⟨A, hA⟩).2 ℓ (κ := R.emb κ)
    (by rw [hLA, hκ, map_zero]) (by rwa [hB, hℓ])
  refine ⟨s, hAQ s, ?_⟩
  obtain ⟨e⟩ := R.exists_kerEquiv (D₀ := operatorMap hu hπ hA) (hL ⟨A, hA⟩).1 fun _ => rfl
  rw [e.finrank_eq, (Submodule.equivMapOfInjective R.emb R.emb_injective _).finrank_eq]
  refine hs _ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [hLA, hB, ← map_smul, ← map_add, ← hD, hℓ]
  exact ⟨(congrArg R.tgt hw).trans (map_zero _), hη w⟩

/-- If the kernel contains two linearly independent sections, then a change of the term of order
zero keeps the first one, and makes the kernel smaller. -/
theorem exists_finrank_ker_lt (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (hi : (operatorMap hu hπ hA).index = 0)
    {κ κ' : sectionSpace hu π} (hκ : operatorMap hu hπ hA κ = 0)
    (hκ' : operatorMap hu hπ hA κ' = 0) (h : ∀ c : ℝ, κ' ≠ c • κ) (hO : IsOpen O) {p : S}
    (hpO : p ∈ O) (hp : κ.1 p ≠ 0) :
    ∃ (R : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (hR : R ∈ bundlePotentials J u π),
      tsupport R ⊆ tsupport A ∪ O ∧ operatorMap hu hπ hR κ = 0 ∧
        finrank ℝ (operatorMap hu hπ hR).ker < finrank ℝ (operatorMap hu hπ hA).ker := by
  have hF := finiteDimensional_ker_operatorMap hu hπ hA
  obtain ⟨η, hη, hηO⟩ := exists_functional_apply_ne_zero hu hπ hA hF hi hκ
    fun h0 => hp (by rw [h0]; rfl)
  obtain ⟨q, hq, hqi⟩ := exists_linearIndependent_apply hu hπ hA hκ hκ' hO hpO hp h
  obtain ⟨f, hf, hηf⟩ := hηO _ (hO.inter (isOpen_linearIndependent_apply hu hπ κ κ')) ⟨q, hq, hqi⟩
  obtain ⟨Q, hQ, hQf, hQκ⟩ := exists_bundlePotential_apply_eq hu hπ κ'.2.1 κ.2.1 f.2 fun r hr => by
    rw [κ.2.2.1, κ'.2.2.1]
    exact LinearIndependent.pair_symm_iff.1 (hf hr).2
  obtain ⟨s, hs, hlt⟩ := exists_finrank_ker_add_lt hu hπ hA hQ hκ' hη (by
    convert hηf using 2
    exact Subtype.ext (funext fun p => (hQκ p).1))
  refine ⟨A + s • Q, hs, ?_, ?_, hlt⟩
  · refine (closure_minimal (Function.support_subset_iff'.2 fun r hr => ?_)
      ((isClosed_tsupport A).union (isClosed_tsupport Q))).trans
        (union_subset_union_right _ (hQf.trans (hf.trans inter_subset_left)))
    rw [mem_union, not_or] at hr
    have h1 : A r = 0 := image_eq_zero_of_notMem_tsupport hr.1
    have h2 : Q r = 0 := image_eq_zero_of_notMem_tsupport hr.2
    change A r + s • Q r = 0
    rw [h1, h2, zero_add]
    exact ContinuousLinearMap.ext fun _ => smul_zero s
  · refine Subtype.ext (funext fun p => ?_)
    have h1 : bundleOperator J u π A κ.1 p = 0 := congrFun (congrArg Subtype.val hκ) p
    change _ + (A p (κ.1 p) + s • Q p (κ.1 p)) = 0
    rw [(hQκ p).2, smul_zero, add_zero]
    exact h1

/-- **Simple kernels** for bundles of rank greater than two whose operators have the index zero. -/
theorem exists_ker_eq_span (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hd : ∀ p, 2 < finrank ℝ (π p).range)
    (hi : ∀ A (hA : A ∈ bundlePotentials J u π), (operatorMap hu hπ hA).index = 0) (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ R : Fin 2 → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      (∀ k, R k ∈ bundlePotentials J u π ∧ tsupport (R k) ⊆ O) ∧
      ∃ κ ∈ bundleSections i u π, κ ≠ 0 ∧
        (∀ w ∈ bundleSections i u π, bundleOperator J u π (R 0) w = 0 ↔ ∃ c : ℝ, w = c • κ) ∧
        ∀ w ∈ bundleSections i u π, bundleOperator J u π (R 0) w ≠ fun p => R 1 p (κ p) := by
  obtain ⟨A₁, hA₁, κ, hκ₁, p, hp, hκp⟩ := exists_potential_ker hu hπ hd hO hne
  have : Nonempty {A : bundlePotentials J u π // tsupport A.1 ⊆ O ∧ operatorMap hu hπ A.2 κ = 0} :=
    ⟨A₁, hA₁, hκ₁⟩
  let f (A : {A : bundlePotentials J u π // tsupport A.1 ⊆ O ∧ operatorMap hu hπ A.2 κ = 0}) : ℕ :=
    finrank ℝ (operatorMap hu hπ A.1.2).ker
  obtain ⟨⟨⟨A, hA⟩, hAO, hκ⟩, hmin⟩ : ∃ A, ∀ A', f A ≤ f A' := ⟨_, fun A => Function.argmin_le f A⟩
  have hκ0 : κ ≠ 0 := fun h => hκp (by rw [h]; rfl)
  have h1 (w) (hw : operatorMap hu hπ hA w = 0) : ∃ c : ℝ, w = c • κ := by
    by_contra! h
    obtain ⟨R, hR, hRO, hRκ, hlt⟩ := exists_finrank_ker_lt hu hπ hA (hi A hA) hκ hw h hO hp hκp
    exact (hmin ⟨⟨R, hR⟩, hRO.trans (union_subset hAO subset_rfl), hRκ⟩).not_gt hlt
  obtain ⟨η, hη, hηO⟩ := exists_functional_apply_ne_zero hu hπ hA
    (finiteDimensional_ker_operatorMap hu hπ hA) (hi A hA) hκ hκ0
  obtain ⟨g, hg, hηg⟩ := hηO (O ∩ {q | κ.1 q = 0}ᶜ)
    (hO.inter (isClosed_iff_frequently.2 fun _ => eq_zero_of_frequently κ.2.1).isOpen_compl)
    ⟨p, hp, hκp⟩
  obtain ⟨Q, hQ, hQg, hQκ⟩ := exists_bundlePotential_apply_eq hu hπ κ.2.1
    (isSmoothAlong_structureAt hu κ.2.1) g.2 fun q hq => by
      rw [hπ.map_structure, κ.2.2.1]
      exact linearIndependent_structureAt hu.isAlmostComplexStructure (u q) (hg hq).2
  refine ⟨![A, Q], Fin.forall_fin_two.2 ⟨⟨hA, hAO⟩, hQ, hQg.trans (hg.trans inter_subset_left)⟩,
    κ.1, κ.2, fun h => hκ0 (Subtype.ext h), fun w hw => ⟨fun h => ?_, ?_⟩, fun w hw h => hηg ?_⟩
  · obtain ⟨c, hc⟩ := h1 ⟨w, hw⟩ (Subtype.ext h)
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    refine congrArg Subtype.val (?_ : operatorMap hu hπ hA (c • κ) = 0)
    rw [map_smul, hκ, smul_zero]
  · rw [← hη ⟨w, hw⟩]
    exact congrArg η (Subtype.ext ((funext fun p => (hQκ p).1.symm).trans h.symm))

variable {I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

/-- **Simple kernels.** The normal operator of a connected curve with Maslov class zero has a kernel
of dimension one after a change of its term of order zero on a given open set, and another change
moves this kernel out of the range. -/
theorem exists_simpleKernel (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω) {O : Set S} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ R : Fin 2 → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      (∀ k, R k ∈ bundlePotentials J u (fun p => -(I p).comp (I p)) ∧ tsupport (R k) ⊆ O) ∧
      ∃ κ ∈ normalSections u i I, κ ≠ 0 ∧ (∀ w ∈ normalSections u i I,
        bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w = 0 ↔ ∃ c : ℝ, w = c • κ) ∧
        ∀ w ∈ normalSections u i I, bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w ≠
          fun p => R 1 p (κ p) := by
  obtain ⟨hπ, hs, -⟩ := isSubbundle_normal hu hI
  rw [hs]
  refine exists_ker_eq_span hu hπ (fun p => ?_) (fun A hA => ?_) hO hne
  · have h1 := (-(I p).comp (I p)).toLinearMap.finrank_range_add_finrank_ker
    have h2 : (-(I p).comp (I p)).ker = (curveDeriv u p).range :=
      Submodule.ext (neg_comp_apply_eq_zero_iff hI p)
    have h3 := (curveDeriv (E := E) u p).toLinearMap.finrank_range_le
    rw [finrank_euclideanSpace, Fintype.card_fin] at h3
    rw [h2, hu.finrank_eq] at h1
    lia
  · obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hL, -⟩ := exists_bundleRealisation hu hπ
    obtain rfl : U0 = sectionSpace hu _ := SetLike.coe_injective hU
    obtain rfl : T0 = formSpace hu _ := SetLike.coe_injective hT
    rw [← R.index_eq (D₀ := operatorMap hu hπ hA) (hL ⟨A, hA⟩).1 (hL ⟨A, hA⟩).2 fun _ => rfl]
    exact index_eq_zero hu hI hΩ hA hs.symm rfl R (hL ⟨A, hA⟩).1 (hL ⟨A, hA⟩).2

/-- **Operators without a kernel.** The normal operator of a connected curve with Maslov class zero
has no kernel after a change of its term of order zero on a given open set. -/
theorem exists_potential_injective (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hΩ : IsRealVolume J i u Ω) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)), tsupport A ⊆ O ∧
      ∀ w ∈ normalSections u i I, bundleOperator J u (fun p => -(I p).comp (I p)) A w = 0 →
        w = 0 := by
  obtain ⟨R, hR, κ, hκ, -, hκR, hR1⟩ := exists_simpleKernel hu hI hΩ hO hne
  obtain ⟨hπ, hs, -⟩ := isSubbundle_normal hu hI
  rw [hs] at hκ hκR hR1 ⊢
  have h0 : operatorMap hu hπ (hR 0).1 ⟨κ, hκ⟩ = 0 :=
    Subtype.ext ((hκR κ hκ).2 ⟨1, (one_smul ℝ κ).symm⟩)
  obtain ⟨η, hηκ, hη⟩ := Submodule.exists_le_ker_of_notMem
    (p := (operatorMap hu hπ (hR 0).1).range) (v := ⟨fun p => R 1 p (κ p), (hR 1).1 κ hκ.1⟩)
    fun ⟨w, hw⟩ => hR1 w w.2 (congrArg Subtype.val hw)
  obtain ⟨s, hA, hlt⟩ := exists_finrank_ker_add_lt hu hπ (hR 0).1 (hR 1).1 h0
    (fun w => hη ⟨w, rfl⟩) hηκ
  have h1 : finrank ℝ (operatorMap hu hπ (hR 0).1).ker ≤ 1 :=
    finrank_le_one ⟨⟨κ, hκ⟩, h0⟩ fun ⟨w, hw⟩ =>
      let ⟨c, hc⟩ := (hκR w w.2).1 (congrArg Subtype.val hw)
      ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
  have := finiteDimensional_ker_operatorMap hu hπ hA
  have h2 : (operatorMap hu hπ hA).ker = ⊥ :=
    Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 (hlt.trans_le h1))
  refine ⟨_, hA, (tsupport_add _ _).trans (union_subset (hR 0).2
    ((tsupport_smul_subset_right (fun _ => s) (R 1)).trans (hR 1).2)), fun w hw h => ?_⟩
  exact congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h2 ⟨w, hw⟩ (Subtype.ext h))

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

omit [ConnectedSpace S] in
/-- **Simple kernels for several components.** The normal operator of a curve with Maslov class zero
has a kernel of dimension one after a change of its term of order zero on an open set that meets all
components, and another change moves this kernel out of the range. -/
theorem exists_simpleKernel_of_forall [Nonempty S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω) (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ R : Fin 2 → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      (∀ k, R k ∈ bundlePotentials J u (fun p => -(I p).comp (I p)) ∧ tsupport (R k) ⊆ O) ∧
      ∃ κ ∈ normalSections u i I, κ ≠ 0 ∧ (∀ w ∈ normalSections u i I,
        bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w = 0 ↔ ∃ c : ℝ, w = c • κ) ∧
        ∀ w ∈ normalSections u i I, bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w ≠
          fun p => R 1 p (κ p) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨c₀⟩ : Nonempty (ConnectedComponents S) := inferInstance
  have hc (c : ConnectedComponents S) : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  let C (c : ConnectedComponents S) : Opens S := ⟨ConnectedComponents.mk ⁻¹' {c}, (hc c).2⟩
  have hC (c) : IsClosed (C c : Set S) := (hc c).1
  have hcs (c) : CompactSpace (C c) := isCompact_iff_compactSpace.1 (hC c).isCompact
  have hcO (c) : ConnectedSpace (C c) ∧ (Subtype.val ⁻¹' O : Set (C c)).Nonempty := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    have hCp : (C p : Set S) = connectedComponent p := connectedComponents_preimage_singleton
    obtain ⟨q, hq, hqO⟩ := hne p
    exact ⟨isConnected_iff_connectedSpace.1 (hCp ▸ isConnected_connectedComponent),
      ⟨q, hCp.symm.subset hq⟩, hqO⟩
  have hcc (c) := (hcO c).1
  have hu' (c) := hu.restrict (C c)
  have hI' (c) := isNormalRotation_restrict hu (hC c) hI
  have hO' (c) : IsOpen (Subtype.val ⁻¹' O : Set (C c)) := hO.preimage continuous_subtype_val
  -- a simple kernel on one component, and no kernels on the others
  obtain ⟨R, hR, κ, hκ, hκ0, hκR, hR1⟩ :=
    exists_simpleKernel (hu' c₀) (hI' c₀) (hΩ.restrict hu (hC c₀)) (hO' c₀) (hcO c₀).2
  choose P hP hPO hP0 using fun c =>
    exists_potential_injective (hu' c) (hI' c) (hΩ.restrict hu (hC c)) (hO' c) (hcO c).2
  let π (p : S) : E →L[ℝ] E := -(I p).comp (I p)
  let Q := Function.update P c₀ (R 0)
  have hQ₀ : Q c₀ = R 0 := Function.update_self ..
  have hQ {c} (h : c ≠ c₀) : Q c = P c := Function.update_of_ne h ..
  -- the terms of order zero on the surface
  let F {c} (A : C c → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) := Function.extend Subtype.val A 0
  have hF {c} {A : C c → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
      (hA : A ∈ bundlePotentials J (fun p : C c => u p) fun p => π p)
      (hAO : tsupport A ⊆ Subtype.val ⁻¹' O) : F A ∈ bundlePotentials J u π ∧ tsupport (F A) ⊆ O :=
    ⟨extend_mem_bundlePotentials hu (hC c) hA, ((HasCompactSupport.of_compactSpace _
      ).tsupport_extend_zero_subset continuous_subtype_val).trans (image_subset_iff.2 hAO)⟩
  have hFQ (c) : F (Q c) ∈ bundlePotentials J u π ∧ tsupport (F (Q c)) ⊆ O := by
    rcases eq_or_ne c c₀ with rfl | h
    · exact hQ₀ ▸ hF (hR 0).1 (hR 0).2
    · exact hQ h ▸ hF (hP c) (hPO c)
  have hD {w} (hw : w ∈ normalSections u i I) (c) (p : C c) :
      bundleOperator J u π (fun p => F (Q p) p) w p =
        bundleOperator J (fun p : C c => u p) (fun p => π p) (Q c) (fun q => w q) p := by
    rw [← bundleOperator_restrict hu.contMDiff _ hw.1]
    congr 1
    funext q
    obtain ⟨q, rfl⟩ := q
    exact Subtype.val_injective.extend_apply _ _ (⟨q, rfl⟩ : C q)
  let K : S → E := Function.extend Subtype.val κ 0
  have hK (p : C c₀) : K p = κ p := Subtype.val_injective.extend_apply _ _ p
  have hK0 (p) (hp : p ∉ C c₀) : K p = 0 :=
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hp (ha ▸ a.2)
  refine ⟨![fun p => F (Q p) p, F (R 1)], Fin.forall_fin_two.2
    ⟨mem_bundlePotentials_of_isLocallyConstant (c := ConnectedComponents.mk)
      ((IsLocallyConstant.iff_continuous _).2 ConnectedComponents.continuous_coe) hFQ,
      hF (hR 1).1 (hR 1).2⟩, K, extend_mem_normalSections hu (hC c₀) hκ,
    fun h => hκ0 (funext fun p => ?_), fun w hw => ⟨fun h => ?_, ?_⟩,
    fun w hw h => hR1 _ (restrict_mem_normalSections hw) (funext fun p => ?_)⟩
  · rw [← hK, h]
    rfl
  · have h3 (c) : bundleOperator J (fun p : C c => u p) (fun p => π p) (Q c) (fun q => w q) = 0 :=
      funext fun p => (hD hw c p).symm.trans (congrFun h p)
    obtain ⟨a, ha⟩ := (hκR _ (restrict_mem_normalSections hw)).1 (hQ₀ ▸ h3 c₀)
    refine ⟨a, funext fun p => ?_⟩
    by_cases hp : p ∈ C c₀
    · exact (congrFun ha ⟨p, hp⟩).trans (congrArg (a • ·) (hK ⟨p, hp⟩).symm)
    · refine (congrFun (hP0 p _ (restrict_mem_normalSections hw) (hQ hp ▸ h3 p)) ⟨p, rfl⟩).trans ?_
      simp [hK0 p hp]
  · rintro ⟨a, rfl⟩
    refine funext fun p => (hD hw p ⟨p, rfl⟩).trans ?_
    by_cases hp : p ∈ C c₀
    · obtain rfl : (p : ConnectedComponents S) = c₀ := hp
      rw [hQ₀]
      exact congrFun ((hκR _ (restrict_mem_normalSections hw)).2
        ⟨a, funext fun q => congrArg (a • ·) (hK q)⟩) ⟨p, rfl⟩
    · have h4 : (fun q : C p => (a • K) q) = 0 := funext fun q => by
        simp [hK0 q fun h => hp (q.2.symm.trans h)]
      rw [h4]
      exact congrFun (congrArg Subtype.val (map_zero (operatorMap (hu' p)
        (isSubbundle_normal (hu' p) (hI' p)).1 (hQ hp ▸ hP p)))) ⟨p, rfl⟩
  · have h3 := (hD hw c₀ p).symm.trans (congrFun h p)
    rw [hQ₀] at h3
    refine h3.trans ?_
    simp [F, hK]

end BareCurves
