/-
Dilates of the quantum observables of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Leibniz
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Dilation
import Canon.Lemmas.FieldTheory.FormTheory.Scales

/-!
# Dilates of quantum observables

The value of the dilate of a quantum observable of a free theory of forms at a scale is the dilate
of its value at the scale that the dilation takes to this one.

## Main definitions

* `BVTheory.PairedForms.dilate`: the dilate.

## Main results

* `BVTheory.PairedForms.family_dilate`: its values at the scales.
-/

open scoped Manifold ContDiff Topology
open FurtherTheory.BVExamples Real Set Filter

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {p : ℤ} {O : QuantumSeries X.gaugeFixing}

/-- The dilate by the factor `exp l` of a quantum observable. -/
def dilate (l : ℝ) (O : QuantumSeries X.gaugeFixing) : QuantumSeries X.gaugeFixing :=
  X.quantisation.ofSeries (X.scale 0) fun i =>
    dilateJet X.weight (exp l) (O.family (X.scale (-l)) i)

variable {X} (hO : X.quantisation.IsObservable univ p O.family)
include hO

/-- The values of an observable at two scales. -/
theorem family_scale (σ τ : ℝ) :
    O.family (X.scale τ) = expContract (X.propagator σ τ) (O.family (X.scale σ)) :=
  X.gaugeFixing.family_eq_expContract rfl hO (X.isPropagatorDifference_propagator σ τ)

theorem dilate_spec (l : ℝ) : X.quantisation.IsObservable univ p (X.dilate l O).family ∧
    (X.dilate l O).family (X.scale 0) =
      fun i => dilateJet X.weight (exp l) (O.family (X.scale (-l)) i) :=
  Quantisation.ofSeries_spec (X.scale 0) fun i => dilateJet_mem (fun _ => rfl)
    (fun _ _ => trivial) (hO.isClassicalObservable (X.scale (-l)) i)

/-- **The values of the dilate at the scales.** -/
theorem family_dilate (l σ : ℝ) (i : ℕ) : (X.dilate l O).family (X.scale σ) i =
    dilateJet X.weight (exp l) (O.family (X.scale (σ - l)) i) := by
  obtain ⟨h1, h2⟩ := dilate_spec hO l
  have h3 := X.dilateKernel_propagator (-l) (σ - l) l
  rw [neg_add_cancel, sub_add_cancel] at h3
  rw [family_scale h1 0 σ, h2, expContract_dilateJet _
    (X.isPropagatorDifference_propagator 0 σ).isContractionKernel.isSmoothKernel, h3,
    ← family_scale hO (-l) (σ - l)]

omit hO in
variable (X) in
/-- Small scales are small over compact sets. -/
theorem eventually_scale {W : Set (Fin 2 → Rn n)} {K : Set (Rn n)} (hW : IsDiagonalNhd W)
    (hK : IsCompact K) : ∀ᶠ σ in atBot, distSupport (X.scale σ).1 ∩ {x | x 0 ∈ K} ⊆ W := by
  by_contra h
  obtain ⟨σ, hσ, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  obtain ⟨j, hj⟩ := (X.tendsToZero_scale hσ W K hW hK).exists
  exact h j hj

omit hO in
/-- **The supports of dilates** of observables with supports in common. -/
theorem hasSupportsOverCompacts_dilate {U V : Set (Rn n)} (hV : IsOpen V)
    {B : Set (QuantumSeries X.gaugeFixing)}
    (hB : ∀ O ∈ B, X.quantisation.IsObservable univ p O.family) (hs : HasSupportsOverCompacts U B)
    {K : Set ℝ} (hK : IsCompact K) (hKV : ∀ l ∈ K, ∀ y ∈ U, exp l • y ∈ V) :
    HasSupportsOverCompacts V (image2 X.dilate K B) := by
  refine X.quantisation.hasSupportsOverCompacts_of_tendsToZero
    (exists_difference_supported exists_isPropagatorDifference)
    (fun _ => X.gaugeFixing.exists_isWithin) (X.tendsToZero_scale
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) hV (U' := univ) (p := p) ?_
    fun b => ?_
  · rintro _ ⟨l, -, O, hO, rfl⟩
    exact (dilate_spec (hB O hO) l).1
  obtain ⟨C, hCU, hC, W, K', hW, hK', h⟩ := hs b
  refine ⟨(fun q : ℝ × Rn n => exp q.1 • q.2) '' (K ×ˢ C), ?_, (hK.prod hC).image (by fun_prop), ?_⟩
  · rintro _ ⟨⟨l, y⟩, ⟨hl, hy⟩, rfl⟩
    exact hKV l hl y (hCU hy)
  obtain ⟨σ₀, hσ₀⟩ := eventually_atBot.1 (X.eventually_scale hW hK')
  obtain ⟨R, hR⟩ := hK.bddBelow
  filter_upwards [eventually_ge_atTop ⌈-R - σ₀⌉₊] with j hj
  rintro _ ⟨l, hl, O, hO, rfl⟩
  have hj' : -R - σ₀ ≤ j := (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
  have h1 := h O hO (X.scale (-j - l)) (hσ₀ _ (by linarith [hR hl]))
  show distSupport ((X.dilate l O).family (X.scale (-j)) b.1 b.2) ⊆ _
  rw [family_dilate (hB O hO)]
  refine ((isLocalArrayMap_dilateKernel (fun _ => rfl) X.weight (exp l)).comp_spec
    ((hB O hO).isDistribution _ b.1 b.2)
    ((hB O hO).hasCompactSupportIn _ b.1 b.2).isCompact_distSupport).2.trans ?_
  rintro _ ⟨y, hy, rfl⟩ i -
  exact ⟨(l, y i), ⟨hl, h1 hy i trivial⟩, rfl⟩

omit hO in
/-- **Dilates of observables are observables** on each open set that contains the dilate of the
given one. -/
theorem isObservable_dilate {U V : Set (Rn n)} (hO : X.quantisation.IsObservable U p O.family)
    (hV : IsOpen V) {l : ℝ} (h : ∀ y ∈ U, exp l • y ∈ V) :
    X.quantisation.IsObservable V p (X.dilate l O).family := by
  have hO' := hO.mono isOpen_univ (subset_univ U)
  have hs := hasSupportsOverCompacts_dilate hV (B := {O}) (fun _ h => h ▸ hO')
    (X.quantisation.hasSupportsOverCompacts_singleton
      (exists_difference_supported exists_isPropagatorDifference)
      (fun _ => X.gaugeFixing.exists_isWithin) hO.isOpen hO) (isCompact_singleton (x := l))
    fun _ hl => hl ▸ h
  rw [image2_singleton] at hs
  exact (dilate_spec hO' l).1.of_hasSupportsOverCompacts hV hs

omit hO in
/-- **Dilates of bounded sets are bounded.** -/
theorem isBoundedObservables_dilate {U V : Set (Rn n)} (hV : IsOpen V)
    {B : Set (QuantumSeries X.gaugeFixing)}
    (hB : ∀ O ∈ B, X.quantisation.IsObservable U p O.family) (hb : IsBoundedObservables U B)
    {l : ℝ} (h : ∀ y ∈ U, exp l • y ∈ V) : IsBoundedObservables V (X.dilate l '' B) := by
  have hB' : ∀ O ∈ B, X.quantisation.IsObservable univ p O.family := fun O hO =>
    (hB O hO).mono isOpen_univ (subset_univ U)
  have hs := hasSupportsOverCompacts_dilate hV hB' hb.2 (isCompact_singleton (x := l))
    fun _ hl => hl ▸ h
  rw [image2_singleton_left] at hs
  have hDB : X.dilate l '' B ⊆ {O | X.quantisation.IsObservable V p O.family} := by
    rintro _ ⟨O, hO, rfl⟩
    exact isObservable_dilate (hB O hO) hV h
  refine ⟨fun a Ψ w hw => ?_, hs⟩
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (X.scale 0) Ψ
  refine X.quantisation.exists_bound_of_scale hP hP.isContractionKernel hDB a
    (fun b _ => X.quantisation.exists_common_compact
      (exists_difference_supported exists_isPropagatorDifference)
      (fun _ => X.gaugeFixing.exists_isWithin) hDB hs b (X.scale 0)) (fun b _ u hu => ?_) hw
  obtain ⟨c, hc⟩ := hb.1 b (X.scale (0 - l)) (dilateKernel X.weight (exp l) u)
    (IsTestKernel.dilateKernel hu _ (exp_pos l).ne')
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  show |(X.dilate l O).family (X.scale 0) b.1 b.2 u| ≤ c
  rw [family_dilate (hB' O hO), dilateJet_apply _ _ hu.1]
  exact hc O hO

/-- One dilation after another. -/
theorem dilate_dilate (l l' : ℝ) : X.dilate l' (X.dilate l O) = X.dilate (l' + l) O := by
  have h := (dilate_spec hO l).1
  refine (dilate_spec h l').1.ext_of_family_eq (dilate_spec hO (l' + l)).1 (Ψ := X.scale 0)
    (funext fun i => ?_)
  rw [family_dilate h, family_dilate hO, family_dilate hO, dilateJet_dilateJet, exp_add, sub_sub]

/-- The dilation by the factor one. -/
theorem dilate_zero : X.dilate 0 O = O :=
  (dilate_spec hO 0).1.ext_of_family_eq hO (Ψ := X.scale 0) (funext fun i => by
    rw [family_dilate hO, exp_zero, sub_zero]
    exact dilateJet_one (fun _ => rfl) (hO.isClassicalObservable _ i))

omit hO in
/-- **Dilates of products of observables.** -/
theorem dilate_product {q : ℤ} {U U' V V' : Set (Rn n)} (hU : Disjoint U U') (hV : Disjoint V V')
    {O' R R' : QuantumSeries X.gaugeFixing} (hO : X.quantisation.IsObservable U p O.family)
    (hO' : X.quantisation.IsObservable U' q O'.family)
    (hR : X.quantisation.IsObservable univ (p + q) R.family)
    (hR' : X.quantisation.IsObservable univ (p + q) R'.family) {l : ℝ}
    (hl : X.quantisation.IsObservable V p (X.dilate l O).family)
    (hl' : X.quantisation.IsObservable V' q (X.dilate l O').family)
    (e : X.quantisation.IsObservableProduct O.family O'.family R.family)
    (e' : X.quantisation.IsObservableProduct (X.dilate l O).family (X.dilate l O').family
      R'.family) : X.dilate l R = R' := by
  have hn : Tendsto (fun j : ℕ => -(j : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have h := (FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct _ hO.isOpen hO'.isOpen hU
    hO hO' e).eventually_eq_mul (X.tendsToZero_scale (tendsto_atBot_add_const_right _ (-l) hn))
      hO.isOpen hO'.isOpen hU hO hO' hR
  have h' := (FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct _ hl.isOpen hl'.isOpen hV
    hl hl' e').eventually_eq_mul (X.tendsToZero_scale hn) hl.isOpen hl'.isOpen hV hl hl' hR'
  have key := (dilate_spec hR l).1.ext_of_eventually exists_isPropagatorDifference hR'
    (Φ := fun j : ℕ => X.scale (-j)) fun i m => ?_
  · exact funext fun a => funext fun Ψ => congrFun (congrFun (congrFun key Ψ) a.1) a.2
  filter_upwards [h (i, m), h' (i, m)] with j h1 h2 w hw
  have huniv : ∀ {W : Set (Rn n)} {d : ℤ} {Q : QuantumSeries X.gaugeFixing},
      X.quantisation.IsObservable W d Q.family → X.quantisation.IsObservable univ d Q.family :=
    fun hQ => hQ.mono isOpen_univ (subset_univ _)
  rw [← sub_eq_add_neg] at h1
  rw [family_dilate hR, dilateJet_apply _ _ hw.1, h1, h2]
  refine (dilateJet_apply _ (seriesObservableMul _ _ i) hw.1).symm.trans
    (congrFun (congrFun ?_ m) w)
  simp only [seriesObservableMul, map_sum, family_dilate (huniv hO), family_dilate (huniv hO')]
  exact Finset.sum_congr rfl fun r _ => dilateJet_observableMul (fun _ => rfl) _
    (hO'.isClassicalObservable _ r.2)

end BVTheory.PairedForms
