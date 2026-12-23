/-
Logarithmic forms and all forms on the complement of a normal crossings divisor.
-/
import Canon.Lemmas.DeligneWeight.Forms.Germ
import Canon.Lemmas.DeligneWeight.Local.Primitive
import Canon.Lemmas.DeligneWeight.Log.ResidueExact
import Canon.Lemmas.DeligneWeight.Purity.Truncation

/-!
# Logarithmic forms and smooth forms

Near each point of a complex manifold the logarithmic forms along a normal crossings divisor have
the same cohomology as all smooth forms on its complement, given by the logarithmic forms with
constant coefficients.  The graded pieces of the filtration by the number of poles have cohomology
in one degree.  So the truncated logarithmic forms are quasi-isomorphic to the truncated smooth
forms and to the logarithmic forms with the filtration by the number of poles.

## Main definitions

* `FurtherNotions.DeligneWeight.logForms.toForms hD`: the inclusion of the logarithmic forms in the
  forms on the complement.

## Main results

* `FurtherNotions.DeligneWeight.logForms.isPure`
* `FurtherNotions.DeligneWeight.logForms.isLocalQuasiIso_toForms`
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]
  [IsManifold (𝓡 (2 * d)) ∞ M] {D : Set M} {hD : IsNormalCrossings d D} {x : M}

/-! ### The filtration by the number of poles -/

namespace logForms

variable (hD) in
/-- The steps of the filtration of the logarithmic forms are those by the number of poles. -/
theorem isPoleFiltration : (logForms hD).IsPoleFiltration where
  le_self {V n m} hnm α hα := ⟨hα.1, fun x hx k => by
    by_cases hk : (k : ℤ) = n
    · exact (hα.2 x hx k).of_le hk.le
    · rw [hα.1 k hk]
      exact zero_mem (logFormsOver hD V n) x hx k⟩
  le_of_neg {V n m} α hα := ⟨hα.1, fun x hx k => (zero_mem (logFormsOver hD V m) x hx k).congr
    (((hα.2 x hx k).eventually_eq_zero (by norm_num)).mono fun y hy hyD => (hy hyD).symm)⟩

variable (hD) in
/-- There are no forms of negative degree. -/
theorem isBoundedBelow : (logForms hD).IsBoundedBelow := fun m =>
  ⟨0, fun V n hn α hα => by
    have h : α = 0 := Subtype.ext <| funext fun k => hα.1 k (by omega)
    rw [h]
    exact zero_mem _⟩

/-- A logarithmic form with a negative number of poles vanishes. -/
theorem mem_logFormsOver_iff {V : Set M} {α : openForms (𝓡 (2 * d)) hD.compl} {m : ℤ} (hm : m < 0) :
    α ∈ logFormsOver hD V m ↔ α ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl V := by
  refine ⟨fun h k x hx => ?_, fun h x hx k => (zero_mem (logFormsOver hD V m) x hx k).congr
    ((h k x hx).mono fun y hy _ => hy.symm)⟩
  filter_upwards [(h x hx k).eventually_eq_zero hm] with y hy
  by_cases hyD : y ∈ D
  · exact (α.2 k y).2 fun h => h hyD
  · exact hy hyD

variable (hD) in
/-- The **inclusion of the logarithmic forms** in the forms on the complement of the divisor. -/
abbrev toForms :
    (logForms hD).unfiltered.Hom (openForms.localComplex (𝓡 (2 * d)) hD.compl) where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem {V n m α} h := ⟨h.1, by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · have h2 : α ∈ (logForms hD).P V n (if m < 0 then -1 else max n 0) := h
      rw [if_pos (by omega)] at h2
      rw [if_neg hm]
      exact (mem_logFormsOver_iff (by norm_num)).1 h2.2⟩

end logForms

/-! ### Germs in a crossing chart -/

section Chart

variable {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)} (he : IsCrossingChart D e T)
  (hx : x ∈ e.source) {k : ℕ} {m : ℤ}

include he hx

/-- The germs of logarithmic forms in a crossing chart. -/
theorem IsCrossingChart.mem_germComplex_iff {α : openForms (𝓡 (2 * d)) hD.compl}
    (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k) :
    α ∈ ((logForms hD).germComplex x).weight k m ↔ IsLogAt T m (inChart e (α.1 k)) (e x) := by
  refine ⟨fun ⟨N, hN, h⟩ => (he.isLogFormAt_iff hx).1 (h.2 x (mem_of_mem_nhds hN) k), fun h =>
    ⟨{y | IsLogFormAt D m (α.1 k) y}, ?_, hα, fun y hy l => ?_⟩⟩
  · filter_upwards [(e.continuousAt hx).eventually h.eventually, e.open_source.mem_nhds hx]
      with y hy hye
    exact (he.isLogFormAt_iff hye).2 hy
  · by_cases hl : l = k
    · rw [hl]
      exact hy
    · rw [hα l (by exact_mod_cast hl)]
      exact zero_mem (logFormsOver hD univ m) y trivial l

/-- The exterior derivative of a form with a logarithmic exterior derivative, in a crossing
chart. -/
theorem IsCrossingChart.isLogAt_extDeriv {α : openForms (𝓡 (2 * d)) hD.compl}
    (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k)
    (h : openForms.deriv hD.compl α ∈ ((logForms hD).germComplex x).weight (k + 1) m) :
    IsLogAt T m (extDeriv (inChart e (α.1 k))) (e x) := by
  have h1 := openForms.deriv_mem_ofDegree hα
  rw [← Nat.cast_succ] at h h1
  refine ((he.mem_germComplex_iff hx h1).1 h).congr ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz h0
  exact (he.contDiffAt_inChart_openForms α hz h0 k).2.symm

/-- A form that near a point is logarithmic with constant coefficients is closed there. -/
theorem IsCrossingChart.mem_cocycles_of_eventually_eq {α : openForms (𝓡 (2 * d)) hD.compl}
    (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k) {f : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ}
    (h : ∀ᶠ y in 𝓝 x, y ∉ D → α.1 k y = ofChart e (constLogForm T f) y) :
    α ∈ ((logForms hD).germComplex x).cocycles k k (-1) := by
  refine ⟨(he.mem_germComplex_iff hx hα).2 ((isLogAt_constLogForm f (e x)).congr
    (((he.eventually_eq_ofChart_iff hx).1 h).mono fun z hz h0 => (hz h0).symm)), ?_⟩
  have h1 := openForms.deriv_mem_ofDegree hα
  rw [← Nat.cast_succ] at h1
  change openForms.deriv hD.compl α ∈ ((logForms hD).germComplex x).weight (k + 1) (-1)
  rw [← Nat.cast_succ]
  refine (he.mem_germComplex_iff hx h1).2 (IsLogAt.zero.congr
    ((he.eventually_deriv_eq hx h).mono fun z hz h0 => ?_))
  exact (extDeriv_constLogForm f h0).symm.trans (hz h0).symm

variable [T2Space M]

/-- A logarithmic form on `ℂ^d` near the point with the coordinates of `x`, as a germ at `x`. -/
theorem IsCrossingChart.exists_mem_germComplex (hD : IsNormalCrossings d D)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} (hf : IsLogAt T m f (e x)) :
    ∃ α : openForms (𝓡 (2 * d)) hD.compl, α ∈ ((logForms hD).germComplex x).weight k m ∧
      α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k ∧
      ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → inChart e (α.1 k) z = f z ∧
        inChart e ((openForms.deriv hD.compl α).1 (k + 1)) z = extDeriv f z := by
  obtain ⟨α, hα, h⟩ := he.exists_openForms hD hx hf.eventually_contDiffAt
  have h' := (he.eventually_eq_ofChart_iff hx).1 h
  refine ⟨α, (he.mem_germComplex_iff hx hα).2 (hf.congr (h'.mono fun z hz h0 => (hz h0).symm)), hα,
    ?_⟩
  filter_upwards [h', he.eventually_deriv_eq hx h] with z hz hz' h0
  exact ⟨hz h0, hz' h0⟩

/-- A logarithmic form with constant coefficients, as a germ. -/
theorem IsCrossingChart.exists_mem_cocycles (hD : IsNormalCrossings d D)
    {f : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ} (hf : m < k → f = 0) :
    ∃ α : openForms (𝓡 (2 * d)) hD.compl, α ∈ ((logForms hD).germComplex x).cocycles k m (-1) ∧
      (m < k → α ∈ ((logForms hD).germComplex x).weight k (-1)) ∧
      α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k ∧
      ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → inChart e (α.1 k) z = constLogForm T f z := by
  obtain ⟨α, hα, h⟩ := he.exists_openForms hD hx (isLogAt_constLogForm (S := T) f
    (e x)).eventually_contDiffAt
  have h1 := he.mem_cocycles_of_eventually_eq hx hα h
  have h2 := (he.eventually_eq_ofChart_iff hx).1 h
  have h3 (hm : m < k) : α ∈ ((logForms hD).germComplex x).weight k (-1) :=
    (he.mem_germComplex_iff hx hα).2 (IsLogAt.zero.congr (h2.mono fun z hz h0 => by
      rw [hz h0, hf hm]
      rfl))
  refine ⟨α, ⟨?_, h1.2⟩, h3, hα, h2⟩
  rcases lt_or_ge m k with hm | hm
  · exact (logForms.isPoleFiltration hD).germ_le_of_neg (h3 hm)
  · exact FilteredComplex.weight_le hm h1.1

/-- A closed logarithmic form that near a point is the exterior derivative of a smooth form is near
this point the exterior derivative of a logarithmic form. -/
theorem IsCrossingChart.exists_mem_germComplex_deriv {α β : openForms (𝓡 (2 * d)) hD.compl}
    (hα : α ∈ ((logForms hD).germComplex x).weight (k + 1) m)
    (hβ : β ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k)
    (h : α - openForms.deriv hD.compl β ∈ ((logForms hD).germComplex x).weight (k + 1) (-1)) :
    ∃ γ : openForms (𝓡 (2 * d)) hD.compl, γ ∈ ((logForms hD).germComplex x).weight k m ∧
      α - openForms.deriv hD.compl γ ∈ ((logForms hD).germComplex x).weight (k + 1) (-1) := by
  have hαk : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (k + 1) := hα.choose_spec.2.1
  have hdk {γ : openForms (𝓡 (2 * d)) hD.compl}
      (hγ : γ ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k) :
      α - openForms.deriv hD.compl γ ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (k + 1 : ℕ) := by
    rw [Nat.cast_succ]
    exact sub_mem hαk (openForms.deriv_mem_ofDegree hγ)
  have h0 : openForms.deriv hD.compl α ∈ ((logForms hD).germComplex x).weight (k + 1 + 1) (-1) := by
    have h1 : openForms.deriv hD.compl (α - openForms.deriv hD.compl β) =
        openForms.deriv hD.compl α := by
      rw [map_sub, openForms.deriv_deriv, sub_zero]
    rw [← h1]
    exact ((logForms hD).germComplex x).d_mem h
  rw [← Nat.cast_succ] at hα hαk h h0 ⊢
  have h1 := (he.mem_germComplex_iff hx (hdk hβ)).1 h |>.eventually_eq_zero (by norm_num)
  obtain ⟨f, hf, -, u, hu, h2⟩ := ((he.mem_germComplex_iff hx
    hαk).1 hα).exists_sub_extDeriv_sub_constLogForm (he.isLogAt_extDeriv hx hαk h0)
  obtain ⟨γ, hγ, hγk, h3⟩ := he.exists_mem_germComplex hx hD hu
  -- the logarithmic form with constant coefficients is the derivative of a smooth one
  obtain rfl := eq_zero_of_eventually_constLogForm_eq T hf (η := inChart e ((β - γ).1 k)) (by
    filter_upwards [h1, h2.eventually_eq_zero (by norm_num), h3,
      e.open_target.mem_nhds (e.map_source hx)] with z hz1 hz2 hz3 hzt h0
    have h4 := he.contDiffAt_inChart_openForms (β - γ) hzt h0 k
    have h5 : inChart e ((openForms.deriv hD.compl (β - γ)).1 (k + 1)) z =
        inChart e ((openForms.deriv hD.compl β).1 (k + 1)) z -
          inChart e ((openForms.deriv hD.compl γ).1 (k + 1)) z := by
      rw [map_sub]
      rfl
    have h6 : inChart e (α.1 (k + 1)) z -
      inChart e ((openForms.deriv hD.compl β).1 (k + 1)) z = 0 := hz1 h0
    refine ⟨h4.1, ?_⟩
    rw [h4.2, h5, (hz3 h0).2, ← sub_eq_zero.1 h6]
    exact (sub_eq_zero.1 (hz2 h0)).symm)
  refine ⟨γ, hγ, (he.mem_germComplex_iff hx (hdk hγk)).2 (h2.congr ?_)⟩
  filter_upwards [h3] with z hz h0
  rw [← (hz h0).2]
  exact sub_zero _

end Chart

/-! ### Purity -/

section

variable [T2Space M]

/-- **Purity of the logarithmic forms**: near each point the forms with at most `m` poles, modulo
those with fewer, have cohomology in degree `m` only, given by closed forms. -/
theorem logForms.isPure (hD : IsNormalCrossings d D) : (logForms hD).IsPure := by
  intro x n m l α ⟨hα, hdα⟩
  obtain ⟨e, T, he, hx⟩ := hD x
  have hαn : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl n := hα.choose_spec.2.1
  rcases lt_or_ge n 0 with hn | hn
  · obtain rfl : α = 0 := Subtype.ext <| funext fun k => hαn k (by omega)
    exact ⟨0, zero_mem _, fun _ => zero_mem _, by
      rw [sub_zero]
      exact zero_mem _⟩
  lift n to ℕ using hn
  have h1 := (he.mem_germComplex_iff hx hαn).1 hα
  have h2 := he.isLogAt_extDeriv hx hαn hdα
  cases n with
  | zero =>
    obtain ⟨f, hf, h3⟩ := h1.exists_sub_constLogForm h2
    obtain ⟨β, hβ, hβ0, hβn, h4⟩ := he.exists_mem_cocycles hx hD (m := m) (f := f) hf
    refine ⟨β, hβ, hβ0, FilteredComplex.mem_coboundaries_of_weight ?_⟩
    refine (he.mem_germComplex_iff hx (sub_mem hαn hβn)).2 (h3.congr (h4.mono fun z hz h0 => ?_))
    rw [← hz h0]
    rfl
  | succ n =>
    obtain ⟨f, -, hf, u, hu, h3⟩ := h1.exists_sub_extDeriv_sub_constLogForm h2
    obtain ⟨β, hβ, hβ0, hβn, h4⟩ := he.exists_mem_cocycles hx hD (m := m) (f := f)
      (by exact_mod_cast hf)
    obtain ⟨γ, hγ, hγn, h5⟩ := he.exists_mem_germComplex hx hD hu
    refine ⟨β, hβ, hβ0, FilteredComplex.mem_coboundaries.2 ⟨γ, ?_, ?_⟩⟩
    · rw [Nat.cast_succ, add_sub_cancel_right]
      exact hγ
    have h6 := openForms.deriv_mem_ofDegree hγn
    rw [← Nat.cast_succ] at h6
    refine (he.mem_germComplex_iff hx (sub_mem (sub_mem hαn hβn) h6)).2 (h3.congr ?_)
    filter_upwards [h4, h5] with z hz hz' h0
    rw [← hz h0, ← (hz' h0).2, sub_right_comm]
    rfl

/-! ### Logarithmic forms and smooth forms -/

/-- Near a point, a closed form on the complement of the divisor is a closed logarithmic form up to
the exterior derivative of a smooth form. -/
theorem logForms.exists_mem_cocycles_sub (hD : IsNormalCrossings d D) (x : M) {n : ℤ}
    {β : openForms (𝓡 (2 * d)) hD.compl} (hβ : β ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl n)
    (h : openForms.deriv hD.compl β ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x}) :
    ∃ α : openForms (𝓡 (2 * d)) hD.compl, α ∈ ((logForms hD).germComplex x).cocycles n n (-1) ∧
      ∃ γ ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (n - 1),
        β - (α + openForms.deriv hD.compl γ) ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x} := by
  obtain ⟨e, T, he, hx⟩ := hD x
  rcases lt_or_ge n 0 with hn | hn
  · obtain rfl : β = 0 := Subtype.ext <| funext fun k => hβ k (by omega)
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  lift n to ℕ using hn
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := he.exists_eq_constLogForm hx hβ h
    exact ⟨β, he.mem_cocycles_of_eventually_eq hx hβ hf, 0, zero_mem _, by simp⟩
  | succ k =>
    rw [Nat.cast_succ] at hβ
    obtain ⟨f, -, α, hα, hf, γ, hγ, hαγ⟩ := he.exists_eq_constLogForm_add hx hβ h
    rw [← Nat.cast_succ] at hα
    refine ⟨α, he.mem_cocycles_of_eventually_eq hx hα hf, γ, ?_, hαγ⟩
    rwa [Nat.cast_succ, add_sub_cancel_right]

omit [T2Space M] in
/-- The germs of forms that vanish near a point. -/
theorem openForms.mem_weight_germComplex_iff {U : Opens M} {n : ℤ} {α : openForms (𝓡 (2 * d)) U} :
    α ∈ ((openForms.localComplex (𝓡 (2 * d)) U).germComplex x).weight n (-1) ↔
      α ∈ openForms.ofDegree (𝓡 (2 * d)) U n ∧ α ∈ openForms.vanishing (𝓡 (2 * d)) U {x} := by
  refine ⟨fun ⟨N, hN, h⟩ => ⟨h.1, fun k y hy => ?_⟩, fun ⟨hα, h⟩ =>
    ⟨{y | ∀ᶠ z in 𝓝 y, α.1 n.toNat z = 0}, (h n.toNat x rfl).eventually_nhds, hα, ?_⟩⟩
  · obtain rfl : y = x := hy
    have h2 := h.2
    rw [if_neg (by norm_num)] at h2
    exact h2 k y (mem_of_mem_nhds hN)
  · rw [if_neg (by norm_num)]
    intro k y hy
    by_cases hk : (k : ℤ) = n
    · obtain rfl : k = n.toNat := by omega
      exact hy
    · exact Eventually.of_forall fun z => congrFun (hα k hk) z

omit [T2Space M] in
/-- The germs of logarithmic forms that vanish near a point. -/
theorem logForms.mem_weight_germComplex_iff {n : ℤ} {α : openForms (𝓡 (2 * d)) hD.compl} :
    α ∈ ((logForms hD).germComplex x).weight n (-1) ↔
      α ∈ ((openForms.localComplex (𝓡 (2 * d)) hD.compl).germComplex x).weight n (-1) := by
  refine exists_congr fun N => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [if_neg (by norm_num)]
  exact logForms.mem_logFormsOver_iff (by norm_num)

/-- **The logarithmic forms have the cohomology of the complement** of the divisor near each
point. -/
theorem logForms.isLocalQuasiIso_toForms (hD : IsNormalCrossings d D) :
    (logForms.toForms hD).IsLocalQuasiIso 0 := by
  refine LocalComplex.Hom.isLocalQuasiIso_iff.2 fun x =>
    ⟨fun n (α : openForms (𝓡 (2 * d)) hD.compl) hα hα' => ?_,
      fun n (β : openForms (𝓡 (2 * d)) hD.compl) hβ => ?_⟩
  · obtain ⟨β, ⟨N, -, hβ, -⟩, hαβ⟩ := FilteredComplex.mem_coboundaries.1 hα'
    have hαβ : α - openForms.deriv hD.compl β ∈ ((logForms hD).germComplex x).weight n (-1) :=
      logForms.mem_weight_germComplex_iff.2 hαβ
    have hα : α ∈ ((logForms hD).germComplex x).weight n (max n 0) := hα.1
    rcases lt_or_ge (n - 1) 0 with hn | hn
    · obtain rfl : β = 0 := Subtype.ext <| funext fun k => hβ k (by omega)
      refine FilteredComplex.mem_coboundaries_of_weight ?_
      rwa [map_zero, sub_zero] at hαβ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [add_sub_cancel_right] at hβ
    obtain ⟨e, T, he, hx⟩ := hD x
    obtain ⟨γ, hγ, h⟩ := he.exists_mem_germComplex_deriv hx hα hβ hαβ
    refine FilteredComplex.mem_coboundaries.2 ⟨γ, ?_, h⟩
    rw [add_sub_cancel_right]
    exact FilteredComplex.weight_le (le_max_left _ _)
      ((logForms.isPoleFiltration hD).germ_le_self (by omega) hγ)
  · have hβn : β ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl n := hβ.1.choose_spec.2.1
    obtain ⟨α, hα, γ, hγ, h⟩ := logForms.exists_mem_cocycles_sub hD x hβn
      (openForms.mem_weight_germComplex_iff.1 hβ.2).2
    refine ⟨α, ⟨FilteredComplex.weight_le (le_max_left _ _) hα.1, hα.2⟩,
      FilteredComplex.mem_coboundaries.2 ⟨γ, ⟨univ, univ_mem, hγ, trivial⟩, ?_⟩⟩
    have h1 := openForms.deriv_mem_ofDegree hγ
    rw [sub_add_cancel] at h1
    refine openForms.mem_weight_germComplex_iff.2
      ⟨sub_mem (sub_mem hβn hα.1.choose_spec.2.1) h1, ?_⟩
    rw [← sub_sub] at h
    exact h

end

end FurtherNotions.DeligneWeight

end
