/-
Holomorphic forms with logarithmic poles along a normal crossings divisor of a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Crossing.Compact
import Canon.Lemmas.DeligneWeight.Forms.Chart
import Canon.Lemmas.DeligneWeight.Log.LogMap
import Canon.Lemmas.DeligneWeight.Pair.CechHodge

/-!
# Logarithmic forms on a complex manifold

Let `D` be a normal crossings divisor of a complex manifold `M`.  The forms off `D` that are near a
point holomorphic with logarithmic poles along `D`, at most `m` at a time, do not depend on the
coordinates.  They form a complex with local conditions on `M`, which pulls back along holomorphic
maps.

## Main definitions

* `FurtherNotions.DeligneWeight.IsLogFormAt D m η x`: near `x` the form `η` is holomorphic with
  logarithmic poles along `D`, at most `m` at a time.
* `FurtherNotions.DeligneWeight.logForms hD`: the complex of logarithmic forms.

## Main results

* `FurtherNotions.DeligneWeight.IsCrossingChart.isLogFormAt_iff`: the condition in any crossing chart.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d d' : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d'))) N] {D : Set M} {D' : Set N} {m : ℤ} {k : ℕ}

/-- In crossing charts the pull-back of a logarithmic form along a holomorphic map is
logarithmic. -/
theorem IsHolomorphicMap.isLogAt {g : M → N} (hg : IsHolomorphicMap d d' g)
    (hD : ∀ x, g x ∈ D' → x ∈ D) {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)}
    (he : IsCrossingChart D e T) {f : OpenPartialHomeomorph N (Fin d' → ℂ)} {T' : Finset (Fin d')}
    (hf : IsCrossingChart D' f T') {x : M} (hx : x ∈ e.source) (hx' : g x ∈ f.source)
    {η : (x : N) → TangentSpace (𝓡 (2 * d')) x [⋀^Fin k]→L[ℝ] ℂ}
    (h : IsLogAt T' m (inChart f η) (f (g x))) :
    IsLogAt T m (inChart e (Manifold.pullback (𝓡 (2 * d)) (𝓡 (2 * d')) g η)) (e x) := by
  have hex := e.left_inv hx
  have hc := hg.contMDiff.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hx))
  have h1 : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ g (e.symm z) ∈ f.source :=
    (e.open_target.eventually_mem (e.map_source hx)).and (hc.eventually (by
      rw [Function.comp_apply, hex]
      exact f.open_source.mem_nhds hx'))
  have h2 : IsLogMapAt T T' (f ∘ g ∘ e.symm) (e x) := by
    refine isLogMapAt (h1.mono fun z hz => hg.differentiableAt he.toIsComplexChart
      hf.toIsComplexChart hz.1 hz.2) (h1.mono fun z hz hz0 i hi hzi => ?_)
    obtain ⟨j, hj, hj0⟩ := (he.mem_iff _ (e.map_target hz.1)).1
      (hD _ ((hf.mem_iff _ hz.2).2 ⟨i, hi, hzi⟩))
    exact hz0 j hj (by rwa [e.right_inv hz.1] at hj0)
  refine (IsLogAt.pullback h2 (by rwa [Function.comp_apply, Function.comp_apply, hex])).congr
    (h1.mono fun z hz _ => ?_)
  exact (hg.inChart_pullback he.toIsComplexChart hf.toIsComplexChart hz.1 hz.2 η).symm

variable (d) in
/-- The identity is holomorphic. -/
theorem isHolomorphicMap_id : IsHolomorphicMap d d (id : M → M) where
  contMDiff := contMDiff_id
  mfderiv_complexStructure x v := by
    rw [mfderiv_id]
    rfl

/-- Near the point `x` of a complex manifold the form `η` is **holomorphic with logarithmic poles**
along the normal crossings divisor `D`, at most `m` at a time. -/
def IsLogFormAt (D : Set M) (m : ℤ) (η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ)
    (x : M) : Prop :=
  ∃ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (T : Finset (Fin d)), IsCrossingChart D e T ∧
    x ∈ e.source ∧ IsLogAt T m (inChart e η) (e x)

/-- The condition can be tested in **any crossing chart**. -/
theorem IsCrossingChart.isLogFormAt_iff {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    {T : Finset (Fin d)} (he : IsCrossingChart D e T) {x : M} (hx : x ∈ e.source)
    {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ} :
    IsLogFormAt D m η x ↔ IsLogAt T m (inChart e η) (e x) := by
  refine ⟨fun ⟨e', T', he', hx', h⟩ => ?_, fun h => ⟨e, T, he, hx, h⟩⟩
  have h1 := (isHolomorphicMap_id d).isLogAt (fun _ h => h) he he' hx hx' h
  have h2 : Manifold.pullback (𝓡 (2 * d)) (𝓡 (2 * d)) id η = η := by
    funext y
    ext v
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl
  rwa [h2] at h1

namespace IsLogFormAt

variable {x : M} {η η' : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ} {m' : ℤ}

theorem add (h : IsLogFormAt D m η x) (h' : IsLogFormAt D m η' x) :
    IsLogFormAt D m (η + η') x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  exact ⟨e, T, he, hx, h.add ((he.isLogFormAt_iff hx).1 h')⟩

theorem smul (c : ℂ) (h : IsLogFormAt D m η x) : IsLogFormAt D m (c • η) x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  exact ⟨e, T, he, hx, h.smul c⟩

theorem mono (hm : m ≤ m') (h : IsLogFormAt D m η x) : IsLogFormAt D m' η x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  exact ⟨e, T, he, hx, h.mono hm⟩

/-- A form of degree `k` has at most `k` poles at a time. -/
theorem of_le (h : IsLogFormAt D m η x) (hk : k ≤ m') : IsLogFormAt D m' η x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  exact ⟨e, T, he, hx, h.of_le hk⟩

/-- A form with a negative number of poles is zero. -/
theorem eventually_eq_zero (h : IsLogFormAt D m η x) (hm : m < 0) :
    ∀ᶠ y in 𝓝 x, y ∉ D → η y = 0 := by
  obtain ⟨e, T, he, hx, h⟩ := h
  filter_upwards [(e.continuousAt hx).eventually (h.eventually_eq_zero hm),
    e.open_source.mem_nhds hx] with y hy hye hyD
  rw [← he.toIsComplexChart.ofChart_inChart hye η]
  show (inChart e η (e y)).compContinuousLinearMap _ = 0
  rw [hy fun i hi hi0 => hyD ((he.mem_iff y hye).2 ⟨i, hi, hi0⟩)]
  rfl

/-- The condition concerns only the values of the form off the divisor near the point. -/
theorem congr (h : IsLogFormAt D m η x) (h' : ∀ᶠ y in 𝓝 x, y ∉ D → η y = η' y) :
    IsLogFormAt D m η' x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  refine ⟨e, T, he, hx, h.congr ?_⟩
  have h1 := (e.continuousAt_symm (e.map_source hx)).eventually (by rwa [e.left_inv hx])
  filter_upwards [h1, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt hz0
  refine congrArg (fun f : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ =>
    f.compContinuousLinearMap _) (hz fun hzD => ?_)
  obtain ⟨j, hj, hj0⟩ := (he.mem_iff _ (e.map_target hzt)).1 hzD
  exact hz0 j hj (by rwa [e.right_inv hzt] at hj0)

/-- **Pull-backs of logarithmic forms** along holomorphic maps are logarithmic. -/
theorem pullback (hD : IsNormalCrossings d D) {g : M → N} (hg : IsHolomorphicMap d d' g)
    (hgD : ∀ x, g x ∈ D' → x ∈ D) {η : (x : N) → TangentSpace (𝓡 (2 * d')) x [⋀^Fin k]→L[ℝ] ℂ}
    (h : IsLogFormAt D' m η (g x)) :
    IsLogFormAt D m (Manifold.pullback (𝓡 (2 * d)) (𝓡 (2 * d')) g η) x := by
  obtain ⟨e, T, he, hx⟩ := hD x
  obtain ⟨f, T', hf, hx', h⟩ := h
  exact ⟨e, T, he, hx, hg.isLogAt hgD he hf hx hx' h⟩

/-- The **exterior derivative** of a logarithmic form is logarithmic, with as many poles. -/
theorem extDeriv [IsManifold (𝓡 (2 * d)) ∞ M] (h : IsLogFormAt D m η x)
    (hη : ∀ᶠ y in 𝓝 x, y ∉ D → IsSmoothFormAt (𝓡 (2 * d)) η y) :
    IsLogFormAt D m (Manifold.extDeriv (𝓡 (2 * d)) η) x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  refine ⟨e, T, he, hx, h.extDeriv.congr ?_⟩
  have h1 := (e.continuousAt_symm (e.map_source hx)).eventually (by rwa [e.left_inv hx])
  filter_upwards [h1, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt hz0
  refine he.toIsComplexChart.extDeriv_inChart hzt (hz fun hzD => ?_)
  obtain ⟨j, hj, hj0⟩ := (he.mem_iff _ (e.map_target hzt)).1 hzD
  exact hz0 j hj (by rwa [e.right_inv hzt] at hj0)

end IsLogFormAt

/-- A normal crossings divisor is closed. -/
theorem IsNormalCrossings.isClosed (hD : IsNormalCrossings d D) : IsClosed D := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨e, T, he, hxe⟩ := hD x
  have h : ∀ᶠ y in 𝓝 x, ∀ j ∈ T, e y j ≠ 0 := (Finset.eventually_all T).2 fun j hj =>
    ((continuous_apply j).continuousAt.comp (e.continuousAt hxe)).eventually_ne fun h =>
      hx ((he.mem_iff x hxe).2 ⟨j, hj, h⟩)
  filter_upwards [h, e.open_source.mem_nhds hxe] with y hy hye hyD
  obtain ⟨j, hj, hj0⟩ := (he.mem_iff y hye).1 hyD
  exact hy j hj hj0

/-- The complement of a normal crossings divisor. -/
def IsNormalCrossings.compl (hD : IsNormalCrossings d D) : Opens M := ⟨Dᶜ, hD.isClosed.isOpen_compl⟩

variable [IsManifold (𝓡 (2 * d)) ∞ M] [IsManifold (𝓡 (2 * d')) ∞ N]

/-- The forms off a normal crossings divisor that are near the points of `V` **holomorphic with
logarithmic poles**, at most `m` at a time. -/
def logFormsOver (hD : IsNormalCrossings d D) (V : Set M) (m : ℤ) :
    Submodule ℂ (openForms (𝓡 (2 * d)) hD.compl) where
  carrier := {α | ∀ x ∈ V, ∀ k, IsLogFormAt D m (α.1 k) x}
  zero_mem' := fun x _ k => by
    obtain ⟨e, T, he, hx⟩ := hD x
    exact ⟨e, T, he, hx, .zero⟩
  add_mem' h h' x hx k := (h x hx k).add (h' x hx k)
  smul_mem' c _ h x hx k := (h x hx k).smul c

/-- The exterior derivative of a logarithmic form is logarithmic, with as many poles. -/
theorem deriv_mem_logFormsOver {hD : IsNormalCrossings d D} {V : Set M}
    {α : openForms (𝓡 (2 * d)) hD.compl} (h : α ∈ logFormsOver hD V m) :
    openForms.deriv hD.compl α ∈ logFormsOver hD V m := fun x hx k => by
  cases k with
  | zero => exact zero_mem (logFormsOver hD V m) x hx 0
  | succ k =>
    refine ((h x hx k).extDeriv (Eventually.of_forall fun y hy => (α.2 k y).1 hy)).congr
      (Eventually.of_forall fun y hy => ?_)
    exact (openForms.deriv_apply α hy).symm

/-- The **complex of logarithmic forms** along a normal crossings divisor, filtered by the number of
poles. -/
def logForms (hD : IsNormalCrossings d D) : LocalComplex M where
  A := openForms (𝓡 (2 * d)) hD.compl
  d := (openForms.deriv hD.compl).toAddMonoidHom
  P V n m := (openForms.ofDegree (𝓡 (2 * d)) hD.compl n).toAddSubgroup ⊓
    (logFormsOver hD V m).toAddSubgroup
  d_d := openForms.deriv_deriv
  anti hV _ _ _ h := ⟨h.1, fun x hx => h.2 x (hV hx)⟩
  mono hm _ h := ⟨h.1, fun x hx k => (h.2 x hx k).mono hm⟩
  d_mem h := ⟨openForms.deriv_mem_ofDegree h.1, deriv_mem_logFormsOver h.2⟩
  mem_empty h _ := ⟨h.1, fun _ hx => hx.elim⟩

/-- The **pull-back of logarithmic forms** along a holomorphic map for which the preimage of the
divisor is the divisor. -/
def logForms.pullback (hD : IsNormalCrossings d D) (hD' : IsNormalCrossings d' D') {g : M → N}
    (hg : IsHolomorphicMap d d' g) (hgD : ∀ x, g x ∈ D' ↔ x ∈ D) :
    LocalComplex.PullBack g (logForms hD') (logForms hD) where
  f := (openForms.pullback hg.contMDiff fun x => not_congr (hgD x)).toAddMonoidHom
  f_d α := (openForms.deriv_pullback hg.contMDiff (fun x => not_congr (hgD x)) α).symm
  f_mem h := ⟨fun k hk => openForms.pullback_apply_eq_zero hg.contMDiff
      (fun x => not_congr (hgD x)) (h.1 k hk),
    fun _ hx k => (h.2 _ hx k).pullback hD hg fun x => (hgD x).1⟩

/-- The **Hodge filtration** of the logarithmic forms, by the degree. -/
def logForms.hodge (hD : IsNormalCrossings d D) : (logForms hD).LocalFiltration where
  Q a _ :=
    { carrier := {α | ∀ k : ℕ, (k : ℤ) < a → α.1 k = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h h' k hk => (congrArg₂ (· + ·) (h k hk) (h' k hk)).trans (add_zero _)
      neg_mem' := fun h k hk => (congrArg (- ·) (h k hk)).trans neg_zero }
  antitone_Q _ _ _ h _ hα k hk := hα k (hk.trans_le h)
  Q_zero _ := eq_top_iff.2 fun α _ k hk => absurd hk (by omega)
  anti _ := le_rfl
  d_mem h k hk := by
    cases k with
    | zero => rfl
    | succ k => exact openForms.deriv_apply_eq_zero (h k (by push_cast at hk; omega))

end FurtherNotions.DeligneWeight
