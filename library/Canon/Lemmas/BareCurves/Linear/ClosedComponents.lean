/-
The antilinear forms on a closed component of a surface.
-/
import Canon.Lemmas.BareCurves.Linear.ClosedForms
import Canon.Lemmas.BareCurves.Linear.Forms
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface

/-!
# The antilinear forms on a closed component

The functions and forms on a surface that vanish off a component without boundary are those on this
component.  So the antilinear forms that vanish off the component have, modulo the images of
functions, the dimension `2 - χ`, where `χ` is the Euler characteristic of the component.

## Main definition

* `BareCurves.toOpens`: the retraction of a surface to a union of components.

## Main results

* `BareCurves.contMDiff_indicator`, `BareCurves.indicator_mem_antilinearForms`: functions and forms
  on a union of components, extended by zero.
* `BareCurves.exists_componentForms`: **the forms on a closed component**.
-/

open Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {C : Opens S}
  {n : ℕ}

/-- The restriction of a function to an open set. -/
theorem dbar_comp_val {w : S → Fin n → ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w)
    (p : C) : dbar (fun q : C => w q) p = dbar w p := by
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (fun q : C => w q) p =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : C → S) p) :=
    mfderiv_comp p ((hw p).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp))
  rw [mfderiv_opens_subtype_val] at h1
  rw [dbar, dbar, h1]
  rfl

/-- The points of the set `C` as such, and all others as `c`. -/
def toOpens (c : C) (p : S) : C := by
  classical exact if h : p ∈ C then ⟨p, h⟩ else c

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
theorem toOpens_of_mem (c : C) {p : S} (h : p ∈ C) : toOpens c p = ⟨p, h⟩ := dif_pos h

/-- On an open and closed set this is a smooth retraction. -/
theorem contMDiff_toOpens (hC : IsClosed (C : Set S)) (c : C) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (toOpens c) := by
  refine (ContMDiff.subtypeVal_comp_iff C _).1 fun p => ?_
  by_cases hp : p ∈ C
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [C.isOpen.mem_nhds hp] with q hq
    exact congrArg Subtype.val (toOpens_of_mem c hq)
  · refine (contMDiffAt_const (c := (c : S))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hp] with q hq
    exact congrArg Subtype.val (dif_neg hq)

theorem mfderiv_toOpens (hC : IsClosed (C : Set S)) (c : C) {p : S} (hp : p ∈ C) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (toOpens c) p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have h1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun q => (toOpens c q : S)) p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : C → S) (toOpens c p)).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (toOpens c) p) :=
    mfderiv_comp p ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiff_toOpens hC c p).mdifferentiableAt (by simp))
  have h2 : (fun q => (toOpens c q : S)) =ᶠ[𝓝 p] id := by
    filter_upwards [C.isOpen.mem_nhds hp] with q hq
    exact congrArg Subtype.val (toOpens_of_mem c hq)
  rw [mfderiv_opens_subtype_val, h2.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

/-- The extension of a function by zero. -/
theorem contMDiff_indicator (hC : IsClosed (C : Set S)) (c : C) {w : C → Fin n → ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ ((C : Set S).indicator fun p => w (toOpens c p)) := by
  intro p
  by_cases hp : p ∈ C
  · refine (hw.comp (contMDiff_toOpens hC c) p).congr_of_eventuallyEq ?_
    filter_upwards [C.isOpen.mem_nhds hp] with q hq
    exact indicator_of_mem hq _
  · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hp] with q hq
    exact indicator_of_notMem hq _

theorem dbar_indicator (hC : IsClosed (C : Set S)) (c : C) {w : C → Fin n → ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w) :
    dbar ((C : Set S).indicator fun p => w (toOpens c p)) =
      (C : Set S).indicator fun p => dbar w (toOpens c p) := by
  funext p
  by_cases hp : p ∈ C
  · rw [indicator_of_mem hp, toOpens_of_mem c hp]
    refine (dbar_comp_val (contMDiff_indicator hC c hw) ⟨p, hp⟩).symm.trans
      (congrArg (dbar · _) (funext fun q => ?_))
    rw [indicator_of_mem q.2, toOpens_of_mem c q.2]
  · rw [indicator_of_notMem hp]
    refine dbar_eq_zero_of_eventuallyEq (c := 0) ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hp] with q hq
    exact indicator_of_notMem hq _

section

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The restriction of a form to an open set. -/
theorem restrict_mem_antilinearForms {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hf : f ∈ antilinearForms S n) : (fun p : C => f p) ∈ antilinearForms C n := by
  refine ⟨?_, fun p v => hf.2 p v⟩
  have h1 := hf.1.comp ((contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := C)).contMDiff_tangentMap
    (m := ∞) le_rfl)
  refine h1.congr fun v => congrArg (f v.1) ?_
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v.2)
    (mfderiv_opens_subtype_val C v.1)).symm

/-- The extension of a form by zero. -/
theorem indicator_mem_antilinearForms (hC : IsClosed (C : Set S)) (c : C)
    {f : C → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms C n) :
    ((C : Set S).indicator fun p => f (toOpens c p)) ∈ antilinearForms S n := by
  refine ⟨fun v => ?_, fun p v => ?_⟩
  · have hπ := (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) (M := S))).continuousAt (x := v)
    by_cases hv : v.1 ∈ C
    · refine (hf.1.comp ((contMDiff_toOpens hC c).contMDiff_tangentMap (m := ∞) le_rfl)
        v).congr_of_eventuallyEq ?_
      filter_upwards [hπ (C.isOpen.mem_nhds hv)] with q hq
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L q.2)
        (indicator_of_mem (s := (C : Set S)) hq _)).trans (congrArg (f _) (congrArg
          (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L q.2)
            (mfderiv_toOpens hC c hq)).symm)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hπ (hC.isOpen_compl.mem_nhds hv)] with q hq
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L q.2)
        (indicator_of_notMem (s := (C : Set S)) hq _)
  · by_cases hp : p ∈ C
    · rw [indicator_of_mem hp]
      exact hf.2 _ v
    · rw [indicator_of_notMem hp]
      simp

end

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- The equation on a closed connected surface. -/
theorem exists_existsUnique_dbar_add [ConnectedSpace S] (hb : (𝓡∂ 2).boundary S = ∅) :
    ∃ (n : ℕ) (h : Fin n → antilinearForms S 1),
      (n : ℤ) = 2 - AlgebraicTopology.eulerCharacteristic S ∧ ∀ f ∈ antilinearForms S 1, ∀ p₀ z,
        ∃! x : (S → Fin 1 → ℂ) × (Fin n → ℝ), (ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ x.1 ∧
          x.1 p₀ = z) ∧ f = dbar x.1 + ∑ j, x.2 j • (h j).1 := by
  obtain ⟨n, h, hn, hh⟩ := exists_antilinearForms_eq hb
  have := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  have hreal {w : S → Fin 1 → ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w) :
        w ∈ realFunctions S 1 := ⟨hw, fun p hp => by simp [hb] at hp⟩
  have hadd {w w' : S → Fin 1 → ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w)
      (hw' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w') : dbar (w + w') = dbar w + dbar w' :=
    congrArg Subtype.val (map_add dbarForm (⟨w, hreal hw⟩ : realFunctions S 1) ⟨w', hreal hw'⟩)
  refine ⟨n, h, hn, fun f hf p₀ z => ?_⟩
  obtain ⟨a, ⟨w, hw, hfw⟩, ha⟩ := hh f hf
  have hz (z : Fin 1 → ℂ) : dbar (fun _ : S => z) = 0 :=
    funext fun p => dbar_eq_zero_of_eventuallyEq (c := z) .rfl
  refine ⟨(w + fun _ => z - w p₀, a), ⟨⟨hw.1.add contMDiff_const, by simp⟩, ?_⟩, ?_⟩
  · rw [hadd hw.1 contMDiff_const, hz, add_zero, hfw]
  · rintro ⟨w', a'⟩ ⟨⟨hw', hz'⟩, hf'⟩
    obtain rfl := ha a' ⟨w', hreal hw', hf'⟩
    refine Prod.ext ?_ rfl
    have h1 : dbar w' = dbar w := add_right_cancel (hf'.symm.trans hfw)
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ (w' - w) := hw'.sub hw.1
    have h3 : dbar (w' - w) = 0 := by
      have h4 := hadd h2 hw.1
      rw [sub_add_cancel, h1] at h4
      exact right_eq_add.1 h4
    funext p
    have h4 : w' p - w p = w' p₀ - w p₀ := eq_of_dbar_eq_zero h2 h3 p p₀
    rw [show w' p₀ = z from hz'] at h4
    exact (add_sub_cancel _ _).symm.trans (congrArg (w p + ·) h4)

/-- The equation on a closed component. -/
theorem exists_componentForms {p₀ : S}
    (hC : Disjoint (connectedComponent p₀) ((𝓡∂ 2).boundary S)) :
    ∃ (n : ℕ) (h : Fin n → antilinearForms S 1),
      (n : ℤ) = 2 - AlgebraicTopology.eulerCharacteristic (connectedComponent p₀) ∧
        (∀ j, ∀ p ∉ connectedComponent p₀, (h j).1 p = 0) ∧
          ∀ f ∈ antilinearForms S 1, (∀ p ∉ connectedComponent p₀, f p = 0) → ∀ z,
            ∃! x : (S → Fin 1 → ℂ) × (Fin n → ℝ), (ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ x.1 ∧
              (∀ p ∉ connectedComponent p₀, x.1 p = 0) ∧ x.1 p₀ = z) ∧
                f = dbar x.1 + ∑ j, x.2 j • (h j).1 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent p₀, isOpen_connectedComponent⟩
  have hCc : IsClosed (C : Set S) := isClosed_connectedComponent
  let c : C := ⟨p₀, mem_connectedComponent⟩
  have := StatementNotions.OpenModuli.borderedRiemannSurface_opens C
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hb : (𝓡∂ 2).boundary C = ∅ := by
    rw [(𝓡∂ 2).boundary_open]
    exact eq_empty_of_forall_notMem fun p hp => disjoint_left.1 hC p.2 hp
  obtain ⟨n, h, hn, hh⟩ := exists_existsUnique_dbar_add hb
  refine ⟨n, fun j => ⟨_, indicator_mem_antilinearForms hCc c (h j).2⟩, hn,
    fun j p hp => indicator_of_notMem (s := (C : Set S)) hp fun p => (h j).1 (toOpens c p),
    fun f hf hf0 z => ?_⟩
  obtain ⟨⟨w, a⟩, ⟨⟨hw, hwz⟩, hfw⟩, hu⟩ := hh _ (restrict_mem_antilinearForms hf) c z
  refine ⟨((C : Set S).indicator fun p => w (toOpens c p), a), ⟨⟨contMDiff_indicator hCc c hw,
    fun p hp => indicator_of_notMem (s := (C : Set S)) hp fun p => w (toOpens c p), ?_⟩, ?_⟩, ?_⟩
  · exact (indicator_of_mem (s := (C : Set S)) c.2 fun p => w (toOpens c p)).trans
      ((congrArg w (toOpens_of_mem c c.2)).trans hwz)
  · funext p
    beta_reduce
    rw [dbar_indicator hCc c hw]
    by_cases hp : p ∈ C
    · have h1 := congrFun hfw ⟨p, hp⟩
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, indicator_of_mem
        (s := (C : Set S)) hp, toOpens_of_mem c hp] at h1 ⊢
      exact h1
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, indicator_of_notMem
        (s := (C : Set S)) hp, hf0 p hp, zero_add]
      exact (Finset.sum_eq_zero fun j _ =>
        smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ)) (a j)).symm
  · rintro ⟨w', a'⟩ ⟨⟨hw', hw0, hwz'⟩, hf'⟩
    have h1 := hu (fun p => w' p, a') ⟨⟨hw'.comp contMDiff_subtype_val, hwz'⟩, funext fun p => ?_⟩
    · obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
      refine Prod.ext (funext fun p => ?_) rfl
      by_cases hp : p ∈ C
      · exact (congrFun h2 ⟨p, hp⟩).trans ((congrArg w (toOpens_of_mem c hp)).symm.trans
          (indicator_of_mem (s := (C : Set S)) hp fun p => w (toOpens c p)).symm)
      · exact (hw0 p hp).trans
          (indicator_of_notMem (s := (C : Set S)) hp fun p => w (toOpens c p)).symm
    · have h2 := congrFun hf' p
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, indicator_of_mem
        (s := (C : Set S)) p.2, toOpens_of_mem c p.2] at h2 ⊢
      rw [dbar_comp_val hw']
      exact h2

end BareCurves
