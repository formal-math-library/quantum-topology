/-
Limits of pull-backs of forms along moving points.
-/
import Canon.Manifold.DifferentialForm
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList

/-!
# Forms along moving points

A family of points with linear maps into their tangent spaces tends to a point with a linear map
if the points do and the maps, read in the chart at that point, do.  The pull-backs of a form that
is continuous at the limit then tend to the pull-back there, and so do products of such pull-backs.

## Main definitions

* `BVBFV.TendstoWithDeriv`: points with linear maps into their tangent spaces tend to a point.
* `BVBFV.TendstoFactor`: homogeneous forms of a fixed degree tend to a homogeneous form.

## Main results

* `BVBFV.TendstoWithDeriv.prodMk`, `BVBFV.TendstoWithDeriv.tendsto_pullback`
* `BVBFV.tendsto_wedgeValue_map`: the products tend to the product.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {α : Type*} {l : Filter α}

/-- Pulling back forms is continuous in the form and the map together. -/
theorem tendsto_compContinuousLinearMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℕ} {a : α → V [⋀^Fin q]→L[ℝ] ℝ}
    {A : α → W →L[ℝ] V} {a₀ : V [⋀^Fin q]→L[ℝ] ℝ} {A₀ : W →L[ℝ] V} (ha : Tendsto a l (𝓝 a₀))
    (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun t => (a t).compContinuousLinearMap (A t)) l
      (𝓝 (a₀.compContinuousLinearMap A₀)) :=
  (Manifold.contDiff_alternating_compContinuousLinearMap.continuous.tendsto (a₀, A₀)).comp
    (ha.prodMk_nhds hA)

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Points with linear maps into their tangent spaces tend to a point with such a map, the maps
read in the chart at the limit. -/
def TendstoWithDeriv (l : Filter α) (pt : α → M) (A : α → X →L[ℝ] E) (c : M) (A₀ : X →L[ℝ] E) :
    Prop :=
  Tendsto pt l (𝓝 c) ∧ ∃ A' : α → X →L[ℝ] E, Tendsto A' l (𝓝 A₀) ∧
    ∀ᶠ t in l, A t = (tangentCoordChange I c (pt t) (pt t)).comp (A' t)

variable {I}

/-- A point that stays. -/
theorem tendstoWithDeriv_const (c : M) (A : X →L[ℝ] E) :
    TendstoWithDeriv I l (fun _ => c) (fun _ => A) c A :=
  ⟨tendsto_const_nhds, fun _ => A, tendsto_const_nhds, .of_forall fun _ =>
    ContinuousLinearMap.ext fun _ => (tangentCoordChange_self (mem_extChartAt_source c)).symm⟩

/-- The property depends on the eventual values alone. -/
theorem TendstoWithDeriv.congr {pt pt' : α → M} {A A' : α → X →L[ℝ] E} {c : M}
    {A₀ : X →L[ℝ] E} (h : TendstoWithDeriv I l pt A c A₀) (hp : pt =ᶠ[l] pt')
    (hA : A =ᶠ[l] A') : TendstoWithDeriv I l pt' A' c A₀ := by
  obtain ⟨h1, B, h2, h3⟩ := h
  refine ⟨h1.congr' hp, B, h2, ?_⟩
  filter_upwards [h3, hp, hA] with t ht htp htA
  rw [← htA, ← htp, ht]

/-- The maps composed with a fixed one. -/
theorem TendstoWithDeriv.comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {pt : α → M}
    {A : α → X →L[ℝ] E} {c : M} {A₀ : X →L[ℝ] E} (h : TendstoWithDeriv I l pt A c A₀)
    (Λ : Y →L[ℝ] X) :
    TendstoWithDeriv I l pt (fun t => (A t).comp Λ) c (A₀.comp Λ) := by
  obtain ⟨h1, B, h2, h3⟩ := h
  refine ⟨h1, fun t => (B t).comp Λ,
    (((ContinuousLinearMap.compL ℝ Y X E).flip Λ).continuous.tendsto _).comp h2, ?_⟩
  filter_upwards [h3] with t ht
  rw [ht]
  rfl

/-- **The pull-backs of a form continuous at the limit tend to the pull-back there.** -/
theorem TendstoWithDeriv.tendsto_pullback {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {pt : α → M} {A : α → X →L[ℝ] E} {c : M}
    {A₀ : X →L[ℝ] E} (h : TendstoWithDeriv I l pt A c A₀)
    (hη : ContinuousWithinAt (Manifold.formInChartB I c η) (range I) (extChartAt I c c)) :
    Tendsto (fun t => (show E [⋀^Fin q]→L[ℝ] ℝ from η (pt t)).compContinuousLinearMap (A t)) l
      (𝓝 ((show E [⋀^Fin q]→L[ℝ] ℝ from η c).compContinuousLinearMap A₀)) := by
  obtain ⟨h1, B, h2, h3⟩ := h
  have hs : ∀ᶠ t in l, pt t ∈ (extChartAt I c).source :=
    h1.eventually (extChartAt_source_mem_nhds (I := I) c)
  have hx : Tendsto (fun t => extChartAt I c (pt t)) l (𝓝[range I] extChartAt I c c) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt c).tendsto.comp h1,
      hs.mono fun t ht => extChartAt_target_subset_range c ((extChartAt I c).map_source ht)⟩
  have hF : Tendsto (fun t => Manifold.formInChartB I c η (extChartAt I c (pt t))) l
      (𝓝 (show E [⋀^Fin q]→L[ℝ] ℝ from η c)) := by
    have h0 : Manifold.formInChartB I c η (extChartAt I c c) =
        (show E [⋀^Fin q]→L[ℝ] ℝ from η c) := by
      ext v
      rw [Manifold.formInChartB, extChartAt_to_inv]
      have hid : tangentCoordChange I c c c = ContinuousLinearMap.id ℝ E :=
        ContinuousLinearMap.ext fun _ => tangentCoordChange_self (mem_extChartAt_source c)
      rw [hid]
      rfl
    rw [← h0]
    exact hη.tendsto.comp hx
  refine (tendsto_compContinuousLinearMap hF h2).congr' ?_
  filter_upwards [h3, hs] with t ht hst
  rw [ht, Manifold.formInChartB, (extChartAt I c).left_inv hst]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- **A pair of moving points.** -/
theorem TendstoWithDeriv.prodMk {pt : α → M} {A : α → X →L[ℝ] E} {c : M} {A₀ : X →L[ℝ] E}
    {pt' : α → N} {A' : α → X →L[ℝ] E'} {c' : N} {A₀' : X →L[ℝ] E'}
    (h : TendstoWithDeriv I l pt A c A₀) (h' : TendstoWithDeriv J l pt' A' c' A₀') :
    TendstoWithDeriv (I.prod J) l (fun t => (pt t, pt' t)) (fun t => (A t).prod (A' t)) (c, c')
      (A₀.prod A₀') := by
  obtain ⟨h1, B, h2, h3⟩ := h
  obtain ⟨h1', B', h2', h3'⟩ := h'
  refine ⟨h1.prodMk_nhds h1', fun t => (B t).prod (B' t),
    ((ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := X) (F := E) (G := E')).continuous.tendsto
      (A₀, A₀')).comp (h2.prodMk_nhds h2'), ?_⟩
  filter_upwards [h3, h3', h1.eventually (extChartAt_source_mem_nhds (I := I) c),
    h1'.eventually (extChartAt_source_mem_nhds (I := J) c')] with t ht ht' hs hs'
  have hp : tangentCoordChange (I.prod J) (c, c') (pt t, pt' t) (pt t, pt' t) =
      (tangentCoordChange I c (pt t) (pt t)).prodMap
        (tangentCoordChange J c' (pt' t) (pt' t)) :=
    _root_.tangentCoordChange_prod ⟨hs, mem_extChartAt_source _⟩ ⟨hs', mem_extChartAt_source _⟩
  rw [ht, ht', hp]
  rfl

end Points

section Factors

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Homogeneous forms of one degree tend to a homogeneous form. -/
def TendstoFactor (l : Filter α) (f : α → HomForm V) (H : HomForm V) : Prop :=
  ∃ (q : ℕ) (a : α → V [⋀^Fin q]→L[ℝ] ℝ) (a₀ : V [⋀^Fin q]→L[ℝ] ℝ),
    Tendsto a l (𝓝 a₀) ∧ H = ⟨q, a₀⟩ ∧ ∀ᶠ t in l, f t = ⟨q, a t⟩

/-- A limit of forms as a limit of homogeneous forms. -/
theorem tendstoFactor_mk {q : ℕ} {a : α → V [⋀^Fin q]→L[ℝ] ℝ} {a₀ : V [⋀^Fin q]→L[ℝ] ℝ}
    (h : Tendsto a l (𝓝 a₀)) : TendstoFactor l (fun t => (⟨q, a t⟩ : HomForm V)) ⟨q, a₀⟩ :=
  ⟨q, a, a₀, h, rfl, .of_forall fun _ => rfl⟩

/-- The property depends on the eventual values alone. -/
theorem TendstoFactor.congr {f f' : α → HomForm V} {H : HomForm V} (h : TendstoFactor l f H)
    (hf : f =ᶠ[l] f') : TendstoFactor l f' H := by
  obtain ⟨q, a, a₀, h1, h2, h3⟩ := h
  exact ⟨q, a, a₀, h1, h2, (hf.symm.trans h3)⟩

/-- **The products of homogeneous forms tend to the product.** -/
theorem tendsto_wedgeValue_map {J : Type*} (L : List J) {f : α → J → HomForm V}
    {H : J → HomForm V} (h : ∀ j ∈ L, TendstoFactor l (fun t => f t j) (H j)) {N : ℕ}
    (w : Fin N → V) :
    Tendsto (fun t => wedgeValue (L.map (f t)) w) l (𝓝 (wedgeValue (L.map H) w)) := by
  choose q a a₀ ha hH hf using h
  let K : Type _ := {j // j ∈ L}
  have hw : Continuous fun b : (j : K) → V [⋀^Fin (q j j.2)]→L[ℝ] ℝ =>
      wedgeValue (L.attach.map fun j : K => (⟨q j j.2, b j⟩ : HomForm V)) w :=
    continuousOn_univ.1 (continuousOn_wedgeValue L.attach (fun j : K => q j j.2) (fun b => b)
      (fun j _ => (continuous_apply j).continuousOn) (fun _ => w) continuousOn_const)
  have hH' : L.map H = L.attach.map fun j : K => (⟨q j j.2, a₀ j j.2⟩ : HomForm V) := by
    conv_lhs => rw [← List.attach_map_subtype_val L, List.map_map]
    exact List.map_congr_left fun j _ => hH j j.2
  rw [hH']
  refine ((hw.tendsto fun j : K => a₀ j j.2).comp (tendsto_pi_nhds.2 fun j : K =>
    ha j j.2)).congr' ?_
  have : Finite K := L.finite_toSet.to_subtype
  filter_upwards [eventually_all.2 fun j : K => hf j j.2] with t ht
  simp only [Function.comp_apply]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
  exact List.map_congr_left fun j _ => (ht j).symm

end Factors

end BVBFV
