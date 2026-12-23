/-
Births of critical points in families of functions on manifolds with boundary.
-/
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.FamilyChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath

/-!
# Births at interior points

`Canon.IsBirthPoint` speaks of families on manifolds without boundary with Euclidean charts.
Here a family `F : ℝ → M → ℝ` lives on a manifold with any model, and a birth is read in a
preferred chart at an interior point of its target.

## Main definitions

* `BordismPresentation.IsBirthPointOn I F t z`: the family `F` has a birth or death at the time
  `t` and the interior point `z`.

## Main results

* `BordismPresentation.exists_isDegenerateJet_iff_degenerate`: degenerate critical points in a
  chart.
* `BordismPresentation.isOpen_setOf_interior_imp_nondegenerate`: no degenerate critical point is an
  open condition on parameter and interior point.
* `BordismPresentation.IsBirthPointOn.eventually_eq`: births are isolated.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon.BirthJet

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F G : ℝ → M → ℝ} {t : ℝ} {z : M}

variable (I) in
/-- In the preferred chart at some point, at an interior point of its target, the family `F` has a
degenerate point at `(t, z)` that is not bad. -/
def IsBirthPointOn (F : ℝ → M → ℝ) (t : ℝ) (z : M) : Prop :=
  ∃ x₀ : M, z ∈ (extChartAt I x₀).source ∧
    extChartAt I x₀ z ∈ interior (extChartAt I x₀).target ∧
    IsBirthJet (fun q : ℝ × E => F q.1 ((extChartAt I x₀).symm q.2)) (t, extChartAt I x₀ z)

/-- In a chart the degenerate critical points are the degenerate points of the family. -/
theorem exists_isDegenerateJet_iff_degenerate
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) (x₀ : M) (t : ℝ)
    {y : E} (hy : y ∈ interior (extChartAt I x₀).target) :
    (∃ v, IsDegenerateJet (fun q : ℝ × E => F q.1 ((extChartAt I x₀).symm q.2)) (t, y) v) ↔
      Manifold.IsCriticalPoint I (F t) ((extChartAt I x₀).symm y) ∧
        ¬Manifold.IsNondegenerateCriticalPointB I (F t) ((extChartAt I x₀).symm y) := by
  set g := fun q : ℝ × E => F q.1 ((extChartAt I x₀).symm q.2)
  have hg := contDiffOn_family_chart hF x₀
  have hU : IsOpen ((univ : Set ℝ) ×ˢ interior (extChartAt I x₀).target) :=
    isOpen_univ.prod isOpen_interior
  have hz : (t, y) ∈ (univ : Set ℝ) ×ˢ interior (extChartAt I x₀).target := ⟨trivial, hy⟩
  rw [Manifold.isCriticalPoint_and_not_isNondegenerateCriticalPoint_iff (contMDiff_member hF t)
    x₀ hy, show F t ∘ (extChartAt I x₀).symm = fun w => g (t, w) from rfl,
    ← spaceD_eq_fderiv_slice (differentiableAt_of_mem hU hg hz)]
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨h1, v, hv, fun w => ?_⟩
    rw [← spaceD_dir_eq_fderiv_slice hU hg hz, spaceD_dir_comm hU hg hz, h2, zero_apply]
  · rintro ⟨h1, v, hv, h2⟩
    refine ⟨v, hv, h1, ContinuousLinearMap.ext fun w => ?_⟩
    rw [spaceD_dir_comm hU hg hz, spaceD_dir_eq_fderiv_slice hU hg hz, h2 w, zero_apply]

/-- In a smooth family the pairs of a parameter and an interior point at which there is no
degenerate critical point form an open set. -/
theorem isOpen_setOf_interior_imp_nondegenerate {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) :
    IsOpen {q : P × M | I.IsInteriorPoint q.2 ∧ (Manifold.IsCriticalPoint I (K q.1) q.2 →
      Manifold.IsNondegenerateCriticalPointB I (K q.1) q.2)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, x⟩ ⟨hx, hax⟩
  set φ := extChartAt I x
  set U := interior φ.target
  have hxU : φ x ∈ U := ModelWithCorners.isInteriorPoint_iff.1 hx
  set g : P × E → ℝ := fun q => K q.1 (φ.symm q.2)
  have key : ∀ b, ∀ y ∈ U, (Manifold.IsCriticalPoint I (K b) (φ.symm y) →
      Manifold.IsNondegenerateCriticalPointB I (K b) (φ.symm y)) ↔
      (fderiv ℝ (fun w => g (b, w)) y ≠ 0 ∨ fderiv ℝ (fderiv ℝ fun w => g (b, w)) y ∉
        {A : E →L[ℝ] E →L[ℝ] ℝ | ∃ u : E, u ≠ 0 ∧ A u = 0}) := by
    intro b y hy
    have hb := contMDiff_member hK b
    rw [Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hb x hy,
      Manifold.isCriticalPoint_extChartAt_symm_iff hb x hy,
      show K b ∘ φ.symm = fun w => g (b, w) from rfl]
    refine ⟨fun h => (em' _).imp id fun h0 => ?_, fun h h0 => ⟨h0, fun u hu => ?_⟩⟩
    · rintro ⟨u, hu, hu0⟩
      obtain ⟨v, hv⟩ := (h h0).2 u hu
      exact hv (DFunLike.congr_fun hu0 v)
    · by_contra! hv
      exact h.resolve_left (not_not_intro h0) ⟨u, hu, ContinuousLinearMap.ext hv⟩
  have hO : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod isOpen_interior
  obtain ⟨h1, h2⟩ := Manifold.continuousOn_fderiv_snd isOpen_interior
    ((contDiffOn_family_chart hK x).of_le (WithTop.coe_le_coe.2 le_top))
  have hev : ∀ᶠ q in 𝓝 (a, φ x), fderiv ℝ (fun w => g (q.1, w)) q.2 ≠ 0 ∨
      fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2 ∉
        {A : E →L[ℝ] E →L[ℝ] ℝ | ∃ u : E, u ≠ 0 ∧ A u = 0} := by
    have hax' := (key a (φ x) hxU).1 (by rwa [extChartAt_to_inv])
    rcases hax' with h | h
    · exact ((h1.continuousAt (hO.mem_nhds ⟨trivial, hxU⟩)).eventually_ne h).mono
        fun q hq => .inl hq
    · have hc : ContinuousAt (fun q : P × E => fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2)
          (a, φ x) := h2.continuousAt (hO.mem_nhds ⟨trivial, hxU⟩)
      exact (hc.eventually
        (MorsePerturbation.isClosed_setOf_exists_ne_zero_apply_eq_zero.isOpen_compl.mem_nhds
          h)).mono fun q hq => .inr hq
  have hmap : Tendsto (fun q : P × M => (q.1, φ q.2)) (𝓝 (a, x)) (𝓝 (a, φ x)) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (x := (a, x)) (continuousAt_extChartAt x) continuousAt_snd)
  filter_upwards [hmap.eventually (hev.and (hO.eventually_mem ⟨trivial, hxU⟩)),
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) x)] with q hq hqs
  have e : φ.symm (φ q.2) = q.2 := φ.left_inv hqs
  refine ⟨?_, e ▸ (key q.1 _ hq.2.2).2 hq.1⟩
  rw [← e]
  exact ((Manifold.isLocalDiffeomorphAt_extChartAt_symm x hq.2.2).isInteriorPoint_iff
    (by simp)).1 BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Families that agree near a birth have the same birth. -/
theorem IsBirthPointOn.congr (h : IsBirthPointOn I F t z)
    (e : (fun q : ℝ × M => F q.1 q.2) =ᶠ[𝓝 (t, z)] fun q => G q.1 q.2) :
    IsBirthPointOn I G t z := by
  obtain ⟨x₀, hz, hzi, hb⟩ := h
  refine ⟨x₀, hz, hzi, isBirthJet_congr ?_ hb⟩
  have hsym : Tendsto (fun w : ℝ × E => (w.1, (extChartAt I x₀).symm w.2))
      (𝓝 (t, extChartAt I x₀ z)) (𝓝 (t, z)) := by
    have hc : ContinuousAt (extChartAt I x₀).symm (extChartAt I x₀ z) :=
      (continuousAt_extChartAt_symm'' ((extChartAt I x₀).map_source hz))
    have := continuousAt_fst.prodMk (hc.comp (x := (t, extChartAt I x₀ z)) (f := Prod.snd)
      continuousAt_snd)
    simpa only [ContinuousAt, comp_apply, (extChartAt I x₀).left_inv hz] using this
  exact hsym.eventually e

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Births move with translations of time. -/
theorem IsBirthPointOn.comp_add (a : ℝ) (h : IsBirthPointOn I F (t + a) z) :
    IsBirthPointOn I (fun s => F (s + a)) t z := by
  obtain ⟨x₀, hz, hzi, hb⟩ := h
  exact ⟨x₀, hz, hzi, IsBirthJet.comp_add
    (G := fun q : ℝ × E => F q.1 ((extChartAt I x₀).symm q.2)) a hb⟩

/-- Near a birth there is no other degenerate critical point. -/
theorem IsBirthPointOn.eventually_eq
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (h : IsBirthPointOn I F t z) :
    ∀ᶠ q in 𝓝 (t, z), Manifold.IsCriticalPoint I (F q.1) q.2 →
      ¬Manifold.IsNondegenerateCriticalPointB I (F q.1) q.2 → q = (t, z) := by
  obtain ⟨x₀, hz, hzi, hb⟩ := h
  set φ := extChartAt I x₀
  have hO : IsOpen ((univ : Set ℝ) ×ˢ interior φ.target) := isOpen_univ.prod isOpen_interior
  have hev := hb.eventually_eq hO (contDiffOn_family_chart hF x₀) ⟨trivial, hzi⟩
  have hmap : Tendsto (fun r : ℝ × M => (r.1, φ r.2)) (𝓝 (t, z)) (𝓝 (t, φ z)) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (x := (t, z)) (continuousAt_extChartAt' hz) continuousAt_snd)
  filter_upwards [hmap.eventually (hev.and (hO.eventually_mem ⟨trivial, hzi⟩)),
    continuousAt_snd.eventually ((isOpen_extChartAt_source x₀).mem_nhds hz)] with r hr hrs hc hn
  have e : φ.symm (φ r.2) = r.2 := φ.left_inv hrs
  obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff_degenerate hF x₀ r.1 hr.2.2).2
    (e.symm ▸ ⟨hc, hn⟩)
  have h := hr.1 v hv
  exact Prod.ext (congrArg Prod.fst h :) (φ.injOn hrs hz (congrArg Prod.snd h :))

end BordismPresentation
