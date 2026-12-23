import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.EmptyEnd
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

noncomputable section
open Set Topology
open Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" m:max =>
  ModelWithCorners.prod (𝓡 m) (𝓡∂ 1)
local notation "ℍ" m:max =>
  ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace Cylinder

variable {n}

/-- The coordinate of a point of the half-line, as a real number. -/
def tc (q : EuclideanHalfSpace 1) : ℝ :=
  q.val 0

theorem tc_nonneg (q : EuclideanHalfSpace 1) : 0 ≤ tc q := q.property

theorem tc_hp (s : ℝ) : tc (hp s) = |s| := by
  simp [hp, tc]

theorem hp_tc (q : EuclideanHalfSpace 1) :
    hp (tc q) = q := by
  have habs := abs_of_nonneg q.2
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  simp [hp, tc, habs]

theorem continuous_tc :
    Continuous tc := by
  have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    PiLp.continuous_apply 2 _ 0
  exact hcoord.comp continuous_subtype_val

theorem continuous_hp :
    Continuous hp := by
  have habs : Continuous fun r : ℝ => |r| := continuous_abs
  unfold hp
  exact ((PiLp.continuous_toLp 2 _).comp
    ((continuous_single (0 : Fin 1)).comp habs)).subtype_mk _

/-- The conditions on a reparametrisation `ρ` of the collar coordinate: it is smooth and
increasing with positive derivative, it is translation by `1` near the boundary, and it is the
identity from `3` on. -/
structure Shift (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  mono : StrictMono ρ
  deriv_pos : ∀ s, 0 < deriv ρ s
  near : ∃ δ > 0, ∀ s < δ, ρ s = s + 1
  far : ∀ s, 3 ≤ s → ρ s = s

namespace Shift

variable {ρ : ℝ → ℝ} (hρ : Shift ρ)
include hρ

theorem continuous : Continuous ρ :=
  hρ.smooth.continuous

theorem zero : ρ 0 = 1 := by
  rcases hρ.near with ⟨δ, hδ, htrans⟩
  rw [htrans 0 hδ, zero_add]

theorem one_le {s : ℝ} (hs : 0 ≤ s) : 1 ≤ ρ s := by
  have hle := hρ.mono.monotone hs
  rwa [hρ.zero] at hle

theorem exists_eq {r : ℝ} (hr : 1 ≤ r) :
    ∃ s, 0 ≤ s ∧ ρ s = r := by
  have hfix : ρ (r + 3) = r + 3 := hρ.far _ (by linarith)
  have hend : (0 : ℝ) ≤ r + 3 := by linarith
  have hmem : r ∈ Icc (ρ 0) (ρ (r + 3)) := by
    rw [hρ.zero, hfix]
    exact ⟨hr, by linarith⟩
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hend hρ.continuous.continuousOn hmem
  exact ⟨s, hs.1, hsr⟩

end Shift

section J₂

variable {S : ClosedOrientedManifold.{u} n}
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (ℍ n) X]
variable (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
variable (ρ : ℝ → ℝ)

/-- The map `id × ρ` of the model collar, which moves only the half-line factor. -/
def Φ (z : S × EuclideanHalfSpace 1) :
    S × EuclideanHalfSpace 1 :=
  (z.1, hp (ρ (tc z.2)))

open Classical in
/-- The self-map of `X` which is `id × ρ` read through the collar `κ`, and which fixes every point
outside the collar. -/
def j₂ (a : X) : X :=
  if a ∈ κ.target then κ (Φ ρ (κ.symm a)) else a

/-- The points of the collar with coordinate at most `3`, that is `κ (S × [0, 3])`. -/
def K : Set X :=
  κ '' {z | tc z.2 ≤ 3}

theorem Φ_far {z : S × EuclideanHalfSpace 1} (hρ : Shift ρ) (hz : 3 ≤ tc z.2) :
    Φ ρ z = z := by
  refine Prod.ext rfl ?_
  change hp (ρ (tc z.2)) = z.2
  rw [hρ.far _ hz, hp_tc]

theorem isCompact_le :
    IsCompact {z : S × EuclideanHalfSpace 1 | tc z.2 ≤ 3} := by
  have hcts : Continuous fun q : S × ℝ => (q.1, hp q.2) :=
    continuous_fst.prodMk <| continuous_hp.comp continuous_snd
  have himg : IsCompact
      ((fun q : S × ℝ => (q.1, hp q.2)) '' ((univ : Set S) ×ˢ Icc (0 : ℝ) 3)) :=
    (isCompact_univ.prod isCompact_Icc).image hcts
  have hclosed : IsClosed {z : S × EuclideanHalfSpace 1 | tc z.2 ≤ 3} :=
    isClosed_le (continuous_tc.comp continuous_snd) continuous_const
  refine himg.of_isClosed_subset hclosed ?_
  rintro ⟨s, q⟩ hq
  exact ⟨(s, tc q), ⟨trivial, tc_nonneg q, hq⟩, by simp [hp_tc]⟩

theorem Φ_injective (hρ : Shift ρ) :
    Function.Injective (Φ ρ : S × EuclideanHalfSpace 1 → _) := by
  have hcoord : ∀ q : EuclideanHalfSpace 1, tc (hp (ρ (tc q))) = ρ (tc q) := fun q => by
    rw [tc_hp, abs_of_nonneg (zero_le_one.trans (hρ.one_le (tc_nonneg q)))]
  rintro ⟨s, q⟩ ⟨s', q'⟩ heq
  have hfst : s = s' := congrArg Prod.fst heq
  have hsnd : hp (ρ (tc q)) = hp (ρ (tc q')) := congrArg Prod.snd heq
  have hval : ρ (tc q) = ρ (tc q') := by
    rw [← hcoord q, hsnd, hcoord q']
  have htc : tc q = tc q' := hρ.mono.injective hval
  have hqq : q = q' := by
    rw [← hp_tc q, htc, hp_tc]
  exact Prod.ext hfst hqq

theorem tc_zero :
    tc (0 : EuclideanHalfSpace 1) = 0 :=
  rfl

variable (hκ : κ.source = univ)
include hκ

theorem symm_apply_apply (z : S × EuclideanHalfSpace 1) :
    κ.symm (κ z) = z :=
  κ.left_inv (by simp [hκ])

omit hκ in
theorem apply_symm_apply {a : X} (ha : a ∈ κ.target) :
    κ (κ.symm a) = a :=
  κ.right_inv ha

theorem isClosed_K [T2Space X] : IsClosed (K κ) := by
  have hcont : ContinuousOn κ {z : S × EuclideanHalfSpace 1 | tc z.2 ≤ 3} :=
    κ.toOpenPartialHomeomorph.continuousOn.mono (by simp [hκ])
  exact (isCompact_le.image_of_continuousOn hcont).isClosed

theorem K_subset :
    K κ ⊆ κ.target := by
  rintro _ ⟨w, -, rfl⟩
  exact κ.map_source (by simp [hκ])

theorem j₂_of_not_mem (hρ : Shift ρ) {a : X} (ha : a ∉ K κ) :
    j₂ κ ρ a = a := by
  by_cases hat : a ∈ κ.target
  · have hback : κ (κ.symm a) = a := apply_symm_apply κ hat
    have hfar : 3 < tc (κ.symm a).2 := not_le.1 fun hle => ha ⟨κ.symm a, hle, hback⟩
    rw [j₂, if_pos hat, Φ_far ρ hρ hfar.le, hback]
  · rw [j₂, if_neg hat]

theorem j₂_apply (z : S × EuclideanHalfSpace 1) :
    j₂ κ ρ (κ z) = κ (Φ ρ z) := by
  have hmem : κ z ∈ κ.target := κ.map_source (by simp [hκ])
  rw [j₂, if_pos hmem, symm_apply_apply κ hκ]

theorem continuous_j₂ [T2Space X] (hρ : Shift ρ) :
    Continuous (j₂ κ ρ) := by
  have hline : Continuous fun z : S × EuclideanHalfSpace 1 => ρ (tc z.2) :=
    hρ.continuous.comp (continuous_tc.comp continuous_snd)
  have hmodel : Continuous (Φ ρ : S × EuclideanHalfSpace 1 → _) :=
    continuous_fst.prodMk (continuous_hp.comp hline)
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : a ∈ κ.target
  · -- on the open collar the map is a composite of continuous maps
    have hnhds := κ.open_target.mem_nhds ha
    have hon : ContinuousOn (fun w => κ (Φ ρ (κ.symm w))) κ.target := by
      refine κ.toOpenPartialHomeomorph.continuousOn.comp ?_
        (fun _ _ => by simp [hκ])
      exact hmodel.comp_continuousOn κ.toOpenPartialHomeomorph.continuousOn_symm
    refine (hon.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with w hw
    simp [j₂, hw]
  · -- away from the closed set `K κ` the map is the identity
    have haK : a ∉ K κ := fun hmem => ha (K_subset κ hκ hmem)
    have hopen := (isClosed_K κ hκ).isOpen_compl.mem_nhds haK
    refine continuousAt_id.congr ?_
    filter_upwards [hopen] with w hw
    exact Eq.symm (j₂_of_not_mem κ ρ hκ hρ hw)

theorem c_injective : Function.Injective κ := by
  intro z z' heq
  rw [← symm_apply_apply κ hκ z, heq, symm_apply_apply κ hκ]

theorem j₂_injective (hρ : Shift ρ) :
    Function.Injective (j₂ κ ρ) := by
  have hin : ∀ w ∈ κ.target, j₂ κ ρ w ∈ κ.target := fun w hw => by
    rw [j₂, if_pos hw]
    exact κ.map_source (by simp [hκ])
  have hout : ∀ w, w ∉ κ.target → j₂ κ ρ w = w := fun w hw => by
    rw [j₂, if_neg hw]
  intro a b hab
  by_cases ha : a ∈ κ.target
  · by_cases hb : b ∈ κ.target
    · have himg : κ (Φ ρ (κ.symm a)) = κ (Φ ρ (κ.symm b)) := by
        rw [← j₂_apply κ ρ hκ (κ.symm a), ← j₂_apply κ ρ hκ (κ.symm b),
          apply_symm_apply κ ha, apply_symm_apply κ hb, hab]
      have hpre : κ.symm a = κ.symm b := Φ_injective ρ hρ (c_injective κ hκ himg)
      rw [← apply_symm_apply κ ha, hpre, apply_symm_apply κ hb]
    · rw [hout b hb] at hab
      refine absurd ?_ hb
      rw [← hab]
      exact hin a ha
  · by_cases hb : b ∈ κ.target
    · rw [hout a ha] at hab
      refine absurd ?_ ha
      rw [hab]
      exact hin b hb
    · rwa [hout a ha, hout b hb] at hab

theorem range_j₂ (hρ : Shift ρ) :
    range (j₂ κ ρ) = (κ '' {z | tc z.2 < 1})ᶜ := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩ ⟨z, hz, hzw⟩
    by_cases hw : w ∈ κ.target
    · rw [← apply_symm_apply κ hw, j₂_apply κ ρ hκ] at hzw
      have hzeq : z = Φ ρ (κ.symm w) := c_injective κ hκ hzw
      have hlt : tc z.2 < 1 := hz
      rw [hzeq] at hlt
      change tc (hp (ρ (tc (κ.symm w).2))) < 1 at hlt
      rw [tc_hp] at hlt
      have hge := hρ.one_le (tc_nonneg (κ.symm w).2)
      exact absurd (hge.trans (le_abs_self _)) (not_le.2 hlt)
    · rw [j₂, if_neg hw] at hzw
      refine hw ?_
      rw [← hzw]
      exact κ.map_source (by simp [hκ])
  · intro ha
    by_cases hat : a ∈ κ.target
    · have hge : 1 ≤ tc (κ.symm a).2 :=
        not_lt.1 fun hlt => ha ⟨κ.symm a, hlt, apply_symm_apply κ hat⟩
      obtain ⟨s, hs, hsa⟩ := hρ.exists_eq hge
      have hpre : Φ ρ ((κ.symm a).1, hp s) = κ.symm a := by
        refine Prod.ext rfl ?_
        change hp (ρ (tc (hp s))) = (κ.symm a).2
        rw [tc_hp, abs_of_nonneg hs, hsa, hp_tc]
      refine ⟨κ ((κ.symm a).1, hp s), ?_⟩
      rw [j₂_apply κ ρ hκ, hpre, apply_symm_apply κ hat]
    · exact ⟨a, by rw [j₂, if_neg hat]⟩

theorem j₂_zero (hρ : Shift ρ) (s : S) :
    j₂ κ ρ (κ (s, 0)) = κ (s, hp 1) := by
  simp only [j₂_apply κ ρ hκ, Φ, tc_zero, hρ.zero]

end J₂

end Cylinder

namespace Cylinder

/-- A smooth cut-off function, equal to `1` up to `2` and to `0` from `3` on. -/
def gc (s : ℝ) : ℝ :=
  Real.smoothTransition (3 - s)

theorem contDiff_gc :
    ContDiff ℝ ∞ gc := by
  have haff : ContDiff ℝ ∞ fun s : ℝ => 3 - s :=
    contDiff_const.sub contDiff_id
  exact Real.smoothTransition.contDiff.comp haff

theorem gc_of_le {s : ℝ} (hs : s ≤ 2) : gc s = 1 := by
  have h1 : 1 ≤ 3 - s := by linarith
  exact Real.smoothTransition.one_of_one_le h1

theorem gc_of_ge {s : ℝ} (hs : 3 ≤ s) : gc s = 0 := by
  have h0 : 3 - s ≤ 0 := by linarith
  exact Real.smoothTransition.zero_of_nonpos h0

theorem exists_bound_deriv_gc :
    ∃ B, ∀ s, |deriv gc s| ≤ B := by
  have hcont : Continuous (deriv gc) := contDiff_gc.continuous_deriv (by simp)
  have hcpt : IsCompact (Icc (2 : ℝ) 3) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 2 ⟨le_rfl, by norm_num⟩)
  -- where `gc` is locally constant its derivative vanishes
  have hflat : ∀ s a : ℝ, (gc =ᶠ[𝓝 s] fun _ => a) → |deriv gc s| ≤ B := by
    intro s a he
    simpa [he.deriv_eq] using hB0
  refine ⟨B, fun s => ?_⟩
  rcases lt_or_ge s 2 with h2 | h2
  · refine hflat s 1 ?_
    filter_upwards [Iio_mem_nhds h2] with r hr using gc_of_le hr.le
  · rcases le_or_gt s 3 with h3 | h3
    · exact hB s ⟨h2, h3⟩
    · refine hflat s 0 ?_
      filter_upwards [Ioi_mem_nhds h3] with r hr using gc_of_ge hr.le

/-- The map moving `s` by the small amount `gc s / m`; a shift is obtained by iterating it. -/
def step (m : ℕ) (s : ℝ) : ℝ :=
  s + gc s / m

theorem exists_shift :
    ∃ ρ, Shift ρ := by
  obtain ⟨B, hB⟩ := exists_bound_deriv_gc
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hm0 : (0 : ℝ) < m := ((abs_nonneg _).trans (hB 0)).trans_lt hm
  have hone : (m : ℝ) / m = 1 := div_self hm0.ne'
  have hder : ∀ s, HasDerivAt (step m) (1 + deriv gc s / m) s := by
    intro s
    have hgc : HasDerivAt gc (deriv gc s) s :=
      ((contDiff_gc.differentiable (by simp)) s).hasDerivAt
    exact (hasDerivAt_id s).add (hgc.div_const _)
  have hpos : ∀ s, 0 < 1 + deriv gc s / m := by
    intro s
    have hsmall : |deriv gc s / m| < 1 := by
      rw [abs_div, abs_of_pos hm0, div_lt_one hm0]
      exact (hB s).trans_lt hm
    linarith [(abs_lt.1 hsmall).1]
  have hstep : ContDiff ℝ ∞ (step m) := contDiff_id.add (contDiff_gc.div_const _)
  have hmono : StrictMono (step m) := strictMono_of_deriv_pos fun s => by
    rw [(hder s).deriv]
    exact hpos s
  have hsmooth : ∀ j : ℕ, ContDiff ℝ ∞ (step m)^[j] := by
    intro j
    induction j with
    | zero => exact contDiff_id
    | succ j ih =>
      rw [Function.iterate_succ]
      exact ih.comp hstep
  have hderiv : ∀ j : ℕ, ∀ s : ℝ, ∃ e : ℝ, 0 < e ∧ HasDerivAt (step m)^[j] e s := by
    intro j
    induction j with
    | zero => exact fun s => ⟨1, one_pos, hasDerivAt_id s⟩
    | succ j ih =>
      intro s
      obtain ⟨e, he0, hej⟩ := ih (step m s)
      rw [Function.iterate_succ]
      refine ⟨e * (1 + deriv gc s / m), mul_pos he0 (hpos s), ?_⟩
      exact hej.comp s (hder s)
  -- as long as the orbit stays below `2`, each step is translation by `1 / m`
  have hnear : ∀ j : ℕ, ∀ s : ℝ, s + j / m ≤ 2 →
      (step m)^[j] s = s + j / m := by
    intro j
    induction j with
    | zero => intro s _; simp
    | succ j ih =>
      intro s hs
      have hj : s + j / m ≤ 2 := by
        refine le_trans ?_ hs
        gcongr
        simp
      rw [Function.iterate_succ_apply', ih s hj, step, gc_of_le hj]
      push_cast
      ring
  refine ⟨(step m)^[m], hsmooth m, hmono.iterate m, fun s => ?_,
    ⟨1, one_pos, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨e, he0, hem⟩ := hderiv m s
    rw [hem.deriv]
    exact he0
  · have hmove := hnear m s (by rw [hone]; linarith)
    rwa [hone] at hmove
  · have hfix : step m s = s := by simp [step, gc_of_ge hs]
    exact Function.iterate_fixed hfix m

end Cylinder

namespace Cylinder

variable {n}

theorem j₂_inclOut {S₀ S₁ : ClosedOrientedManifold.{u} n} (V : Cobordism S₀ S₁)
    {κ₀ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S₀ × EuclideanHalfSpace 1) V.W ∞}
    {κ₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S₁ × EuclideanHalfSpace 1) V.W ∞}
    (hκ₁ : IsCollar n V.inclOut κ₁) (hdisj : Disjoint κ₀.target κ₁.target)
    (ρ : ℝ → ℝ) (s : S₁) :
    j₂ κ₀ ρ (V.inclOut s) = V.inclOut s := by
  have hmem : V.inclOut s ∈ κ₁.target := hκ₁.2 s ▸ κ₁.map_source (by simp [hκ₁.1])
  have hnot : V.inclOut s ∉ κ₀.target := hdisj.notMem_of_mem_right hmem
  simp [j₂, hnot]

theorem contMDiff_tc :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ tc := by
  have hfactor : tc = (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ∘ (𝓡∂ 1) := rfl
  rw [hfactor]
  exact (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff

theorem contMDiffAt_hp {s : ℝ} (hs : 0 < s) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ hp s := by
  -- for positive parameters `hp` is linear in the ambient Euclidean space
  have hlin : (𝓡∂ 1) ∘ hp =ᶠ[𝓝 s] fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr0 : (0 : ℝ) < r := hr
    ext i
    fin_cases i
    simp [hp, abs_of_pos hr0]
  have hsmooth : ContDiff ℝ ∞
      fun r : ℝ => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  refine contMDiffAt_iff_target.2 ⟨continuous_hp.continuousAt, ?_⟩
  rw [extChartAt_self_eq]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hlin
  exact hsmooth.contMDiff.contMDiffAt

theorem contMDiff_Φ {S : ClosedOrientedManifold.{u} n} {ρ : ℝ → ℝ}
    (hρ : Shift ρ) :
    ContMDiff (𝓑 n) (𝓑 n) ∞
      (Φ ρ : S × EuclideanHalfSpace 1 → _) := by
  have hρtc : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (ρ ∘ tc) := hρ.smooth.contMDiff.comp contMDiff_tc
  intro z
  have hpos : 0 < ρ (tc z.2) := zero_lt_one.trans_le (hρ.one_le (tc_nonneg z.2))
  have hfst : ContMDiffAt (𝓑 n) (𝓡 n) ∞ Prod.fst z := contMDiffAt_fst
  have hsnd : ContMDiffAt (𝓑 n) (𝓡∂ 1) ∞ Prod.snd z := contMDiffAt_snd
  show ContMDiffAt (𝓑 n) (𝓑 n) ∞ (fun w : S × EuclideanHalfSpace 1 => (w.1, hp (ρ (tc w.2)))) z
  refine ContMDiffAt.prodMk hfst ?_
  exact ((contMDiffAt_hp hpos).comp z.2 (hρtc z.2)).comp z hsnd

end Cylinder

namespace Cylinder

variable {n}

theorem contMDiff_j₂ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [T2Space X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) {ρ : ℝ → ℝ} (hρ : Shift ρ) :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (j₂ κ ρ) := by
  intro a
  by_cases ha : a ∈ κ.target
  · have hnhds := κ.open_target.mem_nhds ha
    have hin : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (fun b => Φ ρ (κ.symm b)) κ.target :=
      ((contMDiff_Φ hρ).contMDiffOn (s := univ)).comp κ.symm.contMDiffOn (fun _ _ => trivial)
    have hloc : ContMDiffOn (𝓑 n) (𝓑 n) ∞ (fun b => κ (Φ ρ (κ.symm b))) κ.target := by
      refine κ.contMDiffOn.comp hin (fun _ _ => by simp [hκ])
    have hagree : j₂ κ ρ =ᶠ[𝓝 a] fun b => κ (Φ ρ (κ.symm b)) := by
      filter_upwards [hnhds] with b hb
      simp [j₂, hb]
    exact ((hloc a ha).contMDiffAt hnhds).congr_of_eventuallyEq hagree
  · have haK : a ∉ K κ := fun hmem => ha (K_subset κ hκ hmem)
    have hagree : j₂ κ ρ =ᶠ[𝓝 a] id := by
      filter_upwards [(isClosed_K κ hκ).isOpen_compl.mem_nhds haK] with b hb
      exact j₂_of_not_mem κ ρ hκ hρ hb
    exact contMDiffAt_id.congr_of_eventuallyEq hagree

end Cylinder

namespace Cylinder

variable {n}

theorem injective_mfderiv_pd {A B : Type u}
    [TopologicalSpace A] [ChartedSpace (ℍ n) A] [IsManifold (𝓑 n) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ℍ n) B] [IsManifold (𝓑 n) ∞ B]
    (f : PartialDiffeomorph (𝓑 n) (𝓑 n) A B ∞) {a : A} (ha : a ∈ f.source) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) f a) := by
  have hf : MDifferentiableAt (𝓑 n) (𝓑 n) f a :=
    f.mdifferentiableAt (by simp) ha
  have hg : MDifferentiableAt (𝓑 n) (𝓑 n) f.symm (f a) :=
    f.symm.mdifferentiableAt (by simp) (f.map_source ha)
  have hinv : (f.symm ∘ f) =ᶠ[𝓝 a] id := by
    filter_upwards [f.open_source.mem_nhds ha] with b hb
    exact f.left_inv hb
  have hid := hinv.mfderiv_eq (I := 𝓑 n) (I' := 𝓑 n)
  rw [mfderiv_comp a hg hf, mfderiv_id] at hid
  intro v v' hv
  have happ := congrArg (mfderiv (𝓑 n) (𝓑 n) f.symm (f a)) hv
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at happ
  exact happ

theorem injective_mfderiv_j₂ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X] [T2Space X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) {ρ : ℝ → ℝ} (hρ : Shift ρ)
    (hinj : ∀ w, Function.Injective
      (mfderiv (𝓑 n) (𝓑 n) (Φ ρ : S × EuclideanHalfSpace 1 → _) w))
    (a : X) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ κ ρ) a) := by
  by_cases ha : a ∈ κ.target
  · have has : a ∈ κ.symm.source := ha
    have hdΦ : MDifferentiable (𝓑 n) (𝓑 n) (Φ ρ : S × EuclideanHalfSpace 1 → _) :=
      (contMDiff_Φ hρ).mdifferentiable (by simp)
    have hds : MDifferentiableAt (𝓑 n) (𝓑 n) κ.symm a :=
      κ.symm.mdifferentiableAt (by simp) has
    have hagree : j₂ κ ρ =ᶠ[𝓝 a] κ ∘ Φ ρ ∘ κ.symm := by
      filter_upwards [κ.open_target.mem_nhds ha] with b hb
      simp [j₂, hb]
    rw [hagree.mfderiv_eq,
      mfderiv_comp a (κ.mdifferentiableAt (by simp) (by simp [hκ])) ((hdΦ _).comp a hds),
      mfderiv_comp a (hdΦ _) hds]
    refine (injective_mfderiv_pd κ (by simp [hκ])).comp ?_
    exact (hinj _).comp (injective_mfderiv_pd κ.symm has)
  · have haK : a ∉ K κ := fun hmem => ha (K_subset κ hκ hmem)
    have hagree : j₂ κ ρ =ᶠ[𝓝 a] id := by
      filter_upwards [(isClosed_K κ hκ).isOpen_compl.mem_nhds haK] with b hb
      exact j₂_of_not_mem κ ρ hκ hρ hb
    rw [hagree.mfderiv_eq, mfderiv_id]
    exact fun _ _ hv => hv

end Cylinder

namespace Cylinder

variable {n}

theorem injective_mfderiv_tc (q : EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) tc q) := by
  set ev : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hsrc : q ∈ (extChartAt (𝓡∂ 1) q).source := mem_extChartAt_source q
  have hfactor : tc = ev ∘ extChartAt (𝓡∂ 1) q := by
    rw [extChartAt_self_eq]
    rfl
  rw [hfactor, mfderiv_comp q ev.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source _ q)), mfderiv_eq_fderiv, ev.fderiv]
  intro v v' hv
  apply (isInvertible_mfderiv_extChartAt hsrc).injective
  apply PiLp.ext
  intro i
  fin_cases i
  exact hv

theorem tc_F {ρ : ℝ → ℝ} (hρ : Shift ρ) :
    tc ∘ (fun q => hp (ρ (tc q))) = ρ ∘ tc := by
  funext q
  have hnn : 0 ≤ ρ (tc q) := zero_le_one.trans (hρ.one_le (tc_nonneg q))
  exact (tc_hp _).trans (abs_of_nonneg hnn)

end Cylinder

namespace Cylinder

variable {n}

theorem contMDiff_F {ρ : ℝ → ℝ} (hρ : Shift ρ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun q => hp (ρ (tc q))) := by
  intro q
  have hpos : 0 < ρ (tc q) := zero_lt_one.trans_le (hρ.one_le (tc_nonneg q))
  exact (contMDiffAt_hp hpos).comp q ((hρ.smooth.contMDiff.comp contMDiff_tc) q)

theorem injective_mfderiv_F {ρ : ℝ → ℝ} (hρ : Shift ρ)
    (q : EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun r => hp (ρ (tc r))) q) := by
  have hmul : ∀ a : ℝ, fderiv ℝ ρ (tc q) a = a * deriv ρ (tc q) := fun a =>
    calc fderiv ℝ ρ (tc q) a = fderiv ℝ ρ (tc q) (a • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = a • fderiv ℝ ρ (tc q) 1 := by rw [map_smul]
      _ = a * deriv ρ (tc q) := by rw [deriv, smul_eq_mul]
  have hcancel : ∀ a b : ℝ, fderiv ℝ ρ (tc q) a = fderiv ℝ ρ (tc q) b → a = b := by
    intro a b hab
    rw [hmul, hmul] at hab
    exact mul_right_cancel₀ (hρ.deriv_pos (tc q)).ne' hab
  have hdtc : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) tc :=
    contMDiff_tc.mdifferentiable (by simp)
  have hdρ : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) ρ :=
    hρ.smooth.contMDiff.mdifferentiable (by simp)
  have hdF := (contMDiff_F hρ).mdifferentiable (by simp)
  have hchain : mfderiv (𝓡∂ 1) 𝓘(ℝ) (tc ∘ fun r => hp (ρ (tc r))) q =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (ρ ∘ tc) q := by
    rw [tc_F hρ]
  rw [mfderiv_comp q (hdtc _) (hdF q), mfderiv_comp q (hdρ _) (hdtc q),
    mfderiv_eq_fderiv] at hchain
  intro v v' hv
  apply injective_mfderiv_tc q
  have himg := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) tc _) hv
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hchain] at himg
  exact hcancel _ _ himg

end Cylinder

namespace Cylinder

variable {n}

theorem injective_mfderiv_Φ {S : ClosedOrientedManifold.{u} n}
    {ρ : ℝ → ℝ} (hρ : Shift ρ) (w : S × EuclideanHalfSpace 1) :
    Function.Injective
      (mfderiv (𝓑 n) (𝓑 n) (Φ ρ : S × EuclideanHalfSpace 1 → _) w) := by
  have hsm := contMDiff_F hρ
  have hsnd : MDifferentiableAt (𝓑 n) (𝓡∂ 1) (Prod.snd : S × EuclideanHalfSpace 1 → _) w :=
    mdifferentiableAt_snd
  have hcoord : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      ((fun r => hp (ρ (tc r))) ∘ (Prod.snd : S × EuclideanHalfSpace 1 → _)) w :=
    (hsm.mdifferentiableAt (by simp)).comp w hsnd
  have hsplit : mfderiv (𝓑 n) (𝓑 n) (Φ ρ : S × EuclideanHalfSpace 1 → _) w =
      (mfderiv (𝓑 n) (𝓡 n) Prod.fst w).prod
        (mfderiv (𝓑 n) (𝓡∂ 1)
          ((fun r => hp (ρ (tc r))) ∘ (Prod.snd : S × EuclideanHalfSpace 1 → _)) w) :=
    mfderiv_prodMk mdifferentiableAt_fst hcoord
  rw [hsplit, mfderiv_comp w (hsm.mdifferentiableAt (by simp)) hsnd, mfderiv_fst, mfderiv_snd]
  intro v v' hv
  obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
  exact Prod.ext hv₁ (injective_mfderiv_F hρ _ hv₂)

theorem injective_mfderiv_j₂' {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X] [T2Space X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) {ρ : ℝ → ℝ} (hρ : Shift ρ) (a : X) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j₂ κ ρ) a) :=
  injective_mfderiv_j₂ κ hκ hρ (fun w => injective_mfderiv_Φ hρ w) a

end Cylinder

namespace Cylinder

variable {n}

end Cylinder

namespace Cylinder

variable {n}

theorem collar_inter {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) :
    κ '' {z | tc z.2 ≤ 1} ∩ (κ '' {z | tc z.2 < 1})ᶜ = κ '' {z | tc z.2 = 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, hz, rfl⟩, hnot⟩
    have hge : 1 ≤ tc z.2 := not_lt.1 fun hlt => hnot ⟨z, hlt, rfl⟩
    exact ⟨z, le_antisymm hz hge, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.le, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    rw [c_injective κ hκ hwz] at hw
    exact absurd hz (ne_of_lt hw)

theorem collar_union {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞) :
    κ '' {z | tc z.2 ≤ 1} ∪ (κ '' {z | tc z.2 < 1})ᶜ = univ := by
  apply eq_univ_of_forall
  intro a
  rcases em (a ∈ κ '' {z | tc z.2 < 1}) with ⟨z, hz, rfl⟩ | ha
  · exact Or.inl ⟨z, show tc z.2 ≤ 1 from le_of_lt hz, rfl⟩
  · exact Or.inr ha

end Cylinder

namespace Cylinder

variable {n}

local instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

example (S : ClosedOrientedManifold.{u} n) :
    IsManifold (𝓑 n) ∞ (S × Icc (0 : ℝ) 1) :=
  inferInstance

/-- The cylinder `S × [0, 1]` mapped into `X` by the collar: the first of the two maps that
glue the unit on. -/
def j₁ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (z : S × Icc (0 : ℝ) 1) : X :=
  κ (z.1, hp z.2)

theorem j₁_injective {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) :
    Function.Injective (j₁ κ) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ hab
  obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.1 (c_injective κ hκ hab)
  have hst := congrArg tc hsnd
  simp only [tc_hp, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1] at hst
  exact Prod.ext hfst (Subtype.ext hst)

theorem continuous_j₁ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) :
    Continuous (j₁ κ) := by
  have hcts : Continuous κ := by
    rw [← continuousOn_univ, ← hκ]
    exact κ.toOpenPartialHomeomorph.continuousOn
  have hcoord : Continuous fun z : S × Icc (0 : ℝ) 1 => hp z.2 :=
    continuous_hp.comp (continuous_subtype_val.comp continuous_snd)
  exact hcts.comp (continuous_fst.prodMk hcoord)

theorem range_j₁ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞) :
    range (j₁ κ) = κ '' {z | tc z.2 ≤ 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, s⟩, rfl⟩
    exact ⟨(a, hp s), by simp [tc_hp, abs_of_nonneg s.2.1, s.2.2], rfl⟩
  · rintro _ ⟨⟨a, q⟩, hq, rfl⟩
    refine ⟨(a, ⟨tc q, tc_nonneg q, hq⟩), ?_⟩
    simp [j₁, hp_tc]

end Cylinder

namespace Cylinder

variable {n}

theorem hp_zero :
    hp 0 = 0 := by
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  simp [hp]
  rfl

theorem j₁_bot {S₀ S₁ : ClosedOrientedManifold.{u} n} (V : Cobordism S₀ S₁)
    {κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S₀ × EuclideanHalfSpace 1) V.W ∞}
    (hκ : IsCollar n V.inclIn κ) (s : S₀) :
    j₁ κ (s, ⊥) = V.inclIn s := by
  rw [j₁, ← hκ.2 s]
  simp [hp_zero]

theorem j₁_top_eq_j₂ {S₀ S₁ : ClosedOrientedManifold.{u} n} (V : Cobordism S₀ S₁)
    {κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S₀ × EuclideanHalfSpace 1) V.W ∞}
    (hκ : IsCollar n V.inclIn κ) {ρ : ℝ → ℝ} (hρ : Shift ρ) (s : S₀) :
    j₁ κ (s, ⊤) = j₂ κ ρ (V.inclIn s) := by
  rw [← hκ.2 s, j₂_zero κ ρ hκ.1 hρ s]
  rfl

end Cylinder

variable {n}

open Cylinder in
/-- A collar of the incoming end that misses the outgoing end, together with a shift, gives the
second gluing map of `U ∘ V`; this map fixes the outgoing end. -/
theorem cyl_exists_j₂ (hcollar : Collar1.{u} n) {S₀ S₁ : ClosedOrientedManifold.{u} n}
    [Nonempty S₀] (V : Cobordism S₀ S₁) :
    ∃ (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S₀ × EuclideanHalfSpace 1) V.W ∞) (ρ : ℝ → ℝ),
      IsCollar n V.inclIn κ ∧ Shift ρ ∧ j₂ κ ρ ∘ V.inclOut = V.inclOut := by
  obtain ⟨ρ, hρ⟩ := exists_shift
  have hcts : Continuous V.inclOut := V.isSmoothEmbedding_inclOut.isEmbedding.continuous
  have hout : IsClosed (range V.inclOut) := (isCompact_range hcts).isClosed
  obtain ⟨κ, hκ, havoid⟩ := (hcollar S₀ S₁ V _ hout.isOpen_compl).1 inferInstance
    (subset_compl_iff_disjoint_right.2 V.disjoint_range)
  refine ⟨κ, ρ, hκ, hρ, ?_⟩
  funext s
  have hs : V.inclOut s ∉ κ.target := fun hmem => havoid hmem ⟨s, rfl⟩
  simp [j₂, hs]

local instance cyl_fact :
    Fact ((0 : ℝ) < 1) where
  out := one_pos

theorem cyl_boundary (S : ClosedOrientedManifold.{u} n) :
    (𝓑 n).boundary (S × Icc (0 : ℝ) 1) =
      range (fun s : S => (s, (⊥ : Icc (0 : ℝ) 1))) ∪
        range (fun s : S => (s, (⊤ : Icc (0 : ℝ) 1))) := by
  rw [boundary_product]
  ext ⟨a, r⟩
  constructor
  · rintro ⟨-, hr | hr⟩
    · exact Or.inl ⟨a, Prod.ext rfl (show ⊥ = r from hr.symm)⟩
    · exact Or.inr ⟨a, Prod.ext rfl (show ⊤ = r from (show r = ⊤ from hr).symm)⟩
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd hb).symm⟩
    · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hb).symm⟩

theorem cyl_extend_bot :
    (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend
      (𝓡∂ 1) ⊥ = 0 := by
  have hlt : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 := zero_lt_one
  rw [Icc_chartedSpaceChartAt_of_le_top hlt]
  exact IccLeftChart_extend_bot

theorem cyl_extend_top :
    (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).extend
      (𝓡∂ 1) ⊤ = 0 := by
  have hge : (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) := le_rfl
  rw [Icc_chartedSpaceChartAt_of_top_le hge]
  exact IccRightChart_extend_top

theorem cyl_isSmoothEmbedding_end (S : ClosedOrientedManifold.{u} n)
    (r : Icc (0 : ℝ) 1)
    (hr : (chartAt (EuclideanHalfSpace 1) r).extend (𝓡∂ 1) r = 0) :
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (fun s : S => (s, r)) := by
  have hcts : Continuous fun s : S => (s, r) := continuous_id.prodMk continuous_const
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun s => ?_,
    isEmbedding_prodMkLeft r⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt hcts.continuousAt
    (ContinuousLinearEquiv.refl ℝ _)
    (chartAt _ s) (chartAt _ (s, r))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun v hv => ?_
  have hprod : chartAt (ℍ n) (s, r) =
      (chartAt (EuclideanSpace ℝ (Fin n)) s).prod (chartAt (EuclideanHalfSpace 1) r) := rfl
  rw [hprod, OpenPartialHomeomorph.extend_prod]
  simp only [ContinuousLinearEquiv.refl_apply, PartialEquiv.prod_coe, Function.comp_apply]
  rw [PartialEquiv.right_inv _ hv, hr]

/-- The inclusion of the unit interval into the half-line. -/
def cyl_hi (r : Icc (0 : ℝ) 1) :
    EuclideanHalfSpace 1 :=
  hp r

theorem cyl_contMDiff_hi :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cyl_hi := by
  have hsingle : ContDiff ℝ ∞ (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    simpa using contDiff_fun_id
  have hread : (𝓡∂ 1) ∘ cyl_hi =
      (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) ∘ Subtype.val := by
    ext q j
    fin_cases j
    simp [cyl_hi, hp, abs_of_nonneg q.2.1]
  have hcts : Continuous fun q : Icc (0 : ℝ) 1 => hp q :=
    Cylinder.continuous_hp.comp continuous_subtype_val
  intro r
  rw [contMDiffAt_iff_target]
  refine ⟨hcts.continuousAt, ?_⟩
  rw [extChartAt_self_eq, hread]
  exact hsingle.contMDiff.contMDiffAt.comp r (contMDiff_subtypeVal_Icc r)

theorem cyl_injective_mfderiv_val (r : Icc (0 : ℝ) 1) :
    Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r) := by
  set D := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r
  have hunit := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := (1 : ℝ)) r
  -- a nonzero linear map out of a line is injective
  obtain ⟨e, he⟩ : ∃ e, D e ≠ 0 := by
    by_contra hnone
    have hvanish : ∀ w, D w = 0 := fun w => not_not.1 fun hw => hnone ⟨w, hw⟩
    rw [hvanish] at hunit
    exact zero_ne_one (α := ℝ) hunit
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he (map_zero D)
  have hline : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hrank : Module.finrank ℝ (TangentSpace (𝓡∂ 1) r) = 1 := hline
  refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
  obtain ⟨k, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ he0).1 hrank w
  have hke : k • D e = 0 := by
    rw [← map_smul]
    exact hw
  have hk : k = 0 := (smul_eq_zero.1 hke).resolve_right he
  rw [hk, zero_smul]

theorem cyl_injective_mfderiv_hi (r : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hi r) := by
  have hcoord : Cylinder.tc ∘ cyl_hi = Subtype.val := by
    ext q
    simp [cyl_hi, Cylinder.tc_hp, abs_of_nonneg q.2.1]
  have htc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hi r) :=
    Cylinder.contMDiff_tc.mdifferentiableAt (by simp)
  have hhi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hi r :=
    cyl_contMDiff_hi.mdifferentiableAt (by simp)
  have hchain : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Cylinder.tc ∘ cyl_hi) r =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r := by rw [hcoord]
  rw [mfderiv_comp r htc hhi] at hchain
  intro a b hab
  have ha := congrArg (fun D => D a) hchain
  have hb := congrArg (fun D => D b) hchain
  simp only [ContinuousLinearMap.comp_apply] at ha hb
  have hmid := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hi r)) hab
  apply cyl_injective_mfderiv_val r
  exact ha.symm.trans (hmid.trans hb)

/-- The cylinder `S × [0, 1]` included in the model collar `S × [0, ∞)`. -/
def cyl_G (S : ClosedOrientedManifold.{u} n) (z : S × Icc (0 : ℝ) 1) :
    S × EuclideanHalfSpace 1 :=
  (z.1, cyl_hi z.2)

theorem cyl_contMDiff_G (S : ClosedOrientedManifold.{u} n) :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (cyl_G S) := by
  intro z
  have hbase : ContMDiffAt (𝓑 n) (𝓡 n) ∞ Prod.fst z := contMDiffAt_fst
  have hheight : ContMDiffAt (𝓑 n) (𝓡∂ 1) ∞ Prod.snd z := contMDiffAt_snd
  exact ContMDiffAt.prodMk hbase ((cyl_contMDiff_hi z.2).comp z hheight)

theorem cyl_injective_mfderiv_G (S : ClosedOrientedManifold.{u} n)
    (w : S × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (cyl_G S) w) := by
  have hheight : MDifferentiableAt (𝓑 n) (𝓡∂ 1) (Prod.snd : S × Icc (0 : ℝ) 1 → _) w :=
    mdifferentiableAt_snd
  have hhi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hi w.2 :=
    cyl_contMDiff_hi.mdifferentiableAt (by simp)
  have hcoord : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      (cyl_hi ∘ (Prod.snd : S × Icc (0 : ℝ) 1 → _)) w :=
    hhi.comp w hheight
  have hsplit : mfderiv (𝓑 n) (𝓑 n) (cyl_G S) w =
      (mfderiv (𝓑 n) (𝓡 n) Prod.fst w).prod
        (mfderiv (𝓑 n) (𝓡∂ 1) (cyl_hi ∘ (Prod.snd : S × Icc (0 : ℝ) 1 → _)) w) :=
    mfderiv_prodMk mdifferentiableAt_fst hcoord
  rw [hsplit, mfderiv_comp w hhi hheight, mfderiv_fst, mfderiv_snd]
  intro a b hab
  obtain ⟨hbase, hline⟩ := Prod.ext_iff.1 hab
  exact Prod.ext hbase (cyl_injective_mfderiv_hi _ hline)

theorem cyl_j₁_eq {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞) :
    Cylinder.j₁ κ = κ ∘ cyl_G S :=
  rfl

theorem cyl_contMDiff_j₁ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (Cylinder.j₁ κ) := by
  have hsm : ContMDiff (𝓑 n) (𝓑 n) ∞ κ := by
    rw [← contMDiffOn_univ, ← hκ]
    exact κ.contMDiffOn
  exact hsm.comp (cyl_contMDiff_G S)

theorem cyl_injective_mfderiv_j₁ {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) (z : S × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (Cylinder.j₁ κ) z) := by
  have hout : MDifferentiableAt (𝓑 n) (𝓑 n) κ (cyl_G S z) :=
    κ.mdifferentiableAt (by simp) (by simp [hκ])
  have hin : MDifferentiableAt (𝓑 n) (𝓑 n) (cyl_G S) z :=
    (cyl_contMDiff_G S).mdifferentiableAt (by simp)
  rw [cyl_j₁_eq, mfderiv_comp z hout hin]
  exact (Cylinder.injective_mfderiv_pd κ (by simp [hκ])).comp
    (cyl_injective_mfderiv_G S z)

/-- The cylinder `S × [0, 1]` as a cobordism from `S` to `S`, given an orientation of it that
induces the right orientation on each of the two ends. -/
def cyl_cyl (S : ClosedOrientedManifold.{u} n)
    (θ : TangentOrientation (𝓑 n) (S × Icc (0 : ℝ) 1) (n + 1))
    (hbot : θ.IsBoundaryOrientation (fun s : S => (s, (⊥ : Icc (0 : ℝ) 1)))
      fun s => -S.orientation.toFun s)
    (htop : θ.IsBoundaryOrientation (fun s : S => (s, (⊤ : Icc (0 : ℝ) 1)))
      S.orientation.toFun) :
    Cobordism S S where
  W := S × Icc (0 : ℝ) 1
  orientation := θ
  inclIn s := (s, ⊥)
  inclOut s := (s, ⊤)
  isSmoothEmbedding_inclIn := cyl_isSmoothEmbedding_end S ⊥ cyl_extend_bot
  isSmoothEmbedding_inclOut := cyl_isSmoothEmbedding_end S ⊤ cyl_extend_top
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, hts⟩
    have hheights := congrArg (fun z : S × Icc (0 : ℝ) 1 => (z.2 : ℝ)) hts
    exact one_ne_zero hheights
  range_union := (cyl_boundary S).symm
  isBoundaryOrientation_in := hbot
  isBoundaryOrientation_out := htop

open Cylinder in
/-- If the incoming end of `V` is nonempty and the two gluing maps preserve orientations, then
`V` is itself a gluing of the cylinder and `V`. -/
theorem cyl_isGluing_in (hcollar : Collar1.{u} n) {S₀ S₁ : ClosedOrientedManifold.{u} n}
    [Nonempty S₀] (V : Cobordism S₀ S₁)
    (θ : TangentOrientation (𝓑 n) (S₀ × Icc (0 : ℝ) 1) (n + 1))
    (hbot : θ.IsBoundaryOrientation (fun s : S₀ => (s, (⊥ : Icc (0 : ℝ) 1)))
      fun s => -S₀.orientation.toFun s)
    (htop : θ.IsBoundaryOrientation (fun s : S₀ => (s, (⊤ : Icc (0 : ℝ) 1)))
      S₀.orientation.toFun)
    (hpres : ∀ κ ρ, IsCollar n V.inclIn κ → Shift ρ →
      θ.IsPreservedBy V.orientation (j₁ κ) ∧
        V.orientation.IsPreservedBy V.orientation (j₂ κ ρ)) :
    (cyl_cyl S₀ θ hbot htop).IsGluing V V := by
  obtain ⟨κ, ρ, hκ, hρ, hfix⟩ := cyl_exists_j₂ hcollar V
  obtain ⟨hpres₁, hpres₂⟩ := hpres κ ρ hκ hρ
  have hall : range (j₁ κ) ∪ range (j₂ κ ρ) = univ := by
    rw [range_j₁ κ, range_j₂ κ ρ hκ.1 hρ]
    exact collar_union κ
  -- the images overlap in the slice of the collar at height `1`
  have hslice : range (j₁ κ) ∩ range (j₂ κ ρ) =
      range (j₁ κ ∘ fun s : S₀ => (s, (⊤ : Icc (0 : ℝ) 1))) := by
    rw [range_j₁ κ, range_j₂ κ ρ hκ.1 hρ, collar_inter κ hκ.1]
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hheight : tc z.2 = 1 := hz
      refine ⟨z.1, ?_⟩
      change κ (z.1, hp 1) = κ z
      rw [← hheight, hp_tc]
    · rintro _ ⟨s, rfl⟩
      exact ⟨(s, hp 1), by simp [tc_hp], rfl⟩
  have hclosed₁ := (continuous_j₁ κ hκ.1).isClosedEmbedding (j₁_injective κ hκ.1)
  have hclosed₂ := (continuous_j₂ κ ρ hκ.1 hρ).isClosedEmbedding (j₂_injective κ ρ hκ.1 hρ)
  exact ⟨j₁ κ, j₂ κ ρ, cyl_contMDiff_j₁ κ hκ.1, hclosed₁, cyl_injective_mfderiv_j₁ κ hκ.1,
    contMDiff_j₂ κ hκ.1 hρ, hclosed₂, injective_mfderiv_j₂' κ hκ.1 hρ, hpres₁, hpres₂,
    hall, hslice, funext fun s => j₁_top_eq_j₂ V hκ hρ s,
    funext fun s => j₁_bot V hκ s, hfix⟩

section Dual

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
variable {J : ModelWithCorners ℝ F K} {P Q : Type*}
variable [TopologicalSpace P] [ChartedSpace K P] [IsManifold J 1 P]
variable [TopologicalSpace Q] [ChartedSpace K Q] [IsManifold J 1 Q] {d : ℕ}

theorem cyl_neg_iff {A : Type*} [AddCommGroup A] [Module ℝ A]
    (e : Module.Basis (Fin d) ℝ A) (r : Orientation ℝ A (Fin d)) :
    e.orientation = -r ↔ ¬ e.orientation = r := by
  have hfinite := Module.Finite.of_basis e
  refine (Orientation.ne_iff_eq_neg _ _ ?_).symm
  simp [Module.finrank_eq_card_basis e]

theorem cyl_isPreservedBy_neg {θ : TangentOrientation J P d}
    {θ' : TangentOrientation J Q d} {φ : P → Q} (hφ : θ.IsPreservedBy θ' φ) :
    θ.neg.IsPreservedBy θ'.neg φ := by
  intro p e e' he
  have hopp := not_congr (hφ p e e' he)
  exact (cyl_neg_iff e _).trans (hopp.trans (cyl_neg_iff e' _).symm)

theorem cyl_neg_neg_iff {A : Type*} [AddCommGroup A] [Module ℝ A]
    (e : Module.Basis (Fin d) ℝ A) (r : Orientation ℝ A (Fin d)) :
    e.orientation = - -r ↔ e.orientation = r := by
  rw [cyl_neg_iff e, cyl_neg_iff e, not_not]

theorem cyl_isPreservedBy_neg_neg {θ : TangentOrientation J P d}
    {θ' : TangentOrientation J Q d} {φ : P → Q} :
    θ.neg.neg.IsPreservedBy θ'.neg.neg φ ↔ θ.IsPreservedBy θ' φ := by
  constructor
  · intro hφ p e e' he
    have hp' : e.orientation = - -θ.toFun p ↔ e'.orientation = - -θ'.toFun (φ p) :=
      hφ p e e' he
    exact (cyl_neg_neg_iff e _).symm.trans (hp'.trans (cyl_neg_neg_iff e' _))
  · intro hφ p e e' he
    have hp' := hφ p e e' he
    change e.orientation = - -θ.toFun p ↔ e'.orientation = - -θ'.toFun (φ p)
    exact (cyl_neg_neg_iff e _).trans (hp'.trans (cyl_neg_neg_iff e' _).symm)

end Dual

/-- Duality turns a gluing around: when `V` is a gluing of `V₁` and `V₂`, the dual of `V` is a
gluing of the dual of `V₂` and the dual of `V₁`. -/
theorem cyl_isGluing_dual {S₀ S₁ S₂ : ClosedOrientedManifold.{u} n}
    {V₁ : Cobordism S₀ S₁} {V₂ : Cobordism S₁ S₂} {V : Cobordism S₀ S₂}
    (hV : V₁.IsGluing V₂ V) :
    V₂.dual.IsGluing V₁.dual V.dual := by
  obtain ⟨φ, ψ, sφ, eφ, dφ, sψ, eψ, dψ, oφ, oψ, hall, hslice, hglue, hbot, htop⟩ := hV
  refine ⟨ψ, φ, sψ, eψ, dψ, sφ, eφ, dφ, cyl_isPreservedBy_neg oψ, cyl_isPreservedBy_neg oφ,
    ?_, ?_, hglue.symm, htop, hbot⟩
  · rw [union_comm]
    exact hall
  · show range ψ ∩ range φ = range (ψ ∘ V₂.inclIn)
    rw [inter_comm, hslice, hglue]

theorem cyl_isGluing_dual_dual {S₀ S₁ S₂ : ClosedOrientedManifold.{u} n}
    {V₁ : Cobordism S₀ S₁} {V₂ : Cobordism S₁ S₂} {V : Cobordism S₀ S₂} :
    V₁.dual.dual.IsGluing V₂.dual.dual V.dual.dual →
      V₁.IsGluing V₂ V := by
  intro hV
  obtain ⟨φ, ψ, sφ, eφ, dφ, sψ, eψ, dψ, oφ, oψ, hall, hslice, hglue, hbot, htop⟩ := hV
  have oφ' := cyl_isPreservedBy_neg_neg.1 oφ
  have oψ' := cyl_isPreservedBy_neg_neg.1 oψ
  exact ⟨φ, ψ, sφ, eφ, dφ, sψ, eψ, dψ, oφ', oψ', hall, hslice, hglue, hbot, htop⟩

/-- The unit interval placed in the half-line upside down: `r` goes to the point at height
`1 - r`. -/
def cyl_hf (r : Icc (0 : ℝ) 1) :
    EuclideanHalfSpace 1 :=
  hp (1 - r)

theorem cyl_tc_hf (r : Icc (0 : ℝ) 1) :
    Cylinder.tc (cyl_hf r) = 1 - r := by
  have hnonneg : 0 ≤ 1 - (r : ℝ) := sub_nonneg.2 r.2.2
  rw [cyl_hf, Cylinder.tc_hp, abs_of_nonneg hnonneg]

theorem cyl_contMDiff_hf :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cyl_hf := by
  have hsingle : ContDiff ℝ ∞ (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) (1 - x)) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    simpa using contDiff_const.sub contDiff_fun_id
  have hread : (𝓡∂ 1) ∘ cyl_hf =
      (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) (1 - x)) ∘ Subtype.val := by
    ext q j
    fin_cases j
    simp [cyl_hf, hp, abs_of_nonneg (sub_nonneg.2 q.2.2)]
  intro r
  rw [contMDiffAt_iff_target]
  refine ⟨(Cylinder.continuous_hp.comp
    (continuous_const.sub continuous_subtype_val)).continuousAt, ?_⟩
  rw [extChartAt_self_eq, hread]
  exact hsingle.contMDiff.contMDiffAt.comp r (contMDiff_subtypeVal_Icc r)

theorem cyl_injective_mfderiv_hf (r : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hf r) := by
  have hcoord : Cylinder.tc ∘ cyl_hf = (fun x : ℝ => 1 - x) ∘ Subtype.val :=
    funext fun q => cyl_tc_hf q
  have hrefl : DifferentiableAt ℝ (fun x : ℝ => 1 - x) (r : ℝ) := by
    fun_prop
  have hminus : fderiv ℝ (fun x : ℝ => 1 - x) (r : ℝ) = -ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_const_sub]
    rw [fderiv_fun_id]
  have htc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hf r) :=
    Cylinder.contMDiff_tc.mdifferentiableAt (by simp)
  have hhf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hf r :=
    cyl_contMDiff_hf.mdifferentiableAt (by simp)
  have hchain : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Cylinder.tc ∘ cyl_hf) r =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) ((fun x : ℝ => 1 - x) ∘ Subtype.val) r := by rw [hcoord]
  rw [mfderiv_comp r htc hhf, mfderiv_comp r hrefl.mdifferentiableAt
    ((contMDiff_subtypeVal_Icc (n := 1) r).mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv] at hchain
  intro a b hab
  have ha := congrArg (fun D => D a) hchain
  have hb := congrArg (fun D => D b) hchain
  simp only [ContinuousLinearMap.comp_apply, hminus] at ha hb
  have hmid := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hf r)) hab
  have hends := ha.symm.trans (hmid.trans hb)
  have hnegs : -(mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r a) =
      -(mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r b) := hends
  apply cyl_injective_mfderiv_val r
  exact neg_inj.1 hnegs

/-- The cylinder `S × [0, 1]` mapped into `X` by the collar with its height reversed: the map
that glues on the dual of the unit. -/
def cyl_jf {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (z : S × Icc (0 : ℝ) 1) : X :=
  κ (z.1, cyl_hf z.2)

theorem cyl_contMDiff_jf {S : ClosedOrientedManifold.{u} n} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) [IsManifold (𝓑 n) ∞ X] :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (cyl_jf κ) := by
  have hsm : ContMDiff (𝓑 n) (𝓑 n) ∞ κ := by
    rw [← contMDiffOn_univ, ← hκ]
    exact κ.contMDiffOn
  have hreverse : ContMDiff (𝓑 n) (𝓑 n) ∞
      (fun z : S × Icc (0 : ℝ) 1 => ((z.1, cyl_hf z.2) : S × EuclideanHalfSpace 1)) := by
    intro z
    have hbase : ContMDiffAt (𝓑 n) (𝓡 n) ∞ Prod.fst z := contMDiffAt_fst
    have hheight : ContMDiffAt (𝓑 n) (𝓡∂ 1) ∞ Prod.snd z := contMDiffAt_snd
    exact ContMDiffAt.prodMk hbase ((cyl_contMDiff_hf z.2).comp z hheight)
  exact hsm.comp hreverse

section Flip

variable {Y : ClosedOrientedManifold.{u} n}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
variable (c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) M ∞)
variable (hc : c.source = univ)
include hc

theorem cyl_injective_mfderiv_jf [IsManifold (𝓑 n) ∞ M]
    (z : Y × Icc (0 : ℝ) 1) :
    Function.Injective
      (mfderiv (𝓑 n) (𝓑 n) (cyl_jf c) z) := by
  let G : Y × Icc (0 : ℝ) 1 → Y × EuclideanHalfSpace 1 := fun p => (p.1, cyl_hf p.2)
  have hG : ContMDiff (𝓑 n) (𝓑 n) ∞ G := fun p => ContMDiffAt.prodMk
    (contMDiffAt_fst : ContMDiffAt (𝓑 n) (𝓡 n) ∞ Prod.fst p)
    ((cyl_contMDiff_hf p.2).comp p (contMDiffAt_snd : ContMDiffAt (𝓑 n) (𝓡∂ 1) ∞ Prod.snd p))
  have hheight : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      (Prod.snd : Y × Icc (0 : ℝ) 1 → _) z := mdifferentiableAt_snd
  have hturn : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      (cyl_hf ∘ (Prod.snd : Y × Icc (0 : ℝ) 1 → _)) z :=
    (cyl_contMDiff_hf.mdifferentiableAt (by simp)).comp z hheight
  have hderiv : mfderiv (𝓑 n) (𝓑 n) G z =
      (mfderiv (𝓑 n) (𝓡 n) Prod.fst z).prod
        (mfderiv (𝓑 n) (𝓡∂ 1) (cyl_hf ∘ (Prod.snd : Y × Icc (0 : ℝ) 1 → _)) z) :=
    mfderiv_prodMk mdifferentiableAt_fst hturn
  have hGinj : Function.Injective (mfderiv (𝓑 n) (𝓑 n) G z) := by
    rw [hderiv, mfderiv_comp z (cyl_contMDiff_hf.mdifferentiableAt (by simp)) hheight,
      mfderiv_fst, mfderiv_snd]
    intro a b hab
    have hparts := Prod.ext_iff.1 hab
    exact Prod.ext hparts.1 (cyl_injective_mfderiv_hf _ hparts.2)
  have hsplit : cyl_jf c = c ∘ G := rfl
  rw [hsplit, mfderiv_comp z (c.mdifferentiableAt (by simp) (by simp [hc]))
    (hG.mdifferentiableAt (by simp))]
  exact (Cylinder.injective_mfderiv_pd c (by simp [hc])).comp hGinj

theorem cyl_continuous_jf :
    Continuous (cyl_jf c) := by
  have hturn : Continuous fun z : Y × Icc (0 : ℝ) 1 => (z.1, cyl_hf z.2) :=
    continuous_fst.prodMk (Cylinder.continuous_hp.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  have hsource : ∀ z : Y × Icc (0 : ℝ) 1, (z.1, cyl_hf z.2) ∈ c.source := fun z => by
    rw [hc]
    trivial
  have hwhole := c.toOpenPartialHomeomorph.continuousOn.comp_continuous hturn hsource
  exact hwhole

theorem cyl_jf_injective :
    Function.Injective (cyl_jf c) := by
  rintro ⟨y, r⟩ ⟨y', r'⟩ heq
  have hparts := Prod.ext_iff.1 (Cylinder.c_injective c hc heq)
  have hheights : 1 - (r : ℝ) = 1 - (r' : ℝ) :=
    (cyl_tc_hf r).symm.trans ((congrArg Cylinder.tc hparts.2).trans (cyl_tc_hf r'))
  exact Prod.ext hparts.1 (Subtype.ext (sub_right_inj.1 hheights))

omit hc in
theorem cyl_range_jf :
    range (cyl_jf c) =
      c '' {z | Cylinder.tc z.2 ≤ 1} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨y, r⟩, rfl⟩
    have hle : Cylinder.tc (cyl_hf r) ≤ 1 := by
      rw [cyl_tc_hf]
      linarith [r.2.1]
    exact ⟨(y, cyl_hf r), hle, rfl⟩
  · rintro _ ⟨⟨y, q⟩, hq, rfl⟩
    have hupper : Cylinder.tc q ≤ 1 := hq
    have hlower : 0 ≤ Cylinder.tc q := Cylinder.tc_nonneg q
    refine ⟨(y, ⟨1 - Cylinder.tc q, by linarith, by linarith⟩), ?_⟩
    simp [Cylinder.hp_tc, cyl_hf, cyl_jf]

end Flip

open Cylinder in
/-- If the incoming end of `V` is nonempty, and the reversed collar map and the shift respect
orientations, then gluing the dual of the cylinder onto the incoming end of `V` gives `V`. -/
theorem cyl_isGluing_in_dual (hcollar : Collar1.{u} n)
    {S₀ S₁ : ClosedOrientedManifold.{u} n} [Nonempty S₀] (V : Cobordism S₀ S₁)
    (θ : TangentOrientation (𝓑 n) (S₀ × Icc (0 : ℝ) 1) (n + 1))
    (hbot : θ.IsBoundaryOrientation (fun s : S₀ => (s, (⊥ : Icc (0 : ℝ) 1)))
      fun s => -S₀.orientation.toFun s)
    (htop : θ.IsBoundaryOrientation (fun s : S₀ => (s, (⊤ : Icc (0 : ℝ) 1)))
      S₀.orientation.toFun)
    (hpres : ∀ κ ρ, IsCollar n V.inclIn κ → Shift ρ →
      θ.neg.IsPreservedBy V.orientation (cyl_jf κ) ∧
        V.orientation.IsPreservedBy V.orientation (j₂ κ ρ)) :
    (cyl_cyl S₀ θ hbot htop).dual.IsGluing V V := by
  obtain ⟨κ, ρ, hκ, hρ, hfix⟩ := cyl_exists_j₂ hcollar V
  obtain ⟨hpres₁, hpres₂⟩ := hpres κ ρ hκ hρ
  have hlow : ∀ s, cyl_jf κ (s, ⊥) = j₁ κ (s, ⊤) := by
    intro s
    simp [cyl_jf, cyl_hf, j₁]
  have hhigh : ∀ s, cyl_jf κ (s, ⊤) = j₁ κ (s, ⊥) := by
    intro s
    simp [cyl_jf, cyl_hf, j₁]
  have hall : range (cyl_jf κ) ∪ range (j₂ κ ρ) = univ := by
    rw [cyl_range_jf κ, range_j₂ κ ρ hκ.1 hρ]
    exact collar_union κ
  have hslice : range (cyl_jf κ) ∩ range (j₂ κ ρ) =
      range (cyl_jf κ ∘ fun s : S₀ => (s, (⊥ : Icc (0 : ℝ) 1))) := by
    have hend : (cyl_jf κ ∘ fun s : S₀ => (s, (⊥ : Icc (0 : ℝ) 1))) =
        fun s : S₀ => κ (s, hp 1) := funext fun s => hlow s
    rw [hend, cyl_range_jf κ, range_j₂ κ ρ hκ.1 hρ, collar_inter κ hκ.1]
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hheight : tc z.2 = 1 := hz
      refine ⟨z.1, ?_⟩
      change κ (z.1, hp 1) = κ z
      rw [← hheight, hp_tc]
    · rintro _ ⟨s, rfl⟩
      exact ⟨(s, hp 1), by simp [tc_hp], rfl⟩
  have hclosed₁ := (cyl_continuous_jf κ hκ.1).isClosedEmbedding (cyl_jf_injective κ hκ.1)
  have hclosed₂ := (continuous_j₂ κ ρ hκ.1 hρ).isClosedEmbedding (j₂_injective κ ρ hκ.1 hρ)
  exact ⟨cyl_jf κ, j₂ κ ρ, cyl_contMDiff_jf κ hκ.1, hclosed₁,
    cyl_injective_mfderiv_jf κ hκ.1, contMDiff_j₂ κ hκ.1 hρ, hclosed₂,
    injective_mfderiv_j₂' κ hκ.1 hρ, hpres₁, hpres₂, hall, hslice,
    funext fun s => (hlow s).trans (j₁_top_eq_j₂ V hκ hρ s),
    funext fun s => (hhigh s).trans (j₁_bot V hκ s), hfix⟩

variable (n) in
/-- The statement that pushing a cobordism inwards along a collar of its incoming end preserves
its orientation. -/
def cyl_ShiftOrient : Prop :=
  ∀ (S₀ S₁ : ClosedOrientedManifold.{u} n) (V : Cobordism S₀ S₁) κ ρ,
    IsCollar n V.inclIn κ → Cylinder.Shift ρ →
      V.orientation.IsPreservedBy V.orientation (Cylinder.j₂ κ ρ)

variable (n) in
/-- The statement that the cylinder on a nonempty `S` can be oriented so that its ends have the
right boundary orientations, every incoming collar preserves the orientation, and every reversed
collar map preserves it once the orientation of the cylinder is reversed. -/
def cyl_CylOrient : Prop :=
  ∀ S : ClosedOrientedManifold.{u} n, Nonempty S →
    ∃ θ : TangentOrientation (𝓑 n) (S × Icc (0 : ℝ) 1) (n + 1),
    ∃ _ : θ.IsBoundaryOrientation (fun s : S => (s, (⊥ : Icc (0 : ℝ) 1)))
      fun s => -S.orientation.toFun s,
    ∃ _ : θ.IsBoundaryOrientation (fun s : S => (s, (⊤ : Icc (0 : ℝ) 1)))
      S.orientation.toFun,
      ∀ (S₁ : ClosedOrientedManifold.{u} n) (V : Cobordism S S₁) κ,
        IsCollar n V.inclIn κ →
          θ.IsPreservedBy V.orientation (Cylinder.j₁ κ) ∧
            θ.neg.IsPreservedBy V.orientation (cyl_jf κ)

/-- The two unit laws follow from the existence of collars, the case of empty ends and the two
statements on orientations. The law for the outgoing end is the dual of the one for the incoming
end. -/
theorem cyl_units_of (hcollar : Collar1.{u} n)
    (hempty : ∀ S : ClosedOrientedManifold.{u} n, IsEmpty S →
      ∃ C : Cobordism S S,
        (∀ S' (V : Cobordism S S'), C.IsGluing V V) ∧
          ∀ S' (V : Cobordism S' S), V.IsGluing C V)
    (hshift : cyl_ShiftOrient.{u} n)
    (hcyl : cyl_CylOrient.{u} n) :
    Units.{u} n := by
  intro S
  rcases isEmpty_or_nonempty S with hS | hS
  · exact hempty S hS
  obtain ⟨θ, hbot, htop, hpres⟩ := hcyl S hS
  refine ⟨cyl_cyl S θ hbot htop, ?_, ?_⟩
  · intro S' V
    exact cyl_isGluing_in hcollar V θ hbot htop fun κ ρ hκ hρ =>
      ⟨(hpres S' V κ hκ).1, hshift _ _ V κ ρ hκ hρ⟩
  · intro S' V
    have hturned := cyl_isGluing_in_dual hcollar V.dual θ hbot htop fun κ ρ hκ hρ =>
      ⟨(hpres S' V.dual κ hκ).2, hshift _ _ V.dual κ ρ hκ hρ⟩
    exact cyl_isGluing_dual_dual (cyl_isGluing_dual hturned)

section Pres

variable {E H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M N : Type*}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
variable [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
variable {m : ℕ}

/-- Preservation of orientations at a single point `p`: the derivative of `φ` at `p` takes the
orientation `θ` to `θ'`. -/
def cyl_PresAt (θ : TangentOrientation I M m)
    (θ' : TangentOrientation I N m) (φ : M → N) (p : M) : Prop :=
  ∀ (e : Module.Basis (Fin m) ℝ (TangentSpace I p))
    (e' : Module.Basis (Fin m) ℝ (TangentSpace I (φ p))),
    (∀ j, e' j = mfderiv I I φ p (e j)) →
      (e.orientation = θ.toFun p ↔ e'.orientation = θ'.toFun (φ p))

theorem cyl_presAt_iff (θ : TangentOrientation I M m)
    (θ' : TangentOrientation I N m) (φ : M → N) (p : M)
    (T : TangentSpace I p ≃ₗ[ℝ] TangentSpace I (φ p))
    (hT : ∀ a, T a = mfderiv I I φ p a) :
    cyl_PresAt θ θ' φ p ↔
      Orientation.map (Fin m) T (θ.toFun p) = θ'.toFun (φ p) := by
  refine ⟨fun hφ => ?_, fun hmap e e' he => ?_⟩
  · obtain ⟨U, hU, v, -, s, hframe⟩ := θ.exists_frame p
    obtain ⟨e, -, -⟩ := hframe p (mem_of_mem_nhds hU)
    have hiff := hφ e (e.map T) (fun j => by simp [hT])
    rw [Module.Basis.orientation_map] at hiff
    rcases e.orientation_eq_or_eq_neg (θ.toFun p) with hsrc | hsrc
    · rw [hsrc]
      exact hiff.1 hsrc.symm
    · rcases (e.map T).orientation_eq_or_eq_neg (θ'.toFun (φ p)) with htgt | htgt
      · rw [Module.Basis.orientation_map] at htgt
        exact absurd ((hiff.2 htgt.symm).trans hsrc) (Module.Ray.ne_neg_self _)
      · rw [htgt, hsrc, Orientation.map_neg, Module.Basis.orientation_map]
  · have himage : e' = e.map T := by
      ext j; simp [he, hT]
    rw [himage, Module.Basis.orientation_map, ← hmap]
    exact (Orientation.map (Fin m) T).injective.eq_iff.symm

theorem cyl_presAt_of_eventuallyEq (θ : TangentOrientation I M m)
    (f : M → M) (p : M) (hf : f =ᶠ[𝓝 p] id) :
    cyl_PresAt θ θ f p := by
  have hid : mfderiv I I f p = mfderiv I I id p := hf.mfderiv_eq
  rw [mfderiv_id] at hid
  rw [cyl_presAt_iff θ θ f p (LinearEquiv.refl ℝ E) (fun a => by rw [hid]; rfl)]
  have hfp : f p = p := hf.eq_of_nhds
  have htransport : ∀ q, q = p → θ.toFun p = θ.toFun q := by
    rintro q rfl
    rfl
  refine Eq.trans ?_ (htransport _ hfp)
  exact congrFun
    (congrArg DFunLike.coe (Orientation.map_refl (R := ℝ) (M := E) (ι := Fin m))) _

end Pres

/-- Outside the compact piece `K κ` of the collar the shift is the identity near each point, and
so it preserves the orientation there. -/
theorem cyl_presAt_j₂_of_not_mem
    {S : ClosedOrientedManifold.{u} n} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X] [T2Space X]
    (θ : TangentOrientation (𝓑 n) X (n + 1))
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n) (S × EuclideanHalfSpace 1) X ∞)
    (hκ : κ.source = univ) {ρ : ℝ → ℝ} (hρ : Cylinder.Shift ρ)
    {a : X} (ha : a ∉ Cylinder.K κ) :
    cyl_PresAt θ θ (Cylinder.j₂ κ ρ) a := by
  have haway : (Cylinder.K κ)ᶜ ∈ 𝓝 a := (Cylinder.isClosed_K κ hκ).isOpen_compl.mem_nhds ha
  apply cyl_presAt_of_eventuallyEq
  filter_upwards [haway] with b hb
  exact Cylinder.j₂_of_not_mem κ ρ hκ hρ hb

/-- If the truth value of a property is locally constant on a preconnected space, and the property
holds at one point, then it holds at all points. -/
theorem cyl_of_locally_const {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (Q : T → Prop)
    (hQ : ∀ t, ∀ᶠ s in 𝓝 t, (Q s ↔ Q t))
    {t₀ : T} (ht₀ : Q t₀) (t₁ : T) :
    Q t₁ := by
  have hconst : IsLocallyConstant Q :=
    (IsLocallyConstant.iff_eventually_eq Q).2 fun t => (hQ t).mono fun _ hs => propext hs
  exact Eq.mp (hconst.apply_eq_of_preconnectedSpace t₀ t₁) ht₀

section CylOrient

/-- A basis of a fixed space whose vectors depend continuously on a parameter at `t₀` has the same
orientation for all parameters near `t₀`. -/
theorem cyl_eventually_orientation_eq {T G : Type*}
    [TopologicalSpace T] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {m : ℕ}
    (e : T → Module.Basis (Fin m) ℝ G) {t₀ : T}
    (he : ∀ j, ContinuousAt (fun t => e t j) t₀) :
    ∀ᶠ t in 𝓝 t₀, (e t).orientation = (e t₀).orientation := by
  have hstart : (0 : ℝ) < (e t₀).det (e t₀) := lt_of_lt_of_eq one_pos (e t₀).det_self.symm
  have hdetAt : ContinuousAt (fun t => (e t₀).det (e t)) t₀ := by
    simp only [Module.Basis.det_apply]
    have hmat : Continuous fun A : Matrix (Fin m) (Fin m) ℝ => A.det := continuous_id.matrix_det
    refine hmat.continuousAt.comp (f := fun t => (e t₀).toMatrix (e t))
      (continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_)
    simp_rw [Module.Basis.toMatrix_apply]
    have hcoord := LinearMap.continuous_of_finiteDimensional ((e t₀).coord j)
    exact hcoord.continuousAt.comp (he k)
  filter_upwards [hdetAt.eventually (lt_mem_nhds hstart)] with t ht
  exact (((e t₀).orientation_eq_iff_det_pos (e t)).2 ht).symm

variable {E H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M N : Type*}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
variable [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
variable {m : ℕ}

/-- If finitely many vectors depend continuously on a parameter at `t₀`, then so does their
determinant in a fixed basis. -/
theorem cyl_continuousAt_det {T G : Type*}
    [TopologicalSpace T] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : Module.Basis (Fin m) ℝ G) (w : T → Fin m → G) {t₀ : T}
    (hw : ∀ j, ContinuousAt (fun t => w t j) t₀) :
    ContinuousAt (fun t => e.det (w t)) t₀ := by
  have hfinite := Module.Finite.of_basis e
  have hmat : Continuous fun A : Matrix (Fin m) (Fin m) ℝ => A.det := continuous_id.matrix_det
  simp only [Module.Basis.det_apply]
  refine hmat.continuousAt.comp (f := fun t => e.toMatrix (w t))
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_)
  simp_rw [Module.Basis.toMatrix_apply]
  have hcoord := LinearMap.continuous_of_finiteDimensional (e.coord j)
  exact hcoord.continuousAt.comp (hw k)

theorem cyl_eventually_pos_iff {T : Type*} [TopologicalSpace T]
    {f : T → ℝ} {t₀ : T} (hf : ContinuousAt f t₀)
    (hne : f t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, (0 < f t ↔ 0 < f t₀) := by
  rcases hne.lt_or_gt with hlt | hgt
  · filter_upwards [hf.eventually (gt_mem_nhds hlt)] with t ht
    exact iff_of_false (not_lt.2 (le_of_lt ht)) (not_lt.2 (le_of_lt hlt))
  · filter_upwards [hf.eventually (lt_mem_nhds hgt)] with t ht
    exact iff_of_true ht hgt

theorem cyl_orientation_eq_iff_iff {A : Type*} [AddCommGroup A] [Module ℝ A]
    (e : Module.Basis (Fin m) ℝ A)
    (r₁ r₂ r₃ : Orientation ℝ A (Fin m)) :
    r₁ = r₂ ↔ (r₁ = r₃ ↔ r₂ = r₃) := by
  have hopp : ∀ r : Orientation ℝ A (Fin m), r ≠ -r := Module.Ray.ne_neg_self
  rcases e.orientation_eq_or_eq_neg r₁ with rfl | rfl <;>
  rcases e.orientation_eq_or_eq_neg r₂ with rfl | rfl <;>
  rcases e.orientation_eq_or_eq_neg r₃ with rfl | rfl <;>
  simp [hopp, (hopp _).symm]

theorem cyl_iff_aux (a b : Prop) :
    a ↔ ((a ↔ b) ↔ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- Let `f` be a smooth map whose derivative is invertible at all points near `p`. Then the truth
value of "`f` takes the orientation `θ` to `θ'`" is constant near `p`. -/
theorem cyl_eventually_presAt_iff
    (θ : TangentOrientation I M m) (θ' : TangentOrientation I N m)
    (f : M → N) (hf : ContMDiff I I ∞ f) (p : M)
    (hequiv : ∀ᶠ q in 𝓝 p,
      ∃ T : TangentSpace I q ≃ₗ[ℝ] TangentSpace I (f q),
        ∀ a, T a = mfderiv I I f q a) :
    ∀ᶠ q in 𝓝 p,
      (cyl_PresAt θ θ' f q ↔ cyl_PresAt θ θ' f p) := by
  obtain ⟨A, hA, v, hv, ε, hframe⟩ := θ.exists_frame p
  obtain ⟨B, hB, w, hw, δ, hframe'⟩ := θ'.exists_frame (f p)
  have hpA : p ∈ A := mem_of_mem_nhds hA
  have hpB : f p ∈ B := mem_of_mem_nhds hB
  have hfp : ContinuousAt f p := hf.continuous.continuousAt
  set τ := trivializationAt E (TangentSpace I) (f p)
  have hpτ : f p ∈ τ.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) (f p)
  -- the trivialization around `f p` turns both frames into families of vectors of `E`
  let src : M → Fin m → E := fun q k => (τ (tangentMap I I f (v k q))).2
  let tgt : M → Fin m → E := fun q k => (τ (w k (f q))).2
  obtain ⟨b₀, -, -⟩ := hframe p hpA
  let e₀ : Module.Basis (Fin m) ℝ E := b₀
  -- whether an orientation is that of `e₀` can be read off from the sign of a determinant
  have hsign : ∀ (r : Orientation ℝ E (Fin m)) (c : Module.Basis (Fin m) ℝ E)
      (σ : Prop) (a : Fin m → E), ⇑c = a → (r = c.orientation ↔ σ) →
        (r = e₀.orientation ↔ (σ ↔ 0 < e₀.det a)) := by
    rintro r c σ a rfl hσ
    have hpos : c.orientation = e₀.orientation ↔ 0 < e₀.det c :=
      eq_comm.trans (e₀.orientation_eq_iff_det_pos c)
    have hthree := cyl_orientation_eq_iff_iff e₀ r c.orientation e₀.orientation
    rw [← hσ, ← hpos, hthree]
    exact cyl_iff_aux _ _
  have hpoint : ∀ q, q ∈ A → f q ∈ B → f q ∈ τ.baseSet →
      (∃ T : TangentSpace I q ≃ₗ[ℝ] TangentSpace I (f q),
        ∀ a, T a = mfderiv I I f q a) →
      ∃ c c' : Module.Basis (Fin m) ℝ E,
        (cyl_PresAt θ θ' f q ↔
          ((ε = true ↔ 0 < e₀.det (src q)) ↔ (δ = true ↔ 0 < e₀.det (tgt q)))) ∧
        ⇑c = src q ∧ ⇑c' = tgt q := by
    rintro q hqA hqB hqτ ⟨T, hT⟩
    obtain ⟨b, hb, hε⟩ := hframe q hqA
    obtain ⟨b', hb', hδ⟩ := hframe' (f q) hqB
    let R := (τ.continuousLinearEquivAt ℝ (f q) hqτ).toLinearEquiv
    have hinjR := (Orientation.map (Fin m) R).injective
    have hinjT := (Orientation.map (Fin m) T).injective
    have hsrc : ⇑((b.map T).map R) = src q := by
      funext k
      obtain ⟨hproj, hval⟩ := hb k
      simp only [Module.Basis.map_apply, src]
      erw [hval, hT]
      generalize v k q = P at hproj ⊢
      obtain ⟨r, a⟩ := P
      cases hproj
      rfl
    have htgt : ⇑(b'.map R) = tgt q := by
      funext k
      obtain ⟨hproj, hval⟩ := hb' k
      simp only [Module.Basis.map_apply, tgt]
      rw [hval]
      generalize w k (f q) = P at hproj ⊢
      obtain ⟨r, a⟩ := P
      cases hproj
      rfl
    have hsrcSign :
        Orientation.map (Fin m) R (Orientation.map (Fin m) T (θ.toFun q)) =
          ((b.map T).map R).orientation ↔ ε = true := by
      rw [Module.Basis.orientation_map, Module.Basis.orientation_map]
      rw [hinjR.eq_iff, hinjT.eq_iff, eq_comm, hε]
    have htgtSign :
        Orientation.map (Fin m) R (θ'.toFun (f q)) = (b'.map R).orientation ↔
          δ = true := by
      rw [Module.Basis.orientation_map]
      rw [hinjR.eq_iff, eq_comm, hδ]
    refine ⟨_, _, ?_, hsrc, htgt⟩
    rw [cyl_presAt_iff θ θ' f q T hT, ← hinjR.eq_iff,
      cyl_orientation_eq_iff_iff e₀ _ _ e₀.orientation]
    exact iff_congr
      (hsign _ ((b.map T).map R) _ _ hsrc hsrcSign)
      (hsign _ (b'.map R) _ _ htgt htgtSign)
  have hread : ∀ P : TangentBundle I N, P.proj = f p → ContinuousAt τ P := by
    intro P hP
    refine τ.continuousAt (τ.mem_source.2 ?_)
    rw [hP]
    exact hpτ
  have hsrcAt : ∀ k, ContinuousAt (fun q => src q k) p := by
    intro k
    obtain ⟨b, hb, -⟩ := hframe p hpA
    have hproj : (v k p).proj = p := (hb k).1
    have hvk : ContinuousAt (v k) p := (hv k).continuousAt hA
    have hdf := (hf.continuous_tangentMap (by simp)).continuousAt (x := v k p)
    have hτk : ContinuousAt τ (tangentMap I I f (v k p)) :=
      hread _ (by simp [tangentMap, hproj])
    exact (hτk.comp_of_eq (hdf.comp hvk) rfl).snd
  have htgtAt : ∀ k, ContinuousAt (fun q => tgt q k) p := by
    intro k
    obtain ⟨b, hb, -⟩ := hframe' (f p) hpB
    have hwk : ContinuousAt (w k) (f p) := (hw k).continuousAt hB
    have hτk : ContinuousAt τ (w k (f p)) := hread _ (hb k).1
    exact (hτk.comp_of_eq (hwk.comp hfp) rfl).snd
  obtain ⟨c, c', hatp, hc, hc'⟩ := hpoint p hpA hpB hpτ hequiv.self_of_nhds
  have hsrcNe : e₀.det (src p) ≠ 0 := hc ▸ (e₀.isUnit_det c).ne_zero
  have htgtNe : e₀.det (tgt p) ≠ 0 := hc' ▸ (e₀.isUnit_det c').ne_zero
  have hsrcPos := cyl_eventually_pos_iff (cyl_continuousAt_det e₀ src hsrcAt) hsrcNe
  have htgtPos := cyl_eventually_pos_iff (cyl_continuousAt_det e₀ tgt htgtAt) htgtNe
  filter_upwards [hA, hfp.preimage_mem_nhds hB,
    hfp.preimage_mem_nhds (τ.open_baseSet.mem_nhds hpτ), hequiv,
    hsrcPos, htgtPos] with q hqA hqB hqτ hqT hqs hqt
  obtain ⟨-, -, hatq, -, -⟩ := hpoint q hqA hqB hqτ hqT
  have hsame := iff_congr (iff_congr (Iff.refl (ε = true)) hqs)
    (iff_congr (Iff.refl (δ = true)) hqt)
  exact hatq.trans (hsame.trans hatp.symm)

end CylOrient

/-- If two manifolds have the same finite-dimensional model, then an injective derivative between
their tangent spaces is a linear equivalence. -/
theorem cyl_exists_equiv
    {G K : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace K] {J : ModelWithCorners ℝ G K}
    {X Z : Type*} [TopologicalSpace X] [ChartedSpace K X]
    [TopologicalSpace Z] [ChartedSpace K Z]
    (g : X → Z) (p : X)
    (hg : Function.Injective (mfderiv J J g p)) :
    ∃ T : TangentSpace J p ≃ₗ[ℝ] TangentSpace J (g p),
      ∀ a, T a = mfderiv J J g p a := by
  let D : G →ₗ[ℝ] G :=
    (mfderiv J J g p : TangentSpace J p →ₗ[ℝ] TangentSpace J (g p))
  have hD : Function.Injective D := hg
  have hbij : Function.Bijective D :=
    ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hD⟩
  exact ⟨LinearEquiv.ofBijective D hbij, fun _ => rfl⟩

open Cylinder in
/-- The shift of the collar coordinate preserves the orientation. Far out on each collar line the
shift is the identity, and the property propagates along the line. -/
theorem cyl_shiftOrient :
    cyl_ShiftOrient.{u} n := by
  intro S₀ S₁ V κ ρ hκ hρ a
  change cyl_PresAt V.orientation V.orientation (j₂ κ ρ) a
  have hout : ∀ b : V.W, b ∉ K κ →
      cyl_PresAt V.orientation V.orientation (j₂ κ ρ) b := by
    intro b hb
    exact cyl_presAt_j₂_of_not_mem V.orientation κ hκ.1 hρ hb
  by_cases ha : a ∈ K κ
  swap
  · exact hout a ha
  obtain ⟨z, -, rfl⟩ := ha
  have hcont : Continuous κ := by
    have hon := κ.toOpenPartialHomeomorph.continuousOn
    rw [show κ.toOpenPartialHomeomorph.source = univ from hκ.1] at hon
    exact continuousOn_univ.1 hon
  -- the points of the collar over the same point of the boundary as `z`
  let ray : Ici (0 : ℝ) → V.W := fun r => κ (z.1, hp r)
  have hray : Continuous ray :=
    hcont.comp <| continuous_const.prodMk <|
      continuous_hp.comp continuous_subtype_val
  have hloc : ∀ b, ∀ᶠ b' in 𝓝 b,
      (cyl_PresAt V.orientation V.orientation (j₂ κ ρ) b' ↔
        cyl_PresAt V.orientation V.orientation (j₂ κ ρ) b) := by
    intro b
    refine cyl_eventually_presAt_iff _ _ (j₂ κ ρ) (contMDiff_j₂ κ hκ.1 hρ) b
      (Filter.Eventually.of_forall fun b' => ?_)
    exact cyl_exists_equiv _ b' (injective_mfderiv_j₂' κ hκ.1 hρ b')
  have hfar : cyl_PresAt V.orientation V.orientation (j₂ κ ρ)
      (ray ⟨4, by norm_num⟩) := by
    refine hout _ ?_
    rintro ⟨q, hq, hqray⟩
    have hqz : q = (z.1, hp 4) := c_injective κ hκ.1 hqray
    have hle : tc (hp (4 : ℝ)) ≤ 3 := by
      rw [hqz] at hq
      exact hq
    rw [tc_hp] at hle
    norm_num at hle
  have hconn : PreconnectedSpace (Ici (0 : ℝ)) :=
    Subtype.preconnectedSpace isPreconnected_Ici
  have hat := cyl_of_locally_const
    (fun r => cyl_PresAt V.orientation V.orientation (j₂ κ ρ) (ray r))
    (fun r => hray.continuousAt.eventually (hloc (ray r)))
    hfar ⟨tc z.2, tc_nonneg z.2⟩
  have hback : ray ⟨tc z.2, tc_nonneg z.2⟩ = κ z := by
    simp only [ray, hp_tc]
  rw [hback] at hat
  exact hat

/-- Let `g` be a smooth map on the cylinder whose derivative is injective at every point. If `g`
preserves the orientations at the points of one slice `S × {r}`, then it preserves them
everywhere. -/
theorem cyl_isPreservedBy_of_lines
    {S : ClosedOrientedManifold.{u} n}
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
    (θ : TangentOrientation (𝓑 n) (S × Icc (0 : ℝ) 1) (n + 1))
    (θ' : TangentOrientation (𝓑 n) X (n + 1))
    (g : S × Icc (0 : ℝ) 1 → X)
    (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g)
    (hinj : ∀ z, Function.Injective (mfderiv (𝓑 n) (𝓑 n) g z))
    (r : Icc (0 : ℝ) 1)
    (hr : ∀ s, cyl_PresAt θ θ' g (s, r)) :
    θ.IsPreservedBy θ' g := by
  intro z
  obtain ⟨s, t⟩ := z
  change cyl_PresAt θ θ' g (s, t)
  have hconn : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hslice : Continuous fun t' : Icc (0 : ℝ) 1 => (s, t') :=
    continuous_const.prodMk continuous_id
  have hloc : ∀ q, ∀ᶠ q' in 𝓝 q,
      (cyl_PresAt θ θ' g q' ↔ cyl_PresAt θ θ' g q) := by
    intro q
    refine cyl_eventually_presAt_iff θ θ' g hg q
      (Filter.Eventually.of_forall fun q' => ?_)
    exact cyl_exists_equiv g q' (hinj q')
  exact cyl_of_locally_const
    (fun t' => cyl_PresAt θ θ' g (s, t'))
    (fun t' => hslice.continuousAt.eventually (hloc (s, t')))
    (hr s) t

/-- The unit laws hold as soon as there are collars, units for empty manifolds, and an orientation
of the cylinder with the required properties. -/
theorem cyl_units_of_cyl
    (hcollar : Collar1.{u} n)
    (hempty : ∀ S : ClosedOrientedManifold.{u} n, IsEmpty S →
      ∃ C : Cobordism S S,
        (∀ S' (V : Cobordism S S'), C.IsGluing V V) ∧
          ∀ S' (V : Cobordism S' S), V.IsGluing C V)
    (hcyl : cyl_CylOrient.{u} n) :
    Units.{u} n :=
  cyl_units_of hcollar hempty cyl_shiftOrient hcyl

section CylAlg

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable {k : ℕ}

/-- Let `f` be a linear form which vanishes on every vector of the basis `e` except the last.
Replacing the last vector of `e` by `a` gives a family whose determinant, multiplied by the value
of `f` on the last vector, is `f a`. -/
theorem cylOr_det_update
    (e : Module.Basis (Fin (k + 1)) ℝ A)
    (f : A →ₗ[ℝ] ℝ) (hf : ∀ j : Fin k, f (e j.castSucc) = 0)
    (a : A) :
    e.det (Function.update e (Fin.last k) a) * f (e (Fin.last k)) =
      f a := by
  have hzero : ∀ j : Fin k,
      e.det (Function.update e (Fin.last k) (e j.castSucc)) = 0 := by
    intro j
    have hne : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
    refine e.det.map_eq_zero_of_eq _ ?_ hne
    simp
  let scaled : A →ₗ[ℝ] ℝ :=
    f (e (Fin.last k)) •
      e.det.toMultilinearMap.toLinearMap e (Fin.last k)
  have hscaled : scaled = f := by
    refine e.ext fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [scaled, MultilinearMap.toLinearMap_apply,
        Function.update_eq_self, Module.Basis.det_self]
    · intro j
      simp [scaled, MultilinearMap.toLinearMap_apply, hzero j, hf j]
  have hval := LinearMap.congr_fun hscaled a
  simpa [scaled, MultilinearMap.toLinearMap_apply, mul_comm] using hval

theorem cylOr_det_neg_last
    (e : Module.Basis (Fin (k + 1)) ℝ A) :
    e.det (Function.update e (Fin.last k) (-e (Fin.last k))) =
      -1 := by
  rw [← neg_one_smul ℝ (e (Fin.last k)), e.det.map_update_smul,
    Function.update_eq_self, e.det_self]
  simp

end CylAlg

/-- At each point `t` of `[0, 1]` the tangent vector `1` is different from zero. -/
theorem cylOr_one_ne (t : Icc (0 : ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
  intro hzero
  have hone := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t
  rw [hzero, map_zero] at hone
  exact zero_ne_one (α := ℝ) hone

/-- The basis of the tangent line of `[0, 1]` at `t` which consists of the vector `1`. -/
def cylOr_b1 (t : Icc (0 : ℝ) 1) :
    Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) t) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun _ => (1 : TangentSpace (𝓡∂ 1) t))
    (LinearIndependent.of_subsingleton
      (i := default) (cylOr_one_ne t))
    (by
      change 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
      simp)

theorem cylOr_b1_apply (t : Icc (0 : ℝ) 1) (j : Fin 1) :
    cylOr_b1 t j = 1 := by
  unfold cylOr_b1
  simp

def cylOr_Q {S : ClosedOrientedManifold.{u} n} {p : S}
    (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    Module.Basis (Fin (n + 1)) ℝ
      (TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) t) :=
  (b.prod <| cylOr_b1 t).reindex finSumFinEquiv

/-- The tangent space of the cylinder at `(p, t)`, as the product of the tangent spaces of the two
factors. -/
def cylOr_eqv {S : ClosedOrientedManifold.{u} n}
    (p : S) (t : Icc (0 : ℝ) 1) :
    (TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) t)
      ≃ₗ[ℝ] TangentSpace (𝓑 n) ((p, t) : S × Icc (0 : ℝ) 1) :=
  LinearEquiv.refl ℝ _

/-- The basis of the tangent space of the cylinder at `(p, t)` which consists of a basis `b` of the
tangent space at `p`, followed by the unit vector of the interval. -/
def cylOr_P {S : ClosedOrientedManifold.{u} n} {p : S}
    (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    Module.Basis (Fin (n + 1)) ℝ
      (TangentSpace (𝓑 n) ((p, t) : S × Icc (0 : ℝ) 1)) :=
  (cylOr_Q t b).map <| cylOr_eqv p t

theorem cylOr_P_castSucc
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p))
    (j : Fin n) :
    cylOr_P t b j.castSucc =
      ((b j, 0) : TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) t) := by
  have hleft := Module.Basis.prod_apply_inl_fst b (cylOr_b1 t) j
  have hright := Module.Basis.prod_apply_inl_snd b (cylOr_b1 t) j
  rw [cylOr_P, cylOr_Q, Module.Basis.map_apply, Module.Basis.reindex_apply]
  rw [finSumFinEquiv_symm_apply_castSucc]
  refine Prod.ext ?_ ?_
  exacts [hleft, hright]

theorem cylOr_P_last
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    cylOr_P t b (Fin.last n) =
      ((0, 1) : TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) t) := by
  have hleft := Module.Basis.prod_apply_inr_fst b (cylOr_b1 t) 0
  have hright :=
    (Module.Basis.prod_apply_inr_snd b (cylOr_b1 t) 0).trans (cylOr_b1_apply t 0)
  rw [cylOr_P, cylOr_Q, Module.Basis.map_apply, Module.Basis.reindex_apply]
  rw [finSumFinEquiv_symm_last]
  refine Prod.ext ?_ ?_
  exacts [hleft, hright]

theorem cylOr_Q_orient
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b b' : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    (cylOr_Q t b).orientation = (cylOr_Q t b').orientation ↔
      b.orientation = b'.orientation := by
  -- `L` carries `b'` to `b`, and `M` acts as `L` on the first factor and trivially on the second
  let L := b'.equiv b (Equiv.refl _)
  let M := L.prodCongr <| LinearEquiv.refl ℝ (TangentSpace (𝓡∂ 1) t)
  have hL : b'.map L = b := by
    ext i; simp [L]
  have hM : (cylOr_Q t b').map M = cylOr_Q t b := by
    ext i <;> refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [M, L, cylOr_Q]
  have hfin := Module.Finite.of_basis b
  have hfree := Module.Free.of_basis b
  have hfin₁ := Module.Finite.of_basis (cylOr_b1 t)
  have hfree₁ := Module.Free.of_basis (cylOr_b1 t)
  have hfinQ := Module.Finite.of_basis (cylOr_Q t b)
  have hdet :
      LinearMap.det (M : (TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) t) →ₗ[ℝ] _) =
        LinearMap.det (L : TangentSpace (𝓡 n) p →ₗ[ℝ] _) := by
    change LinearMap.det
      (LinearMap.prodMap
        (L : TangentSpace (𝓡 n) p →ₗ[ℝ] _)
        (LinearMap.id : TangentSpace (𝓡∂ 1) t →ₗ[ℝ] _)) = _
    rw [LinearMap.det_prodMap, LinearMap.det_id]
    exact mul_one _
  rw [← hM, ← hL]
  rw [Module.Basis.orientation_map, Module.Basis.orientation_map]
  rw [Orientation.map_eq_iff_det_pos _ _
      (by simp [Module.finrank_eq_card_basis (cylOr_Q t b)]),
    Orientation.map_eq_iff_det_pos _ _
      (by simp [Module.finrank_eq_card_basis b]), hdet]

theorem cylOr_P_orient
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b b' : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    (cylOr_P t b).orientation = (cylOr_P t b').orientation ↔
      b.orientation = b'.orientation := by
  unfold cylOr_P
  rw [Module.Basis.orientation_map, Module.Basis.orientation_map]
  rw [(Orientation.map _ _).injective.eq_iff]
  exact cylOr_Q_orient t b b'

/-- The basis of the tangent space at `p` which consists of the standard vectors of the model
space. -/
def cylOr_bstd {S : ClosedOrientedManifold.{u} n}
    (p : S) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
  EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis

open Classical in
/-- The product orientation at a point of the cylinder. A positive basis of the tangent space of
`S`, followed by the unit vector of the interval, is positive for it. -/
def cylOr_or
    (S : ClosedOrientedManifold.{u} n) (q : S × Icc (0 : ℝ) 1) :
    Orientation ℝ (TangentSpace (𝓑 n) q)
      (Fin (n + 1)) :=
  if (cylOr_bstd q.1).orientation = S.orientation.toFun q.1
  then (cylOr_P q.2 (cylOr_bstd q.1)).orientation
  else -(cylOr_P q.2 (cylOr_bstd q.1)).orientation

theorem cylOr_or_iff
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    (cylOr_P t b).orientation = cylOr_or S (p, t) ↔
      b.orientation = S.orientation.toFun p := by
  unfold cylOr_or
  split_ifs with hstd
  · rw [cylOr_P_orient, hstd]
  · have hneg :=
      ((cylOr_bstd p).orientation_eq_or_eq_neg (S.orientation.toFun p)).resolve_left
        fun h => hstd h.symm
    rw [cyl_neg_iff, cylOr_P_orient, hneg, cyl_neg_iff]

/-- The unit vector field of `[0, 1]` is continuous. -/
theorem cylOr_continuous_one :
    Continuous fun t : Icc (0 : ℝ) 1 =>
      (⟨t, 1⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)) := by
  -- the unit field of `[0, 1]` is the image of that of `ℝ` under the projection
  have himage : ∀ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1),
      tangentMapWithin 𝓘(ℝ) (𝓡∂ 1)
        (projIcc 0 1 zero_le_one) (Icc 0 1)
        ⟨r, (1 : TangentSpace 𝓘(ℝ) r)⟩ =
        ⟨projIcc 0 1 zero_le_one r, 1⟩ := by
    intro r hr
    simp only [tangentMapWithin]
    rw [mfderivWithin_projIcc_one hr]
  let ξ : Icc (0 : ℝ) 1 → TangentBundle 𝓘(ℝ) ℝ :=
    fun t => ⟨(t : ℝ), (1 : ℝ)⟩
  have hξ : Continuous ξ :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp <|
      continuous_subtype_val.prodMk continuous_const
  have htangent := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)
    (n := 1)).continuousOn_tangentMapWithin le_rfl
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one))
  have hfield := htangent.comp_continuous hξ (fun t => t.2)
  refine hfield.congr fun t => ?_
  change tangentMapWithin 𝓘(ℝ) (𝓡∂ 1)
    (projIcc 0 1 zero_le_one) (Icc 0 1)
    ⟨(t : ℝ), (1 : TangentSpace 𝓘(ℝ) (t : ℝ))⟩ = _
  rw [himage t t.2, projIcc_val]

theorem cylOr_aux {S : ClosedOrientedManifold.{u} n}
    (v : TangentBundle (𝓑 n) (S × Icc (0 : ℝ) 1))
    (q : S × Icc (0 : ℝ) 1) (w : TangentSpace (𝓑 n) q)
    (hv : v = ⟨q, w⟩) :
    v.proj = q ∧ w = v.2 := by
  subst hv
  exact ⟨rfl, rfl⟩

theorem cylOr_exists_frame
    (S : ClosedOrientedManifold.{u} n) (q₀ : S × Icc (0 : ℝ) 1) :
    ∃ N ∈ 𝓝 q₀,
      ∃ G : Fin (n + 1) → S × Icc (0 : ℝ) 1 →
          TangentBundle (𝓑 n) (S × Icc (0 : ℝ) 1),
        (∀ i, ContinuousOn (G i) N) ∧
          ∃ sg : Bool, ∀ q ∈ N,
            ∃ d : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) q),
              (∀ i, (G i q).proj = q ∧ d i = (G i q).2) ∧
                (d.orientation = cylOr_or S q ↔ sg) := by
  obtain ⟨N, hN, f, hf, sg, hbasis⟩ := S.orientation.exists_frame q₀.1
  let e := equivTangentBundleProd (𝓡 n) S (𝓡∂ 1) (Icc (0 : ℝ) 1)
  have he : Continuous e.symm := (contMDiff_equivTangentBundleProd_symm (n := 1)).continuous
  -- the zero vector fields on `S` and on the interval
  have hzS : Continuous fun p : S => (⟨p, 0⟩ : TangentBundle (𝓡 n) S) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
      (F := EuclideanSpace ℝ (Fin n))
      (E := fun p : S => TangentSpace (𝓡 n) p)
  have hzI : Continuous fun t : Icc (0 : ℝ) 1 =>
      (⟨t, 0⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
      (F := EuclideanSpace ℝ (Fin 1))
      (E := fun t : Icc (0 : ℝ) 1 => TangentSpace (𝓡∂ 1) t)
  -- the frame of the cylinder: first the frame of `S`, then the unit field
  let G : Fin (n + 1) → S × Icc (0 : ℝ) 1 →
      TangentBundle (𝓑 n) (S × Icc (0 : ℝ) 1) := fun i q =>
    Fin.lastCases
      (e.symm (⟨q.1, 0⟩, ⟨q.2, 1⟩))
      (fun l => e.symm (f l q.1, ⟨q.2, 0⟩))
      i
  have hG : ∀ i, ContinuousOn (G i) (Prod.fst ⁻¹' N) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [G, Fin.lastCases_last]
      have hpair := (hzS.comp continuous_fst).prodMk
        (cylOr_continuous_one.comp continuous_snd)
      exact (he.comp hpair).continuousOn
    · intro l
      simp only [G, Fin.lastCases_castSucc]
      exact he.comp_continuousOn <| ContinuousOn.prodMk
        ((hf l).comp continuousOn_fst (fun _ hq => hq))
        (hzI.comp continuous_snd).continuousOn
  refine ⟨Prod.fst ⁻¹' N, continuous_fst.continuousAt.preimage_mem_nhds hN,
    G, hG, sg, fun q hq => ?_⟩
  obtain ⟨b, hb, hsg⟩ := hbasis q.1 hq
  refine ⟨cylOr_P q.2 b, fun i => ?_,
    (cylOr_or_iff q.2 b).trans hsg⟩
  refine Fin.lastCases ?_ ?_ i
  · refine cylOr_aux _ q _ ?_
    simp only [G, Fin.lastCases_last]
    rw [cylOr_P_last]
    rfl
  · intro l
    refine cylOr_aux _ q _ ?_
    simp only [G, Fin.lastCases_castSucc]
    rw [cylOr_P_castSucc]
    obtain ⟨hproj, hsnd⟩ := hb l
    generalize f l q.1 = v at hproj hsnd
    obtain ⟨p, w⟩ := v
    cases hproj
    cases hsnd
    rfl

/-- The product orientation of the cylinder `S × [0, 1]`. -/
def cylOr_orient
    (S : ClosedOrientedManifold.{u} n) :
    TangentOrientation (𝓑 n) (S × Icc (0 : ℝ) 1) (n + 1) where
  toFun := cylOr_or S
  exists_frame := cylOr_exists_frame S

theorem cylOr_symm_val
    {w : EuclideanSpace ℝ (Fin 1)} (hw : w ∈ range (𝓡∂ 1)) :
    ((𝓡∂ 1).symm w).1 = w := by
  have hcoord : 0 ≤ w 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hw
    exact hw.out
  simp [modelWithCornersEuclideanHalfSpace, hcoord]

theorem cylOr_one_bot :
    WithLp.ofLp
      (show EuclideanSpace ℝ (Fin 1) from
        (1 : TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1))) 0 = 1 := by
  let c : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 1)
  have hnear : ∀ᶠ w : EuclideanSpace ℝ (Fin 1) in 𝓝 0, w 0 < 1 :=
    (c.continuous.tendsto 0).eventually (gt_mem_nhds (by simp))
  have horigin : (0 : EuclideanSpace ℝ (Fin 1)) ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  have hext : extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) =
      (IccLeftChart 0 1).extend (𝓡∂ 1) := by
    have hbot : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 := zero_lt_one
    rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top hbot]
  -- read in the left chart, the inclusion of the interval is the coordinate `c`
  have hderiv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⊥ c := by
    refine ⟨?_, ?_⟩
    · exact continuous_subtype_val.continuousAt
    simp only [writtenInExtChartAt, hext,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, CompTriple.comp_eq,
      IccLeftChart_extend_bot]
    refine c.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with w hlt hmem
      simp only [OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        Function.comp_apply, IccLeftChart_symm_apply]
      erw [cylOr_symm_val hmem]
      simp [min_eq_left hlt.le, c]
    · simp only [OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        Function.comp_apply, IccLeftChart_symm_apply]
      erw [cylOr_symm_val horigin]
      simp [c]
  have hone := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) ⊥
  rw [hderiv.mfderiv] at hone
  exact hone

theorem cylOr_one_top :
    WithLp.ofLp
      (show EuclideanSpace ℝ (Fin 1) from
        (1 : TangentSpace (𝓡∂ 1) (⊤ : Icc (0 : ℝ) 1))) 0 = -1 := by
  let c : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 1)
  have hnear : ∀ᶠ w : EuclideanSpace ℝ (Fin 1) in 𝓝 0, w 0 < 1 :=
    (c.continuous.tendsto 0).eventually (gt_mem_nhds (by simp))
  have horigin : (0 : EuclideanSpace ℝ (Fin 1)) ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  have hext : extChartAt (𝓡∂ 1) (⊤ : Icc (0 : ℝ) 1) =
      (IccRightChart 0 1).extend (𝓡∂ 1) := by
    rw [extChartAt,
      Icc_chartedSpaceChartAt_of_top_le le_rfl]
  -- read in the right chart, the inclusion of the interval is `1 - c`
  have hderiv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⊤ (-c) := by
    refine ⟨?_, ?_⟩
    · exact continuous_subtype_val.continuousAt
    simp only [writtenInExtChartAt, hext,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, CompTriple.comp_eq,
      IccRightChart_extend_top]
    refine (((hasFDerivWithinAt_const (1 : ℝ) _ _).sub
      c.hasFDerivWithinAt).congr_fderiv (zero_sub c)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with w hlt hmem
      simp only [OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        Function.comp_apply, IccRightChart_symm_apply]
      erw [cylOr_symm_val hmem]
      simp [c, hlt.le]
    · simp only [OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        Function.comp_apply, IccRightChart_symm_apply]
      erw [cylOr_symm_val horigin]
      simp [c]
  have hone := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) ⊤
  rw [hderiv.mfderiv] at hone
  exact neg_eq_iff_eq_neg.1 hone

theorem cylOr_mfderiv_end
    {Y : ClosedOrientedManifold.{u} n} (r : Icc (0 : ℝ) 1) (p : Y)
    (a : TangentSpace (𝓡 n) p) :
    mfderiv (𝓡 n) (𝓑 n) (fun p' : Y => (p', r)) p a =
      ((a, 0) : TangentSpace (𝓡 n) p × TangentSpace (𝓡∂ 1) r) := by
  have hincl := (hasMFDerivAt_id (I := 𝓡 n) p).prodMk
    (hasMFDerivAt_const (I := 𝓡 n) (I' := 𝓡∂ 1) r p)
  erw [hincl.mfderiv]
  rfl

/-- The linear form on the tangent space of the cylinder which gives the component of a vector
along the interval. -/
def cylOr_last
    {S : ClosedOrientedManifold.{u} n} (q : S × Icc (0 : ℝ) 1) :
    TangentSpace (𝓑 n) q →ₗ[ℝ] ℝ :=
  ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin 1))) :
    EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)

theorem cylOr_det_P
    {S : ClosedOrientedManifold.{u} n} {p : S} (t : Icc (0 : ℝ) 1)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p))
    (d : Module.Basis (Fin (n + 1)) ℝ
      (TangentSpace (𝓑 n) ((p, t) : S × Icc (0 : ℝ) 1)))
    (hd : ∀ j : Fin n, d j.castSucc = cylOr_P t b j.castSucc) :
    (cylOr_P t b).det d *
        WithLp.ofLp
          (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) t)) 0 =
      cylOr_last (p, t) (d (Fin.last n)) := by
  have hzero : ∀ j : Fin n,
      cylOr_last (p, t) (cylOr_P t b j.castSucc) = 0 := by
    intro j
    rw [cylOr_P_castSucc]
    exact rfl
  have hformula := cylOr_det_update (cylOr_P t b) (cylOr_last (p, t)) hzero
    (d (Fin.last n))
  -- the two bases agree except in the last vector
  have hfamily : ⇑d =
      Function.update (cylOr_P t b) (Fin.last n) (d (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, hd]
  rw [← hfamily, cylOr_P_last] at hformula
  exact hformula

theorem cylOr_hi
    (S : ClosedOrientedManifold.{u} n) :
    (cylOr_orient S).IsBoundaryOrientation
      (fun p : S => (p, (⊥ : Icc (0 : ℝ) 1)))
      fun p => -S.orientation.toFun p := by
  intro p d b hd hvec
  have hneg : ∀ o o' : Orientation ℝ
      (TangentSpace (𝓑 n) ((p, ⊥) : S × Icc (0 : ℝ) 1)) (Fin (n + 1)),
      -o = o' ↔ o = -o' := by
    intro o o'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact (neg_neg o).symm
    · subst h
      exact neg_neg o'
  have hfirst : ∀ j : Fin n, d j.castSucc = cylOr_P ⊥ b j.castSucc := by
    intro j
    rw [hd, cylOr_mfderiv_end, cylOr_P_castSucc]
  have hformula := cylOr_det_P ⊥ b d hfirst
  rw [cylOr_one_bot, mul_one] at hformula
  have hdet : (cylOr_P ⊥ b).det d < 0 := by
    rw [hformula]
    exact hvec
  -- at the lower end the unit field points into the cylinder
  have hor : d.orientation = -(cylOr_P ⊥ b).orientation :=
    ((cylOr_P ⊥ b).orientation_eq_or_eq_neg d.orientation).resolve_left fun h =>
      lt_asymm hdet ((Module.Basis.orientation_eq_iff_det_pos _ _).1 h.symm)
  change d.orientation = cylOr_or S (p, ⊥) ↔ _
  rw [hor]
  exact (hneg _ _).trans <| (cyl_neg_iff _ _).trans <|
    (not_congr (cylOr_or_iff ⊥ b)).trans (cyl_neg_iff _ _).symm

theorem cylOr_ho
    (S : ClosedOrientedManifold.{u} n) :
    (cylOr_orient S).IsBoundaryOrientation
      (fun p : S => (p, (⊤ : Icc (0 : ℝ) 1)))
      S.orientation.toFun := by
  intro p d b hd hvec
  have hfirst : ∀ j : Fin n, d j.castSucc = cylOr_P ⊤ b j.castSucc := by
    intro j
    rw [hd, cylOr_mfderiv_end, cylOr_P_castSucc]
  have hformula := cylOr_det_P ⊤ b d hfirst
  rw [cylOr_one_top] at hformula
  have hneg : cylOr_last (p, ⊤) (d (Fin.last n)) < 0 := hvec
  have hdet : 0 < (cylOr_P ⊤ b).det d := by linarith
  -- at the upper end the unit field points out of the cylinder
  have hor : d.orientation = (cylOr_P ⊤ b).orientation :=
    ((Module.Basis.orientation_eq_iff_det_pos _ _).2 hdet).symm
  change d.orientation = cylOr_or S (p, ⊤) ↔ _
  rw [hor]
  exact cylOr_or_iff ⊤ b

/-- If the two collar maps of the cylinder preserve orientations along the ends, then they do so on
the whole cylinder. -/
theorem cylOr_pres_of_ends
    {A B : ClosedOrientedManifold.{u} n} (V : Cobordism A B)
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (A × EuclideanHalfSpace 1) V.W ∞)
    (hk : IsCollar n V.inclIn k)
    (hbot : ∀ a, cyl_PresAt (cylOr_orient A) V.orientation
      (Cylinder.j₁ k) (a, ⊥))
    (htop : ∀ a, cyl_PresAt (cylOr_orient A).neg V.orientation
      (cyl_jf k) (a, ⊤)) :
    (cylOr_orient A).IsPreservedBy V.orientation
        (Cylinder.j₁ k) ∧
      (cylOr_orient A).neg.IsPreservedBy V.orientation (cyl_jf k) := by
  refine ⟨?_, ?_⟩
  · exact cyl_isPreservedBy_of_lines _ _ _
      (cyl_contMDiff_j₁ k hk.1) (cyl_injective_mfderiv_j₁ k hk.1) ⊥ hbot
  · exact cyl_isPreservedBy_of_lines _ _ _
      (cyl_contMDiff_jf k hk.1) (cyl_injective_mfderiv_jf k hk.1) ⊤ htop

/-- The unit laws follow from the existence of collars, provided the collar maps preserve the
orientation `cylOr_orient` of the cylinder. -/
theorem cylOr_units_of_pres
    (collars : Collar1.{u} n)
    (hpres : ∀ (A B : ClosedOrientedManifold.{u} n)
      (V : Cobordism A B) k, Nonempty A → IsCollar n V.inclIn k →
        (cylOr_orient A).IsPreservedBy V.orientation
            (Cylinder.j₁ k) ∧
          (cylOr_orient A).neg.IsPreservedBy V.orientation (cyl_jf k)) :
    Units.{u} n := by
  refine cyl_units_of_cyl collars (fun A hA => ?_) (fun A hA => ?_)
  · obtain ⟨E, -, hleft, hright⟩ := empty_units hA
    exact ⟨E, hleft, hright⟩
  · exact ⟨cylOr_orient A, cylOr_hi A, cylOr_ho A,
      fun B V k hk => hpres A B V k hA hk⟩

/-- The unit laws follow from the existence of collars, provided the collar maps preserve
orientations at the two ends of the cylinder. -/
theorem cylOr_units_of_ends
    (collars : Collar1.{u} n)
    (hends : ∀ (A B : ClosedOrientedManifold.{u} n)
      (V : Cobordism A B) k, Nonempty A → IsCollar n V.inclIn k →
        (∀ a, cyl_PresAt (cylOr_orient A) V.orientation
          (Cylinder.j₁ k) (a, ⊥)) ∧
        ∀ a, cyl_PresAt (cylOr_orient A).neg V.orientation
          (cyl_jf k) (a, ⊤)) :
    Units.{u} n := by
  refine cylOr_units_of_pres collars fun A B V k hA hk => ?_
  have hboth := hends A B V k hA hk
  exact cylOr_pres_of_ends V k hk hboth.1 hboth.2

/-- The last coordinate of a chart is nonnegative, and a point of the chart domain is interior
precisely when this coordinate is positive. -/
lemma cylEnd_inward_coord
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M] (a b : M)
    (hb : b ∈ (chartAt (ℍ n) a).source) :
    0 ≤ (extChartAt (𝓑 n) a b).2 0 ∧
      (b ∈ (𝓑 n).interior M ↔
        0 < (extChartAt (𝓑 n) a b).2 0) := by
  -- the interior of the model half-space
  have hhalf : interior {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0} =
      {v | 0 < v 0} := by
    have hopen := interior_range_modelWithCornersEuclideanHalfSpace 1
    rw [range_modelWithCornersEuclideanHalfSpace] at hopen
    exact hopen
  have hmodel : interior (range (𝓑 n)) =
      univ ×ˢ {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} := by
    have hfull := ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n)
    rw [ModelWithCorners.range_prod,
      interior_prod_eq, hfull, interior_univ,
      range_modelWithCornersEuclideanHalfSpace, hhalf]
  -- in any chart around `b`, the interior of the target is that of the model
  have htarget : ∀ e : OpenPartialHomeomorph M (ℍ n), b ∈ e.source →
      (e.extend (𝓑 n) b ∈ interior (e.extend (𝓑 n)).target ↔
        e.extend (𝓑 n) b ∈ interior (range (𝓑 n))) := by
    intro e he
    have hsrc : b ∈ (e.extend (𝓑 n)).source := by
      rw [e.extend_source]
      exact he
    have himg := (e.extend (𝓑 n)).map_source hsrc
    rw [e.extend_target] at himg
    rw [e.extend_target, interior_inter,
      (e.open_target.preimage (𝓑 n).continuous_symm).interior_eq,
      mem_inter_iff]
    exact ⟨fun h => h.2, fun h => ⟨himg.1, h⟩⟩
  -- being interior can be tested in the chart at `a`
  have hchange := (𝓑 n).mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (ℍ n) b) (chart_mem_atlas (ℍ n) a)
    (mem_chart_source (ℍ n) b) hb
  have hdom : b ∈ (extChartAt (𝓑 n) a).source := by simpa using hb
  have hrange : extChartAt (𝓑 n) a b ∈ range (𝓑 n) :=
    extChartAt_target_subset_range a
      ((extChartAt (𝓑 n) a).map_source hdom)
  rw [ModelWithCorners.range_prod,
    range_modelWithCornersEuclideanHalfSpace] at hrange
  refine ⟨hrange.2, ?_⟩
  rw [ModelWithCorners.interior, mem_ofPred_eq,
    ModelWithCorners.isInteriorPoint_iff]
  refine hchange.trans ((htarget _ hb).trans ?_)
  rw [hmodel]
  simp [extChartAt]

/-- A vector lies in the model half-space iff its last coordinate is nonnegative. -/
lemma cylEnd_mem_range
    (v : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1)) :
    v ∈ range (𝓑 n) ↔ 0 ≤ v.2 0 := by
  rw [ModelWithCorners.range_prod,
    ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n),
    range_modelWithCornersEuclideanHalfSpace]
  simp

/-- Let `g` be nonnegative near `a` with `g a = 0`. If the derivative of `g` at `a` does not
vanish, then it is positive on the inward normal of the chart at `a`. -/
lemma cylEnd_deriv_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M] {g : M → ℝ} {a : M}
    {D : (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ}
    (hg : HasMFDerivAt (𝓑 n) 𝓘(ℝ) g a D)
    (hga : g a = 0) (hev : ∀ᶠ b in 𝓝 a, 0 ≤ g b)
    (hD : D ≠ 0) :
    0 < D ((0 : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single 0 1) := by
  have hconvex : Convex ℝ (range (𝓑 n)) := by
    intro u hu v hv r t hr ht _
    rw [cylEnd_mem_range] at hu hv ⊢
    simp only [Prod.snd_add, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hr hu) (mul_nonneg ht hv)
  set q₀ := extChartAt (𝓑 n) a a
  have hq₀ : q₀ ∈ range (𝓑 n) :=
    extChartAt_target_subset_range a (mem_extChartAt_target a)
  have hcoord : 0 ≤ q₀.2 0 := (cylEnd_mem_range q₀).1 hq₀
  -- in the chart, `g` has a local minimum at `q₀`
  have hlocal : IsLocalMinOn
      (writtenInExtChartAt (𝓑 n) 𝓘(ℝ) a g) (range (𝓑 n)) q₀ := by
    rw [← map_extChartAt_symm_nhdsWithin_range
      (I := 𝓑 n) a, Filter.eventually_map] at hev
    filter_upwards [hev] with v hv
    simp only [writtenInExtChartAt,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_apply,
      id, q₀, extChartAt_to_inv, hga]
    exact hv
  -- hence `D` is nonnegative on vectors that stay in the half-space
  have hstay : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      0 ≤ q₀.2 0 + w.2 0 → 0 ≤ D w := by
    intro w hw
    have hend : q₀ + w ∈ range (𝓑 n) := by
      rw [cylEnd_mem_range]
      simpa using hw
    exact hlocal.hasFDerivWithinAt_nonneg hg.2
      (mem_posTangentConeAt_of_segment_subset
        (hconvex.segment_subset hq₀ hend))
  -- and it vanishes on vectors tangent to the boundary
  have hflat : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ D (u, 0) :=
    fun u => hstay (u, 0) (by simpa using hcoord)
  have htangent : ∀ u : EuclideanSpace ℝ (Fin n), D (u, 0) = 0 := by
    intro u
    have hflip : D (-u, 0) = - D (u, 0) := by
      rw [← map_neg]
      congr 1
      simp
    linarith [hflat u, hflat (-u)]
  have hnormal := hstay
    ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) (by simp; linarith)
  refine hnormal.lt_of_ne fun hzero =>
    hD (ContinuousLinearMap.ext fun w => ?_)
  have hdecomp : w = (w.1, 0) + (w.2 0) •
      ((0 : EuclideanSpace ℝ (Fin n)),
        EuclideanSpace.single 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i
    simp
  rw [hdecomp, map_add, map_smul, htangent, ← hzero]
  simp

/-- Collars of a boundary end point into the manifold: the derivative in the half-line direction
has positive last coordinate in the chart. -/
theorem cylEnd_inward
    {M : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M]
    {S : ClosedOrientedManifold.{u} n} {f : S → M}
    {k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) M ∞}
    (hk : IsCollar n f k) (s : S)
    (hs : f s ∈ (𝓑 n).boundary M) :
    0 < (mfderiv (𝓑 n) (𝓑 n) k (s, 0)
      ((0 : EuclideanSpace ℝ (Fin n)),
        EuclideanSpace.single 0 1)).2 0 := by
  have hks : k (s, 0) = f s := hk.2 s
  have hsrc : (s, (0 : EuclideanHalfSpace 1)) ∈ k.source :=
    eq_univ_iff_forall.1 hk.1 _
  have hsmooth := k.contMDiffOn_toFun _ hsrc
  have hkd : MDifferentiableAt (𝓑 n) (𝓑 n) k (s, 0) :=
    (hsmooth.contMDiffAt
      (k.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  -- the last coordinate, as a linear form
  let lastc : (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1)))
  have hchart : HasMFDerivAt (𝓑 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓑 n) (f s)) (k (s, 0))
      (ContinuousLinearMap.id ℝ _) := by
    rw [hks, ← mfderiv_extChartAt_self]
    exact (mdifferentiableAt_extChartAt
      (mem_chart_source (ℍ n) (f s))).hasMFDerivAt
  have hcoord :=
    (lastc.hasMFDerivAt (x := extChartAt (𝓑 n) (f s) (k (s, 0)))).comp
      (s, 0) (hchart.comp (s, 0) hkd.hasMFDerivAt)
  -- the coordinate vanishes at the boundary point
  have hvan : (extChartAt (𝓑 n) (f s) (k (s, 0))).2 0 = 0 := by
    have hself := cylEnd_inward_coord (n := n) (f s) (f s)
      (mem_chart_source _ _)
    rw [hks]
    refine le_antisymm (not_lt.1 fun hlt => ?_) hself.1
    exact ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint (f s)).1
      (hself.2.2 hlt) hs
  -- it is nonnegative nearby
  have hnear : ∀ᶠ q in 𝓝 (s, (0 : EuclideanHalfSpace 1)),
      0 ≤ (extChartAt (𝓑 n) (f s) (k q)).2 0 := by
    have hnhds : (chartAt (ℍ n) (f s)).source ∈ 𝓝 (k (s, 0)) := by
      rw [hks]
      exact (chartAt (ℍ n) (f s)).open_source.mem_nhds
        (mem_chart_source _ (f s))
    filter_upwards [hkd.continuousAt.preimage_mem_nhds hnhds] with q hq
    exact (cylEnd_inward_coord (n := n) (f s) (k q) hq).1
  have hresult := cylEnd_deriv_pos hcoord hvan hnear ?_
  · exact hresult
  · -- its derivative is nonzero, as that of the collar is onto
    intro hvanish
    have honto := (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (k.isLocalDiffeomorphAt (I := 𝓑 n) (J := 𝓑 n) (hx := hsrc))
      (by simp)).surjective
    obtain ⟨w, hw⟩ := honto
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    have happly := congrArg (fun T : _ →L[ℝ] ℝ => T w) hvanish
    have hlast : lastc (mfderiv (𝓑 n) (𝓑 n) k (s, 0) w) = 0 := happly
    erw [hw] at hlast
    simp [lastc] at hlast

/-- On vectors tangent to the end, a collar has the same derivative as the inclusion of the
end. -/
theorem cylEnd_collar_deriv
    {M : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M]
    {S : ClosedOrientedManifold.{u} n} {f : S → M}
    {k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) M ∞}
    (hk : IsCollar n f k) (s : S)
    (a : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓑 n) (𝓑 n) k (s, 0) (a, 0) =
      mfderiv (𝓡 n) (𝓑 n) f s a := by
  have hsrc : (s, (0 : EuclideanHalfSpace 1)) ∈ k.source :=
    eq_univ_iff_forall.1 hk.1 _
  have hsmooth := k.contMDiffOn_toFun _ hsrc
  have hkd : MDifferentiableAt (𝓑 n) (𝓑 n) k (s, 0) :=
    (hsmooth.contMDiffAt
      (k.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hslice : HasMFDerivAt (𝓡 n) (𝓑 n)
      (fun t : S => (t, (0 : EuclideanHalfSpace 1))) s ((ContinuousLinearMap.id ℝ _).prod 0) :=
    (hasMFDerivAt_id s).prodMk (hasMFDerivAt_const _ s)
  have hfactor : f = k ∘ fun t => (t, (0 : EuclideanHalfSpace 1)) :=
    funext fun t => (hk.2 t).symm
  have hchain := hkd.hasMFDerivAt.comp s hslice
  rw [← hfactor] at hchain
  rw [hchain.mfderiv]
  rfl

/-- The chain rule for the composite of a collar with a smooth map out of the manifold. -/
theorem cylEnd_comp_collar
    {M N : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    {S : ClosedOrientedManifold.{u} n} {f : S → M}
    {k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) M ∞}
    (hk : IsCollar n f k) {g : M → N}
    (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g) (s : S)
    (w : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓑 n) (𝓑 n) (g ∘ k) (s, 0) w =
      mfderiv (𝓑 n) (𝓑 n) g (k (s, 0))
        (mfderiv (𝓑 n) (𝓑 n) k (s, 0) w) := by
  have hsrc : (s, (0 : EuclideanHalfSpace 1)) ∈ k.source :=
    eq_univ_iff_forall.1 hk.1 _
  have hsmooth := k.contMDiffOn_toFun _ hsrc
  have hkd : MDifferentiableAt (𝓑 n) (𝓑 n) k (s, 0) :=
    (hsmooth.contMDiffAt
      (k.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓑 n) (𝓑 n) g (k (s, 0)) :=
    (hg _).mdifferentiableAt (by simp)
  rw [mfderiv_comp (s, 0) hgd hkd]
  rfl

/-- The coordinate of the half-line has the coordinate of `ℝ¹` as its derivative. -/
theorem cylEnd_mfderiv_tc
    (q : EuclideanHalfSpace 1) (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc q w = w 0 := by
  set coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hfactor : Cylinder.tc = coord ∘ extChartAt (𝓡∂ 1) q := by
    rw [extChartAt_self_eq]
    rfl
  rw [hfactor,
    mfderiv_comp q coord.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ q)),
    mfderiv_eq_fderiv, coord.fderiv, mfderiv_extChartAt_self]
  rfl

theorem cylEnd_dhi (r : Icc (0 : ℝ) 1) :
    WithLp.ofLp
      (show EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hi r 1) 0 = 1 := by
  have hdt : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hi r) :=
    Cylinder.contMDiff_tc.mdifferentiableAt (by simp)
  have hdh : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hi r :=
    cyl_contMDiff_hi.mdifferentiableAt (by simp)
  have hfactor : Cylinder.tc ∘ cyl_hi = Subtype.val := by
    funext t
    simp [cyl_hi, Cylinder.tc_hp, abs_of_nonneg t.2.1]
  have hderiv : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Cylinder.tc ∘ cyl_hi) r =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r := by
    rw [hfactor]
  rw [mfderiv_comp r hdt hdh] at hderiv
  have hunit := congrArg
    (fun T : TangentSpace (𝓡∂ 1) r →L[ℝ] ℝ => T 1) hderiv
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hi r)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hi r 1) =
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r 1 at hunit
  rw [mfderiv_subtypeVal_Icc_one] at hunit
  exact (cylEnd_mfderiv_tc (cyl_hi r) _).symm.trans hunit

theorem cylEnd_dhf (r : Icc (0 : ℝ) 1) :
    WithLp.ofLp
      (show EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hf r 1) 0 = -1 := by
  have hdt : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hf r) :=
    Cylinder.contMDiff_tc.mdifferentiableAt (by simp)
  have hdh : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hf r :=
    cyl_contMDiff_hf.mdifferentiableAt (by simp)
  have hdv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r :=
    (contMDiff_subtypeVal_Icc (n := 1) r).mdifferentiableAt one_ne_zero
  have hreflect : DifferentiableAt ℝ (fun x : ℝ => 1 - x) (r : ℝ) := by
    fun_prop
  have hfactor : Cylinder.tc ∘ cyl_hf =
      (fun x : ℝ => 1 - x) ∘ Subtype.val := by
    funext t
    simp [cyl_tc_hf]
  have hderiv : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Cylinder.tc ∘ cyl_hf) r =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) ((fun x : ℝ => 1 - x) ∘ Subtype.val) r := by
    rw [hfactor]
  rw [mfderiv_comp r hdt hdh,
    mfderiv_comp r hreflect.mdifferentiableAt hdv,
    mfderiv_eq_fderiv, fderiv_const_sub, fderiv_fun_id] at hderiv
  have hunit := congrArg
    (fun T : TangentSpace (𝓡∂ 1) r →L[ℝ] ℝ => T 1) hderiv
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (cyl_hf r)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hf r 1) =
    -(mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r 1) at hunit
  rw [mfderiv_subtypeVal_Icc_one] at hunit
  exact (cylEnd_mfderiv_tc (cyl_hf r) _).symm.trans hunit

/-- Every vector of `ℝ¹` is its coordinate times the unit vector. -/
theorem cylEnd_eq_smul
    (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp

theorem cylEnd_dj₁
    {S : ClosedOrientedManifold.{u} n}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) N ∞)
    (hk : k.source = univ)
    (z : S × Icc (0 : ℝ) 1)
    (w : TangentSpace (𝓑 n) z) :
    mfderiv (𝓑 n) (𝓑 n) (Cylinder.j₁ k) z w =
      mfderiv (𝓑 n) (𝓑 n) k (z.1, cyl_hi z.2)
        (w.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hi z.2 w.2) := by
  have hhi : ∀ r : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hi r :=
    fun _ => cyl_contMDiff_hi.mdifferentiableAt (by simp)
  have hpr : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      (Prod.snd : S × Icc (0 : ℝ) 1 → _) z := mdifferentiableAt_snd
  have hprod : mfderiv (𝓑 n) (𝓑 n) (cyl_G S) z =
      (mfderiv (𝓑 n) (𝓡 n) Prod.fst z).prod
        (mfderiv (𝓑 n) (𝓡∂ 1)
          (cyl_hi ∘ (Prod.snd : S × Icc (0 : ℝ) 1 → _)) z) :=
    mfderiv_prodMk mdifferentiableAt_fst ((hhi _).comp z hpr)
  rw [mfderiv_comp z (hhi _) hpr, mfderiv_fst, mfderiv_snd] at hprod
  rw [cyl_j₁_eq,
    mfderiv_comp z (k.mdifferentiableAt (by simp) (by simp [hk]))
      ((cyl_contMDiff_G S).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, hprod]
  rfl

theorem cylEnd_djf
    {S : ClosedOrientedManifold.{u} n}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) N ∞)
    (hk : k.source = univ)
    (z : S × Icc (0 : ℝ) 1)
    (w : TangentSpace (𝓑 n) z) :
    mfderiv (𝓑 n) (𝓑 n) (cyl_jf k) z w =
      mfderiv (𝓑 n) (𝓑 n) k (z.1, cyl_hf z.2)
        (w.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hf z.2 w.2) := by
  set G : S × Icc (0 : ℝ) 1 → S × EuclideanHalfSpace 1 :=
    fun p => (p.1, cyl_hf p.2)
  have hfactor : cyl_jf k = k ∘ G := rfl
  have hG : ContMDiff (𝓑 n) (𝓑 n) ∞ G := fun p =>
    ContMDiffAt.prodMk
      (contMDiffAt_fst : ContMDiffAt (𝓑 n) (𝓡 n) ∞ Prod.fst p)
      ((cyl_contMDiff_hf p.2).comp p
        (contMDiffAt_snd : ContMDiffAt (𝓑 n) (𝓡∂ 1) ∞ Prod.snd p))
  have hhf : ∀ r : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cyl_hf r :=
    fun _ => cyl_contMDiff_hf.mdifferentiableAt (by simp)
  have hpr : MDifferentiableAt (𝓑 n) (𝓡∂ 1)
      (Prod.snd : S × Icc (0 : ℝ) 1 → _) z := mdifferentiableAt_snd
  have hprod : mfderiv (𝓑 n) (𝓑 n) G z =
      (mfderiv (𝓑 n) (𝓡 n) Prod.fst z).prod
        (mfderiv (𝓑 n) (𝓡∂ 1)
          (cyl_hf ∘ (Prod.snd : S × Icc (0 : ℝ) 1 → _)) z) :=
    mfderiv_prodMk mdifferentiableAt_fst ((hhf _).comp z hpr)
  rw [mfderiv_comp z (hhf _) hpr, mfderiv_fst, mfderiv_snd] at hprod
  rw [hfactor,
    mfderiv_comp z (k.mdifferentiableAt (by simp) (by simp [hk]))
      (hG.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, hprod]
  rfl

theorem cylEnd_or_congr
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    (ori : TangentOrientation (𝓑 n) N (n + 1))
    {a b : N} (hab : a = b)
    (θ : Orientation ℝ (TangentSpace (𝓑 n) a) (Fin (n + 1))) :
    θ = ori.toFun a ↔ θ = ori.toFun b := by
  subst hab
  rfl

/-- To see that a map with injective derivative preserves the orientation at a point, it is
enough to compare the orientations of a single basis and of its image. -/
theorem cylEnd_presAt_of_basis
    {S : ClosedOrientedManifold.{u} n}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    (ori : TangentOrientation (𝓑 n)
      (S × Icc (0 : ℝ) 1) (n + 1))
    (ori' : TangentOrientation (𝓑 n) N (n + 1))
    (g : S × Icc (0 : ℝ) 1 → N)
    (z : S × Icc (0 : ℝ) 1)
    (hinj : Function.Injective (mfderiv (𝓑 n) (𝓑 n) g z))
    (β : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) z))
    (β' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (g z)))
    (hβ : ∀ j, β' j = mfderiv (𝓑 n) (𝓑 n) g z (β j))
    (hiff : β.orientation = ori.toFun z ↔
      β'.orientation = ori'.toFun (g z)) :
    cyl_PresAt ori ori' g z := by
  obtain ⟨L, hL⟩ := cyl_exists_equiv g z hinj
  rw [cyl_presAt_iff ori ori' g z L hL]
  have hmapped : β' = β.map L := by
    ext j
    simp [hβ, hL]
  subst hmapped
  rw [Module.Basis.orientation_map] at hiff
  by_cases hsame : β.orientation = ori.toFun z
  · rw [← hsame]
    exact hiff.1 hsame
  · have hrev := (β.orientation_eq_or_eq_neg (ori.toFun z)).resolve_left
      fun heq => hsame heq.symm
    have hrev' : (β.map L).orientation = -ori'.toFun (g z) := by
      refine (cyl_neg_iff _ _).2 ?_
      rw [Module.Basis.orientation_map]
      exact fun heq => hsame (hiff.2 heq)
    rw [hrev, Orientation.map_neg, ← Module.Basis.orientation_map, hrev']
    exact neg_neg (ori'.toFun (g z))

theorem cylEnd_hi_bot :
    cyl_hi (⊥ : Icc (0 : ℝ) 1) = 0 :=
  Cylinder.hp_zero

theorem cylEnd_hf_top :
    cyl_hf (⊤ : Icc (0 : ℝ) 1) = 0 := by
  change hp (1 - (1 : ℝ)) = 0
  exact (congrArg hp (sub_self (1 : ℝ))).trans Cylinder.hp_zero

/-- On vectors `(0, v)` along the half-line, the last coordinate of the derivative of the collar
is `v 0` times its value on the unit vector. -/
theorem cylEnd_coord
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    {S : ClosedOrientedManifold.{u} n}
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) N ∞)
    (s : S) (v : EuclideanSpace ℝ (Fin 1)) :
    WithLp.ofLp
        (mfderiv (𝓑 n) (𝓑 n) k (s, 0)
          ((0 : EuclideanSpace ℝ (Fin n)), v)).2 0 =
      v 0 *
        WithLp.ofLp
          (mfderiv (𝓑 n) (𝓑 n) k (s, 0)
            ((0 : EuclideanSpace ℝ (Fin n)),
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).2 0 := by
  have hv : ((0 : EuclideanSpace ℝ (Fin n)), v) =
      v 0 • ((0 : EuclideanSpace ℝ (Fin n)),
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    rw [Prod.smul_mk, ← cylEnd_eq_smul v, smul_zero]
  rw [hv]
  erw [ContinuousLinearMap.map_smul]
  rfl

/-- The derivative of a collar sends vectors leaving the half-line to vectors leaving the
manifold through the end. -/
theorem cylEnd_out
    {N : Type u} [TopologicalSpace N] [ChartedSpace (ℍ n) N]
    [IsManifold (𝓑 n) ∞ N]
    {S : ClosedOrientedManifold.{u} n} {f : S → N}
    {k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) N ∞}
    (hk : IsCollar n f k) (s : S)
    (hs : f s ∈ (𝓑 n).boundary N)
    (w : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin 1))
    (hfst : w.1 = 0)
    (hsnd : WithLp.ofLp w.2 0 < 0) :
    WithLp.ofLp
      (mfderiv (𝓑 n) (𝓑 n) k (s, 0) w).2 0 < 0 := by
  have hunit := cylEnd_inward hk s hs
  rcases w with ⟨p, q⟩
  obtain rfl : p = 0 := hfst
  rw [cylEnd_coord]
  exact mul_neg_of_neg_of_pos hsnd hunit

/-- At the incoming end of the cylinder, the map into the collar respects orientations. -/
theorem cylEnd_pres_bot
    {S S₁ : ClosedOrientedManifold.{u} n}
    (V : Cobordism S S₁)
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) V.W ∞)
    (hk : IsCollar n V.inclIn k) (s : S) :
    cyl_PresAt (cylOr_orient S) V.orientation
      (Cylinder.j₁ k) (s, ⊥) := by
  set z : S × Icc (0 : ℝ) 1 := (s, ⊥)
  have hs : V.inclIn s ∈ (𝓑 n).boundary V.W :=
    V.range_union ▸ Or.inl ⟨s, rfl⟩
  have hinj := cyl_injective_mfderiv_j₁ k hk.1 z
  -- the product basis, with its last vector reversed so that it points outward
  let ε := cylOr_bstd s
  let flip : Fin (n + 1) → ℝˣ := fun j => if j = Fin.last n then -1 else 1
  let β := (cylOr_P (⊥ : Icc (0 : ℝ) 1) ε).unitsSMul flip
  have hβinit : ∀ j : Fin n, β j.castSucc = cylOr_P ⊥ ε j.castSucc := fun j => by
    simp [β, flip, Module.Basis.unitsSMul_apply, (Fin.castSucc_lt_last j).ne]
  have hβlast : β (Fin.last n) = -cylOr_P ⊥ ε (Fin.last n) := by
    simp [β, flip, Module.Basis.unitsSMul_apply]
  have hβfst : (β (Fin.last n)).1 = 0 := by
    rw [hβlast, cylOr_P_last]
    exact neg_zero
  have hβsnd : (β (Fin.last n)).2 =
      -(1 : TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)) := by
    rw [hβlast, cylOr_P_last]
    rfl
  -- its image under the derivative
  obtain ⟨L, hL⟩ := cyl_exists_equiv (Cylinder.j₁ k) z hinj
  let β' := β.map L
  have hβ' : ∀ j, β' j = mfderiv (𝓑 n) (𝓑 n) (Cylinder.j₁ k) z (β j) :=
    fun j => by simp [β', hL]
  have hd : ∀ w : TangentSpace (𝓑 n) z,
      mfderiv (𝓑 n) (𝓑 n) (Cylinder.j₁ k) z w =
        mfderiv (𝓑 n) (𝓑 n) k (s, 0)
          (w.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hi ⊥ w.2) := by
    intro w
    rw [cylEnd_dj₁ k hk.1]
    rw [show z.1 = s from rfl, show z.2 = ⊥ from rfl,
      cylEnd_hi_bot]
  refine cylEnd_presAt_of_basis _ _ _ z hinj β β' hβ' ?_
  have hcyl := cylOr_hi S s β ε
    (fun j => by rw [hβinit, cylOr_mfderiv_end, cylOr_P_castSucc]) (by
    rw [hβsnd]
    have hpos := cylOr_one_bot
    change -WithLp.ofLp (show EuclideanSpace ℝ (Fin 1) from (1 :
      TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1))) 0 < 0
    linarith)
  have hcob := V.isBoundaryOrientation_in s β' ε (fun j => by
      erw [hβ', hd]
      rw [hβinit, cylOr_P_castSucc]
      simp only [map_zero]
      exact cylEnd_collar_deriv hk s (ε j)) (by
      erw [hβ', hd]
      refine cylEnd_out hk s hs _ hβfst ?_
      change WithLp.ofLp (show EuclideanSpace ℝ (Fin 1) from mfderiv
        (𝓡∂ 1) (𝓡∂ 1) cyl_hi ⊥ (β (Fin.last n)).2) 0 < 0
      rw [hβsnd, map_neg]
      have hpos := cylEnd_dhi ⊥
      change -WithLp.ofLp (show EuclideanSpace ℝ (Fin 1) from mfderiv
        (𝓡∂ 1) (𝓡∂ 1) cyl_hi ⊥ 1) 0 < 0
      linarith)
  rw [cylEnd_or_congr V.orientation (Cylinder.j₁_bot V hk s)]
  exact hcyl.trans hcob.symm

/-- At the outgoing end of the cylinder, the flipped map into the collar respects orientations,
once the orientation of the cylinder is reversed. -/
theorem cylEnd_pres_top
    {S S₁ : ClosedOrientedManifold.{u} n}
    (V : Cobordism S S₁)
    (k : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (S × EuclideanHalfSpace 1) V.W ∞)
    (hk : IsCollar n V.inclIn k) (s : S) :
    cyl_PresAt (cylOr_orient S).neg V.orientation
      (cyl_jf k) (s, ⊤) := by
  set z : S × Icc (0 : ℝ) 1 := (s, ⊤)
  have hs : V.inclIn s ∈ (𝓑 n).boundary V.W :=
    V.range_union ▸ Or.inl ⟨s, rfl⟩
  have hinj := cyl_injective_mfderiv_jf k hk.1 z
  have hend : cyl_jf k z = V.inclIn s := by
    change k (s, cyl_hf ⊤) = _
    rw [cylEnd_hf_top, hk.2]
  -- here the last vector of the product basis already points outward
  let ε := cylOr_bstd s
  let β := cylOr_P (⊤ : Icc (0 : ℝ) 1) ε
  have hβinit : ∀ j : Fin n, β j.castSucc = cylOr_P ⊤ ε j.castSucc := fun _ => rfl
  have hβlast : β (Fin.last n) = cylOr_P ⊤ ε (Fin.last n) := rfl
  have hβfst : (β (Fin.last n)).1 = 0 := by
    rw [hβlast, cylOr_P_last]
    rfl
  have hβsnd : (β (Fin.last n)).2 =
      (1 : TangentSpace (𝓡∂ 1) (⊤ : Icc (0 : ℝ) 1)) := by
    rw [hβlast, cylOr_P_last]
  obtain ⟨L, hL⟩ := cyl_exists_equiv (cyl_jf k) z hinj
  let β' := β.map L
  have hβ' : ∀ j, β' j = mfderiv (𝓑 n) (𝓑 n) (cyl_jf k) z (β j) :=
    fun j => by simp [β', hL]
  have hd : ∀ w : TangentSpace (𝓑 n) z,
      mfderiv (𝓑 n) (𝓑 n) (cyl_jf k) z w =
        mfderiv (𝓑 n) (𝓑 n) k (s, 0)
          (w.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) cyl_hf ⊤ w.2) := by
    intro w
    rw [cylEnd_djf k hk.1]
    rw [show z.1 = s from rfl, show z.2 = ⊤ from rfl,
      cylEnd_hf_top]
  refine cylEnd_presAt_of_basis _ _ _ z hinj β β' hβ' ?_
  have hcyl := cylOr_ho S s β ε
    (fun j => by rw [hβinit, cylOr_mfderiv_end, cylOr_P_castSucc]) (by
    rw [hβsnd]
    have hpos := cylOr_one_top
    linarith)
  have hcob := V.isBoundaryOrientation_in s β' ε (fun j => by
      erw [hβ', hd]
      rw [hβinit, cylOr_P_castSucc]
      simp only [map_zero]
      exact cylEnd_collar_deriv hk s (ε j)) (by
      erw [hβ', hd]
      refine cylEnd_out hk s hs _ hβfst ?_
      change WithLp.ofLp (show EuclideanSpace ℝ (Fin 1) from mfderiv
        (𝓡∂ 1) (𝓡∂ 1) cyl_hf ⊤ (β (Fin.last n)).2) 0 < 0
      rw [hβsnd]
      have hneg := cylEnd_dhf ⊤
      linarith)
  rw [cylEnd_or_congr V.orientation hend]
  change β.orientation = -cylOr_or S z ↔ _
  rw [cyl_neg_iff]
  change ¬ β.orientation = (cylOr_orient S).toFun z ↔ _
  rw [hcyl, ← cyl_neg_iff]
  exact hcob.symm

/-- Given collars, cylinders are units for the composition of cobordisms: the orientations are
checked at the two ends. -/
theorem cylEnd_units
    (hcollar : Collar1.{u} n) :
    Units.{u} n :=
  cylOr_units_of_ends hcollar fun _ _ V k _ hk =>
    ⟨cylEnd_pres_bot V k hk, cylEnd_pres_top V k hk⟩

/-- The existence of collars implies the unit laws of the cobordism category. -/
theorem units
    (hcollar : Collar1.{u} n) :
    Units.{u} n :=
  cylEnd_units hcollar

end BordismConstruction
