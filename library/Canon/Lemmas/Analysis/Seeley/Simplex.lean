/-
Smooth maps on a closed simplex extend smoothly near each of its points.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Triangulation.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Seeley's extension theorem: corners and simplices

Seeley's theorem extends a smooth map across the boundary of a half-space, with parameters in a
closed convex set.  Used once for every coordinate, it extends a smooth map on a corner, the set of
the points with some coordinates non-negative, to the whole space.  Near each of its points a closed
face of the standard simplex is, in its plane, a corner: so a map that is smooth within the closed
face near a point agrees there with a smooth map on the whole space.

## Main results

* `SeeleyExtension.exists_contDiff_extension_corner`: extension from a corner.
* `SeeleyExtension.exists_contDiff_extension_closedFace`: extension from a closed face near a point.
-/

open Set AbstractSimplicialComplex
open scoped ContDiff Topology

universe u

namespace SeeleyExtension

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Seeley's extension theorem** for a corner: a map that is smooth on the set of the points whose
coordinates in `J` are non-negative agrees there with a smooth map on the whole space. -/
theorem exists_contDiff_extension_corner {ι : Type u} [Fintype ι] (J : Finset ι) {h : (ι → ℝ) → V}
    (hh : ContDiffOn ℝ ∞ h ((J : Set ι).pi fun _ => Ici 0)) :
    ∃ g : (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ x ∈ (J : Set ι).pi fun _ => Ici (0 : ℝ), g x = h x := by
  classical
  induction J using Finset.induction_on generalizing h with
  | empty => exact ⟨h, contDiffOn_univ.1 (by simpa using hh), fun _ _ => rfl⟩
  | insert j J hj ih =>
    have hu : ContDiff ℝ ∞ fun q : (ι → ℝ) × ℝ => Function.update q.1 j q.2 := by
      refine contDiff_pi.2 fun i => ?_
      rcases eq_or_ne i j with rfl | hi
      · simpa using contDiff_snd
      · simp only [Function.update_of_ne hi]
        exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
    obtain ⟨G, hG, hGh⟩ := exists_contDiffOn_extension_Ici
      (S := (J : Set ι).pi fun _ => Ici (0 : ℝ)) (convex_pi fun _ _ => convex_Ici 0)
      ⟨fun _ => 1, by rw [interior_pi_set J.finite_toSet]; simp [mem_pi]⟩
      (isClosed_set_pi fun _ _ => isClosed_Ici) 0
      (f := fun q : (ι → ℝ) × ℝ => h (Function.update q.1 j q.2))
      (hh.comp hu.contDiffOn fun q hq i hi => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using hq.2
        · simpa [Function.update_of_ne hij] using
            hq.1 i ((Finset.mem_insert.1 (Finset.mem_coe.1 hi)).resolve_left hij))
    obtain ⟨g, hg, hgG⟩ := ih (h := fun x => G (x, x j))
      (hG.comp (contDiff_id.prodMk (contDiff_apply ℝ ℝ j)).contDiffOn fun x hx => ⟨hx, mem_univ _⟩)
    refine ⟨g, hg, fun x hx => ?_⟩
    have hxJ : x ∈ (J : Set ι).pi fun _ => Ici (0 : ℝ) := fun i hi =>
      hx i (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hi)))
    rw [hgG x hxJ, hGh x hxJ (x j) (hx j (by simp)), Function.update_eq_self]

/-- **Smooth maps on a closed simplex.** A map that is smooth within a closed face of the standard
simplex near one of its points agrees on the face, near this point, with a smooth map on the whole
space. -/
theorem exists_contDiff_extension_closedFace {ι : Type} [Fintype ι] {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ closedFace s) {f : (ι → ℝ) → V} {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 x)
    (hf : ContDiffOn ℝ ∞ f (closedFace s ∩ U)) :
    ∃ g : (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, y ∈ closedFace s → g y = f y := by
  classical
  wlog hUo : IsOpen U generalizing U
  · obtain ⟨U', hU', ho, hxU'⟩ := mem_nhds_iff.1 hU
    exact this (ho.mem_nhds hxU') (hf.mono (inter_subset_inter_right _ hU')) ho
  -- a vertex `i₀` at which `x` is positive; its coordinate is eliminated
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
    rw [hx.1.2] at this
    exact absurd this (by norm_num)
  have hs : i₀ ∈ s := by_contra fun h => hi₀.ne' (hx.2 i₀ h)
  -- the projection to the plane of the face
  let p : (ι → ℝ) → ι → ℝ := fun z i =>
    if i = i₀ then 1 - ∑ k ∈ s.erase i₀, z k else if i ∈ s then z i else 0
  have hp : ContDiff ℝ ∞ p := by
    refine contDiff_pi.2 fun i => ?_
    by_cases h : i = i₀
    · simp only [p, if_pos h]
      exact contDiff_const.sub (ContDiff.sum fun k _ => contDiff_apply ℝ ℝ k)
    · by_cases h' : i ∈ s
      · simpa only [p, if_neg h, if_pos h'] using contDiff_apply ℝ ℝ i
      · simpa only [p, if_neg h, if_neg h'] using contDiff_const
  have hps : ∀ z, ∑ i, p z i = 1 := fun z => by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
      simp [p, hi, show i ≠ i₀ from fun h => hi (h ▸ hs)], ← Finset.add_sum_erase s _ hs]
    have : ∑ i ∈ s.erase i₀, p z i = ∑ i ∈ s.erase i₀, z i := Finset.sum_congr rfl fun i hi => by
      simp [p, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 hi).2]
    rw [this]
    simp [p]
  have hpz : ∀ z ∈ closedFace s, p z = z := fun z hz => by
    funext i
    by_cases h : i = i₀
    · have h1 : ∑ k ∈ s, z k = 1 :=
        (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz.2 i hi).trans hz.1.2
      rw [← Finset.add_sum_erase s _ hs] at h1
      rw [show p z i = 1 - ∑ k ∈ s.erase i₀, z k from if_pos h, h]
      linarith
    · by_cases h' : i ∈ s
      · simp [p, h, h']
      · simp [p, h, h', hz.2 i h']
  -- the same spaces in the universe of `V`
  let L : (ι → ℝ) → ULift.{u} ι → ℝ := fun z k => z k.down
  let q : (ULift.{u} ι → ℝ) → ι → ℝ := fun w => p fun i => w ⟨i⟩
  have hL : ContDiff ℝ ∞ L := contDiff_pi.2 fun k => contDiff_apply ℝ ℝ k.down
  have hq : ContDiff ℝ ∞ q := hp.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _)
  let J : Finset (ULift.{u} ι) := Finset.univ.filter fun k => k.down ∈ s ∧ x k.down = 0
  let C : Set (ULift.{u} ι → ℝ) := (J : Set (ULift.{u} ι)).pi fun _ => Ici 0
  let N : Set (ULift.{u} ι → ℝ) := ({k : ULift.{u} ι | 0 < x k.down}.pi fun _ => Ioi 0) ∩
    {w | ∑ k ∈ s.erase i₀, w ⟨k⟩ < 1} ∩ q ⁻¹' U
  have hN : IsOpen N := ((isOpen_set_pi (toFinite _) fun _ _ => isOpen_Ioi).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter (hUo.preimage hq.continuous)
  have hxN : L x ∈ N := by
    refine ⟨⟨fun k hk => hk, ?_⟩, ?_⟩
    · have h1 : ∑ k ∈ s, x k = 1 :=
        (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2
      rw [← Finset.add_sum_erase s _ hs] at h1
      show ∑ k ∈ s.erase i₀, x k < 1
      linarith
    · show p x ∈ U
      rw [hpz x hx]
      exact mem_of_mem_nhds hU
  have hqN : ∀ w ∈ C ∩ N, q w ∈ closedFace s ∩ U := fun w hw => by
    refine ⟨⟨⟨fun i => ?_, hps _⟩, fun i hi => ?_⟩, hw.2.2⟩
    · by_cases h : i = i₀
      · simp only [q, p, if_pos h]
        exact (sub_pos.2 hw.2.1.2).le
      · by_cases h' : i ∈ s
        · simp only [q, p, if_neg h, if_pos h']
          rcases (hx.1.1 i).eq_or_lt with h0 | h0
          · exact hw.1 ⟨i⟩ (by simp [J, h', ← h0])
          · exact (hw.2.1.1 ⟨i⟩ h0).le
        · simp [q, p, h, h']
    · simp [q, p, hi, show i ≠ i₀ from fun h => hi (h ▸ hs)]
  -- cut off near the point and extend from the corner
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN (L x) hxN
  let φ : ContDiffBump (L x) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hH : ContDiffOn ℝ ∞ (fun w => φ w • f (q w)) C := fun w hw => by
    by_cases hwN : w ∈ N
    · exact (φ.contDiff.contDiffWithinAt.smul ((hf (q w) (hqN w ⟨hw, hwN⟩)).comp w
        hq.contDiffWithinAt hqN)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin C (hN.mem_nhds hwN))
    · have h0 : w ∉ tsupport φ := fun h => hwN (hball (by
        rw [φ.tsupport_eq] at h
        exact Metric.closedBall_subset_ball (show ε / 2 < ε by linarith) h))
      have h1 : (fun w => φ w • f (q w)) =ᶠ[𝓝 w] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 h0).mono fun z hz => by simp [hz]
      exact (contDiffAt_const.congr_of_eventuallyEq h1).contDiffWithinAt
  obtain ⟨g, hg, hgH⟩ := exists_contDiff_extension_corner J hH
  refine ⟨g ∘ L, hg.comp hL, ?_⟩
  filter_upwards [(hL.continuous.tendsto x).eventually φ.eventuallyEq_one] with y hy hys
  show g (L y) = f y
  rw [hgH (L y) fun k _ => hys.1.1 k.down, show φ (L y) = 1 from hy,
    show q (L y) = y from hpz y hys, one_smul]

end SeeleyExtension
