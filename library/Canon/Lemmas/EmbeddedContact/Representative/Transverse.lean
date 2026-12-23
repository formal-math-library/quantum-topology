/-
Compact surfaces in `[-1, 1] × M` are made transverse.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Representative.Basic

/-!
# Transverse representatives

Two compact surfaces in `[-1, 1] × M` that do not meet near their boundaries become transverse after
a small homotopy of one of them that keeps it fixed near the boundary.

## Main results

* `EmbeddedContact.Parametrisation.IsRim.eventually_mem`: a surface near a boundary circle.
* `EmbeddedContact.IsBoundedSurface.exists_transverseOn`: the homotopy.
-/

universe u

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {S S' : Parametrisation M}

/-- Near a boundary circle a surface is close to the orbit there. -/
theorem Parametrisation.IsRim.eventually_mem {p : S.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    (h : S.IsRim α p σ C m) {N : Set (ℝ × M)} (hN : N ∈ 𝓝ˢ ({((σ : ℤ) : ℝ)} ×ˢ C)) :
    ∀ᶠ z in 𝓝[≠] p, S.map z ∈ N := by
  obtain ⟨-, γ, T, c, δ, F, -, rfl, hδ, hF, hper, hF0, hS⟩ := h
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, F (r, t) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun r t => F (r, t) ∈ N)
      fun t _ => (hF.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨neg_lt_zero.2 hδ, hδ⟩, mem_univ t⟩)).preimage_mem_nhds
          (mem_nhdsSet_iff_forall.1 hN _ (by simp [(hF0 t).1]))
  refine eventually_nhdsWithin_iff.2 (Parametrisation.eventually_of_endPoint σ ?_)
  filter_upwards [nhdsWithin_le_nhds h1, Ioo_mem_nhdsGT hδ] with r hr hr' t
  have h2 : F (r, Int.fract t) = F (r, t) := by
    have h3 : Function.Periodic (fun t => F (r, t)) 1 := hper r
    simpa [Int.self_sub_floor] using h3.sub_int_mul_eq (x := t) ⌊t⌋
  rw [hS r hr', ← h2]
  exact hr _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- The heights of a bounded surface near its boundary. -/
theorem IsBoundedSurface.eventually_lt_abs (hS : IsBoundedSurface α S) {p : S.Domain}
    (hp : p ∈ S.punctures) {a : ℝ} (ha : a < 1) : ∀ᶠ z in 𝓝[≠] p, a < |(S.map z).1| := by
  obtain ⟨σ, C, m, h⟩ := hS.exists_isRim p hp
  refine h.eventually_mem (N := {q | a < |q.1|}) ((isOpen_lt continuous_const
    continuous_fst.abs).mem_nhdsSet.2 fun q hq => ?_)
  rw [mem_ofPred_eq, show q.1 = _ from hq.1]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa

/-- The points of a bounded surface away from its boundary form a compact set. -/
theorem IsBoundedSurface.isCompact_setOf_abs_le (hS : IsBoundedSurface α S) {a : ℝ} (ha : a < 1) :
    IsCompact {z | z ∈ S.interior ∧ |(S.map z).1| ≤ a} := by
  have := hS.compactSpace
  have := hS.t2Space
  refine (isClosed_of_closure_subset fun z hz => ?_).isCompact
  have hf := mem_closure_iff_frequently.1 hz
  by_cases hzi : z ∈ S.interior
  · have h1 : ContinuousAt (fun z => |(S.map z).1|) z := continuous_fst.abs.continuousAt.comp
      (hS.contMDiffOn.continuousOn.continuousAt (S.isOpen_interior.mem_nhds hzi))
    exact ⟨hzi, isClosed_Iic.mem_of_frequently_of_tendsto (hf.mono fun y hy => hy.2) h1⟩
  · refine absurd ?_ hf
    filter_upwards [eventually_nhdsWithin_iff.1 (hS.eventually_lt_abs (not_not.1 hzi) ha)]
      with y hy hyL
    exact absurd hyL.2 (not_le.2 (hy fun e => hzi (e ▸ hyL.1)))

/-- Surfaces that do not meet near their boundaries have a compact set of common points. -/
theorem IsBoundedSurface.isCompact_common [T2Space M] (hS : IsBoundedSurface α S)
    (hS' : IsBoundedSurface α S') (hd : ∀ p ∈ S.punctures, ∀ p' ∈ S'.punctures,
      ∀ᶠ r in 𝓝[≠] p ×ˢ 𝓝[≠] p', S.map r.1 ≠ S'.map r.2) :
    IsCompact {r ∈ S.interior ×ˢ S'.interior | S.map r.1 = S'.map r.2} := by
  have := hS.compactSpace
  have := hS'.compactSpace
  have := hS.t2Space
  have := hS'.t2Space
  have hc {z : S.Domain} (hz : z ∈ S.interior) : ContinuousAt S.map z :=
    hS.contMDiffOn.continuousOn.continuousAt (S.isOpen_interior.mem_nhds hz)
  have hc' {w : S'.Domain} (hw : w ∈ S'.interior) : ContinuousAt S'.map w :=
    hS'.contMDiffOn.continuousOn.continuousAt (S'.isOpen_interior.mem_nhds hw)
  refine (isClosed_of_closure_subset fun r hr => ?_).isCompact
  have hf := mem_closure_iff_frequently.1 hr
  by_cases hz : r.1 ∈ S.interior <;> by_cases hw : r.2 ∈ S'.interior
  · exact ⟨⟨hz, hw⟩, isClosed_diagonal.mem_of_frequently_of_tendsto (hf.mono fun x hx => hx.2)
      (((hc hz).comp continuousAt_fst).prodMk ((hc' hw).comp continuousAt_snd))⟩
  · obtain ⟨a, ha, ha1⟩ := exists_between (abs_lt.2 (hS.height_mem _ hz))
    refine absurd ?_ hf
    filter_upwards [((hc hz).fst.abs.eventually_lt_const ha).prod_nhds (eventually_nhdsWithin_iff.1
      (hS'.eventually_lt_abs (not_not.1 hw) ha1))] with x hx hxZ
    have h1 := hx.2 fun e => hw (e ▸ hxZ.1.2)
    rw [← hxZ.2] at h1
    exact lt_asymm hx.1 h1
  · obtain ⟨a, ha, ha1⟩ := exists_between (abs_lt.2 (hS'.height_mem _ hw))
    refine absurd ?_ hf
    filter_upwards [(eventually_nhdsWithin_iff.1 (hS.eventually_lt_abs (not_not.1 hz)
      ha1)).prod_nhds ((hc' hw).fst.abs.eventually_lt_const ha)] with x hx hxZ
    have h1 := hx.1 fun e => hz (e ▸ hxZ.1.1)
    rw [hxZ.2] at h1
    exact lt_asymm hx.2 h1
  · have h1 := hd _ (not_not.1 hz) _ (not_not.1 hw)
    rw [← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h1
    refine absurd ?_ hf
    filter_upwards [h1] with x hx hxZ
    exact hx ⟨fun e => hz (e ▸ hxZ.1.1), fun e => hw (e ▸ hxZ.1.2)⟩ hxZ.2

/-- **Transverse representatives**: two bounded surfaces that do not meet near their boundaries are
made transverse by a homotopy of the second one with compact support. -/
theorem IsBoundedSurface.exists_transverseOn [T2Space M] (hα : IsContactForm o α)
    (hS : IsBoundedSurface α S) (hS' : IsBoundedSurface α S') (hd : ∀ p ∈ S.punctures,
      ∀ p' ∈ S'.punctures, ∀ᶠ r in 𝓝[≠] p ×ˢ 𝓝[≠] p', S.map r.1 ≠ S'.map r.2) :
    ∃ (K : Set S'.Domain) (H : ℝ → S'.Domain → ℝ × M), IsCompact K ∧ K ⊆ S'.interior ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun q : ℝ × S'.Domain => H q.1 q.2)
        (univ ×ˢ S'.interior) ∧ (∀ w, H 0 w = S'.map w) ∧ (∀ t, ∀ w ∉ K, H t w = S'.map w) ∧
      (∀ w ∈ S'.interior, (H 1 w).1 ∈ Ioo (-1 : ℝ) 1) ∧
      TransverseOn α S.map (H 1) (S.interior ×ˢ S'.interior) := by
  have := hS.isManifold
  have := hS'.isManifold
  have := hS.compactSpace
  have := hS'.compactSpace
  have := hS.t2Space
  have := hS'.t2Space
  have hU := S.isOpen_interior
  have hV := S'.isOpen_interior
  obtain ⟨C₀, hC₀, hZC₀, hC₀U⟩ := exists_compact_between (hS.isCompact_common hS' hd)
    (hU.prod hV) fun r hr => hr.1
  obtain ⟨K, hK, hC₀K, hKV⟩ := exists_compact_between (hC₀.image continuous_snd) hV
    (image_subset_iff.2 fun r hr => (hC₀U hr).2)
  obtain ⟨a, ha1, ha⟩ : ∃ a < 1, ∀ w ∈ K, |(S'.map w).1| ≤ a := by
    rcases K.eq_empty_or_nonempty with rfl | hK0
    · exact ⟨0, one_pos, by simp⟩
    · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hK0
        (hS'.contMDiffOn.continuousOn.mono hKV).fst.abs
      exact ⟨_, abs_lt.2 (hS'.height_mem w (hKV hw)), fun w hw => hmax hw⟩
  obtain ⟨b, hab, hb1⟩ := exists_between ha1
  -- maps close to the second surface have no further common points with the first one
  let L : Set S.Domain := {z | z ∈ S.interior ∧ |(S.map z).1| ≤ b}
  have hL : IsCompact L := hS.isCompact_setOf_abs_le hb1
  let B : Set ((ℝ × M) × ℝ × M) :=
    (fun r : S.Domain × S'.Domain => (S'.map r.2, S.map r.1)) '' ((L ×ˢ K) \ _root_.interior C₀)
  have hB : IsClosed B := (((hL.prod hK).diff isOpen_interior).image_of_continuousOn
    ((hS'.contMDiffOn.continuousOn.comp continuousOn_snd fun r hr => hKV hr.1.2).prodMk
      (hS.contMDiffOn.continuousOn.comp continuousOn_fst fun r hr => hr.1.1.1))).isClosed
  have hW : Bᶜ ∩ {q : (ℝ × M) × ℝ × M | |q.2.1 - q.1.1| < b - a} ∈ 𝓝ˢ (diagonal (ℝ × M)) := by
    refine (hB.isOpen_compl.inter (isOpen_lt (by fun_prop) continuous_const)).mem_nhdsSet.2 ?_
    rintro ⟨x, y⟩ (rfl : x = y)
    refine ⟨?_, by simpa⟩
    rintro ⟨r, hr, he⟩
    exact hr.2 (hZC₀ ⟨⟨hr.1.1.1, hKV hr.1.2⟩, (congrArg Prod.snd he).trans
      (congrArg Prod.fst he).symm⟩)
  obtain ⟨H, hHs, hH0, hHK, hHW, hHt⟩ := EmbeddedContact.exists_transverseOn hα hU hV
    hS.contMDiffOn hS'.contMDiffOn hC₀ hC₀U (fun r hr => hC₀K ⟨r, hr, rfl⟩) hW
  have hb {w : S'.Domain} (hw : w ∈ K) : |(H 1 w).1| < b := by
    have h1 := abs_add_le (S'.map w).1 ((H 1 w).1 - (S'.map w).1)
    have h2 : |(H 1 w).1 - (S'.map w).1| < b - a := (hHW 1 ⟨zero_le_one, le_rfl⟩ w (hKV hw)).2
    rw [add_sub_cancel] at h1
    linarith [ha w hw]
  refine ⟨K, H, hK, hKV, hHs, hH0, hHK, fun w hw => ?_, fun r hr he => hHt r ?_ he⟩
  · by_cases hwK : w ∈ K
    · exact abs_lt.1 ((hb hwK).trans hb1)
    · exact (hHK 1 w hwK).symm ▸ hS'.height_mem w hw
  · by_cases hrK : r.2 ∈ K
    · by_contra hrC
      refine (hHW 1 ⟨zero_le_one, le_rfl⟩ r.2 hr.2).1 ⟨r, ⟨⟨⟨hr.1, ?_⟩, hrK⟩, fun h => hrC
        (interior_subset h)⟩, Prod.ext rfl he⟩
      rw [he]
      exact (hb hrK).le
    · exact interior_subset (hZC₀ ⟨hr, he.trans (hHK 1 r.2 hrK)⟩)

end EmbeddedContact
