/-
The cylinder of a handle of index one along the collar of the incoming end.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Model.CollarInset

/-!
# Handles with a collared cylinder

The cylinder of a handle of index one may be taken to be the collar near the incoming end: the
old cylinder and the solid cylinder are moved inwards along the collar and the room which this
makes is filled with the collar.

## Main results

* `BordismPresentation.Handle.IsOneHandle.exists_collared`: a cylinder which starts as the collar.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric BordismB Manifold

noncomputable section

namespace BordismPresentation.Handle

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- The cylinder of a handle of index one can be taken to run along the collar up to height
`1 / 2`. -/
theorem IsOneHandle.exists_collared (hW : IsOneHandle W d) :
    ∃ (c : L.carrier × I → W.carrier)
      (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      Continuous c ∧ Injective c ∧ Continuous h ∧ Injective h ∧
      (∀ z, h (0, z) = c (d false z, 1)) ∧ (∀ z, h (1, z) = c (d true z, 1)) ∧
      (∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) ∧
      ∀ x (t : I), (t : ℝ) ≤ 1 / 2 → c (x, t) = W.inCollar (halfLineMk (t : ℝ), x) := by
  obtain ⟨-, c, h, hc, hh, hhi, -, h0, h1, hm⟩ := hW
  have he : Topology.IsOpenEmbedding W.inCollar := W.isOpenEmbedding_inCollar
  set s := collarTwist W.inCollar (insetProfile (1 / 2))
  have hsc : Continuous s := continuous_collarTwist_insetProfile he _
  have hsi : Injective s := injective_collarTwist he.injective
    (fun t ht => insetProfile_nonneg ht) (strictMono_insetProfile _).injective.injOn
  have hmeet : ∀ (t : I) (x : L.carrier) (w : W.carrier), (t : ℝ) ≤ 1 / 2 →
      W.inCollar (halfLineMk (t : ℝ), x) = s w → (t : ℝ) = 1 / 2 ∧ w = c (x, 0) := by
    intro t x w ht he'
    have hq : halfLineCoord (halfLineMk (t : ℝ)) = t := halfLineCoord_mk_of_nonneg t.2.1
    obtain ⟨e1, e2⟩ := (collarTwist_insetProfile_eq_iff he (by norm_num) (hq.trans_le ht)).1 he'
    exact ⟨hq ▸ e1, e2.trans (hc.apply_zero x).symm⟩
  let up : L.carrier × I → L.carrier × I := fun p =>
    (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  let c' : L.carrier × I → W.carrier := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then W.inCollar (halfLineMk (p.2 : ℝ), p.1) else s (c (up p))
  have hupc : Continuous up :=
    continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  have hc'c : Continuous c' := by
    refine Continuous.if_le (he.continuous.comp
      ((continuous_halfLineMk.comp (by fun_prop)).prodMk continuous_fst))
      (hsc.comp (hc.continuous.comp hupc)) (by fun_prop) continuous_const fun p hp => ?_
    refine (collarTwist_insetProfile_eq_iff he (by norm_num) ?_).2 ⟨?_, ?_⟩
    · rw [halfLineCoord_mk_of_nonneg p.2.2.1, hp]
    · rw [halfLineCoord_mk_of_nonneg p.2.2.1, hp]
    · have : up p = (p.1, 0) := Prod.ext rfl (Subtype.ext (by simp [up, hp]))
      rw [this, hc.apply_zero]
      rfl
  have hupv : ∀ p : L.carrier × I, 1 / 2 < (p.2 : ℝ) →
      ((up p).2 : ℝ) = 2 * (p.2 : ℝ) - 1 := fun p hp => by
    simp only [up, projIcc_of_mem _ (show 2 * (p.2 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith [p.2.2.2]⟩)]
  have hup0 : ∀ p : L.carrier × I, 1 / 2 < (p.2 : ℝ) → (up p).2 ≠ 0 := fun p hp e => by
    have := hupv p hp
    rw [e, Icc.coe_zero] at this
    linarith
  have hc'i : Injective c' := by
    intro p q e
    simp only [c'] at e
    split_ifs at e with hp hq hq
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (he.injective e)
      refine Prod.ext e2 (Subtype.ext ?_)
      simpa [p.2.2.1, q.2.2.1] using congrArg halfLineCoord e1
    · exact absurd (congrArg Prod.snd (hc.injective (hmeet _ _ _ hp e).2)) (hup0 q (not_le.1 hq))
    · exact absurd (congrArg Prod.snd (hc.injective (hmeet _ _ _ hq e.symm).2))
        (hup0 p (not_le.1 hp))
    · have e' := hc.injective (hsi e)
      have e₁ : (up p).1 = (up q).1 := congrArg Prod.fst e'
      refine Prod.ext e₁ (Subtype.ext ?_)
      have := congrArg (fun r : L.carrier × I => (r.2 : ℝ)) e'
      simp only [hupv p (not_le.1 hp), hupv q (not_le.1 hq)] at this
      linarith
  have hc'1 : ∀ x, c' (x, 1) = s (c (x, 1)) := fun x => by
    have : up (x, (1 : I)) = (x, 1) := Prod.ext rfl (Subtype.ext (by norm_num [up]))
    simp only [c']
    rw [if_neg (by norm_num), this]
  refine ⟨c', s ∘ h, hc'c, hc'i, hsc.comp hh, hsi.comp hhi,
    fun z => by simp [h0, hc'1], fun z => by simp [h1, hc'1], fun q hq => ?_,
    fun x t ht => if_pos ht⟩
  obtain ⟨p, hp⟩ := hq
  simp only [c', comp_apply] at hp
  split_ifs at hp with hp'
  · exact hm q ⟨_, (hmeet _ _ _ hp' hp).2.symm⟩
  · exact hm q ⟨_, hsi hp⟩

end BordismPresentation.Handle

end
