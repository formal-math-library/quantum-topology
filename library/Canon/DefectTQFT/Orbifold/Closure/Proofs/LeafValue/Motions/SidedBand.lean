/-
A band of heights between four threads and the slide that makes them straight.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.ThreadGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.MiddleStraight

/-!
# Bands between four threads

In a band of heights four threads of a diagram are framed to the viewer and all else lies strictly
between the middle two.  A slide across near the band makes them straight lines; what is between
them then keeps a distance from them.

## Main definitions

* `FurtherProofs.Orbifold.IsSidedBand`: the band.
* `FurtherProofs.Orbifold.HasCutLevels`: levels at which a diagram can be cut by small motions.
* `FurtherProofs.Orbifold.sidePlace`: the places of the straight threads.

## Main results

* `FurtherProofs.Orbifold.IsSidedBand.exists_slide`: the slide.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB
open RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A band between four threads**: the threads go through the band in their order, framed to
the viewer, and all else in it lies strictly between the middle two. -/
structure IsSidedBand (D : Diagram A B) (a b : ℝ) (γ : Fin 4 → ℝ → ℝ × ℝ × ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  lt_one : b < 1
  continuous : ∀ i, ContinuousOn (γ i) (Icc a b)
  height : ∀ i, ∀ z ∈ Icc a b, (γ i z).2.2 = z
  shows : ∀ i, ∀ z ∈ Icc a b, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z
  steep : ∀ i, ∀ z ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z →
    (deriv (D.strand r) s).2.2 ≠ 0
  framed : ∀ i, ∀ z ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z →
    (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
      (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
        0 < viewerPart (deriv (D.strand r) s) (D.framing r s)
  ordered : ∀ z ∈ Icc a b, StrictMono fun i => (γ i z).2.1
  covered : ∀ p ∈ D.support, p.2.2 ∈ Icc a b → (∃ i, p = γ i p.2.2) ∨
    p.2.1 ∈ Ioo (γ 1 p.2.2).2.1 (γ 2 p.2.2).2.1
  coupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b →
    (D.plaque c q).2.1 ∈
      Ioo (γ 1 (D.plaque c q).2.2).2.1 (γ 2 (D.plaque c q).2.2).2.1

/-- **Levels ready for cuts**: finitely many levels off the coupons that the ribbons cross
transversally, at distinct places, framed to the viewer. -/
structure HasCutLevels (D : Diagram A B) (L : Set ℝ) : Prop where
  finite : L.Finite
  mem : L ⊆ Ioo 0 1
  coupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L
  regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0
  places : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L →
    (D.strand r s).2 = (D.strand r' s').2 → (r, s) = (r', s')
  framed : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L →
    (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
      (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
        0 < viewerPart (deriv (D.strand r) s) (D.framing r s)

/-- The places of the straight threads. -/
def sidePlace (i : Fin 4) : ℝ :=
  ((i : ℕ) + 1) / 5

theorem strictMono_sidePlace : StrictMono sidePlace := fun i j h => by
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  simp only [sidePlace]
  linarith

theorem sidePlace_mem (i : Fin 4) : sidePlace i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [sidePlace]

theorem sidePlace_one_lt_two : sidePlace 1 < sidePlace 2 := strictMono_sidePlace (by decide)

theorem sidePlace_notMem_Ioo (i : Fin 4) : sidePlace i ∉ Ioo (sidePlace 1) (sidePlace 2) := by
  intro h
  fin_cases i <;> norm_num [sidePlace] at h

variable {D : Diagram A B} {a b : ℝ} {γ : Fin 4 → ℝ → ℝ × ℝ × ℝ}

theorem IsSidedBand.across_mem (h : IsSidedBand D a b γ) (i : Fin 4) {z : ℝ} (hz : z ∈ Icc a b) :
    (γ i z).2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r, s, hs, e⟩ := h.shows i z hz
  have hm := D.strand_mem_openCube r s hs fun t ht hst => by
    obtain ⟨top, x, -, -, -, hp, -⟩ := D.free_end _ ht
    rw [← hst, e] at hp
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
    simp only [h.height i z hz] at this
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at this <;>
      linarith [h.pos, h.lt_one, hz.1, hz.2]
  rw [e] at hm
  exact hm.1.2

/-- **The slide of a band**: it rests off a neighbourhood, increases on every line across, makes
the threads, extended beyond the band, straight, and puts all else in a strip between the middle
two. -/
theorem IsSidedBand.exists_slide (h : IsSidedBand D a b γ) {U : Set ℝ} (hU : IsOpen U)
    (hUab : Icc a b ⊆ U) :
    ∃ (δ : ℝ) (γ' : Fin 4 → ℝ → ℝ × ℝ × ℝ) (ξ : ℝ × ℝ → ℝ) (lo hi : ℝ),
      0 < δ ∧ (0 < a - δ ∧ b + δ < 1 ∧ Icc (a - δ) (b + δ) ⊆ U) ∧
      (∀ i, ContDiffOn ℝ ∞ (γ' i) (Ioo (a - δ) (b + δ)) ∧ EqOn (γ' i) (γ i) (Icc a b)) ∧
      (∀ i, ∀ z ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z →
        ∀ᶠ v in 𝓝 s, D.strand r v = γ' i (D.strand r v).2.2) ∧
      ContDiff ℝ ∞ ξ ∧ (∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) ∧
      (∀ p : ℝ × ℝ, p.2 ∉ U → ξ =ᶠ[𝓝 p] fun _ => 0) ∧
      (∀ z, ξ (0, z) = 0 ∧ ξ (1, z) = 0) ∧
      (∀ z ∈ Ioo (a - δ) (b + δ), ∀ i, (γ' i z).2.1 + ξ ((γ' i z).2.1, z) = sidePlace i) ∧
      (sidePlace 1 < lo ∧ lo < hi ∧ hi < sidePlace 2) ∧
      ∀ p ∈ D.support, p.2.2 ∈ Icc a b → (∀ i, p ≠ γ i p.2.2) →
        p.2.1 + ξ p.2 ∈ Ioo lo hi := by
  choose η γ' hη hγ' heq hfol using fun i => exists_threadExtension D h.lt (h.continuous i)
    (h.height i) fun z hz => by
      obtain ⟨r, s, hs, e⟩ := h.shows i z hz
      exact ⟨r, s, hs, e, h.steep i z hz r s hs e⟩
  set good : Set ℝ := {z | (∀ i, z ∈ Ioo (a - η i) (b + η i)) ∧
    (∀ i, (γ' i z).2.1 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i j : Fin 4, i < j → (γ' i z).2.1 < (γ' j z).2.1}
  have hgood : ∀ z ∈ Icc a b, ∀ᶠ w in 𝓝 z, w ∈ good ∩ U ∩ Ioo 0 1 := by
    intro z hz
    have hm : ∀ i, z ∈ Ioo (a - η i) (b + η i) := fun i =>
      ⟨by linarith [hη i, hz.1], by linarith [hη i, hz.2]⟩
    have hc : ∀ i, ContinuousAt (fun w => (γ' i w).2.1) z := fun i =>
      ((hγ' i).contDiffAt (isOpen_Ioo.mem_nhds (hm i))).continuousAt.snd.fst
    have hv : ∀ i, (γ' i z).2.1 = (γ i z).2.1 := fun i => by rw [heq i hz]
    filter_upwards [eventually_all.2 fun i => isOpen_Ioo.mem_nhds (hm i),
      eventually_all.2 fun i => (hc i).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by rw [hv]; exact h.across_mem i hz)),
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
        fun hij : i < j => ContinuousAt.eventually_lt (hc i) (hc j)
          (by rw [hv, hv]; exact h.ordered z hz hij),
      hU.mem_nhds (hUab hz),
      isOpen_Ioo.mem_nhds (show z ∈ Ioo (0 : ℝ) 1 from
        ⟨h.pos.trans_le hz.1, hz.2.trans_lt h.lt_one⟩)] with w h₁ h₂ h₃ h₄ h₅
    exact ⟨⟨⟨h₁, h₂, h₃⟩, h₄⟩, h₅⟩
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open
    (s := Icc a b) (t := interior (good ∩ U ∩ Ioo 0 1)) isOpen_interior fun z hz =>
      mem_interior_iff_mem_nhds.2 (hgood z hz)
  have hsub' : Icc (a - δ) (b + δ) ⊆ good ∩ U ∩ Ioo 0 1 := fun z hz => by
    refine interior_subset (hsub ?_)
    refine Metric.mem_cthickening_of_dist_le z (max a (min b z)) δ _
      ⟨le_max_left _ _, max_le h.lt.le (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> rcases le_total b z with hb | hb <;> rcases le_total a z with ha | ha <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h.lt.le, ha, hb] <;>
      linarith [hz.1, hz.2]
  obtain ⟨ξ, hξ, hξ0, hends, hslope, hval⟩ := exists_bandShift (n := 4)
    (show a - δ < a - δ / 2 by linarith) (show b + δ / 2 < b + δ by linarith)
    (c := fun i z => (γ' i z).2.1)
    (fun i => ((hγ' i).mono fun z hz => (hsub' (Ioo_subset_Icc_self hz)).1.1.1 i).snd.fst)
    (fun i z hz => (hsub' (Ioo_subset_Icc_self hz)).1.1.2.1 i)
    (fun z hz i j hij => (hsub' (Ioo_subset_Icc_self hz)).1.1.2.2 i j hij)
    strictMono_sidePlace sidePlace_mem
  have hstraight : ∀ z ∈ Ioo (a - δ / 2) (b + δ / 2), ∀ i,
      (γ' i z).2.1 + ξ ((γ' i z).2.1, z) = sidePlace i := fun z hz =>
    (hval z (Ioo_subset_Icc_self hz)).self_of_nhds
  -- what lies between the middle threads is compact
  set W : Set (ℝ × ℝ × ℝ) := interior {y | y.2.2 ∈ Icc a b → y ∈ D.support → ∃ i, y = γ i y.2.2}
  have hW : ∀ i, ∀ z ∈ Icc a b, γ i z ∈ W := fun i z hz => by
    rw [mem_interior_iff_mem_nhds]
    have hpl : ∀ᶠ y in 𝓝 (γ i z), y ∉ ⋃ c, D.plaque c '' unitSquare := by
      refine (isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous).isClosed).isOpen_compl.mem_nhds fun hm => ?_
      obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
      have he := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      have hc := h.coupon c q hq (by simp only [he, h.height i z hz]; exact hz)
      rw [e, h.height i z hz] at hc
      have hmono := (h.ordered z hz).monotone
      rcases (show i ≤ 1 ∨ (2 : Fin 4) ≤ i by fin_cases i <;> decide) with hi | hi
      · exact absurd hc.1 (hmono hi).not_gt
      · exact absurd hc.2 (hmono hi).not_gt
    filter_upwards [(hfol i z hz).2, hpl] with y hy hyp hyz hys
    refine ⟨i, ?_⟩
    rw [← heq i hyz]
    exact hy (hys.resolve_right hyp)
  set I₀ : Set (ℝ × ℝ × ℝ) := (D.support ∩ {y | y.2.2 ∈ Icc a b}) \ W
  have hI₀ : IsCompact I₀ := ((D.isCompact_support).inter_right
    (isClosed_Icc.preimage continuous_snd.snd)).diff isOpen_interior
  set f : ℝ × ℝ × ℝ → ℝ := fun y => y.2.1 + ξ y.2
  have hmono : ∀ z, StrictMono fun u => u + ξ (u, z) := fun z =>
    strictMono_of_hasDerivAt_pos (f' := fun u => 1 + fderiv ℝ ξ (u, z) (1, 0))
      (fun u => (hasDerivAt_id' u).add ((hξ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        u ((hasDerivAt_id u).prodMk (hasDerivAt_const _ _)))) fun u => hslope _
  have hf : f '' I₀ ⊆ Ioo (sidePlace 1) (sidePlace 2) := by
    rintro _ ⟨y, ⟨⟨hys, hyz⟩, hyW⟩, rfl⟩
    have hb := (h.covered y hys hyz).resolve_left fun ⟨i, e⟩ => hyW (e ▸ hW i _ hyz)
    have hin : y.2.2 ∈ Ioo (a - δ / 2) (b + δ / 2) :=
      ⟨by linarith [hyz.1], by linarith [hyz.2]⟩
    have h₁ := hstraight _ hin 1
    have h₂ := hstraight _ hin 2
    rw [heq 1 hyz] at h₁
    rw [heq 2 hyz] at h₂
    exact ⟨h₁ ▸ hmono _ hb.1, h₂ ▸ hmono _ hb.2⟩
  have hm : (sidePlace 1 + sidePlace 2) / 2 ∈ Ioo (sidePlace 1) (sidePlace 2) :=
    ⟨by linarith [sidePlace_one_lt_two], by linarith [sidePlace_one_lt_two]⟩
  obtain ⟨lo, hi, hlh, hsubI⟩ : ∃ lo hi, (sidePlace 1 < lo ∧ lo < hi ∧ hi < sidePlace 2) ∧
      f '' I₀ ⊆ Ioo lo hi := by
    have hK : IsCompact (insert ((sidePlace 1 + sidePlace 2) / 2) (f '' I₀)) :=
      (hI₀.image (continuous_snd.fst.add (hξ.continuous.comp continuous_snd))).insert _
    obtain ⟨x, hx, hxle⟩ := hK.exists_isLeast (insert_nonempty _ _)
    obtain ⟨y, hy, hyle⟩ := hK.exists_isGreatest (insert_nonempty _ _)
    have hx' := insert_subset hm hf hx
    have hy' := insert_subset hm hf hy
    have hxy := hxle hy
    exact ⟨(sidePlace 1 + x) / 2, (y + sidePlace 2) / 2,
      ⟨by linarith [hx'.1], by linarith [hx'.1, hy'.2], by linarith [hy'.2]⟩,
      fun w hw => ⟨by linarith [hxle (Or.inr hw), hx'.1], by linarith [hyle (Or.inr hw), hy'.2]⟩⟩
  have hband : Ioo (a - δ / 2) (b + δ / 2) ⊆ Ioo (a - δ) (b + δ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨δ / 2, γ', ξ, lo, hi, half_pos hδ,
    ⟨(hsub' ⟨by linarith, by linarith [h.lt]⟩).2.1,
      (hsub' ⟨by linarith [h.lt], by linarith⟩).2.2,
      fun z hz => (hsub' ⟨by linarith [hz.1], by linarith [hz.2]⟩).1.2⟩,
    fun i => ⟨(hγ' i).mono fun z hz => (hsub' (Ioo_subset_Icc_self (hband hz))).1.1.1 i, heq i⟩,
    fun i z hz => (hfol i z hz).1, hξ, hslope,
    fun p hp => hξ0 p fun h' => hp (hsub' (Ioo_subset_Icc_self h')).1.2, hends, hstraight, hlh,
    fun p hp hpz hne => hsubI ⟨p, ⟨⟨hp, hpz⟩, fun hW' => ?_⟩, rfl⟩⟩
  obtain ⟨i, e⟩ := interior_subset hW' hpz hp
  exact hne i e

end FurtherProofs.Orbifold

end
