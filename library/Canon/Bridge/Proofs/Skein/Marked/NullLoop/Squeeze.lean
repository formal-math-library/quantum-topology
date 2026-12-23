/-
Compressions of a collar and squares pushed off the other circles of the boundary.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Knot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Lemmas.Manifold.InwardSpeed
import Mathlib.Topology.UrysohnsLemma

/-!
# Compressions and pushed squares

A collar of a boundary circle is compressed away from the boundary, continuously and fixing
everything beyond it.  A null square is pushed inwards away from the collar and its arc, so that
it meets the boundary only over the collar.

## Main results

* `Skein.MarkedBridge.exists_compression`: the compressions.
* `Skein.MarkedBridge.exists_pushed_square`: the pushed square.
-/

noncomputable section

open Set Function Canon Canon.Skein Manifold
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The coordinates of a thickened collar, the depth measured in units `δ⁻¹`. -/
def depthCollar (π : ℝ × ℝ → S.carrier) (δ : ℝ) (p : ℝ × ℝ × ℝ) : S.carrier × ℝ :=
  wallMap π (p.1 / δ) p.2

/-- A point lies in the thickened collar exactly when its projection lies in the collar. -/
theorem mem_image_depthCollar {δ : ℝ} (hδ : 0 < δ) {p : S.carrier × ℝ} :
    p ∈ depthCollar π δ '' NullLoop.collarDom δ ↔ p.1 ∈ closedCollar π := by
  constructor
  · rintro ⟨⟨r, x⟩, ⟨hr, -⟩, rfl⟩
    exact ⟨(x.1, r / δ), ⟨trivial, div_nonneg hr.1 hδ.le, (div_le_one hδ).2 hr.2⟩, rfl⟩
  · rintro ⟨⟨θ, d⟩, ⟨-, hd⟩, he⟩
    refine ⟨(δ * d, (θ, p.2)),
      ⟨⟨mul_nonneg hδ.le hd.1, mul_le_of_le_one_right hδ.le hd.2⟩, trivial⟩, ?_⟩
    simp only [depthCollar, wallMap, mul_div_cancel_left₀ d hδ.ne']
    exact Prod.ext he rfl

/-- **Compressions of a collar.**  They move the depth `r` to `squeeze δ ε r` and fix everything
outside the collar. -/
theorem exists_compression (hπ : IsBoundaryStrip S π) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ × (S.carrier × ℝ) → S.carrier × ℝ,
      ContinuousOn C (Icc 0 1 ×ˢ univ) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 δ, ∀ x,
        C (ε, depthCollar π δ (r, x)) = depthCollar π δ (NullLoop.squeeze δ ε r, x)) ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ p, p ∉ depthCollar π δ '' NullLoop.collarDom δ → C (ε, p) = p := by
  classical
  set T : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set inv : S.carrier → ℝ × ℝ := invFunOn π T
  set sq : ℝ → ℝ → ℝ := fun ε d => NullLoop.squeeze δ ε (δ * d) / δ with hsq
  set cF : ℝ × S.carrier → S.carrier := fun q =>
    if q.2 ∈ closedCollar π then π ((inv q.2).1, sq q.1 (inv q.2).2) else q.2 with hcF
  have hsqm : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) 1, sq ε d ∈ Icc (0 : ℝ) 1 :=
    fun ε hε d hd => by
      simp only [hsq, NullLoop.squeeze, mul_div_cancel_left₀ d hδ.ne']
      refine ⟨div_nonneg ?_ hδ.le, (div_le_one hδ).2 ?_⟩
      · nlinarith [mul_nonneg hd.1 (show 0 ≤ δ - (δ / 2 + ε * (δ / 16)) by nlinarith [hε.2]),
          hε.1]
      · nlinarith [mul_le_mul_of_nonneg_right hd.2
          (show 0 ≤ δ - (δ / 2 + ε * (δ / 16)) by nlinarith [hε.2])]
  have hval : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ d ∈ Icc (0 : ℝ) 1,
      cF (ε, π (θ, d)) = π (θ, sq ε d) := fun ε hε θ d hd => by
    have hmem : π (θ, d) ∈ closedCollar π := ⟨(θ, d), ⟨trivial, hd⟩, rfl⟩
    simp only [hcF, if_pos hmem]
    have hi : inv (π (θ, d)) ∈ T ∧ π (inv (π (θ, d))) = π (θ, d) :=
      ⟨invFunOn_mem hmem, invFunOn_eq hmem⟩
    obtain ⟨h1, m, hm⟩ :=
      (hπ.eq_iff _ (closedStrip_subset hi.1) (θ, d) (closedStrip_subset ⟨trivial, hd⟩)).1 hi.2
    obtain ⟨p, hp⟩ : ∃ p, p = inv (π (θ, d)) := ⟨_, rfl⟩
    rw [← hp] at h1 hm ⊢
    simp only at h1 hm
    rw [h1, hm]
    refine (hπ.apply_add_int (p := (p.1, sq ε d))
      (closedStrip_subset ⟨trivial, hsqm ε hε d hd⟩) m).symm.trans ?_
    rfl
  have hout : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ z, z ∉ π '' (univ ×ˢ Ico (0 : ℝ) 1) → cF (ε, z) = z := by
    intro ε hε z hz
    by_cases hc : z ∈ closedCollar π
    · obtain ⟨⟨θ, d⟩, ⟨-, hd⟩, rfl⟩ := hc
      have hd1 : d = 1 := le_antisymm hd.2 (le_of_not_gt fun h =>
        hz ⟨(θ, d), ⟨trivial, hd.1, h⟩, rfl⟩)
      rw [hval ε hε θ d hd]
      congr 2
      simp only [hsq, hd1, mul_one, NullLoop.squeeze, div_self hδ.ne', one_mul]
      field_simp
      ring
    · simp [hcF, hc]
  have hcont : ContinuousOn cF (Icc 0 1 ×ˢ univ) := by
    have hu : Icc (0 : ℝ) 1 ×ˢ (univ : Set S.carrier) =
        Icc 0 1 ×ˢ closedCollar π ∪ Icc 0 1 ×ˢ (π '' (univ ×ˢ Ico (0 : ℝ) 1))ᶜ := by
      rw [← prod_union]
      congr 1
      refine (eq_univ_of_forall fun z => ?_).symm
      by_cases h : z ∈ π '' (univ ×ˢ Ico (0 : ℝ) 1)
      · exact Or.inl (image_mono (prod_mono_right Ico_subset_Icc_self) h)
      · exact Or.inr h
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_snd.congr fun q hq =>
      hout q.1 hq.1 q.2 hq.2) (isClosed_Icc.prod hπ.isClosed_closedCollar)
      (isClosed_Icc.prod hπ.isOpen_collar_lt_one.isClosed_compl)
    -- on the collar continuity is tested on a compact set of coordinates
    set D : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
    have : CompactSpace D :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    set Φ : D → (Icc (0 : ℝ) 1 ×ˢ closedCollar π : Set (ℝ × S.carrier)) := fun q =>
      ⟨(q.1.1, π q.1.2), q.2.1, q.1.2, ⟨trivial, q.2.2.2⟩, rfl⟩
    have hπD : Continuous fun q : D => π q.1.2 :=
      hπ.continuousOn.comp_continuous (continuous_subtype_val.snd)
        fun q => closedStrip_subset ⟨trivial, q.2.2.2⟩
    have hΦ : Continuous Φ :=
      ((continuous_subtype_val.fst).prodMk hπD).subtype_mk _
    have hsurj : Surjective Φ := by
      rintro ⟨⟨ε, z⟩, hε, hz⟩
      obtain ⟨⟨θ, d⟩, ⟨-, hd⟩, hzz⟩ := hz
      obtain rfl : π (θ, d) = z := hzz
      refine ⟨⟨(ε, (θ + ((-⌊θ⌋ : ℤ) : ℝ), d)), hε, ?_, hd⟩, Subtype.ext ?_⟩
      · push_cast
        exact ⟨by linarith [Int.floor_le θ], by linarith [Int.lt_floor_add_one θ]⟩
      · exact Prod.ext rfl (hπ.apply_add_int (p := (θ, d)) (closedStrip_subset ⟨trivial, hd⟩) _)
    rw [continuousOn_iff_continuous_domRestrict,
      (hΦ.isClosedMap.isQuotientMap hΦ hsurj).continuous_iff]
    have he : (Icc (0 : ℝ) 1 ×ˢ closedCollar π).domRestrict cF ∘ Φ =
        fun q : D => π (q.1.2.1, sq q.1.1 q.1.2.2) := funext fun q =>
      hval _ q.2.1 _ _ q.2.2.2
    rw [he]
    refine hπ.continuousOn.comp_continuous ?_
      fun q => closedStrip_subset ⟨trivial, hsqm _ q.2.1 _ q.2.2.2⟩
    simp only [hsq, NullLoop.squeeze]
    fun_prop
  refine ⟨fun q => (cF (q.1, q.2.1), q.2.2),
    (hcont.comp (continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn)
      fun q hq => ⟨hq.1, trivial⟩).prodMk (continuous_snd.comp continuous_snd).continuousOn,
    fun ε hε r hr x => ?_, fun ε hε p hp => ?_⟩
  · simp only [depthCollar, wallMap]
    rw [hval ε hε x.1 (r / δ) ⟨div_nonneg hr.1 hδ.le, (div_le_one hδ).2 hr.2⟩]
    simp only [hsq, mul_div_cancel₀ r hδ.ne']
  · rw [mem_image_depthCollar hδ] at hp
    simp [hcF, hp]

/-- **A pushed square.**  A square is changed off its bottom and off the collar so that it meets
the boundary of the surface only over the collar and still misses what it missed. -/
theorem exists_pushed_square (hπ : IsBoundaryStrip S π) {Z : Set (S.carrier × ℝ)} (hZ : IsClosed Z)
    {A : Set (S.carrier × ℝ)} (hA : IsCompact A)
    (hAb : ∀ p ∈ A, p.1 ∈ S.boundary → p.1 ∈ closedCollar π)
    {Q : ℝ × ℝ → S.carrier × ℝ} (hQ : ContinuousOn Q NullLoop.unitSquare)
    (hQA : ∀ p ∈ NullLoop.unitSquare, 0 < p.2 → Q p ∉ A)
    (hQ0 : ∀ p ∈ NullLoop.unitSquare, p.2 ≤ 0 → Q p ∈ A)
    (hQZ : ∀ p ∈ NullLoop.unitSquare, Q p ∉ Z) :
    ∃ Q' : ℝ × ℝ → S.carrier × ℝ, ContinuousOn Q' NullLoop.unitSquare ∧
      (∀ p ∈ NullLoop.unitSquare, (Q p).1 ∈ closedCollar π ∨ p.2 ≤ 0 → Q' p = Q p) ∧
      (∀ p ∈ NullLoop.unitSquare, (Q' p).1 ∈ S.boundary → (Q' p).1 ∈ closedCollar π) ∧
      (∀ p ∈ NullLoop.unitSquare, 0 < p.2 → Q' p ∉ A) ∧
      ∀ p ∈ NullLoop.unitSquare, Q' p ∉ Z := by
  set O := π '' (univ ×ˢ Ico (0 : ℝ) 1)
  set B' := S.boundary \ O
  have hBc : IsClosed B' := by
    have hb : IsClosed S.boundary :=
      ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := ∞) (by simp)
    exact hb.sdiff hπ.isOpen_collar_lt_one
  set N := Prod.fst '' A ∪ closedCollar π
  have hNc : IsClosed N :=
    (hA.image continuous_fst).isClosed.union hπ.isClosed_closedCollar
  have hdis : N ⊆ B'ᶜ := by
    rintro z hz ⟨hzb, hzO⟩
    have hzc : z ∈ closedCollar π := by
      rcases hz with ⟨p, hp, rfl⟩ | hz
      · exact hAb p hp hzb
      · exact hz
    obtain ⟨⟨θ, d⟩, ⟨-, hd⟩, rfl⟩ := hzc
    have := (hπ.mem_boundary_iff _ (closedStrip_subset ⟨trivial, hd⟩)).1 hzb
    exact hzO ⟨(θ, d), ⟨trivial, hd.1, by simp only at this; linarith⟩, rfl⟩
  obtain ⟨V, hVo, hNV, hVB⟩ := normal_exists_closure_subset hNc hBc.isOpen_compl hdis
  obtain ⟨φ, hφ0, hφ1, hφm⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure hBc
    (disjoint_left.2 fun z hz hz' => hVB hz hz')
  obtain ⟨Ψ, hΨ, hΨ0, hΨi, -⟩ :=
    Manifold.exists_contMDiff_normalSpeed_pos (n := 2) (M := S.carrier)
  set push : ℝ → S.carrier × ℝ → S.carrier × ℝ := fun η p =>
    (Ψ (halfLineMk (η * φ p.1), p.1), p.2) with hpush
  have hpc : Continuous fun q : ℝ × (S.carrier × ℝ) => push q.1 q.2 := by
    simp only [hpush]
    exact (hΨ.continuous.comp ((continuous_halfLineMk.comp (continuous_fst.mul
      (φ.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  have hfix : ∀ η p, p.1 ∈ closure V → push η p = p := fun η p hp => by
    simp [hpush, hφ0 hp, hΨ0]
  -- the part of the square that moves, and a short time of the push
  set K' := NullLoop.unitSquare ∩ (fun p => (Q p).1) ⁻¹' Vᶜ
  have hK' : IsCompact K' := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (((continuous_fst.comp_continuousOn hQ)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) hVo.isClosed_compl) inter_subset_left
  have hK'off : ∀ p ∈ K', Q p ∉ Z ∪ A := by
    rintro p ⟨hp, hpV⟩ (h | h)
    · exact hQZ p hp h
    · exact hpV (hNV (Or.inl ⟨_, h, rfl⟩))
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ Q '' K', push η q ∉ Z ∪ A := by
    refine (hK'.image_of_continuousOn (hQ.mono inter_subset_left))
      |>.eventually_forall_of_forall_eventually fun q hq => ?_
    refine hpc.continuousAt.preimage_mem_nhds ((hZ.union hA.isClosed).isOpen_compl.mem_nhds ?_)
    obtain ⟨p, hp, rfl⟩ := hq
    have h0 : push 0 (Q p) = Q p := by simp [hpush, hΨ0]
    rw [h0]
    exact hK'off p hp
  obtain ⟨η, hη, hη0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hη0' : 0 < η := hη0
  have hmove : ∀ p ∈ NullLoop.unitSquare, (Q p).1 ∈ V ∨ push η (Q p) ∉ Z ∪ A := fun p hp => by
    by_cases hV : (Q p).1 ∈ V
    · exact Or.inl hV
    · exact Or.inr (hη _ ⟨p, ⟨hp, hV⟩, rfl⟩)
  refine ⟨fun p => push η (Q p), hpc.comp_continuousOn (continuousOn_const.prodMk hQ),
    fun p hp h => hfix η _ (subset_closure (hNV ?_)), fun p hp hb => ?_,
    fun p hp h0 => ?_, fun p hp => ?_⟩
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl ⟨_, hQ0 p hp h, rfl⟩
  · show (push η (Q p)).1 ∈ closedCollar π
    replace hb : (push η (Q p)).1 ∈ S.boundary := hb
    rcases (hφm (Q p).1).1.eq_or_lt with h | h
    · have he : push η (Q p) = Q p := by simp [hpush, ← h, hΨ0]
      rw [he] at hb ⊢
      by_contra hc
      have hB : (Q p).1 ∈ B' := ⟨hb, fun hO =>
        hc (image_mono (prod_mono_right Ico_subset_Icc_self) hO)⟩
      exact absurd (h.trans (hφ1 hB)) (by norm_num)
    · exact absurd hb (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).not.2 (not_not.2
        (hΨi _ _ (by rw [halfLineCoord_mk_of_nonneg (by positivity)]; positivity))))
  · show push η (Q p) ∉ A
    rcases hmove p hp with h | h
    · rw [hfix η _ (subset_closure h)]
      exact hQA p hp h0
    · exact fun h' => h (Or.inr h')
  · show push η (Q p) ∉ Z
    rcases hmove p hp with h | h
    · rw [hfix η _ (subset_closure h)]
      exact hQZ p hp
    · exact fun h' => h (Or.inl h')

end Skein.MarkedBridge
