/-
Diffeomorphisms near the disk-leaves of a graph clasper which carry the round holes of their star
charts onto prescribed star-shaped regions.
-/
import Canon.Lemmas.Clasper.DiskLeafNormal.StarRegion
import Canon.Lemmas.Clasper.DiskLeafNormal.Planar
import Canon.Lemmas.Clasper.SpineSqueeze
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Knot.TubeCone
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving the holes of disk-leaves

The hole of a disk-leaf in its star chart is the image of the open disc of radius `1/2` at height
`0`; the link crosses the disk-leaf inside it, so that without the hole a disk-leaf becomes a
leaf in the complement of the link.  Two atlases of one clasper give different holes.  An
implanted flow moves the hole of one chart onto any star-shaped region of the disk-leaf that
contains it, fixing the link and every other piece of the surface; with the common levels of
`Clasper.exists_starLevel_pair` this makes the holes of two atlases equal.

## Main results

* `Clasper.IsAtlas.eq_of_chart_eq_chart_diskLeaf`: over the interior of the disc the chart of a
  disk-leaf meets no other piece.
* `Clasper.IsAtlas.exists_holeDiffeomorph`: the motion of one hole.
* `Clasper.IsAtlas.exists_normalising`: diffeomorphisms which make the holes of two atlases of one
  surface equal.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The hole of a standard disc at height `0`: the open disc of radius `1/2`. -/
def discHole : Set (ℝ × ℂ) := ({0} : Set ℝ) ×ˢ ball (0 : ℂ) (1 / 2)

/-- The abscissa of an interior point of the disc at every slot is less than `2`. -/
theorem re_slot_lt_two {z : ℂ} (hz : z ∈ interior planarDisc) (k : Fin 3) :
    ((starRingEnd ℂ) (slotDir k) * z).re < 2 := by
  have h : ((starRingEnd ℂ) (slotDir k) * z).re / 2 - 1 < 0 :=
    diskBound_neg_of_mem_interior hz (some k)
  linarith

/-- Above the interior of the disc the chart of a disk-leaf meets the rest of the surface
nowhere: a point with abscissa at most `16/5` at every slot of a chart domain has the same image
only if it is the same point of the same chart. -/
theorem IsAtlas.eq_of_chart_eq_chart_diskLeaf
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (d : Fin nd) {p : ℝ × ℂ}
    (hpd : p ∈ diskLeafDomain) (hp : p.2 ∈ interior planarDisc)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {q : ℝ × ℂ} (hq : q ∈ chartDomain c)
    (hre : ∀ k, (slotRotInv k q).2.re ≤ 16 / 5) (e : χ c q = χ (Sum.inr (Sum.inl d)) p) :
    c = Sum.inr (Sum.inl d) ∧ q = p := by
  rcases (h.2.2.2.2.2.2.1 c (Sum.inr (Sum.inl d)) q p hq hpd).1 e with
    h1 | ⟨x, y, -, -, -, hy, u, -, rfl, hp'⟩
  · exact h1
  · exfalso
    obtain rfl : y = Sum.inr (Sum.inl d) := by
      rcases y with a | a | ⟨a, k⟩ <;> simp_all [endConstituent]
    have h2 := re_slot_lt_two hp 0
    rw [hp'] at h2
    have h3 := re_le_of_slot x u (hre (endSlot x))
    have e0 : slotDir 0 = 1 := by simp [slotDir]
    simp only [slotRot, endSlot, Sum.elim_inr, Sum.elim_inl, e0, map_one, one_mul,
      re_snd_stdFlip] at h2
    linarith
where
  re_le_of_slot (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (u : ℝ × ℂ)
      (hu : (slotRotInv (endSlot x) (slotRot (endSlot x) u)).2.re ≤ 16 / 5) :
      u.2.re ≤ 16 / 5 := by
    rwa [slotRotInv_slotRot] at hu

/-- A point of the standard disc has abscissa at most `16/5` at every slot. -/
theorem re_slotRotInv_le_of_mem_stdDisc {q : ℝ × ℂ} (hq : q ∈ stdDisc) (k : Fin 3) :
    (slotRotInv k q).2.re ≤ 16 / 5 :=
  (hq.2.2 k).trans (by norm_num)

/-- A point of a band has abscissa at most `16/5` at every slot. -/
theorem re_slotRotInv_le_of_mem_band {k : Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdBand) (j : Fin 3) :
    (slotRotInv j (slotRot k q)).2.re ≤ 16 / 5 := by
  rcases eq_or_ne j k with rfl | hjk
  · rw [slotRotInv_slotRot]
    exact hq.2.2.1
  · have h1 := re_slotRotInv_le hjk (slotRot k q)
    rw [slotRotInv_slotRot] at h1
    have h3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [hq.2.1, hq.2.2.2, abs_nonneg q.2.im]

/-- The pieces of the surface over the interior of a disk-leaf: of the rest of the surface only
the disk-leaf itself meets the part of its chart over the interior of the disc. -/
theorem IsAtlas.notMem_pieces_of_interior (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (d : Fin nd) {p : ℝ × ℂ} (hpd : p ∈ diskLeafDomain) (hp : p.2 ∈ interior planarDisc) :
    (∀ l, χ (Sum.inr (Sum.inl d)) p ∉ leaf l) ∧ (∀ v, χ (Sum.inr (Sum.inl d)) p ∉ node v) ∧
      (∀ e, χ (Sum.inr (Sum.inl d)) p ∉ edge e) ∧
      ∀ d', d' ≠ d → χ (Sum.inr (Sum.inl d)) p ∉ diskLeaf d' := by
  have key : ∀ c, ∀ q ∈ stdPiece c, χ c q = χ (Sum.inr (Sum.inl d)) p →
      c = Sum.inr (Sum.inl d) := fun c q hq e =>
    (h.eq_of_chart_eq_chart_diskLeaf d hpd hp (stdPiece_subset_chartDomain c hq)
      (re_slotRotInv_le_of_mem_stdDisc (stdPiece_subset_stdDisc c hq)) e).1
  refine ⟨fun l hm => ?_, fun v hm => ?_, fun e hm => ?_, fun d' hd hm => ?_⟩
  · rw [h.2.2.1 l] at hm
    obtain ⟨q, hq, e⟩ := hm
    exact absurd (key (Sum.inl l) q hq e) (by simp)
  · rw [h.2.2.2.2.1 v] at hm
    obtain ⟨q, hq, e⟩ := hm
    exact absurd (key (Sum.inr (Sum.inr v)) q hq e) (by simp)
  · have hx := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at hx
    rw [show edge e = _ from hx] at hm
    generalize ends.symm (e, false) = x at hm
    obtain ⟨_, ⟨q, hq, rfl⟩, e'⟩ := hm
    obtain ⟨hc, hqp⟩ := h.eq_of_chart_eq_chart_diskLeaf d hpd hp
      (slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq))
      (re_slotRotInv_le_of_mem_band hq) e'
    have h2 := re_slot_lt_two hp (endSlot x)
    rw [← hqp] at h2
    have h3 : (slotRotInv (endSlot x) (slotRot (endSlot x) q)).2.re < 2 := h2
    rw [slotRotInv_slotRot] at h3
    linarith [hq.2.1]
  · rw [h.2.2.2.1 d'] at hm
    obtain ⟨q, hq, e⟩ := hm
    exact absurd (key (Sum.inr (Sum.inl d')) q hq e) (by simpa using hd)

section Motion

variable [T2Space M] [IsManifold I ∞ M]

/-- **Moving one hole.**  A diffeomorphism supported in the chart of the disk-leaf `d`, fixing
`γ` and every other piece, carries the disk-leaf onto itself and its hole onto the region of a
level of the disc which contains the hole. -/
theorem IsAtlas.exists_holeDiffeomorph (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (d : Fin nd) {G : ℂ → ℝ} (hG : StarLevel planarDisc G)
    (hGa : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G z < 1) :
    ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (C : Set M), o.Preserves o Φ ∧ IsCompact C ∧
      C ⊆ ⋃ c, χ c '' chartDomain c ∧ (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧
      (∀ l, ∀ z ∈ leaf l, Φ z = z) ∧ (∀ v, ∀ z ∈ node v, Φ z = z) ∧
      (∀ e, ∀ z ∈ edge e, Φ z = z) ∧ (∀ d', d' ≠ d → ∀ z ∈ diskLeaf d', Φ z = z) ∧
      Φ '' diskLeaf d = diskLeaf d ∧
      Φ '' (χ (Sum.inr (Sum.inl d)) '' discHole) =
        χ (Sum.inr (Sum.inl d)) '' (({0} : Set ℝ) ×ˢ {z | z ∈ planarDisc ∧ G z < 1}) := by
  classical
  set q := χ (Sum.inr (Sum.inl d)) with hq
  have hW : IsOpen diskLeafDomain :=
    isOpen_chartDomain (Sum.inr (Sum.inl d) : Fin nl ⊕ Fin nd ⊕ Fin nn)
  have hinj := h.injOn_diskLeafDomain d
  have hloc : ∀ z ∈ diskLeafDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ q z := fun z hz =>
    h.isLocalDiffeomorphAt hz
  obtain ⟨F, hF, hFγ⟩ := h.2.2.2.2.2.2.2.2.2 d
  obtain ⟨b, hb0, hb2, hbF⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < 1 / 2 ∧ ∀ ζ ∈ F, ‖ζ‖ ≤ b := by
    rcases F.eq_empty_or_nonempty with hF0 | hF0
    · exact ⟨0, le_rfl, by norm_num, by simp [hF0]⟩
    · obtain ⟨ζ₀, h₀, hmax⟩ := F.exists_max_image (fun ζ => ‖ζ‖) hF0
      exact ⟨‖ζ₀‖, norm_nonneg _, hF _ h₀, hmax⟩
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ interior planarDisc :=
    closedBall_subset_interior_planarDisc (by norm_num)
  obtain ⟨Θ, Cp, hΘ, hΘ0, hΘadd, hCp, hCpO, hΘfix, hΘim⟩ :=
    hG.exists_flow hb0 hb2 hsub hGa
  have hΘinv : ∀ t z, Θ (-t) (Θ t z) = z := fun t z => by rw [← hΘadd, neg_add_cancel, hΘ0]
  have hΘD : ∀ t, MapsTo (Θ t) planarDisc planarDisc := fun t z hz => by
    by_contra hn
    have h1 : Θ t (Θ t z) = Θ t z :=
      hΘfix t _ fun hm => hn (interior_subset (hCpO hm).1)
    exact hn (by rwa [(LeftInverse.injective (hΘinv t)) h1])
  -- a cut-off in the height
  let cut : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hcut0 : cut (0 : ℝ) = 1 := cut.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  set C₀ : Set (ℝ × ℂ) := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Cp with hC₀
  have hC₀c : IsCompact C₀ := isCompact_Icc.prod hCp
  have hC₀W : C₀ ⊆ diskLeafDomain := fun p hp => Or.inl ⟨abs_lt.2
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    lt_of_le_of_lt (interior_subset (hCpO hp.2).1).1 (by norm_num)⟩
  set H : ℝ × (ℝ × ℂ) → ℝ × ℂ := fun p => (p.2.1, Θ (p.1 * cut p.2.1) p.2.2) with hH
  have hHc : ContDiff ℝ ∞ H := (contDiff_fst.comp contDiff_snd).prodMk
    (hΘ.comp ((contDiff_fst.mul (cut.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)))
  have hHid : ∀ s, ∀ p ∉ C₀, H (s, p) = p := fun s p hp => by
    refine Prod.ext rfl ?_
    show Θ (s * cut p.1) p.2 = p.2
    by_cases h1 : p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
    · exact hΘfix _ _ fun h2 => hp ⟨h1, h2⟩
    · have h2 : cut p.1 = 0 := cut.zero_of_le_dist (by
        show (1 / 2 : ℝ) ≤ dist p.1 0
        rw [Real.dist_eq, sub_zero]
        rw [mem_Icc, ← abs_le] at h1
        exact (not_le.1 h1).le)
      rw [h2, mul_zero, hΘ0]
  have hHinv : ∀ s p, H (-s, H (s, p)) = p := fun s p =>
    Prod.ext rfl (by show Θ (-s * cut p.1) (Θ (s * cut p.1) p.2) = p.2; rw [neg_mul, hΘinv])
  have hHW : ∀ s, ∀ p ∈ diskLeafDomain, H (s, p) ∈ diskLeafDomain := fun s p hp => by
    by_contra hn
    have h1 : H (s, H (s, p)) = H (s, p) := hHid s _ fun hm => hn (hC₀W hm)
    have h2 := congrArg (fun z => H (-s, z)) h1
    simp only [hHinv] at h2
    exact hn (by rwa [h2])
  set ψ₀ : ℝ → M → M := fun s => Manifold.implantOn q diskLeafDomain fun p => H (s, p) with hψ₀
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ₀ p.1 p.2 :=
    Manifold.contMDiff_implantOn hW hloc hinj hC₀c hC₀W hHc hHid hHW
  have hψinv : ∀ s x, ψ₀ (-s) (ψ₀ s x) = x := fun s x => by
    by_cases hx : x ∈ q '' diskLeafDomain
    · obtain ⟨p, hp, rfl⟩ := hx
      show Manifold.implantOn q _ _ (Manifold.implantOn q _ _ (q p)) = q p
      rw [Manifold.implantOn_apply hinj _ hp, Manifold.implantOn_apply hinj _ (hHW s p hp), hHinv]
    · show Manifold.implantOn q _ _ (Manifold.implantOn q _ _ x) = x
      rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun s =>
    { toFun := ψ₀ s
      invFun := ψ₀ (-s)
      left_inv := hψinv s
      right_inv := fun x => by simpa using hψinv (-s) x
      contMDiff_toFun := hjoint.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hjoint.comp (contMDiff_const.prodMk contMDiff_id) }
  have hψ0 : ψ 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext fun x =>
    Manifold.implantOn_of_notMem_image hinj (C := ∅) (h := fun p => H (0, p))
      (fun p _ => Prod.ext rfl (by show Θ (0 * cut p.1) p.2 = p.2; rw [zero_mul, hΘ0]))
      (by simp)
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [h.finrank_eq (Sum.inr (Sum.inl d))]; norm_num)
  have hfix : ∀ x, x ∉ q '' C₀ → ψ 1 x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hinj (hHid 1) hx
  have happ : ∀ z ∈ planarDisc, ψ 1 (q (0, z)) = q (0, Θ 1 z) := fun z hz => by
    show Manifold.implantOn q diskLeafDomain (fun p => H (1, p)) (q (0, z)) = _
    rw [Manifold.implantOn_apply hinj _ (stdDisc_subset_diskLeafDomain (mem_stdDisc_iff.2
      ⟨rfl, hz⟩) : ((0 : ℝ), z) ∈ diskLeafDomain)]
    show q (0, Θ (1 * cut (0 : ℝ)) z) = _
    rw [hcut0, one_mul]
  refine ⟨ψ 1, q '' C₀, o.preserves_of_diffeomorph_family ψ hjoint hψ0 1,
    hC₀c.image_of_continuousOn fun p hp => (hloc p (hC₀W hp)).contMDiffAt.continuousAt
      |>.continuousWithinAt,
    fun x hx => mem_iUnion.2 ⟨_, image_mono hC₀W hx⟩, hfix, fun z hz => hfix z ?_,
    fun l z hz => hfix z ?_, fun v z hz => hfix z ?_, fun e z hz => hfix z ?_,
    fun d' hd z hz => hfix z ?_, ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 := (hCpO hp.2).2
    exact h1 (mem_closedBall_zero_iff.2 (hbF _ ((hFγ p (hC₀W hp)).1 hz)))
  all_goals try
    rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ :=
      h.notMem_pieces_of_interior d (hC₀W hp) (hCpO hp.2).1
    first | exact h1 _ hz | exact h2 _ hz | exact h3 _ hz | exact h4 _ hd hz
  · rw [h.2.2.2.1 d]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨(0, Θ 1 z), mem_stdDisc_iff.2 ⟨rfl, hΘD 1 hz⟩, (happ z hz).symm⟩
    · rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
      obtain rfl : s = 0 := hs
      refine ⟨_, ⟨(0, Θ (-1) z), mem_stdDisc_iff.2 ⟨rfl, hΘD (-1) hz⟩, rfl⟩, ?_⟩
      rw [happ _ (hΘD (-1) hz)]
      have := hΘinv (-1) z
      rw [neg_neg] at this
      rw [this]
  · have hball : ball (0 : ℂ) (1 / 2) ⊆ planarDisc :=
      (ball_subset_closedBall.trans hsub).trans interior_subset
    rw [← hΘim]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨(0, Θ 1 z), ⟨rfl, z, hz, rfl⟩, (happ z (hball hz)).symm⟩
    · rintro _ ⟨⟨s, _⟩, ⟨hs, z, hz, rfl⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨_, ⟨(0, z), ⟨rfl, hz⟩, rfl⟩, happ z (hball hz)⟩

omit [T2Space M] in
/-- The change between the plane coordinates of a disk-leaf in two atlases of one surface. -/
theorem IsAtlas.exists_diskLeafCoordinates (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist' : Fin ne → Bool}
    {χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h' : IsAtlas o γ leaf diskLeaf node edge ends' twist' χ') (d : Fin nd) :
    ∃ τ : ℂ → ℂ, (∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z) ∧ MapsTo τ planarDisc planarDisc ∧
      ∀ z ∈ planarDisc, χ' (Sum.inr (Sum.inl d)) (0, τ z) = χ (Sum.inr (Sum.inl d)) (0, z) := by
  set q := χ (Sum.inr (Sum.inl d))
  set q' := χ' (Sum.inr (Sum.inl d))
  have hinj := h'.injOn_diskLeafDomain d
  refine ⟨fun z => (invFunOn q' diskLeafDomain (q (0, z))).2, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  all_goals
    have hzd : ((0 : ℝ), z) ∈ stdDisc := mem_stdDisc_iff.2 ⟨rfl, hz⟩
    obtain ⟨p, hp, hpe⟩ : q (0, z) ∈ q' '' stdDisc := by
      rw [← h'.2.2.2.1 d, h.2.2.2.1 d]
      exact mem_image_of_mem _ hzd
    have hpW : p ∈ diskLeafDomain := stdDisc_subset_diskLeafDomain hp
    have hinv : invFunOn q' diskLeafDomain (q (0, z)) = p := by
      rw [← hpe]
      exact hinj.leftInvOn_invFunOn hpW
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun w : ℂ => ((0 : ℝ), w)) z :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ q (0, z) :=
      (h.isLocalDiffeomorphAt (c := Sum.inr (Sum.inl d))
        (stdDisc_subset_diskLeafDomain hzd)).contMDiffAt
    have h3 : ContMDiffAt I 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn q' diskLeafDomain) (q (0, z)) := by
      rw [← hpe]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn
        (isOpen_chartDomain (Sum.inr (Sum.inl d) : Fin nl ⊕ Fin nd ⊕ Fin nn)) hinj hpW
        (h'.isLocalDiffeomorphAt (c := Sum.inr (Sum.inl d)) hpW)).contMDiffAt
    exact contDiffAt_snd.comp z (contMDiffAt_iff_contDiffAt.1 (h3.comp z (h2.comp z h1)))
  · show (invFunOn q' diskLeafDomain (q (0, z))).2 ∈ planarDisc
    rw [hinv]
    exact (mem_stdDisc_iff.1 hp).2
  · show q' (0, (invFunOn q' diskLeafDomain (q (0, z))).2) = q (0, z)
    rw [hinv, ← hpe]
    exact congrArg q' (Prod.ext hp.1.symm rfl)

/-- **Moving all holes.**  A diffeomorphism supported near the clasper, fixing `γ` and carrying
every piece onto itself, carries the hole of every disk-leaf onto a prescribed region. -/
theorem IsAtlas.exists_holeDiffeomorphs (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (G : Fin nd → ℂ → ℝ) (hG : ∀ d, StarLevel planarDisc (G d))
    (hGa : ∀ d, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G d z < 1) :
    ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (C : Set M), o.Preserves o Φ ∧ IsCompact C ∧
      C ⊆ ⋃ c, χ c '' chartDomain c ∧ (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧
      (∀ l, ∀ z ∈ leaf l, Φ z = z) ∧ (∀ v, ∀ z ∈ node v, Φ z = z) ∧
      (∀ e, ∀ z ∈ edge e, Φ z = z) ∧ (∀ d, Φ '' diskLeaf d = diskLeaf d) ∧
      ∀ d, Φ '' (χ (Sum.inr (Sum.inl d)) '' discHole) =
        χ (Sum.inr (Sum.inl d)) '' (({0} : Set ℝ) ×ˢ {z | z ∈ planarDisc ∧ G d z < 1}) := by
  classical
  suffices key : ∀ T : Finset (Fin nd), ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (C : Set M),
      o.Preserves o Φ ∧ IsCompact C ∧
      C ⊆ ⋃ c, χ c '' chartDomain c ∧ (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧
      (∀ l, ∀ z ∈ leaf l, Φ z = z) ∧ (∀ v, ∀ z ∈ node v, Φ z = z) ∧
      (∀ e, ∀ z ∈ edge e, Φ z = z) ∧ (∀ d, Φ '' diskLeaf d = diskLeaf d) ∧
      (∀ d, d ∉ T → ∀ z ∈ diskLeaf d, Φ z = z) ∧
      ∀ d ∈ T, Φ '' (χ (Sum.inr (Sum.inl d)) '' discHole) =
        χ (Sum.inr (Sum.inl d)) '' (({0} : Set ℝ) ×ˢ {z | z ∈ planarDisc ∧ G d z < 1}) by
    obtain ⟨Φ, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11⟩ := key Finset.univ
    exact ⟨Φ, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun d => h11 d (Finset.mem_univ d)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl I M ∞, ∅, fun x => Manifold.Orientation.preservesAt_id o x,
      isCompact_empty, empty_subset _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun d => image_id _, fun _ _ _ _ => rfl,
      fun d hd => absurd hd (Finset.notMem_empty d)⟩
  | @insert a T haT ih =>
    obtain ⟨Φ, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih
    obtain ⟨Ψ, B, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
      h.exists_holeDiffeomorph a (hG a) (hGa a)
    have hdisc : ∀ d, χ (Sum.inr (Sum.inl d)) '' discHole ⊆ diskLeaf d := fun d => by
      rw [h.2.2.2.1 d]
      refine image_mono fun p hp => mem_stdDisc_iff.2 ⟨hp.1, ?_⟩
      exact interior_subset (closedBall_subset_interior_planarDisc (by norm_num : (1 / 2 : ℝ) < 2)
        (ball_subset_closedBall hp.2))
    refine ⟨Φ.trans Ψ, C ∪ B, fun x => Manifold.Orientation.PreservesAt.comp (f := Φ) (g := Ψ)
        (k1 _) (h1 x)
      (Ψ.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp)),
      h2.union k2, union_subset h3 k3, fun z hz => ?_, fun z hz => ?_, fun l z hz => ?_,
      fun v z hz => ?_, fun e z hz => ?_, fun d => ?_, fun d hd z hz => ?_, fun d hd => ?_⟩
    · show Ψ (Φ z) = z
      rw [h4 z fun hm => hz (Or.inl hm), k4 z fun hm => hz (Or.inr hm)]
    · show Ψ (Φ z) = z
      rw [h5 z hz, k5 z hz]
    · show Ψ (Φ z) = z
      rw [h6 l z hz, k6 l z hz]
    · show Ψ (Φ z) = z
      rw [h7 v z hz, k7 v z hz]
    · show Ψ (Φ z) = z
      rw [h8 e z hz, k8 e z hz]
    · show (Ψ ∘ Φ) '' diskLeaf d = diskLeaf d
      rw [image_comp, h9 d]
      rcases eq_or_ne d a with rfl | hd
      · exact k10
      · exact (image_congr (k9 d hd)).trans (image_id' _)
    · rw [Finset.mem_insert, not_or] at hd
      show Ψ (Φ z) = z
      rw [h10 d hd.2 z hz, k9 d hd.1 z hz]
    · show (Ψ ∘ Φ) '' _ = _
      rw [image_comp]
      rcases Finset.mem_insert.1 hd with rfl | hdT
      · rw [(image_congr fun z hz => h10 _ haT z (hdisc _ hz)).trans (image_id' _), k11]
      · rw [h11 d hdT]
        refine (image_congr fun z hz => k9 d (fun e => haT (e ▸ hdT)) z ?_).trans (image_id' _)
        rw [h.2.2.2.1 d]
        exact image_mono (fun p hp => mem_stdDisc_iff.2 ⟨hp.1, hp.2.1⟩) hz

/-- **Equal holes.**  For two atlases of one surface there are diffeomorphisms, supported in their
neighbourhoods, fixing `γ` and carrying every piece onto itself, after which the holes of the
disk-leaves agree. -/
theorem IsAtlas.exists_normalising (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist' : Fin ne → Bool}
    {χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h' : IsAtlas o γ leaf diskLeaf node edge ends' twist' χ') :
    ∃ (Φ Φ' : M ≃ₘ⟮I, I⟯ M) (C C' : Set M),
      (o.Preserves o Φ ∧ IsCompact C ∧ C ⊆ ⋃ c, χ c '' chartDomain c ∧
        (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧ (∀ l, Φ '' leaf l = leaf l) ∧
        (∀ d, Φ '' diskLeaf d = diskLeaf d) ∧ (∀ v, Φ '' node v = node v) ∧
        ∀ e, Φ '' edge e = edge e) ∧
      (o.Preserves o Φ' ∧ IsCompact C' ∧ C' ⊆ ⋃ c, χ' c '' chartDomain c ∧
        (∀ z, z ∉ C' → Φ' z = z) ∧ (∀ z ∈ γ, Φ' z = z) ∧ (∀ l, Φ' '' leaf l = leaf l) ∧
        (∀ d, Φ' '' diskLeaf d = diskLeaf d) ∧ (∀ v, Φ' '' node v = node v) ∧
        ∀ e, Φ' '' edge e = edge e) ∧
      ∀ d, Φ '' (χ (Sum.inr (Sum.inl d)) '' discHole) =
        Φ' '' (χ' (Sum.inr (Sum.inl d)) '' discHole) := by
  choose τ hτ hτD hτe using fun d => h.exists_diskLeafCoordinates h' d
  choose σ hσ hσD hσe using fun d => h'.exists_diskLeafCoordinates h d
  have hmem : ∀ z ∈ planarDisc, ((0 : ℝ), z) ∈ diskLeafDomain := fun z hz =>
    stdDisc_subset_diskLeafDomain (mem_stdDisc_iff.2 ⟨rfl, hz⟩)
  have hστ : ∀ d, ∀ z ∈ planarDisc, σ d (τ d z) = z := fun d z hz =>
    congrArg Prod.snd (h.injOn_diskLeafDomain d (hmem _ (hσD d (hτD d hz))) (hmem z hz)
      ((hσe d _ (hτD d hz)).trans (hτe d z hz)))
  have hτσ : ∀ d, ∀ z ∈ planarDisc, τ d (σ d z) = z := fun d z hz =>
    congrArg Prod.snd (h'.injOn_diskLeafDomain d (hmem _ (hτD d (hσD d hz))) (hmem z hz)
      ((hτe d _ (hσD d hz)).trans (hσe d z hz)))
  choose m hm₁ hm₂ hm₃ using fun d => exists_starLevel_pair (hτ d) (hσ d) (hτD d) (hσD d)
    (hστ d) (hτσ d) (a := 1 / 2) (by norm_num)
  obtain ⟨Φ, C, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    h.exists_holeDiffeomorphs (fun d => diskLevel (m d) ∘ τ d) hm₂ fun d z hz => (hm₃ d z hz).2
  obtain ⟨Φ', C', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ :=
    h'.exists_holeDiffeomorphs (fun d => diskLevel (m d)) hm₁ fun d z hz => (hm₃ d z hz).1
  refine ⟨Φ, Φ', C, C', ⟨a1, a2, a3, a4, a5, fun l => ?_, a9, fun v => ?_, fun e => ?_⟩,
    ⟨b1, b2, b3, b4, b5, fun l => ?_, b9, fun v => ?_, fun e => ?_⟩, fun d => ?_⟩
  · exact (image_congr (a6 l)).trans (image_id' _)
  · exact (image_congr (a7 v)).trans (image_id' _)
  · exact (image_congr (a8 e)).trans (image_id' _)
  · exact (image_congr (b6 l)).trans (image_id' _)
  · exact (image_congr (b7 v)).trans (image_id' _)
  · exact (image_congr (b8 e)).trans (image_id' _)
  · rw [a10 d, b10 d]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, z⟩, ⟨hs, hz, hlt⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨(0, τ d z), ⟨rfl, hτD d hz, hlt⟩, hτe d z hz⟩
    · rintro _ ⟨⟨s, z⟩, ⟨hs, hz, hlt⟩, rfl⟩
      obtain rfl : s = 0 := hs
      refine ⟨(0, σ d z), ⟨rfl, hσD d hz, ?_⟩, hσe d z hz⟩
      show diskLevel (m d) (τ d (σ d z)) < 1
      rw [hτσ d z hz]
      exact hlt

end Motion

end Clasper
