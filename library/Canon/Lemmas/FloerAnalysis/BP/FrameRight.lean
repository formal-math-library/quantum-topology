/-
The partner in the upper piece brought to the right end of the segment.
-/
import Canon.Lemmas.FloerAnalysis.BP.PieceTools
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# The right half of a split frame

When the segment of a pair frame meets the upper circles only at `-1 / 2`, the point at `1` is
pushed to the partner of the basepoint inside their upper piece, off the segment up to `1 / 2`,
and a small shear makes the segment transverse to the lower circles.

## Main definitions

* `FloerAnalysis.BP.IsSplitFrame D Z i u w v Φ O`: the position.

## Main results

* `FloerAnalysis.BP.IsPairFrame.exists_splitFrame`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The chart `Φ` on `O` shows the basepoint `w` at the origin between the further points `u` at
`-1` and `v` at `1`, on a segment that holds no other marked point, misses the lower circles up
to the origin, crosses them transversely after it, and meets the upper circles only at `-1 / 2`,
near which the circle `i` is the vertical line. -/
structure IsSplitFrame (D : PointedDiagram) (Z : Set D.Surface) (i : Fin D.d)
    (u w v : D.Surface) (Φ : ℂ → D.Surface) (O : Set ℂ) : Prop where
  isDisc : IsDisc Φ O
  mem : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O
  left : Φ (-1) = u
  centre : Φ 0 = w
  right : Φ 1 = v
  lower_notMem : ∀ x ∈ Icc (-1 : ℝ) 0, Φ x ∉ ⋃ l, range (D.lower l)
  upper_eq : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (D.upper l) → x = -(1 / 2)
  marked : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ range D.w ∪ Z → x = -1 ∨ x = 0 ∨ x = 1
  cross : ∀ᶠ z in 𝓝 (-(1 / 2) : ℂ), Φ z ∈ range (D.upper i) ↔ z.re = -(1 / 2)
  transverse : ∀ l s, ∀ x ∈ Icc (-1 : ℝ) 1, D.lower l s = Φ x →
    signedArea (HeegaardFloer.velocity (D.lower l) s)
      (curveVelocity (fun t : ℝ => Φ t) x) ≠ 0

variable {D : PointedDiagram} {Z : Set D.Surface} {i : Fin D.d} {u v : D.Surface} {m : Fin D.k}
  {Φ : ℂ → D.Surface} {O : Set ℂ}

/-- **The push.**  A diffeomorphism fixing the upper circles, the other marked points and the
segment up to `1 / 2` carries the point at `1` to the partner of the basepoint. -/
theorem IsPairFrame.exists_push_right (h : IsPairFrame D Z i u (D.w m) Φ O)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v)
    (hupper : HasPointEach D.upper Z)
    (honly : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (D.upper l) → x = -(1 / 2))
    (hvm : v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m)) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) ∧ e (Φ 1) = v ∧
      (∀ x ∈ Icc (-1 : ℝ) (1 / 2), e (Φ x) = Φ x) ∧
      (∀ p ∈ ⋃ l, range (D.upper l), e p = p) ∧ ∀ p ∈ range D.w ∪ Z, p ≠ v → e p = p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set C := ⋃ l, range (D.upper l)
  have hclosed : ∀ l, IsClosed (range (D.upper l)) := fun l =>
    (isCompact_range (D.upper_isSmoothEmbedding l).isEmbedding.continuous).isClosed
  set B := connectedComponentIn Cᶜ (D.w m) with hBdef
  have hBo : IsOpen B := (isClosed_iUnion_of_finite hclosed).isOpen_compl.connectedComponentIn
  have hcont : ContinuousOn Φ O := h.isDisc.contMDiffOn.continuousOn
  have hseg : ∀ {a b : ℝ}, Icc a b ⊆ Icc (-1) 1 →
      ContinuousOn (fun x : ℝ => Φ x) (Icc a b) := fun hab =>
    hcont.comp Complex.continuous_ofReal.continuousOn fun x hx => h.mem x (hab hx)
  -- the segment to the right of `-1 / 2` lies in the piece
  have hin : ∀ x ∈ Ioc (-(1 / 2) : ℝ) 1, Φ x ∈ B := fun x hx => by
    have h0 : ((fun x : ℝ => Φ x) '' Ioc (-(1 / 2) : ℝ) 1) ⊆ Cᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      exact h.upper_notMem y hy
    refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Ioc.image _
      ((hseg subset_rfl).mono fun y hy => ⟨by linarith [hy.1], hy.2⟩)) ?_ h0 ⟨x, hx, rfl⟩
    exact ⟨0, ⟨by norm_num, zero_le_one⟩, by simpa using h.centre⟩
  -- the left part lies outside
  have hout : ∀ x ∈ Ico (-1 : ℝ) (-(1 / 2)), Φ x ∉ B := fun x hx hxB => huv <| by
    have h0 : ((fun x : ℝ => Φ x) '' Ico (-1 : ℝ) (-(1 / 2))) ⊆ Cᶜ := by
      rintro _ ⟨y, hy, rfl⟩ hm
      linarith [honly y ⟨hy.1, by linarith [hy.2]⟩ hm, hy.2]
    have hsub := IsPreconnected.subset_connectedComponentIn (isPreconnected_Ico.image _
      ((hseg subset_rfl).mono fun y hy => ⟨hy.1, by linarith [hy.2]⟩)) ⟨x, hx, rfl⟩ h0
    refine hupper.eq_of_mem (p := D.w m) hu hv ?_ hvm
    rw [connectedComponentIn_eq hxB]
    exact hsub ⟨-1, ⟨le_rfl, by norm_num⟩, by simpa using h.left⟩
  -- the slit
  obtain ⟨δ, hδ, htube⟩ := h.isDisc.exists_vertical_tube (by norm_num) h.mem hclosed
    D.upper_disjoint honly (i := i) (by simpa using h.cross)
  set R : Set ℂ := Ioo (-(1 / 2) : ℝ) 1 ×ℂ Ioo (-δ) δ with hRdef
  have hR : ∀ z ∈ R, z ∈ O ∧ Φ z ∉ C := fun z hz => by
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.1 hz
    obtain ⟨h1, h2⟩ := htube z ⟨by linarith [hre.1], by linarith [hre.2]⟩
      (abs_le.2 ⟨him.1.le, him.2.le⟩)
    exact ⟨h1, fun hm => hre.1.ne' (h2 hm).1⟩
  have hconv : ∀ a b c d : ℝ, Convex ℝ (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
    ((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo c d).linear_preimage Complex.imLm)
  have hRo : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  set N : Set D.Surface := Φ '' R
  have hN : IsOpen N := h.isDisc.isOpen_image hRo fun z hz => (hR z hz).1
  have hNB : N ⊆ B :=
    ((hconv _ _ _ _).isPreconnected.image _
      (hcont.mono fun z hz => (hR z hz).1)).subset_connectedComponentIn
      ⟨0, Complex.mem_reProdIm.2 ⟨⟨by norm_num, by norm_num⟩, ⟨by simpa using hδ, by simpa⟩⟩,
        h.centre⟩ fun y ⟨z, hz, e⟩ => e ▸ (hR z hz).2
  set K : Set D.Surface := (fun x : ℝ => Φ x) '' Icc (-(1 / 2)) (1 / 2)
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (hseg (Icc_subset_Icc (by norm_num) (by norm_num)))).isClosed
  have hKN : K ∩ B ⊆ N := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    have hx' : -(1 / 2) < x := hx.1.lt_of_ne fun e => connectedComponentIn_subset _ _ hxB
      (mem_iUnion.2 ⟨i, by simpa [← e] using h.cross.self_of_nhds.2 (by norm_num)⟩)
    exact ⟨x, Complex.mem_reProdIm.2 ⟨⟨by simpa using hx', by
      simpa using lt_of_le_of_lt hx.2 (by norm_num)⟩, ⟨by simpa using hδ, by simpa⟩⟩, rfl⟩
  have hNK : IsPreconnected (N \ K) := by
    have e : N \ K = Φ '' (R \ (fun x : ℝ => (x : ℂ)) '' Icc (-(1 / 2)) (1 / 2)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
        exact ⟨z, ⟨hz, fun ⟨x, hx, e⟩ => hzK ⟨x, hx, congrArg Φ e⟩⟩, rfl⟩
      · rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun ⟨x, hx, e⟩ => hzs ⟨x, hx, h.isDisc.injOn
          (h.mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hR z hz).1 e⟩⟩
    rw [e]
    refine IsPreconnected.image ?_ Φ (hcont.mono fun z hz => (hR z hz.1).1)
    have e' : R \ (fun x : ℝ => (x : ℂ)) '' Icc (-(1 / 2)) (1 / 2) =
        ((Ioo (-(1 / 2) : ℝ) 1 ×ℂ Ioo 0 δ) ∪ (Ioo (1 / 2 : ℝ) 1 ×ℂ Ioo (-δ) δ)) ∪
          (Ioo (-(1 / 2) : ℝ) 1 ×ℂ Ioo (-δ) 0) := by
      ext z
      simp only [hRdef, Set.mem_sdiff, mem_union, Complex.mem_reProdIm, mem_Ioo]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hne⟩
        rcases lt_trichotomy z.im 0 with h5 | h5 | h5
        · exact Or.inr ⟨⟨h1, h2⟩, h3, h5⟩
        · refine Or.inl (Or.inr ⟨⟨not_le.1 fun h6 => hne ?_, h2⟩, h3, h4⟩)
          exact ⟨z.re, ⟨h1.le, h6⟩, Complex.ext (by simp) (by simp [h5])⟩
        · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h5, h4⟩)
      · rintro ((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) <;>
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> first
            | linarith
            | (rintro ⟨x, hx, rfl⟩
               simp only [Complex.ofReal_re, Complex.ofReal_im] at h1 h3 h4
               linarith [hx.2])
    rw [e']
    have hc : ∀ a b c d : ℝ, IsPreconnected (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
      (hconv a b c d).isPreconnected
    refine IsPreconnected.union ⟨3 / 4, -(δ / 2)⟩ ?_ ?_
      (IsPreconnected.union ⟨3 / 4, δ / 2⟩ ?_ ?_ (hc _ _ _ _) (hc _ _ _ _)) (hc _ _ _ _)
    · exact Or.inr ⟨⟨by norm_num, by norm_num⟩, by show -δ < -(δ / 2); linarith,
        by show -(δ / 2) < δ; linarith⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by show -δ < -(δ / 2); linarith,
        by show -(δ / 2) < 0; linarith⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by show 0 < δ / 2; linarith,
        by show δ / 2 < δ; linarith⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by show -δ < δ / 2; linarith,
        by show δ / 2 < δ; linarith⟩
  -- the push
  set F : Set D.Surface := (range D.w ∪ Z) \ {v}
  have hF : F.Finite := ((finite_range D.w).union hZ.finite).sdiff
  have hU : IsOpen ((B \ K) \ F) := (hBo.sdiff hKc).sdiff hF.isClosed
  have hUc : IsPreconnected ((B \ K) \ F) :=
    SurfaceHomogeneous.isPreconnected_diff_finite (hBo.sdiff hKc)
      (isPreconnected_diff_of_relNeighbourhood isPreconnected_connectedComponentIn
        (by rw [hKc.closure_eq]; exact inter_subset_left) hN hKN hNB hNK) hF
  have h1 : Φ 1 ∈ (B \ K) \ F := by
    refine ⟨⟨by simpa using hin 1 ⟨by norm_num, le_rfl⟩, ?_⟩, fun hm => ?_⟩
    · rintro ⟨x, hx, e⟩
      have := h.isDisc.injOn (h.mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by simpa using h.mem 1 ⟨by norm_num, le_rfl⟩) e
      rw [← Complex.ofReal_one, Complex.ofReal_inj] at this
      linarith [hx.2]
    · rcases h.marked 1 ⟨by norm_num, le_rfl⟩ (by simpa using hm.1) with e | e <;> norm_num at e
  have h2 : v ∈ (B \ K) \ F := by
    refine ⟨⟨hvm, ?_⟩, fun hm => hm.2 rfl⟩
    rintro ⟨x, hx, e⟩
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases h.marked x hx' (Or.inr ((show Φ x = v from e) ▸ hv)) with rfl | rfl
    · linarith [hx.1]
    · refine disjoint_left.1 hZ.disjoint hv (Or.inr ⟨m, ?_⟩)
      rw [← h.centre, ← e]
      simp
  obtain ⟨e, he, hfix, hev⟩ := exists_diffeomorph_push hU hUc h1 h2
  refine ⟨e, he, hev, fun x hx => hfix _ fun hm => ?_, fun p hp => hfix _ fun hm =>
    connectedComponentIn_subset _ _ hm.1.1 hp, fun p hp hpv => hfix _ fun hm => hm.2 ⟨hp, hpv⟩⟩
  rcases lt_or_ge x (-(1 / 2)) with h3 | h3
  · exact hout x ⟨hx.1, h3⟩ hm.1.1
  · exact hm.1.2 ⟨x, ⟨h3, hx.2⟩, rfl⟩

/-- **The split frame.**  A cleared pair frame gives a split frame with the same three points. -/
theorem IsPairFrame.exists_splitFrame (h : IsPairFrame D Z i u (D.w m) Φ O)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v)
    (hupper : HasPointEach D.upper Z)
    (honly : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (D.upper l) → x = -(1 / 2))
    (hvm : v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m)) :
    ∃ Ψ O', IsSplitFrame D Z i u (D.w m) v Ψ O' := by
  obtain ⟨e, he, hev, hleft, hup, hmark⟩ := h.exists_push_right hZ hu hv huv hupper honly hvm
  set Φ' : ℂ → D.Surface := e ∘ Φ
  have hΦ' : IsDisc Φ' O := ⟨h.isDisc.isOpen, e.contMDiff.comp_contMDiffOn h.isDisc.contMDiffOn,
    fun a ha b hb eq => h.isDisc.injOn ha hb (e.injective eq), fun z hz =>
      det_mfderiv_comp_pos (h.isDisc.mdifferentiableAt hz)
        (e.contMDiff.mdifferentiable (by simp) _) (h.isDisc.det_pos z hz) (he _)⟩
  have hiff : ∀ p q : D.Surface, e p = p → (e q = p ↔ q = p) := fun p q hp =>
    ⟨fun hq => e.injective (hq.trans hp.symm), fun hq => hq ▸ hp⟩
  have hupiff : ∀ z, ∀ l, Φ' z ∈ range (D.upper l) ↔ Φ z ∈ range (D.upper l) := fun z l => by
    refine exists_congr fun s => ?_
    rw [eq_comm, eq_comm (a := D.upper l s)]
    exact hiff _ _ (hup _ (mem_iUnion.2 ⟨l, s, rfl⟩))
  have honly' : ∀ x ∈ Icc (-1 : ℝ) 1, Φ' x ∈ ⋃ l, range (D.upper l) → x = -(1 / 2) := by
    intro x hx hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    exact honly x hx (mem_iUnion.2 ⟨l, (hupiff _ l).1 hl⟩)
  have hcross' : ∀ᶠ z in 𝓝 (-(1 / 2) : ℂ), Φ' z ∈ range (D.upper i) ↔ z.re = -(1 / 2) :=
    h.cross.mono fun z hz => (hupiff z i).trans hz
  have hmark' : ∀ x ∈ Icc (-1 : ℝ) 1, Φ' x ∈ range D.w ∪ Z → x = -1 ∨ x = 0 ∨ x = 1 := by
    intro x hx hm
    by_cases hxv : Φ' x = v
    · exact Or.inr (Or.inr (Complex.ofReal_injective (h.isDisc.injOn (h.mem x hx)
        (by simpa using h.mem 1 ⟨by norm_num, le_rfl⟩)
        (e.injective (hxv.trans (by simpa using hev.symm))))))
    · have := (hiff _ _ (hmark _ hm hxv)).1 rfl
      rcases h.marked x hx (this ▸ hm) with r | r
      exacts [Or.inl r, Or.inr (Or.inl r)]
  have hfix : ∀ x ∈ Icc (-1 : ℝ) (1 / 2), Φ' x = Φ x := hleft
  have hlow : ∀ x ∈ Icc (-1 : ℝ) 1, Φ' x ∈ ⋃ l, range (D.lower l) → 1 / 2 < x ∧ x < 1 := by
    intro x hx hm
    refine ⟨not_le.1 fun hle => h.lower_notMem x hx (hfix x ⟨hx.1, hle⟩ ▸ hm),
      hx.2.lt_of_ne fun e' => ?_⟩
    rw [e', show Φ' ((1 : ℝ) : ℂ) = v by simpa [Φ'] using hev] at hm
    exact disjoint_left.1 hZ.disjoint hv (Or.inl (Or.inl hm))
  -- thin rectangles
  have hclosed : ∀ l, IsClosed (range (D.upper l)) := fun l =>
    (isCompact_range (D.upper_isSmoothEmbedding l).isEmbedding.continuous).isClosed
  have hlclosed : IsClosed (⋃ l, range (D.lower l)) := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (D.lower_isSmoothEmbedding l).isEmbedding.continuous).isClosed
  obtain ⟨δ₁, hδ₁, ht₁⟩ := hΦ'.exists_vertical_tube (by norm_num) h.mem hclosed D.upper_disjoint
    honly' (i := i) (by simpa using hcross')
  obtain ⟨δ₂, hδ₂, ht₂⟩ := hΦ'.exists_tube (a := -1) (b := 0) (by norm_num)
    (fun x hx => h.mem x ⟨hx.1, hx.2.trans zero_le_one⟩)
    (C := ⋃ l, range (D.lower l)) (p := fun _ => False) fun x hx => by
      have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans zero_le_one⟩
      exact ((hΦ'.contMDiffOn.continuousOn.continuousAt (hΦ'.isOpen.mem_nhds (h.mem x hx'))
        ).eventually (hlclosed.isOpen_compl.mem_nhds fun hm => by
          linarith [(hlow x hx' hm).1, hx.2])).mono fun z hz hm => hz hm
  obtain ⟨δ₃, hδ₃, ht₃⟩ := hΦ'.exists_tube (a := -1) (b := 1) (by norm_num) h.mem
    (C := range D.w ∪ Z) (p := fun z => z = -1 ∨ z = 0 ∨ z = 1) fun x hx => by
      have hc := hΦ'.contMDiffOn.continuousOn.continuousAt (hΦ'.isOpen.mem_nhds (h.mem x hx))
      filter_upwards [hΦ'.isOpen.mem_nhds (h.mem x hx), hc.eventually
        ((((finite_range D.w).union hZ.finite).sdiff (t := {Φ' x})).isClosed.isOpen_compl.mem_nhds
          fun hm => hm.2 rfl)] with z hzO hz hm
      have hzx : Φ' z = Φ' x := by_contra fun hne => hz ⟨hm, hne⟩
      obtain rfl := hΦ'.injOn hzO (h.mem x hx) hzx
      rcases hmark' x hx (hzx ▸ hm) with rfl | rfl | rfl <;> norm_num
  -- the shear
  set ρ : ℝ → ℝ := fun x => x * (1 - x ^ 2) * (x + 1 / 2)
  have hρ : ContDiff ℝ ∞ ρ := by fun_prop
  have hρb : ∀ x ∈ Icc (-1 : ℝ) 1, |ρ x| ≤ 2 := fun x hx => by
    have h1 : |x| ≤ 1 := abs_le.2 hx
    have h2 : |1 - x ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith [hx.1, hx.2], by nlinarith⟩
    have h3 : |x + 1 / 2| ≤ 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |ρ x| = |x| * |1 - x ^ 2| * |x + 1 / 2| := by simp only [ρ, abs_mul]
      _ ≤ 1 * 1 * 2 := by gcongr
      _ = 2 := by norm_num
  set ε := min δ₁ (min δ₂ δ₃) / 2
  obtain ⟨r, hr, hrO, htr⟩ := exists_transverse_shear hΦ' h.mem
    (c := fun l => D.lower l) (fun l => (D.lower_isSmoothEmbedding l).contMDiff) hρ
    (fun l s x hx e' => Or.inl (by
      obtain ⟨h1, h2⟩ := hlow x hx (mem_iUnion.2 ⟨l, s, e'⟩)
      exact mul_ne_zero (mul_ne_zero (by linarith) (by nlinarith)) (by linarith)))
    (ε := ε) (by positivity)
  have him : ∀ x ∈ Icc (-1 : ℝ) 1, |(shear ρ r x).im| ≤ min δ₁ (min δ₂ δ₃) := fun x hx => by
    simp only [shear_im, Complex.ofReal_im, Complex.ofReal_re, zero_add, abs_mul]
    calc |r| * |ρ x| ≤ ε * 2 := by gcongr; exact hρb x hx
      _ = min δ₁ (min δ₂ δ₃) := by simp only [ε]; ring
  have hzero : ∀ x : ℝ, ρ x = 0 → shear ρ r x = x := fun x hx => by simp [shear, hx]
  have hρ0 : ρ (-1) = 0 ∧ ρ 0 = 0 ∧ ρ 1 = 0 ∧ ρ (-(1 / 2)) = 0 := by simp [ρ]
  refine ⟨Φ' ∘ shear ρ r, _, hΦ'.comp_shear r hρ, fun x hx => hrO x hx, ?_, ?_, ?_,
    fun x hx hm => ?_, fun x hx hm => ?_, fun x hx hm => ?_, ?_, fun l s x hx => htr l s x hx⟩
  · have := hzero (-1) hρ0.1
    rw [Complex.ofReal_neg, Complex.ofReal_one] at this
    show Φ' (shear ρ r (-1)) = u
    rw [this, show Φ' (-1) = Φ (-1) by simpa using hfix (-1) ⟨le_rfl, by norm_num⟩, h.left]
  · have := hzero 0 hρ0.2.1
    rw [Complex.ofReal_zero] at this
    show Φ' (shear ρ r 0) = D.w m
    rw [this, show Φ' 0 = Φ 0 by simpa using hfix 0 ⟨by norm_num, by norm_num⟩, h.centre]
  · have := hzero 1 hρ0.2.2.1
    rw [Complex.ofReal_one] at this
    show Φ' (shear ρ r 1) = v
    rw [this]
    exact hev
  · exact (ht₂ _ ⟨by simp [shear_re]; linarith [hx.1], by simp [shear_re]; linarith [hx.2]⟩
      ((him x ⟨hx.1, hx.2.trans zero_le_one⟩).trans (min_le_of_right_le (min_le_left _ _)))).2 hm
  · have := ((ht₁ _ ⟨by simp [shear_re]; linarith [hx.1], by simp [shear_re]; linarith [hx.2]⟩
      ((him x hx).trans (min_le_left _ _))).2 hm).1
    simpa [shear_re] using this
  · have := (ht₃ _ ⟨by simp [shear_re]; linarith [hx.1], by simp [shear_re]; linarith [hx.2]⟩
      ((him x hx).trans (min_le_of_right_le (min_le_right _ _)))).2 hm
    rcases this with e' | e' | e'
    · exact Or.inl (by simpa [shear_re] using congrArg Complex.re e')
    · exact Or.inr (Or.inl (by simpa [shear_re] using congrArg Complex.re e'))
    · exact Or.inr (Or.inr (by simpa [shear_re] using congrArg Complex.re e'))
  · have h0 := hzero (-(1 / 2)) hρ0.2.2.2
    have ht : Tendsto (shear ρ r) (𝓝 (-(1 / 2) : ℂ)) (𝓝 (-(1 / 2) : ℂ)) := by
      have := (contDiff_shear r hρ).continuous.tendsto (-(1 / 2) : ℂ)
      rwa [show shear ρ r (-(1 / 2) : ℂ) = -(1 / 2) by simpa using h0] at this
    filter_upwards [ht.eventually hcross'] with z hz
    simpa [shear_re] using hz

end FloerAnalysis.BP

end
