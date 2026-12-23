import Canon.Bridge.Proofs.Skein.Ribbon.PieceMove

/-!
# Straight slices from moves along pieces

A picture with the points and coupons of a slice, framed to the left and directed as the slice
where that is not horizontal and has no coupon, is a slice. So a move along pieces whose targets
cover a straight
slice, and which is trivial near the faces, gives a graph that shows a straight slice.

## Main results

* `RibbonSkein.OtherBridge.isSlice_of_ribbonSet_eq`.
* `RibbonSkein.OtherBridge.PieceMove.exists_isStraightSlice`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox openColumn
  IsFramedLeft coord IsStrands IsVertical IsElementary IsSlice IsStraightRow)

universe u v w


variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section Picture

variable {P Q : SpacePicture κ Coupon}

/-- Strands of a picture are strands of one with the same points, framed to the left and directed
alike where the first is not horizontal. -/
theorem isStrands_of_ribbonSet_eq {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrands Q e lo hi γ)
        (hset : P.ribbonSet = Q.ribbonSet)
    (hleft : ∀ d ∈ P.ribbons, IsFramedLeft d)
    (hoff : ∀ i, ∀ y ∈ Ioo (lo i) (hi i), ∀ c ∈ Q.coupons, γ i y ∉ range c.1)
    (hsign : ∀ d ∈ P.ribbons, ∀ d' ∈ Q.ribbons, d.framed.proj = d'.framed.proj →
      coord 1 d'.direction ≠ 0 → (∀ c ∈ Q.coupons, d'.framed.proj ∉ range c.1) →
        d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction) :
    IsStrands P e lo hi γ := by
  obtain ⟨hc, hy, hQ, hd⟩ := h
  refine ⟨hc, hy, hset.trans hQ, fun d hdP => ⟨hleft d hdP, fun i y hyi he => ?_⟩⟩
  have hm : d.framed.proj ∈ Q.ribbonSet := hset ▸ mem_image_of_mem _ hdP
  obtain ⟨d', hd', he'⟩ := hm
  obtain ⟨hcol, hdir⟩ := (hd d' hd').2 i y hyi (he'.trans he)
  have hne : coord 1 d'.direction ≠ 0 := by
    cases hb : (e i).2 <;> simp only [hb, cond_true, cond_false] at hdir
    exacts [hdir.ne, hdir.ne']
  obtain ⟨hcol', hpos⟩ := hsign d hdP d' hd' he'.symm hne fun c hc =>
    (show d'.framed.proj = γ i y from he'.trans he) ▸ hoff i y hyi c hc
  refine ⟨hcol'.trans hcol, ?_⟩
  cases hb : (e i).2 <;> simp only [hb, cond_true, cond_false] at hdir ⊢
  exacts [neg_of_mul_pos_left hpos hdir.le, pos_of_mul_pos_left hpos hdir.le]

/-- **Slices from points and signs.** A picture with the points and coupons of a slice, framed to
the left and directed alike where the slice is not horizontal and has no coupon, is a slice. -/
theorem isSlice_of_ribbonSet_eq {x : SlicedTangle.Slice κ Coupon} {a b : ℝ} (h : IsSlice Q x a b)
    (hset : P.ribbonSet = Q.ribbonSet) (hc : P.coupons = Q.coupons)
    (hleft : ∀ d ∈ P.ribbons, IsFramedLeft d)
    (hsign : ∀ d ∈ P.ribbons, ∀ d' ∈ Q.ribbons, d.framed.proj = d'.framed.proj →
      coord 1 d'.direction ≠ 0 → (∀ c ∈ Q.coupons, d'.framed.proj ∉ range c.1) →
        d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction) :
    IsSlice P x a b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  have hpts : P.points = Q.points := by simp only [RibbonPicture.points, hset, hc]
  have hcU : ∀ U, (P.restrict U).coupons = (Q.restrict U).coupons := fun U => by
    ext c
    exact and_congr_left fun _ => Set.ext_iff.1 hc c
  have hsU : ∀ U, (P.restrict U).ribbonSet = (Q.restrict U).ribbonSet := fun U => by
    simp only [Canon.Skein.RibbonTangle.restrict_ribbonSet, hset]
  have hst : ∀ (U) {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ →
      EuclideanSpace ℝ (Fin 3)},
      IsStrands (Q.restrict U) e lo hi γ →
      (∀ c ∈ (Q.restrict U).coupons, ∀ i, ∀ y ∈ Ioo (lo i) (hi i), γ i y ∉ range c.1) →
      IsStrands (P.restrict U) e lo hi γ := by
    intro U n e lo hi γ hs hoff
    refine isStrands_of_ribbonSet_eq hs (hsU U) (fun d hd => hleft d hd.1)
      (fun i y hy c hc => hoff c hc i y hy)
      fun d hd d' hd' he hne hno => hsign d hd.1 d' hd'.1 he hne fun c hc hmem => ?_
    obtain ⟨p, hp⟩ := hmem
    exact hno c ⟨hc, p, hp ▸ hd'.2⟩ ⟨p, hp⟩
  have hv : ∀ (U) {s : List (TangleEnd κ)}, IsVertical (Q.restrict U) s a b →
      IsVertical (P.restrict U) s a b := fun U {_} hv => by
    obtain ⟨h0, γ, hγ, hord⟩ := hv
    exact ⟨(hcU U).trans h0, γ, hst U hγ (h0.symm ▸ fun c hc => hc.elim), hord⟩
  refine ⟨p, q, hp, hq, hpq, fun z hz' => hz z (hpts ▸ hz'), hv _ hl, ?_, hv _ hr⟩
  cases hg : x.gen with
  | crossing e e' o =>
    rw [hg] at hm
    obtain ⟨h0, γ, m, hmm, hγ, hrest⟩ := hm
    exact ⟨(hcU _).trans h0, γ, m, hmm, hst _ hγ (h0.symm ▸ fun c hc => hc.elim), hrest⟩
  | cup e =>
    rw [hg] at hm
    obtain ⟨h0, γ, m, hmm, hγ, hrest⟩ := hm
    exact ⟨(hcU _).trans h0, γ, m, hmm, hst _ hγ (h0.symm ▸ fun c hc => hc.elim), hrest⟩
  | cap e =>
    rw [hg] at hm
    obtain ⟨h0, γ, m, hmm, hγ, hrest⟩ := hm
    exact ⟨(hcU _).trans h0, γ, m, hmm, hst _ hγ (h0.symm ▸ fun c hc => hc.elim), hrest⟩
  | coupon box =>
    rw [hg] at hm
    obtain ⟨c, r, w, γ, hr', hw, ha, hb, hQ, hγ, hrest⟩ := hm
    refine ⟨c, r, w, γ, hr', hw, ha, hb, (hcU _).trans hQ, hst _ hγ ?_, hrest⟩
    intro c' hc' i y hy
    rw [hQ, mem_singleton_iff] at hc'
    rintro ⟨s, hs⟩
    have h1 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) hs
    simp only [hc', hγ.2.1 i y (Ioo_subset_Icc_self hy)] at h1
    have hval : (c + (r * (s : ℝ × ℝ).1) • EuclideanSpace.single 0 1 +
        (w * (s : ℝ × ℝ).2) • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 1 = c 1 + w *
            (s : ℝ × ℝ).2 := by
      simp
    rw [Canon.Skein.flatCoupon, hval] at h1
    have hlo := mul_nonneg hw.le s.2.1.2
    have hhi := mul_le_of_le_one_right hw.le s.2.2.2
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i h1 hy
    · intro h1 hy
      simp only [Fin.append_left] at hy
      linarith [hy.2]
    · intro h1 hy
      simp only [Fin.append_right] at hy
      linarith [hy.1]

end Picture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
      {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A straight row of the nested places is seen alike in every slab around it. -/
theorem isNestRow_iff_slab {s : List (TangleEnd κ)} {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsNestRow φ T s a' b' ↔
      IsStraightRow (slabPicture φ T a b) s (fun j => nestPlace j) a' b' := by
  have e : (slabPicture φ T a' b').restrict (columnBox a' b') =
      (slabPicture φ T a b).restrict (columnBox a' b') := by
    refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
    · constructor
      · rintro ⟨⟨d₁, hd₁, rfl⟩, hm⟩
        exact ⟨⟨d₁, ⟨hd₁.1, Canon.Skein.columnBox_subset ha hb hm⟩, rfl⟩, hm⟩
      · rintro ⟨⟨d₁, hd₁, rfl⟩, hm⟩
        exact ⟨⟨d₁, ⟨hd₁.1, hm⟩, rfl⟩, hm⟩
    · exact ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc.1, p, Canon.Skein.columnBox_subset ha hb hp⟩, p, hp⟩,
        fun ⟨hc, p, hp⟩ => ⟨⟨hc.1, p, hp⟩, p, hp⟩⟩
  exact ⟨fun h => IsStraightRow.congr h e.symm, fun h => h.congr e⟩

namespace PieceMove

/-- **A straight slice from a move.** A move along pieces onto the points and coupons of a straight
slice, which keeps the signs of the vertical directions and does nothing near the faces, gives a
graph that shows that straight slice. -/
theorem exists_isStraightSlice [T2Space M] (m : PieceMove φ T a b) (hφ : IsPositiveEmbedding o φ)
    {x : SlicedTangle.Slice κ Coupon} {η : ℝ}
    {Q : SpacePicture κ Coupon} (hQ : IsSlice Q x a b)
    (hin : ∀ z ∈ Q.points, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Icc a b) (hη : 0 < η)
    (hηab : 2 * η < b - a)
    (hlow : IsStraightRow Q x.src (fun j => nestPlace j) a (a + η))
    (hhigh : IsStraightRow Q x.tgt (fun j => nestPlace j) (b - η) b)
    (hTlow : IsNestRow φ T x.src a (a + η)) (hThigh : IsNestRow φ T x.tgt (b - η) b)
    (hset : ⋃ i, (fun u => m.path i u + m.disp i u) '' Icc (m.lo i) (m.hi i) = Q.ribbonSet)
    (hcoupons : (fun c => ((fun q => q + m.bodyDisp q) ∘ c.1, c.2)) ''
      (slabPicture φ T a b).coupons = Q.coupons)
    (hsign : ∀ i, ∀ u ∈ Icc (m.lo i) (m.hi i), ∀ d' ∈ Q.ribbons,
      d'.framed.proj = m.path i u + m.disp i u → coord 1 d'.direction ≠ 0 →
      (∀ c ∈ Q.coupons, d'.framed.proj ∉ range c.1) →
        ∀ d ∈ (slabPicture φ T a b).ribbons, d.framed.proj = m.path i u →
          d.colour = d'.colour ∧ 0 < ((show (EuclideanSpace ℝ (Fin 3)) from d.direction.2) +
            m.param i d.direction.2 • deriv (m.disp i) u) 1 * coord 1 d'.direction)
    (hface : ∀ i, ∀ u ∈ Icc (m.lo i) (m.hi i),
      (m.path i u + m.disp i u) 1 ∈ Icc a (a + η) ∪ Icc (b - η) b →
        m.disp i u = 0 ∧ deriv (m.disp i) u = 0) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  obtain ⟨T', hmove, hset', hcoup, hrib⟩ := m.exists_isMovedIn hφ
  rw [hset] at hset'
  rw [hcoupons] at hcoup
  have hpts : (slabPicture φ T' a b).points = Q.points := by
    simp only [RibbonPicture.points, hset', hcoup]
  have hpiece : ∀ d' ∈ (slabPicture φ T' a b).ribbons, ∃ i, ∃ u ∈ Icc (m.lo i) (m.hi i),
      d'.framed.proj = m.path i u + m.disp i u := fun d' hd' => by
    have hm : d'.framed.proj ∈ Q.ribbonSet := hset' ▸ mem_image_of_mem _ hd'
    rw [← hset] at hm
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hm
    exact ⟨i, u, hu, he.symm⟩
  refine ⟨T', hmove, hset', hcoup, ⟨?_, fun z hz => hin z (hpts ▸ hz), η, hη, hηab, ?_, ?_⟩⟩
  · refine isSlice_of_ribbonSet_eq hQ hset' hcoup (fun d' hd' => (hrib d' hd').1)
      fun d' hd' d'' hd'' he hne hno => ?_
    obtain ⟨i, u, hu, hp⟩ := hpiece d' hd'
    obtain ⟨-, d, hd, hcol, hdir⟩ := hrib d' hd'
    obtain ⟨hdp, hdd⟩ := hdir i u hu hp
    obtain ⟨hc, hpos⟩ := hsign i u hu d'' hd'' (he.symm.trans hp) hne hno d hd hdp
    refine ⟨hcol.trans hc, ?_⟩
    rw [show coord 1 d'.direction = (show (EuclideanSpace ℝ (Fin 3)) from d'.direction.2)
        1 from rfl,
      show (show (EuclideanSpace ℝ (Fin 3)) from d'.direction.2) = _ from hdd]
    exact hpos
  all_goals
    have key : ∀ (s : List (TangleEnd κ)) (a' b' : ℝ),
        Icc a' b' ⊆ Icc a (a + η) ∪ Icc (b - η) b →
        IsStraightRow Q s (fun j => nestPlace j) a' b' → IsNestRow φ T s a' b' →
        IsStraightRow (slabPicture φ T' a b) s (fun j => nestPlace j) a' b' := by
      intro s a' b' hband hQr hTr
      have hab' : Icc a' b' ⊆ Icc a b := fun y hy => by
        rcases hband hy with h | h
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
      refine ⟨hQr.strictMono, hQr.abs_lt, ?_, fun j y hy => hset' ▸ hQr.covered j y hy,
        fun d' hd' hbox => ?_⟩
      · refine Eq.trans ?_ hQr.coupons
        ext c
        exact and_congr_left fun _ => Set.ext_iff.1 hcoup c
      obtain ⟨i, u, hu, hp⟩ := hpiece d' hd'
      obtain ⟨hleft, d, hd, hcol, hdir⟩ := hrib d' hd'
      obtain ⟨hdp, hdd⟩ := hdir i u hu hp
      obtain ⟨h0, hd0⟩ := hface i u hu (hp ▸ hband hbox.2.2)
      rw [h0, add_zero] at hp
      rw [hd0, smul_zero, add_zero] at hdd
      obtain ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩ : ∃ d₀, (∃ d₁ ∈ ((spacePicture φ T).restrict
          (columnBox a b)).ribbons, flattenPoint d₁ = d₀) ∧ d₀ = d := ⟨d, hd, rfl⟩
      have hbox₀ : d₀.framed.proj ∈ columnBox a' b' := by
        have e : d₀.framed.proj = d'.framed.proj := hdp.trans hp.symm
        exact e ▸ hbox
      obtain ⟨j, hj0, hj2, -, hend, hx, hz⟩ :=
        hTr.straight (flattenPoint d₀) ⟨d₀, ⟨hd₀.1, hbox₀⟩, rfl⟩ hbox₀
      have e : (flattenPoint d₀).framed.proj = d'.framed.proj := hdp.trans hp.symm
      have hk : ∀ k, coord k d'.direction = coord k (flattenPoint d₀).direction := fun k =>
        congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v k) hdd
      refine ⟨j, e ▸ hj0, e ▸ hj2, hleft, ?_, (hk 0).trans hx, (hk 2).trans hz⟩
      obtain ⟨hec, hes⟩ := hend
      exact ⟨hcol.trans hec, (hk 1).symm ▸ hes⟩
  · exact (isNestRow_iff_slab le_rfl (by linarith)).2 (key x.src a
      (a + η) subset_union_left hlow hTlow)
  · exact (isNestRow_iff_slab (by linarith) le_rfl).2 (key x.tgt
      (b - η) b subset_union_right hhigh hThigh)

end PieceMove

end RibbonSkein.OtherBridge
