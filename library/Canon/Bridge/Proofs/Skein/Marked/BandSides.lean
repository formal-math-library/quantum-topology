/-
The sides of the bands of a marked surface along pieces inside them.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Skein.Cut.BandLift
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Tangle.ArcInCurve

/-!
# Sides of bands

The two velocities at a point of a system of bands give a linear form on vectors, the volume
with them, whose sign says on which side of the band a vector points.  An immersed rectangle
inside the bands lies in one of them and, being the band in other parameters, gives at all its
points the same side or at all of them the opposite one.  So two systems which share such a piece
have sides that agree or disagree along all of it.

## Main definitions and results

* `Skein.MarkedBridge.frameVol`: the form of a system of bands.
* `Skein.MarkedBridge.exists_frameVol_piece`: an immersed rectangle inside the bands.
* `Skein.MarkedBridge.exists_frameVol_common_piece`: a piece of two systems.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A smooth map of the rectangle with injective differential. -/
structure IsPiece (f : ℝ × ℝ → F × ℝ) : Prop where
  /-- The map is smooth on the rectangle. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f bandRect
  /-- Its differential along the rectangle is injective. -/
  immersion : ∀ p ∈ bandRect,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel f bandRect p)

/-- The velocities along and across a band of a system at one of its points. -/
def IsFrameAt {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (x : F × ℝ)
    (V : Vec3 × Vec3) : Prop :=
  (∃ j, ∃ p ∈ bandRect, a j p = x ∧ V = (bandVel (a j) p, bandAcross (a j) p)) ∨
    ∃ i p, |p.2| ≤ 1 ∧ c i p = x ∧ V = (loopVel (c i) p, loopAcross (c i) p)

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- A point of a system of bands has one pair of velocities. -/
theorem IsFrameAt.unique (h : IsBandSystem thickeningModel c a) {x : F × ℝ} {V W : Vec3 × Vec3}
    (hV : IsFrameAt c a x V) (hW : IsFrameAt c a x W) : V = W := by
  have hd : ∀ j, ∀ p ∈ bandRect, ∀ i (q : ℝ × ℝ), |q.2| ≤ 1 → a j p ≠ c i q :=
    fun j p hp i q hq e => disjoint_left.1 h.2.2.2.2.2 ⟨i, q.1, q.2, hq, rfl⟩
      (mem_iUnion.2 ⟨j, p, hp, e⟩)
  rcases hV with ⟨j, p, hp, rfl, rfl⟩ | ⟨i, p, hp, rfl, rfl⟩ <;>
    rcases hW with ⟨j', q, hq, e, rfl⟩ | ⟨i', q, hq, e, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h.2.2.2.1 j' j q hq p hp e
    rfl
  · exact absurd e.symm (hd j p hp i' q hq)
  · exact absurd e (hd j' q hq i p hp)
  · obtain ⟨rfl, ht, k, hk⟩ := h.1.2.2.2.1 i i' p.1 p.2 q.1 q.2 hp hq e.symm
    rw [show q = (p.1 + k, p.2) from Prod.ext hk ht.symm]
    exact (Prod.ext (mfderiv_band_add_int (h.1.1 i) (h.1.2.1 i) k p _)
      (mfderiv_band_add_int (h.1.1 i) (h.1.2.1 i) k p _)).symm

variable [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The volume with the velocities of the band through a point. -/
def frameVol (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (x : F × ℝ) (w : Vec3) :
    ℝ :=
  vol o x.1 (Classical.epsilon (IsFrameAt c a x)).1 (Classical.epsilon (IsFrameAt c a x)).2 w

/-- The form at a point of a rectangle. -/
theorem frameVol_arc (h : IsBandSystem thickeningModel c a) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (w : Vec3) :
    frameVol o c a (a j p) w = vol o (a j p).1 (bandVel (a j) p) (bandAcross (a j) p) w := by
  have hV : IsFrameAt c a (a j p) (bandVel (a j) p, bandAcross (a j) p) :=
    .inl ⟨j, p, hp, rfl, rfl⟩
  rw [frameVol, IsFrameAt.unique h (Classical.epsilon_spec ⟨_, hV⟩) hV]

/-- The form at a point of an annulus. -/
theorem frameVol_loop (h : IsBandSystem thickeningModel c a) (i : Fin n) {p : ℝ × ℝ}
    (hp : |p.2| ≤ 1) (w : Vec3) :
    frameVol o c a (c i p) w = vol o (c i p).1 (loopVel (c i) p) (loopAcross (c i) p) w := by
  have hV : IsFrameAt c a (c i p) (loopVel (c i) p, loopAcross (c i) p) :=
    .inr ⟨i, p, hp, rfl, rfl⟩
  rw [frameVol, IsFrameAt.unique h (Classical.epsilon_spec ⟨_, hV⟩) hV]

/-- The volume with two combinations of two vectors. -/
theorem vol_combination (x : F) (A B : Vec3) (u v : ℝ × ℝ) (w : Vec3) :
    vol o x (u.1 • A + u.2 • B) (v.1 • A + v.2 • B) w =
      (u.1 * v.2 - u.2 * v.1) * vol o x A B w := by
  simp [vol, det3, SmoothDisc.cross]
  ring

include o in
/-- The velocities of a piece are transversal to some vector. -/
theorem IsPiece.exists_vol_ne_zero {f : ℝ × ℝ → F × ℝ} (hf : IsPiece f) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : ∃ w, vol o (f p).1 (bandVel f p) (bandAcross f p) w ≠ 0 :=
  MarkedBridge.exists_vol_ne_zero o _ (linearIndependent_pair_of_injective (hf.immersion p hp)
    (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), (1 : ℝ))) (by norm_num))

/-- A continuous function on the rectangle without zeros has one sign. -/
theorem mul_pos_of_continuousOn_bandRect {d : ℝ × ℝ → ℝ} (hd : ContinuousOn d bandRect)
    (h0 : ∀ p ∈ bandRect, d p ≠ 0) :
    ∀ p ∈ bandRect, ∀ q ∈ bandRect, 0 < d p * d q := by
  intro p hp q hq
  by_contra hle
  have hlt : d p * d q < 0 := (not_lt.1 hle).lt_of_ne (mul_ne_zero (h0 p hp) (h0 q hq))
  have hz : (0 : ℝ) ∈ d '' bandRect := by
    rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact convex_rect.isPreconnected.intermediate_value hq hp hd ⟨h2.le, h1.le⟩
    · exact convex_rect.isPreconnected.intermediate_value hp hq hd ⟨h1.le, h2.le⟩
  obtain ⟨r, hr, e⟩ := hz
  exact h0 r hr e

variable [T2Space F]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A point lies in one band of a system. -/
theorem tangleBand_unique (h : IsBandSystem thickeningModel c a) {x : F × ℝ}
    {k k' : Fin n ⊕ Fin m} (hk : x ∈ tangleBand c a k) (hk' : x ∈ tangleBand c a k') :
    k = k' := by
  have hd := disjoint_left.1 h.2.2.2.2.2
  rcases k with i | j <;> rcases k' with i' | j'
  · by_contra hne
    exact disjoint_left.1 (h.1.pairwise_disjoint_band fun e => hne (congrArg Sum.inl e)) hk hk'
  · exact absurd (mem_iUnion.2 ⟨j', hk'⟩)
      (hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i, hk⟩))
  · exact absurd (mem_iUnion.2 ⟨j, hk⟩)
      (hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i', hk'⟩))
  · obtain ⟨p, hp, rfl⟩ := hk
    obtain ⟨q, hq, e⟩ := hk'
    exact congrArg Sum.inr (h.2.2.2.1 j' j q hq p hp e).1.symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A continuous rectangle inside a system of bands lies in one band. -/
theorem exists_subset_tangleBand (h : IsBandSystem thickeningModel c a) {f : ℝ × ℝ → F × ℝ}
    (hf : ContinuousOn f bandRect) (himg : f '' bandRect ⊆ bandSystemSet c a) :
    ∃ k, f '' bandRect ⊆ tangleBand c a k := by
  refine TangleB.exists_subset_of_isPreconnected (convex_rect.isPreconnected.image f hf)
    ⟨_, mem_image_of_mem f (show ((0 : ℝ), (0 : ℝ)) ∈ bandRect from
      mem_bandRect_end (.inl rfl) ⟨by norm_num, zero_le_one⟩)⟩
    (fun k => ?_) (fun k k' hne => disjoint_left.2 fun x hx hx' =>
      hne (tangleBand_unique h hx hx'))
    (himg.trans (bandSystemSet_eq_iUnion_tangleBand c a).subset)
  cases k with
  | inl i => exact (h.1.isCompact_band i).isClosed
  | inr j =>
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (h.2.1 j).continuousOn).isClosed

/-- **An immersed rectangle inside a system of bands** is a band in other parameters: its volume
is the form of the system times a factor of one sign. -/
theorem exists_frameVol_piece (h : IsBandSystem thickeningModel c a) {f : ℝ × ℝ → F × ℝ}
    (hf : IsPiece f) (himg : f '' bandRect ⊆ bandSystemSet c a) :
    ∃ d : ℝ × ℝ → ℝ, (∀ p ∈ bandRect, ∀ q ∈ bandRect, 0 < d p * d q) ∧
      ∀ p ∈ bandRect, ∀ w,
        vol o (f p).1 (bandVel f p) (bandAcross f p) w = d p * frameVol o c a (f p) w := by
  obtain ⟨θ, hθ, hframe⟩ : ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ θ bandRect ∧
      ∀ p ∈ bandRect, ∃ A B : Vec3, IsFrameAt c a (f p) (A, B) ∧ ∀ v : ℝ × ℝ,
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel f bandRect p v : Vec3) =
          (fderivWithin ℝ θ bandRect p v).1 • A + (fderivWithin ℝ θ bandRect p v).2 • B := by
    obtain ⟨k, hk⟩ := exists_subset_tangleBand h hf.smooth.continuousOn himg
    cases k with
    | inl i =>
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
        mem_bandRect_end (.inl rfl) ⟨by norm_num, zero_le_one⟩
      obtain ⟨q₀, hq₀, e₀⟩ := hk (mem_image_of_mem f h00)
      obtain ⟨θ, hθc, -, hθ⟩ :=
        h.1.exists_continuousOn_lift i hf.smooth.continuousOn hk h00 (abs_le.2 hq₀.2) e₀
      have hθs := h.1.contDiffOn_of_lift i hf.smooth hθc hθ
      refine ⟨θ, hθs, fun p hp => ⟨loopVel (c i) (θ p), loopAcross (c i) (θ p),
        .inr ⟨i, θ p, (hθ p hp).1, (hθ p hp).2, rfl⟩, fun v => ?_⟩⟩
      rw [mfderivWithin_congr (f₁ := f) (f := c i ∘ θ) (fun q hq => (hθ q hq).2.symm)
          (hθ p hp).2.symm,
        mfderiv_comp_mfderivWithin p ((h.1.1 i).mdifferentiableAt (by simp))
          ((hθs.differentiableOn (by simp)) p hp).mdifferentiableWithinAt
          (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin]
      exact loop_apply (c i) (θ p) (fderivWithin ℝ θ bandRect p v)
    | inr j =>
      obtain ⟨θ, hθs, hm, hθ⟩ := exists_contDiffOn_rect_transition hf.smooth (h.2.1 j)
        (fun p hp q hq e => (h.2.2.2.1 j j p hp q hq e).2) (h.2.2.1 j) hk
      refine ⟨θ, hθs, fun p hp => ⟨bandVel (a j) (θ p), bandAcross (a j) (θ p),
        .inl ⟨j, θ p, hm hp, hθ p hp, rfl⟩, fun v => ?_⟩⟩
      rw [mfderivWithin_congr (f₁ := f) (f := a j ∘ θ) (fun q hq => (hθ q hq).symm)
          (hθ p hp).symm,
        mfderivWithin_comp p (((h.2.1 j).mdifferentiableOn (by simp)) _ (hm hp))
          ((hθs.differentiableOn (by simp)) p hp).mdifferentiableWithinAt hm
          (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin]
      exact band_apply (a j) (θ p) (fderivWithin ℝ θ bandRect p v)
  set d : ℝ × ℝ → ℝ := fun p =>
    (fderivWithin ℝ θ bandRect p (1, 0)).1 * (fderivWithin ℝ θ bandRect p (0, 1)).2 -
      (fderivWithin ℝ θ bandRect p (1, 0)).2 * (fderivWithin ℝ θ bandRect p (0, 1)).1
  have hvol : ∀ p ∈ bandRect, ∀ w,
      vol o (f p).1 (bandVel f p) (bandAcross f p) w = d p * frameVol o c a (f p) w := by
    intro p hp w
    obtain ⟨A, B, hV, hv⟩ := hframe p hp
    have e1 : bandVel f p = _ := hv ((1 : ℝ), (0 : ℝ))
    have e2 : bandAcross f p = _ := hv ((0 : ℝ), (1 : ℝ))
    rw [frameVol, IsFrameAt.unique h (Classical.epsilon_spec ⟨_, hV⟩) hV, e1, e2,
      vol_combination]
  refine ⟨d, mul_pos_of_continuousOn_bandRect ?_ fun p hp h0 => ?_, hvol⟩
  · have hD : ContinuousOn (fderivWithin ℝ θ bandRect) bandRect :=
      hθ.continuousOn_fderivWithin uniqueDiffOn_rect (by simp)
    have he : ∀ v, ContinuousOn (fun p => fderivWithin ℝ θ bandRect p v) bandRect := fun v =>
      hD.clm_apply continuousOn_const
    exact ((he _).fst.mul (he _).snd).sub ((he _).snd.mul (he _).fst)
  · obtain ⟨w, hw⟩ := hf.exists_vol_ne_zero o hp
    exact hw (by rw [hvol p hp, h0, zero_mul])

/-- Along a piece of two systems their forms differ by a factor of one sign, and the piece lies in
one band of the second. -/
theorem exists_frameVol_common_piece {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → F × ℝ}
    {a' : Fin m' → ℝ × ℝ → F × ℝ} (h : IsBandSystem thickeningModel c a)
    (h' : IsBandSystem thickeningModel c' a') {f : ℝ × ℝ → F × ℝ} (hf : IsPiece f)
    (himg : f '' bandRect ⊆ bandSystemSet c a) (himg' : f '' bandRect ⊆ bandSystemSet c' a') :
    ∃ d : ℝ × ℝ → ℝ, (∀ p ∈ bandRect, ∀ q ∈ bandRect, 0 < d p * d q) ∧
      ∀ p ∈ bandRect, ∀ w, frameVol o c a (f p) w = d p * frameVol o c' a' (f p) w := by
  obtain ⟨d, hd, he⟩ := exists_frameVol_piece o h hf himg
  obtain ⟨d', hd', he'⟩ := exists_frameVol_piece o h' hf himg'
  have hne : ∀ p ∈ bandRect, d p ≠ 0 := fun p hp => left_ne_zero_of_mul (hd p hp p hp).ne'
  refine ⟨fun p => d' p / d p, fun p hp q hq => ?_, fun p hp w => ?_⟩
  · rw [div_mul_div_comm]
    exact div_pos (hd' p hp q hq) (hd p hp q hq)
  · rw [div_mul_eq_mul_div, eq_div_iff (hne p hp), mul_comm, ← he p hp, ← he' p hp]

end Skein.MarkedBridge
