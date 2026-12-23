/-
The slab of a new disc of a compression.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.BigonDisc
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Plane
import Canon.Lemmas.SkeinStructure.Guts.BallSplit

/-!
# The slab of a new disc

On the straightened sphere of a bigon the curves of the levels in `[-1 / 2, 1 / 2]` make a band,
which is the rim of an open slab with the edges where `im (z ^ d) ≥ 0`.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonDisc.exists_bandSlab`.
-/

open Set Metric Topology Filter TopManifold BallCut
open scoped Real

noncomputable section

namespace SkeinStructure.Guts

/-- A preconnected set inside two disjoint closed sets is inside the one it meets. -/
theorem subset_of_isPreconnected_union {Y : Type*} [TopologicalSpace Y] {Z A A' : Set Y}
    (hZ : IsPreconnected Z) (hA : IsClosed A) (hA' : IsClosed A') (hd : Disjoint A A')
    (h : Z ⊆ A ∪ A') (hne : (Z ∩ A).Nonempty) : Z ⊆ A := by
  intro y hy
  refine (h hy).resolve_right fun hy' => ?_
  obtain ⟨p, -, hp, hp'⟩ := isPreconnected_closed_iff.1 hZ A A' hA hA' h hne ⟨y, hy, hy'⟩
  exact disjoint_left.1 hd hp hp'

/-- The turn that brings the first edge of a new disc to the segment. -/
def bandTurn (d : ℕ) : ℂ :=
  Complex.exp (((-(π / (2 * d)) : ℝ) : ℂ) * Complex.I)

/-- The curve of a level, turned. -/
def turnedCurve (ε : ℝ) (d : ℕ) (p : ℂ × ℝ) : ℂ :=
  bandCurve ε (p.1 * bandTurn d) p.2

/-- The power of a turned point. -/
theorem re_mul_bandTurn_pow {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ((z * bandTurn d) ^ d).re = (z ^ d).im := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h : bandTurn d ^ d = -Complex.I := by
    rw [bandTurn, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, show (d : ℝ) * -(π / (2 * d)) = -(π / 2) by field_simp,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [mul_pow, h]
  simp

section TurnedCurve

variable {ε : ℝ} {d : ℕ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε * d ≤ 1)
include hd hε hεd

/-- The turned curves are simple and disjoint. -/
theorem injOn_turnedCurve :
    InjOn (turnedCurve ε d) (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  intro p hp q hq h
  have hm : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 → z * bandTurn d ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_mul, hz, bandTurn, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := injOn_bandCurve hd hε hεd (show (p.1 * bandTurn d, p.2) ∈ _ from ⟨hm _ hp.1, hp.2⟩)
    (show (q.1 * bandTurn d, q.2) ∈ _ from ⟨hm _ hq.1, hq.2⟩) h
  exact Prod.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) (congrArg Prod.fst this))
    (congrArg Prod.snd this :)

/-- The turned curves depend continuously on their parameters. -/
theorem continuousOn_turnedCurve :
    ContinuousOn (turnedCurve ε d) (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  refine (continuousOn_bandCurve hd hε hεd).comp (f := fun p : ℂ × ℝ => (p.1 * bandTurn d, p.2))
    (by fun_prop) fun p hp => ⟨?_, hp.2⟩
  rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 hp.1, bandTurn,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The turned curve has its level. -/
theorem bandLevel_turnedCurve {p : ℂ × ℝ} (hp : p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2) (1 / 2)) :
    bandLevel ε (turnedCurve ε d p) = p.2 :=
  bandLevel_bandCurve hd hε hεd (by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 hp.1, bandTurn, Complex.norm_exp_ofReal_mul_I,
      one_mul]) hp.2

/-- Every point of a level is on its turned curve. -/
theorem exists_turnedCurve_eq {w : ℂ} (hw : bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ turnedCurve ε d (z, bandLevel ε w) = w := by
  obtain ⟨z, hz, e⟩ := exists_bandCurve_eq hd hε hεd hw
  refine ⟨z / bandTurn d, ?_, ?_⟩
  · rw [norm_div, hz, bandTurn, Complex.norm_exp_ofReal_mul_I, div_one]
  · rw [turnedCurve, div_mul_cancel₀ _ (show bandTurn d ≠ 0 from Complex.exp_ne_zero _)]
    exact e

end TurnedCurve

/-- A point of a band is well inside the disc of radius `2` and above the axis. -/
theorem norm_lt_two_of_bandLevel_le {ε : ℝ} (hε : 0 < ε) {w : ℂ} (h : bandLevel ε w ≤ 1 / 2) :
    ‖w‖ < 2 ∧ 0 < w.im := by
  obtain ⟨h1, h2⟩ := (bandLevel_le_iff hε).1 h
  norm_num [bandRadius, bandHeight] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Below the axis the level is high. -/
theorem half_le_bandLevel_neg {ε : ℝ} (hε : 0 < ε) {w : ℂ} (h : bandLevel ε w ≤ 1 / 2) :
    2 ≤ bandLevel ε (-w) := by
  obtain ⟨-, h2⟩ := norm_lt_two_of_bandLevel_le hε h
  refine le_max_of_le_right ?_
  simp only [Complex.neg_im, neg_div]
  have : 0 < w.im / ε := div_pos h2 hε
  linarith

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ} {τ : ℂ → X}

/-- A half of the edges is small enough for the width of the strip. -/
theorem IsBigonDisc.small' (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') :
    0 < edgeSteps j j' ∧ ε * edgeSteps j j' ≤ 1 := by
  obtain ⟨hsum, hd, -⟩ := edgeSteps_add hne
  have : (edgeSteps j j' : ℝ) ≤ D.sides i := Nat.cast_le.2 (by omega)
  exact ⟨hd, by nlinarith [h.small, h.pos]⟩

/-- Points of a band are on no side. -/
theorem IsBigonDisc.notMem_sides (h : IsBigonDisc D i b j j' c ε τ) {w : ℂ}
    (hw : bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    τ w ∉ ⋃ l, ⋃ c, range (D.side l c) := by
  obtain ⟨hn, him⟩ := norm_lt_two_of_bandLevel_le h.pos hw.2
  rcases le_or_gt w.im ε with hwε | hwε
  · exact h.strip_notMem w hn (by rwa [abs_of_pos him])
  have h1 : 1 ≤ ‖w‖ := by
    rcases (le_bandLevel_iff h.pos).1 hw.1 with hr | hr
    · norm_num [bandRadius] at hr
      linarith
    · norm_num [bandHeight] at hr
      linarith [h.pos]
  rw [h.collar w h1 hn.le]
  intro hs
  obtain ⟨l, c', z, hz⟩ := mem_iUnion₂.1 hs
  obtain rfl : l = i := by
    by_contra hne'
    exact disjoint_left.1 (D.disjoint_range hne') ⟨_, hz⟩ ⟨_, rfl⟩
  have h' := congrArg Prod.snd ((D.isOpenEmbedding_slab l).injective hz)
  have : 0 < (2 - ‖w‖) * c := mul_pos (by linarith) h.pos_c
  cases b <;> cases c' <;> simp only [height, ↓reduceIte, Bool.false_eq_true] at h' <;> linarith

/-- The edges of a new disc: the points of a band in `P`. -/
theorem IsBigonDisc.mem_iff (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') {p : ℂ × ℝ}
    (hp : p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2) (1 / 2)) :
    τ (turnedCurve ε (edgeSteps j j') p) ∈ P ↔ 0 ≤ (p.1 ^ edgeSteps j j').im := by
  obtain ⟨hd, hεd⟩ := h.small' hne
  rw [← re_mul_bandTurn_pow hd]
  refine bandCurve_mem_iff hd h.pos hεd (A := τ ⁻¹' P)
    (fun w hw hi => (connectedComponentIn_subset _ _ (h.strip w hw hi)).1)
    (fun w h1 h2 hi => ?_) ?_ hp.2
  · rw [mem_preimage, h.collar w h1 h2, D.slab_mem_iff, im_bigonRim_pow, if_pos hi]
    exact and_iff_right (norm_rimPoint _)
  · rw [norm_mul, mem_sphere_zero_iff_norm.1 hp.1, bandTurn, Complex.norm_exp_ofReal_mul_I,
      one_mul]

variable [T2Space X]

/-- The slab over the band of a bigon inside a ball `A` whose interior holds the band. -/
theorem IsBigonDisc.exists_bandSlab (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hX : IsPared P) {A TA : Set X} (hA : IsBallPair (ℂ × ℝ) A TA)
    (hband : ∀ w : ℂ, bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2) → τ w ∈ interior A)
    (hAB : A ⊆ connectedComponentIn D.cut (D.side i b 0)) :
    ∃ (s : C(closedBall (0 : ℂ) 1 × ℝ, X)) (A₁ A₂ : Set X), IsOpenEmbedding s ∧
      range s ⊆ interior A ∧
      (∀ p, s p ∈ boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ p, s p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ edgeSteps j j').im) ∧
      (∀ p, ‖(p.1 : ℂ)‖ = 1 →
        s p = τ (turnedCurve ε (edgeSteps j j') (p.1, squeeze 2 p.2 / 4))) ∧
      closure (range s) ∩ TA ⊆ τ '' {w | bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)} ∧
      closure (range s) ⊆ A ∧
      A \ s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = A₁ ∪ A₂ ∧ Disjoint A₁ A₂ ∧
      IsBallPair (ℂ × ℝ) A₁ (TA ∪ s '' {p | p.2 = 1}) ∧
      IsBallPair (ℂ × ℝ) A₂ (TA ∪ s '' {p | p.2 = -1}) ∧
      s '' {p | p.2 = 1} ⊆ A₁ ∧ s '' {p | p.2 = -1} ⊆ A₂ ∧
      ∀ Z : Set ℂ, IsPreconnected Z → Z ⊆ closedBall 0 2 → τ '' Z ⊆ A →
        ((∀ w ∈ Z, 1 / 4 ≤ bandLevel ε w) → (∃ w ∈ Z, bandLevel ε w = 1 / 4) → τ '' Z ⊆ A₁) ∧
        ((∀ w ∈ Z, bandLevel ε w ≤ -1 / 4) → (∃ w ∈ Z, bandLevel ε w = -1 / 4) →
          τ '' Z ⊆ A₂) := by
  obtain ⟨hd, hεd⟩ := h.small' hne
  set d := edgeSteps j j'
  set W : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2) (1 / 2) with hW
  have hball : MapsTo (turnedCurve ε d) W (closedBall 0 2) := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_lt_two_of_bandLevel_le h.pos
      (by rw [bandLevel_turnedCurve hd h.pos hεd hp]; exact hp.2.2)).1.le
  have hint : MapsTo (τ ∘ turnedCurve ε d) W (interior A) := fun p hp =>
    hband _ (by rw [bandLevel_turnedCurve hd h.pos hεd hp]; exact hp.2)
  have hbd : ∀ p ∈ W, τ (turnedCurve ε d p) ∈ boundary 3 X := fun p hp =>
    (h.mapsTo (hball hp)).2.resolve_right
      (h.notMem_sides (by rw [bandLevel_turnedCurve hd h.pos hεd hp]; exact hp.2))
  have hTA : ∀ {x}, x ∈ A → (x ∈ TA ↔ x ∈ boundary 3 X ∨ x ∉ interior A) := fun hx =>
    isBallPair_sphere hX.isManifold hA hx
  obtain ⟨s, A₁, A₂, hs, hsA, hscl, hsT, hsrim, hsclT, hsplit, hdisj, hA₁, hA₂, hl₁, hl₂⟩ :=
    exists_slab hA (β := τ ∘ turnedCurve ε d)
      (h.continuousOn.comp (continuousOn_turnedCurve hd h.pos hεd) hball)
      (h.injOn.comp (injOn_turnedCurve hd h.pos hεd) hball)
      (fun p hp => ⟨interior_subset (hint hp),
        (hTA (interior_subset (hint hp))).2 (Or.inl (hbd p hp))⟩)
  have hsq : ∀ t : ℝ, squeeze 2 t / 4 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun t => by
    have := abs_lt.1 (abs_squeeze_lt one_lt_two t)
    constructor <;> linarith
  have hrimW : ∀ p : closedBall (0 : ℂ) 1 × ℝ, ‖(p.1 : ℂ)‖ = 1 →
      ((p.1 : ℂ), squeeze 2 p.2 / 4) ∈ W := fun p hp =>
    ⟨mem_sphere_zero_iff_norm.2 hp, hsq _⟩
  have hsint : range s ⊆ interior A := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : ℂ)‖ = 1
    · rw [hsrim p hp]
      exact hint (hrimW p hp)
    · by_contra hni
      exact hp ((hsT p).1 ((hTA (hsA ⟨p, rfl⟩)).2 (Or.inr hni)))
  have hsbd : ∀ p, s p ∈ boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1 := fun p =>
    ⟨fun hp => (hsT p).1 ((hTA (hsA ⟨p, rfl⟩)).2 (Or.inl hp)),
      fun hp => by rw [hsrim p hp]; exact hbd _ (hrimW p hp)⟩
  have hopen : IsOpen (range s) := by
    have : range s = interior A ∩ (A \ range s)ᶜ := Subset.antisymm
      (fun x hx => ⟨hsint hx, fun hx' => hx'.2 hx⟩)
      fun x hx => by_contra fun hx' => hx.2 ⟨interior_subset hx.1, hx'⟩
    rw [this]
    exact isOpen_interior.inter hscl.isOpen_compl
  refine ⟨s, A₁, A₂, ⟨hs, hopen⟩, hsint, hsbd, fun p => ?_, fun p hp => hsrim p hp,
    hsclT.trans ?_, closure_minimal hsA hA.isClosed, hsplit, hdisj, hA₁, hA₂, hl₁, hl₂,
    fun Z hZ hZ2 hZA => ?_⟩
  · constructor
    · intro hp
      have hn := (hsbd p).1 (hX.subset_boundary hp)
      rw [hsrim p hn] at hp
      exact ⟨hn, (h.mem_iff hne (hrimW p hn)).1 hp⟩
    · rintro ⟨hn, hi⟩
      rw [hsrim p hn]
      exact (h.mem_iff hne (hrimW p hn)).2 hi
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, by rw [mem_ofPred_eq, bandLevel_turnedCurve hd h.pos hεd hp]; exact hp.2, rfl⟩
  -- a part of the sphere beyond a level stays on one side
  have hlev : ∀ w ∈ Z, τ w ∈ s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} →
      bandLevel ε w ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    rintro w hw ⟨p, hp, hpw⟩
    have hn : ‖(p.1 : ℂ)‖ = 1 := by
      refine (hsT p).1 ?_
      rw [hpw]
      refine (hTA (hZA ⟨w, hw, rfl⟩)).2 ?_
      exact ((sphere_eq (D := D) hX.isManifold (h.mapsTo (hZ2 hw)).1).2
        (h.mapsTo (hZ2 hw)).2).imp id fun hb hi => hb (interior_mono hAB hi)
    rw [hsrim p hn] at hpw
    rw [← h.injOn (hball (hrimW p hn)) (hZ2 hw) hpw, bandLevel_turnedCurve hd h.pos hεd
      (hrimW p hn), squeeze_of_abs_le (abs_le.2 ⟨hp.1.le, hp.2.le⟩)]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hZc : IsPreconnected (τ '' Z) := hZ.image τ (h.continuousOn.mono hZ2)
  have hlevel : ∀ w ∈ Z, ∀ t : ℝ, |t| = 1 → bandLevel ε w = t / 4 →
      τ w ∈ s '' {p | p.2 = t} := by
    intro w _ t ht hwt
    obtain ⟨z, hz, e⟩ := exists_turnedCurve_eq (d := d) hd h.pos hεd
      (w := w) (by rw [hwt]; constructor <;> linarith [(abs_le.1 ht.le).1, (abs_le.1 ht.le).2])
    refine ⟨(⟨z, mem_closedBall_zero_iff.2 hz.le⟩, t), rfl, ?_⟩
    rw [hsrim _ hz, squeeze_of_abs_le ht.le, ← hwt, Function.comp_apply, e]
  have hcov : (∀ w ∈ Z, bandLevel ε w ∉ Ioo (-1 / 4 : ℝ) (1 / 4)) → τ '' Z ⊆ A₁ ∪ A₂ := by
    rintro hout _ ⟨w, hw, rfl⟩
    rw [← hsplit]
    exact ⟨hZA ⟨w, hw, rfl⟩, fun hs' => hout w hw (hlev w hw hs')⟩
  constructor
  · rintro hlow ⟨w, hw, hwl⟩
    exact subset_of_isPreconnected_union hZc hA₁.isClosed hA₂.isClosed hdisj
      (hcov fun v hv h' => not_lt.2 (hlow v hv) h'.2)
      ⟨_, ⟨w, hw, rfl⟩, hl₁ (hlevel w hw 1 (by norm_num) hwl)⟩
  · rintro hhigh ⟨w, hw, hwl⟩
    exact subset_of_isPreconnected_union hZc hA₂.isClosed hA₁.isClosed hdisj.symm
      (union_comm A₁ A₂ ▸ hcov fun v hv h' => not_lt.2 (hhigh v hv) h'.1)
      ⟨_, ⟨w, hw, rfl⟩, hl₂ (hlevel w hw (-1) (by norm_num) hwl)⟩

end DiscSystem

end SkeinStructure.Guts

end
