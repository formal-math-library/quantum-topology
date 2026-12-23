/-
The part of a stratified bordism outside a ball in the normal form of an exchange.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Balls
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Smoothing
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkedFamilies

/-!
# Outside a ball in normal form

Let a family of functions on a bordism be in normal form in a ball. In the ball the strata of the
largest functions are those of the functions of a Pachner move, and outside the unit ball they give
a stratified bordism whose further incoming end is the unit sphere.

## Main definitions

* `DefectTQFT.IsInnerBall`: an oriented ball in the interior of a bordism.
* `DefectTQFT.sphereSeam`: the collar of the unit sphere on both sides.

## Main results

* `Manifold.IsRaised.exists_isOrientedIsoAt`: the strata in the ball.
* `DefectTQFT.IsInnerBall.exists_isCollared`: the strata outside the unit ball.
-/

open Set Filter Topology Metric SignedModel MaximalAtlas Manifold OrientedStratified
open scoped ContDiff Manifold

noncomputable section

universe u v₁ v₂

namespace DefectTQFT

variable {m : ℕ}

/-- A collar of the unit sphere on both sides: `(y, t) ↦ exp t • y` near the sphere, and inside the
ball of radius `3 / 2`. -/
def sphereSeam (r : UnitSphere m × ℝ) : Euc (m + 1) :=
  Real.exp (SmoothReparam.shrink (1 / 3) r.2) • (r.1 : Euc (m + 1))

theorem isOpenEmbedding_sphereSeam : IsOpenEmbedding (sphereSeam (m := m)) :=
  isOpenEmbedding_exp_comp_smul (isOpenEmbedding_shrink (by norm_num))

theorem sphereSeam_of_le {r : UnitSphere m × ℝ} (hr : r.2 ≤ 1 / 12) :
    sphereSeam r = Real.exp r.2 • (r.1 : Euc (m + 1)) := by
  rw [sphereSeam, SmoothReparam.shrink_of_le (by norm_num) (by linarith)]

theorem sphereSeam_zero (y : UnitSphere m) : sphereSeam (y, 0) = y := by
  rw [sphereSeam_of_le (by norm_num), Real.exp_zero, one_smul]

theorem norm_sphereSeam (r : UnitSphere m × ℝ) :
    ‖sphereSeam r‖ = Real.exp (SmoothReparam.shrink (1 / 3) r.2) := by
  simp [sphereSeam, norm_smul]

theorem norm_sphereSeam_lt (r : UnitSphere m × ℝ) : ‖sphereSeam r‖ < 3 / 2 := by
  have h1 := SmoothReparam.shrink_lt (δ := 1 / 3) (by norm_num) r.2
  have h2 := Real.add_one_le_exp (-SmoothReparam.shrink (1 / 3) r.2)
  rw [Real.exp_neg] at h2
  rw [norm_sphereSeam, ← inv_inv (Real.exp _), inv_lt_comm₀ (by positivity) (by norm_num)]
  linarith

theorem sphereSeam_mem_ball (r : UnitSphere m × ℝ) : sphereSeam r ∈ ball 0 2 :=
  mem_ball_zero_iff.2 ((norm_sphereSeam_lt r).trans (by norm_num))

theorem norm_sphereSeam_lt_one_iff (r : UnitSphere m × ℝ) : ‖sphereSeam r‖ < 1 ↔ r.2 < 0 := by
  have h1 := (SmoothReparam.strictMono_shrink (δ := 1 / 3) (by norm_num)).lt_iff_lt
    (a := r.2) (b := 0)
  rw [SmoothReparam.shrink_zero (by norm_num)] at h1
  rw [norm_sphereSeam, Real.exp_lt_one_iff, h1]

theorem lt_exp_shrink {t : ℝ} (ht : 0 ≤ t) : 2 / 3 < Real.exp (SmoothReparam.shrink (1 / 3) t) := by
  linarith [Real.add_one_le_exp (SmoothReparam.shrink (1 / 3) t),
    SmoothReparam.shrink_nonneg (δ := 1 / 3) (by norm_num) ht]

variable {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}

/-- The map `i` embeds the ball of radius `2` into the interior of `W` and preserves the
orientation. -/
structure IsInnerBall (W : BordismB X Y) (i : Euc (m + 1) → W.carrier) : Prop where
  injOn : InjOn i (ball 0 2)
  mem_interior : ∀ z ∈ ball 0 2, i z ∈ (𝓡∂ (m + 1)).interior W.carrier
  isLocalDiffeomorphAt : ∀ z ∈ ball 0 2, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ i z
  preservesAt : ∀ z ∈ ball 0 2,
    (Manifold.Orientation.euclidean (m + 1)).PreservesAt W.orientation i z

/-- The interior of a bordism outside the closed unit ball `i`. -/
def outerPart (i : Euc (m + 1) → W.carrier) : Set (InnerManifold (m + 1) W.carrier) :=
  innerVal ⁻¹' (i '' closedBall 0 1)ᶜ

variable {V₁ : Type v₁} {V₂ : Type v₂} [LinearOrder V₁] [LinearOrder V₂]
  {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ} {G : W.carrier → Fin N → ℝ}
  {i : Euc (m + 1) → W.carrier} {q : Fin (m + 3) ↪o Fin N} {p : Fin (m + 3) → Euc (m + 1)}
  {h : Fin (m + 3) → ℝ}

namespace IsInnerBall

variable (hi : IsInnerBall W i)

include hi

theorem isOpenEmbedding_comp {A : Type*} [TopologicalSpace A] {k : A → Euc (m + 1)}
    (hk : IsOpenEmbedding k) (hk2 : ∀ a, k a ∈ ball 0 2) : IsOpenEmbedding (i ∘ k) :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun a => (hi.isLocalDiffeomorphAt _ (hk2
      a)).contMDiffAt.continuousAt.comp hk.continuous.continuousAt)
    (fun a b h => hk.injective (hi.injOn (hk2 a) (hk2 b) h)) fun V hV => by
      rw [image_comp]
      exact isOpen_image_of_forall_isLocalDiffeomorphAt (hk.isOpenMap V hV)
        fun z ⟨a, _, ha⟩ => ha ▸ hi.isLocalDiffeomorphAt _ (hk2 a)

theorem isClosed_image {r : ℝ} (hr : r < 2) : IsClosed (i '' closedBall 0 r) :=
  ((isCompact_closedBall 0 r).image_of_continuousOn fun z hz => (hi.isLocalDiffeomorphAt z
    (closedBall_subset_ball hr hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed

theorem isOpen_outerPart : IsOpen (outerPart i) :=
  (hi.isClosed_image one_lt_two).isOpen_compl.preimage isOpenEmbedding_innerVal.continuous

theorem compactSpace_compl : CompactSpace ((i '' ball 0 1)ᶜ : Set W.carrier) :=
  isCompact_iff_compactSpace.1 (isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_ball fun z hz =>
    hi.isLocalDiffeomorphAt z (ball_subset_ball one_le_two hz)).isClosed_compl.isCompact

theorem apply_sphereSeam_mem_iff (r : UnitSphere m × ℝ) :
    i (sphereSeam r) ∈ (i '' ball 0 1)ᶜ ↔ 0 ≤ r.2 := by
  rw [mem_compl_iff, hi.injOn.mem_image_iff (ball_subset_ball one_le_two) (sphereSeam_mem_ball r),
    mem_ball_zero_iff, norm_sphereSeam_lt_one_iff, not_lt]

omit hi in
theorem notMem_image_closedBall_iff (x : W.carrier) : x ∉ i '' closedBall 0 1 ↔
    x ∈ (i '' ball 0 1)ᶜ ∧ ∀ y : UnitSphere m, i (sphereSeam (y, 0)) ≠ x := by
  simp only [sphereSeam_zero]
  refine ⟨fun hx => ⟨fun h' => hx (image_mono ball_subset_closedBall h'), fun y hy =>
    hx ⟨y, by simp, hy⟩⟩, fun hx ⟨z, hz, hzx⟩ => ?_⟩
  by_cases hz' : z ∈ ball 0 1
  · exact hx.1 ⟨z, hz', hzx⟩
  · exact hx.2 ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun h' => hz' (mem_ball_zero_iff.2 h')))⟩ hzx

end IsInnerBall

/-- The smooth structure of the interior outside the closed unit ball. -/
def outerAtlas (hO : IsOpen (outerPart i)) :
    MaximalAtlas (smoothGroupoid (fullSpace (m + 1))) (outerPart i) :=
  (ofOrientation (innerOrientation W.orientation)).comap Subtype.val
    hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem isTransverseAt_outerAtlas (hG : W.IsTransverseFamily l₁ l₂ G) (hO : IsOpen (outerPart i))
    (x : outerPart i) :
    IsTransverseAt (outerAtlas hO) ((fun x => G (innerVal x)) ∘ Subtype.val) x :=
  (hG.isTransverseAt x).comp (isIsoAt_comap _ _ _ x)

end DefectTQFT

namespace Manifold.IsRaised

open DefectTQFT

/-- The largest functions of a family in normal form. -/
theorem largest_eq {M : Type*} {n N : ℕ} {G : M → Fin N → ℝ} {i : Euc n → M}
    {q : Fin (n + 2) ↪o Fin N} {p : Fin (n + 2) → Euc n} {h : Fin (n + 2) → ℝ} {r : ℝ}
    (hG : IsRaised r G i q p h) {z : Euc n} (hz : z ∈ ball 0 r) :
    largest (G (i z)) = (largest (raisedFunctions p h z)).image q := by
  obtain ⟨a, ha⟩ := hG.1
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨v, rfl⟩ : w ∈ range q := by
      by_contra hw'
      obtain ⟨b, hb⟩ := hG.2 w hw'
      exact ((hb z hz).2 0).not_ge ((mem_largest.1 hw _).trans_eq (hb z hz).1)
    refine ⟨v, mem_largest.2 fun v' => ?_, rfl⟩
    simpa only [ha z hz, add_le_add_iff_left] using mem_largest.1 hw (q v')
  · rintro ⟨v, hv, rfl⟩
    refine mem_largest.2 fun w => ?_
    by_cases hw : w ∈ range q
    · obtain ⟨v', rfl⟩ := hw
      simpa only [ha z hz, add_le_add_iff_left] using mem_largest.1 hv v'
    · obtain ⟨b, hb⟩ := hG.2 w hw
      exact (hb z hz).1.trans_le ((hb z hz).2 v).le

variable {m N : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {V₁ : Type v₁}
  {V₂ : Type v₂} [LinearOrder V₁] [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ}
  {l₂ : Y.carrier → V₂ → ℝ} {G : W.carrier → Fin N → ℝ} {i : Euc (m + 1) → W.carrier}
  {q : Fin (m + 3) ↪o Fin N} {p : Fin (m + 3) → Euc (m + 1)} {h : Fin (m + 3) → ℝ}

/-- In the ball the strata are those of the functions of the move. -/
theorem exists_isOrientedIsoAt {s : ℤˣ} (hr : IsRaised 2 G i q p h) (hi : IsInnerBall W i)
    (hG : W.IsTransverseFamily l₁ l₂ G)
    (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (m + 1)))
      (raisedFunctions p h) x) {z : Euc (m + 1)} (hz : z ∈ ball 0 2) :
    ∃ φ : Euc (m + 1) → InnerManifold (m + 1) W.carrier, innerVal ∘ φ =ᶠ[𝓝 z] i ∧
      (Stratification.ofLargest s _ _ hE).IsOrientedIsoAt
        (.ofLargest s _ _ hG.isTransverseAt) φ z := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_lift_innerVal (hi.isLocalDiffeomorphAt z hz)
    (hi.mem_interior z hz) (hi.preservesAt z hz)
  obtain ⟨a, ha⟩ := hr.1
  refine ⟨φ, h1, isOrientedIsoAt_ofLargest hE hG.isTransverseAt (isIsoAt_ofOrientation h2 h3)
    (e := q) (q.strictMono.strictMonoOn _)
    ((congrArg (fun x => largest (G x)) h1.self_of_nhds).trans (hr.largest_eq hz)) (μ := 1) ?_⟩
  filter_upwards [h1, isOpen_ball.mem_nhds hz] with y hy hy2
  refine ⟨continuousAt_const, one_pos, fun v _ w _ => ?_⟩
  rw [show innerVal (φ y) = i y from hy, ha y hy2, ha y hy2, Pi.one_apply, one_mul,
    add_sub_add_left_eq_sub]

end Manifold.IsRaised

namespace DefectTQFT.IsInnerBall

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {X Y : BordismB.ClosedOrientedManifold m}
  {W : BordismB X Y} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ}
  {G : W.carrier → Fin N → ℝ} {i : Euc (m + 1) → W.carrier} (hi : IsInnerBall W i)
  (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)
  {q : Fin (m + 3) ↪o Fin N} {p : Fin (m + 3) → Euc (m + 1)} {h : Fin (m + 3) → ℝ}
  (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (m + 3) // w ≠ v} => p w)
  (hG : W.IsTransverseFamily l₁ l₂ G) (hr : IsRaised 2 G i q p h)

include hi hr

/-- Outside the unit ball the strata of a family in normal form give a bordism, whose incoming ends
are that of the whole bordism and the sphere. -/
theorem exists_isCollared (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean
      (m + 1))) (raisedFunctions p h) x) (hO : IsOpen (outerPart i)) :
    ∃ δ > 0, ∃ (c : (X.carrier ⊕ UnitSphere m) × (Ici 0 : Set ℝ) →
        ((i '' ball 0 1)ᶜ : Set W.carrier))
      (d : Y.carrier × (Ici 0 : Set ℝ) → ((i '' ball 0 1)ᶜ : Set W.carrier)),
      IsCollared (M := ((closedDual hA h₁).sum (dualSphere hA hp)).toClosed)
        (N := (closedDual hA h₂).toClosed)
        (.ofLargest ((-1) ^ m) _ _ (isTransverseAt_outerAtlas hG hO))
        (fun x => ⟨innerVal x.1, fun hx => x.2 (image_mono ball_subset_closedBall hx)⟩) c d ∧
      (∀ y t, (c (.inl y, t) : W.carrier) = lowCollar W.inCollar δ (y, t)) ∧
      (∀ y t, (c (.inr y, t) : W.carrier) = i (sphereSeam (y, t))) ∧
      ∀ r, (d r : W.carrier) = lowCollar W.outCollar δ r := by
  obtain ⟨ε, hε, hin, hout⟩ := BordismB.exists_collar_notMem (hi.isClosed_image (r := 3 / 2)
    (by norm_num)) fun _ ⟨z, hz, hx⟩ => hx ▸ hi.mem_interior z
      (closedBall_subset_ball (by norm_num) hz)
  obtain ⟨δ, hc, hδ, hδε⟩ := ((hG.eventually_isCollared _ h₁ h₂).and (Ioc_mem_nhdsGT hε)).exists
  have hball {x} (hx : x ∉ i '' closedBall 0 (3 / 2)) :
      x ∈ (i '' ball 0 1)ᶜ \ range (i ∘ sphereSeam) :=
    ⟨fun hx' => hx (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by norm_num))) hx'), fun ⟨q, hq⟩ => hx ⟨_, mem_closedBall_zero_iff.2
        (norm_sphereSeam_lt q).le, hq⟩⟩
  have hlow (t : (Ici 0 : Set ℝ)) : (halfLineMk (SmoothReparam.shrink δ t)).1 0 < ε :=
    (halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hδ t.2)).trans_lt
      ((SmoothReparam.shrink_lt hδ t).trans_le hδε)
  refine ⟨δ, hδ, _, _, hc.cut (S := (dualSphere hA hp).toClosed) (k := i ∘ sphereSeam)
    (R := (i '' ball 0 1)ᶜ) (g := Subtype.val) hO.isOpenEmbedding_subtypeVal
    (fun x => isOrientedIsoAt_ofLargest_comp _ _ (isIsoAt_comap _ _ _ x))
    (hi.isOpenEmbedding_comp isOpenEmbedding_sphereSeam sphereSeam_mem_ball)
    hi.apply_sphereSeam_mem_iff (fun r hr' => ?_)
    (fun x => .trans ⟨fun ⟨⟨x', hx'⟩, hx⟩ => isOpenEmbedding_innerVal.injective hx ▸ hx',
      fun hx => ⟨⟨x, hx⟩, rfl⟩⟩ (notMem_image_closedBall_iff (innerVal x)))
    (fun p => hball (hin _ (hlow _))) (fun p => hball (hout _ (hlow _))) _, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨φ, hφ, hφi⟩ := hr.exists_isOrientedIsoAt hi hG hE (sphereSeam_mem_ball (r.1, r.2))
  have h1 := isOrientedIsoAt_outerCollar (s := (-1) ^ m) (isTransverseAt_roundSphere hp) hE hr'
    (.of_forall fun _ => (SmoothReparam.contDiff_shrink (1 / 3)).contDiffAt)
    (SmoothReparam.deriv_shrink_pos (by norm_num) _) (lt_exp_shrink hr'.le)
  exact ⟨_, h1.comp hφi.toHalf, h1.1.continuousAt.eventually hφ⟩

/-- The strata outside the unit ball satisfy the frontier and finiteness conditions. -/
theorem isFrontierFinite {hO : IsOpen (outerPart i)} {δ : ℝ} (hδ : 0 < δ)
    {c : (X.carrier ⊕ UnitSphere m) × (Ici 0 : Set ℝ) → ((i '' ball 0 1)ᶜ : Set W.carrier)}
    {d : Y.carrier × (Ici 0 : Set ℝ) → ((i '' ball 0 1)ᶜ : Set W.carrier)}
    {f : outerPart i → ((i '' ball 0 1)ᶜ : Set W.carrier)}
    (hf : ∀ x, (f x : W.carrier) = innerVal x.1)
    (hc : IsCollared (M := ((closedDual hA h₁).sum (dualSphere hA hp)).toClosed)
      (N := (closedDual hA h₂).toClosed)
      (.ofLargest ((-1) ^ m) _ _ (isTransverseAt_outerAtlas hG hO)) f c d)
    (hcl : ∀ y t, (c (.inl y, t) : W.carrier) = lowCollar W.inCollar δ (y, t))
    (hcr : ∀ y t, (c (.inr y, t) : W.carrier) = i (sphereSeam (y, t)))
    (hd : ∀ r, (d r : W.carrier) = lowCollar W.outCollar δ r) :
    (Stratification.ofLargest ((-1) ^ m) _ _
      (isTransverseAt_outerAtlas hG hO)).IsFrontierFinite univ := by
  have := hi.compactSpace_compl
  refine isFrontierFinite_ofLargest_of_isOpenEmbedding hc.isOpenEmbedding (fun w hw => ?_) _
  have hin (r : (X.carrier ⊕ UnitSphere m) × (Ici 0 : Set ℝ)) : c r ∈ range f ↔ 0 < (r.2 : ℝ) :=
    ⟨hc.pos_of_mem_range_in, fun hp => by
      obtain ⟨φ, -, hφ⟩ := hc.exists_in r hp
      exact ⟨_, hφ.self_of_nhds⟩⟩
  rcases hc.compl_range.le hw with ⟨x | y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨e, he, ε, hε, hl⟩ := hG.exists_lowInCollar hδ
    refine exists_mem_nhds_of_collar (h₁ x)
      (hc.isOpenEmbedding_in.comp (IsOpenEmbedding.inl.prodMap .id)) hc.isOpenEmbedding.isEmbedding
      (fun r => hin (.inl r.1, r.2)) (Finset.image_injective he.injective) hε fun z r hz hr => ?_
    have h3 : innerVal z.1 = lowCollar W.inCollar δ r :=
      (hf z).symm.trans ((congrArg Subtype.val hz).trans (hcl _ _))
    exact (congrArg largest ((congrArg G h3).trans (hl r hr))).trans
      (largest_extend he.injective (hG.exists_pos_in r.1))
  · refine exists_mem_nhds_of_collar (isTransverseAt_roundSphere hp y)
      (hc.isOpenEmbedding_in.comp (IsOpenEmbedding.inr.prodMap .id)) hc.isOpenEmbedding.isEmbedding
      (fun r => hin (.inr r.1, r.2)) (Finset.image_injective q.injective) one_pos fun z r hz _ => ?_
    have h3 : innerVal z.1 = i (sphereSeam (r.1, r.2)) :=
      (hf z).symm.trans ((congrArg Subtype.val hz).trans (hcr _ _))
    have h4 : largest (raisedFunctions p h (sphereSeam (r.1, r.2))) =
        largest (sphereFunctions p r.1) :=
      (congrArg largest (funext (raisedFunctions_exp_smul (r := (r.1, (r.2 : ℝ)))
        (lt_exp_shrink r.2.2)))).trans (largest_mul (Real.exp_pos _) _)
    exact (congrArg (fun x => largest (G x)) h3).trans
      ((hr.largest_eq (sphereSeam_mem_ball _)).trans (congrArg (Finset.image q) h4))
  · obtain ⟨e, he, ε, hε, hl⟩ := hG.exists_lowOutCollar hδ
    refine exists_mem_nhds_of_collar (h₂ y) hc.isOpenEmbedding_out
      hc.isOpenEmbedding.isEmbedding (fun r => ⟨hc.pos_of_mem_range_out, fun hr => ?_⟩)
      (Finset.image_injective he.injective) hε fun z r hz hr => ?_
    · obtain ⟨φ, -, hφ⟩ := hc.exists_out r hr
      exact ⟨_, hφ.self_of_nhds⟩
    · have h3 : innerVal z.1 = lowCollar W.outCollar δ r :=
        (hf z).symm.trans ((congrArg Subtype.val hz).trans (hd _))
      exact (congrArg largest ((congrArg G h3).trans (hl r hr))).trans
        (largest_extend he.injective (hG.exists_pos_out r.1))

end DefectTQFT.IsInnerBall

end
