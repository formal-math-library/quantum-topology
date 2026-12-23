/-
Turning the coordinates of a face by an isotopy.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Collar
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Moved
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.StarAssembly

/-!
# Turning a face

An isotopy from the identity of the boundary of the cone at a finger, keeping the disc of each
used slot and its circle, extends to a motion of space in the collar of the cone.  It turns the
coordinates of the face by the end of the isotopy and the angles of the rims fibrewise near the
finger, and moves nothing else.

## Main definitions

* `Canon.CraneYetter.slotPoint`, `slotFlip`: the disc of a slot and its two orientations;
* `Canon.CraneYetter.faceTurn`: how the fibres of an arc turn.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_turn`: the turned picture.
-/

open Set Function Metric

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of the disc of a slot in the bottom of a cone, in the coordinates of the cone. -/
def slotPoint (m : Fin 4) (e : ℂ) : ℂ :=
  ⟨40 / 3 * ((strandPlace m).1 + tubeRadius * e.re),
    40 / 3 * ((strandPlace m).2 + tubeRadius * e.im)⟩

/-- The fibre coordinate at an end seen in the bottom. -/
def slotFlip (up : Bool) (e : ℂ) : ℂ :=
  cond up (-(starRingEnd ℂ) e) e

/-- A map of the bottom seen in the fibre of the end in a slot. -/
def slotTurn (f : ℂ × ℝ → ℂ × ℝ) (m : Fin 4) (up : Bool) (e : ℂ) : ℂ :=
  slotFlip up
    ((3 / 40 / tubeRadius : ℝ) • ((f (slotPoint m (slotFlip up e), -1)).1 - slotPoint m 0))

/-- The maps of the boundary of a cone that keep the disc of a slot and its circle. -/
def KeepsSlot (f : ℂ × ℝ → ℂ × ℝ) (m : Fin 4) : Prop :=
  ∀ e : ℂ, ‖e‖ ≤ 1 → ∃ e' : ℂ,
    ‖e'‖ ≤ 1 ∧ (‖e‖ = 1 → ‖e'‖ = 1) ∧ f (slotPoint m e, -1) = (slotPoint m e', -1)

/-- The time of the isotopy at a height along a finger. -/
def heightTime (y : ℝ) : ℝ := collarTime (-(8 * (16 * (y - 24))) - 7)

/-- How the fibre at a time of an arc turns under an isotopy at the finger `k`. -/
def faceTurn (B : BlockArcs) (k : Fin 5) (H : ℝ → ℂ × ℝ → ℂ × ℝ) (j : Fin 10) (s : ℝ) : ℂ → ℂ :=
  (if (B.endAt j true).1 = k then slotTurn (H (heightTime (43 / 2 + s))) (B.endAt j true).2 true
    else id) ∘
  if (B.endAt j false).1 = k then slotTurn (H (heightTime (45 / 2 - s))) (B.endAt j false).2 false
    else id

theorem norm_slotFlip (up : Bool) (e : ℂ) : ‖slotFlip up e‖ = ‖e‖ := by
  cases up <;> simp [slotFlip]

theorem slotFlip_slotFlip (up : Bool) (e : ℂ) : slotFlip up (slotFlip up e) = e := by
  cases up <;> simp [slotFlip]

theorem slotPoint_injective (m : Fin 4) : Injective (slotPoint m) := fun e e' h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [slotPoint, tubeRadius] at h1 h2
  exact Complex.ext h1 h2

/-- The disc of a slot lies in the bottom. -/
theorem slotPoint_mem (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ‖slotPoint m e‖ ≤ 1 / 2 ∧ (slotPoint m e, (-1 : ℝ)) ∈ coneBoundaryModel false := by
  have h : ‖slotPoint m e‖ ≤ 1 / 2 := by
    have e1 : slotPoint m e = slotPoint m 0 + (40 / 3 * tubeRadius : ℝ) • e := by
      apply Complex.ext <;> simp [slotPoint] <;> ring
    have e0 : ‖slotPoint m 0‖ = 1 / 3 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [slotPoint, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
      rw [show 40 / 3 * (strandPlace m).1 * (40 / 3 * (strandPlace m).1) +
        40 / 3 * (strandPlace m).2 * (40 / 3 * (strandPlace m).2) = (40 / 3) ^ 2 *
          ((strandPlace m).1 ^ 2 + (strandPlace m).2 ^ 2) by ring, (strandPlace_circle m).2,
        ← mul_pow, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [e0, norm_smul, Real.norm_eq_abs, tubeRadius, abs_of_pos (by norm_num)]
    linarith
  refine ⟨h, ?_, ?_, .inr ?_⟩ <;> simp only [sideSign, cond_false] <;> linarith

theorem KeepsSlot.apply_slotTurn {f : ℂ × ℝ → ℂ × ℝ} {m : Fin 4} (h : KeepsSlot f m) (up : Bool)
    {e : ℂ} (he : ‖e‖ ≤ 1) :
    f (slotPoint m (slotFlip up e), -1) = (slotPoint m (slotFlip up (slotTurn f m up e)), -1) ∧
      ‖slotTurn f m up e‖ ≤ 1 ∧ (‖e‖ = 1 → ‖slotTurn f m up e‖ = 1) := by
  obtain ⟨e', h1, h2, h3⟩ := h (slotFlip up e) (by rwa [norm_slotFlip])
  have key : slotTurn f m up e = slotFlip up e' := by
    rw [slotTurn, h3]
    congr 1
    apply Complex.ext <;> simp [slotPoint, tubeRadius] <;> ring
  rw [key, slotFlip_slotFlip, norm_slotFlip]
  exact ⟨h3, h1, fun he' => h2 (by rwa [norm_slotFlip])⟩

theorem slotTurn_slotTurn {f f' : ℂ × ℝ → ℂ × ℝ} {m : Fin 4} (h : KeepsSlot f m)
    (h' : KeepsSlot f' m) (hinv : LeftInvOn f' f (coneBoundaryModel false)) (up : Bool) {e : ℂ}
    (he : ‖e‖ ≤ 1) : slotTurn f' m up (slotTurn f m up e) = e := by
  obtain ⟨h1, h2, -⟩ := h.apply_slotTurn up he
  have h3 := (h'.apply_slotTurn up h2).1
  rw [← h1, hinv (slotPoint_mem m (by rwa [norm_slotFlip])).2] at h3
  exact ((Function.Involutive.injective (slotFlip_slotFlip up))
    (slotPoint_injective m (Prod.ext_iff.1 h3).1)).symm

theorem heightTime_eq_zero {y : ℝ} (h : y ≤ 383 / 16 - 1 / 256) : heightTime y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

variable {B : BlockArcs} {k : Fin 5} {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- The turning of the fibres is a bijection of each disc and of its circle. -/
theorem bijOn_faceTurn {j : Fin 10}
    (hm : ∀ e, (B.endAt j e).1 = k → ∀ t,
      KeepsSlot (H t) (B.endAt j e).2 ∧ KeepsSlot (H' t) (B.endAt j e).2)
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hright : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false)) (s : ℝ) :
    BijOn (faceTurn B k H j s) (closedBall 0 1) (closedBall 0 1) ∧
      BijOn (faceTurn B k H j s) (sphere 0 1) (sphere 0 1) := by
  have key : ∀ e t, (B.endAt j e).1 = k →
      BijOn (slotTurn (H t) (B.endAt j e).2 e) (closedBall 0 1) (closedBall 0 1) ∧
        BijOn (slotTurn (H t) (B.endAt j e).2 e) (sphere 0 1) (sphere 0 1) := by
    intro up t hk
    obtain ⟨h, h'⟩ := hm up hk t
    refine ⟨InvOn.bijOn (f' := slotTurn (H' t) (B.endAt j up).2 up)
      ⟨fun e he => slotTurn_slotTurn h h' (hleft t) up (mem_closedBall_zero_iff.1 he),
        fun e he => slotTurn_slotTurn h' h (hright t) up (mem_closedBall_zero_iff.1 he)⟩
      (fun e he => mem_closedBall_zero_iff.2
        (h.apply_slotTurn up (mem_closedBall_zero_iff.1 he)).2.1)
      (fun e he => mem_closedBall_zero_iff.2
        (h'.apply_slotTurn up (mem_closedBall_zero_iff.1 he)).2.1),
      InvOn.bijOn (f' := slotTurn (H' t) (B.endAt j up).2 up)
      ⟨fun e he => slotTurn_slotTurn h h' (hleft t) up (mem_sphere_zero_iff_norm.1 he).le,
        fun e he => slotTurn_slotTurn h' h (hright t) up (mem_sphere_zero_iff_norm.1 he).le⟩
      (fun e he => mem_sphere_zero_iff_norm.2
        ((h.apply_slotTurn up (mem_sphere_zero_iff_norm.1 he).le).2.2
          (mem_sphere_zero_iff_norm.1 he)))
      (fun e he => mem_sphere_zero_iff_norm.2
        ((h'.apply_slotTurn up (mem_sphere_zero_iff_norm.1 he).le).2.2
          (mem_sphere_zero_iff_norm.1 he)))⟩
  unfold faceTurn
  split_ifs with h1 h2 h2
  · exact ⟨(key true _ h1).1.comp (key false _ h2).1, (key true _ h1).2.comp (key false _ h2).2⟩
  · exact ⟨(key true _ h1).1, (key true _ h1).2⟩
  · exact ⟨(key false _ h2).1, (key false _ h2).2⟩
  · exact ⟨bijOn_id _, bijOn_id _⟩

theorem slotTurn_zero (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x) (m : Fin 4) (up : Bool)
    {e : ℂ} (he : ‖e‖ ≤ 1) : slotTurn (H 0) m up e = e := by
  rw [slotTurn, h0 _ (slotPoint_mem m (by rwa [norm_slotFlip])).2]
  conv_rhs => rw [← slotFlip_slotFlip up e]
  congr 1
  apply Complex.ext <;> simp [slotPoint, tubeRadius] <;> ring

/-- The coordinates along a finger as a homeomorphism. -/
def fingerChart (k : Fin 5) : ℂ × ℝ ≃ₜ E where
  toFun := fingerPoint k
  invFun p := (((40 / 3 * (p 0 - 16 * (k : ℕ)) : ℝ) : ℂ) + ((40 / 3 * p 2 : ℝ) : ℂ) * Complex.I,
    16 * (p 1 - 24))
  left_inv x := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [fingerPoint] <;> ring
  right_inv p := by
    ext i; fin_cases i <;> simp [fingerPoint] <;> ring
  continuous_toFun := by
    unfold fingerPoint
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
    fun_prop

/-- **The turned picture.** -/
theorem UsedPicture.exists_turn {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*}
    [TopologicalSpace X] {R : Set X} {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ}
    {rim : Fin 10 → Set X} {angle : Fin 10 → X → Circle}
    (P : UsedPicture B K J R face faceCoord rim angle)
    (hH : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hH' : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hright : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (hc' : ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (hm : ∀ j ∈ J, ∀ e, (B.endAt j e).1 = k → ∀ t,
      KeepsSlot (H t) (B.endAt j e).2 ∧ KeepsSlot (H' t) (B.endAt j e).2) :
    ∃ (angle' : Fin 10 → X → Circle)
      (P' : UsedPicture B K J R face (Function.update faceCoord k fun y => H 1 (faceCoord k y))
        rim angle') (T : SphereThree ≃ₜ SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
      (∀ q : E, 1 / 10 ≤ |q 0 - 16 * (k : ℕ)| ∨ 1 / 10 ≤ |q 2| ∨ q 1 ≤ 239 / 10 ∨ 24 ≤ q 1 →
        T (toSphereThree q) = toSphereThree q) ∧
      ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∀ s,
        P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
          (angle' j y : ℂ) = faceTurn B k H j s (angle j y : ℂ) ∧
            P'.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle' j y : ℂ))) := by
  obtain ⟨Φ, ⟨hcone, hbd⟩, hend, hfixΦ, hdown⟩ := exists_collarMove hH hH' hleft hright hc hc' h0
  set c := fingerChart k
  set G := (c.symm.trans Φ).trans c
  have hG : ∀ x, G (fingerPoint k x) = fingerPoint k (Φ x) := fun x => by
    show c (Φ (c.symm (c x))) = _
    rw [c.symm_apply_apply]; rfl
  have hfix : ∀ q : E, 1 / 10 ≤ |q 0 - 16 * (k : ℕ)| ∨ 1 / 10 ≤ |q 2| ∨ q 1 ≤ 239 / 10 ∨
      24 ≤ q 1 → G q = q := fun q hq => by
    obtain ⟨x, rfl⟩ := c.surjective q
    refine (hG x).trans (congrArg _ (hfixΦ x ?_))
    have hre := Complex.abs_re_le_norm x.1
    have him := Complex.abs_im_le_norm x.1
    rcases hq with h | h | h | h <;> simp [c, fingerChart, fingerPoint, abs_mul] at h
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inr (.inr (by linarith))
    · exact .inr (.inl (by linarith))
  have himG : ∀ S : Set (ℂ × ℝ), Φ '' S = S →
      G '' (fingerPoint k '' S) = fingerPoint k '' S := fun S hS => by
    rw [image_image, funext hG]
    conv_rhs => rw [← hS, image_image]
  have hcones : ∀ l ∈ K, G '' modelCone l = modelCone l ∧
      G '' modelConeBoundary l = modelConeBoundary l := fun l _ => by
    rcases eq_or_ne l k with rfl | hl
    · exact ⟨himG _ hcone, himG _ hbd⟩
    have hmem : ∀ x ∈ openConeModel false ∪ coneBoundaryModel false,
        G (fingerPoint l x) = fingerPoint l x := fun x hx => by
      refine hfix _ (.inl (le_of_not_gt fun hlt => hl (finger_unique (x := fingerPoint l x 0) ?_
        (hlt.le.trans (by norm_num)))))
      have h := (Complex.abs_re_le_norm x.1).trans (coneModel_bounds hx).1
      simp [fingerPoint, abs_mul]
      linarith
    refine ⟨?_, ?_⟩ <;> simp only [modelCone, modelConeBoundary, image_image] <;>
      refine image_congr fun x hx => hmem x ?_
    exacts [.inl hx, .inr hx]
  -- the fibre at a time, turned
  have htube : ∀ j ∈ J, ∀ s e, ‖e‖ ≤ 1 →
      ribbonTube (B.arc j) (s, faceTurn B k H j s e) 1 = ribbonTube (B.arc j) (s, e) 1 ∧
        (ribbonTube (B.arc j) (s, e) 1 ≤ 383 / 16 →
          G (ribbonTube (B.arc j) (s, e)) = ribbonTube (B.arc j) (s, faceTurn B k H j s e)) := by
    intro j hj s e he
    set P₀ := ribbonTube (B.arc j) (s, e) with hP₀
    by_cases hin : 239 / 10 < P₀ 1 ∧ |P₀ 0 - 16 * (k : ℕ)| ≤ 1
    · obtain ⟨up, m, hend', -, hs, -, -⟩ := exists_upright_of_mem (B := B) (Finset.mem_univ j)
        (k := k) (p := (s, e)) he hP₀.symm hin.2 (by linarith [hin.1])
      simp only at hs
      obtain ⟨hk1, rfl⟩ : (B.endAt j up).1 = k ∧ (B.endAt j up).2 = m := by simp [hend']
      have hy : 45 / 2 ≤ P₀ 1 := by linarith [hin.1]
      have hold : P₀ = fingerPoint k (slotPoint (B.endAt j up).2 (slotFlip up e),
          16 * (P₀ 1 - 24)) := by
        conv_lhs => rw [hP₀, hs, ribbonTube_upright B j up hy, hk1]
        ext i
        cases up <;> fin_cases i <;>
          simp [fingerPoint, slotPoint, slotFlip, strandShift] <;> ring
      have hturn : faceTurn B k H j s e =
          slotTurn (H (heightTime (P₀ 1))) (B.endAt j up).2 up e := by
        cases up
        · have hs' : s = 45 / 2 - P₀ 1 := hs
          have : heightTime (43 / 2 + s) = 0 := heightTime_eq_zero (by linarith)
          rw [faceTurn, comp_apply, if_pos hk1, show 45 / 2 - s = P₀ 1 by linarith]
          split_ifs with h
          · rw [this, slotTurn_zero h0 _ _ ((hm j hj false hk1 _).1.apply_slotTurn false he).2.1]
          · rfl
        · have hs' : s = P₀ 1 - 43 / 2 := hs
          have : heightTime (45 / 2 - s) = 0 := heightTime_eq_zero (by linarith)
          rw [faceTurn, comp_apply, if_pos hk1, show 43 / 2 + s = P₀ 1 by linarith]
          split_ifs with h
          · rw [this, slotTurn_zero h0 _ _ he]
          · rfl
      obtain ⟨hH1, hn, -⟩ := (hm j hj up hk1 (heightTime (P₀ 1))).1.apply_slotTurn up he
      have hnew : ribbonTube (B.arc j) (s, faceTurn B k H j s e) =
          fingerPoint k (slotPoint (B.endAt j up).2
            (slotFlip up (slotTurn (H (heightTime (P₀ 1))) (B.endAt j up).2 up e)),
              16 * (P₀ 1 - 24)) := by
        rw [hturn, hs, ribbonTube_upright B j up hy, hk1]
        ext i
        cases up <;> fin_cases i <;>
          simp [fingerPoint, slotPoint, slotFlip, strandShift] <;> ring
      refine ⟨by rw [hnew]; simp [fingerPoint], fun hle => ?_⟩
      rw [hnew]
      conv_lhs => rw [hold]
      rw [hG]
      exact congrArg _ (hdown _ _ _ (slotPoint_mem _ (by rwa [norm_slotFlip])).1 (by linarith) hH1)
    · have hid : faceTurn B k H j s e = e := by
        have one : ∀ up c, (c = cond up (43 / 2 + s) (45 / 2 - s)) → (B.endAt j up).1 = k →
            heightTime c = 0 := by
          intro up c hc hk1
          refine heightTime_eq_zero (le_of_not_gt fun hlt => hin ?_)
          have hs : s = uprightParam up c := by cases up <;> simp [uprightParam, hc]
          rw [hP₀, hs, ribbonTube_upright B j up (by linarith), hk1]
          refine ⟨by simp; linarith, ?_⟩
          have := abs_strandShift_fst up e
          simp only [Matrix.cons_val_zero, add_assoc, add_sub_cancel_left]
          refine (abs_add_le _ _).trans ?_
          rw [this, tubeRadius]
          linarith [(abs_strandPlace_le (B.endAt j up).2).1, Complex.abs_re_le_norm e]
        simp only [faceTurn]
        split_ifs with h1 h2 h2 <;> simp only [comp_apply, id_eq]
        · rw [one true (43 / 2 + s) rfl h1, one false (45 / 2 - s) rfl h2, slotTurn_zero h0 _ _ he,
            slotTurn_zero h0 _ _ he]
        · rw [one true (43 / 2 + s) rfl h1, slotTurn_zero h0 _ _ he]
        · rw [one false (45 / 2 - s) rfl h2, slotTurn_zero h0 _ _ he]
      rw [hid]
      refine ⟨rfl, fun hle => hfix _ ?_⟩
      rcases not_and_or.1 hin with h | h
      · exact .inr (.inr (.inl (le_of_not_gt h)))
      · exact .inl (by linarith [not_le.1 h])
  classical
  let angle' : Fin 10 → X → Circle := fun j y =>
    if h : j ∈ J ∧ y ∈ R ∩ rim j then
      (⟨faceTurn B k H j (P.picture_rim j h.1 y h.2).choose (angle j y : ℂ),
        (bijOn_faceTurn (hm j h.1) hleft hright _).2.mapsTo
          (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))⟩ : Circle)
    else angle j y
  have hangle : ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∀ s,
      P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
        (angle' j y : ℂ) = faceTurn B k H j s (angle j y : ℂ) := fun j hj y hy s hs => by
    rw [show angle' j y = _ from dif_pos (And.intro hj hy)]
    dsimp only
    have he := toSphereThree_injective ((P.picture_rim j hj y hy).choose_spec.symm.trans hs)
    have := (B.ribbonTube_inj j j _ _ (by norm_num [Circle.norm_coe])
      (by norm_num [Circle.norm_coe]) he).2
    rw [show (P.picture_rim j hj y hy).choose = s from congrArg Prod.fst this]
  refine (P.exists_moved G hcones (faceTurn B k H)
    (fun j hj => bijOn_faceTurn (hm j hj) hleft hright)
    (fun j hj => ⟨id, surjective_id, htube j hj⟩)
    (faceCoord' := Function.update faceCoord k fun y => H 1 (faceCoord k y))
    (angle' := angle') (fun l hl y hy hmem => ?_) hangle).elim fun P' ⟨T, hP, hn, hT⟩ =>
      ⟨angle', P', T, hP, hn, fun q hq => by rw [hT, hfix q hq], fun j hj y hy s hs => by
        refine ⟨hangle j hj y hy s hs, ?_⟩
        obtain ⟨q, -, hle, hq⟩ := (P.mem_rim_iff j hj y hy.1).1 hy.2
        rw [← toSphereThree_injective (hs.symm.trans hq)] at hle
        rw [hP, hs, hT, (htube j hj s _ (Circle.norm_coe _).le).2 (hle.trans_eq (by norm_num)),
          hangle j hj y hy s hs]⟩
  obtain ⟨x, hx, e⟩ := hmem
  rcases eq_or_ne l k with rfl | hlk
  · rw [Function.update_self, hG]
    rw [← fingerPoint_injective l e]
    exact congrArg _ (hend x hx)
  · rw [Function.update_of_ne hlk, ← e]
    refine hfix _ (.inl (le_of_not_gt fun hlt => hlk (finger_unique (x := fingerPoint l x 0) ?_
      (hlt.le.trans (by norm_num)))))
    have h := (Complex.abs_re_le_norm x.1).trans (coneModel_bounds (.inr hx)).1
    simp [fingerPoint, abs_mul]
    linarith

end Canon.CraneYetter

end
