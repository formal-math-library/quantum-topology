/-
Where one Y-clasper is carried by the arms of its three slots.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Goals

/-!
# The map of a Y-clasper

The node is shrunk, turned upright and put at its place in the row; beyond a chord each slot
follows its arm.  On a neighbourhood of the flat Y-clasper this is a smooth map which preserves
the orientation, and we record where it puts the points of the surface.

## Main results

* `FiniteTypeFoundations.Unfolding.yMap`, `isOpen_yDomain`, `contMDiffAt_yMap`,
  `preservesAt_yMap`.
* `FiniteTypeFoundations.Unfolding.yMap_surface`: a point of the surface stays in the node or
  goes to the zone of an arm.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper.ThetaRealisation
  (slotCoord slotDir_mul_slotCoord slotCoord_slotDir_mul slotCoord_re_le)

open Clasper (stdOr)

variable {g f : ℕ} {N : ℂ} {s : ℝ} {G : Fin 3 → Goal}

/-- The map of the node: shrunk by `s`, turned upright and moved to `N`. -/
def nodeMap (N : ℂ) (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, N + (s : ℂ) * (Complex.I * p.2))

open Classical in
/-- The map of a Y-clasper with node at `N` of size `s` and the goals `G`. -/
def yMap (N : ℂ) (s : ℝ) (G : Fin 3 → Goal) (p : ℝ × ℂ) : ℝ × ℂ :=
  if h : ∃ k, 39 / 20 < (slotCoord k p.2).re then
    (route N s h.choose (G h.choose)).map (p.1, slotCoord h.choose p.2)
  else nodeMap N s p

/-- The part of the region below the chords. -/
def nodePart : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 / 2 ∧ ∀ k, (slotCoord k p.2).re < 2}

/-- The part beyond the chord at slot `k` of that region. -/
def slotPart (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 / 2 ∧ 39 / 20 < (slotCoord k p.2).re ∧
    ∀ j ≠ k, (slotCoord j p.2).re < 39 / 20}

/-- The region on which the map is used. -/
def yDomain : Set (ℝ × ℂ) :=
  nodePart ∪ ⋃ k, slotPart k

theorem continuous_slotCoord (k : Fin 3) :
    Continuous fun p : ℝ × ℂ => (slotCoord k p.2).re := by
  unfold slotCoord
  fun_prop

theorem yMap_of_mem_slotPart {k : Fin 3} {p : ℝ × ℂ} (h : p ∈ slotPart k) :
    yMap N s G p = (route N s k (G k)).map (p.1, slotCoord k p.2) := by
  have hex : ∃ j, 39 / 20 < (slotCoord j p.2).re := ⟨k, h.2.1⟩
  have hk : hex.choose = k := by
    by_contra hne
    linarith [h.2.2 _ hne, hex.choose_spec]
  rw [yMap, dif_pos hex, hk]

theorem route_map_eq_nodeMap {k : Fin 3} (hG : (G k).Fits g f) (hs : 0 < s)
    {h : ℝ} {ζ : ℂ} (hh : h < 1)
    (hk : (slotCoord k ζ).re ≤ 2) :
    (route N s k (G k)).map (h, slotCoord k ζ) = nodeMap N s (h, ζ) := by
  obtain ⟨c, w, d, a⟩ := route_zero (N := N) (s := s) (k := k) hG
  rw [(route N s k (G k)).map_node (isRegular_route hG hs) hh hk, c, w, d, a, scalePlane_same,
    exp_slotHeading, startPoint, nodeMap]
  refine Prod.ext rfl ?_
  show _ = N + (s : ℂ) * (Complex.I * ζ)
  conv_rhs => rw [← slotDir_mul_slotCoord k ζ]
  push_cast
  ring

theorem yMap_eq_nodeMap (hG : ∀ k, (G k).Fits g f) (hs : 0 < s) {p : ℝ × ℂ}
    (h : ∀ k, (slotCoord k p.2).re ≤ 2) (hp : p.1 < 1) : yMap N s G p = nodeMap N s p := by
  by_cases hex : ∃ k, 39 / 20 < (slotCoord k p.2).re
  · rw [yMap, dif_pos hex]
    exact route_map_eq_nodeMap (hG _) hs hp (h _)
  · rw [yMap, dif_neg hex]

theorem isOpen_slotPart (k : Fin 3) : IsOpen (slotPart k) := by
  have : slotPart k = {p : ℝ × ℂ | |p.1| < 1 / 2} ∩ ({p | 39 / 20 < (slotCoord k p.2).re} ∩
      ⋂ (j) (_ : j ≠ k), {p | (slotCoord j p.2).re < 39 / 20}) := by
    ext p
    simp [slotPart]
  rw [this]
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const (continuous_slotCoord k)).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_slotCoord j) continuous_const))

theorem isOpen_yDomain : IsOpen yDomain := by
  have h : nodePart = {p : ℝ × ℂ | |p.1| < 1 / 2} ∩ ⋂ k, {p | (slotCoord k p.2).re < 2} := by
    ext p
    simp [nodePart]
  refine IsOpen.union ?_ (isOpen_iUnion isOpen_slotPart)
  rw [h]
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_iInter_of_finite fun k => isOpen_lt (continuous_slotCoord k) continuous_const)

/-- The coordinates along a slot, as a map of the model space. -/
def alongSlot (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, slotCoord k p.2)

theorem contDiff_alongSlot (k : Fin 3) : ContDiff ℝ ∞ (alongSlot k) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

theorem det_fderiv_rotation (c : ℂ) (p : ℝ × ℂ) (v : ℂ) :
    (fderiv ℝ (fun q : ℝ × ℂ => (q.1, v + c * q.2)) p).det = Complex.normSq c := by
  have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, v + c * q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.mul ℝ ℂ c)) p := by
    have h1 := ((ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := p))).const_add v
    exact hasFDerivAt_fst.prodMk h1
  rw [h.fderiv, ContinuousLinearMap.det]
  show LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
    (ContinuousLinearMap.mul ℝ ℂ c : ℂ →ₗ[ℝ] ℂ)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have := Clasper.LeafSqueeze.det_mul_add_smulRight c 0 0
  rw [ContinuousLinearMap.det] at this
  simpa using this

theorem preservesAt_alongSlot (k : Fin 3) (p : ℝ × ℂ) :
    (stdOr).PreservesAt stdOr (alongSlot k) p := by
  have e : alongSlot k =
      fun q : ℝ × ℂ => (q.1, 0 + (starRingEnd ℂ) (Clasper.slotDir k) * q.2) := by
    funext q
    rw [zero_add]
    rfl
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [e, det_fderiv_rotation, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
    Clasper.norm_slotDir]
  norm_num

theorem contDiff_nodeMap (N : ℂ) (s : ℝ) : ContDiff ℝ ∞ (nodeMap N s) :=
  contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_snd)))

theorem preservesAt_nodeMap (N : ℂ) (hs : 0 < s) (p : ℝ × ℂ) :
    (stdOr).PreservesAt stdOr (nodeMap N s) p := by
  have e : nodeMap N s = fun q : ℝ × ℂ => (q.1, N + ((s : ℂ) * Complex.I) * q.2) := by
    funext q
    rw [nodeMap, mul_assoc]
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [e, det_fderiv_rotation, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
    mul_one]
  positivity

theorem injective_nodeMap (N : ℂ) (hs : 0 < s) : Function.Injective (nodeMap N s) := fun p q h => by
  have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
  have h2 : (s : ℂ) * (Complex.I * p.2) = (s : ℂ) * (Complex.I * q.2) :=
    add_left_cancel (congrArg Prod.snd h :)
  exact Prod.ext h1 (mul_left_cancel₀ Complex.I_ne_zero
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h2))

/-- Near each point of the region the map agrees with a smooth injective map that preserves the
orientation. -/
theorem yMap_eventuallyEq (hG : ∀ k, (G k).Fits g f) (hs : 0 < s) {p : ℝ × ℂ} (hp : p ∈ yDomain) :
    ∃ F : ℝ × ℂ → ℝ × ℂ, yMap N s G =ᶠ[𝓝 p] F ∧ ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (stdOr).PreservesAt stdOr F p := by
  rcases hp with ⟨h0, h1⟩ | hp
  · refine ⟨nodeMap N s, ?_, contDiff_nodeMap N s, injective_nodeMap N hs,
      preservesAt_nodeMap N hs p⟩
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds h0,
      eventually_all.2 fun j =>
        (isOpen_lt (continuous_slotCoord j) continuous_const).mem_nhds (h1 j)] with x a b
    exact yMap_eq_nodeMap hG hs (fun k => (b k).le) (by linarith [(abs_lt.1 a).2])
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have hR := isRegular_route (N := N) (k := k) (hG k) hs
    refine ⟨(route N s k (G k)).map ∘ alongSlot k, ?_,
      (Arm.contDiff_map hR).comp (contDiff_alongSlot k), ?_, ?_⟩
    · filter_upwards [(isOpen_slotPart k).mem_nhds hk] with x hx using yMap_of_mem_slotPart hx
    · refine (Arm.injective_map hR).comp fun a b e => ?_
      have h1 : a.1 = b.1 := (congrArg Prod.fst e :)
      have h2 : slotCoord k a.2 = slotCoord k b.2 := (congrArg Prod.snd e :)
      exact Prod.ext h1 (by rw [← slotDir_mul_slotCoord k a.2, h2, slotDir_mul_slotCoord])
    · exact Manifold.Orientation.PreservesAt.comp (Arm.preserves_map hR _)
        (preservesAt_alongSlot k p)
        ((Arm.contDiff_map hR).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contDiff_alongSlot k).contMDiff.mdifferentiableAt (n := ∞) (by simp))

theorem contMDiffAt_yMap (hG : ∀ k, (G k).Fits g f) (hs : 0 < s) {p : ℝ × ℂ} (hp : p ∈ yDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (yMap N s G) p := by
  obtain ⟨F, e, hF, -, -⟩ := yMap_eventuallyEq (N := N) hG hs hp
  exact hF.contMDiff.contMDiffAt.congr_of_eventuallyEq e

theorem preservesAt_yMap (hG : ∀ k, (G k).Fits g f) (hs : 0 < s) {p : ℝ × ℂ} (hp : p ∈ yDomain) :
    (stdOr).PreservesAt stdOr (yMap N s G) p := by
  obtain ⟨F, e, -, -, hF⟩ := yMap_eventuallyEq (N := N) hG hs hp
  exact hF.congr_of_eventuallyEq e.symm

/-! ### The points of the surface -/

/-- A point of the flat Y-clasper below the chords. -/
def IsNodePoint (ζ : ℂ) : Prop :=
  ‖ζ‖ ≤ 31 / 10 ∧ ∀ k, (slotCoord k ζ).re ≤ 2

/-- The point `q` of the band or of the leaf in the coordinates along a slot, beyond the chord. -/
def IsArmPoint (α : ℝ) (q : ℂ) : Prop :=
  2 < q.re ∧ 2 < (squeezeLeaf α q).re ∧
    ((IsBandOffset (squeezeLeaf α q - (26 / 5 : ℝ)) ∧ q.re ≤ 16 / 5 ∧ |q.im| ≤ 21 / 10) ∨
      (IsLeafOffset (squeezeLeaf α q - (26 / 5 : ℝ)) ∧ ((0 : ℝ), (26 / 5 : ℝ) - q) ∈
        Clasper.stdAnnulus))

/-- The points of the flat Y-clasper. -/
theorem flatY_point {p : ℝ × ℂ} (hp : p ∈ (⋃ k : Fin 3,
      (fun x => Clasper.slotRot k (Clasper.stdFlip false x)) '' Clasper.stdAnnulus) ∪
      Clasper.stdDisc ∪ ⋃ k : Fin 3, Clasper.slotRot k '' Clasper.stdBand) (α : Fin 3 → ℝ) :
    p.1 = 0 ∧ (IsNodePoint p.2 ∨
      ∃ k, p ∈ slotPart k ∧ IsArmPoint (α k) (slotCoord k p.2)) := by
  have hslot : ∀ (k : Fin 3) {q : ℂ}, 2 < q.re → (q.re ≤ 16 / 5 ∧ |q.im| ≤ 21 / 10 ∨
      3 ≤ q.re ∧ |q.im| ≤ 29 / 10) →
      ((0 : ℝ), Clasper.slotDir k * q) ∈ slotPart k := by
    intro k q h2 h
    refine ⟨by norm_num, by rw [slotCoord_slotDir_mul]; linarith, fun j hj => ?_⟩
    have hle := slotCoord_re_le hj.symm q
    change (slotCoord j (Clasper.slotDir k * q)).re < _
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  rcases hp with (hp | hp) | hp
  · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨⟨hx0, hxn, hxc⟩, hxi⟩ := hx
    have e : Clasper.slotRot k (Clasper.stdFlip false x) =
        ((0 : ℝ), Clasper.slotDir k * ((26 / 5 : ℝ) - x.2)) := by
      refine Prod.ext ?_ ?_
      · simp [Clasper.slotRot, Clasper.stdFlip, hx0]
      · simp [Clasper.slotRot, Clasper.stdFlip]
    beta_reduce
    rw [e]
    refine ⟨rfl, .inr ⟨k, ?_, ?_⟩⟩
    · have hc0 := hxc 0
      have him := (Complex.abs_im_le_norm x.2).trans hxn
      simp [Clasper.slotDir] at hc0
      refine hslot k ?_ (.inr ⟨?_, ?_⟩) <;> simp <;> linarith
    · rw [slotCoord_slotDir_mul]
      have hmem : ((0 : ℝ), ((26 / 5 : ℝ) : ℂ) - (((26 / 5 : ℝ) : ℂ) - x.2)) ∈
          Clasper.stdAnnulus := by
        rw [sub_sub_cancel]
        exact ⟨⟨rfl, hxn, hxc⟩, hxi⟩
      have hl := isLeafOffset_squeeze (α k) (p := x) ⟨⟨hx0, hxn, hxc⟩, hxi⟩
      have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hl.2)
      have hc0 := hxc 0
      simp [Clasper.slotDir] at hc0
      refine ⟨by simp; linarith, ?_, .inr ⟨hl, hmem⟩⟩
      simp only [Complex.sub_re, Complex.ofReal_re] at hr
      linarith
  · exact ⟨hp.1, .inl ⟨hp.2.1.trans (by norm_num), hp.2.2⟩⟩
  · obtain ⟨k, x, ⟨hx0, hx1, hx2, hx3⟩, rfl⟩ := mem_iUnion.1 hp
    refine ⟨hx0, ?_⟩
    show IsNodePoint (Clasper.slotDir k * x.2) ∨ _
    rcases hx1.eq_or_lt with h | h
    · refine .inl ⟨?_, fun j => ?_⟩
      · rw [norm_mul, Clasper.norm_slotDir, one_mul,
          ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply, ← h,
          ← abs_mul_abs_self x.2.im]
        nlinarith [abs_nonneg x.2.im]
      · rcases eq_or_ne k j with rfl | hj
        · rw [slotCoord_slotDir_mul]; linarith
        · linarith [slotCoord_re_le hj x.2]
    · refine .inr ⟨k, ?_, ?_⟩
      · have := hslot k h (.inl ⟨hx2, hx3⟩)
        show (x.1, Clasper.slotDir k * x.2) ∈ _
        rwa [hx0]
      · show IsArmPoint (α k) (slotCoord k (Clasper.slotDir k * x.2))
        rw [slotCoord_slotDir_mul]
        obtain ⟨hb, hge⟩ := isBandOffset_squeeze (α k) hx1 hx2 hx3
        exact ⟨h, h.trans_le hge, .inl ⟨hb, hx2, hx3⟩⟩

end FiniteTypeFoundations.Unfolding
