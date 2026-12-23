/-
The picture of the used part of a planar block from two balls.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.NodeRim

/-!
# A picture of a planar block from two balls

A space made of two balls, carried onto the two halves of the sphere so that they meet over the
free points of the plane of a planar block, is pictured in the exterior of the used cones and
tubes: on either ball a face is the part over the node of its finger, in the coordinates
`usedNodeCoord`, and a rim the part over the rim of its arc, in the angle of the strip; over the
chart `rimPoint` of a rim the picture is on the tube at the same parameter.

## Main results

* `Canon.CraneYetter.BlockEnds.coneBoundary_iff`: the boundary of a cone seen from one side;
* `Canon.CraneYetter.BlockEnds.rim_of_tube`, `tube_of_rim`: the same for a tube;
* `Canon.CraneYetter.exists_usedPicture_of_halves`: the picture.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The node lies near its finger and above the box. -/
theorem closure_capLow_pos_subset :
    closure {p : ℝ × ℝ | 0 < capLow p.1 p.2} ⊆ {p | |p.1| ≤ 3 / 80 ∧ 23 ≤ p.2} := by
  refine closure_minimal (fun p hp => ?_) ((isClosed_le (continuous_abs.comp continuous_fst)
    continuous_const).inter (isClosed_le continuous_const continuous_snd))
  constructor
  · exact le_of_not_gt fun h => ne_of_gt hp (cap_eq_zero (.inl h.le) false)
  · exact le_of_not_gt fun h => ne_of_gt hp (cap_eq_zero (.inr h.le) false)

variable {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)} {g : Bool → ℝ × ℝ → ℝ}
  (hg : BlockEnds B K J g) (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) {Ψ : E ≃ₜ E}
  (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2])

include hg hJK hΨ

/-- A point on one side of the graphs is not in the used part. -/
theorem BlockEnds.symm_notMem {b : Bool} {v : E}
    (hv : 0 ≤ sideSign b * (v 2 - g b (groundPoint v))) :
    Ψ.symm v ∉ (⋃ k ∈ (K : Set (Fin 5)), modelCone k) ∪ B.usedTubes J := fun h => by
  obtain ⟨a, c⟩ := (hg.mem_used_iff hJK hΨ v).1 h
  cases b <;> simp [sideSign] at hv <;> linarith

/-- **The boundary of a cone seen from one side**: it is over the node, on the graph. -/
theorem BlockEnds.coneBoundary_iff {k : Fin 5} (hk : k ∈ K) {b : Bool} {v : E}
    (hv : 0 ≤ sideSign b * (v 2 - g b (groundPoint v))) :
    Ψ.symm v ∈ modelConeBoundary k ↔
      v 2 = g b (groundPoint v) ∧ groundPoint v ∈ blockNode B J k := by
  have hcl : Ψ.symm v ∈ closure (modelCone k) ↔ v ∈ closure (Ψ '' modelCone k) := by
    rw [← Ψ.image_closure]
    exact ⟨fun h => ⟨_, h, Ψ.apply_symm_apply v⟩, fun ⟨q, hq, e⟩ => by rwa [← e, Ψ.symm_apply_apply]⟩
  set S := usedSlots B J k
  set shift : E → ℝ × ℝ := fun u => (u 0 - 16 * ((k : ℕ) : ℝ), u 1) with hshift
  have hshiftc : Continuous shift :=
    ((PiLp.continuous_apply 2 _ 0).sub continuous_const).prodMk (PiLp.continuous_apply 2 _ 1)
  constructor
  · intro hP
    have hclo : v ∈ {u : E | shift u ∈ closure {p : ℝ × ℝ | 0 < capLow p.1 p.2} ∧
        capCentre (shift u).1 (shift u).2 - capLow (shift u).1 (shift u).2 ≤ u 2 ∧
        u 2 ≤ capCentre (shift u).1 (shift u).2 + capHigh (shift u).1 (shift u).2} := by
      refine closure_minimal ?_ ?_ (hcl.1 (by rw [closure_modelCone]; exact .inr hP))
      · rintro _ ⟨q, hq, rfl⟩
        have hd := ((mem_modelCone_iff k q).1 hq).1
        have hnear : |Ψ q 0 - 16 * (k : ℕ)| ≤ 1 := by
          rw [hΨ]; simp
          exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one
        have h := ((deepen_mem_iff hΨ hk (Ψ q) hnear).1.trans (mem_deepCone_iff _ _ _)).1
          (by rwa [Ψ.symm_apply_apply])
        refine ⟨subset_closure (show 0 < capLow (shift (Ψ q)).1 (shift (Ψ q)).2 from ?_),
          h.1.le, h.2.le⟩
        rcases (capLow_nonneg (shift (Ψ q)).1 (shift (Ψ q)).2).lt_or_eq with h0 | h0
        · exact h0
        · have e : capHigh (shift (Ψ q)).1 (shift (Ψ q)).2 = capLow (shift (Ψ q)).1 (shift (Ψ q)).2 :=
            capHigh_eq_capLow ∅ (by rw [← h0]; exact slotHeight_nonneg _ _ _)
          simp only [hshift] at h0 e
          linarith [h.1, h.2]
      · have hz : Continuous fun u : E => u 2 := PiLp.continuous_apply 2 _ 2
        exact (isClosed_closure.preimage hshiftc).inter
          ((isClosed_le ((continuous_capCentre.comp hshiftc).sub (continuous_capLow.comp hshiftc))
            hz).inter (isClosed_le hz
              ((continuous_capCentre.comp hshiftc).add (continuous_capHigh.comp hshiftc))))
    obtain ⟨hS, hlo, hhi⟩ := hclo
    obtain ⟨hx, hy⟩ := closure_capLow_pos_subset hS
    simp only [hshift] at hx hy hS hlo hhi
    have hn := hg.near k hk (groundPoint v) (hx.trans (by norm_num)) hy b
    simp only [groundPoint] at hn hv ⊢
    rw [hn] at hv ⊢
    set x := v 0 - 16 * ((k : ℕ) : ℝ)
    cases b
    · simp only [nodeEnd, Bool.false_eq_true, if_false, sideSign, cond_false, neg_mul, one_mul,
        Left.nonneg_neg_iff, sub_nonpos] at hv ⊢
      have h1 := le_max_left (slotHeight S x (v 1)) (capLow x (v 1))
      have h2 := le_max_right (slotHeight S x (v 1)) (capLow x (v 1))
      exact ⟨by linarith, hS, show slotHeight S x (v 1) ≤ capLow x (v 1) by linarith⟩
    · simp only [nodeEnd, if_true, sideSign, cond_true, one_mul, sub_nonneg] at hv ⊢
      have h1 := le_max_left (slotHeight S x (v 1)) (capHigh x (v 1))
      have h2 := le_max_right (slotHeight S x (v 1)) (capHigh x (v 1))
      refine ⟨by linarith, hS, show slotHeight S x (v 1) ≤ capLow x (v 1) from ?_⟩
      by_contra! h
      linarith [capHigh_eq_capLow S h.le]
  · rintro ⟨hz, hS, hL⟩
    simp only [groundPoint] at hS hL hz
    change slotHeight (usedSlots B J k) (v 0 - 16 * ((k : ℕ) : ℝ)) (v 1) ≤
      capLow (v 0 - 16 * ((k : ℕ) : ℝ)) (v 1) at hL
    obtain ⟨hx, hy⟩ := closure_capLow_pos_subset hS
    simp only at hx hy
    rw [hg.near k hk (v 0, v 1) (hx.trans (by norm_num)) hy b] at hz
    have hmem : Ψ.symm v ∈ closure (modelCone k) := by
      rw [hcl]
      set cap : ℝ × ℝ → ℝ := fun p => (cond b capHigh capLow) p.1 p.2
      set f : ℝ → ℝ × ℝ → E := fun t p =>
        !₂[16 * ((k : ℕ) : ℝ) + p.1, p.2, capCentre p.1 p.2 + sideSign b * (t * cap p)] with hf
      have hin : ∀ p, 0 < capLow p.1 p.2 → f 1 p ∈ closure (Ψ '' modelCone k) := by
        intro p hp
        have hc : Continuous fun t => f t p := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          fin_cases i <;> simp <;> fun_prop
        refine MapsTo.closure (s := Ico (0 : ℝ) 1) (fun t ht => ?_) hc
          (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
        refine ⟨Ψ.symm (f t p), ?_, Ψ.apply_symm_apply _⟩
        have hp' := closure_capLow_pos_subset (subset_closure hp)
        refine ((deepen_mem_iff hΨ hk _ (by simpa [hf] using hp'.1.trans (by norm_num))).1.trans
          (mem_deepCone_iff _ _ _)).2 ?_
        have hle := capLow_le_capHigh p.1 p.2
        simp only [hf, cap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.toLp_apply, add_sub_cancel_left]
        cases b <;> simp only [sideSign, cond_false, cond_true] <;> constructor <;>
          nlinarith [ht.1, ht.2]
      have hcf : Continuous (f 1) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        have : Continuous cap := by cases b; exacts [continuous_capLow, continuous_capHigh]
        fin_cases i <;> simp
        · fun_prop
        · exact continuous_snd
        · exact continuous_capCentre.add (continuous_const.mul this)
      have hv' : v = f 1 (v 0 - 16 * ((k : ℕ) : ℝ), v 1) := by
        ext i
        fin_cases i
        · simp [hf]
        · simp [hf]
        · show v 2 = _
          rw [hz]
          cases b
          · simp only [hf, nodeEnd, sideSign, cap, Bool.false_eq_true, if_false, cond_false,
              max_eq_right hL]
            simp
            ring
          · simp only [hf, nodeEnd, sideSign, cap, if_true, cond_true,
              max_eq_right (hL.trans (capLow_le_capHigh _ _))]
            simp
      rw [hv', ← closure_closure (s := Ψ '' modelCone k)]
      exact MapsTo.closure (s := {p : ℝ × ℝ | 0 < capLow p.1 p.2}) (fun p hp => hin p hp) hcf hS
    rw [closure_modelCone] at hmem
    exact hmem.resolve_left fun h => hg.symm_notMem hJK hΨ hv (.inl (mem_iUnion₂.2 ⟨k, hk, h⟩))

/-- The coordinates of a point of the boundary of a cone over its node. -/
theorem BlockEnds.fingerPoint_nodeCoord {k : Fin 5} (hk : k ∈ K) {b : Bool} {v : E}
    (hv : 0 ≤ sideSign b * (v 2 - g b (groundPoint v))) (hP : Ψ.symm v ∈ modelConeBoundary k) :
    Ψ.symm v = fingerPoint k
      (usedNodeCoord (usedSlots B J k) b ((groundPoint v).1 - 16 * (k : ℕ), (groundPoint v).2)) := by
  obtain ⟨hz, hS, -⟩ := (hg.coneBoundary_iff hJK hΨ hk hv).1 hP
  obtain ⟨hx, hy⟩ := closure_capLow_pos_subset hS
  obtain ⟨e1, e0, e2⟩ := deepen_coneBoundary hΨ hk hP
  rw [Ψ.apply_symm_apply] at e1 e0 e2
  rw [hg.near k hk _ (hx.trans (by norm_num)) hy b] at hz
  simp only [groundPoint] at hz ⊢
  ext i
  fin_cases i <;> simp [fingerPoint, usedNodeCoord, ← e0, ← e2, ← hz, e1] <;> ring

omit hJK in
/-- **A tube seen from one side** is over the rim of its arc, on the graph, at the angle of the
strip. -/
theorem BlockEnds.rim_of_tube (hinj : HasPlanarShadows B J) {j : Fin 10} (hj : j ∈ J) {b : Bool}
    {v : E} (hv : 0 ≤ sideSign b * (v 2 - g b (groundPoint v))) {p : ℝ × ℂ} (hp : ‖p.2‖ = 1)
    (hpy : ribbonTube (B.arc j) p 1 ≤ 383 / 16) (hP : Ψ.symm v = ribbonTube (B.arc j) p) :
    v 2 = g b (groundPoint v) ∧ groundPoint v ∈ usedRim B K j ∧
      ∀ q ∈ stripBox, stripPoint B j q = groundPoint v →
        p.2 = ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩ := by
  obtain ⟨h0, h2, h1⟩ := deepen_symm_apply hΨ v
  have hvy : v 1 ≤ 383 / 16 := by rw [hP] at h1; linarith
  obtain ⟨s, hs⟩ : ∃ s, ribbonTube (B.arc j) (s, p.2) = v := by
    rcases near_or_far K (groundPoint v) with ⟨k, hk, hx, hy⟩ | hfar
    · simp only [groundPoint] at hx hy
      obtain ⟨e, m, he, -, -, e0, e2⟩ := exists_upright_of_mem hj hp.le (k := k) hP.symm
        (by rwa [h0]) (by linarith)
      rw [h0] at e0
      rw [h2] at e2
      refine ⟨uprightParam e (v 1), ?_⟩
      rw [ribbonTube_upright B j e (by linarith), he]
      ext i
      fin_cases i <;> simp [← e0, ← e2]
    · exact ⟨p.1, by rw [← deepen_symm_of_far hΨ (v := v) hfar, hP]⟩
  have hgr : groundPoint v = stripPoint B j (s, p.2.re) := by
    rw [← hs, groundPoint_ribbonTube]
  have hre := (Complex.abs_re_le_norm p.2).trans hp.le
  have hy' : (stripPoint B j (s, p.2.re)).2 ≤ 383 / 16 := by rw [← hgr]; exact hvy
  have hbox : (s, p.2.re) ∈ stripBox := mem_stripBox_of_le B j hre (by linarith)
  have hv2 : v 2 = B.arc j s 2 + tubeRadius * p.2.im := by rw [← hs, ribbonTube_apply_two]
  have hsq : p.2.im ^ 2 = 1 - p.2.re ^ 2 := by
    have := Complex.sq_norm p.2
    rw [hp, Complex.normSq_apply] at this
    linarith
  have hroot : √(1 - p.2.re ^ 2) = |p.2.im| := by rw [← hsq, sqrt_sq_eq_abs]
  have hh := stripHeight_of_le B j hy'
  rw [hgr, hg.strip j hj _ hbox hy' b] at hv ⊢
  simp only [hh, hroot] at hv ⊢
  have hmain : sideSign b * p.2.im = |p.2.im| ∧
      blockCap K b (stripPoint B j (s, p.2.re)) ≤ tubeRadius * |p.2.im| := by
    have a1 := le_max_left (tubeRadius * |p.2.im|) (blockCap K b (stripPoint B j (s, p.2.re)))
    have a2 := le_max_right (tubeRadius * |p.2.im|) (blockCap K b (stripPoint B j (s, p.2.re)))
    obtain ⟨i1, i2⟩ := abs_le.1 (le_refl |p.2.im|)
    rw [hv2] at hv
    simp only [tubeRadius] at hv a1 a2 ⊢
    cases b <;> simp [sideSign] at hv ⊢ <;> constructor <;> linarith
  refine ⟨?_, ⟨hy', _, hbox, rfl, ?_⟩, fun q hq e => ?_⟩
  · rw [hv2, max_eq_left hmain.2, ← hmain.1]
    cases b <;> simp [sideSign]
  · rw [hh, hroot]
    cases b
    · exact hmain.2
    · exact (blockCap_false_le_true K _).trans hmain.2
  · obtain ⟨-, rfl⟩ := hinj j hj j hj q (s, p.2.re) (by linarith [abs_le.2 hq.2]) (by linarith) e
    refine Complex.ext rfl ?_
    show p.2.im = sideSign b * √(1 - p.2.re ^ 2)
    rw [hroot, ← hmain.1]
    cases b <;> simp [sideSign]

/-- Over the rim of an arc the graph is on its tube. -/
theorem BlockEnds.tube_of_rim {j : Fin 10} (hj : j ∈ J) {b : Bool} {v : E}
    (hv : v 2 = g b (groundPoint v)) (hx : groundPoint v ∈ usedRim B K j) :
    ∃ p : ℝ × ℂ, ‖p.2‖ = 1 ∧ ribbonTube (B.arc j) p 1 ≤ 383 / 16 ∧
      Ψ.symm v = ribbonTube (B.arc j) p := by
  obtain ⟨hy, q, hq, hgr, hcap⟩ := hx
  have hy' : (stripPoint B j q).2 ≤ 383 / 16 := by rw [hgr]; exact hy
  have hh := stripHeight_of_le B j hy'
  have hcb : blockCap K b (stripPoint B j q) ≤ stripHeight B j q := by
    rw [← hgr] at hcap
    cases b
    · exact hcap
    · rw [hg.cap_eq j hj q hq hcap]; exact hcap
  rw [← hgr, hg.strip j hj q hq hy' b, max_eq_left hcb, hh] at hv
  have ha : q.2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 hq.2)
  set w : ℂ := ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩ with hw
  have hw1 : ‖w‖ = 1 := by
    rw [Complex.norm_def, sqrt_eq_one, Complex.normSq_apply]
    cases b <;> simp [hw, sideSign] <;> rw [Real.mul_self_sqrt (by linarith)] <;> ring
  have hribbon : ribbonTube (B.arc j) (q.1, w) = v := by
    have hgw := groundPoint_ribbonTube B j q.1 w
    rw [show (q.1, w.re) = q from rfl, hgr] at hgw
    simp only [groundPoint, Prod.ext_iff] at hgw
    ext i
    fin_cases i
    · exact hgw.1
    · exact hgw.2
    · show ribbonTube (B.arc j) (q.1, w) 2 = v 2
      rw [ribbonTube_apply_two, hv]
      simp [hw]
      ring
  obtain ⟨h0, h2, h1⟩ := deepen_symm_apply hΨ v
  rcases near_or_far K (groundPoint v) with ⟨k, hk, hx', hy''⟩ | hfar
  · simp only [groundPoint] at hx' hy'' hy
    have hle : Ψ.symm v 1 ≤ 383 / 16 := by
      by_contra! hgt
      obtain ⟨hc, hcut⟩ := deepen_mem_iff hΨ hk v hx'
      have hlow := not_le.1 fun h => hgt.not_ge (hcut.2 h)
      have hd : (v 0 - 16 * (k : ℕ)) ^ 2 + v 2 ^ 2 < (3 / 80) ^ 2 :=
        not_le.1 fun h => by rw [capDepth_eq_zero h, sub_zero] at hlow; linarith
      have hin : Ψ.symm v ∈ modelCone k := hc.2 ⟨hd, hlow, by
        have : √((v 0 - 16 * (k : ℕ)) ^ 2 + v 2 ^ 2) < 3 / 80 := (sqrt_lt' (by norm_num)).2 hd
        have := le_max_right (0 : ℝ)
          (5 / 6 * (3 / 80 - √((v 0 - 16 * (k : ℕ)) ^ 2 + v 2 ^ 2)))
        simp only [coneTop]
        linarith⟩
      have hnot := hg.symm_notMem hJK hΨ (b := b) (v := v) (by
        rw [← hgr, hg.strip j hj q hq hy' b, max_eq_left hcb, hh, hv, sub_self, mul_zero])
      exact hnot (.inl (mem_iUnion₂.2 ⟨k, hk, hin⟩))
    obtain ⟨e, m, he, -, -, e0, e2⟩ := exists_upright_of_mem hj (p := (q.1, w)) hw1.le (k := k)
      hribbon hx' hy''
    refine ⟨(uprightParam e (Ψ.symm v 1), w), hw1, ?_, ?_⟩
    all_goals rw [ribbonTube_upright B j e (by linarith), he]
    · simpa using hle
    · ext i
      fin_cases i <;> simp [h0, h2, ← e0, ← e2]
  · rw [deepen_symm_of_far hΨ (v := v) hfar]
    refine ⟨(q.1, w), hw1, ?_, hribbon.symm⟩
    rw [hribbon]
    exact hy

end Canon.CraneYetter

namespace Canon.CraneYetter

private abbrev E' := EuclideanSpace ℝ (Fin 3)

/-- **The picture from two balls.** -/
theorem exists_usedPicture_of_halves {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
    (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J) {Y : Type*}
    [TopologicalSpace Y] {Q : Bool → Set Y} {φ : Bool → Y → SphereThree}
    (hQ : ∀ b, IsClosed (Q b)) (hφ : ∀ b, ContinuousOn (φ b) (Q b))
    (hbij : ∀ b, BijOn (φ b) (Q b) (halfSphere b))
    (hmeet : ∀ b, ∀ y ∈ Q b, (y ∈ Q (!b) ↔ φ b y = SphereThree.northPole ∨
      ∃ x ∈ blockFree B K J, φ b y = toSphereThree (planePoint x)))
    (hagree : ∀ y ∈ Q true ∩ Q false, φ true y = φ false y)
    {face : Fin 5 → Set Y} {faceCoord : Fin 5 → Y → ℂ × ℝ} {rim : Fin 10 → Set Y}
    {angle : Fin 10 → Y → Circle}
    (hface : ∀ b, ∀ k ∈ K, ∀ y ∈ Q b,
      (y ∈ face k ↔ ∃ x ∈ blockNode B J k, φ b y = toSphereThree (planePoint x)))
    (hcoord : ∀ b, ∀ k ∈ K, ∀ y ∈ Q b ∩ face k, ∀ x, φ b y = toSphereThree (planePoint x) →
      faceCoord k y = usedNodeCoord (usedSlots B J k) b (x.1 - 16 * (k : ℕ), x.2))
    (hrim : ∀ b, ∀ j ∈ J, ∀ y ∈ Q b,
      (y ∈ rim j ↔ ∃ x ∈ usedRim B K j, φ b y = toSphereThree (planePoint x)))
    (hangle : ∀ b, ∀ j ∈ J, ∀ y ∈ Q b ∩ rim j, ∀ q ∈ stripBox,
      φ b y = toSphereThree (planePoint (stripPoint B j q)) →
      (angle j y : ℂ) = ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩) :
    ∃ (P : UsedPicture B K J (Q true ∪ Q false) face faceCoord rim angle)
      (T : Bool → SphereThree ≃ₜ SphereThree),
      (∀ b, ∀ y ∈ Q b, P.picture y = T b (φ b y)) ∧
      (∀ b, T b SphereThree.northPole = SphereThree.northPole) ∧
      (∀ b (p : E'), 25 ≤ p 1 → T b (toSphereThree p) = toSphereThree p) ∧
      ∀ b, ∀ j ∈ J, ∀ q ∈ rimBox, ∀ y ∈ Q b,
        φ b y = toSphereThree (planePoint (rimPoint B j q)) →
        P.picture y = toSphereThree
          (ribbonTube (B.arc j) (q.1, ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩)) := by
  obtain ⟨g, hg⟩ := exists_usedEnds hJK hinj
  obtain ⟨Ψ, hΨ⟩ := exists_deepen K
  obtain ⟨F, S, hFc, hFi, hFim, hFS, hSn, hS⟩ := exists_picture_compl_betweenGraphs hg.continuous
    hg.le hQ hφ hbij (fun b y hy => by
      rw [hmeet b y hy]
      refine or_congr_right ⟨fun ⟨x, hx, e⟩ => ⟨planePoint x, by simp [planePoint],
        by rwa [groundPoint_planePoint, hg.free], e⟩, fun ⟨p, hp2, hp, e⟩ =>
          ⟨groundPoint p, (hg.free _).1 hp, by rw [e, ← eq_planePoint_iff.2 ⟨rfl, hp2⟩]⟩⟩) hagree
  obtain ⟨G, hG⟩ := exists_sphereHomeomorph Ψ.symm
  have hGn : G SphereThree.northPole = SphereThree.northPole := by
    by_contra h
    obtain ⟨p, hp⟩ := (eq_northPole_or_exists _).resolve_left h
    rw [← Ψ.symm_apply_apply p, ← hG] at hp
    exact toSphereThree_ne_northPole _ (G.injective hp)
  have key : ∀ b, ∀ y ∈ Q b, (φ b y = SphereThree.northPole ∧
      G (F y) = SphereThree.northPole) ∨ ∃ p v : E', φ b y = toSphereThree p ∧
        G (F y) = toSphereThree (Ψ.symm v) ∧ groundPoint v = groundPoint p ∧
        0 ≤ sideSign b * (v 2 - g b (groundPoint v)) ∧
        (v 2 = g b (groundPoint v) ↔ p 2 = 0) := by
    intro b y hy
    rw [hFS b y hy]
    rcases eq_northPole_or_exists (φ b y) with h | ⟨p, hp⟩
    · exact .inl ⟨h, by rw [h, hSn, hGn]⟩
    · refine .inr ⟨p, verticalShear (hg.continuous b) p, hp.symm, by rw [← hp, hS, hG],
        groundPoint_verticalShear _ p, ?_, ?_⟩
      · rw [groundPoint_verticalShear, verticalShear_apply_two, add_sub_cancel_right]
        exact toSphereThree_mem_halfSphere.1 (hp ▸ (hbij b).mapsTo hy)
      · rw [groundPoint_verticalShear, verticalShear_apply_two]
        exact add_eq_right
  have side : ∀ y ∈ Q true ∪ Q false, ∃ b, y ∈ Q b :=
    fun y hy => hy.elim (⟨true, ·⟩) (⟨false, ·⟩)
  have hplane : ∀ {p : E'} {x : ℝ × ℝ} {q : SphereThree}, q = toSphereThree p →
      q = toSphereThree (planePoint x) → groundPoint p = x ∧ p 2 = 0 := fun h h' =>
    eq_planePoint_iff.1 (toSphereThree_injective (h.symm.trans h'))
  have e24 : (24 : ℝ) - 1 / 16 = 383 / 16 := by norm_num
  refine ⟨
    { picture := fun y => G (F y)
      continuousOn_picture := G.continuous.comp_continuousOn hFc
      injOn_picture := fun y hy y' hy' e => hFi hy hy' (G.injective e)
      image_picture := ?_
      mem_face_iff := ?_
      picture_face := ?_
      mem_rim_iff := ?_
      picture_rim := ?_ }, fun b => (S b).trans G, fun b y hy => ?_, fun b => ?_, fun b p hp => ?_,
      fun b j hj q hq y hy e => ?_⟩
  · rw [← image_image G F, hFim, Homeomorph.image_compl, image_image]
    simp only [hG]
    rw [← image_image toSphereThree Ψ.symm]
    congr 2
    refine Subset.antisymm ?_ fun u hu => ⟨Ψ u, ?_, Ψ.symm_apply_apply u⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (hg.mem_used_iff hJK hΨ u).2 hu
    · exact (hg.mem_used_iff hJK hΨ (Ψ u)).1 (by rwa [Ψ.symm_apply_apply])
  · intro k hk y hy
    obtain ⟨b, hb⟩ := side y hy
    rw [hface b k hk y hb]
    rcases key b y hb with ⟨h, h'⟩ | ⟨p, v, h, h', hgr, hv, heq⟩
    · rw [h, h']
      exact iff_of_false (fun ⟨x, _, e⟩ => toSphereThree_ne_northPole _ e.symm)
        fun ⟨x, _, e⟩ => toSphereThree_ne_northPole _ e
    rw [h', toSphereThree_injective.mem_set_image, hg.coneBoundary_iff hJK hΨ hk hv, heq, hgr]
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨h2, hx⟩ =>
      ⟨groundPoint p, hx, by rw [h, ← eq_planePoint_iff.2 ⟨rfl, h2⟩]⟩⟩
    obtain ⟨rfl, h2⟩ := hplane h e
    exact ⟨h2, hx⟩
  · intro k hk y ⟨hy, hyf⟩
    obtain ⟨b, hb⟩ := side y hy
    obtain ⟨x, hx, e⟩ := (hface b k hk y hb).1 hyf
    rcases key b y hb with ⟨h, -⟩ | ⟨p, v, h, h', hgr, hv, heq⟩
    · exact absurd (h.symm.trans e).symm (toSphereThree_ne_northPole _)
    obtain ⟨hgp, h2⟩ := hplane h e
    show G (F y) = _
    rw [h', hcoord b k hk y ⟨hb, hyf⟩ x e, hg.fingerPoint_nodeCoord hJK hΨ hk hv
      ((hg.coneBoundary_iff hJK hΨ hk hv).2 ⟨heq.2 h2, by rwa [hgr, hgp]⟩), hgr, hgp]
  · intro j hj y hy
    obtain ⟨b, hb⟩ := side y hy
    rw [hrim b j hj y hb, e24]
    rcases key b y hb with ⟨h, h'⟩ | ⟨p, v, h, h', hgr, hv, heq⟩
    · rw [h, h']
      exact iff_of_false (fun ⟨x, _, e⟩ => toSphereThree_ne_northPole _ e.symm)
        fun ⟨q, _, _, e⟩ => toSphereThree_ne_northPole _ e.symm
    rw [h']
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨q, hq, hqy, e⟩ => ?_⟩
    · obtain ⟨rfl, h2⟩ := hplane h e
      obtain ⟨q, hq, hqy, e'⟩ := hg.tube_of_rim hJK hΨ hj (heq.2 h2) (by rwa [hgr])
      exact ⟨q, hq, hqy, congrArg _ e'⟩
    · obtain ⟨hz, hx, -⟩ :=
        hg.rim_of_tube hΨ hinj hj hv hq hqy (toSphereThree_injective e)
      exact ⟨groundPoint v, hx, by rw [h, ← eq_planePoint_iff.2 ⟨hgr.symm, heq.1 hz⟩]⟩
  · intro j hj y ⟨hy, hyr⟩
    obtain ⟨b, hb⟩ := side y hy
    obtain ⟨x, hx, e⟩ := (hrim b j hj y hb).1 hyr
    rcases key b y hb with ⟨h, -⟩ | ⟨p, v, h, h', hgr, hv, heq⟩
    · exact absurd (h.symm.trans e).symm (toSphereThree_ne_northPole _)
    obtain ⟨rfl, h2⟩ := hplane h e
    obtain ⟨q', hq', hqy, e'⟩ := hg.tube_of_rim hJK hΨ hj (heq.2 h2) (by rwa [hgr])
    obtain ⟨-, -, hang⟩ := hg.rim_of_tube hΨ hinj hj hv hq' hqy e'
    obtain ⟨-, q, hq, hqx, -⟩ := hx
    refine ⟨q'.1, ?_⟩
    show G (F y) = _
    rw [h', hangle b j hj y ⟨hb, hyr⟩ q hq (by rw [hqx]; exact e),
      ← hang q hq (hqx.trans hgr.symm), Prod.mk.eta, e']
  · show G (F y) = G (S b (φ b y))
    rw [hFS b y hy]
  · show G (S b _) = _
    rw [hSn, hGn]
  · show G (S b _) = _
    rw [hS, hG]
    refine congrArg _ ?_
    have hz : g b (groundPoint p) = 0 := hg.far _ hp b
    have hpush : fingerPush K p = 0 := Finset.sum_eq_zero fun k _ => by
      rcases le_or_gt ((3 / 80 : ℝ) ^ 2) ((p 0 - 16 * (k : ℕ)) ^ 2 + p 2 ^ 2) with hd | hd
      · exact capPush_of_disc hd
      have hr : √((p 0 - 16 * (k : ℕ)) ^ 2 + p 2 ^ 2) < 3 / 80 := (sqrt_lt' (by norm_num)).2 hd
      have ht : 0 < coneTop (p 0 - 16 * (k : ℕ)) (p 2) - 383 / 16 ∧
          coneTop (p 0 - 16 * (k : ℕ)) (p 2) - 383 / 16 ≤ 1 := by
        have := sqrt_nonneg ((p 0 - 16 * (k : ℕ)) ^ 2 + p 2 ^ 2)
        simp only [coneTop]
        rw [max_eq_right (by linarith)]
        constructor <;> linarith
      rw [capPush, if_neg (by linarith), max_eq_left (sub_nonpos.2 ((one_le_div ht.1).2
        (by linarith [ht.2]))), mul_zero]
    rw [Homeomorph.symm_apply_eq, hΨ, hpush]
    ext i
    fin_cases i <;> simp [verticalShear, groundPoint] at hz ⊢
    exact hz
  · rcases key b y hy with ⟨h, -⟩ | ⟨p, v, h, h', hgr, -, heq⟩
    · exact absurd (h.symm.trans e).symm (toSphereThree_ne_northPole _)
    obtain ⟨hp, hp2⟩ := hplane h e
    obtain ⟨hu, hu2⟩ := deepen_ribbonTube hΨ (hJK j hj) hq b
    obtain ⟨-, hbox⟩ := rimTime_mem (B := B) (j := j) hq
    have hy' := rimPoint_snd_le (B := B) (j := j) hq
    have hle := (blockCap_le_stripHeight_iff (hJK j hj) hbox hy').2
      ((mem_Icc_rimTime_iff q.2 q.1).1 hq.1)
    have hcap : blockCap K b (stripPoint B j (rimTime B j q, q.2)) ≤
        stripHeight B j (rimTime B j q, q.2) := by
      cases b
      · exact hle
      · rwa [hg.cap_eq j hj _ hbox hle]
    show G (F y) = _
    rw [h']
    refine congrArg _ (Ψ.symm_apply_eq.2 ?_)
    have hv : groundPoint v = rimPoint B j q := hgr.trans hp
    set u := Ψ (ribbonTube (B.arc j) (q.1, ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩))
    simp only [groundPoint, Prod.ext_iff] at hu hv
    ext i
    fin_cases i
    · exact hv.1.trans hu.1.symm
    · exact hv.2.trans hu.2.symm
    · show v 2 = u 2
      rw [heq.2 hp2, show groundPoint v = stripPoint B j (rimTime B j q, q.2) from hgr.trans hp,
        hg.strip j hj _ hbox hy' b, max_eq_left hcap, stripHeight_of_le B j hy', hu2]

end Canon.CraneYetter

end
