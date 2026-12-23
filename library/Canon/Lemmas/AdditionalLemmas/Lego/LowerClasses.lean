/-
Classes of paths below the holes of the model disc.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistPaths
import Canon.Lemmas.AdditionalLemmas.Lego.TreeRigidity

/-!
# Classes of paths below the holes

In the disc with `k` holes all paths below the real axis between two points have one class.  A node
of two neighbouring blocks of holes carries the seams and circles of the standard pair of pants to
such paths and to the circles of the blocks.

## Main definitions

* `AdditionalLemmas.Lego.lowerClass`: the class of the paths below the real axis between two points.
* `AdditionalLemmas.Lego.nodeIncl`: the standard pair of pants at a node, in the disc with holes.
* `AdditionalLemmas.Lego.blockTurn`: the class of the loop which turns clockwise around a block of holes.

## Main result

* `AdditionalLemmas.Lego.blockTurn_add`: the turn around two neighbouring blocks is the product of the
  turns around them.
-/

open scoped ComplexConjugate
open Metric Set BordismPresentation.GenusZero
open Path.Homotopic.Quotient (mk)
open StableMappingClass (mapClass)
open AdditionalLemmas.Lego.PantsPaths (closedPants left right outer leftOuter rightOuter leftLoop
  rightLoop outerLoop)

noncomputable section

namespace AdditionalLemmas.Lego

variable {k s m p q : ℕ}

/-! ### Points below the real axis -/

/-- Points of the lower half as points of the disc with holes. -/
def lowerIncl (k : ℕ) : C(lowerHalf k, modelDisc k) :=
  ⟨fun z => ⟨z, z.2.1⟩, by fun_prop⟩

/-- The class of the paths below the real axis between two points. -/
def lowerClass (hk : 2 ≤ k) (a b : lowerHalf k) :
    Path.Homotopic.Quotient (lowerIncl k a) (lowerIncl k b) :=
  have := contractibleSpace_lowerHalf hk
  mk ((PathConnectedSpace.somePath a b).map (lowerIncl k).continuous)

variable {hk : 2 ≤ k} {a b c a' b' : lowerHalf k}

/-- All these paths have one class. -/
theorem mk_eq_lowerClass (hk : 2 ≤ k) {γ : Path (lowerIncl k a) (lowerIncl k b)}
    (h : ∀ t, (γ t : ℂ).im ≤ 0) : mk γ = lowerClass hk a b :=
  have := contractibleSpace_lowerHalf hk
  Path.Homotopic.Quotient.eq.2 (homotopic_of_im_nonpos hk h
    fun t => (PathConnectedSpace.somePath a b t).2.2)

/-- Such paths one after the other. -/
theorem lowerClass_trans (a b c : lowerHalf k) :
    (lowerClass hk a b).trans (lowerClass hk b c) = lowerClass hk a c := by
  have := contractibleSpace_lowerHalf hk
  refine mk_eq_lowerClass hk (γ := ((PathConnectedSpace.somePath a b).map
    (lowerIncl k).continuous).trans ((PathConnectedSpace.somePath b c).map _)) fun t => ?_
  rw [← Path.map_trans]
  exact ((PathConnectedSpace.somePath a b).trans (PathConnectedSpace.somePath b c) t).2.2

/-- Such paths backwards. -/
theorem lowerClass_symm (a b : lowerHalf k) : (lowerClass hk a b).symm = lowerClass hk b a := by
  have := contractibleSpace_lowerHalf hk
  exact mk_eq_lowerClass hk (γ := ((PathConnectedSpace.somePath a b).map
    (lowerIncl k).continuous).symm) fun t => ((PathConnectedSpace.somePath a b) _).2.2

theorem lowerClass_trans_trans (a b c : lowerHalf k) {x : modelDisc k}
    (P : Path.Homotopic.Quotient (lowerIncl k c) x) :
    (lowerClass hk a b).trans ((lowerClass hk b c).trans P) = (lowerClass hk a c).trans P := by
  rw [← Path.Homotopic.Quotient.trans_assoc, lowerClass_trans]

/-- A map which carries some path below the real axis to such a path. -/
theorem mapClass_lowerClass {f : C(modelDisc k, modelDisc k)} {S : Set ℂ}
    (h : JoinedIn S (a : ℂ) b) (hS : S ⊆ lowerHalf k)
    (hf : ∀ z : modelDisc k, (z : ℂ) ∈ S → (f z : ℂ).im ≤ 0)
    (ha : f (lowerIncl k a) = lowerIncl k a') (hb : f (lowerIncl k b) = lowerIncl k b') :
    mapClass f ha hb (lowerClass hk a b) = lowerClass hk a' b' := by
  obtain ⟨γ, hγ⟩ := h
  let δ : Path (lowerIncl k a) (lowerIncl k b) :=
    ⟨⟨fun t => ⟨γ t, (hS (hγ t)).1⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  rw [← mk_eq_lowerClass hk (γ := δ) fun t => (hS (hγ t)).2]
  exact mk_eq_lowerClass hk (γ := (δ.map f.continuous).cast ha.symm hb.symm) fun t => hf _ (hγ t)

/-! ### Blocks of holes -/

/-- Points of the disc which lie lower than the holes. -/
theorem mem_lowerHalf_of_im_le {z : ℂ} (h : ‖z‖ ≤ nodeRadius k) (him : z.im ≤ -(1 / 2)) :
    z ∈ lowerHalf k := by
  refine ⟨mem_modelDisc.2 ⟨h, fun i hi => (Complex.abs_im_le_norm _).trans' ?_⟩, by linarith⟩
  rw [Complex.sub_im, show (holeCentre k i).im = 0 from Complex.ofReal_im _, sub_zero, abs_of_neg]
  all_goals linarith

theorem one_half_le_nodeRadius (hm : 1 ≤ m) : 1 / 2 ≤ nodeRadius m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [nodeRadius]
  have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  linarith

theorem lowPoint_im (k s m : ℕ) : (lowPoint k s m).im = -nodeRadius m := by
  simp [lowPoint, nodeCentre]

theorem norm_lowPoint_sub (hm : 1 ≤ m) : ‖lowPoint k s m - nodeCentre k s m‖ = nodeRadius m := by
  rw [lowPoint, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (nodeRadius_pos hm).le]

/-- The lower part of the disc of a block. -/
def lowerBlock (k s m : ℕ) : Set ℂ :=
  closedBall (nodeCentre k s m) (nodeRadius m) ∩ {z | z.im ≤ -(1 / 2)}

theorem lowerBlock_subset (hm : 1 ≤ m) (hs : s + m ≤ k) : lowerBlock k s m ⊆ lowerHalf k :=
  fun z hz => by
    refine mem_lowerHalf_of_im_le ?_ hz.2
    have h := closedBall_node_subset (k := k) (m := k) hm (Nat.zero_le s) (by omega) hz.1
    rwa [nodeCentre_self, mem_closedBall_zero_iff] at h

theorem lowPoint_mem_lowerBlock {s' m' : ℕ} (hm : 1 ≤ m) (hs : s' ≤ s) (h : s + m ≤ s' + m') :
    lowPoint k s m ∈ lowerBlock k s' m' :=
  ⟨closedBall_node_subset hm hs h (mem_closedBall_iff_norm.2 (norm_lowPoint_sub hm).le), by
    have := one_half_le_nodeRadius hm
    rw [mem_ofPred_eq, lowPoint_im]
    linarith⟩

theorem joinedIn_lowerBlock {x y : ℂ} (hx : x ∈ lowerBlock k s m) (hy : y ∈ lowerBlock k s m) :
    JoinedIn (lowerBlock k s m) x y :=
  (((convex_closedBall _ _).inter (convex_halfSpace_im_le _)).isPathConnected ⟨x, hx⟩).joinedIn
    _ hx _ hy

/-- The lower part of the disc with holes outside the disc of a block. -/
def lowerOutside (k s m : ℕ) : Set ℂ :=
  {z | z ∈ lowerHalf k ∧ nodeRadius m ≤ ‖z - nodeCentre k s m‖}

/-- The lowest point of the circle of a block. -/
def lowPt (hm : 1 ≤ m) (hs : s + m ≤ k) : lowerHalf k :=
  ⟨lowPoint k s m, lowerBlock_subset hm hs (lowPoint_mem_lowerBlock hm le_rfl le_rfl)⟩

theorem lowPoint_mem_lowerOutside (hm : 1 ≤ m) (hs : s + m ≤ k) :
    lowPoint k s m ∈ lowerOutside k s m :=
  ⟨lowerBlock_subset hm hs (lowPoint_mem_lowerBlock hm le_rfl le_rfl), (norm_lowPoint_sub hm).ge⟩

/-- Outside the disc of a block every point is joined to the lowest point of the outer circle. -/
theorem joinedIn_lowerOutside (hk : 2 ≤ k) (hm : 1 ≤ m) (hs : s + m ≤ k) {x : ℂ}
    (hx : x ∈ lowerOutside k s m) : JoinedIn (lowerOutside k s m) x (lowPoint k 0 k) := by
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  obtain ⟨h1, h2⟩ := hx
  have h0 := (mem_modelDisc.1 h1.1).1
  rw [← sq_le_sq₀ (norm_nonneg _) hR.le, Complex.sq_norm, Complex.normSq_apply] at h0
  have hb : nodeRadius m + ‖nodeCentre k s m‖ ≤ nodeRadius k := by
    have h := dist_nodeCentre_add_le (k := k) (m := k) hm (Nat.zero_le s) (by omega)
    rwa [nodeCentre_self, dist_zero_right] at h
  set b : ℝ → ℂ := fun u => ⟨u, -√(nodeRadius k ^ 2 - u ^ 2)⟩ with hb'
  have hbc : Continuous b := hmk.comp (f := fun u : ℝ => (u, _)) (by fun_prop)
  have hbm {u : ℝ} (hu : u ^ 2 ≤ nodeRadius k ^ 2) : b u ∈ lowerOutside k s m := by
    refine ⟨outerPoint_mem_lowerHalf hk hu, ?_⟩
    have hn : ‖b u‖ = nodeRadius k := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, Complex.sq_norm, Complex.normSq_mk, neg_mul_neg,
        Real.mul_self_sqrt (sub_nonneg.2 hu)]
      ring
    linarith [norm_sub_norm_le (b u) (nodeCentre k s m)]
  have hx2 : x.re ^ 2 ≤ nodeRadius k ^ 2 := by nlinarith [mul_self_nonneg x.im]
  have h3 : JoinedIn (lowerOutside k s m) x (b x.re) := by
    have h4 := Real.sq_sqrt (sub_nonneg.2 hx2)
    have h5 := Real.sqrt_nonneg (nodeRadius k ^ 2 - x.re ^ 2)
    set d := √(nodeRadius k ^ 2 - x.re ^ 2)
    have h6 : -d ≤ x.im := by
      have := h1.2
      nlinarith
    refine ⟨⟨⟨fun t => ⟨x.re, (1 - t) * x.im + t * -d⟩,
      hmk.comp (f := fun t : unitInterval => (_, _)) (by fun_prop)⟩, by simp, by simp [b, d]⟩,
      fun t => ?_⟩
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hx0 := h1.2
    have h7 : (1 - t) * x.im + t * -d ≤ x.im := by nlinarith
    have h8 : -d ≤ (1 - t) * x.im + t * -d := by nlinarith
    refine ⟨mk_mem_lowerHalf h1 h7 ?_ hR.le, h2.trans ?_⟩
    · nlinarith
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      have : (nodeCentre k s m).im = 0 := Complex.ofReal_im _
      simp only [Complex.sub_re, Complex.sub_im, this, sub_zero]
      show _ ≤ _ + ((1 - t) * x.im + t * -d) * ((1 - t) * x.im + t * -d)
      simp only [Path.coe_mk_mk]
      nlinarith
  refine h3.trans ⟨⟨⟨fun t => b ((1 - t) * x.re), by fun_prop⟩, by simp, ?_⟩, fun t => hbm ?_⟩
  · simp [b, lowPoint, nodeCentre_self, Real.sqrt_sq hR.le]
    apply Complex.ext <;> simp
  · have ht0 := t.2.1
    have ht1 := t.2.2
    rw [mul_pow]
    nlinarith [sq_nonneg x.re, mul_nonneg ht0 (sub_nonneg.2 ht1)]

/-! ### Circles of blocks -/

/-- The circle of a block lies in the disc with holes. -/
theorem sphere_subset_modelDisc (hm : 1 ≤ m) (hs : s + m ≤ k) :
    sphere (nodeCentre k s m) (nodeRadius m) ⊆ modelDisc k := fun z hz => by
  refine ⟨nodeCentre_self k ▸ closedBall_node_subset hm (Nat.zero_le _) (by omega)
    (sphere_subset_closedBall hz), fun h => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
  obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hza
  by_cases hi : s ≤ i ∧ i + 1 ≤ s + m
  · exact (mem_ball.1 (ball_node_subset le_rfl hi.1 hi.2 hza)).ne hz
  · exact disjoint_left.1 (disjoint_closedBall_node_or (k := k) hm le_rfl (by omega))
      (sphere_subset_closedBall hz) (ball_subset_closedBall hza)

/-- The points of the circle of a block. -/
theorem mem_sphere_block (k s : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    nodeCentre k s m - nodeRadius m * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈
      sphere (nodeCentre k s m) (nodeRadius m) := by
  rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (nodeRadius_pos hm).le, mul_one, mul_one]

/-- Once around a block of holes, counterclockwise from the lowest point of its circle. -/
def blockLoop (hm : 1 ≤ m) (hs : s + m ≤ k) :
    Path (lowerIncl k (lowPt hm hs)) (lowerIncl k (lowPt hm hs)) where
  toFun t := ⟨_, sphere_subset_modelDisc hm hs (mem_sphere_block k s hm t)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [lowerIncl, lowPt, lowPoint])
  target' := Subtype.ext (by simp [lowerIncl, lowPt, lowPoint])

/-! ### Nodes -/

/-- The closed node of two neighbouring blocks lies in the disc with holes. -/
theorem nodeMap_mem_modelDisc (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) {z : ℂ}
    (hz : z ∈ closedPants) : nodeMap k s p q z ∈ modelDisc k := by
  have hz' := (nodeMap_mem_nodeClosure (k := k) (s := s) hp hq).2 hz
  have h0 : _ ∈ closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
    nodeClosure_subset_closedBall (x := (s, p, q)) hz'
  refine ⟨nodeCentre_self k ▸ closedBall_node_subset (by omega) (Nat.zero_le s) (by omega) h0,
    fun h => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
  obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hza
  rcases hole_subset_child_or_disjoint (k := k) (x := (s, p, q)) hp hq i with
    ⟨-, h'⟩ | ⟨-, h'⟩ | h'
  · exact hz'.2 (Or.inl (h' hza))
  · exact hz'.2 (Or.inr (h' hza))
  · exact disjoint_left.1 h' h0 (ball_subset_closedBall hza)

/-- The standard pair of pants at a node. -/
def nodeIncl (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) : C(closedPants, modelDisc k) :=
  ⟨fun z => ⟨nodeMap k s p q z, nodeMap_mem_modelDisc hp hq hs z.2⟩, by fun_prop⟩

theorem nodeIncl_left (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    nodeIncl hp hq hs left = lowerIncl k (lowPt hp (by omega : s + p ≤ k)) :=
  Subtype.ext (nodeMap_leftPoint hp hq)

theorem nodeIncl_right (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    nodeIncl hp hq hs right = lowerIncl k (lowPt hq (by omega : s + p + q ≤ k)) :=
  Subtype.ext (nodeMap_rightPoint hp hq)

theorem nodeIncl_outer (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    nodeIncl hp hq hs outer = lowerIncl k (lowPt (by omega) hs) :=
  Subtype.ext (nodeMap_outerPoint hp hq)

/-- Node maps keep the lower half plane. -/
theorem nodeMap_im_nonpos (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : z.im ≤ 0) :
    (nodeMap k s p q z).im ≤ 0 := by
  have hμ := isNodeMap_base hp hq
  rw [nodeMap_apply, Complex.add_im, show (nodeCentre k s (p + q)).im = 0 from Complex.ofReal_im _,
    zero_add]
  rcases hz.lt_or_eq with h | h
  · have h := hμ.im_pos (conj z) (by simpa using h)
    rw [hμ.map_conj, Complex.conj_im] at h
    linarith
  · have h1 := hμ.map_conj z
    rw [Complex.conj_eq_iff_im.2 h] at h1
    exact (Complex.conj_eq_iff_im.1 h1.symm).le

/-- The seam of the left hole in a node. -/
theorem mapClass_nodeIncl_leftOuter (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k)
    {a b : lowerHalf k} (ha : nodeIncl hp hq hs left = lowerIncl k a)
    (hb : nodeIncl hp hq hs outer = lowerIncl k b) :
    mapClass (nodeIncl hp hq hs) ha hb (mk leftOuter) = lowerClass hk a b :=
  mk_eq_lowerClass hk (γ := (leftOuter.map (nodeIncl hp hq hs).continuous).cast ha.symm hb.symm)
    fun t => nodeMap_im_nonpos hp hq (by
      rw [(PantsPaths.leftOuter_re_im t).2]
      linarith [t.2.1])

/-- The seam of the right hole in a node. -/
theorem mapClass_nodeIncl_rightOuter (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k)
    {a b : lowerHalf k} (ha : nodeIncl hp hq hs right = lowerIncl k a)
    (hb : nodeIncl hp hq hs outer = lowerIncl k b) :
    mapClass (nodeIncl hp hq hs) ha hb (mk rightOuter) = lowerClass hk a b :=
  mk_eq_lowerClass hk (γ := (rightOuter.map (nodeIncl hp hq hs).continuous).cast ha.symm hb.symm)
    fun t => nodeMap_im_nonpos hp hq (by
      rw [(PantsPaths.rightOuter_re_im t).2]
      linarith [t.2.1])

/-- The left circle of a node. -/
theorem mapClass_nodeIncl_leftLoop (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    mapClass (nodeIncl hp hq hs) (nodeIncl_left hp hq hs) (nodeIncl_left hp hq hs) (mk leftLoop) =
      mk (blockLoop hp (by omega)) := by
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  show nodeMap k s p q (leftLoop t) = nodeCentre k s p - nodeRadius p * Complex.I * _
  rw [leftLoop, PantsPaths.arc_apply, nodeMap_of_left hp hq, PantsPaths.coe_left]
  · push_cast
    ring
  · rw [neg_add_cancel_comm, norm_mul, Complex.norm_exp_ofReal_mul_I, PantsPaths.norm_left, mul_one]

/-- The right circle of a node. -/
theorem mapClass_nodeIncl_rightLoop (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    mapClass (nodeIncl hp hq hs) (nodeIncl_right hp hq hs) (nodeIncl_right hp hq hs)
      (mk rightLoop) = mk (blockLoop hq (by omega)) := by
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  show nodeMap k s p q (rightLoop t) = nodeCentre k (s + p) q - nodeRadius q * Complex.I * _
  rw [rightLoop, PantsPaths.arc_apply, nodeMap_of_right hp hq, PantsPaths.coe_right]
  · push_cast
    ring
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, PantsPaths.norm_right,
      mul_one]

/-- The outer circle of a node. -/
theorem mapClass_nodeIncl_outerLoop (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    mapClass (nodeIncl hp hq hs) (nodeIncl_outer hp hq hs) (nodeIncl_outer hp hq hs)
      (mk outerLoop) = mk (blockLoop (by omega) hs) := by
  refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
  show nodeMap k s p q (outerLoop t) =
    nodeCentre k s (p + q) - nodeRadius (p + q) * Complex.I * _
  rw [outerLoop, PantsPaths.arc_apply, nodeMap_of_outer hp hq, PantsPaths.coe_outer]
  · push_cast
    ring
  · rw [zero_add, sub_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, PantsPaths.norm_outer, mul_one]

/-! ### Turns around blocks -/

/-- The lowest point of the outer circle. -/
def outerPt (hk : 2 ≤ k) : lowerHalf k :=
  lowPt (one_le_two.trans hk) (Nat.zero_add k).le

/-- The class of the loop which goes below the holes to a block, once around it clockwise, and
back. -/
def blockTurn (hk : 2 ≤ k) (hm : 1 ≤ m) (hs : s + m ≤ k) :
    Path.Homotopic.Quotient (lowerIncl k (outerPt hk)) (lowerIncl k (outerPt hk)) :=
  (lowerClass hk (outerPt hk) (lowPt hm hs)).trans
    ((mk (blockLoop hm hs)).symm.trans (lowerClass hk (lowPt hm hs) (outerPt hk)))

/-- **The turn around two neighbouring blocks** is the product of the turns around them. -/
theorem blockTurn_add (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : s + (p + q) ≤ k) :
    blockTurn hk (by omega) hs = (blockTurn hk hp (by omega : s + p ≤ k)).trans
      (blockTurn hk hq (by omega : s + p + q ≤ k)) := by
  have h := congrArg (mapClass (nodeIncl hp hq hs) (nodeIncl_outer hp hq hs)
    (nodeIncl_outer hp hq hs)) PantsPaths.mk_outerLoop
  have hl := nodeIncl_left hp hq hs
  have hr := nodeIncl_right hp hq hs
  have ho := nodeIncl_outer hp hq hs
  rw [mapClass_nodeIncl_outerLoop, StableMappingClass.mapClass_trans _ ho hr ho,
    StableMappingClass.mapClass_trans _ hr hr ho, StableMappingClass.mapClass_trans _ hr ho ho,
    StableMappingClass.mapClass_trans _ ho hl ho, StableMappingClass.mapClass_trans _ hl hl ho,
    StableMappingClass.mapClass_symm, StableMappingClass.mapClass_symm,
    mapClass_nodeIncl_leftOuter hk, mapClass_nodeIncl_rightOuter hk, mapClass_nodeIncl_leftLoop,
    mapClass_nodeIncl_rightLoop, lowerClass_symm, lowerClass_symm] at h
  simp only [blockTurn, h]
  simp only [Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.trans_assoc,
    lowerClass_symm, lowerClass_trans, lowerClass_trans_trans]

end AdditionalLemmas.Lego
