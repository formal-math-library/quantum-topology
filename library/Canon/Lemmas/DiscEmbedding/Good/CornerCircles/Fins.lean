/-
The filled corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Drag
import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Lemmas.Manifold.ImplantOn

/-!
# The filled corners

The filled corner of a pair is the disc in the box of its double point swept by the rays from the
centre to the corner; with the discs it holds the circle of the corner, and it adds nothing to
their homotopy type.  Pushing away from the centre moves every compact set off it, so discs with
filled corners are negligible and leave a connected set as soon as the discs alone do.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.loop_line_mem`: the circles lie on discs and fins.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_push`: the pushes.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isPathConnected_diff_fins`: what is left is connected.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isNegligible_fins`: the filled corners are negligible
  off the discs.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

section Push

variable {X : Type*} [TopologicalSpace X] {Y F : Set X}

/-- A set off which every compact set can be pushed, keeping its complement, is negligible. -/
theorem isNegligible_of_push
    (hpush : ∀ K : Set ↥Y, IsCompact K → ∃ E : C(I × ↥Y, ↥Y), (∀ y, E (0, y) = y) ∧
      (∀ u (y : ↥Y), (y : X) ∉ F → (E (u, y) : X) ∉ F) ∧ ∀ y ∈ K, (E (1, y) : X) ∉ F) :
    IsNegligible Y F := fun γ hγ => by
  obtain ⟨y₀, ⟨H⟩⟩ := hγ
  obtain ⟨E, hE0, hEF, hEK⟩ := hpush (range H) (isCompact_range H.continuous)
  let ι' := ContinuousMap.inclusion (sdiff_subset : Y \ F ⊆ Y)
  have hy₀ : (E (1, y₀) : X) ∉ F := hEK _ ⟨(1, 1), H.apply_one 1⟩
  let G₁ : C(I × Circle, ↥(Y \ F)) :=
    ⟨fun q => ⟨E (q.1, ι' (γ q.2)), (E (q.1, ι' (γ q.2))).2, hEF _ _ (γ q.2).2.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let G₂ : C(I × Circle, ↥(Y \ F)) :=
    ⟨fun q => ⟨E (1, H q), (E (1, H q)).2, hEK _ ⟨q, rfl⟩⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let γ' : C(Circle, ↥(Y \ F)) := G₁.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have h1 : γ.Homotopic γ' := ⟨{
    toContinuousMap := G₁
    map_zero_left := fun x => by
      refine Subtype.ext ?_
      show (E (0, ι' (γ x)) : X) = _
      rw [hE0]
      rfl
    map_one_left := fun x => rfl }⟩
  refine ⟨⟨E (1, y₀), (E (1, y₀)).2, hy₀⟩, h1.trans ⟨{
    toContinuousMap := G₂
    map_zero_left := fun x => by
      refine Subtype.ext ?_
      show (E (1, H (0, x)) : X) = (E (1, ι' (γ x)) : X)
      rw [H.apply_zero]
      rfl
    map_one_left := fun x => by
      refine Subtype.ext ?_
      show (E (1, H (1, x)) : X) = (E (1, y₀) : X)
      rw [H.apply_one]
      rfl }⟩⟩

/-- A set off which every compact set can be pushed, keeping its complement, leaves a path
connected set path connected. -/
theorem isPathConnected_diff_of_push (hY : IsPathConnected Y)
    (hpush : ∀ K : Set ↥Y, IsCompact K → ∃ E : C(I × ↥Y, ↥Y), (∀ y, E (0, y) = y) ∧
      (∀ u (y : ↥Y), (y : X) ∉ F → (E (u, y) : X) ∉ F) ∧ ∀ y ∈ K, (E (1, y) : X) ∉ F) :
    IsPathConnected (Y \ F) := by
  obtain ⟨x, hx⟩ := hY.nonempty
  obtain ⟨E, -, -, hK⟩ := hpush {⟨x, hx⟩} isCompact_singleton
  refine isPathConnected_iff.2 ⟨⟨_, (E (1, ⟨x, hx⟩)).2, hK _ rfl⟩, fun a ha b hb => ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hY
  obtain ⟨p⟩ := PathConnectedSpace.joined (⟨a, ha.1⟩ : ↥Y) ⟨b, hb.1⟩
  obtain ⟨E, hE0, hEF, hEK⟩ := hpush (range p) (isCompact_range p.continuous)
  have hmove : ∀ y : ↥Y, (y : X) ∉ F → JoinedIn (Y \ F) (y : X) (E (1, y) : X) := fun y hy =>
    ⟨{ toFun := fun u => (E (u, y) : X)
       continuous_toFun := by fun_prop
       source' := by rw [hE0]
       target' := rfl }, fun u => ⟨(E (u, y)).2, hEF u y hy⟩⟩
  refine (hmove ⟨a, ha.1⟩ ha.2).trans (JoinedIn.trans ?_ (hmove ⟨b, hb.1⟩ hb.2).symm)
  exact ⟨(p.map (E.continuous.comp (continuous_const.prodMk continuous_id))).map
    continuous_subtype_val, fun u => ⟨(E (1, p u)).2, hEK _ (mem_range_self u)⟩⟩

end Push

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace PlumbedDiscs

variable {C : PlumbedDiscs J M ι}

/-- A thickened disc maps open sets to open sets. -/
theorem isOpen_image_toFun [IsManifold J ∞ M] {i : ι} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hsub : S ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) C.radius) : IsOpen (C.toFun i '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, hpe, -, he⟩ := exists_openPartialHomeomorph (isOpen_ball.prod isOpen_ball)
    (C.contMDiffOn i) (hsub hp) (C.bijective_mfderiv i p (hsub hp)) (C.mem_interior i p (hsub hp))
  refine mem_of_superset ((e.isOpen_image_of_subset_source (e.open_source.inter hS)
    inter_subset_left).mem_nhds ⟨p, ⟨hpe, hp⟩, he hpe⟩) ?_
  rintro _ ⟨x, ⟨hxe, hx⟩, rfl⟩
  exact ⟨x, hx, (he hxe).symm⟩

theorem mem_support_of_fst {pq : (ι × ℂ) × (ι × ℂ)} {a : ℂ} (h : pq ∈ C.pairs)
    (ha : ‖a‖ < C.radius) : C.toFun pq.1.1 ((pq.1.2, 0) + (a, 0)) ∈ C.support := by
  rw [Prod.mk_add_mk, add_zero]
  exact mem_iUnion.2 ⟨pq.1.1, pq.1.2 + a, add_mem_closedBall_fst h ha, rfl⟩

theorem mem_support_of_snd {pq : (ι × ℂ) × (ι × ℂ)} {b : ℂ} (h : pq ∈ C.pairs)
    (hb : ‖b‖ < C.radius) : C.toFun pq.1.1 ((pq.1.2, 0) + (0, b)) ∈ C.support := by
  rw [toFun_box_eq_snd h (by simpa using C.radius_pos) hb, sheetFlip_zero]
  exact mem_iUnion.2 ⟨pq.2.1, _, add_mem_closedBall_snd h (by rwa [norm_sheetFlip]), rfl⟩

namespace CornerPlan

variable (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)} {W : Set M}

/-- The boxes of the corners lie in `W`. -/
def BoxesIn (W : Set M) : Prop :=
  ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ < 8 * P.scale → ‖b‖ < 8 * P.scale →
    C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W

/-- The corner in the coordinates of its box. -/
def cornerPlace (τ : ℝ) : ℂ × ℂ :=
  (((P.scale * cornerFoot τ : ℝ) : ℂ), ((-(P.scale * cornerFoot (1 - τ)) : ℝ) : ℂ))

/-- The filled corner of a pair. -/
def fin (pq : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun u : ℝ × ℝ => C.toFun pq.1.1 ((pq.1.2, 0) + u.1 • P.cornerPlace u.2)) ''
    (Icc 0 1 ×ˢ Icc 0 1)

/-- All filled corners. -/
def fins : Set M := ⋃ pq ∈ C.pairs, P.fin pq

theorem cornerFoot_le_self {τ : ℝ} (h : 0 ≤ τ) : cornerFoot τ ≤ τ :=
  mul_le_of_le_one_right h (Real.smoothTransition.le_one _)

/-- A place of a filled corner is real, small and under the chord of the corner. -/
theorem smul_cornerPlace_bounds {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖s • P.cornerPlace τ‖ ≤ P.scale ∧ (s • P.cornerPlace τ).1.im = 0 ∧
      (s • P.cornerPlace τ).2.im = 0 ∧
      (s • P.cornerPlace τ).1.re - (s • P.cornerPlace τ).2.re ≤ P.scale := by
  have ht := P.scale_pos.1
  have h1 := cornerFoot_nonneg τ
  have h2 := cornerFoot_nonneg (1 - τ)
  have h3 := cornerFoot_le_self hτ.1
  have h4 := cornerFoot_le_self (sub_nonneg.2 hτ.2)
  refine ⟨?_, by simp [cornerPlace], by simp [cornerPlace], ?_⟩
  · refine max_le ?_ ?_ <;>
      simp only [cornerPlace, Prod.smul_mk, norm_smul, norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_nonneg hs.1, abs_of_pos ht, abs_of_nonneg h1, abs_of_nonneg h2] <;>
      exact (mul_le_of_le_one_left (by positivity) hs.2).trans
        (mul_le_of_le_one_right ht.le (by linarith [hτ.1, hτ.2]))
  · simp [cornerPlace]
    calc s * (P.scale * cornerFoot τ) + s * (P.scale * cornerFoot (1 - τ))
        = s * (P.scale * (cornerFoot τ + cornerFoot (1 - τ))) := by ring
      _ ≤ 1 * (P.scale * 1) := by gcongr <;> linarith [hs.2]
      _ = P.scale := by ring

theorem box_subset_domain (h : pq ∈ C.pairs) {p : ℂ × ℂ} (hp : ‖p‖ < 8 * P.scale) :
    (pq.1.2, (0 : ℂ)) + p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) C.radius := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hp
  exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h (a := p.1)
    (h1.trans_le htr))).trans_lt one_lt_two), mem_ball_zero_iff.2 (by simpa using h2.trans_le htr)⟩

/-- A filled corner lies where the boxes lie. -/
theorem BoxesIn.fin_subset {Q : C.CornerPlan} (hbox : Q.BoxesIn W) (h : pq ∈ C.pairs) :
    Q.fin pq ⊆ W := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 ((Q.smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt
    (by linarith [Q.scale_pos.1] : Q.scale < 8 * Q.scale))
  exact hbox pq h _ _ h1 h2

theorem injOn_smallBox (h : pq ∈ C.pairs) :
    InjOn (fun p : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + p)) (ball 0 (8 * P.scale)) :=
  fun x hx y hy he => by
    obtain ⟨-, htr, -⟩ := P.scale_pos
    rw [mem_ball_zero_iff] at hx hy
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hx
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hy
    have hmem : ∀ z : ℂ × ℂ, ‖z.1‖ < C.radius → ‖z.2‖ < C.radius →
        (pq.1.2, (0 : ℂ)) + z ∈ ball pq.1.2 C.radius ×ˢ ball 0 C.radius := fun z hz hz' =>
      ⟨by simpa [dist_eq_norm] using hz, by simpa using hz'⟩
    exact add_left_cancel (injOn_box h (hmem x (h1.trans_le htr) (h2.trans_le htr))
      (hmem y (h3.trans_le htr) (h4.trans_le htr)) he)

/-- A point of a box on a filled corner is one of its own. -/
theorem exists_eq_smul_of_mem_fin (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {p : ℂ × ℂ}
    (hp : ‖p‖ < 8 * P.scale) (hm : C.toFun pq.1.1 ((pq.1.2, 0) + p) ∈ P.fin pq') :
    pq = pq' ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1, p = s • P.cornerPlace τ := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  obtain ⟨⟨s, τ⟩, ⟨hs, hτ⟩, he⟩ := hm
  have hq := (P.smul_cornerPlace_bounds hs hτ).1
  obtain rfl : pq = pq' := by
    by_contra hne
    obtain ⟨h1, h2⟩ := max_le_iff.1 hq
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hp
    refine box_ne_box h' h (Ne.symm hne) (a := (s • P.cornerPlace τ).1)
      (b := (s • P.cornerPlace τ).2) (a' := p.1) (b' := p.2) (by linarith) (by linarith)
      (by linarith) (by linarith) ?_
    simpa [Prod.add_def] using he
  exact ⟨rfl, s, hs, τ, hτ, (P.injOn_smallBox h (mem_ball_zero_iff.2 (hq.trans_lt (by linarith)))
    (mem_ball_zero_iff.2 hp) he).symm⟩

/-- A point of a box on a filled corner is real, small and under the chord of the corner. -/
theorem bounds_of_mem_fins (h : pq ∈ C.pairs) {p : ℂ × ℂ} (hp : ‖p‖ < 8 * P.scale)
    (hm : C.toFun pq.1.1 ((pq.1.2, 0) + p) ∈ P.fins) :
    ‖p‖ ≤ P.scale ∧ p.1.im = 0 ∧ p.2.im = 0 ∧ p.1.re - p.2.re ≤ P.scale := by
  obtain ⟨pq', h', hm⟩ := mem_iUnion₂.1 hm
  obtain ⟨-, s, hs, τ, hτ, rfl⟩ := P.exists_eq_smul_of_mem_fin h h' hp hm
  exact P.smul_cornerPlace_bounds hs hτ

/-- Points of a box away from the centre and off the sheets are off the discs and the filled
corners. -/
theorem box_notMem (h : pq ∈ C.pairs) {a b : ℂ} (ha : P.scale < ‖a‖) (ha' : ‖a‖ < 8 * P.scale)
    (hb : ‖b‖ < 8 * P.scale) (hb0 : b ≠ 0) :
    C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∉ C.support ∪ P.fins := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  refine fun hm => hm.elim (fun hs => ?_) fun hf => ?_
  · rw [Prod.mk_add_mk, zero_add] at hs
    exact box_notMem_support h (by linarith) (by linarith)
      (norm_pos_iff.1 (ht.trans ha)) hb0 hs
  · exact ha.not_ge ((le_max_left _ _).trans
      (P.bounds_of_mem_fins h (max_lt ha' hb : ‖(a, b)‖ < 8 * P.scale) hf).1)

/-- The circle of a corner lies on the open discs and the filled corners. -/
theorem loop_line_mem_open (h : pq ∈ C.pairs) (x : ℝ) :
    P.loop pq ((x : ℂ), 0) ∈ (⋃ i, (fun y => C.toFun i (y, 0)) '' ball 0 1) ∪ P.fins := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  obtain ⟨hp, hq⟩ := C.norm_pairs pq h
  have h0 : ‖(0 : ℂ)‖ < C.radius := by simpa using C.radius_pos
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · left
    rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have hσ := P.stripPos_mem hx
    exact mem_iUnion.2 ⟨pq.1.1, _, mem_ball_zero_iff.2
      (P.norm_lt pq h _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩), rfl⟩
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩]
    set τ := 4 * (x - n) - 2 with hτ
    obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := τ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases le_or_gt τ 0 with h0' | h0'
    · left
      rw [cornerFoot_of_nonpos h0', mul_zero, ofReal_zero,
        toFun_box_eq_snd h h0 (hb.trans_le htr), sheetFlip_zero]
      refine mem_iUnion.2 ⟨pq.2.1, _, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), rfl⟩
      rw [norm_sheetFlip]
      linarith [hb.trans_le htr]
    rcases le_or_gt 1 τ with h1 | h1
    · left
      rw [cornerFoot_of_nonpos (by linarith : 1 - τ ≤ 0), mul_zero, neg_zero,
        ofReal_zero, Prod.mk_add_mk, add_zero]
      exact mem_iUnion.2 ⟨pq.1.1, _, mem_ball_zero_iff.2
        ((norm_add_le _ _).trans_lt (by linarith [ha.trans_le htr])), rfl⟩
    exact Or.inr (mem_iUnion₂.2 ⟨pq, h, (1, τ), ⟨⟨zero_le_one, le_rfl⟩, h0'.le, h1.le⟩,
      by simp [cornerPlace]⟩)

/-- **The circle of a corner lies on the discs and the filled corners.** -/
theorem loop_line_mem (h : pq ∈ C.pairs) (x : ℝ) :
    P.loop pq ((x : ℂ), 0) ∈ C.support ∪ P.fins :=
  union_subset_union_left _ (iUnion_mono fun _ => image_mono ball_subset_closedBall)
    (P.loop_line_mem_open h x)

theorem isCompact_fin (h : pq ∈ C.pairs) : IsCompact (P.fin pq) := by
  refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((C.contMDiffOn pq.1.1).continuousOn.comp ?_ fun u hu => P.box_subset_domain h
      ((P.smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt (by linarith [P.scale_pos.1])))
  have := contDiff_cornerFoot.continuous
  unfold cornerPlace
  fun_prop

theorem isClosed_support_union_fins [T2Space M] [Finite ι] :
    IsClosed (C.support ∪ P.fins) :=
  C.isClosed_support.union
    (C.pairs.finite_toSet.isCompact_biUnion fun _ h => P.isCompact_fin h).isClosed

variable [T2Space M] [IsManifold J ∞ M]

/-- **The pushes.** In an open set holding a filled corner, every compact set off the discs is
pushed off the corner along its rays by a homotopy keeping the complement of the corner. -/
theorem exists_push (h : pq ∈ C.pairs) (hW : IsOpen W) (hfin : P.fin pq ⊆ W) {Z : Set M}
    (hZ : C.support ⊆ Z)
    (hZbox : ∀ p : ℂ × ℂ, ‖p‖ < 8 * P.scale → C.toFun pq.1.1 ((pq.1.2, 0) + p) ∈ Z →
      C.toFun pq.1.1 ((pq.1.2, 0) + p) ∈ C.support) (K : Set ↥(W \ Z)) (hK : IsCompact K) :
    ∃ E : C(I × ↥(W \ Z), ↥(W \ Z)), (∀ y, E (0, y) = y) ∧
      (∀ u (y : ↥(W \ Z)), (y : M) ∉ P.fin pq → (E (u, y) : M) ∉ P.fin pq) ∧
      ∀ y ∈ K, (E (1, y) : M) ∉ P.fin pq := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  set q : ℂ × ℂ → M := fun p => C.toFun pq.1.1 ((pq.1.2, 0) + p) with hq
  set B : Set (ℂ × ℂ) := ball 0 (8 * P.scale)
  have hinj : InjOn q B := P.injOn_smallBox h
  have hqc : ContinuousOn q B := (C.contMDiffOn pq.1.1).continuousOn.comp
    (continuous_const.add continuous_id).continuousOn
    fun p hp => P.box_subset_domain h (mem_ball_zero_iff.1 hp)
  have hopen : ∀ S ⊆ B, IsOpen S → IsOpen (q '' S) := fun S hS hSo => by
    rw [show q '' S = C.toFun pq.1.1 '' ((fun p => (pq.1.2, (0 : ℂ)) + p) '' S) from
      (image_image _ _ _).symm]
    refine isOpen_image_toFun ((Homeomorph.addLeft _).isOpenMap _ hSo) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact P.box_subset_domain h (mem_ball_zero_iff.1 (hS hp))
  have hemb : Topology.IsOpenEmbedding fun p : ↥B => q p :=
    .of_continuous_injective_isOpenMap hqc.domRestrict hinj.injective fun S hS => by
      rw [show (fun p : ↥B => q p) '' S = q '' (Subtype.val '' S) from (image_image _ _ _).symm]
      exact hopen _ (Subtype.coe_image_subset _ _) (isOpen_ball.isOpenMap_subtype_val _ hS)
  -- the corner in the box, and a compact neighbourhood of it over `W`
  set F : Set (ℂ × ℂ) :=
    (fun u : ℝ × ℝ => u.1 • P.cornerPlace u.2) '' (Icc 0 1 ×ˢ Icc 0 1) with hF
  have hfc : P.fin pq = q '' F := by rw [hF, image_image]; rfl
  have hFle : ∀ p ∈ F, ‖p‖ ≤ P.scale := by
    rintro _ ⟨u, hu, rfl⟩
    exact (P.smul_cornerPlace_bounds hu.1 hu.2).1
  have hFB : F ⊆ B := fun p hp => mem_ball_zero_iff.2 ((hFle p hp).trans_lt (by linarith))
  have hFc : IsCompact F := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have := contDiff_cornerFoot.continuous
    unfold cornerPlace
    fun_prop
  have hstar : ∀ c : ℝ, 1 ≤ c → ∀ p, c • p ∈ F → p ∈ F := by
    rintro c hc p ⟨⟨s, τ⟩, ⟨hs, hτ⟩, he⟩
    refine ⟨(s / c, τ), ⟨⟨div_nonneg hs.1 (by linarith), (div_le_one (by linarith)).2
      (hs.2.trans hc)⟩, hτ⟩, ?_⟩
    change s • P.cornerPlace τ = c • p at he
    show (s / c) • P.cornerPlace τ = p
    rw [div_eq_inv_mul, mul_smul, he, inv_smul_smul₀ (by linarith)]
  obtain ⟨d, hd, hdV⟩ := hFc.exists_cthickening_subset_open (hqc.isOpen_inter_preimage isOpen_ball hW)
    fun p hp => ⟨hFB hp, hfin (hfc ▸ mem_image_of_mem q hp)⟩
  set N := cthickening d F
  have hNB : N ⊆ B := fun p hp => (hdV hp).1
  have hN : ∀ p, p ∈ N ↔ infDist p F ≤ d := fun p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · simp only [N, hFc.cthickening_eq_biUnion_closedBall hd.le, mem_iUnion₂] at hp
      obtain ⟨y, hy, hpy⟩ := hp
      exact (infDist_le_dist_of_mem hy).trans hpy
    · obtain ⟨y, hy, hpy⟩ := hFc.exists_infDist_eq_dist
        ⟨_, (0, 0), ⟨by simp, by simp⟩, rfl⟩ p
      exact mem_cthickening_of_dist_le p y d F hy (hpy ▸ hp)
  -- one push along the rays
  set φ : ℂ × ℂ → ℝ := fun p => max 0 (1 - infDist p F / d)
  set ε := d / (8 * P.scale) with hεd
  have hε : 0 < ε := by positivity
  set g : I → ℂ × ℂ → ℂ × ℂ := fun u p => (1 + (u : ℝ) * ε * φ p) • p
  have hg1 : ∀ (u : I) p, 1 ≤ 1 + (u : ℝ) * ε * φ p := fun u p =>
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg u.2.1 hε.le) (le_max_left _ _))
  have hfix : ∀ u, ∀ p ∉ N, g u p = p := fun u p hp => by
    have : φ p = 0 := max_eq_left <| sub_nonpos.2 <|
      (one_le_div hd).2 (not_le.1 (mt (hN p).2 hp)).le
    simp [g, this]
  have hmaps : ∀ u, MapsTo (g u) N N := fun u p hp => by
    have hd' := (hN p).1 hp
    have hφ : d * φ p = d - infDist p F := by
      show d * max 0 (1 - infDist p F / d) = _
      rw [max_eq_right (sub_nonneg.2 ((div_le_one hd).2 hd')), mul_sub, mul_one,
        mul_div_cancel₀ _ hd.ne']
    have hdist : dist (g u p) p ≤ d * φ p := by
      have hp8 : ‖p‖ ≤ 8 * P.scale := (mem_ball_zero_iff.1 (hNB hp)).le
      have hφ0 : 0 ≤ φ p := le_max_left _ _
      rw [dist_eq_norm, show g u p - p = ((u : ℝ) * ε * φ p) • p by
        simp [g, add_smul], norm_smul, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg u.2.1 hε.le) hφ0)]
      calc (u : ℝ) * ε * φ p * ‖p‖ ≤ 1 * ε * φ p * (8 * P.scale) := by
            gcongr
            exact u.2.2
        _ = d * φ p := by rw [hεd]; field_simp
    exact (hN _).2 (infDist_le_infDist_add_dist.trans (by linarith))
  -- the centre is off the compact set
  have hKc : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hcen : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), q p ∉ Subtype.val '' K := by
    refine (hqc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).preimage_mem_nhds
      (hKc.isOpen_compl.mem_nhds ?_)
    rintro ⟨y, -, hy⟩
    refine y.2.2 (hZ ?_)
    rw [hy, hq]
    exact mem_support_of_fst (a := 0) h (by simpa using C.radius_pos)
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff_ball.1 hcen
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (P.scale / δ) (lt_add_of_pos_right 1 hε)
  -- enough pushes
  set f : I → ℂ × ℂ → ℂ × ℂ := fun u => (g u)^[n]
  have hfN : ∀ u, ∀ p ∉ N, f u p = p := fun u p hp => iterate_fixed (hfix u p hp) n
  have hscal : ∀ u (k : ℕ) p, ∃ c : ℝ, 1 ≤ c ∧ (g u)^[k] p = c • p := fun u k => by
    induction k with
    | zero => exact fun p => ⟨1, le_rfl, (one_smul ℝ p).symm⟩
    | succ k ih =>
      intro p
      obtain ⟨c, hc, he⟩ := ih (g u p)
      exact ⟨c * (1 + (u : ℝ) * ε * φ p), one_le_mul_of_one_le_of_one_le hc (hg1 u p),
        by rw [iterate_succ_apply, he, mul_smul]⟩
  have hfB : ∀ u, ∀ p ∈ B, f u p ∈ B := fun u p hp => by
    by_cases hpN : p ∈ N
    · exact hNB ((hmaps u).iterate n hpN)
    · rwa [hfN u p hpN]
  have hgrow : ∀ (k : ℕ) p, (g 1)^[k] p ∈ F → p ∈ F ∧ (g 1)^[k] p = (1 + ε) ^ k • p := fun k => by
    induction k with
    | zero => exact fun p hp => ⟨hp, by simp⟩
    | succ k ih =>
      intro p hp
      rw [iterate_succ_apply] at hp ⊢
      obtain ⟨h1, h2⟩ := ih _ hp
      have hpF : p ∈ F := hstar _ (hg1 1 p) p h1
      refine ⟨hpF, h2.trans ?_⟩
      rw [show g 1 p = (1 + ε) • p by simp [g, φ, infDist_zero_of_mem hpF], smul_smul, pow_succ]
  have hgc : ∀ k : ℕ, Continuous fun z : I × (ℂ × ℂ) => (g z.1)^[k] z.2 := fun k => by
    induction k with
    | zero => exact continuous_snd
    | succ k ih =>
      simp only [iterate_succ_apply]
      refine ih.comp (g := fun z => (g z.1)^[k] z.2)
        (f := fun z : I × (ℂ × ℂ) => (z.1, g z.1 z.2))
        (continuous_fst.prodMk ?_)
      simp only [g, φ]
      exact (continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul
        continuous_const).mul (continuous_const.max (continuous_const.sub
          (((continuous_infDist_pt F).comp continuous_snd).div_const d))))).smul continuous_snd
  set G : I × M → M := fun z => Manifold.implantOn q B (f z.1) z.2
  have hGin : ∀ u, ∀ p ∈ B, G (u, q p) = q (f u p) := fun u p hp =>
    Manifold.implantOn_apply hinj _ hp
  have hG : Continuous G := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z.2 ∈ q '' B
    · obtain ⟨p, hp, hpz⟩ := hz
      have e : z = (Prod.map id fun p : ↥B => q p) (z.1, ⟨p, hp⟩) := Prod.ext rfl hpz.symm
      rw [e, ← (Topology.IsOpenEmbedding.id.prodMap hemb).continuousAt_iff]
      refine Continuous.continuousAt ?_
      rw [show G ∘ (Prod.map id fun p : ↥B => q p) = fun w : I × ↥B => q (f w.1 w.2) from
        funext fun w => hGin w.1 w.2 w.2.2]
      exact hqc.comp_continuous ((hgc n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        fun w => hfB _ _ w.2.2
    · have hc : IsClosed (q '' N) :=
        (hFc.cthickening.image_of_continuousOn (hqc.mono hNB)).isClosed
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hc.isOpen_compl.mem_nhds fun hm => hz (image_mono hNB hm))] with w hw
      exact (Manifold.implantOn_of_notMem_image hinj (hfN w.1) hw).symm
  have hGWZ : ∀ z : I × ↥(W \ Z), G (z.1, z.2) ∈ W \ Z := fun z => by
    by_cases hz : (z.2 : M) ∈ q '' B
    · obtain ⟨p, hp, hpz⟩ := hz
      rw [← hpz, hGin _ _ hp]
      obtain ⟨hpW, hpZ⟩ : q p ∈ W \ Z := hpz ▸ z.2.2
      refine ⟨?_, fun hm => ?_⟩
      · by_cases hpN : p ∈ N
        · exact (hdV ((hmaps _).iterate n hpN)).2
        · rwa [hfN _ p hpN]
      · obtain ⟨c, hc, hfc'⟩ := hscal z.1 n p
        obtain ⟨h1, h2⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 hp)
        obtain ⟨h3, h4⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 (hfB z.1 p hp))
        have hs := hZbox _ (mem_ball_zero_iff.1 (hfB z.1 p hp)) hm
        have hne : c ≠ 0 := by linarith
        refine box_notMem_support h (h3.trans_le htr) (h4.trans_le htr) ?_ ?_
          (by simpa [hq, Prod.add_def] using hs)
        · rw [show f z.1 p = c • p from hfc']
          refine smul_ne_zero hne fun h0 => hpZ (hZ ?_)
          rw [hq]
          simpa [h0, Prod.add_def] using mem_support_of_snd h (h2.trans_le htr)
        · rw [show f z.1 p = c • p from hfc']
          refine smul_ne_zero hne fun h0 => hpZ (hZ ?_)
          rw [hq]
          simpa [h0, Prod.add_def] using mem_support_of_fst h (h1.trans_le htr)
    · simp only [G]
      rw [Manifold.implantOn_of_notMem _ hz]
      exact z.2.2
  refine ⟨⟨fun z => ⟨G (z.1, z.2), hGWZ z⟩,
    (hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun y => Subtype.ext ?_, fun u y hy => ?_, fun y hy => ?_⟩
  · show G (0, y) = y
    exact Manifold.implantOn_of_notMem_image (C := ∅) hinj
      (fun p _ => iterate_fixed (by simp [g]) n) (by simp)
  · show G (u, y) ∉ P.fin pq
    by_cases hz : (y : M) ∈ q '' B
    · obtain ⟨p, hp, hpy⟩ := hz
      rw [← hpy, hGin _ _ hp, hfc, hinj.mem_image_iff hFB (hfB u p hp)]
      intro hm
      obtain ⟨c, hc, he⟩ := hscal u n p
      exact hy (hfc ▸ ⟨p, hstar c hc p (he ▸ hm), hpy⟩)
    · simp only [G]
      rwa [Manifold.implantOn_of_notMem _ hz]
  · show G (1, y) ∉ P.fin pq
    by_cases hz : (y : M) ∈ q '' B
    · obtain ⟨p, hp, hpy⟩ := hz
      rw [← hpy, hGin _ _ hp, hfc, hinj.mem_image_iff hFB (hfB 1 p hp)]
      intro hm
      have hδp : δ ≤ ‖p‖ := not_lt.1 fun hlt =>
        hδK p (mem_ball_zero_iff.2 hlt) (hpy ▸ mem_image_of_mem _ hy)
      have hle := hFle _ hm
      rw [show f 1 p = _ from (hgrow n p hm).2, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hle
      rw [div_lt_iff₀ hδ] at hn
      have := mul_le_mul_of_nonneg_left hδp (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) n)
      linarith
    · simp only [G]
      rw [Manifold.implantOn_of_notMem _ hz]
      exact fun hm => hz (image_mono hFB (hfc ▸ hm))

variable [LocallyPathConnectedSpace M] [Finite ι]

omit [LocallyPathConnectedSpace M] [Finite ι] in
theorem fins_induction {p : Set M → Prop} (hW : IsOpen W) (hfins : P.fins ⊆ W) (h0 : p ∅)
    (hstep : ∀ F, ∀ pq ∈ C.pairs, p F →
      (∀ K : Set ↥(W \ (C.support ∪ F)), IsCompact K →
        ∃ E : C(I × ↥(W \ (C.support ∪ F)), ↥(W \ (C.support ∪ F))), (∀ y, E (0, y) = y) ∧
        (∀ u (y : ↥(W \ (C.support ∪ F))), (y : M) ∉ P.fin pq → (E (u, y) : M) ∉ P.fin pq) ∧
        ∀ y ∈ K, (E (1, y) : M) ∉ P.fin pq) → p (F ∪ P.fin pq)) :
    p P.fins := by
  classical
  suffices ∀ S ⊆ C.pairs, p (⋃ pq ∈ S, P.fin pq) from this _ Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa using h0
  | insert a S ha ih =>
    intro hS
    rw [Finset.insert_subset_iff] at hS
    rw [Finset.set_biUnion_insert, union_comm (P.fin a)]
    refine hstep _ a hS.1 (ih hS.2) fun K hK => P.exists_push hS.1 hW
      ((subset_biUnion_of_mem (u := fun pq => P.fin pq) hS.1).trans hfins) subset_union_left
      (fun q hq hm => hm.elim id fun hm => ?_) K hK
    obtain ⟨b, hb, hm⟩ := mem_iUnion₂.1 hm
    obtain ⟨rfl, -⟩ := P.exists_eq_smul_of_mem_fin hS.1 (hS.2 hb) hq hm
    exact absurd hb ha

/-- **What is left is connected.** -/
theorem isPathConnected_diff_fins (hW : IsOpen W)
    (hrim : ∀ i x, ‖x‖ = 1 → C.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (hfins : P.fins ⊆ W) : IsPathConnected (W \ (C.support ∪ P.fins)) :=
  P.fins_induction (p := fun F => IsPathConnected (W \ (C.support ∪ F))) hW hfins
    (by simpa using isPathConnected_diff_support_of_isOpen hW hrim hc) fun F pq _ hF hpush => by
      show IsPathConnected (W \ (C.support ⊔ (F ⊔ P.fin pq)))
      rw [← sup_assoc, ← sdiff_sdiff_left]
      exact isPathConnected_diff_of_push hF hpush

omit [LocallyPathConnectedSpace M] [Finite ι] in
/-- **The filled corners are negligible off the discs.** -/
theorem isNegligible_fins (hW : IsOpen W) (hfins : P.fins ⊆ W) :
    IsNegligible (W \ C.support) P.fins :=
  P.fins_induction (p := IsNegligible (W \ C.support)) hW hfins (isNegligible_empty _)
    fun F pq _ hF hpush => hF.union <| by
      rw [show (W \ C.support) \ F = W \ (C.support ∪ F) from sdiff_sdiff_left]
      exact isNegligible_of_push hpush

end CornerPlan

end PlumbedDiscs

end DiscEmbedding
