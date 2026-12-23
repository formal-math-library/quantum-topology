/-
The regions of a picture, told by a locally constant function.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Strand
import Canon.Lemmas.BarNatan.ArcDrawing.Sweep
import Canon.Lemmas.BarNatan.ArcDrawing.TwoSides
import Canon.Lemmas.BarNatan.RegionCocycle

/-!
# The regions of a picture

Let a function on the disc without the holes and the strands of a picture be locally constant, and
let it take next to each marked point, next to each base point and on the two sides of each closed
strand the values that a record of a planar arc diagram prescribes.  Then the picture shows this
diagram: the sets on which the function is constant are connected.  The reason is that the jumps of
any other locally constant function with two values form a cycle, and so are those of a function on
the regions of the record.

## Main results

* `RefinedNotions.ArcPicture.shows_of_continuousOn`.
-/

open Set Metric BarNatan ArcDiagram Underlying
open scoped Topology

noncomputable section

namespace RefinedNotions

/-! ### The values near a point -/

section Values

variable {Y : Type*} {S X V₁ V₂ : Set ℂ} {f : ℂ → Y} {z a b : ℂ}

/-- The values that a function on the set `X` takes arbitrarily close to the point `z`. -/
def valuesAt (X : Set ℂ) (f : ℂ → Y) (z : ℂ) : Set Y :=
  {c | z ∈ closure (X ∩ f ⁻¹' {c})}

variable [TopologicalSpace Y] [DiscreteTopology Y]

/-- On each side of a curve a locally constant function is constant. -/
theorem AreSides.apply_left (h : AreSides S X z V₁ V₂) (hf : ContinuousOn f X) (ha : a ∈ V₁)
    (hb : b ∈ V₁) : f b = f a :=
  h.isPreconnected_left.constant (hf.mono h.subset_left) hb ha

/-- Near a curve a locally constant function takes two values, one on each side. -/
theorem AreSides.eventually_apply (h : AreSides S X z V₁ V₂) (hf : ContinuousOn f X)
    (ha : a ∈ V₁) (hb : b ∈ V₂) : ∀ᶠ y in 𝓝 z, y ∈ X → f y = f a ∨ f y = f b :=
  h.mem_or_mem.mono fun _ hy hyX => (hy hyX).imp (h.apply_left hf ha) (h.symm.apply_left hf hb)

/-- The values near each point of the curve are those on the two sides. -/
theorem AreSides.eventually_valuesAt (h : AreSides S X z V₁ V₂) (hf : ContinuousOn f X)
    (ha : a ∈ V₁) (hb : b ∈ V₂) : ∀ᶠ y in 𝓝 z, y ∈ S → valuesAt X f y = {f a, f b} := by
  filter_upwards [h.mem_closure, (h.eventually_apply hf ha hb).eventually_nhds] with y h1 h2 hy
  ext c
  constructor
  · intro hc
    obtain ⟨w, ⟨hwX, hwc⟩, hw⟩ := ((mem_closure_iff_frequently.1 hc).and_eventually h2).exists
    exact (hw hwX).imp hwc.symm.trans hwc.symm.trans
  · rintro (rfl | rfl)
    · exact closure_mono (t := X ∩ f ⁻¹' {f a})
        (fun w hw => ⟨h.subset_left hw, h.apply_left hf ha hw⟩) (h1 hy).1
    · exact closure_mono (t := X ∩ f ⁻¹' {f b})
        (fun w hw => ⟨h.subset_right hw, h.symm.apply_left hf hb hw⟩) (h1 hy).2

/-- There are points on both sides. -/
theorem AreSides.nonempty (h : AreSides S X z V₁ V₂) (hz : z ∈ S) : V₁.Nonempty ∧ V₂.Nonempty :=
  have h1 := h.mem_closure.self_of_nhds hz
  ⟨Set.Nonempty.of_closure ⟨z, h1.1⟩, Set.Nonempty.of_closure ⟨z, h1.2⟩⟩

end Values

/-! ### The pieces of the circles -/

/-- Between neighbouring points of the unit circle there is a connected piece of the circle. -/
theorem exists_circle_gap {n : ℕ} {m : Fin n → ℂ} (hm : ∀ j, ‖m j‖ = 1)
    (hmono : StrictMono fun j => (m j).arg) (j : Fin n) :
    ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ sphere 0 1 \ range m ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      m j * Complex.exp (ε * Complex.I) ∈ A ∧
        m (finRotate n j) * Complex.exp (-ε * Complex.I) ∈ A := by
  have harg (l : Fin n) : m l = Complex.exp ((m l).arg * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (m l)
    rw [hm, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  -- the angle of the next point
  obtain ⟨b, hab, hb3, hb, hbl⟩ : ∃ b : ℝ, (m j).arg < b ∧ b ≤ 3 * Real.pi ∧
      m (finRotate n j) = Complex.exp (b * Complex.I) ∧
      ∀ l : Fin n, ∀ t ∈ Ioo (m j).arg b, t ≠ (m l).arg ∧ t ≠ (m l).arg + 2 * Real.pi := by
    have hpi := Real.pi_pos
    have h0 := harg (finRotate n j)
    have h1 := Complex.arg_le_pi (m (finRotate n j))
    have h2 := coe_finRotate_eq_mod j
    rcases Nat.lt_or_ge (j + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h] at h2
      refine ⟨_, hmono (Fin.lt_def.2 (by omega)), by linarith, h0, fun l t ht => ⟨?_, ?_⟩⟩
      · rintro rfl
        have h3 := Fin.lt_def.1 (hmono.lt_iff_lt.1 ht.1)
        have h4 := Fin.lt_def.1 (hmono.lt_iff_lt.1 ht.2)
        omega
      · linarith [ht.2, Complex.neg_pi_lt_arg (m l)]
    · rw [show (j : ℕ) + 1 = n by omega, Nat.mod_self] at h2
      refine ⟨(m (finRotate n j)).arg + 2 * Real.pi, ?_, by linarith, ?_, fun l t ht => ⟨?_, ?_⟩⟩
      · linarith [Complex.arg_le_pi (m j), Complex.neg_pi_lt_arg (m (finRotate n j))]
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← h0, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      · rintro rfl
        have h3 := Fin.lt_def.1 (hmono.lt_iff_lt.1 ht.1)
        omega
      · rintro rfl
        have h3 := Fin.lt_def.1 (hmono.lt_iff_lt.1 (lt_of_add_lt_add_right ht.2))
        omega
  refine ⟨(fun t : ℝ => Complex.exp (t * Complex.I)) '' Ioo (m j).arg b,
    isPreconnected_Ioo.image _ (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t), ?_⟩
    rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hl.symm.trans (harg l))
    have h2 := congrArg Complex.im hN
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, sub_zero, zero_mul, Complex.intCast_im] at h2
    have hpi := Real.pi_pos
    have h3 := Complex.arg_le_pi (m l)
    have h4 := Complex.neg_pi_lt_arg (m l)
    have h5 := Complex.neg_pi_lt_arg (m j)
    have h6 : (-1 : ℝ) < N := by nlinarith [ht.1]
    have h7 : (N : ℝ) < 2 := by nlinarith [ht.2]
    have h8 : -1 < N := by exact_mod_cast h6
    have h9 : N < 2 := by exact_mod_cast h7
    obtain ⟨h10, h11⟩ := hbl l t ht
    obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · exact h10 (by rw [h2]; push_cast; ring)
    · exact h11 (by rw [h2]; push_cast; ring)
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with ε hε
    refine ⟨⟨(m j).arg + ε, ⟨by linarith [hε.1], by linarith [hε.2]⟩, ?_⟩,
      ⟨b - ε, ⟨by linarith [hε.2], by linarith [hε.1]⟩, ?_⟩⟩
    · simp only [Complex.ofReal_add, add_mul, Complex.exp_add, ← harg]
    · rw [hb, ← Complex.exp_add, ← add_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub]

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-! ### The disc without the holes -/

/-- The field and the strands make up the disc without the open discs inside the holes. -/
theorem field_union_strands :
    P.field ∪ P.strands = closedBall 0 1 \ ⋃ i, P.hole i '' ball 0 2 := by
  ext z
  have h1 : z ∈ P.strands → z ∉ ⋃ i, P.hole i '' ball 0 2 := fun hz hzi => by
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hzi
    rw [mem_ball_zero_iff] at hw
    exact (two_le_norm_of_mem_spokes ((P.hole_mem_strands_iff i (by linarith)).1 hz)).not_gt hw
  have h2 := fun h => P.strands_subset (a := z) h
  simp only [field, mem_union, Set.mem_sdiff]
  tauto

/-- The disc without the holes is connected. -/
theorem isPreconnected_field_union_strands : IsPreconnected (P.field ∪ P.strands) := by
  rw [field_union_strands]
  set O := ⋃ i, P.hole i '' ball 0 2 with hO
  set B : Fin d → Set ℂ := fun i => P.hole i '' closedBall 0 2 with hB
  set S : Fin d → Set ℂ := fun i => P.hole i '' sphere 0 2 with hS
  have hBc (i) : IsClosed (B i) :=
    ((isCompact_closedBall _ _).image (P.contDiff_hole i).continuous).isClosed
  have hOo : IsOpen O := isOpen_iUnion fun i => by
    have h1 : P.hole i '' ball 0 2 = {y | ‖P.coord i y‖ < 2} := ext fun y => P.mem_image_hole_iff
    rw [h1]
    exact isOpen_lt (P.contDiff_coord i).continuous.norm continuous_const
  have hSE (i) : S i ⊆ closedBall 0 1 \ O := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨mem_closedBall_zero_iff.2 (P.norm_hole_lt_one i (by linarith)).le, fun h => ?_⟩
    obtain ⟨j, v, hv, hvw⟩ := mem_iUnion.1 h
    rw [mem_ball_zero_iff] at hv
    obtain rfl : j = i := P.eq_of_hole_eq (by linarith) (by linarith) hvw
    rw [P.hole_injective j hvw] at hv
    exact hv.ne hw
  have hES (i) {y : ℂ} (hy : y ∈ closedBall 0 1 \ O) (hyB : y ∈ B i) : y ∈ S i := by
    obtain ⟨w, hw, rfl⟩ := hyB
    refine ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).antisymm ?_), rfl⟩
    by_contra! h
    exact hy.2 (mem_iUnion.2 ⟨i, w, mem_ball_zero_iff.2 h, rfl⟩)
  have hBB {i j} {y : ℂ} (hi : y ∈ B i) (hj : y ∈ B j) : i = j := by
    obtain ⟨w, hw, rfl⟩ := hi
    obtain ⟨v, hv, hvw⟩ := hj
    rw [mem_closedBall_zero_iff] at hw hv
    exact P.eq_of_hole_eq (by linarith) (by linarith) hvw.symm
  refine isPreconnected_iff_subset_of_disjoint_closed.2 fun t t' ht ht' hsub hdis => ?_
  have hdis' {y : ℂ} (hy : y ∈ closedBall 0 1 \ O) (h1 : y ∈ t) (h2 : y ∈ t') : False :=
    notMem_empty y (hdis ▸ ⟨hy, h1, h2⟩)
  have hSt (i) : S i ⊆ t ∨ S i ⊆ t' := isPreconnected_iff_subset_of_disjoint_closed.1
    ((isConnected_sphere (by simp) 0 (by norm_num)).isPreconnected.image _
      (P.contDiff_hole i).continuous.continuousOn) t t' ht ht' ((hSE i).trans hsub)
    (eq_empty_of_forall_notMem fun y hy => hdis' (hSE i hy.1) hy.2.1 hy.2.2)
  have hE : IsClosed (closedBall (0 : ℂ) 1 \ O) := isClosed_closedBall.sdiff hOo
  have key := isPreconnected_iff_subset_of_disjoint_closed.1
    (convex_closedBall (0 : ℂ) 1).isPreconnected
    (t ∩ (closedBall 0 1 \ O) ∪ ⋃ i : {i // S i ⊆ t}, B i)
    (t' ∩ (closedBall 0 1 \ O) ∪ ⋃ i : {i // ¬S i ⊆ t}, B i)
    ((ht.inter hE).union (isClosed_iUnion_of_finite fun i => hBc i))
    ((ht'.inter hE).union (isClosed_iUnion_of_finite fun i => hBc i)) (fun y hy => ?_)
    (eq_empty_of_forall_notMem fun y hy => ?_)
  · refine key.imp (fun h y hy => ?_) fun h y hy => ?_
    · rcases h hy.1 with h1 | h1
      · exact h1.1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        exact i.2 (hES i hy hi)
    · rcases h hy.1 with h1 | h1
      · exact h1.1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        exact (hSt i).resolve_left i.2 (hES i hy hi)
  · by_cases hyO : y ∈ O
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hyO
      have h1 : P.hole i w ∈ B i := ⟨w, ball_subset_closedBall hw, rfl⟩
      by_cases hi : S i ⊆ t
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, h1⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, h1⟩))
    · exact (hsub ⟨hy, hyO⟩).imp (fun h => Or.inl ⟨h, hy, hyO⟩) fun h => Or.inl ⟨h, hy, hyO⟩
  · obtain ⟨-, h1 | h1, h2 | h2⟩ := hy
    · exact hdis' h1.2 h1.1 h2.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact hdis' h1.2 h1.1 ((hSt i).resolve_left i.2 (hES i h1.2 hi))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact hdis' h2.2 (i.2 (hES i h2.2 hi)) h2.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      exact j.2 (hBB hi hj ▸ i.2)

include P in
/-- The ends of the strands lie on the unit circle. -/
theorem norm_mark (j : Fin k) : ‖p j‖ = 1 := by
  have h : p j ∈ P.strands ∩ sphere 0 1 := P.strands_inter_sphere.symm ▸ mem_range_self j
  exact mem_sphere_zero_iff_norm.1 h.2

/-! ### Locally constant functions -/

section Values

variable {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {f : ℂ → Y}

variable {P} in
/-- Along a strand a locally constant function takes the same two values. -/
theorem valuesAt_eq (hf : ContinuousOn f P.field) {K : Set ℂ} (hK : IsPreconnected K)
    (hKS : K ⊆ P.strands) {y z : ℂ} (hy : y ∈ K) (hz : z ∈ K) :
    valuesAt P.field f y = valuesAt P.field f z := by
  have h1 : IsLocallyConstant fun w : K => valuesAt P.field f w := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides (hKS w.2)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hV.nonempty (hKS w.2)
    have h2 := hV.eventually_valuesAt hf ha hb
    filter_upwards [continuous_subtype_val.continuousAt.eventually h2] with v hv
    rw [hv (hKS v.2), h2.self_of_nhds (hKS w.2)]
  have := isPreconnected_iff_preconnectedSpace.1 hK
  exact h1.apply_eq_of_isPreconnected isPreconnected_univ (x := ⟨y, hy⟩) (y := ⟨z, hz⟩)
    (mem_univ _) (mem_univ _)

variable {P} in
/-- A locally constant function which takes one value at each point of the strands is constant. -/
theorem eq_of_forall_valuesAt (hf : ContinuousOn f P.field)
    (h : ∀ z ∈ P.strands, ∃ c, valuesAt P.field f z = {c}) {y z : ℂ} (hy : y ∈ P.field)
    (hz : z ∈ P.field) : f y = f z := by
  classical
  have : Nonempty Y := ⟨f y⟩
  choose! c hc using h
  set g : ℂ → Y := fun w => if w ∈ P.strands then c w else f w with hg
  have hfs {w : ℂ} (hw : w ∈ P.field) : w ∉ P.strands := fun h => hw.2 (Or.inl h)
  have h1 : ContinuousOn g (P.field ∪ P.strands) := by
    intro w hw
    refine (continuousWithinAt_const (b := g w)).congr_of_eventuallyEq ?_ rfl
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    rcases hw with hw | hw
    · have h2 := eventually_nhdsWithin_iff.1 (hf w hw ((isOpen_discrete {f w}).mem_nhds rfl))
      filter_upwards [h2, P.isClosed_strands.isOpen_compl.mem_nhds (hfs hw)] with v h3 h4 hv
      simp only [hg, if_neg (hfs hw), if_neg (show v ∉ P.strands from h4)]
      exact h3 (hv.resolve_right h4)
    · obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides hw
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hV.nonempty hw
      have h2 := hV.eventually_valuesAt hf ha hb
      have h3 := (hc w hw).symm.trans (h2.self_of_nhds hw)
      have h4 : f a = c w := (h3.symm ▸ Or.inl rfl : f a ∈ ({c w} : Set Y))
      have h5 : f b = c w := (h3.symm ▸ Or.inr rfl : f b ∈ ({c w} : Set Y))
      filter_upwards [h2, hV.eventually_apply hf ha hb] with v h6 h7 hv
      simp only [hg, if_pos hw]
      split_ifs with h8
      · have h9 := (hc v h8).symm.trans ((h6 h8).trans h3.symm)
        exact singleton_injective h9
      · rw [h4, h5, or_self] at h7
        exact h7 (hv.resolve_right h8)
  have h2 := P.isPreconnected_field_union_strands.constant h1 (Or.inl hy) (Or.inl hz)
  simpa only [hg, if_neg (hfs hy), if_neg (hfs hz)] using h2

variable {P} in
/-- Between two neighbouring marked points the circle meets one region only. -/
theorem eventually_eq_rotPerm (hf : ContinuousOn f P.field) (x : ArcEnd (Fin d) ks k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo (-ε) x) = f (P.nextTo ε (rotPerm _ _ _ x)) := by
  rcases x with j | ⟨i, j⟩
  · obtain ⟨A, hA, hAp, hε⟩ := exists_circle_gap (fun j => P.norm_mark j) P.strictMono_arg
      ((finRotate k).symm j)
    have hAf : A ⊆ P.field := fun y hy => by
      obtain ⟨h1, h2⟩ := hAp hy
      have h3 := mem_sphere_zero_iff_norm.1 h1
      refine ⟨mem_closedBall_zero_iff.2 h3.le, ?_⟩
      rintro (h4 | h4)
      · exact h2 (P.strands_inter_sphere ▸ ⟨h4, h1⟩)
      · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h4
        exact (P.norm_hole_lt_one i (by linarith [mem_ball_zero_iff.1 hw])).ne h3
    rw [Equiv.apply_symm_apply] at hε
    filter_upwards [hε] with ε h1
    refine hA.constant (hf.mono hAf) ?_ h1.1
    simpa [nextTo] using h1.2
  · obtain ⟨A, hA, hAp, hε⟩ := exists_circle_gap (fun j => norm_markedPoint j)
      (strictMono_arg_markedPoint (ks i)) j
    have hAf : (fun w => P.hole i (2 * w)) '' A ⊆ P.field := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := hAp hw
      have h3 : ‖2 * w‖ = 2 := by
        rw [norm_mul, mem_sphere_zero_iff_norm.1 h1, mul_one, RCLike.norm_ofNat]
      refine (P.mem_field_iff_of_coord (i := i) (by rw [coord_hole]; linarith)).2
        ⟨by rw [coord_hole, h3], fun h4 => h2 ?_⟩
      rw [P.hole_mem_strands_iff i (by linarith), mem_spokes_iff h3.ge, shrink_of_ge h3.ge,
        h3] at h4
      simpa using h4
    filter_upwards [hε] with ε h1
    refine (hA.image _ (by unfold hole; fun_prop)).constant (hf.mono hAf)
      ⟨_, h1.1, ?_⟩ ⟨_, h1.2, ?_⟩
    · simp [nextTo, mul_assoc]
    · simp [nextTo, rotPerm, mul_assoc]

variable {P} in
/-- The values of a locally constant function next to the marked points. -/
theorem exists_corner (hf : ContinuousOn f P.field) : ∃ e : ArcEnd (Fin d) ks k → Y,
    (∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = e x) ∧
      ∀ x, valuesAt P.field f (P.point x) = {e x, e (rotPerm _ _ _ x)} := by
  have key (x : ArcEnd (Fin d) ks k) : ∃ a b, (∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = f a) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo (-ε) x) = f b) ∧
        valuesAt P.field f (P.point x) = {f a, f b} := by
    obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hV.nonempty (point_mem x)
    exact ⟨a, b, hε.mono fun ε h => hV.apply_left hf ha h.1,
      hε.mono fun ε h => hV.symm.apply_left hf hb h.2,
      (hV.eventually_valuesAt hf ha hb).self_of_nhds (point_mem x)⟩
  choose a b ha hb hab using key
  refine ⟨fun x => f (a x), ha, fun x => ?_⟩
  obtain ⟨ε, h1, h2, h3⟩ := ((hb x).and ((ha (rotPerm _ _ _ x)).and
    (eventually_eq_rotPerm hf x))).exists
  rw [hab, ← h1, h3, h2]

end Values

/-! ### Regions -/

section Regions

variable {P} {D : PlanarArcCode (Fin d) ks k} (hP : P.IsPictureOf D.toArcDiagram)
  {F : ℂ → Fin D.regions} (hF : ContinuousOn F P.field)
  (hx : ∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, F (P.nextTo ε x) = D.region x)
  {L : Fin D.toArcDiagram.loops → Set ℂ}
  (hL : range L = {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K})
  (hs : ∀ l, ∃ z ∈ L l, valuesAt P.field F z = {a | a ∈ D.sides l})
include hP hF hx hL hs

/-- A locally constant function with two values is a function of the regions. -/
theorem apply_eq_of_apply_eq {f : ℂ → Bool} (hf : ContinuousOn f P.field) {y z : ℂ}
    (hy : y ∈ P.field) (hz : z ∈ P.field) (h : F y = F z) : f y = f z := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  set φ : ℂ → ZMod 2 := fun y => if f y then 1 else 0 with hφ
  have hφc : ContinuousOn φ P.field := (continuous_of_discreteTopology
    (f := fun b : Bool => if b then (1 : ZMod 2) else 0)).comp_continuousOn hf
  obtain ⟨e, he, hev⟩ := exists_corner hφc
  -- the jumps at the marked points form a cycle
  have hcyc : (fun x => e x + e (rotPerm _ _ _ x)) ∈ CombinatorialMapB.oneCycles (ZMod 2)
      (rotPerm (Fin d) ks k) D.toArcDiagram.pairPerm := by
    refine CombinatorialMapB.mem_oneCycles D.toArcDiagram.pair_pair D.toArcDiagram.pair_ne
      (fun x => ?_) fun u hu => ?_
    · have h1 := valuesAt_eq hφc isPreconnected_connectedComponentIn
        (connectedComponentIn_subset P.strands (P.point x))
        ((hP.mem_iff x (D.toArcDiagram.pair x)).2 (Or.inr rfl))
        (mem_connectedComponentIn (point_mem x))
      rw [hev, hev, pair_eq_pair_iff] at h1
      rw [CharTwo.neg_eq]
      change e (D.toArcDiagram.pair x) + e (rotPerm _ _ _ (D.toArcDiagram.pair x)) = _
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    · have h1 : ∑ x, u x * e (rotPerm _ _ _ x) = ∑ x, u x * e x := by
        rw [← Equiv.sum_comp (rotPerm (Fin d) ks k) fun x => u x * e x]
        exact Finset.sum_congr rfl fun x _ => by rw [hu]
      simp only [mul_add, Finset.sum_add_distrib, h1]
      exact CharTwo.add_self_eq_zero _
  -- the jumps across the closed strands
  have hloop (l) : ∃ a b z, z ∈ L l ∧ D.sides l = s(F a, F b) ∧
      ∀ {ψ : ℂ → ZMod 2}, ContinuousOn ψ P.field → valuesAt P.field ψ z = {ψ a, ψ b} := by
    obtain ⟨z, hz, hzl⟩ := hs l
    have hzs : z ∈ P.strands := by
      obtain ⟨⟨v, hv, hvl⟩, -⟩ := hL.subset (mem_range_self l)
      exact connectedComponentIn_subset _ _ (hvl.symm ▸ hz)
    obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides hzs
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hV.nonempty hzs
    refine ⟨a, b, z, hz, Sym2.ext fun r => ?_,
      fun hψ => (hV.eventually_valuesAt hψ ha hb).self_of_nhds hzs⟩
    have h1 := Set.ext_iff.1 (hzl.symm.trans ((hV.eventually_valuesAt hF ha hb).self_of_nhds hzs)) r
    rw [Sym2.mem_iff]
    exact h1
  choose a b w hw hab hψ using hloop
  obtain ⟨G, hG, hG'⟩ := D.exists_regionPotential hcyc fun l => φ (a l) + φ (b l)
  set ψ : ℂ → ZMod 2 := fun y => φ y + G (F y) with hψd
  have hψc : ContinuousOn ψ P.field := (continuous_of_discreteTopology
    (f := fun q : ZMod 2 × Fin D.regions => q.1 + G q.2)).comp_continuousOn (hφc.prodMk hF)
  obtain ⟨e', he', hev'⟩ := exists_corner hψc
  have hee (x) : e' x = e x + G (D.region x) := by
    obtain ⟨ε, h1, h2, h3⟩ := ((he x).and ((he' x).and (hx x))).exists
    rw [← h1, ← h2, ← h3]
  have h1 : ψ y = ψ z := by
    refine eq_of_forall_valuesAt hψc (fun v hv => ?_) hy hz
    have hvK := mem_connectedComponentIn hv
    have key {u : ℂ} (hu : u ∈ connectedComponentIn P.strands v) :
        valuesAt P.field ψ v = valuesAt P.field ψ u :=
      valuesAt_eq hψc isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hvK hu
    by_cases hvx : ∃ x, P.point x ∈ connectedComponentIn P.strands v
    · obtain ⟨x, hxv⟩ := hvx
      have h2 := D.region_face (D.toArcDiagram.pair x)
      rw [D.toArcDiagram.pair_pair] at h2
      have h3 : e' x = e' (rotPerm _ _ _ x) := by
        rw [hee, hee, h2]
        linear_combination hG x + (e x - G (D.region (D.toArcDiagram.pair x))) *
          CharTwo.two_eq_zero (R := ZMod 2)
      exact ⟨_, by rw [key hxv, hev', ← h3, pair_eq_singleton]⟩
    · obtain ⟨l, hl⟩ := hL.symm.subset ⟨⟨v, hv, rfl⟩, not_exists.1 hvx⟩
      have h2 : ψ (a l) = ψ (b l) := by
        have h3 := hG' l
        rw [hab, sideSum_mk] at h3
        linear_combination h3 + (φ (a l) - G (F (b l))) * CharTwo.two_eq_zero (R := ZMod 2)
      exact ⟨_, by rw [key (hl ▸ hw l), hψ l hψc, h2, pair_eq_singleton]⟩
  have h2 : φ y = φ z := by simpa only [hψd, h, add_left_inj] using h1
  have h3 : ∀ b b' : Bool, (if b then (1 : ZMod 2) else 0) = (if b' then 1 else 0) → b = b' := by
    decide
  exact h3 _ _ h2

/-- The sets on which the function is constant are connected. -/
theorem isPreconnected_preimage (r : Fin D.regions) : IsPreconnected (P.field ∩ F ⁻¹' {r}) := by
  classical
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdis => ?_
  by_contra! h
  obtain ⟨⟨y, hy, hyu⟩, z, hz, hzv⟩ := h.imp not_subset.1 not_subset.1
  have hc : ContinuousOn (fun w => decide (F w = r ∧ w ∈ u)) P.field := by
    intro w hw
    refine (continuousWithinAt_const (b := decide (F w = r ∧ w ∈ u))).congr_of_eventuallyEq ?_ rfl
    have h1 : ∀ᶠ w' in 𝓝[P.field] w, F w' = F w := hF w hw ((isOpen_discrete {F w}).mem_nhds rfl)
    by_cases hwr : F w = r
    · have h2 : ∀ᶠ w' in 𝓝 w, w' ∈ (if w ∈ u then u else v) := by
        split_ifs with h3
        · exact hu.eventually_mem h3
        · exact hv.eventually_mem ((huv ⟨hw, hwr⟩).resolve_left h3)
      filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w' h3 h4 h5
      refine decide_eq_decide.2 (and_congr (by rw [h3]) ?_)
      split_ifs at h4 with h6
      · exact iff_of_true h4 h6
      · exact iff_of_false (fun h7 => notMem_empty w' (hdis ▸ ⟨⟨h5, h3.trans hwr⟩, h7, h4⟩)) h6
    · filter_upwards [h1] with w' h3
      simp [h3, hwr]
  have h1 := apply_eq_of_apply_eq hP hF hx hL hs hc hy.1 hz.1 (hy.2.trans hz.2.symm)
  exact hyu (decide_eq_decide.1 h1 |>.2 ⟨hz.2, (huv hz).resolve_right hzv⟩).2

/-- **A picture shows a record** if a locally constant function takes the prescribed values next to
the marked points, at the base points and beside the closed strands. -/
theorem shows_of_continuousOn (hLi : L.Injective)
    (h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, F (-Complex.exp (ε * Complex.I)) = D.base none)
    (hi : ∀ i, F (P.hole i (-2)) = D.base (some i)) : P.Shows D := by
  set C : Fin D.regions → Set ℂ := fun r => P.field ∩ F ⁻¹' {r} with hC
  have hnext (x) : ∀ᶠ ε : ℝ in 𝓝[>] 0, P.nextTo ε x ∈ C (D.region x) := by
    obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
    exact (hε.and (hx x)).mono fun ε h => ⟨hV.subset_left h.1.1, h.2⟩
  have hbase : ∀ᶠ ε : ℝ in 𝓝[>] 0, -Complex.exp (ε * Complex.I) ∈ C (D.base none) := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, ε - Real.pi < (p j).arg := by
      refine Filter.eventually_all.2 fun j => ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (p j).arg + Real.pi by
        linarith [Complex.neg_pi_lt_arg (p j)])] with ε hε
      linarith [hε.2]
    filter_upwards [h0, h1, Ioo_mem_nhdsGT Real.pi_pos] with ε h2 h3 h4
    have h5 : -Complex.exp (ε * Complex.I) = Complex.exp ((ε - Real.pi : ℝ) * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have h6 : ‖-Complex.exp (ε * Complex.I)‖ = 1 := by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
    refine ⟨⟨mem_closedBall_zero_iff.2 h6.le, ?_⟩, h2⟩
    rintro (h7 | h7)
    · obtain ⟨j, hj⟩ := P.strands_inter_sphere.subset ⟨h7, mem_sphere_zero_iff_norm.2 h6⟩
      have h8 := h3 j
      rw [hj, h5, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [h4.1], by linarith [h4.2, Real.pi_pos]⟩] at h8
      exact lt_irrefl _ h8
    · obtain ⟨i, w, hw, hwe⟩ := mem_iUnion.1 h7
      exact (P.norm_hole_lt_one i (by linarith [mem_ball_zero_iff.1 hw])).ne (hwe ▸ h6)
  have hhole (i) : P.hole i (-2) ∈ C (D.base (some i)) := by
    have h1 : ‖(-2 : ℂ)‖ = 2 := by simp
    refine ⟨(P.mem_field_iff_of_coord (i := i) (by rw [coord_hole]; linarith)).2
      ⟨by rw [coord_hole, h1], fun h2 => ?_⟩, hi i⟩
    obtain ⟨j, hj⟩ := (mem_spokes_iff h1.ge).1 ((P.hole_mem_strands_iff i (by linarith)).1 h2)
    have h3 : shrink (-2) = -1 := by
      rw [shrink_of_ge h1.ge, h1, Complex.real_smul]
      norm_num
    have h4 := strictMono_arg_markedPoint (ks i)
    have h5 : (markedPoint (ks i) j).arg = Real.pi := by rw [hj, h3, Complex.arg_neg_one]
    have h6 : (0 : ℝ) < ks i := Nat.cast_pos.2 j.pos
    have h7 : ((j : ℕ) : ℝ) + 1 ≤ ks i := by exact_mod_cast j.2
    rw [arg_markedPoint, mul_eq_right₀ Real.pi_pos.ne', sub_eq_iff_eq_add, div_eq_iff h6.ne'] at h5
    linarith
  have hsides (l a) : a ∈ D.sides l ↔ L l ⊆ closure (C a) := by
    obtain ⟨z, hz, hzl⟩ := hs l
    have h1 : z ∈ closure (C a) ↔ a ∈ D.sides l := Set.ext_iff.1 hzl a
    refine ⟨fun ha v hv => ?_, fun h => h1.1 (h hz)⟩
    obtain ⟨⟨u, hu, hul⟩, -⟩ := hL.subset (mem_range_self l)
    have h2 := valuesAt_eq hF (hul ▸ isPreconnected_connectedComponentIn)
      (hul ▸ connectedComponentIn_subset _ _) hv hz
    exact (Set.ext_iff.1 h2 a).2 (h1.2 ha)
  have hne (r) : (C r).Nonempty := by
    by_contra h
    have h1 {s} (hs : (C s).Nonempty) : decide (s = r) = false :=
      decide_eq_false fun h2 => h (h2 ▸ hs)
    have hnx (x) : (C (D.region x)).Nonempty :=
      let ⟨_, h⟩ := (hnext x).exists
      ⟨_, h⟩
    obtain ⟨ε, hε⟩ := hbase.exists
    have h2 := D.connected (fun s => decide (s = r)) (fun x => by rw [h1 (hnx _), h1 (hnx _)])
      (fun l => by
        obtain ⟨z, hz, -⟩ := hs l
        have h2 {a} (ha : a ∈ D.sides l) : (C a).Nonempty :=
          Set.Nonempty.of_closure ⟨z, (hsides l a).1 ha hz⟩
        generalize D.sides l = e at h2 ⊢
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff, h1 (h2 (Sym2.mem_mk_left a b)),
            h1 (h2 (Sym2.mem_mk_right a b))]) r (D.base none)
    rw [h1 ⟨_, hε⟩] at h2
    simp at h2
  have hcomp {r} {y : ℂ} (hy : y ∈ C r) : connectedComponentIn P.field y = C r := by
    refine Subset.antisymm (fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩)
      ((isPreconnected_preimage hP hF hx hL hs r).subset_connectedComponentIn hy inter_subset_left)
    exact (isPreconnected_connectedComponentIn.constant
      (hF.mono (connectedComponentIn_subset _ _)) hw (mem_connectedComponentIn hy.1)).trans hy.2
  refine ⟨hP, C, L, fun r r' h => ?_, ?_, hLi, hL, hnext, hbase, hhole, hsides⟩
  · obtain ⟨y, hy⟩ := hne r
    exact hy.2.symm.trans (h ▸ hy : y ∈ C r').2
  · ext K
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨y, hy⟩ := hne r
      exact ⟨y, hy.1, hcomp hy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨F y, (hcomp ⟨hy, rfl⟩).symm⟩

end Regions

end ArcPicture

end RefinedNotions
