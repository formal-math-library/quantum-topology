/-
The routes and the circles in the children of a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.RimLines
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops

/-!
# Routes and circles in the children of a capped body

In the input made from a capped body every child has, from each of its tori, a route which is a
graph, as a layout of copies asks, and its circle cut in the collar has weight one in the lines
along the first curves.

## Main results

* `DiscEmbedding.CappedBody.Radii.exists_childRoute`: the routes in the children.
* `DiscEmbedding.CappedBody.Radii.rimInLines_input`: circles of children in their first lines.
-/

open Set Metric Function Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The collar point at angle zero. -/
theorem collarPoint_zero_left (ρ : ℝ) : collarPoint 0 ρ = ((1 - ρ : ℝ) : ℂ) := by
  simp [collarPoint]

/-- The lines at `1 / 4` keep off the puncture. -/
theorem quarterLine_mem_puncturedPlane {r : ℝ} (hr : r ≤ 1 / 4) (h : Bool) (t : ℝ) :
    torusPoint h t (1 / 4) + (1 + I) / 2 ∈ puncturedPlane r := fun l hl => by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have key : ∀ k : ℤ, 1 / 4 ≤ |3 / 4 - (k : ℝ)| := fun k => by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg] <;> linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos] <;> linarith
  refine hr.trans ?_
  cases h
  · refine (key n).trans ((le_of_eq ?_).trans (abs_im_le_norm _))
    simp [torusPoint, hn]; norm_num
  · refine (key m).trans ((le_of_eq ?_).trans (abs_re_le_norm _))
    simp [torusPoint, hm]; norm_num

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} {T : TubedDiscs J M ι}
  {i : ι} {pq : (ι × ℂ) × (ι × ℂ)}

theorem coe_stageTorus_of_mem (h : pq ∈ T.pairs) (hi : pq.1.1 = i) {z : ℂ}
    (hz : z + (1 + I) / 2 ∈ puncturedPlane T.tubeRadius) :
    (T.stageTorus h hi z : M) = T.torus pq (z + (1 + I) / 2, 0) := by
  have hz' : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ := hz
  rw [stageTorus, dif_pos hz']

/-- A line at `1 / 4` is continuous. -/
theorem continuous_quarterLine (h : pq ∈ T.pairs) (hi : pq.1.1 = i) (b : Bool) :
    Continuous fun t => T.stageTorus h hi (torusPoint b t (1 / 4)) := by
  refine continuous_induced_rng.2 (Continuous.congr
    (f := fun t => T.torus pq (torusPoint b t (1 / 4) + (1 + I) / 2, 0))
    ((T.continuous_torus_zero h).comp ((continuous_torusPoint b (1 / 4)).add continuous_const))
    fun t => ?_)
  exact (coe_stageTorus_of_mem h hi
    (quarterLine_mem_puncturedPlane T.tubeRadius_pos.2.2.le b t)).symm

theorem norm_center_lt {δ : ℝ} (hδ : δ ≤ T.collarDepth) (h : pq ∈ T.pairs) :
    ‖pq.1.2‖ + T.tubeRadius < 1 - δ := by
  linarith [(T.norm_pairs pq h).1, T.collarDepth_le.2]

/-- **The routes of a stage.** From every torus a graph in the stage off the curves and the open
collar of depth `δ` joins the point `(1 + i) / 4` to the circle at depth `δ`, which it holds. -/
theorem exists_stageRoute (h : pq ∈ T.pairs) (hi : pq.1.1 = i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ T.collarDepth) (hδ4 : δ ≤ 1 / 8) :
    ∃ S : Set (ℂ × ℂ), S.Finite ∧
      (∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ T.kept i ∧ ‖x‖ ≤ 1 - δ) ∧
      IsCompact (T.routeTo i (1 - δ) pq ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ pq' (h' : pq' ∈ T.pairs) (hi' : pq'.1.1 = i), ∀ z ∈ nearCurves δ,
        T.stageTorus h' hi' z ∉ T.routeTo i (1 - δ) pq ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ s, ∀ ρ ∈ Ico 0 δ,
        T.stageRim i s ρ ∉ T.routeTo i (1 - δ) pq ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ s, T.stageRim i s δ ∈ T.routeTo i (1 - δ) pq ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      ∀ b, JoinedIn (T.routeTo i (1 - δ) pq ⟨-(1 / 4), -(1 / 4)⟩ S)
        (T.stageTorus h hi (torusPoint b (1 / 4) (1 / 4))) (T.stageRim i 0 δ) := by
  set q : ℂ := ⟨-(1 / 4), -(1 / 4)⟩ with hqdef
  have hR : (0 : ℝ) < 1 - δ := by linarith
  have hR1 : 1 - δ ≤ 1 := by linarith
  have hin : ∀ pq ∈ T.pairs, pq.1.1 = i → ‖pq.1.2‖ + T.tubeRadius < 1 - δ :=
    fun _ h' _ => norm_center_lt hδ h'
  have hq : T.tubeRadius ≤ ‖q‖ :=
    T.tubeRadius_pos.2.2.le.trans ((le_of_eq (by norm_num [q])).trans (abs_re_le_norm q))
  have hq' : ‖q‖ ≤ 3 / 4 := (norm_le_abs_re_add_abs_im q).trans (by norm_num [q])
  have hcorner : ∀ b, (T.stageTorus h hi (torusPoint b (1 / 4) (1 / 4)) : M) = T.torus pq (q, 0) :=
    fun b => by
      rw [coe_stageTorus_of_mem h hi (quarterLine_mem_puncturedPlane T.tubeRadius_pos.2.2.le b _)]
      have hl : (1 + I : ℂ) ∈ gaussLattice :=
        mem_gaussLattice.2 ⟨⟨1, by simp⟩, 1, by simp⟩
      have e : torusPoint b (1 / 4) (1 / 4) + (1 + I) / 2 = q + (1 + I) := by
        cases b <;> refine Complex.ext ?_ ?_ <;> simp [q, torusPoint] <;> norm_num
      rw [e, (T.isTube_torus pq h).apply_add hl]
  have hrimR : (T.stageRim i 0 δ : M) = T.toFun i (((1 - δ : ℝ) : ℂ), 0) := by
    rw [coe_stageRim ⟨hδ0.le, hδ⟩, collarPoint_zero_left]
  obtain ⟨S, hfin, hS, hj⟩ :=
    T.exists_joinedIn_routeTo h hi hR hR1 hin hq hq' (hcorner false) hrimR
  have heq : ∀ b, T.stageTorus h hi (torusPoint b (1 / 4) (1 / 4)) =
      T.stageTorus h hi (torusPoint false (1 / 4) (1 / 4)) := fun b =>
    Subtype.ext ((hcorner b).trans (hcorner false).symm)
  refine ⟨S, hfin, hS, T.isCompact_routeTo h hi hR1 hin hq hq' hfin hS,
    fun pq' h' hi' z hz => ?_, fun s ρ hρ => ?_, fun s => ?_, fun b => (heq b).symm ▸ hj⟩
  · have hzp : z + (1 + I) / 2 ∈ puncturedPlane T.tubeRadius := fun l hl =>
      T.tubeRadius_pos.2.2.le.trans (le_norm_corner_sub
        (hz.imp (fun h => h.trans_le (by linarith)) fun h => h.trans_le (by linarith)) hl)
    refine T.notMem_routeTo_of_torus h hR1 hin hq hS h' hzp (fun t ht l hl he => ?_)
      (coe_stageTorus_of_mem h' hi' hzp)
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    have h0 : 0 < t :=
      (div_pos T.tubeRadius_pos.1 (T.tubeRadius_pos.1.trans_le hq)).trans_le ht.1
    have key : ∀ (x : ℝ) (k : ℤ), |x| < δ → x + 1 / 2 - k ≠ -(t / 4) := fun x k hx e => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      have l1 : (k : ℝ) < 1 := by linarith [ht.2]
      have l2 : (0 : ℝ) < k := by linarith
      have l1' : k < 1 := by exact_mod_cast l1
      have l2' : 0 < k := by exact_mod_cast l2
      omega
    rcases hz with hz | hz
    · refine key z.re m hz ?_
      have := congrArg Complex.re he
      simp [q, hm] at this
      linarith
    · refine key z.im n hz ?_
      have := congrArg Complex.im he
      simp [q, hn] at this
      linarith
  · have hρ' : ρ ∈ Icc 0 T.collarDepth := ⟨hρ.1, hρ.2.le.trans hδ⟩
    refine T.notMem_routeTo_of_kept h hi hR1 hin hq hq' hS (T.collarPoint_mem_kept hρ' s) ?_
      (coe_stageRim hρ' s)
    rw [norm_collarPoint s (by linarith [hρ.2])]
    linarith [hρ.2]
  · refine Or.inl (Or.inl ⟨collarPoint s δ, Or.inl (mem_sphere_zero_iff_norm.2 ?_),
      (coe_stageRim ⟨hδ0.le, hδ⟩ s).symm⟩)
    rw [norm_collarPoint s (by linarith)]

end TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace CappedBody.Radii

variable {R : B.Radii} {δ : ℝ}

theorem IsSmall.le_collarDepth_half (hs : R.IsSmall δ) (h : Bool) :
    δ ≤ (R.childDiscs h).collarDepth := by
  linarith [hs.le_depth h, R.collarDepth_le_childDiscs h, (B.child h).collarDepth_pos]

/-- **The routes in the children**: graphs with the properties asked of the routes in children
by a layout of copies. -/
theorem exists_childRoute (hs : R.IsSmall δ) (c : B.Pair × Bool) (j : B.ChildPair c) :
    ∃ S : Set (ℂ × ℂ), S.Finite ∧
      (∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ (R.childDiscs c.2).kept c.1 ∧ ‖x‖ ≤ 1 - δ) ∧
      IsCompact ((R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ j', ∀ z ∈ torusSquare, z ∈ nearCurves δ → R.childTorus c j' z ∉
        (R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ s, ∀ ρ ∈ Ico 0 δ, R.childRim c s ρ ∉
        (R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      (∀ s, R.childRim c s δ ∈
        (R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ S) ∧
      ∀ h, JoinedIn ((R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ S)
        (R.childTorus c j (torusPoint h (1 / 4) (1 / 4))) (R.childRim c 0 δ) := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ := TubedDiscs.exists_stageRoute
    (T := R.childDiscs c.2) j.2.1 j.2.2 hs.pos (hs.le_collarDepth_half c.2) (by linarith [hs.le])
  exact ⟨S, h1, h2, h3, fun j' z _ hz => h4 j'.1 j'.2.1 j'.2.2 z hz, h5, h6, h7⟩

/-- The lines at `1 / 4` of a child are continuous. -/
theorem continuous_childLine (c : B.Pair × Bool) (j : B.ChildPair c) (h : Bool) :
    Continuous fun t => R.childTorus c j (torusPoint h t (1 / 4)) :=
  TubedDiscs.continuous_quarterLine (T := R.childDiscs c.2) j.2.1 j.2.2 h

/-- The lines at `1 / 4` of a child miss its collar. -/
theorem childRim_ne_childTorus (hs : R.IsSmall δ) (c : B.Pair × Bool) (j : B.ChildPair c)
    (z : ℂ) (s : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ico 0 δ) : R.childRim c s ρ ≠ R.childTorus c j z :=
  TubedDiscs.stageRim_ne_stageTorus (T := R.childDiscs c.2) j.2.1 j.2.2
    ⟨hρ.1, hρ.2.le.trans (hs.le_collarDepth_half c.2)⟩ s z

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- **The circles of the children lie in the normal closures of their first lines.** -/
theorem rimInLines_input [T2Space M] [Finite κ] (hδ : R.IsFit δ) : (R.input hδ).RimInLines := by
  intro c a (ha : a ∈ Ioo 0 δ) γ hγ
  obtain ⟨pq, h⟩ := c
  set T := R.childDiscs h
  have hs := hδ.small
  have hda : a ≤ T.collarDepth := ha.2.le.trans (hs.le_collarDepth_half h)
  have hρ : ∀ {ρ : ℝ}, ρ ∈ Ico 0 δ → ρ ∈ Icc 0 T.collarDepth := fun hρ =>
    ⟨hρ.1, hρ.2.le.trans (hs.le_collarDepth_half h)⟩
  have ha8 : a < 1 / 8 := by linarith [ha.2, hs.le]
  have hnorm : ∀ (s : ℝ) {ρ : ℝ}, ρ ∈ Ico 0 δ → ‖collarPoint s ρ‖ = 1 - ρ := fun s ρ hρ' =>
    norm_collarPoint s (by linarith [hρ'.2, hs.le])
  refine T.loopWeight_circle (i := pq) (R := 1 - a) (by linarith) (by linarith [ha.1])
    (fun p h' _ => (TubedDiscs.norm_center_lt hda h').le) ?_ ?_ ?_ ?_
  · intro y x hx hxR he s _ ρ hρ' hy
    have this : T.toFun pq (x, 0) = T.toFun pq (collarPoint s ρ, 0) := he.trans
      ((congrArg Subtype.val hy).trans (TubedDiscs.coe_stageRim (T := T) (hρ hρ') s))
    obtain ⟨-, rfl⟩ := T.eq_of_kept hx (T.collarPoint_mem_kept (hρ hρ') s) this
    rw [hnorm s hρ'] at hxR
    linarith
  · intro y p h' hi hb s _ ρ hρ' hy
    have he' : (y : M) = T.toFun pq (collarPoint s ρ, 0) :=
      (congrArg Subtype.val hy).trans (TubedDiscs.coe_stageRim (T := T) (hρ hρ') s)
    rw [he'] at hb
    rcases hb with ⟨⟨b, t⟩, ⟨hb, ht⟩, he⟩ | ⟨z, hz, he⟩
    · obtain ⟨-, hx, -⟩ := T.eq_of_kept_tube h' (T.collarPoint_mem_kept (hρ hρ') s)
        (mem_sphere_zero_iff_norm.1 hb) ht he.symm
      have := hnorm s hρ'
      rw [hx] at this
      by_contra hlt
      linarith [norm_add_le p.1.2 b, mem_sphere_zero_iff_norm.1 hb,
        TubedDiscs.norm_center_lt hda h', not_le.1 hlt]
    · exact absurd he.symm (T.kept_ne_punctured h' (T.collarPoint_mem_kept (hρ hρ') s) hz)
  · intro p h' hi
    set q : ℂ := ⟨1 / 2, a + 1 / 2⟩
    have hq : ∀ n : ℤ, T.tubeRadius ≤ |q.im - n| := fun n => by
      refine T.tubeRadius_pos.2.2.le.trans ?_
      show 1 / 4 ≤ |a + 1 / 2 - (n : ℝ)|
      rcases le_or_gt n 0 with hn | hn
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        rw [abs_of_nonneg] <;> linarith [ha.1]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [abs_of_nonpos] <;> linarith
    have hmem : ∀ s : ℝ, T.stageTorus h' hi ⟨s, a⟩ ∈ (R.input hδ).rimDomain (pq, h) a :=
      fun s s' _ ρ hρ' he =>
        absurd he.symm (TubedDiscs.stageRim_ne_stageTorus (T := T) h' hi (hρ hρ') s' _)
    have hval : ∀ s : ℝ, (T.stageTorus h' hi ⟨s, a⟩ : M) = T.torus p (q + s, 0) := fun s => by
      have e : (⟨s, a⟩ : ℂ) + (1 + I) / 2 = q + s := by
        refine Complex.ext (by simp [q]; ring) (by simp [q])
      rw [TubedDiscs.coe_stageTorus_of_mem h' hi
        (e ▸ mem_puncturedPlane_of_le_abs_im (by simpa using hq)), e]
    have hc : Continuous fun s : ℝ => T.stageTorus h' hi ⟨s, a⟩ :=
      continuous_induced_rng.2 (Continuous.congr (f := fun s : ℝ => T.torus p (q + s, 0))
        ((T.continuous_torus_zero h').comp (by fun_prop)) fun s => (hval s).symm)
    have hp : ∀ s : ℝ, T.stageTorus h' hi ⟨s + 1, a⟩ = T.stageTorus h' hi ⟨s, a⟩ := fun s => by
      rw [show (⟨s + 1, a⟩ : ℂ) = ⟨s, a⟩ + 1 from Complex.ext (by simp) (by simp),
        TubedDiscs.stageTorus_periodic h' hi _
          (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩)]
    obtain ⟨line, hline⟩ := exists_circleMap_of_periodic
      (g := fun s : ℝ => (⟨T.stageTorus h' hi ⟨s, a⟩, hmem s⟩ :
        ↥((R.input hδ).rimDomain (pq, h) a)))
      (Continuous.subtype_mk hc hmem) fun s => Subtype.ext (hp s)
    refine ⟨line, ⟨⟨p, h', hi⟩, fun y _ => ?_⟩, q, hq, fun s => ?_⟩
    · exact (congrArg Subtype.val (hline y)).trans
        (congrArg (T.stageTorus h' hi) (show (⟨y, a⟩ : ℂ) = torusPoint false y a from rfl))
    · exact (congrArg Subtype.val (congrArg Subtype.val (hline s))).trans (hval s)
  · intro z
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), Circle.exp (2 * Real.pi * y) = z := by
      refine ⟨arg (z : ℂ) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]
        linarith [neg_pi_lt_arg (z : ℂ)]
      · rw [div_le_iff₀ (by positivity)]
        linarith [arg_le_pi (z : ℂ)]
      · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    exact ((congrArg Subtype.val (hγ y hy)).trans
      (TubedDiscs.coe_stageRim (T := T) ⟨ha.1.le, hda⟩ y)).trans
      (congrArg (fun x => T.toFun pq (x, 0)) (collarPoint_eq_mul y a))

end CappedBody.Radii

end DiscEmbedding

end
