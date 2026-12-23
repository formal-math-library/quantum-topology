/-
The lines and sheets of the three models of a simple polyhedron at their centres.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Strata
import Canon.Other.Proofs.Lemmas.Manifold.PL.LocalStructure
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The three models at their centres

The plane behind the model of a surface point is one sheet around its centre, the triple space two
marked lines in three sheets, the cone over the edges of a tetrahedron four marked lines in six
sheets.  Each has no inner point in space and contains a plane through the centre.

## Main results

* `Canon.GluingSpines.isStrata_plane`, `isStrata_tripleSpace`, `isStrata_cone`: the strata.
* `Canon.GluingSpines.exists_plane_of_kind`: a plane through a point of any kind.
* `Canon.GluingSpines.exists_cone_of_kind`: the cones have no inner point.
-/

noncomputable section

open Set Filter Topology Metric SpineModel SpinePointKinds

namespace Canon.GluingSpines

/-- The plane behind the model of a surface point. -/
def discPlane : Set (Fin 3 → ℝ) :=
  {x | x 2 = 0}

/-- The disc model is the plane cut off by the unit box. -/
theorem disc_eq_discPlane : disc = discPlane ∩ closedBall 0 1 := by
  ext x
  simp only [disc, discPlane, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, Fin.forall_fin_succ,
    Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨h, h0, h1⟩ ↦
      ⟨h, h0, h1, by rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl, h]; simp⟩,
    fun ⟨h, h0, h1, _⟩ ↦ ⟨h, h0, h1⟩⟩

/-- All points of the plane are of the disc kind. -/
theorem disc_of_discPlane (x : discPlane) : IsSpinePointOfKind discPlane disc x := by
  let f : disc → discPlane := fun z ↦
    ⟨x.1 + z.1, show (x.1 + z.1) 2 = 0 by simp [show x.1 2 = 0 from x.2, z.2.1]⟩
  refine kind_of_map isConeModel_disc f (by fun_prop)
    (fun z z' h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    (Subtype.ext (by simp [f])) (mem_of_superset (ball_mem_nhds x one_pos) fun w hw ↦ ?_)
  have hd : w.1 - x.1 ∈ disc := by
    rw [disc_eq_discPlane]
    refine ⟨by simp [discPlane, show w.1 2 = 0 from w.2, show x.1 2 = 0 from x.2], ?_⟩
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (show dist w x < 1 from hw).le
  exact ⟨⟨_, hd⟩, Subtype.ext (by simp [f])⟩

/-- A convex set that comes close to a point is connected in each ball there. -/
theorem isConnected_inter_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) {y : E} (hy : y ∈ closure S) {r : ℝ} (hr : 0 < r) :
    IsConnected (S ∩ ball y r) := by
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.1 hy r hr
  exact ⟨⟨z, hz, mem_ball'.2 hzy⟩, (hS.inter (convex_ball y r)).isPreconnected⟩

/-- A point is close to the open ray from it. -/
theorem mem_closure_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {y v : E}
    (h : ∀ a : ℝ, 0 < a → a < 1 → y + a • v ∈ S) : y ∈ closure S := by
  have hc : Continuous fun a : ℝ ↦ y + a • v := by fun_prop
  refine mem_closure_of_tendsto (f := fun a : ℝ ↦ y + a • v) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha using h a ha.1 ha.2

/-- The plane is one sheet around its centre. -/
theorem isStrata_plane :
    IsStrata discPlane 0 univ (fun _ : Empty ↦ ∅) (fun _ : Unit ↦ discPlane \ {0})
      (fun _ _ ↦ True) (fun _ ↦ True) (notDiscIn discPlane) where
  isOpen := isOpen_univ
  mem := ⟨rfl, mem_univ _⟩
  cover _ hx hne := Or.inr ⟨(), hx.1, hne⟩
  line_subset b := b.elim
  sheet_subset _ := subset_rfl
  line_inj b := b.elim
  sheet_inj _ _ _ _ _ := rfl
  line_notMem_sheet b := b.elim
  isConnected_line b := b.elim
  isConnected_sheet _ r hr := by
    let L : (Fin 2 → ℝ) → Fin 3 → ℝ := fun u ↦ ![u 0, u 1, 0]
    have hL : Continuous L := by fun_prop
    have hn : ∀ u, ‖L u‖ = ‖u‖ := fun u ↦ le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        fin_cases i
        · exact norm_le_pi_norm u 0
        · exact norm_le_pi_norm u 1
        · simp [L, norm_nonneg])
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        fin_cases i
        · exact norm_le_pi_norm (L u) 0
        · exact norm_le_pi_norm (L u) 1)
    have hS : IsConnected (sphere (0 : Fin 2 → ℝ) 1) :=
      (isPathConnected_sphere (by rw [rank_fin_fun]; exact_mod_cast one_lt_two) 0
        zero_le_one).isConnected
    have h : (discPlane \ {0}) ∩ ball 0 r =
        (fun p : (Fin 2 → ℝ) × ℝ ↦ L (p.2 • p.1)) '' (sphere 0 1 ×ˢ Ioo 0 r) := by
      ext x
      constructor
      · rintro ⟨⟨hx2, hx0⟩, hxr⟩
        have hu : L ![x 0, x 1] = x := funext fun i ↦ by
          fin_cases i <;> simp [L, show x 2 = 0 from hx2]
        have hpos : (0 : ℝ) < ‖(![x 0, x 1] : Fin 2 → ℝ)‖ := by
          rw [← hn, hu]; exact norm_pos_iff.2 hx0
        refine ⟨(‖(![x 0, x 1] : Fin 2 → ℝ)‖⁻¹ • ![x 0, x 1], ‖(![x 0, x 1] : Fin 2 → ℝ)‖),
          ⟨mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']), hpos, ?_⟩, ?_⟩
        · rw [← hn, hu]
          exact mem_ball_zero_iff.1 hxr
        · show L _ = x
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hu]
      · rintro ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩
        have hnorm : ‖L (a • u)‖ = a := by
          rw [hn, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
            Real.norm_of_nonneg ha.1.le]
        exact ⟨⟨show L (a • u) 2 = 0 by simp [L], fun h0 ↦ ha.1.ne'
          (by rw [← hnorm, show L (a • u) = 0 from h0, norm_zero])⟩,
          mem_ball_zero_iff.2 (hnorm.trans_lt ha.2)⟩
    rw [h]
    exact (hS.prod (isConnected_Ioo hr)).image _ (hL.comp (by fun_prop)).continuousOn
  sheet_nhds _ x hx := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx.2)] with z hz hz0
    exact ⟨hz, hz0⟩
  line_nhds b := b.elim
  line_closure b := b.elim
  marked_line b := b.elim
  not_marked_sheet _ _ _ h := h.2 (disc_of_discPlane _)

/-- The direction of a half of the axis of the triple space. -/
def axisSign : Bool → ℝ
  | true => 1
  | false => -1

/-- A half of the axis of the triple space. -/
def axisRay (b : Bool) : Set (Fin 3 → ℝ) :=
  {x | ∃ a : ℝ, 0 < a ∧ x = (axisSign b * a) • ![1, 0, 0]}

/-- An open sheet of the triple space. -/
def wingSheet (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {x | ∃ t s : ℝ, 0 < s ∧ x = t • ![1, 0, 0] + s • wingEnd k}

open TetrahedralCone in
/-- The points on the axis of the triple space are not of the disc kind. -/
theorem not_disc_axis (c : tripleSpace) {t : ℝ} (hc : (c : Fin 3 → ℝ) = t • ![1, 0, 0]) :
    ¬ IsSpinePointOfKind tripleSpace disc c := by
  have hshift : ∀ (u : ℝ) (x : tripleSpace), x.1 + u • ![1, 0, 0] ∈ tripleSpace :=
    fun u ⟨_, a, k, s, hs, rfl⟩ ↦ ⟨a + u, k, s, hs, by simp [add_smul]; abel⟩
  let e : tripleSpace ≃ₜ tripleSpace :=
    { toFun := fun x ↦ ⟨x.1 + t • ![1, 0, 0], hshift t x⟩
      invFun := fun x ↦ ⟨x.1 + (-t) • ![1, 0, 0], hshift (-t) x⟩
      left_inv := fun x ↦ Subtype.ext (add_assoc _ _ _ |>.trans (by rw [← add_smul]; simp))
      right_inv := fun x ↦ Subtype.ext (add_assoc _ _ _ |>.trans (by rw [← add_smul]; simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0 : (0 : Fin 3 → ℝ) ∈ tripleSpace := ⟨0, 0, 0, le_rfl, by simp⟩
  rw [show c = e ⟨0, h0⟩ from Subtype.ext (by simp [e, hc]),
    kind_openEmbedding_iff e.isOpenEmbedding isConeModel_disc]
  exact not_disc_centre rfl

open TetrahedralCone in
/-- The triple space is two marked lines in three sheets around its centre. -/
theorem isStrata_tripleSpace :
    IsStrata tripleSpace 0 univ axisRay wingSheet (fun _ _ ↦ True) (fun _ ↦ True)
      (notDiscIn tripleSpace) := by
  have hsheet : ∀ k x, x ∈ wingSheet k →
      0 < wingCoord k x ∧ ∀ l, l ≠ k → wingCoord l x = 0 := by
    rintro k x ⟨t, s, hs, rfl⟩
    exact ⟨by rw [wingCoord_wing t hs.le, if_pos rfl]; exact hs,
      fun l hl ↦ by rw [wingCoord_wing t hs.le, if_neg hl]⟩
  have hray : ∀ b x, x ∈ axisRay b →
      (∀ l, wingCoord l x = 0) ∧ 0 < axisSign b * x 0 ∧ x ∈ tripleSpace := by
    rintro b x ⟨a, ha, rfl⟩
    exact ⟨fun l ↦ by fin_cases l <;> simp [wingCoord],
      by cases b <;> simp [axisSign, ha], axisSign b * a, 0, 0, le_rfl, by simp⟩
  refine
    { isOpen := isOpen_univ
      mem := ⟨⟨0, 0, 0, le_rfl, by simp⟩, mem_univ _⟩
      cover := ?_
      line_subset := fun b x hx ↦ ⟨(hray b x hx).2.2, fun h ↦ by
        have := (hray b x hx).2.1
        simp [show x = 0 from h] at this⟩
      sheet_subset := fun k x hx ↦ ⟨?_, fun h ↦ by
        have := (hsheet k x hx).1
        rw [show x = 0 from h] at this
        fin_cases k <;> simp [wingCoord] at this⟩
      line_inj := fun b b' x hx hx' ↦ by
        have h1 := (hray b x hx).2.1
        have h2 := (hray b' x hx').2.1
        cases b <;> cases b' <;> simp [axisSign] at h1 h2 ⊢ <;> linarith
      sheet_inj := fun k k' x hx hx' ↦ by_contra fun h ↦
        (hsheet k' x hx').1.ne' ((hsheet k x hx).2 k' (Ne.symm h))
      line_notMem_sheet := fun b k x hx hx' ↦ (hsheet k x hx').1.ne' ((hray b x hx).1 k)
      isConnected_line := fun b r hr ↦ isConnected_inter_ball (S := axisRay b) ?_
        (mem_closure_ray (v := axisSign b • ![1, 0, 0])
          fun a ha _ ↦ ⟨a, ha, by rw [zero_add, smul_smul, mul_comm]⟩) hr
      isConnected_sheet := fun k r hr ↦ isConnected_inter_ball (S := wingSheet k) ?_
        (mem_closure_ray (v := wingEnd k) fun a ha _ ↦ ⟨0, a, ha, by simp⟩) hr
      sheet_nhds := fun k x hx ↦ ?_
      line_nhds := fun b x hx ↦ ?_
      line_closure := ?_
      marked_line := fun b x hx ↦ iff_of_true ?_ trivial
      not_marked_sheet := ?_ }
  · rintro x ⟨⟨t, k, s, hs, rfl⟩, -⟩ hne
    rcases hs.eq_or_lt with rfl | hs'
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact Or.inl ⟨false, -t, by linarith, by simp [axisSign]⟩
      · exact absurd (by simp) hne
      · exact Or.inl ⟨true, t, ht, by simp [axisSign]⟩
    · exact Or.inr ⟨k, t, s, hs', rfl⟩
  · obtain ⟨t, s, hs, rfl⟩ := hx
    exact ⟨t, k, s, hs.le, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ p q hp hq hpq
    refine ⟨p * a + q * c, ?_, ?_⟩
    · rcases hp.eq_or_lt with rfl | hp'
      · simpa [show q = 1 by linarith] using hc
      · nlinarith [mul_pos hp' ha, mul_nonneg hq hc.le]
    · rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
  · rintro _ ⟨t, s, hs, rfl⟩ _ ⟨t', s', hs', rfl⟩ p q hp hq hpq
    refine ⟨p * t + q * t', p * s + q * s', ?_, by module⟩
    rcases hp.eq_or_lt with rfl | hp'
    · simpa [show q = 1 by linarith] using hs'
    · nlinarith [mul_pos hp' hs, mul_nonneg hq hs'.le]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (continuous_wingCoord k)).mem_nhds (hsheet k x hx).1)]
      with z ⟨t, l, s, hs, hz⟩ hpos
    have hpos' : 0 < wingCoord k z := hpos
    rw [hz, wingCoord_wing t hs] at hpos'
    by_cases hlk : k = l
    · subst hlk
      rw [if_pos rfl] at hpos'
      exact ⟨t, s, hpos', hz⟩
    · simp [hlk] at hpos'
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0))).mem_nhds
        (hray b x hx).2.1)] with z ⟨t, l, s, hs, hz⟩ hpos
    rcases hs.eq_or_lt with rfl | hs'
    · have hz' : z = t • ![1, 0, 0] := hz.trans (by simp)
      have hpos' : 0 < axisSign b * z 0 := hpos
      refine Or.inl ⟨axisSign b * z 0, hpos', hz'.trans ?_⟩
      rw [hz']
      cases b <;> simp [axisSign]
    · exact Or.inr ⟨l, trivial, t, s, hs', hz⟩
  · rintro b k - x ⟨a, ha, rfl⟩
    exact mem_closure_ray (v := wingEnd k) fun c hc _ ↦ ⟨_, c, hc, rfl⟩
  · obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨(hray b x ⟨a, ha, hxa⟩).2.2, not_disc_axis _ hxa⟩
  · rintro k x ⟨t, s, hs, rfl⟩ ⟨hx, h⟩
    exact h (disc_off_axis ⟨_, hx⟩ hs rfl)

/-- An open ray of the cone over the edges of a tetrahedron. -/
def cornerRay (i : Fin 4) : Set (Fin 3 → ℝ) :=
  {x | ∃ a : ℝ, 0 < a ∧ x = a • tetrahedronCorner i}

/-- An open sheet of the cone over the edges of a tetrahedron. -/
def cornerSheet (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : Set (Fin 3 → ℝ) :=
  {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    x = a • tetrahedronCorner p.1.1 + b • tetrahedronCorner p.1.2}

open TetrahedralCone in
/-- The cone over the edges of a tetrahedron is four marked lines in six sheets around its
apex. -/
theorem isStrata_cone :
    IsStrata space 0 univ cornerRay cornerSheet (fun i p ↦ i = p.1.1 ∨ i = p.1.2) (fun _ ↦ True)
      (notDiscIn space) := by
  have hsheet : ∀ p x, x ∈ cornerSheet p →
      x ∈ space ∧ 0 < weight p.1.1 x ∧ 0 < weight p.1.2 x := by
    rintro p x ⟨a, b, ha, hb, rfl⟩
    refine ⟨⟨_, _, p.2.ne, a, b, ha.le, hb.le, rfl⟩, ?_, ?_⟩
    · rw [weight_combination p.2.ne ha.le hb.le, if_pos rfl, if_neg p.2.ne]; linarith
    · rw [weight_combination p.2.ne ha.le hb.le, if_neg p.2.ne', if_pos rfl]; linarith
  have hray : ∀ i x, x ∈ cornerRay i →
      x ∈ space ∧ 0 < weight i x ∧ ∀ l, l ≠ i → weight l x = 0 := by
    rintro i x ⟨a, ha, rfl⟩
    exact ⟨smul_corner_mem ha.le i, by rw [weight_smul ha.le, if_pos rfl]; exact ha,
      fun l hl ↦ by rw [weight_smul ha.le, if_neg hl]⟩
  have hw0 : ∀ i : Fin 4, weight i (0 : Fin 3 → ℝ) = 0 := fun i ↦ by simp [weight]
  have hcov : ∀ x ∈ space, x ≠ 0 → (∃ i, x ∈ cornerRay i) ∨ ∃ p, x ∈ cornerSheet p := by
    intro x hx hne
    obtain ⟨i, j, hij, hi, hj, -, hxe⟩ := exists_eq_weight hx
    rcases hi.eq_or_lt with hi | hi <;> rcases hj.eq_or_lt with hj | hj
    · exact absurd (hxe.trans (by simp [← hi, ← hj])) hne
    · exact Or.inl ⟨j, _, hj, hxe.trans (by simp [← hi])⟩
    · exact Or.inl ⟨i, _, hi, hxe.trans (by simp [← hj])⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inr ⟨⟨(i, j), h⟩, _, _, hi, hj, hxe⟩
      · exact Or.inr ⟨⟨(j, i), h⟩, _, _, hj, hi, hxe.trans (add_comm _ _)⟩
  have hcase : ∀ (i j : Fin 4) (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) x, i ≠ j →
      0 < weight i x → 0 < weight j x → x ∈ cornerSheet p → i = p.1.1 ∨ i = p.1.2 := by
    rintro i j p x - hi - ⟨a, b, ha, hb, rfl⟩
    by_contra hno
    push Not at hno
    rw [weight_combination p.2.ne ha.le hb.le, if_neg hno.1, if_neg hno.2] at hi
    linarith
  refine
    { isOpen := isOpen_univ
      mem := ⟨by simpa using smul_corner_mem le_rfl 0, mem_univ _⟩
      cover := fun x hx hne ↦ hcov x hx.1 hne
      line_subset := fun i x hx ↦ ⟨(hray i x hx).1, fun h ↦ by
        have := (hray i x hx).2.1
        rw [show x = 0 from h, hw0] at this
        exact lt_irrefl _ this⟩
      sheet_subset := fun p x hx ↦ ⟨(hsheet p x hx).1, fun h ↦ by
        have := (hsheet p x hx).2.1
        rw [show x = 0 from h, hw0] at this
        exact lt_irrefl _ this⟩
      line_inj := fun i i' x hx hx' ↦ by_contra fun h ↦
        (hray i' x hx').2.1.ne' ((hray i x hx).2.2 i' (Ne.symm h))
      sheet_inj := fun p p' x hx hx' ↦ by
        obtain ⟨-, h1, h2⟩ := hsheet p x hx
        have e1 := hcase _ _ p' x p.2.ne h1 h2 hx'
        have e2 := hcase _ _ p' x p.2.ne' h2 h1 hx'
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · exact absurd (e1.trans e2.symm) p.2.ne
        · exact Subtype.ext (Prod.ext e1 e2)
        · exact absurd (e1 ▸ e2 ▸ p.2 : p'.1.2 < p'.1.1) (not_lt.2 p'.2.le)
        · exact absurd (e1.trans e2.symm) p.2.ne
      line_notMem_sheet := fun i p x hx hx' ↦ by
        obtain ⟨-, h1, h2⟩ := hsheet p x hx'
        rcases eq_or_ne p.1.1 i with h | h
        · exact h2.ne' ((hray i x hx).2.2 _ (h ▸ p.2.ne'))
        · exact h1.ne' ((hray i x hx).2.2 _ h)
      isConnected_line := fun i r hr ↦ isConnected_inter_ball (S := cornerRay i) ?_
        (mem_closure_ray (v := tetrahedronCorner i) fun a ha _ ↦ ⟨a, ha, by simp⟩) hr
      isConnected_sheet := fun p r hr ↦ isConnected_inter_ball (S := cornerSheet p) ?_
        (mem_closure_ray (v := tetrahedronCorner p.1.1 + tetrahedronCorner p.1.2)
          fun a ha _ ↦ ⟨a, a, ha, ha, by simp⟩) hr
      sheet_nhds := fun p x hx ↦ ?_
      line_nhds := fun i x hx ↦ ?_
      line_closure := ?_
      marked_line := fun i x hx ↦ iff_of_true ?_ trivial
      not_marked_sheet := ?_ }
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ p q hp hq hpq
    refine ⟨p * a + q * c, ?_, by module⟩
    rcases hp.eq_or_lt with rfl | hp'
    · simpa [show q = 1 by linarith] using hc
    · nlinarith [mul_pos hp' ha, mul_nonneg hq hc.le]
  · rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ s t hs ht hst
    refine ⟨s * a + t * a', s * b + t * b', ?_, ?_, by module⟩ <;>
      rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using ha'
    · nlinarith [mul_pos hs' ha, mul_nonneg ht ha'.le]
    · simpa [show t = 1 by linarith] using hb'
    · nlinarith [mul_pos hs' hb, mul_nonneg ht hb'.le]
  · obtain ⟨-, h1, h2⟩ := hsheet p x hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((isOpen_lt continuous_const (continuous_weight p.1.1)).inter
        (isOpen_lt continuous_const (continuous_weight p.1.2))).mem_nhds ⟨h1, h2⟩)]
      with z hz ⟨hz1, hz2⟩
    exact ⟨_, _, hz1, hz2, eq_combination hz p.2.ne fun k hk hk' ↦
      weight_eq_zero hz p.2.ne hz1 hz2 hk hk'⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (continuous_weight i)).mem_nhds (hray i x hx).2.1)]
      with z hz hpos
    have hpos' : 0 < weight i z := hpos
    rcases hcov z hz (fun h ↦ by rw [h, hw0] at hpos'; exact lt_irrefl _ hpos') with
      ⟨j, hj⟩ | ⟨p, hp⟩
    · by_cases hji : i = j
      · exact Or.inl (hji ▸ hj)
      · exact absurd ((hray j z hj).2.2 i hji) hpos'.ne'
    · refine Or.inr ⟨p, ?_, hp⟩
      obtain ⟨-, h1, h2⟩ := hsheet p z hp
      by_cases h : i = p.1.1
      · exact Or.inl h
      · exact hcase i p.1.1 p z h hpos' h1 hp
  · rintro i p hip x ⟨a, ha, rfl⟩
    rcases hip with rfl | rfl
    · exact mem_closure_ray (v := tetrahedronCorner p.1.2) fun c hc _ ↦ ⟨a, c, ha, hc, rfl⟩
    · exact mem_closure_ray (v := tetrahedronCorner p.1.1)
        fun c hc _ ↦ ⟨c, a, hc, ha, add_comm _ _⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨smul_corner_mem ha.le i, not_disc_onRay ha.le i⟩
  · rintro p x hx ⟨hxs, h⟩
    obtain ⟨-, h1, h2⟩ := hsheet p x hx
    exact h (disc_of_pos ⟨x, hxs⟩ p.2.ne h1 h2)

/-- A set in finitely many planes through `0` has no inner point in space. -/
theorem interior_eq_empty_of_planes {κ : Type*} [Finite κ] {C : Set (Fin 3 → ℝ)}
    (u v : κ → Fin 3 → ℝ) (hC : ∀ x ∈ C, ∃ k, ∃ a b : ℝ, x = a • u k + b • v k) :
    interior C = ∅ := by
  let P : κ → Submodule ℝ (Fin 3 → ℝ) := fun k ↦ Submodule.span ℝ {u k, v k}
  have hP : ∀ k, interior (P k : Set (Fin 3 → ℝ)) = ∅ := fun k ↦ by
    by_contra h
    have htop := (P k).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 h)
    have hle : Module.finrank ℝ (P k) ≤ 2 := by
      classical
      refine (finrank_span_le_card (R := ℝ) ({u k, v k} : Set (Fin 3 → ℝ))).trans ?_
      simp only [toFinset_insert, toFinset_singleton]
      exact Finset.card_insert_le _ _
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    omega
  refine subset_empty_iff.1 ((interior_mono (t := ⋃ k ∈ (univ : Set κ), (P k : Set _))
    fun x hx ↦ ?_).trans (subset_of_eq (Canon.interior_biUnion_eq_empty finite_univ
      (fun k _ ↦ (P k).closed_of_finiteDimensional) fun k _ ↦ hP k)))
  obtain ⟨k, a, b, rfl⟩ := hC x hx
  exact mem_biUnion (mem_univ k) (add_mem
    (Submodule.smul_mem _ a (Submodule.subset_span (mem_insert _ _)))
    (Submodule.smul_mem _ b (Submodule.subset_span (mem_insert_of_mem _ rfl))))

/-- A point of a kind has a cone without inner points behind its model, with a plane through
the centre. -/
theorem exists_cone_of_kind {X : Type*} [TopologicalSpace X] {x : X}
    (h : IsSpinePointOfKind X disc x ∨ IsSpinePointOfKind X tripleLine x ∨
      IsSpinePointOfKind X vertexCone x) :
    ∃ m C, IsConeModel m ∧ m = C ∩ closedBall 0 1 ∧ IsSpinePointOfKind X m x ∧
      interior C = ∅ ∧ ∃ P : (Fin 2 → ℝ) → Fin 3 → ℝ,
        Continuous P ∧ Function.Injective P ∧ P 0 = 0 ∧ ∀ u, P u ∈ C := by
  rcases h with h | h | h
  · refine ⟨disc, discPlane, isConeModel_disc, disc_eq_discPlane, h, ?_,
      fun u ↦ ![u 0, u 1, 0], by fun_prop,
      fun u v e ↦ funext fun i ↦ ?_, by ext i; fin_cases i <;> rfl, fun u ↦ rfl⟩
    · refine interior_eq_empty_of_planes (κ := Unit) (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![0, 1, 0])
        fun x hx ↦ ⟨(), x 0, x 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [show x 2 = 0 from hx]
    · fin_cases i
      · simpa using congrFun e 0
      · simpa using congrFun e 1
  · refine ⟨tripleLine, TetrahedralCone.tripleSpace, TetrahedralCone.isConeModel_tripleLine,
      TetrahedralCone.tripleLine_eq, h, ?_,
      fun u ↦ ![u 0, max (u 1) 0, max (-u 1) 0], by fun_prop, fun u v e ↦ funext fun i ↦ ?_,
      by ext i; fin_cases i <;> simp, fun u ↦ ?_⟩
    · exact interior_eq_empty_of_planes (κ := Fin 3) (fun _ ↦ ![1, 0, 0]) wingEnd
        fun x ⟨t, k, s, _, hx⟩ ↦ ⟨k, t, s, hx⟩
    · fin_cases i
      · simpa using congrFun e 0
      · have h1 : max (u 1) 0 = max (v 1) 0 := by simpa using congrFun e 1
        have h2 : max (-u 1) 0 = max (-v 1) 0 := by simpa using congrFun e 2
        show u 1 = v 1
        rw [← max_zero_sub_max_neg_zero_eq_self (u 1), h1, h2,
          max_zero_sub_max_neg_zero_eq_self]
    · rcases le_total 0 (u 1) with h' | h'
      · exact ⟨u 0, 0, u 1, h', funext fun i ↦ by fin_cases i <;> simp [wingEnd, h']⟩
      · exact ⟨u 0, 1, -u 1, by linarith, funext fun i ↦ by fin_cases i <;> simp [wingEnd, h']⟩
  · refine ⟨vertexCone, TetrahedralCone.space, TetrahedralCone.isConeModel_vertexCone,
      TetrahedralCone.vertexCone_eq, h, ?_, TetrahedralCone.plane,
      by unfold TetrahedralCone.plane; fun_prop, fun u v e ↦ funext fun i ↦ ?_,
      by ext i; fin_cases i <;> simp [TetrahedralCone.plane], TetrahedralCone.plane_mem⟩
    · exact interior_eq_empty_of_planes (κ := Fin 4 × Fin 4) (fun p ↦ tetrahedronCorner p.1)
        (fun p ↦ tetrahedronCorner p.2)
        fun x ⟨i, j, _, a, b, _, _, hx⟩ ↦ ⟨(i, j), a, b, hx⟩
    · fin_cases i
      · exact congrFun e 0
      · exact congrFun e 2

/-- Through a point of any kind passes a plane. -/
theorem exists_plane_of_kind {E : Type*} [NormedAddCommGroup E] {Q : Set E} {y : Q}
    (h : IsSpinePointOfKind Q disc y ∨ IsSpinePointOfKind Q tripleLine y ∨
      IsSpinePointOfKind Q vertexCone y) :
    ∃ (Ω : Set (Fin 2 → ℝ)) (p : (Fin 2 → ℝ) → E), IsOpen Ω ∧ 0 ∈ Ω ∧ ContinuousOn p Ω ∧
      InjOn p Ω ∧ p 0 = y ∧ ∀ u ∈ Ω, p u ∈ Q := by
  obtain ⟨m, C, hm, hmC, hk, -, P, hP, hPi, hP0, hPC⟩ := exists_cone_of_kind h
  obtain ⟨U, U', φ, ψ, hg⟩ := exists_isGerm_of_kind hm hmC hk
  have h0 : P 0 ∈ C ∩ U' := by
    rw [hP0]; exact hg.symm.mem
  have hmem : ∀ u ∈ P ⁻¹' U', P u ∈ C ∩ U' := fun u hu ↦ ⟨hPC u, hu⟩
  refine ⟨P ⁻¹' U', ψ ∘ P, hg.isOpen'.preimage hP, h0.2,
    hg.continuousOn'.comp hP.continuousOn hmem, fun u hu v hv e ↦ hPi ?_, ?_,
    fun u hu ↦ (hg.mapsTo' (hmem u hu)).1⟩
  · rw [← hg.right_inv _ (hmem u hu), ← hg.right_inv _ (hmem v hv)]
    exact congrArg φ e
  · show ψ (P 0) = y
    rw [hP0]
    exact hg.symm.map_self

end Canon.GluingSpines
