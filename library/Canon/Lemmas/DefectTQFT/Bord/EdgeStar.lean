/-
The stars of the edges of labelled complexes with circles as links.
-/
import Canon.Lemmas.DefectTQFT.Bord.Framed
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# Stars of edges

The points near an edge with a circle as link form a solid cylinder around the edge.

## Main results

* `DefectTQFT.StratifiedComplex.edgeRay`: the points of the star of an edge.
* `DefectTQFT.StratifiedComplex.exists_edgeCylinder`: the solid cylinder.
* `DefectTQFT.StratifiedComplex.isStandardAt_of_edgeRay`: maps that are standard near the midpoint
  of an edge.
-/

open Set Topology Function Metric
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b a' b' : ℕ}

/-- The point at height `r` on the segment from the point at `s` of the edge from `a` to `b` towards
the point `z`. -/
def edgeRay (a b : ℕ) (s r : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  (1 - r) • ((1 - s) • Pi.single a 1 + s • Pi.single b 1) + r • z

theorem edgeRay_swap (a b : ℕ) (s r : ℝ) (z : ℕ → ℝ) :
    edgeRay b a (1 - s) r z = edgeRay a b s r z := by
  rw [edgeRay, edgeRay, sub_sub_cancel, add_comm ((1 - s) • _)]

theorem edgeRay_eq_ray (a b : ℕ) (t ρ : ℝ) (z : ℕ → ℝ) (h : t * ρ ≠ 1) :
    ray a t (ray b ρ z) = edgeRay a b (t * (1 - ρ) / (1 - t * ρ)) (t * ρ) z := by
  have h' : 1 - t * ρ ≠ 0 := sub_ne_zero.2 h.symm
  simp only [ray, edgeRay, smul_add, smul_smul, ← add_assoc]
  congr 3
  · field_simp
    ring
  · field_simp

theorem mem_faces_link_link {u : Finset ℕ} : u ∈ ((P.link a).link b).faces ↔
    a ≠ b ∧ a ∉ u ∧ b ∉ u ∧ u.Nonempty ∧ insert a (insert b u) ∈ P.faces := by
  rw [mem_faces_link, mem_faces_link, Finset.mem_insert, not_or]
  exact ⟨fun ⟨h1, h2, ⟨h3, h4⟩, _, h5⟩ => ⟨h3, h4, h1, h2, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h3, h4, ⟨h1, h2⟩, Finset.insert_nonempty _ _, h5⟩⟩

theorem apply_left_of_link (z : ((P.link a).link b).Space) : z.1 a = 0 :=
  eq_zero_of_support_subset z subset_rfl (mem_faces_link_link.1 z.2.2.2.1).2.1

theorem edgeRay_left (hab : a ≠ b) (s r : ℝ) (z : ((P.link a).link b).Space) :
    edgeRay a b s r z.1 a = (1 - r) * (1 - s) := by
  simp [edgeRay, apply_left_of_link z, hab]

theorem edgeRay_right (hab : a ≠ b) (s r : ℝ) (z : ((P.link a).link b).Space) :
    edgeRay a b s r z.1 b = (1 - r) * s := by
  simp [edgeRay, apply_eq_zero_of_link z, hab.symm]

theorem edgeRay_of_ne {k : ℕ} (ha : k ≠ a) (hb : k ≠ b) (s r : ℝ) (z : ℕ → ℝ) :
    edgeRay a b s r z k = r * z k := by
  simp [edgeRay, ha, hb]

theorem edgeRay_mem_points (z : ((P.link a).link b).Space) {s r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) : edgeRay a b s r z.1 ∈ P.points := by
  obtain ⟨hab, ha, hb, -, hf⟩ := mem_faces_link_link.1 z.2.2.2.1
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine mem_points_of_mem_faces hf (fun k => ?_) (fun k hk => ?_) ?_
  · by_cases h : k = a
    · subst h
      rw [edgeRay_left hab]
      exact mul_nonneg hr' (sub_nonneg.2 hs.2)
    by_cases h' : k = b
    · subst h'
      rw [edgeRay_right hab]
      exact mul_nonneg hr' hs.1
    · rw [edgeRay_of_ne h h']
      exact mul_nonneg hr.1 (z.2.1 k)
  · simp only [Finset.mem_insert, not_or] at hk
    rw [edgeRay_of_ne hk.1 hk.2.1, eq_zero_of_support_subset z subset_rfl hk.2.2, mul_zero]
  · have h1 := sum_eq_one _ z (s := ((P.link a).link b).support z.1) (Finset.filter_subset _ _)
      subset_rfl
    rw [Finset.sum_insert (by simp [hab, ha]), Finset.sum_insert hb, edgeRay_left hab,
      edgeRay_right hab, Finset.sum_congr rfl fun k hk => edgeRay_of_ne (ne_of_mem_of_not_mem hk ha)
        (ne_of_mem_of_not_mem hk hb) s r z.1, ← Finset.mul_sum, h1]
    ring

theorem edgeRay_injective {z z' : ((P.link a).link b).Space} {s r s' r' : ℝ}
    (hr : r < 1) (h : edgeRay a b s r z.1 = edgeRay a b s' r' z'.1) :
    s = s' ∧ r = r' ∧ (r = 0 ∨ z = z') := by
  obtain ⟨hab, -⟩ := mem_faces_link_link.1 z.2.2.2.1
  have h1 := congrFun h a
  have h2 := congrFun h b
  rw [edgeRay_left hab, edgeRay_left hab] at h1
  rw [edgeRay_right hab, edgeRay_right hab] at h2
  obtain rfl : r = r' := by linarith
  refine ⟨mul_left_cancel₀ (sub_pos.2 hr).ne' h2, rfl, or_iff_not_imp_left.2 fun h0 =>
    Subtype.ext (funext fun k => ?_)⟩
  by_cases ha : k = a
  · rw [ha, apply_left_of_link, apply_left_of_link]
  by_cases hb : k = b
  · rw [hb, apply_eq_zero_of_link, apply_eq_zero_of_link]
  have h3 := congrFun h k
  rw [edgeRay_of_ne ha hb, edgeRay_of_ne ha hb] at h3
  exact mul_left_cancel₀ h0 h3

theorem exists_eq_edgeRay (hab : a ≠ b) [Nonempty ((P.link a).link b).Space] (x : P.Space)
    (ha : x.1 a ≠ 0) (hb : x.1 b ≠ 0) :
    ∃ (z : ((P.link a).link b).Space) (s r : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ r ∧
      r = 1 - (x.1 a + x.1 b) ∧ x.1 = edgeRay a b s r z.1 := by
  classical
  have hma := (ne_zero_iff_mem_support x a).1 ha
  have hmb := (ne_zero_iff_mem_support x b).1 hb
  set u := ((P.support x.1).erase a).erase b with hu
  have hau : a ∉ u := by simp [hu]
  have hbu : b ∉ u := by simp [hu]
  have hxu : insert a (insert b u) = P.support x.1 := by
    rw [hu, Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hmb⟩), Finset.insert_erase hma]
  have hsum : x.1 a + (x.1 b + ∑ k ∈ u, x.1 k) = 1 := by
    rw [← Finset.sum_insert hbu, ← Finset.sum_insert (by simp [hab, hau]), hxu]
    exact sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl
  have hu0 : ∀ k, k ≠ a → k ≠ b → k ∉ u → x.1 k = 0 := fun k h1 h2 h3 =>
    eq_zero_of_support_subset x subset_rfl (by rw [← hxu]; simp [h1, h2, h3])
  have h0a := (x.2.1 a).lt_of_ne' ha
  have h0b := (x.2.1 b).lt_of_ne' hb
  have hab0 := add_pos h0a h0b
  have hs : x.1 b / (x.1 a + x.1 b) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos h0b hab0, (div_lt_one hab0).2 (by linarith)⟩
  have hr0 : 0 ≤ 1 - (x.1 a + x.1 b) := by
    have := Finset.sum_nonneg (s := u) fun k _ => x.2.1 k
    linarith
  have key (z : ((P.link a).link b).Space)
      (hz : ∀ k, k ≠ a → k ≠ b → (1 - (x.1 a + x.1 b)) * z.1 k = x.1 k) :
      x.1 = edgeRay a b (x.1 b / (x.1 a + x.1 b)) (1 - (x.1 a + x.1 b)) z.1 := funext fun k => by
    by_cases h : k = a
    · rw [h, edgeRay_left hab]
      field_simp
      ring
    by_cases h' : k = b
    · rw [h', edgeRay_right hab]
      field_simp
      ring
    · rw [edgeRay_of_ne h h', hz k h h']
  rcases u.eq_empty_or_nonempty with he | hne
  · have h1 : x.1 a + x.1 b = 1 := by simpa [he] using hsum
    obtain ⟨z⟩ := ‹Nonempty ((P.link a).link b).Space›
    exact ⟨z, _, _, hs, hr0, rfl, key z fun k h h' => by
      rw [hu0 k h h' (by simp [he]), h1, sub_self, zero_mul]⟩
  · have huf : u ∈ ((P.link a).link b).faces :=
      mem_faces_link_link.2 ⟨hab, hau, hbu, hne, hxu ▸ x.2.2.2.1⟩
    have hr : 0 < 1 - (x.1 a + x.1 b) := by
      have := Finset.sum_pos (fun k hk => (x.2.1 k).lt_of_ne' ((ne_zero_iff_mem_support x k).2
        (hxu ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)))) hne
      linarith
    have hz : (fun k => if k ∈ u then (1 - (x.1 a + x.1 b))⁻¹ * x.1 k else 0) ∈
        ((P.link a).link b).points := by
      refine mem_points_of_mem_faces huf (fun k => ?_) (fun k hk => if_neg hk) ?_
      · split_ifs
        · exact mul_nonneg (inv_nonneg.2 hr.le) (x.2.1 k)
        · exact le_rfl
      · rw [Finset.sum_congr rfl fun k hk => if_pos hk, ← Finset.mul_sum,
          show ∑ k ∈ u, x.1 k = 1 - (x.1 a + x.1 b) by linarith, inv_mul_cancel₀ hr.ne']
    refine ⟨⟨_, hz⟩, _, _, hs, hr0, rfl, key _ fun k h h' => ?_⟩
    simp only
    split_ifs with hk
    · exact mul_inv_cancel_left₀ hr.ne' _
    · rw [mul_zero, hu0 k h h' hk]

theorem support_edgeRay (z : ((P.link a).link b).Space) {s r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (x : P.Space)
    (hx : x.1 = edgeRay a b s r z.1) :
    P.support x.1 = insert a (insert b (((P.link a).link b).support z.1)) := by
  obtain ⟨hab, ha, hb, -, hf⟩ := mem_faces_link_link.1 z.2.2.2.1
  have hr' := (sub_pos.2 hr.2).ne'
  ext k
  rw [← ne_zero_iff_mem_support, Finset.mem_insert, Finset.mem_insert, ← ne_zero_iff_mem_support,
    hx]
  by_cases h : k = a
  · subst h
    simp [edgeRay_left hab, hr', (sub_pos.2 hs.2).ne']
  by_cases h' : k = b
  · subst h'
    simp [edgeRay_right hab, hr', hs.1.ne']
  · simp [edgeRay_of_ne h h', h, h', hr.1.ne']

theorem labelAt_edgeRay (z : ((P.link a).link b).Space) {s r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (x : P.Space)
    (hx : x.1 = edgeRay a b s r z.1) : P.labelAt x = ((P.link a).link b).labelAt z := by
  rw [labelAt, support_edgeRay z hs hr x hx, labelAt, label_link_of_mem z.2.2.2.1,
    label_link_of_mem (mem_faces_link.1 z.2.2.2.1).2.2]

/-- Polar coordinates of a disc. -/
theorem exists_smul_eq {X : Type*} {α : X → ℂ} (hr : range α = sphere 0 1)
    (w : closedBall (0 : ℂ) 1) :
    ∃ (z : X) (r : I), (r : ℝ) = ‖(w : ℂ)‖ ∧ (w : ℂ) = (r : ℝ) • α z := by
  have hw := mem_closedBall_zero_iff.1 w.2
  obtain ⟨z, hz⟩ : ∃ z, (w : ℂ) = ‖(w : ℂ)‖ • α z := by
    rcases eq_or_ne (w : ℂ) 0 with h0 | h0
    · obtain ⟨z, -⟩ := hr.superset (mem_sphere_zero_iff_norm.2 (norm_one (α := ℂ)))
      exact ⟨z, by rw [h0, norm_zero, zero_smul]⟩
    · have h1 := norm_ne_zero_iff.2 h0
      obtain ⟨z, hz⟩ := hr.superset (show ‖(w : ℂ)‖⁻¹ • (w : ℂ) ∈ sphere (0 : ℂ) 1 by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1])
      exact ⟨z, by rw [hz, smul_inv_smul₀ h1]⟩
  exact ⟨z, ⟨_, norm_nonneg _, hw⟩, rfl, hz⟩

/-- **The star of an edge with a circle as link**: the points near the edge form a solid cylinder
around it. -/
theorem exists_edgeCylinder {α : ((P.link a).link b).Space → ℂ} (hα : Continuous α)
    (hi : Injective α) (hr : range α = sphere 0 1) (hab : a ≠ b) :
    ∃ e : closedBall (0 : ℂ) 1 × I → P.Space, Continuous e ∧ Injective e ∧
      (∀ z (r : I) w, (w.1 : ℂ) = (r : ℝ) • α z → (e w).1 = edgeRay a b w.2 (r / 4) z.1) ∧
      e '' {w | ‖(w.1 : ℂ)‖ < 1 ∧ w.2 ≠ 0 ∧ w.2 ≠ 1} =
        {x | 3 / 4 < x.1 a + x.1 b ∧ x.1 a ≠ 0 ∧ x.1 b ≠ 0} := by
  have hα1 (z) : ‖α z‖ = 1 := mem_sphere_zero_iff_norm.1 (hr ▸ mem_range_self z)
  have hn (z) (r : I) : ‖(r : ℝ) • α z‖ = r := by
    rw [norm_smul, hα1, mul_one, Real.norm_of_nonneg r.2.1]
  have : Nonempty ((P.link a).link b).Space := by
    obtain ⟨z, -⟩ := hr.superset (mem_sphere_zero_iff_norm.2 (norm_one (α := ℂ)))
    exact ⟨z⟩
  have h4 (r : I) : (r / 4 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg r.2.1 zero_le_four, by linarith [r.2.2]⟩
  let p (k : ((P.link a).link b).Space × I × I) : closedBall (0 : ℂ) 1 × I :=
    (⟨(k.2.1 : ℝ) • α k.1, mem_closedBall_zero_iff.2 ((hn _ _).trans_le k.2.1.2.2)⟩, k.2.2)
  let q (k : ((P.link a).link b).Space × I × I) : P.Space :=
    ⟨edgeRay a b k.2.2 (k.2.1 / 4) k.1.1, edgeRay_mem_points k.1 k.2.2.2 (h4 _)⟩
  have hp : Continuous p := .prodMk (.subtype_mk (by fun_prop) _) (by fun_prop)
  have hq : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    unfold edgeRay
    fun_prop
  have hpq (k k') : p k = p k' ↔ q k = q k' := by
    obtain ⟨z, r, s⟩ := k
    obtain ⟨z', r', s'⟩ := k'
    constructor
    · intro h
      obtain rfl : s = s' := congrArg Prod.snd h
      have h1 : (r : ℝ) • α z = (r' : ℝ) • α z' := congrArg (fun w => (w.1 : ℂ)) h
      obtain rfl : r = r' := Subtype.ext (by rw [← hn z r, h1, hn])
      rcases eq_or_ne (r : ℝ) 0 with h0 | h0
      · exact Subtype.ext (by simp [q, edgeRay, h0])
      · rw [hi (smul_right_injective ℂ h0 h1)]
    · intro h
      obtain ⟨h1, h2, h3⟩ := edgeRay_injective (by linarith [r.2.2]) (congrArg Subtype.val h)
      obtain rfl : s = s' := Subtype.ext h1
      obtain rfl : r = r' := Subtype.ext (by linarith)
      refine Prod.ext (Subtype.ext ?_) rfl
      rcases h3 with h3 | rfl
      · simp [p, show (r : ℝ) = 0 by linarith]
      · rfl
  have hps : Surjective p := fun w => by
    obtain ⟨z, r, -, hz⟩ := exists_smul_eq hr w.1
    exact ⟨(z, r, w.2), Prod.ext (Subtype.ext hz.symm) rfl⟩
  obtain ⟨he, hqe⟩ := Topology.continuous_comp_surjInv hp hq hps fun k k' => (hpq k k').1
  refine ⟨q ∘ surjInv hps, he, fun w w' h => ?_, fun z r w hw => ?_, ?_⟩
  · rw [← surjInv_eq hps w, ← surjInv_eq hps w']
    exact (hpq _ _).2 h
  · have hw' : p (z, r, w.2) = w := Prod.ext (Subtype.ext hw.symm) rfl
    exact congrArg Subtype.val (hw' ▸ hqe (z, r, w.2))
  · ext x
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨⟨z, r, s⟩, rfl⟩ := hps w
      have hx : ((q ∘ surjInv hps) (p (z, r, s))).1 = edgeRay a b s (r / 4) z.1 :=
        congrArg Subtype.val (hqe _)
      have h1' : (r : ℝ) < 1 := (hn z r).symm.trans_lt h1
      have h2' : (s : ℝ) ≠ 0 := fun h => h2 (Subtype.ext h)
      have h3' : (s : ℝ) ≠ 1 := fun h => h3 (Subtype.ext h)
      have h5 : (1 - r / 4 : ℝ) ≠ 0 := by linarith
      simp only [mem_ofPred_eq, hx, edgeRay_left hab, edgeRay_right hab]
      exact ⟨by linarith, mul_ne_zero h5 (sub_ne_zero.2 h3'.symm), mul_ne_zero h5 h2'⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, s, r, hs, hr0, hr1, hx⟩ := exists_eq_edgeRay hab x h2 h3
      have hr4 : r < 1 / 4 := by linarith
      let r' : I := ⟨4 * r, by linarith, by linarith⟩
      refine ⟨p (z, r', ⟨s, hs.1.le, hs.2.le⟩), ⟨(hn z r').trans_lt (by simp only [r']; linarith),
        fun h => hs.1.ne' (congrArg Subtype.val h), fun h => hs.2.ne (congrArg Subtype.val h)⟩,
        (hqe _).trans (Subtype.ext ?_)⟩
      rw [hx]
      simp only [q, r']
      rw [mul_div_cancel_left₀ r four_ne_zero]

/-- A map that is linear on an edge, and near its midpoint moves the points over the link by a
piecewise linear map of the links, is standard. -/
theorem isStandardAt_of_edgeRay {g : P.Space → Q.Space}
    [Nonempty ((P.link a).link b).Space]
    (ψ : ((P.link a).link b).Space → ((Q.link a').link b').Space)
    {A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))} (hψ : ∀ z, ∃ f ∈ A, (ψ z).1 = f z.1)
    (hedge : ∀ (s : I) (x : P.Space), x.1 = ray a s (Pi.single b 1) →
      (g x).1 = ray a' s (Pi.single b' 1))
    (hmid : ∀ᶠ q : ℝ × ℝ in 𝓝 (1 / 2, 0), 0 ≤ q.2 → ∀ z (x : P.Space),
      x.1 = edgeRay a b q.1 q.2 z.1 → (g x).1 = edgeRay a' b' q.1 q.2 (ψ z).1) :
    IsStandardAt g a b a' b' := by
  classical
  let φ (z : (P.link a).Space) : (Q.link a').Space :=
    if h : ∃ q : ((P.link a).link b).Space × I, q.2 ≠ 1 ∧ rayPoint q.1 q.2 = z then
      rayPoint (ψ h.choose.1) h.choose.2 else rayPoint (ψ (Classical.arbitrary _)) 0
  have hφ (k : ((P.link a).link b).Space) {ρ : I} (hρ : ρ ≠ 1) :
      φ (rayPoint k ρ) = rayPoint (ψ k) ρ := by
    have h : ∃ q : ((P.link a).link b).Space × I, q.2 ≠ 1 ∧ rayPoint q.1 q.2 =
      (rayPoint k ρ : (P.link a).Space) := ⟨(k, ρ), hρ, rfl⟩
    obtain ⟨h1, h2⟩ := rayPoint_eq_iff.1 h.choose_spec.2
    refine (dif_pos h).trans (rayPoint_eq_iff.2 ⟨h1, h2.imp id fun h => by rw [h]⟩)
  -- the points near the vertex `b` of the link
  have hnear (z : (P.link a).Space) (hz : 0 < z.1 b) :
      ∃ (k : ((P.link a).link b).Space) (ρ : I),
        ρ ≠ 1 ∧ (ρ : ℝ) = 1 - z.1 b ∧ rayPoint k ρ = z := by
    by_cases h1 : z.1 b = 1
    · have hzs : z.1 = Pi.single b 1 := by
        funext l
        rcases eq_or_ne l b with hl | hl
        · rw [hl, h1, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl]
          by_contra h0
          have h2 := (Finset.sum_le_sum_of_subset_of_nonneg (f := z.1)
            (Finset.insert_subset ((ne_zero_iff_mem_support z l).1 h0)
              (Finset.singleton_subset_iff.2
                ((ne_zero_iff_mem_support z b).1 (h1.trans_ne one_ne_zero))))
            fun i _ _ => z.2.1 i).trans_eq
              (sum_eq_one _ z (s := (P.link a).support z.1) (Finset.filter_subset _ _) subset_rfl)
          rw [Finset.sum_pair hl, h1] at h2
          exact h0 (le_antisymm (by linarith) (z.2.1 l))
      refine ⟨Classical.arbitrary _, 0, zero_ne_one, by simp [h1], Subtype.ext ?_⟩
      exact (ray_zero _ _).trans hzs.symm
    · obtain ⟨k, ρ, -, h2, h3, h4⟩ := exists_rayPoint_eq z hz h1
      exact ⟨k, ρ, h2, h3, h4⟩
  refine ⟨φ, fun z hz => ?_⟩
  have hzb : z.1 b = 1 := by rw [hz, Pi.single_eq_same]
  have hφz : (φ z).1 = Pi.single b' 1 := by
    obtain ⟨k, ρ, h1, h2, rfl⟩ := hnear z (hzb ▸ one_pos)
    obtain rfl : ρ = 0 := Subtype.ext (by rw [h2, hzb]; simp)
    rw [hφ k h1]
    exact ray_zero _ _
  have hcb : Continuous fun z : (P.link a).Space => z.1 b :=
    (continuous_apply b).comp continuous_subtype_val
  have hev : ∀ᶠ z' in 𝓝 z, 0 < z'.1 b := hcb.continuousAt.eventually_mem
    (isOpen_Ioi.mem_nhds (show (0 : ℝ) < z.1 b from hzb ▸ one_pos))
  refine ⟨hφz, ?_, fun t => Subtype.ext ?_, ?_⟩
  · -- the cone on a piecewise linear map is piecewise linear
    let B (f : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
      ((LinearMap.proj b : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single b' 1 - f (Pi.single b 1)) +
        f.linear).toAffineMap + AffineMap.const ℝ (ℕ → ℝ) (f 0)
    refine ⟨_, hev, A.image B, fun z' hz' => ?_⟩
    obtain ⟨k, ρ, h1, h2, rfl⟩ := hnear z' hz'
    obtain ⟨f, hf, hk⟩ := hψ k
    refine ⟨B f, Finset.mem_image_of_mem B hf, ?_⟩
    have hd (w : ℕ → ℝ) : f w = f.linear w + f 0 := congrFun f.decomp w
    have hw : (rayPoint k ρ : (P.link a).Space).1 = (1 - (ρ : ℝ)) • Pi.single b 1 + (ρ : ℝ) • k.1 :=
      rfl
    have hb : (rayPoint k ρ : (P.link a).Space).1 b = 1 - ρ := rayPoint_apply_self k ρ
    have hl : (Subtype.val ∘ φ) (rayPoint k ρ) =
        (1 - (ρ : ℝ)) • Pi.single b' 1 + (ρ : ℝ) • f k.1 := by
      rw [Function.comp_apply, hφ k h1, ← hk]
      rfl
    have hB : B f (rayPoint k ρ : (P.link a).Space).1 = (rayPoint k ρ : (P.link a).Space).1 b •
        (Pi.single b' 1 - f (Pi.single b 1)) + f.linear (rayPoint k ρ : (P.link a).Space).1 + f 0 :=
      rfl
    rw [hl, hB, hb, hw, map_add, map_smul, map_smul, hd k.1, hd (Pi.single b 1)]
    module
  · have h := hedge t (rayPoint z t) (congrArg (ray a t) hz)
    rw [h, ← hφz]
    rfl
  · have hc : ContinuousAt (fun q : (P.link a).Space × I =>
        ((q.2 : ℝ) * q.1.1 b / (1 - q.2 * (1 - q.1.1 b)), (q.2 : ℝ) * (1 - q.1.1 b)))
        (z, ⟨1 / 2, by norm_num, by norm_num⟩) := by
      have h1 : Continuous fun q : (P.link a).Space × I => q.1.1 b := hcb.comp continuous_fst
      refine ContinuousAt.prodMk (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
      simp [hzb]
    have h0 : ((1 / 2 : ℝ) * z.1 b / (1 - 1 / 2 * (1 - z.1 b)), (1 / 2 : ℝ) * (1 - z.1 b)) =
        ((1 / 2, 0) : ℝ × ℝ) := by rw [hzb]; norm_num
    filter_upwards [hc.eventually (h0 ▸ hmid), continuous_fst.continuousAt.eventually hev]
      with q hq hq1
    obtain ⟨z', t⟩ := q
    obtain ⟨k, ρ, h1, h2, rfl⟩ := hnear z' hq1
    have hb : (rayPoint k ρ : (P.link a).Space).1 b = 1 - ρ := rayPoint_apply_self k ρ
    have hρ : (ρ : ℝ) < 1 := ρ.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
    have hne : (t : ℝ) * ρ ≠ 1 := (mul_lt_one_of_nonneg_of_lt_one_right t.2.2 ρ.2.1 hρ).ne
    simp only [hb, sub_sub_cancel] at hq
    refine Subtype.ext ((hq (mul_nonneg t.2.1 ρ.2.1) k (rayPoint (rayPoint k ρ) t)
      (edgeRay_eq_ray a b t ρ k.1 hne)).trans ?_)
    rw [hφ k h1]
    exact (edgeRay_eq_ray a' b' t ρ (ψ k).1 hne).symm

theorem points_link_link (a b : ℕ) : ((P.link b).link a).points = ((P.link a).link b).points := by
  refine FurtherTheory.PointDefects.points_eq_of_faces (Set.ext fun u => ?_)
  rw [mem_faces_link_link, mem_faces_link_link, Finset.insert_comm, ne_comm]
  tauto

/-- Maps that are standard near the midpoint of an edge are so for both directions of the edge. -/
theorem isStandardAt_and_isStandardAt {g : P.Space → Q.Space}
    [Nonempty ((P.link a).link b).Space]
    (ψ : ((P.link a).link b).Space → ((Q.link a').link b').Space)
    {A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))} (hψ : ∀ z, ∃ f ∈ A, (ψ z).1 = f z.1)
    (hedge : ∀ (s : I) (x : P.Space), x.1 = edgeRay a b s 0 0 → (g x).1 = edgeRay a' b' s 0 0)
    (hmid : ∀ᶠ q : ℝ × ℝ in 𝓝 (1 / 2, 0), 0 ≤ q.2 → ∀ z (x : P.Space),
      x.1 = edgeRay a b q.1 q.2 z.1 → (g x).1 = edgeRay a' b' q.1 q.2 (ψ z).1) :
    IsStandardAt g a b a' b' ∧ IsStandardAt g b a b' a' := by
  have he (a b : ℕ) (s : ℝ) : ray a s (Pi.single b 1) = edgeRay a b s 0 0 := by
    simp [ray, edgeRay]
  refine ⟨isStandardAt_of_edgeRay ψ hψ (fun s x hx => ?_) hmid, ?_⟩
  · rw [he]
    exact hedge s x (by rw [hx, he])
  let k : ((P.link b).link a).Space → ((P.link a).link b).Space :=
    Set.inclusion (points_link_link a b).le
  let k' : ((Q.link a').link b').Space → ((Q.link b').link a').Space :=
    Set.inclusion (points_link_link a' b').ge
  have : Nonempty ((P.link b).link a).Space :=
    ‹Nonempty ((P.link a).link b).Space›.map (Set.inclusion (points_link_link a b).ge)
  refine isStandardAt_of_edgeRay (k' ∘ ψ ∘ k) (A := A) (fun z => hψ (k z)) (fun s x hx => ?_) ?_
  · rw [he, ← sub_sub_cancel 1 (s : ℝ), edgeRay_swap]
    exact hedge (unitInterval.symm s) x (by
      rw [hx, he, unitInterval.coe_symm_eq, ← edgeRay_swap])
  · have hc : Filter.Tendsto (fun q : ℝ × ℝ => (1 - q.1, q.2)) (𝓝 (1 / 2, 0)) (𝓝 (1 / 2, 0)) := by
      have : Continuous fun q : ℝ × ℝ => (1 - q.1, q.2) := by fun_prop
      convert this.tendsto (1 / 2, 0) using 3
      norm_num
    filter_upwards [hc.eventually hmid] with q hq h0 z x hx
    rw [← sub_sub_cancel 1 q.1, edgeRay_swap]
    exact hq h0 (k z) x (by rw [hx, ← edgeRay_swap])

/-- The points of an edge. -/
theorem support_of_eq_edgeRay (hab : a ≠ b) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : P.Space)
    (hx : x.1 = edgeRay a b s 0 0) : P.support x.1 = {a, b} := by
  ext k
  rw [← ne_zero_iff_mem_support, hx, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : k = a
  · subst h
    simp [edgeRay, hab, (sub_pos.2 hs.2).ne']
  by_cases h' : k = b
  · subst h'
    simp [edgeRay, hab.symm, hs.1.ne']
  · simp [edgeRay, h, h']

theorem exists_eq_edgeRay_of_support (hab : a ≠ b) (x : P.Space) (hx : P.support x.1 = {a, b}) :
    ∃ s : I, x.1 = edgeRay a b s 0 0 := by
  have h := sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl
  rw [hx, Finset.sum_pair hab] at h
  refine ⟨⟨x.1 b, x.2.1 b, by linarith [x.2.1 a]⟩, funext fun k => ?_⟩
  by_cases h1 : k = a
  · subst h1
    simp [edgeRay, hab, ← eq_sub_iff_add_eq.2 h]
  by_cases h2 : k = b
  · subst h2
    simp [edgeRay, hab.symm]
  · simpa [edgeRay, h1, h2] using eq_zero_of_support_subset x hx.le (v := k) (by simp [h1, h2])

end DefectTQFT.StratifiedComplex
