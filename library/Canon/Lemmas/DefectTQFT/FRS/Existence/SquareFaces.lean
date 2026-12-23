/-
Squares added to sets with plane faces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Canon.RibbonGraph.Boundary

/-!
# Faces and squares

A closed square whose boundary meets a set with plane faces in finitely many points, at least one,
may be added to the set: the faces stay planes.

## Main definitions

* `DefectTQFT.Net.perimeter`: the loop around the unit square.
* `DefectTQFT.Net.Fills G K`: the square `K` sits on `G` such that adding it keeps plane faces
  plane.

## Main results

* `DefectTQFT.Net.planeFaces_union_square`, `DefectTQFT.Net.fills_square`,
  `DefectTQFT.Net.fills_halfSquare`, `DefectTQFT.Net.Fills.planeFaces_union`.
-/

open Set Metric Topology Filter Real
open RibbonGraphB (unitSquare)

namespace DefectTQFT.Net

noncomputable section

/-- The middle of the unit square. -/
def squareCentre : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The loop around the unit square. -/
def perimeter (t : ℝ) : ℝ × ℝ :=
  squareCentre + (1 / (2 * ‖((cos t, sin t) : ℝ × ℝ)‖)) • ((cos t, sin t) : ℝ × ℝ)

theorem closedBall_squareCentre : closedBall squareCentre (1 / 2) = unitSquare := by
  rw [squareCentre, ← closedBall_prod_same, Real.closedBall_eq_Icc]
  norm_num [RibbonGraphB.unitSquare, Icc_prod_Icc]

theorem ball_squareCentre :
    ball squareCentre (1 / 2) = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [squareCentre, ← ball_prod_same, Real.ball_eq_Ioo]
  norm_num

theorem cosSin_ne_zero (t : ℝ) : ((cos t, sin t) : ℝ × ℝ) ≠ 0 := fun h => by
  have := sin_sq_add_cos_sq t
  simp only [Prod.mk_eq_zero] at h
  simp [h.1, h.2] at this

theorem continuous_perimeter : Continuous perimeter := by
  have hv : Continuous fun t : ℝ => ((cos t, sin t) : ℝ × ℝ) :=
    continuous_cos.prodMk continuous_sin
  have hc : Continuous fun t : ℝ => 1 / (2 * ‖((cos t, sin t) : ℝ × ℝ)‖) :=
    continuous_const.div (continuous_const.mul hv.norm)
      fun t => mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (cosSin_ne_zero t))
  exact continuous_const.add (hc.smul hv)

theorem perimeter_mem (t : ℝ) : perimeter t ∈ sphere squareCentre (1 / 2) := by
  have hn : 0 < ‖((cos t, sin t) : ℝ × ℝ)‖ := norm_pos_iff.2 (cosSin_ne_zero t)
  rw [mem_sphere, perimeter, dist_self_add_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field_simp

theorem perimeter_eq_iff {s t : ℝ} : perimeter s = perimeter t ↔ dir s = dir t := by
  constructor
  · intro h
    have h' := add_left_cancel h
    set a := 1 / (2 * ‖((cos s, sin s) : ℝ × ℝ)‖)
    set b := 1 / (2 * ‖((cos t, sin t) : ℝ × ℝ)‖)
    have ha : 0 < a := by
      have := norm_pos_iff.2 (cosSin_ne_zero s)
      positivity
    have hb : 0 < b := by
      have := norm_pos_iff.2 (cosSin_ne_zero t)
      positivity
    simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at h'
    have hsq : a ^ 2 = b ^ 2 := by
      linear_combination (a * cos s + b * cos t) * h'.1 + (a * sin s + b * sin t) * h'.2 -
        a ^ 2 * sin_sq_add_cos_sq s + b ^ 2 * sin_sq_add_cos_sq t
    have hab : a = b := (pow_left_inj₀ ha.le hb.le two_ne_zero).1 hsq
    rw [← hab] at h'
    ext i
    fin_cases i
    · simpa using mul_left_cancel₀ ha.ne' h'.1
    · simpa using mul_left_cancel₀ ha.ne' h'.2
  · intro h
    have h0 := congrArg (fun z : Plane => z 0) h
    have h1 := congrArg (fun z : Plane => z 1) h
    simp only [dir_zero_apply, dir_one_apply] at h0 h1
    simp [perimeter, h0, h1]

theorem exists_perimeter_eq {q : ℝ × ℝ} (hq : q ∈ sphere squareCentre (1 / 2)) :
    ∃ t, perimeter t = q := by
  obtain ⟨t, ht⟩ := exists_polar_eq (0 : Plane) !₂[(q - squareCentre).1, (q - squareCentre).2]
  refine ⟨t, ?_⟩
  set ρ := dist (!₂[(q - squareCentre).1, (q - squareCentre).2] : Plane) 0
  have h0 := congrArg (fun z : Plane => z 0) ht
  have h1 := congrArg (fun z : Plane => z 1) ht
  simp [polar] at h0 h1
  have hv : q - squareCentre = ρ • ((cos t, sin t) : ℝ × ℝ) := by
    ext <;> simp [h0, h1]
  have hn : ‖q - squareCentre‖ = 1 / 2 := mem_sphere_iff_norm.1 hq
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at hn
  rw [perimeter, sub_eq_iff_eq_add'.1 hv]
  congr 1
  rw [eq_div_iff (by norm_num)] at hn
  rw [mul_right_comm] at hn
  congr 1
  have hn' : (0 : ℝ) < ‖((cos t, sin t) : ℝ × ℝ)‖ := norm_pos_iff.2 (cosSin_ne_zero t)
  field_simp
  linarith

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **A square may be filled in** once its edge is there. -/
theorem planeFaces_fill_square {G : Set X} {g : ℝ × ℝ → X} (hg : ContinuousOn g unitSquare)
    (hopen : IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (h₁ : ∀ x ∉ G ∪ g '' sphere squareCentre (1 / 2),
      Nonempty (connectedComponentIn (G ∪ g '' sphere squareCentre (1 / 2))ᶜ x ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ G ∪ g '' unitSquare,
      Nonempty (connectedComponentIn (G ∪ g '' unitSquare)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hsphere : sphere squareCentre (1 / 2) ⊆ unitSquare :=
    closedBall_squareCentre ▸ sphere_subset_closedBall
  intro x hx
  have hx₁ : x ∉ G ∪ g '' sphere squareCentre (1 / 2) :=
    fun h => hx (h.imp id fun h => image_mono hsphere h)
  have heq : connectedComponentIn (G ∪ g '' unitSquare)ᶜ x =
      connectedComponentIn (G ∪ g '' sphere squareCentre (1 / 2))ᶜ x := by
    refine Subset.antisymm (connectedComponentIn_mono x (compl_subset_compl.2
      (union_subset_union_right _ (image_mono hsphere)))) ?_
    set C := connectedComponentIn (G ∪ g '' sphere squareCentre (1 / 2))ᶜ x
    have hC : C ⊆ (G ∪ g '' sphere squareCentre (1 / 2))ᶜ := connectedComponentIn_subset _ _
    have hxC : x ∈ C := mem_connectedComponentIn hx₁
    have hcov : C ⊆ (g '' unitSquare)ᶜ ∪ g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      intro y hy
      by_cases h : y ∈ g '' unitSquare
      · obtain ⟨p, hp, rfl⟩ := h
        rw [← closedBall_squareCentre, ← ball_union_sphere, ball_squareCentre] at hp
        exact Or.inr (mem_image_of_mem g (hp.resolve_right fun h' =>
          hC hy (Or.inr (mem_image_of_mem g h'))))
      · exact Or.inl h
    have hout : C ⊆ (g '' unitSquare)ᶜ :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
        ((((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hg).isClosed).isOpen_compl)
        hopen (disjoint_compl_left.mono_right (image_mono (ball_squareCentre ▸
          (ball_subset_closedBall.trans closedBall_squareCentre.le)))) hcov
        ⟨x, hxC, fun h => hx (Or.inr h)⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC fun y hy h =>
      h.elim (fun h => hC hy (Or.inl h)) (hout hy)
  rw [heq]
  exact h₁ x hx₁

/-- **A square may be added to a set with plane faces.** -/
theorem planeFaces_union_square {G : Set X}
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) {g : ℝ × ℝ → X}
    (hg : ContinuousOn g unitSquare) (hinj : InjOn g unitSquare)
    (hopen : IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (hfin : (G ∩ g '' sphere squareCentre (1 / 2)).Finite)
    (hne : (G ∩ g '' sphere squareCentre (1 / 2)).Nonempty) :
    ∀ x ∉ G ∪ g '' unitSquare,
      Nonempty (connectedComponentIn (G ∪ g '' unitSquare)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hsphere : sphere squareCentre (1 / 2) ⊆ unitSquare :=
    closedBall_squareCentre ▸ sphere_subset_closedBall
  obtain ⟨_, hpG, q, hq, rfl⟩ := hne
  obtain ⟨a, ha⟩ := exists_perimeter_eq hq
  set α := fun t => g (perimeter t) with hα
  have hαc : ContinuousOn α (Icc a (a + 2 * π)) :=
    hg.comp continuous_perimeter.continuousOn fun t _ => hsphere (perimeter_mem t)
  have hdir : ∀ t, dir t = dir (toIcoMod Real.two_pi_pos a t) := fun t => dir_eq_dir_iff.2
    ⟨-toIcoDiv Real.two_pi_pos a t, by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a t
      simp only [zsmul_eq_mul] at this
      push_cast
      linarith⟩
  have hαi : InjOn α (Ioo a (a + 2 * π)) := fun s hs t ht e => by
    have h := perimeter_eq_iff.1 (hinj (hsphere (perimeter_mem s)) (hsphere (perimeter_mem t)) e)
    obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 h
    have h2 : (k : ℝ) = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simp [hk0]
    rw [hk, h2]
    ring
  have himg : α '' Icc a (a + 2 * π) = g '' sphere squareCentre (1 / 2) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, -, rfl⟩
      exact mem_image_of_mem g (perimeter_mem t)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨b, rfl⟩ := exists_perimeter_eq hp
      exact ⟨_, Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos a b),
        congrArg g (perimeter_eq_iff.2 (hdir b).symm)⟩
  have hαend : α (a + 2 * π) = g q := by
    rw [← ha]
    exact congrArg g (perimeter_eq_iff.2 (dir_eq_dir_iff.2 ⟨-1, by push_cast; ring⟩))
  have h₁ := planeFaces_union_arc (α := α) hfaces (by linarith [Real.pi_pos] : a < a + 2 * π) hαc
    hαi (show g (perimeter a) ∈ G from ha.symm ▸ hpG) (hαend.symm ▸ hpG)
    (Set.Finite.of_finite_image (hfin.subset (by
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨ht, mem_image_of_mem g (perimeter_mem t)⟩)) (hαi.mono inter_subset_left))
  rw [himg] at h₁
  exact planeFaces_fill_square hg hopen h₁

/-- The path along three sides of the unit square, outside the side of the first coordinate `0`. -/
def threeSides (t : ℝ) : ℝ × ℝ :=
  (min 1 (min t (3 - t)), max 0 (min 1 (t - 1)))

omit [T2Space X] in
/-- `K` is a closed square with open interior whose edge meets `G` in finitely many points, at
least one, or has one side in `G` and meets it on the others finitely often. -/
def Fills (G K : Set X) : Prop :=
  ∃ g : ℝ × ℝ → X, ContinuousOn g unitSquare ∧ InjOn g unitSquare ∧
    IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ∧ g '' unitSquare = K ∧
      ((G ∩ g '' sphere squareCentre (1 / 2)).Finite ∧
          (G ∩ g '' sphere squareCentre (1 / 2)).Nonempty ∨
        (∀ y ∈ Icc (0 : ℝ) 1, g (0, y) ∈ G) ∧
          {t ∈ Ioo (0 : ℝ) 3 | g (threeSides t) ∈ G}.Finite)

omit [T2Space X] in
/-- **A square may be added** as soon as its edge meets the set in finitely many points. -/
theorem fills_square {G : Set X} {g : ℝ × ℝ → X} (hg : ContinuousOn g unitSquare)
    (hinj : InjOn g unitSquare) (hopen : IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (hfin : (G ∩ g '' sphere squareCentre (1 / 2)).Finite)
    (hne : (G ∩ g '' sphere squareCentre (1 / 2)).Nonempty) : Fills G (g '' unitSquare) :=
  ⟨g, hg, hinj, hopen, rfl, .inl ⟨hfin, hne⟩⟩

theorem threeSides_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    threeSides t ∈ sphere squareCentre (1 / 2) := by
  obtain ⟨h0, h3⟩ := ht
  rw [mem_sphere, Prod.dist_eq, threeSides, squareCentre, Real.dist_eq, Real.dist_eq]
  dsimp only
  have habs : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x - 1 / 2| ≤ |(0 : ℝ) - 1 / 2| := fun x h h' => by
    rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
    constructor <;> linarith
  rcases le_total t 1 with h | h
  · rw [min_eq_left (show t ≤ 3 - t by linarith), min_eq_right (show t ≤ 1 by linarith),
      max_eq_left (show min 1 (t - 1) ≤ 0 from (min_le_right _ _).trans (by linarith)),
      max_eq_right (habs t h0 h)]
    norm_num
  rcases le_total t 2 with h2 | h2
  · rw [min_eq_left (show (1 : ℝ) ≤ min t (3 - t) by rw [le_min_iff]; constructor <;> linarith),
      min_eq_right (show t - 1 ≤ 1 by linarith), max_eq_right (show 0 ≤ t - 1 by linarith),
      max_eq_left ((habs _ (by linarith) (by linarith)).trans (by norm_num))]
    norm_num
  · rw [min_eq_right (show 3 - t ≤ t by linarith), min_eq_right (show 3 - t ≤ 1 by linarith),
      min_eq_left (show 1 ≤ t - 1 by linarith), max_eq_right zero_le_one,
      max_eq_right ((habs _ (by linarith) (by linarith)).trans (by norm_num))]
    norm_num

theorem sphere_subset_threeSides :
    sphere squareCentre (1 / 2) ⊆ threeSides '' Icc 0 3 ∪ {0} ×ˢ Icc 0 1 := by
  intro q hq
  have hq' : q ∈ unitSquare := closedBall_squareCentre ▸ sphere_subset_closedBall hq
  obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hq'
  rw [mem_sphere, Prod.dist_eq, squareCentre, Real.dist_eq, Real.dist_eq] at hq
  have hside : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
    rcases max_choice |q.1 - 1 / 2| |q.2 - 1 / 2| with h | h <;> rw [h] at hq <;>
      rcases (abs_eq (by norm_num)).1 hq with h' | h'
    exacts [Or.inr (Or.inl (by linarith)), Or.inl (by linarith),
      Or.inr (Or.inr (Or.inr (by linarith))), Or.inr (Or.inr (Or.inl (by linarith)))]
  rcases hside with h | h | h | h
  · exact Or.inr ⟨h, h20, h21⟩
  · refine Or.inl ⟨1 + q.2, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp [threeSides, h, h20, h21]
    linarith
  · refine Or.inl ⟨q.1, ⟨h10, by linarith⟩, ?_⟩
    rw [threeSides, min_eq_left (show q.1 ≤ 3 - q.1 by linarith), min_eq_right h11,
      max_eq_left (show min 1 (q.1 - 1) ≤ 0 from (min_le_right _ _).trans (by linarith))]
    exact Prod.ext rfl h.symm
  · refine Or.inl ⟨3 - q.1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [threeSides, min_eq_right (show 3 - (3 - q.1) ≤ 3 - q.1 by linarith),
      min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one]
    exact Prod.ext (by ring) h.symm

omit [T2Space X] in
/-- **A square with one side in the set may be added** as soon as the other sides meet it in
finitely many points. -/
theorem fills_halfSquare {G : Set X} {g : ℝ × ℝ → X} (hg : ContinuousOn g unitSquare)
    (hinj : InjOn g unitSquare) (hopen : IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (hside : ∀ y ∈ Icc (0 : ℝ) 1, g (0, y) ∈ G)
    (hfin : {t ∈ Ioo (0 : ℝ) 3 | g (threeSides t) ∈ G}.Finite) : Fills G (g '' unitSquare) :=
  ⟨g, hg, hinj, hopen, rfl, .inr ⟨hside, hfin⟩⟩

/-- **Squares that fill keep plane faces plane**: such a square may be added to a set which
contains `G` and meets it in points of `G` only. -/
theorem Fills.planeFaces_union {G K : Set X} (h : Fills G K) {H : Set X} (hGH : G ⊆ H)
    (hH : H ∩ K ⊆ G) (hfaces : ∀ x ∉ H, Nonempty (connectedComponentIn Hᶜ x ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ H ∪ K, Nonempty (connectedComponentIn (H ∪ K)ᶜ x ≃ₜ ℝ × ℝ) := by
  obtain ⟨g, hg, hinj, hopen, rfl, ⟨hfin, hne⟩ | ⟨hside, hfin⟩⟩ := h
  · have he : H ∩ g '' sphere squareCentre (1 / 2) = G ∩ g '' sphere squareCentre (1 / 2) :=
      Subset.antisymm (fun y hy => ⟨hH ⟨hy.1, image_mono
        (closedBall_squareCentre ▸ sphere_subset_closedBall) hy.2⟩, hy.2⟩)
        (inter_subset_inter_left _ hGH)
    exact planeFaces_union_square hfaces hg hinj hopen (he ▸ hfin) (he ▸ hne)
  · have hsphere : sphere squareCentre (1 / 2) ⊆ unitSquare :=
      closedBall_squareCentre ▸ sphere_subset_closedBall
    have hmem : ∀ t ∈ Icc (0 : ℝ) 3, threeSides t ∈ unitSquare := fun t ht =>
      hsphere (threeSides_mem ht)
    have h0 : threeSides 0 = (0, 0) := by norm_num [threeSides]
    have h3 : threeSides 3 = (0, 1) := by norm_num [threeSides]
    have hinj' : InjOn threeSides (Icc 0 3) := by
      intro s hs t ht e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      simp only [max_def, min_def] at e1 e2
      split_ifs at e1 e2 <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have h₁ := planeFaces_union_arc (α := fun t => g (threeSides t)) hfaces zero_lt_three
      (hg.comp (by unfold threeSides; fun_prop : Continuous threeSides).continuousOn hmem)
      (hinj.comp (hinj'.mono Ioo_subset_Icc_self) fun t ht => hmem t (Ioo_subset_Icc_self ht))
      (hGH (by simpa only [h0] using hside 0 (left_mem_Icc.2 zero_le_one)))
      (hGH (by simpa only [h3] using hside 1 (right_mem_Icc.2 zero_le_one)))
      (hfin.subset fun t ht =>
        ⟨ht.1, hH ⟨ht.2, mem_image_of_mem g (hmem t (Ioo_subset_Icc_self ht.1))⟩⟩)
    have he : H ∪ (fun t => g (threeSides t)) '' Icc 0 3 =
        H ∪ g '' sphere squareCentre (1 / 2) := by
      refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
      · rintro _ ⟨t, ht, rfl⟩
        exact mem_image_of_mem g (threeSides_mem ht)
      · rintro _ ⟨q, hq, rfl⟩
        rcases sphere_subset_threeSides hq with ⟨t, ht, rfl⟩ | ⟨hq0, hq1⟩
        · exact Or.inr ⟨t, ht, rfl⟩
        · refine Or.inl (hGH ?_)
          rw [← Prod.mk.eta (p := q), mem_singleton_iff.1 hq0]
          exact hside _ hq1
    exact planeFaces_fill_square hg hopen (he ▸ h₁)

end

end DefectTQFT.Net
