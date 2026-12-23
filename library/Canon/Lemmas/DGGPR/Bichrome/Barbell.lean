import Canon.Lemmas.RibbonGraph.RoundAnnulus

/-!
# The barbell

A closed ribbon graph in the cube: two arcs, each with both ends on one base of a coupon, and
between these two coupons a vertical edge with a third coupon. With red arcs it is the first example
of a bichrome graph.

## Main definitions

* `DGGPR.barbell`: the graph.
* `DGGPR.lowerCycle`, `DGGPR.upperCycle`: its arcs, each with the coupon at its ends.

## Main results

* `DGGPR.touch_barbell`: the edges of the colour of the arcs with the coupons that they meet.
* `DGGPR.connectedComponentIn_cycles`: the two cycles are the components of their union.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DGGPR

/-- The arc of height `a` over or under the segment from `(1 / 2, 17 / 36, t)` to
`(1 / 2, 19 / 36, t)`. -/
def bow (t a s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 - 1 / 36 * Real.cos (Real.pi * s), t + a * Real.sin (Real.pi * s))

theorem contDiff_bow (t a : ℝ) : ContDiff ℝ ∞ (bow t a) := by
  unfold bow
  fun_prop

theorem hasDerivAt_bow (t a s : ℝ) : HasDerivAt (bow t a)
    (0, Real.pi / 36 * Real.sin (Real.pi * s), a * Real.pi * Real.cos (Real.pi * s)) s := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * s) * Real.pi) s := by
    simpa using ((hasDerivAt_id s).const_mul Real.pi).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
      (Real.cos (Real.pi * s) * Real.pi) s := by
    simpa using ((hasDerivAt_id s).const_mul Real.pi).sin
  have h := (hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((hc.const_mul (1 / 36)).const_sub (1 / 2)).prodMk ((hs.const_mul a).const_add t))
  have e : ((0, Real.pi / 36 * Real.sin (Real.pi * s), a * Real.pi * Real.cos (Real.pi * s)) :
      ℝ × ℝ × ℝ) = (0, -(1 / 36 * (-Real.sin (Real.pi * s) * Real.pi)),
        a * (Real.cos (Real.pi * s) * Real.pi)) := by
    simp only [Prod.mk.injEq, true_and]
    constructor <;> ring
  rw [e]
  exact h

theorem sin_pi_mul_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * s) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hs.1])
    (by nlinarith [Real.pi_pos, hs.2])

theorem bow_injOn (t a : ℝ) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : bow t a s = bow t a s') : s = s' := by
  have h2 : 1 / 2 - 1 / 36 * Real.cos (Real.pi * s) = 1 / 2 - 1 / 36 * Real.cos (Real.pi * s') :=
    congrArg (fun z => z.2.1) h
  have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → Real.pi * s ∈ Icc 0 Real.pi := fun h =>
    ⟨by nlinarith [Real.pi_pos, h.1], by nlinarith [Real.pi_pos, h.2]⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hI hs) (hI hs') (by linarith))

/-- Two arcs, each on a coupon, and between these coupons a vertical edge with a third one. -/
abbrev barbellGraph : RibbonGraphB where
  ribbons := 4
  coupons := 3
  dir _ := true
  annular _ := false
  legs c top := (if top then ![[(1, false)], [(2, false)], [(3, false), (3, true)]] else
    ![[(0, false), (0, true)], [(1, true)], [(2, true)]]) c
  legs_nodup := by decide
  legs_disjoint c top c' top' h := by
    fin_cases c <;> fin_cases c' <;> cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg _ _ _ _ h := by simp at h

theorem not_isFree_barbellGraph (b : Fin 4 × Bool) : ¬ barbellGraph.IsFree b := by
  intro hb
  obtain ⟨r, e⟩ := b
  fin_cases r <;> cases e
  exacts [hb.2 0 false (by simp), hb.2 0 false (by simp), hb.2 0 true (by simp),
    hb.2 1 false (by simp), hb.2 1 true (by simp), hb.2 2 false (by simp), hb.2 2 true (by simp),
    hb.2 2 true (by simp)]

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RightRigidCategory D]

/-- Its colourings. -/
def barbellColouring {R Z Z' R' : D} (f : (Rᘁ : D) ⊗ R ⟶ Z) (g : Z ⟶ Z')
    (h : Z' ⟶ R' ⊗ (R'ᘁ : D)) : Colouring D barbellGraph where
  ribbon := ![R, Z, Z', R']
  coupon c := match c with
    | (0 : Fin 3) => f
    | (1 : Fin 3) => g
    | (2 : Fin 3) => h

/-- Its edges: two arcs and two vertical segments. -/
def barbellStrand : Fin 4 → ℝ → ℝ × ℝ × ℝ :=
  ![bow (5 / 16) (-1 / 8), vsegment (1 / 2, 1 / 2) (6 / 16) (7 / 16),
    vsegment (1 / 2, 1 / 2) (8 / 16) (9 / 16), bow (10 / 16) (1 / 8)]

/-- Its coupons: flat rectangles above each other. -/
def barbellPlaque (c : Fin 3) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 5 / 12, ![5 / 16, 7 / 16, 9 / 16] c) (1 / 6) (1 / 16)

/-- The edges lie above each other. -/
theorem barbellStrand_height (r : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ![3 / 16, 6 / 16, 8 / 16, 10 / 16] r ≤ (barbellStrand r s).2.2 ∧
      (barbellStrand r s).2.2 ≤ ![5 / 16, 7 / 16, 9 / 16, 12 / 16] r := by
  have h0 := sin_pi_mul_nonneg hs
  have h1 := Real.sin_le_one (Real.pi * s)
  obtain ⟨h2, h3⟩ := hs
  fin_cases r <;> simp [barbellStrand, bow, vsegment] <;> constructor <;> linarith

theorem barbellPlaque_height (c : Fin 3) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ![5 / 16, 7 / 16, 9 / 16] c ≤ (barbellPlaque c q).2.2 ∧
      (barbellPlaque c q).2.2 ≤ ![6 / 16, 8 / 16, 10 / 16] c := by
  obtain ⟨-, h2, h3⟩ := hq
  fin_cases c <;> simp [barbellPlaque, flatPlaque] <;> constructor <;> linarith

/-- Each coupon has its edges on its bases. -/
theorem barbell_legs (c : Fin 3) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (barbellStrand b.1) (fun _ => (1, 0, 0)) (barbellPlaque c)
        b.2 top x) (barbellGraph.legs c top) xs := by
  have hb : ∀ (o : ℝ × ℝ × ℝ) (t a : ℝ) (e top : Bool), o.1 = 1 / 2 → o.2.1 = 5 / 12 →
      t = o.2.2 + 1 / 16 * level top → 0 < a * outward top →
        IsLegAt (bow t a) (fun _ => (1, 0, 0)) (flatPlaque o (1 / 6) (1 / 16)) e top
          (if e then 2 / 3 else 1 / 3) := by
    intro o t a e top h1 h2 h3 h4
    refine ⟨?_, ⟨0, a * outward top * Real.pi * 16, by positivity, ?_⟩, ?_⟩
    · cases e <;> simp [bow, flatPlaque, level, h1, h2] <;> norm_num [h3, level]
    · rw [(hasDerivAt_bow t a _).deriv, fderiv_flatPlaque, fderiv_flatPlaque]
      cases e <;> cases top <;> simp [level, outward]
    · rw [det3_fderiv_flatPlaque]
      norm_num
  have hv : ∀ (o : ℝ × ℝ × ℝ) (t₀ t₁ : ℝ) (e top : Bool), o.1 = 1 / 2 → o.2.1 = 5 / 12 →
      (if e then t₁ else t₀) = o.2.2 + 1 / 16 * level top →
        0 < outward top * outward e * (t₀ - t₁) →
          IsLegAt (vsegment (1 / 2, 1 / 2) t₀ t₁) (fun _ => (1, 0, 0))
            (flatPlaque o (1 / 6) (1 / 16)) e top (1 / 2) := by
    intro o t₀ t₁ e top h1 h2 h3 h4
    refine ⟨vsegment_level_eq_flatPlaque _ _ _ _ _ _ _ _ _ h1.symm (by rw [h2]; norm_num) h3,
      vsegment_leaves_flatPlaque _ _ _ _ _ (by norm_num) _ _ _ h4, ?_⟩
    rw [det3_fderiv_flatPlaque]
    norm_num
  have h2 : ∀ x ∈ ([1 / 2] : List ℝ), x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [List.mem_singleton.1 hx]
    norm_num
  have h3 : ∀ x ∈ ([1 / 3, 2 / 3] : List ℝ), x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases List.mem_pair.1 hx with rfl | rfl <;> norm_num
  have h4 : ([1 / 3, 2 / 3] : List ℝ).SortedLT := by
    refine List.Pairwise.sortedLT ?_
    norm_num
  have h5 : ([1 / 2] : List ℝ).SortedLT := List.Pairwise.sortedLT (by simp)
  fin_cases c <;> cases top
  · exact ⟨_, h4, h3, .cons
      (hb _ _ _ false false rfl rfl (by norm_num [level]) (by norm_num [outward])) (.cons
      (hb _ _ _ true false rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil)⟩
  · exact ⟨_, h5, h2, .cons
      (hv _ _ _ false true rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil⟩
  · exact ⟨_, h5, h2, .cons
      (hv _ _ _ true false rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil⟩
  · exact ⟨_, h5, h2, .cons
      (hv _ _ _ false true rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil⟩
  · exact ⟨_, h5, h2, .cons
      (hv _ _ _ true false rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil⟩
  · exact ⟨_, h4, h3, .cons
      (hb _ _ _ false true rfl rfl (by norm_num [level]) (by norm_num [outward])) (.cons
      (hb _ _ _ true true rfl rfl (by norm_num [level]) (by norm_num [outward])) .nil)⟩

/-- Its edges meet its coupons only where they end on them. -/
theorem barbell_strand_plaque (r : Fin 4) (c : Fin 3) {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : barbellStrand r s = barbellPlaque c q) :
    ∃ e top, (r, e) ∈ barbellGraph.legs c top ∧ s = level e ∧ q.2 = level top := by
  have h1 := barbellStrand_height r hs
  have h2 := barbellPlaque_height c hq
  have h3 : (barbellStrand r s).2.2 = (barbellPlaque c q).2.2 := congrArg (fun z => z.2.2) h
  have hsin := sin_pi_mul_nonneg hs
  have hs0 : Real.sin (Real.pi * s) ≤ 0 → s = 0 ∨ s = 1 := by
    intro h0
    by_contra hne
    push Not at hne
    have h5 := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne hs.1 hne.1.symm))
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne hs.2 hne.2])
    linarith
  obtain ⟨-, hq2, hq3⟩ := hq
  obtain ⟨hs1, hs2⟩ := hs
  have far : ∀ {x y : ℝ} {P : Prop}, x ≤ (barbellStrand r s).2.2 → (barbellPlaque c q).2.2 ≤ y →
      y < x → P := fun hx hy hxy => absurd h3 (ne_of_gt (hy.trans_lt (hxy.trans_le hx)))
  have far' : ∀ {x y : ℝ} {P : Prop}, (barbellStrand r s).2.2 ≤ x → y ≤ (barbellPlaque c q).2.2 →
      x < y → P := fun hx hy hxy => absurd h3 (ne_of_lt (hx.trans_lt (hxy.trans_le hy)))
  fin_cases r <;> fin_cases c
  · have h5 : 5 / 16 + -1 / 8 * Real.sin (Real.pi * s) = 5 / 16 + 1 / 16 * q.2 := h3
    rcases hs0 (by linarith) with rfl | rfl
    · exact ⟨false, false, by simp, rfl, by simp at h5; simp [h5, level]⟩
    · exact ⟨true, false, by simp, rfl, by simp at h5; simp [h5, level]⟩
  · exact far' h1.2 h2.1 (by norm_num)
  · exact far' h1.2 h2.1 (by norm_num)
  · have h5 : 6 / 16 + (7 / 16 - 6 / 16) * s = 5 / 16 + 1 / 16 * q.2 := h3
    exact ⟨false, true, by simp, by show s = 0; linarith, by show q.2 = 1; linarith⟩
  · have h5 : 6 / 16 + (7 / 16 - 6 / 16) * s = 7 / 16 + 1 / 16 * q.2 := h3
    exact ⟨true, false, by simp, by show s = 1; linarith, by show q.2 = 0; linarith⟩
  · exact far' h1.2 h2.1 (by norm_num)
  · exact far h1.1 h2.2 (by norm_num)
  · have h5 : 8 / 16 + (9 / 16 - 8 / 16) * s = 7 / 16 + 1 / 16 * q.2 := h3
    exact ⟨false, true, by simp, by show s = 0; linarith, by show q.2 = 1; linarith⟩
  · have h5 : 8 / 16 + (9 / 16 - 8 / 16) * s = 9 / 16 + 1 / 16 * q.2 := h3
    exact ⟨true, false, by simp, by show s = 1; linarith, by show q.2 = 0; linarith⟩
  · exact far h1.1 h2.2 (by norm_num)
  · exact far h1.1 h2.2 (by norm_num)
  · have h5 : 10 / 16 + 1 / 8 * Real.sin (Real.pi * s) = 9 / 16 + 1 / 16 * q.2 := h3
    rcases hs0 (by linarith) with rfl | rfl
    · exact ⟨false, true, by simp, rfl, by simp at h5; show q.2 = 1; linarith⟩
    · exact ⟨true, true, by simp, rfl, by simp at h5; show q.2 = 1; linarith⟩

/-- **The barbell**: two arcs, each through a coupon, joined by an edge with a coupon. -/
def barbell {R Z Z' R' : D} (f : (Rᘁ : D) ⊗ R ⟶ Z) (g : Z ⟶ Z') (h : Z' ⟶ R' ⊗ (R'ᘁ : D)) :
    Diagram (Boundary.empty : Boundary D) Boundary.empty where
  graph := barbellGraph
  colouring := barbellColouring f g h
  strand := barbellStrand
  framing _ _ := (1, 0, 0)
  plaque := barbellPlaque
  boundary_covered top a ha := by cases top <;> exact ha.elim
  plaque_upward c q _ := by
    rw [barbellPlaque, fderiv_flatPlaque]
    norm_num
  strand_contDiff r := by
    fin_cases r
    exacts [contDiff_bow _ _, contDiff_vsegment _ _ _, contDiff_vsegment _ _ _, contDiff_bow _ _]
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_flatPlaque _ _ _
  framing_independent r s _ := by
    have hb : ∀ t a : ℝ, a ≠ 0 →
        LinearIndependent ℝ ![deriv (bow t a) s, ((1, 0, 0) : ℝ × ℝ × ℝ)] := by
      intro t a ha
      rw [(hasDerivAt_bow t a s).deriv, LinearIndependent.pair_iff]
      intro x y hxy
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add, add_zero,
        Prod.mk_eq_zero] at hxy
      refine ⟨?_, hxy.1⟩
      by_contra hx
      have h1 : Real.sin (Real.pi * s) = 0 := by simpa [hx, Real.pi_ne_zero] using hxy.2.1
      have h2 : Real.cos (Real.pi * s) = 0 := by simpa [hx, ha, Real.pi_ne_zero] using hxy.2.2
      simpa [h1, h2] using Real.sin_sq_add_cos_sq (Real.pi * s)
    have hv : ∀ t₀ t₁ : ℝ, t₁ - t₀ ≠ 0 → LinearIndependent ℝ
        ![deriv (vsegment (1 / 2, 1 / 2) t₀ t₁) s, ((1, 0, 0) : ℝ × ℝ × ℝ)] := by
      intro t₀ t₁ ht
      rw [deriv_vsegment]
      exact linearIndependent_vertical (v := (1, 0)) (by simp) ht
    fin_cases r
    exacts [hb _ _ (by norm_num), hv _ _ (by norm_num), hv _ _ (by norm_num), hb _ _ (by norm_num)]
  plaque_immersion c q _ := fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic r hr := by simp at hr
  strand_injective r r' s s' hs hs' h := by
    have h1 := barbellStrand_height r hs
    have h2 := barbellStrand_height r' hs'
    rw [h] at h1
    have hr : r = r' := by
      fin_cases r <;> fin_cases r' <;> first | rfl | (exfalso; norm_num at h1 h2; linarith)
    subst hr
    refine ⟨rfl, Or.inl ?_⟩
    fin_cases r
    exacts [bow_injOn _ _ hs hs' h, vsegment_injective _ (by norm_num) h,
      vsegment_injective _ (by norm_num) h, bow_injOn _ _ hs hs' h]
  plaque_injective c c' q q' hq hq' h := by
    have h1 := barbellPlaque_height c hq
    have h2 := barbellPlaque_height c' hq'
    rw [h] at h1
    have hc : c = c' := by
      fin_cases c <;> fin_cases c' <;> first | rfl | (exfalso; norm_num at h1 h2; linarith)
    subst hc
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque r c s q hs hq h := barbell_strand_plaque r c hs hq h
  legs_attached := barbell_legs
  strand_mem_openCube r s hs _ := by
    have h1 := barbellStrand_height r hs
    have h2 : (barbellStrand r s).2.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by fin_cases r <;> norm_num) h1.1,
        lt_of_le_of_lt h1.2 (by fin_cases r <;> norm_num)⟩
    have hb : ∀ t a : ℝ, (bow t a s).2.2 ∈ Ioo (0 : ℝ) 1 → bow t a s ∈ openCube := by
      refine fun t a h => ⟨⟨by norm_num [bow], ?_, ?_⟩, h⟩
      · show 0 < 1 / 2 - 1 / 36 * Real.cos (Real.pi * s)
        linarith [Real.cos_le_one (Real.pi * s)]
      · show 1 / 2 - 1 / 36 * Real.cos (Real.pi * s) < 1
        linarith [Real.neg_one_le_cos (Real.pi * s)]
    have hv : ∀ t₀ t₁ : ℝ, (vsegment (1 / 2, 1 / 2) t₀ t₁ s).2.2 ∈ Ioo (0 : ℝ) 1 →
        vsegment (1 / 2, 1 / 2) t₀ t₁ s ∈ openCube :=
      fun t₀ t₁ h => ⟨⟨by norm_num [vsegment], by norm_num [vsegment]⟩, h⟩
    fin_cases r
    exacts [hb _ _ h2, hv _ _ h2, hv _ _ h2, hb _ _ h2]
  plaque_mem_openCube c q hq := by
    have h1 := barbellPlaque_height c hq
    refine ⟨⟨by norm_num [barbellPlaque, flatPlaque], ?_, ?_⟩,
      lt_of_lt_of_le (by fin_cases c <;> norm_num) h1.1,
      lt_of_le_of_lt h1.2 (by fin_cases c <;> norm_num)⟩
    · show 0 < 5 / 12 + 1 / 6 * q.1
      linarith [hq.1.1]
    · show 5 / 12 + 1 / 6 * q.1 < 1
      linarith [hq.1.2]
  free_end b hb := (not_isFree_barbellGraph b hb).elim

/-! ### The two cycles -/

/-- The lower cycle of the barbell: an arc with its coupon. -/
def lowerCycle : Set (ℝ × ℝ × ℝ) :=
  barbellStrand 0 '' Icc 0 1 ∪ barbellPlaque 0 '' unitSquare

/-- The upper cycle. -/
def upperCycle : Set (ℝ × ℝ × ℝ) :=
  barbellStrand 3 '' Icc 0 1 ∪ barbellPlaque 2 '' unitSquare

theorem lowerCycle_height {p : ℝ × ℝ × ℝ} (hp : p ∈ lowerCycle) : p.2.2 ≤ 6 / 16 := by
  rcases hp with ⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩
  · exact (barbellStrand_height 0 hs).2.trans (by norm_num)
  · exact (barbellPlaque_height 0 hq).2

theorem upperCycle_height {p : ℝ × ℝ × ℝ} (hp : p ∈ upperCycle) : 9 / 16 ≤ p.2.2 := by
  rcases hp with ⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩
  · exact le_trans (by show (9 / 16 : ℝ) ≤ 10 / 16; norm_num) (barbellStrand_height 3 hs).1
  · exact (barbellPlaque_height 2 hq).1

theorem eq_zero_of_leg : ∀ (c : Fin 3) (top e : Bool),
    ((0 : Fin 4), e) ∈ barbellGraph.legs c top → c = 0 := by decide

theorem eq_two_of_leg : ∀ (c : Fin 3) (top e : Bool),
    ((3 : Fin 4), e) ∈ barbellGraph.legs c top → c = 2 := by decide

theorem lower_end : barbellStrand 0 0 = barbellPlaque 0 (1 / 3, 0) := by
  show bow (5 / 16) (-1 / 8) 0 = flatPlaque (1 / 2, 5 / 12, 5 / 16) (1 / 6) (1 / 16) (1 / 3, 0)
  simp only [bow, flatPlaque, mul_zero, Real.cos_zero, Real.sin_zero]
  norm_num

theorem upper_end : barbellStrand 3 0 = barbellPlaque 2 (1 / 3, 1) := by
  show bow (10 / 16) (1 / 8) 0 = flatPlaque (1 / 2, 5 / 12, 9 / 16) (1 / 6) (1 / 16) (1 / 3, 1)
  simp only [bow, flatPlaque, mul_zero, Real.cos_zero, Real.sin_zero]
  norm_num

/-- **The arcs with their coupons**: the edges of the colour `R` of the arcs, with the coupons that
they meet, are the two cycles. -/
theorem touch_barbell {R Z Z' : D} (hZ : Z ≠ R) (hZ' : Z' ≠ R) (f : (Rᘁ : D) ⊗ R ⟶ Z)
    (g : Z ⟶ Z') (h : Z' ⟶ R ⊗ (Rᘁ : D)) :
    {p | ∃ z ∈ (barbell f g h).figure.1, z.2.2.2 = R ∧ (z.1 = p ∨
      ∃ w ∈ (barbell f g h).figure.2, z.1 ∈ range w.1 ∧ p ∈ range w.1)} =
        lowerCycle ∪ upperCycle := by
  have key : ∀ r : Fin 4, (barbell f g h).colouring.ribbon r = R → r = 0 ∨ r = 3 := by
    intro r hr
    fin_cases r
    exacts [.inl rfl, (hZ hr).elim, (hZ' hr).elim, .inr rfl]
  have mem : ∀ (r : Fin 4) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∃ z ∈ (barbell f g h).figure.1,
      z.1 = barbellStrand r s ∧ z.2.2.2 = (barbell f g h).colouring.ribbon r := fun r s hs =>
    ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  ext p
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hr, rfl | ⟨w, ⟨c', rfl⟩, ⟨q, hq⟩, ⟨q', rfl⟩⟩⟩
    · rcases key r hr with rfl | rfl
      exacts [.inl (.inl ⟨s, hs, rfl⟩), .inr (.inl ⟨s, hs, rfl⟩)]
    · obtain ⟨e, top, hl, -, -⟩ := barbell_strand_plaque r c' hs q.2 hq.symm
      rcases key r hr with rfl | rfl
      · obtain rfl := eq_zero_of_leg c' top e hl
        exact .inl (.inr ⟨q', q'.2, rfl⟩)
      · obtain rfl := eq_two_of_leg c' top e hl
        exact .inr (.inr ⟨q', q'.2, rfl⟩)
  · rintro ((⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩))
    · obtain ⟨z, hz, h1, h2⟩ := mem 0 hs
      exact ⟨z, hz, h2, .inl h1⟩
    · obtain ⟨z, hz, h1, h2⟩ := mem 0 h0
      exact ⟨z, hz, h2, .inr ⟨_, ⟨(0 : Fin 3), rfl⟩,
        ⟨⟨(1 / 3, 0), by norm_num [unitSquare]⟩, (h1.trans lower_end).symm⟩, ⟨⟨q, hq⟩, rfl⟩⟩⟩
    · obtain ⟨z, hz, h1, h2⟩ := mem 3 hs
      exact ⟨z, hz, h2, .inl h1⟩
    · obtain ⟨z, hz, h1, h2⟩ := mem 3 h0
      exact ⟨z, hz, h2, .inr ⟨_, ⟨(2 : Fin 3), rfl⟩,
        ⟨⟨(1 / 3, 1), by norm_num [unitSquare]⟩, (h1.trans upper_end).symm⟩, ⟨⟨q, hq⟩, rfl⟩⟩⟩

/-- An arc with its coupon is connected. -/
theorem isConnected_arc {r : Fin 4} {c : Fin 3} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : barbellStrand r 0 = barbellPlaque c q) :
    _root_.IsConnected (barbellStrand r '' Icc 0 1 ∪ barbellPlaque c '' unitSquare) := by
  have hs : ContDiff ℝ ∞ (barbellStrand r) := by
    fin_cases r
    exacts [contDiff_bow _ _, contDiff_vsegment _ _ _, contDiff_vsegment _ _ _, contDiff_bow _ _]
  refine IsConnected.union ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, ⟨q, hq, h.symm⟩⟩
    ((isConnected_Icc zero_le_one).image _ hs.continuous.continuousOn)
    (IsConnected.image ⟨⟨q, hq⟩, ?_⟩ _ (contDiff_flatPlaque _ _ _).continuous.continuousOn)
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected

theorem isConnected_lowerCycle : _root_.IsConnected lowerCycle :=
  isConnected_arc (by norm_num [unitSquare]) lower_end

theorem isConnected_upperCycle : _root_.IsConnected upperCycle :=
  isConnected_arc (by norm_num [unitSquare]) upper_end

theorem lowerCycle_ne_upperCycle : lowerCycle ≠ upperCycle := fun h => by
  obtain ⟨p, hp⟩ := isConnected_lowerCycle.nonempty
  have h1 := (upperCycle_height (h ▸ hp)).trans (lowerCycle_height hp)
  norm_num at h1

/-- The component of a connected set in its union with a set that lies apart. -/
theorem connectedComponentIn_union {X : Type*} [TopologicalSpace X] {A B U V : Set X}
    (hA : _root_.IsConnected A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hAU : A ⊆ U)
    (hBV : B ⊆ V) {x : X} (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm (fun y hy => ?_)
    (hA.isPreconnected.subset_connectedComponentIn hx subset_union_left)
  have h := isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    ((connectedComponentIn_subset _ _).trans (union_subset_union hAU hBV))
    ⟨x, mem_connectedComponentIn (.inl hx), hAU hx⟩
  exact (connectedComponentIn_subset _ _ hy).resolve_right fun hB =>
    hUV.le_bot ⟨h hy, hBV hB⟩

/-- **The two cycles** are the connected components of their union. -/
theorem connectedComponentIn_cycles :
    connectedComponentIn (lowerCycle ∪ upperCycle) '' (lowerCycle ∪ upperCycle) =
      {lowerCycle, upperCycle} := by
  have hl : lowerCycle ⊆ {p | p.2.2 < 1 / 2} := fun p hp =>
    (lowerCycle_height hp).trans_lt (by norm_num)
  have hu : upperCycle ⊆ {p | 1 / 2 < p.2.2} := fun p hp =>
    lt_of_lt_of_le (by norm_num) (upperCycle_height hp)
  have hU : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 2} :=
    isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hV : IsOpen {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hUV : Disjoint {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 2} {p | 1 / 2 < p.2.2} :=
    disjoint_left.2 fun p (h : p.2.2 < 1 / 2) (h' : 1 / 2 < p.2.2) => lt_asymm h h'
  have h1 : ∀ x ∈ lowerCycle, connectedComponentIn (lowerCycle ∪ upperCycle) x = lowerCycle :=
    fun x hx => connectedComponentIn_union isConnected_lowerCycle hU hV hUV hl hu hx
  have h2 : ∀ x ∈ upperCycle, connectedComponentIn (lowerCycle ∪ upperCycle) x = upperCycle :=
    fun x hx => by
      rw [union_comm]
      exact connectedComponentIn_union isConnected_upperCycle hV hU hUV.symm hu hl hx
  rw [image_union, image_congr h1, image_congr h2, isConnected_lowerCycle.nonempty.image_const,
    isConnected_upperCycle.nonempty.image_const]
  rfl

end DGGPR
