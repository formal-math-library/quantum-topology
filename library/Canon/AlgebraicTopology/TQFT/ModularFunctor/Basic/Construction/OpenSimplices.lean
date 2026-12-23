import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]


namespace OpenSimplices

lemma circ_coord (u : stdPLCircle) :
    (∀ i, 0 ≤ (u : Fin (2 + 1) →₀ ℝ) i) ∧ ∑ i, (u : Fin (2 + 1) →₀ ℝ) i = 1 := by
  obtain ⟨u, hu⟩ := u
  have hS : Convex ℝ {x : Fin (2 + 1) →₀ ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    intro a ha b hb s t hs ht hst
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (ha.1 i)) (mul_nonneg ht (hb.1 i))
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2, mul_one, hst]
  rw [mem_space_iff] at hu
  obtain ⟨f, ⟨v, -, rfl⟩, hx⟩ := hu
  refine convexHull_min ?_ hS hx
  intro z hz
  rw [Finset.mem_coe, Finset.mem_image] at hz
  obtain ⟨i, -, rfl⟩ := hz
  refine ⟨fun j => ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · simp [Finsupp.single_apply]

lemma coord_le_one (u : stdPLCircle) (j : Fin (2 + 1)) : (u : Fin (2 + 1) →₀ ℝ) j ≤ 1 := by
  obtain ⟨h0, h1⟩ := circ_coord u
  rw [Fin.sum_univ_three] at h1
  fin_cases j <;> simp <;> linarith [h0 0, h0 1, h0 2]

def w1 : ℂ := ⟨-1 / 2, √3 / 2⟩
def w2 : ℂ := ⟨-1 / 2, -(√3 / 2)⟩

lemma om0 : Complex.exp (2 * Real.pi * Complex.I * ((((0 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = 1 := by
  simp

lemma om1 : Complex.exp (2 * Real.pi * Complex.I * ((((1 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = w1 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext
  all_goals simp [Complex.exp_re, Complex.exp_im, w1, h, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> norm_num

lemma om2 : Complex.exp (2 * Real.pi * Complex.I * ((((2 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = w2 := by
  have h : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  apply Complex.ext
  all_goals simp [Complex.exp_re, Complex.exp_im, w2, h, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> norm_num

lemma triEmb_eq (u : stdPLCircle) : triEmb u = (((u : Fin (2 + 1) →₀ ℝ) 0 : ℝ) : ℂ) +
    (((u : Fin (2 + 1) →₀ ℝ) 1 : ℝ) : ℂ) * w1 + (((u : Fin (2 + 1) →₀ ℝ) 2 : ℝ) : ℂ) * w2 := by
  rw [triEmb, Fin.sum_univ_three, om0, om1, om2, mul_one]

section Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

def IsBary (K : SimplicialComplex ℝ E) (lam : E → K.space → ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ y : K.space, (y : E) ∈ convexHull ℝ (s : Set E) →
    (∀ p, p ∉ s → lam p y = 0) ∧ (∀ p, 0 ≤ lam p y) ∧ ∑ p ∈ s, lam p y = 1 ∧
      ∑ p ∈ s, lam p y • p = (y : E)

lemma sub_of_relInt {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ relInt s) (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  by_contra h
  have hsub : s ∩ t ⊂ s := Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_left, fun he => h (Finset.inter_eq_left.1 he)⟩
  exact hx.2 _ hsub (by rw [Finset.coe_inter]; exact K.inter_subset_convexHull hs ht ⟨hx.1, hxt⟩)

omit [DecidableEq E] in
lemma card_le_two_of_bd {t : Finset E} (ht : t ∈ (K.boundary 2).faces) : t.card ≤ 2 := by
  obtain ⟨-, u, -, htu, hu, -⟩ := ht
  exact hu ▸ Finset.card_le_card htu

lemma card_le_of_bd {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ relInt s)
    (hb : x ∈ (K.boundary 2).space) : s.card ≤ 2 := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hb
  exact (Finset.card_le_card (sub_of_relInt hs ht.1 hx hxt)).trans (card_le_two_of_bd ht)

lemma lam_pos {lam : E → K.space → ℝ} (hl : IsBary K lam) {s : Finset E} (hs : s ∈ K.faces)
    {x : K.space} (hx : (x : E) ∈ relInt s) {p : E} (hp : p ∈ s) : 0 < lam p x := by
  obtain ⟨-, h0, h1, h2⟩ := hl s hs x hx.1
  refine (h0 p).lt_of_ne fun he => hx.2 _ (Finset.erase_ssubset hp) ?_
  have e1 : ∑ q ∈ s.erase p, lam q x = 1 := by
    rw [← h1, ← Finset.sum_erase_add _ _ hp, ← he, add_zero]
  have e2 : ∑ q ∈ s.erase p, lam q x • q = (x : E) := by
    rw [← h2, ← Finset.sum_erase_add _ _ hp, ← he, zero_smul, add_zero]
  rw [← e2]
  exact (convex_convexHull ℝ _).sum_mem (fun q _ => h0 q) e1
    (fun q hq => subset_convexHull ℝ _ hq)

lemma sub_of_pos {lam : E → K.space → ℝ} (hl : IsBary K lam) {s t : Finset E} (ht : t ∈ K.faces)
    {y : K.space} (hyt : (y : E) ∈ convexHull ℝ (t : Set E)) (hy : ∀ p ∈ s, 0 < lam p y) :
    s ⊆ t := fun p hp => by
  by_contra hpt
  have := (hl t ht y hyt).1 p hpt
  linarith [hy p hp]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sum3 {M : Type} [AddCommMonoid M] {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : E → M) : ∑ q ∈ ({a, b, c} : Finset E), f q = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

def wt3 (a b : E) (α β γ : ℝ) (q : E) : ℝ := if q = a then α else if q = b then β else γ

lemma sum3_wt {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : ℝ) :
    ∑ q ∈ ({a, b, c} : Finset E), wt3 a b α β γ q = α + β + γ ∧
      ∑ q ∈ ({a, b, c} : Finset E), wt3 a b α β γ q • q = α • a + β • b + γ • c := by
  rw [sum3 hab hac hbc, sum3 hab hac hbc]
  simp [wt3, hab.symm, hac.symm, hbc.symm]

lemma uniq3 {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hind : AffineIndependent ℝ ((↑) : ({a, b, c} : Finset E) → E)) {α β γ α' β' γ' : ℝ}
    (h1 : α + β + γ = α' + β' + γ')
    (h2 : α • a + β • b + γ • c = α' • a + β' • b + γ' • c) : α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨s1, s2⟩ := sum3_wt hab hac hbc α β γ
  obtain ⟨s1', s2'⟩ := sum3_wt hab hac hbc α' β' γ'
  have := hind.eq_of_sum_eq_sum_subtype (w₁ := wt3 a b α β γ) (w₂ := wt3 a b α' β' γ')
    (by rw [s1, s1', h1]) (by rw [s2, s2', h2])
  have ha := this a (by simp)
  have hb := this b (by simp)
  have hc := this c (by simp)
  simp only [wt3, hab.symm, hac.symm, hbc.symm, if_true, if_false] at ha hb hc
  exact ⟨ha, hb, hc⟩

lemma mem3 {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {α β γ : ℝ} (ha : 0 ≤ α)
    (hb : 0 ≤ β) (hc : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ convexHull ℝ ((({a, b, c} : Finset E)) : Set E) := by
  obtain ⟨s1, s2⟩ := sum3_wt hab hac hbc α β γ
  rw [← s2]
  refine (convex_convexHull ℝ _).sum_mem (fun q _ => ?_) (s1.trans h1)
    (fun q hq => subset_convexHull ℝ _ hq)
  unfold wt3; split_ifs <;> assumption

end Cx

section Tri
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

lemma continuous_coord (j : Fin (2 + 1)) :
    Continuous fun u : stdPLCircle => (u : Fin (2 + 1) →₀ ℝ) j :=
  (continuous_apply j).comp continuous_induced_dom

lemma notBd_tri (hcrit : NotBdCrit) {lam : E → K.space → ℝ} (hl : IsBary K lam)
    (hcont : ∀ p, Continuous (lam p)) {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ({a, b, c} : Finset E) ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, ({a, b, c} : Finset E) ⊆ t → t.card ≤ 3)
    {x : K.space} (hx : (x : E) ∈ relInt ({a, b, c} : Finset E)) : ¬ Bd x := by
  set s : Finset E := {a, b, c} with hs_def
  have hcard : s.card = 3 := by
    rw [hs_def, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hxa : 0 < lam a x := lam_pos hl hs hx (by simp [s])
  have hxb : 0 < lam b x := lam_pos hl hs hx (by simp [s])
  have hxc : 0 < lam c x := lam_pos hl hs hx (by simp [s])
  have bary : ∀ y : K.space, (y : E) ∈ convexHull ℝ (s : Set E) →
      lam a y + lam b y + lam c y = 1 ∧ lam a y • a + lam b y • b + lam c y • c = y := by
    intro y hy
    obtain ⟨-, -, h1, h2⟩ := hl s hs y hy
    rw [sum3 hab hac hbc] at h1 h2
    exact ⟨h1, h2⟩
  have hullN : ∀ y : K.space, 0 < lam a y → 0 < lam b y → 0 < lam c y →
      (y : E) ∈ convexHull ℝ (s : Set E) := by
    intro y ha hb hc
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 y.2
    have hst : s ⊆ t := sub_of_pos hl ht hyt (by simp [s, ha, hb, hc])
    rwa [Finset.eq_of_subset_of_card_le hst (hcard ▸ hmax t ht hst)]
  obtain ⟨bx1, bx2⟩ := bary x hx.1
  have hind := K.indep hs
  let N : Set K.space := {y | 0 < lam a y ∧ 0 < lam b y ∧ 0 < lam c y}
  have hN : IsOpen N := (isOpen_lt continuous_const (hcont a)).inter
    ((isOpen_lt continuous_const (hcont b)).inter (isOpen_lt continuous_const (hcont c)))
  let Ψ : K.space → ℂ := fun y => ((lam a y - lam a x : ℝ) : ℂ) +
    ((lam b y - lam b x : ℝ) : ℂ) * w1 + ((lam c y - lam c x : ℝ) : ℂ) * w2
  have hΨ : Continuous Ψ := by
    have := hcont a; have := hcont b; have := hcont c
    fun_prop
  refine hcrit K.space x N Ψ hN ⟨hxa, hxb, hxc⟩ hΨ.continuousOn ?_ ?_
  · intro y hy
    constructor
    · intro h0
      obtain ⟨by1, by2⟩ := bary y (hullN y hy.1 hy.2.1 hy.2.2)
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp [Ψ, w1, w2] at hre him
      have h3 : (0 : ℝ) < √3 := by positivity
      have hm : (lam b y - lam b x - (lam c y - lam c x)) * √3 = 0 := by linear_combination 2 * him
      rcases mul_eq_zero.1 hm with h | h
      · have ea : lam a y = lam a x := by linarith
        have eb : lam b y = lam b x := by linarith
        have ec : lam c y = lam c x := by linarith
        apply Subtype.ext
        rw [← by2, ← bx2, ea, eb, ec]
      · exact absurd h h3.ne'
    · rintro rfl
      simp [Ψ]
  · intro N' hN'
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN'
    set m := min (lam a x) (min (lam b x) (lam c x)) with hm
    have hm0 : 0 < m := lt_min hxa (lt_min hxb hxc)
    set C := ‖a‖ + ‖b‖ + ‖c‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    set ε := min (m / 2) (r / (2 * C)) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεm : ε ≤ m / 2 := min_le_left _ _
    have hεr : ε * C ≤ r / 2 := by
      have := min_le_right (m / 2) (r / (2 * C))
      rw [← hε] at this
      calc ε * C ≤ r / (2 * C) * C := by gcongr
        _ = r / 2 := by field_simp
    have hma : m ≤ lam a x := min_le_left _ _
    have hmb : m ≤ lam b x := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ lam c x := (min_le_right _ _).trans (min_le_right _ _)
    let co : stdPLCircle → Fin (2 + 1) → ℝ := fun u j => (u : Fin (2 + 1) →₀ ℝ) j
    let g : stdPLCircle → E := fun u => (lam a x + ε * (co u 0 - 1 / 3)) • a +
      (lam b x + ε * (co u 1 - 1 / 3)) • b + (lam c x + ε * (co u 2 - 1 / 3)) • c
    have hco : ∀ u, 0 ≤ co u 0 ∧ 0 ≤ co u 1 ∧ 0 ≤ co u 2 ∧ co u 0 + co u 1 + co u 2 = 1 := by
      intro u
      obtain ⟨h0, h1⟩ := circ_coord u
      rw [Fin.sum_univ_three] at h1
      exact ⟨h0 0, h0 1, h0 2, h1⟩
    have hpos : ∀ u, 0 < lam a x + ε * (co u 0 - 1 / 3) ∧ 0 < lam b x + ε * (co u 1 - 1 / 3) ∧
        0 < lam c x + ε * (co u 2 - 1 / 3) := by
      intro u
      obtain ⟨h0, h1, h2, -⟩ := hco u
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    have hsum : ∀ u, (lam a x + ε * (co u 0 - 1 / 3)) + (lam b x + ε * (co u 1 - 1 / 3)) +
        (lam c x + ε * (co u 2 - 1 / 3)) = 1 := by
      intro u
      obtain ⟨-, -, -, h⟩ := hco u
      linear_combination bx1 + ε * h
    have hmem : ∀ u, g u ∈ K.space := fun u => mem_space_iff.2 ⟨s, hs,
      mem3 hab hac hbc (hpos u).1.le (hpos u).2.1.le (hpos u).2.2.le (hsum u)⟩
    let G : stdPLCircle → K.space := fun u => ⟨g u, hmem u⟩
    have hG : Continuous G := by
      refine Continuous.subtype_mk ?_ _
      have := continuous_coord 0; have := continuous_coord 1; have := continuous_coord 2
      simp only [g, co]
      fun_prop
    have hlamG : ∀ u, lam a (G u) = lam a x + ε * (co u 0 - 1 / 3) ∧
        lam b (G u) = lam b x + ε * (co u 1 - 1 / 3) ∧
        lam c (G u) = lam c x + ε * (co u 2 - 1 / 3) := by
      intro u
      have hu : ((G u : K.space) : E) ∈ convexHull ℝ (s : Set E) :=
        mem3 hab hac hbc (hpos u).1.le (hpos u).2.1.le (hpos u).2.2.le (hsum u)
      obtain ⟨h1, h2⟩ := bary (G u) hu
      exact uniq3 hab hac hbc hind (h1.trans (hsum u).symm) h2
    refine ⟨G (vtx 0), stdLoop.map hG, ε, hε0, ?_, fun t => ?_⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨la, lb, lc⟩ := hlamG (stdLoop t)
      refine ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        show ‖((G (stdLoop t) : K.space) : E) - (x : E)‖ < r
        set u := stdLoop t
        obtain ⟨h0, h1, h2, -⟩ := hco u
        have e : ((G u : K.space) : E) - (x : E) =
            ε • ((co u 0 - 1 / 3) • a + (co u 1 - 1 / 3) • b + (co u 2 - 1 / 3) • c) := by
          show g u - (x : E) = _
          rw [← bx2]
          simp only [g, smul_add, add_smul, smul_smul]
          abel
        have k0 : |co u 0 - 1 / 3| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [coord_le_one u 0]⟩
        have k1 : |co u 1 - 1 / 3| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [coord_le_one u 1]⟩
        have k2 : |co u 2 - 1 / 3| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [coord_le_one u 2]⟩
        have hnorm : ‖(co u 0 - 1 / 3) • a + (co u 1 - 1 / 3) • b + (co u 2 - 1 / 3) • c‖ ≤
            ‖a‖ + ‖b‖ + ‖c‖ := by
          refine (norm_add₃_le).trans ?_
          simp only [norm_smul, Real.norm_eq_abs]
          gcongr
          · exact mul_le_of_le_one_left (norm_nonneg _) k0
          · exact mul_le_of_le_one_left (norm_nonneg _) k1
          · exact mul_le_of_le_one_left (norm_nonneg _) k2
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        calc ε * ‖(co u 0 - 1 / 3) • a + (co u 1 - 1 / 3) • b + (co u 2 - 1 / 3) • c‖
            ≤ ε * C := by gcongr; linarith
          _ < r := by linarith
      · exact ⟨la ▸ (hpos _).1, lb ▸ (hpos _).2.1, lc ▸ (hpos _).2.2⟩
    · show Ψ (G (stdLoop t)) = ε * triEmb (stdLoop t)
      obtain ⟨la, lb, lc⟩ := hlamG (stdLoop t)
      simp only [Ψ, la, lb, lc, triEmb_eq]
      apply Complex.ext <;> simp [w1, w2, co] <;> ring

end Tri

def T0 : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma convex_T0 : Convex ℝ T0 := by
  intro z hz y hy s t hs ht hst
  simp only [T0, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at *
  refine ⟨add_nonneg (mul_nonneg hs hz.1) (mul_nonneg ht hy.1),
    add_nonneg (mul_nonneg hs hz.2.1) (mul_nonneg ht hy.2.1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hz.2.2 hs, mul_le_mul_of_nonneg_left hy.2.2 ht]

lemma interior_T0 : (interior T0).Nonempty := by
  have hU : {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} ⊆ interior T0 := by
    refine interior_maximal ?_ ?_
    · rintro z ⟨h1, h2, h3⟩
      exact ⟨h1.le, h2.le, h3.le⟩
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  refine ⟨(1 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.I, hU ?_⟩
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  norm_num

lemma notMem_interior_T0 (z : ℂ) (hz : z.im = 0) : z ∉ interior T0 := by
  intro h
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  have hm : z - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have := (hb hm).2.1
  simp [hz] at this
  linarith

section Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

lemma bd_edge (hloc : BdLocal) (hconv : BdConvex) {lam : E → K.space → ℝ} (hl : IsBary K lam)
    (hcont : ∀ p, Continuous (lam p)) {v w a : E} (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (hs : ({v, w} : Finset E) ∈ K.faces) (ht : ({v, w, a} : Finset E) ∈ K.faces)
    (hN : ∀ y : K.space, 0 < lam v y → 0 < lam w y →
      (y : E) ∈ convexHull ℝ (({v, w, a} : Finset E) : Set E))
    {x : K.space} (hx : (x : E) ∈ relInt ({v, w} : Finset E)) : Bd x := by
  have hxv : 0 < lam v x := lam_pos hl hs hx (by simp)
  have hxw : 0 < lam w x := lam_pos hl hs hx (by simp)
  have hxa : lam a x = 0 := (hl _ hs x hx.1).1 a (by simp [hva.symm, hwa.symm])
  have hind := K.indep ht
  have bary : ∀ y : K.space, (y : E) ∈ convexHull ℝ (({v, w, a} : Finset E) : Set E) →
      (∀ p, 0 ≤ lam p y) ∧ lam v y + lam w y + lam a y = 1 ∧
        lam v y • v + lam w y • w + lam a y • a = y := by
    intro y hy
    obtain ⟨-, h0, h1, h2⟩ := hl _ ht y hy
    rw [sum3 hvw hva hwa] at h1 h2
    exact ⟨h0, h1, h2⟩
  let N : Set K.space := {y | 0 < lam v y ∧ 0 < lam w y}
  have hNo : IsOpen N :=
    (isOpen_lt continuous_const (hcont v)).inter (isOpen_lt continuous_const (hcont w))
  let M : Set T0 := {z | 0 < (z : ℂ).re ∧ 0 < 1 - (z : ℂ).re - (z : ℂ).im}
  have hMo : IsOpen M :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_const.sub
        (Complex.continuous_re.comp continuous_subtype_val)).sub
          (Complex.continuous_im.comp continuous_subtype_val)))
  let θ : K.space → ℂ := fun y => (lam w y : ℂ) + (lam a y : ℂ) * Complex.I
  have hθ : Continuous θ := by
    have := hcont w; have := hcont a
    fun_prop
  have hθre : ∀ y, (θ y).re = lam w y := fun y => by simp [θ]
  have hθim : ∀ y, (θ y).im = lam a y := fun y => by simp [θ]
  let ψ : ℂ → E := fun z => (1 - z.re - z.im) • v + z.re • w + z.im • a
  have hψ : Continuous ψ := by fun_prop
  have hψmem : ∀ z ∈ T0, ψ z ∈ convexHull ℝ (({v, w, a} : Finset E) : Set E) := fun z hz =>
    mem3 hvw hva hwa (by linarith [hz.2.2]) hz.1 hz.2.1 (by ring)
  have hψsp : ∀ z ∈ T0, ψ z ∈ K.space := fun z hz => mem_space_iff.2 ⟨_, ht, hψmem z hz⟩
  have hψlam : ∀ z (hz : z ∈ T0), lam v ⟨ψ z, hψsp z hz⟩ = 1 - z.re - z.im ∧
      lam w ⟨ψ z, hψsp z hz⟩ = z.re ∧ lam a ⟨ψ z, hψsp z hz⟩ = z.im := by
    intro z hz
    obtain ⟨-, h1, h2⟩ := bary ⟨ψ z, hψsp z hz⟩ (hψmem z hz)
    exact uniq3 hvw hva hwa hind (h1.trans (by ring)) h2
  have hyT : ∀ y : N, θ y ∈ T0 := fun y => by
    obtain ⟨h0, h1, -⟩ := bary y (hN y y.2.1 y.2.2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hθre]; exact h0 w
    · rw [hθim]; exact h0 a
    · rw [hθre, hθim]; linarith [h0 v]
  have hyM : ∀ y : N, (⟨θ y, hyT y⟩ : T0) ∈ M := fun y => by
    obtain ⟨-, h1, -⟩ := bary y (hN y y.2.1 y.2.2)
    refine ⟨?_, ?_⟩
    · show 0 < (θ y).re
      rw [hθre]; exact y.2.2
    · show 0 < 1 - (θ y).re - (θ y).im
      rw [hθre, hθim]; linarith [y.2.1]
  have hzN : ∀ z : M, (⟨ψ z.1.1, hψsp _ z.1.2⟩ : K.space) ∈ N := fun z => by
    obtain ⟨h1, h2, -⟩ := hψlam _ z.1.2
    exact ⟨h1 ▸ z.2.2, h2 ▸ z.2.1⟩
  let e : N ≃ₜ M :=
    { toFun := fun y => ⟨⟨θ y, hyT y⟩, hyM y⟩
      invFun := fun z => ⟨⟨ψ z.1.1, hψsp _ z.1.2⟩, hzN z⟩
      left_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        obtain ⟨-, h1, h2⟩ := bary y (hN y y.2.1 y.2.2)
        show (1 - (θ y).re - (θ y).im) • v + (θ y).re • w + (θ y).im • a = (y : E)
        rw [hθre, hθim, show 1 - lam w y - lam a y = lam v y by linarith]
        exact h2
      right_inv := fun z => by
        apply Subtype.ext; apply Subtype.ext
        obtain ⟨-, h2, h3⟩ := hψlam _ z.1.2
        show θ ⟨ψ z.1.1, hψsp _ z.1.2⟩ = z.1.1
        apply Complex.ext
        · rw [hθre, h2]
        · rw [hθim, h3]
      continuous_toFun := ((hθ.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((hψ.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  have hxN : x ∈ N := ⟨hxv, hxw⟩
  have hp : (((e ⟨x, hxN⟩ : M) : T0) : ℂ) ∉ interior T0 :=
    notMem_interior_T0 _ (by show (θ x).im = 0; rw [hθim, hxa])
  have b1 : Bd ((e ⟨x, hxN⟩ : M) : T0) := hconv T0 convex_T0 interior_T0 _ hp
  have b2 : Bd (e ⟨x, hxN⟩) := (hloc M T0 Subtype.val hMo.isOpenEmbedding_subtypeVal _).1 b1
  have b3 : Bd (⟨x, hxN⟩ : N) := (hloc N M e e.isOpenEmbedding _).1 b2
  exact (hloc N K.space Subtype.val hNo.isOpenEmbedding_subtypeVal ⟨x, hxN⟩).2 b3

end Edge

end OpenSimplices

namespace OpenSimplices
theorem bdFace3 (h1 : FaceCard) (h2 : NotBdCrit) (h3 : BaryCoord) : BdFace 3 := by
  intro Y s hs hcard x hx
  obtain ⟨lam, hcont, hl⟩ := h3 Y
  have hnb : (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∉ (Y.pl.complex.boundary 2).space :=
    fun hb => by have := card_le_of_bd hs hx hb; omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  exact iff_of_false (notBd_tri h2 hl hcont hab hac hbc hs (fun t ht _ => h1 Y t ht) hx) hnb
end OpenSimplices

namespace OpenSimplices
theorem bdIn2 (h1 : FaceCard) (h3 : BaryCoord) (h4 : BdLocal) (h5 : BdConvex) : BdIn 2 := by
  intro Y s hs hcard x hx hb
  obtain ⟨lam, hcont, hl⟩ := h3 Y
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨t0, ht0, hxt0⟩ := mem_space_iff.1 hb
  have hst0 := sub_of_relInt hs ht0.1 hx hxt0
  obtain ⟨-, u, -, ht0u, hucard, huniq⟩ := ht0
  have hsu : ({v, w} : Finset _) = u :=
    Finset.eq_of_subset_of_card_le (hst0.trans ht0u) (by rw [hucard, hcard])
  subst hsu
  obtain ⟨t, ⟨ht, hst, htcard⟩, htuniq⟩ := huniq
  have hsd : (t \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst, htcard, hcard]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hsd
  have haT : a ∈ t ∧ a ∉ ({v, w} : Finset _) :=
    Finset.mem_sdiff.1 (by rw [ha]; exact Finset.mem_singleton_self a)
  have hva : v ≠ a := fun h => haT.2 (by simp [h])
  have hwa : w ≠ a := fun h => haT.2 (by simp [h])
  have htE : ({v, w, a} : Finset _) = t := by
    refine Finset.eq_of_subset_of_card_le ?_
      (by rw [htcard, Finset.card_eq_three.2 ⟨v, w, a, hvw, hva, hwa, rfl⟩])
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hst (by simp)
    · exact hst (by simp)
    · exact haT.1
  subst htE
  refine bd_edge h4 h5 hl hcont hvw hva hwa hs ht (fun y hv hw => ?_) hx
  obtain ⟨t', ht', hyt'⟩ := mem_space_iff.1 y.2
  have hst' : ({v, w} : Finset _) ⊆ t' := sub_of_pos hl ht' hyt' (by simp [hv, hw])
  have hc2 : 2 ≤ t'.card := by have := Finset.card_le_card hst'; omega
  have hc3 := h1 Y t' ht'
  rcases (by omega : t'.card = 2 ∨ t'.card = 2 + 1) with hc | hc
  · have := Finset.eq_of_subset_of_card_le hst' (by rw [hc, hcard])
    rw [← this] at hyt'
    refine convexHull_mono ?_ hyt'
    intro q
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    tauto
  · rw [htuniq t' ⟨ht', hst', hc⟩] at hyt'
    exact hyt'

end OpenSimplices


namespace OpenSimplices.Edges

lemma circ_coord (u : stdPLCircle) :
    (∀ i, 0 ≤ (u : Fin (2 + 1) →₀ ℝ) i) ∧ ∑ i, (u : Fin (2 + 1) →₀ ℝ) i = 1 := by
  obtain ⟨u, hu⟩ := u
  have hS : Convex ℝ {x : Fin (2 + 1) →₀ ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    intro a ha b hb s t hs ht hst
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (ha.1 i)) (mul_nonneg ht (hb.1 i))
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2, mul_one, hst]
  rw [mem_space_iff] at hu
  obtain ⟨f, ⟨v, -, rfl⟩, hx⟩ := hu
  refine convexHull_min ?_ hS hx
  intro z hz
  rw [Finset.mem_coe, Finset.mem_image] at hz
  obtain ⟨i, -, rfl⟩ := hz
  refine ⟨fun j => ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · simp [Finsupp.single_apply]

lemma coord_le_one (u : stdPLCircle) (j : Fin (2 + 1)) : (u : Fin (2 + 1) →₀ ℝ) j ≤ 1 := by
  obtain ⟨h0, h1⟩ := circ_coord u
  rw [Fin.sum_univ_three] at h1
  fin_cases j <;> simp <;> linarith [h0 0, h0 1, h0 2]

def w1 : ℂ := ⟨-1 / 2, √3 / 2⟩
def w2 : ℂ := ⟨-1 / 2, -(√3 / 2)⟩

lemma om0 : Complex.exp (2 * Real.pi * Complex.I * ((((0 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = 1 := by
  simp

lemma om1 : Complex.exp (2 * Real.pi * Complex.I * ((((1 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = w1 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext
  all_goals simp [Complex.exp_re, Complex.exp_im, w1, h, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> norm_num

lemma om2 : Complex.exp (2 * Real.pi * Complex.I * ((((2 : Fin (2 + 1)) : ℕ) : ℂ)) / 3) = w2 := by
  have h : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  apply Complex.ext
  all_goals simp [Complex.exp_re, Complex.exp_im, w2, h, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> norm_num

lemma triEmb_eq (u : stdPLCircle) : triEmb u = (((u : Fin (2 + 1) →₀ ℝ) 0 : ℝ) : ℂ) +
    (((u : Fin (2 + 1) →₀ ℝ) 1 : ℝ) : ℂ) * w1 + (((u : Fin (2 + 1) →₀ ℝ) 2 : ℝ) : ℂ) * w2 := by
  rw [triEmb, Fin.sum_univ_three, om0, om1, om2, mul_one]

section Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

def IsBary (K : SimplicialComplex ℝ E) (lam : E → K.space → ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ y : K.space, (y : E) ∈ convexHull ℝ (s : Set E) →
    (∀ p, p ∉ s → lam p y = 0) ∧ (∀ p, 0 ≤ lam p y) ∧ ∑ p ∈ s, lam p y = 1 ∧
      ∑ p ∈ s, lam p y • p = (y : E)

lemma sub_of_relInt {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ relInt s) (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  by_contra h
  have hsub : s ∩ t ⊂ s := Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_left, fun he => h (Finset.inter_eq_left.1 he)⟩
  exact hx.2 _ hsub (by rw [Finset.coe_inter]; exact K.inter_subset_convexHull hs ht ⟨hx.1, hxt⟩)

omit [DecidableEq E] in
lemma card_le_two_of_bd {t : Finset E} (ht : t ∈ (K.boundary 2).faces) : t.card ≤ 2 := by
  obtain ⟨-, u, -, htu, hu, -⟩ := ht
  exact hu ▸ Finset.card_le_card htu

lemma card_le_of_bd {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ relInt s)
    (hb : x ∈ (K.boundary 2).space) : s.card ≤ 2 := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hb
  exact (Finset.card_le_card (sub_of_relInt hs ht.1 hx hxt)).trans (card_le_two_of_bd ht)

lemma lam_pos {lam : E → K.space → ℝ} (hl : IsBary K lam) {s : Finset E} (hs : s ∈ K.faces)
    {x : K.space} (hx : (x : E) ∈ relInt s) {p : E} (hp : p ∈ s) : 0 < lam p x := by
  obtain ⟨-, h0, h1, h2⟩ := hl s hs x hx.1
  refine (h0 p).lt_of_ne fun he => hx.2 _ (Finset.erase_ssubset hp) ?_
  have e1 : ∑ q ∈ s.erase p, lam q x = 1 := by
    rw [← h1, ← Finset.sum_erase_add _ _ hp, ← he, add_zero]
  have e2 : ∑ q ∈ s.erase p, lam q x • q = (x : E) := by
    rw [← h2, ← Finset.sum_erase_add _ _ hp, ← he, zero_smul, add_zero]
  rw [← e2]
  exact (convex_convexHull ℝ _).sum_mem (fun q _ => h0 q) e1
    (fun q hq => subset_convexHull ℝ _ hq)

lemma sub_of_pos {lam : E → K.space → ℝ} (hl : IsBary K lam) {s t : Finset E} (ht : t ∈ K.faces)
    {y : K.space} (hyt : (y : E) ∈ convexHull ℝ (t : Set E)) (hy : ∀ p ∈ s, 0 < lam p y) :
    s ⊆ t := fun p hp => by
  by_contra hpt
  have := (hl t ht y hyt).1 p hpt
  linarith [hy p hp]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sum3 {M : Type} [AddCommMonoid M] {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : E → M) : ∑ q ∈ ({a, b, c} : Finset E), f q = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

def wt3 (a b : E) (α β γ : ℝ) (q : E) : ℝ := if q = a then α else if q = b then β else γ

lemma sum3_wt {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : ℝ) :
    ∑ q ∈ ({a, b, c} : Finset E), wt3 a b α β γ q = α + β + γ ∧
      ∑ q ∈ ({a, b, c} : Finset E), wt3 a b α β γ q • q = α • a + β • b + γ • c := by
  rw [sum3 hab hac hbc, sum3 hab hac hbc]
  simp [wt3, hab.symm, hac.symm, hbc.symm]

lemma uniq3 {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hind : AffineIndependent ℝ ((↑) : ({a, b, c} : Finset E) → E)) {α β γ α' β' γ' : ℝ}
    (h1 : α + β + γ = α' + β' + γ')
    (h2 : α • a + β • b + γ • c = α' • a + β' • b + γ' • c) : α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨s1, s2⟩ := sum3_wt hab hac hbc α β γ
  obtain ⟨s1', s2'⟩ := sum3_wt hab hac hbc α' β' γ'
  have := hind.eq_of_sum_eq_sum_subtype (w₁ := wt3 a b α β γ) (w₂ := wt3 a b α' β' γ')
    (by rw [s1, s1', h1]) (by rw [s2, s2', h2])
  have ha := this a (by simp)
  have hb := this b (by simp)
  have hc := this c (by simp)
  simp only [wt3, hab.symm, hac.symm, hbc.symm, if_true, if_false] at ha hb hc
  exact ⟨ha, hb, hc⟩

lemma mem3 {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {α β γ : ℝ} (ha : 0 ≤ α)
    (hb : 0 ≤ β) (hc : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ convexHull ℝ ((({a, b, c} : Finset E)) : Set E) := by
  obtain ⟨s1, s2⟩ := sum3_wt hab hac hbc α β γ
  rw [← s2]
  refine (convex_convexHull ℝ _).sum_mem (fun q _ => ?_) (s1.trans h1)
    (fun q hq => subset_convexHull ℝ _ hq)
  unfold wt3; split_ifs <;> assumption

end Cx

lemma continuous_coord (j : Fin (2 + 1)) :
    Continuous fun u : stdPLCircle => (u : Fin (2 + 1) →₀ ℝ) j :=
  (continuous_apply j).comp continuous_induced_dom

lemma continuous_triEmb : Continuous triEmb := by
  have e : triEmb = fun u : stdPLCircle => (((u : Fin (2 + 1) →₀ ℝ) 0 : ℝ) : ℂ) +
      (((u : Fin (2 + 1) →₀ ℝ) 1 : ℝ) : ℂ) * w1 + (((u : Fin (2 + 1) →₀ ℝ) 2 : ℝ) : ℂ) * w2 :=
    funext triEmb_eq
  rw [e]
  have := continuous_coord 0; have := continuous_coord 1; have := continuous_coord 2
  fun_prop

lemma triEmb_bd (u : stdPLCircle) : |(triEmb u).re| ≤ 1 ∧ |(triEmb u).im| ≤ 1 := by
  obtain ⟨h0, h1⟩ := circ_coord u
  rw [Fin.sum_univ_three] at h1
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  rw [triEmb_eq]
  simp only [w1, w2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

section Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma apex {v w : E} (hvw : v ≠ w) {t : Finset E} (hst : ({v, w} : Finset E) ⊆ t)
    (hc : t.card = 3) : ∃ a, v ≠ a ∧ w ≠ a ∧ t = {v, w, a} := by
  have hsd : (t \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst, hc, Finset.card_pair hvw]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hsd
  have haT : a ∈ t ∧ a ∉ ({v, w} : Finset E) :=
    Finset.mem_sdiff.1 (by rw [ha]; exact Finset.mem_singleton_self a)
  have hva : v ≠ a := fun h => haT.2 (by simp [h])
  have hwa : w ≠ a := fun h => haT.2 (by simp [h])
  refine ⟨a, hva, hwa, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hst (by simp)
    · exact hst (by simp)
    · exact haT.1
  · rw [hc, Finset.card_eq_three.2 ⟨v, w, a, hvw, hva, hwa, rfl⟩]

lemma notBd_edge (hcrit : NotBdCrit) {lam : E → K.space → ℝ} (hl : IsBary K lam)
    (hcont : ∀ p, Continuous (lam p)) {v w a₁ a₂ : E} (hvw : v ≠ w) (hv1 : v ≠ a₁)
    (hw1 : w ≠ a₁) (hv2 : v ≠ a₂) (hw2 : w ≠ a₂) (h12 : a₁ ≠ a₂)
    (hs : ({v, w} : Finset E) ∈ K.faces) (ht1 : ({v, w, a₁} : Finset E) ∈ K.faces)
    (ht2 : ({v, w, a₂} : Finset E) ∈ K.faces)
    (hN : ∀ y : K.space, 0 < lam v y → 0 < lam w y →
      (y : E) ∈ convexHull ℝ (({v, w} : Finset E) : Set E) ∨ ∃ a, v ≠ a ∧ w ≠ a ∧
        ({v, w, a} : Finset E) ∈ K.faces ∧ (y : E) ∈ convexHull ℝ (({v, w, a} : Finset E) : Set E))
    {x : K.space} (hx : (x : E) ∈ relInt ({v, w} : Finset E)) : ¬ Bd x := by
  have hxv : 0 < lam v x := lam_pos hl hs hx (by simp)
  have hxw : 0 < lam w x := lam_pos hl hs hx (by simp)
  have hx1 : lam a₁ x = 0 := (hl _ hs x hx.1).1 a₁ (by simp [hv1.symm, hw1.symm])
  have bary2 : ∀ y : K.space, (y : E) ∈ convexHull ℝ (({v, w} : Finset E) : Set E) →
      (∀ p, p ∉ ({v, w} : Finset E) → lam p y = 0) ∧ lam v y + lam w y = 1 ∧
        lam v y • v + lam w y • w = y := by
    intro y hy
    obtain ⟨h0, -, h1, h2⟩ := hl _ hs y hy
    rw [Finset.sum_pair hvw] at h1 h2
    exact ⟨h0, h1, h2⟩
  have bary3 : ∀ a, v ≠ a → w ≠ a → ({v, w, a} : Finset E) ∈ K.faces → ∀ y : K.space,
      (y : E) ∈ convexHull ℝ (({v, w, a} : Finset E) : Set E) →
      (∀ p, p ∉ ({v, w, a} : Finset E) → lam p y = 0) ∧ (∀ p, 0 ≤ lam p y) ∧
        lam v y + lam w y + lam a y = 1 ∧ lam v y • v + lam w y • w + lam a y • a = y := by
    intro a hva hwa ht y hy
    obtain ⟨h0, h0', h1, h2⟩ := hl _ ht y hy
    rw [sum3 hvw hva hwa] at h1 h2
    exact ⟨h0, h0', h1, h2⟩
  obtain ⟨-, bx1, bx2⟩ := bary2 x hx.1
  set μ := lam w x with hμ
  have hvx : lam v x = 1 - μ := by linarith
  let N : Set K.space := {y | 0 < lam v y ∧ 0 < lam w y}
  have hNo : IsOpen N :=
    (isOpen_lt continuous_const (hcont v)).inter (isOpen_lt continuous_const (hcont w))
  let Ψ : K.space → ℂ := fun y => (((1 - μ) * lam w y - μ * lam v y : ℝ) : ℂ) +
    ((2 * lam a₁ y + lam v y + lam w y - 1 : ℝ) : ℂ) * Complex.I
  have hΨ : Continuous Ψ := by
    have := hcont v; have := hcont w; have := hcont a₁
    fun_prop
  have hΨre : ∀ y, (Ψ y).re = (1 - μ) * lam w y - μ * lam v y := fun y => by simp [Ψ]
  have hΨim : ∀ y, (Ψ y).im = 2 * lam a₁ y + lam v y + lam w y - 1 := fun y => by simp [Ψ]
  have hxN : x ∈ N := ⟨hxv, hxw⟩
  refine hcrit K.space x N Ψ hNo hxN hΨ.continuousOn ?_ ?_
  · intro y hy
    constructor
    · intro h0
      have hre := hΨre y; have him := hΨim y
      rw [h0, Complex.zero_re] at hre
      rw [h0, Complex.zero_im] at him
      have key : lam v y + lam w y = 1 → lam v y • v + lam w y • w = (y : E) → y = x := by
        intro e1 e2
        have ew : lam w y = μ := by nlinarith
        have ev : lam v y = 1 - μ := by linarith
        apply Subtype.ext
        rw [← e2, ← bx2, ev, ew, hvx]
      rcases hN y hy.1 hy.2 with hy2 | ⟨a, hva, hwa, ht, hy3⟩
      · obtain ⟨-, e1, e2⟩ := bary2 y hy2
        exact key e1 e2
      · obtain ⟨hz, -, e1, e2⟩ := bary3 a hva hwa ht y hy3
        have ha0 : lam a y = 0 := by
          by_cases ha : a = a₁
          · subst ha; linarith
          · have : lam a₁ y = 0 := hz a₁ (by simp [hv1.symm, hw1.symm, Ne.symm ha])
            linarith
        rw [ha0, zero_smul, add_zero] at e2
        exact key (by linarith) e2
    · rintro rfl
      apply Complex.ext
      · rw [hΨre, hvx, Complex.zero_re]; ring
      · rw [hΨim, hx1, Complex.zero_im]; linarith
  · intro N' hN'
    let cv : ℂ → ℝ := fun z => (1 - μ) * (1 - |z.im|) - z.re
    let cw : ℂ → ℝ := fun z => μ * (1 - |z.im|) + z.re
    let g : ℂ → E := fun z => cv z • v + cw z • w + max z.im 0 • a₁ + max (-z.im) 0 • a₂
    have hg : Continuous g := by
      simp only [g, cv, cw]
      fun_prop
    have hg0 : g 0 = x := by
      simp only [g, cv, cw, Complex.zero_im, Complex.zero_re, abs_zero, neg_zero, max_self,
        zero_smul, add_zero, sub_zero, mul_one]
      rw [← bx2, hvx]
    obtain ⟨U, hU, hUN'⟩ := (mem_nhds_subtype _ _ _).1 hN'
    have hgU : g ⁻¹' U ∈ 𝓝 (0 : ℂ) := hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hU)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hgU
    set m := min μ (1 - μ) with hm
    have hm0 : 0 < m := lt_min hxw (by linarith)
    set ε := min (m / 4) (δ / 4) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεm : ε ≤ m / 4 := min_le_left _ _
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    have hmμ : m ≤ μ := min_le_left _ _
    have hmμ' : m ≤ 1 - μ := min_le_right _ _
    have cpos : ∀ z : ℂ, |z.re| ≤ ε → |z.im| ≤ ε → 0 < cv z ∧ 0 < cw z := by
      intro z hr hi
      have r1 := abs_le.1 hr
      have k1 : (1 - μ) * |z.im| ≤ |z.im| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      have k2 : μ * |z.im| ≤ |z.im| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      refine ⟨?_, ?_⟩
      · show 0 < (1 - μ) * (1 - |z.im|) - z.re
        nlinarith
      · show 0 < μ * (1 - |z.im|) + z.re
        nlinarith
    have hlam : ∀ z : ℂ, |z.re| ≤ ε → |z.im| ≤ ε → ∃ t ∈ K.faces,
        g z ∈ convexHull ℝ (t : Set E) ∧ ∀ hmem : g z ∈ K.space,
          lam v ⟨g z, hmem⟩ = cv z ∧ lam w ⟨g z, hmem⟩ = cw z ∧
            2 * lam a₁ ⟨g z, hmem⟩ + cv z + cw z - 1 = z.im := by
      intro z hr hi
      obtain ⟨p1, p2⟩ := cpos z hr hi
      rcases le_or_gt 0 z.im with h | h
      · have e : g z = cv z • v + cw z • w + z.im • a₁ := by
          simp only [g, max_eq_left h, max_eq_right (neg_nonpos.2 h), zero_smul, add_zero]
        have hs1 : cv z + cw z + z.im = 1 := by simp only [cv, cw, abs_of_nonneg h]; ring
        have hmem3 := mem3 hvw hv1 hw1 p1.le p2.le h hs1
        rw [← e] at hmem3
        refine ⟨_, ht1, hmem3, fun hmem => ?_⟩
        obtain ⟨-, -, e1, e2⟩ := bary3 a₁ hv1 hw1 ht1 ⟨g z, hmem⟩ hmem3
        obtain ⟨u1, u2, u3⟩ := uniq3 hvw hv1 hw1 (K.indep ht1) (e1.trans hs1.symm) (e2.trans e)
        refine ⟨u1, u2, ?_⟩
        rw [u3]; linarith
      · have e : g z = cv z • v + cw z • w + (-z.im) • a₂ := by
          simp only [g, max_eq_right h.le, max_eq_left (neg_nonneg.2 h.le), zero_smul, add_zero]
        have hs1 : cv z + cw z + -z.im = 1 := by simp only [cv, cw, abs_of_neg h]; ring
        have hmem3 := mem3 hvw hv2 hw2 p1.le p2.le (by linarith) hs1
        rw [← e] at hmem3
        refine ⟨_, ht2, hmem3, fun hmem => ?_⟩
        obtain ⟨hz, -, e1, e2⟩ := bary3 a₂ hv2 hw2 ht2 ⟨g z, hmem⟩ hmem3
        obtain ⟨u1, u2, -⟩ := uniq3 hvw hv2 hw2 (K.indep ht2) (e1.trans hs1.symm) (e2.trans e)
        have u3 : lam a₁ ⟨g z, hmem⟩ = 0 := hz a₁ (by simp [hv1.symm, hw1.symm, h12])
        refine ⟨u1, u2, ?_⟩
        rw [u3]; linarith
    let zf : stdPLCircle → ℂ := fun u => (ε : ℂ) * triEmb u
    have hzb : ∀ u, |(zf u).re| ≤ ε ∧ |(zf u).im| ≤ ε := by
      intro u
      obtain ⟨b1, b2⟩ := triEmb_bd u
      simp only [zf, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hε0]
      exact ⟨mul_le_of_le_one_right hε0.le b1, mul_le_of_le_one_right hε0.le b2⟩
    have hmem : ∀ u, g (zf u) ∈ K.space := fun u => by
      obtain ⟨t, ht, hgt, -⟩ := hlam (zf u) (hzb u).1 (hzb u).2
      exact mem_space_iff.2 ⟨t, ht, hgt⟩
    let G : stdPLCircle → K.space := fun u => ⟨g (zf u), hmem u⟩
    have hG : Continuous G :=
      (hg.comp (continuous_const.mul continuous_triEmb)).subtype_mk _
    have hGl : ∀ u, lam v (G u) = cv (zf u) ∧ lam w (G u) = cw (zf u) ∧
        2 * lam a₁ (G u) + cv (zf u) + cw (zf u) - 1 = (zf u).im := fun u => by
      obtain ⟨t, ht, hgt, h⟩ := hlam (zf u) (hzb u).1 (hzb u).2
      exact h (hmem u)
    refine ⟨G (vtx 0), stdLoop.map hG, ε, hε0, ?_, fun t => ?_⟩
    · rintro _ ⟨t, rfl⟩
      set u := stdLoop t
      obtain ⟨l1, l2, -⟩ := hGl u
      obtain ⟨p1, p2⟩ := cpos (zf u) (hzb u).1 (hzb u).2
      refine ⟨hUN' (hball ?_), ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im (zf u)
        linarith [(hzb u).1, (hzb u).2]
      · exact ⟨l1 ▸ p1, l2 ▸ p2⟩
    · show Ψ (G (stdLoop t)) = ε * triEmb (stdLoop t)
      set u := stdLoop t
      obtain ⟨l1, l2, l3⟩ := hGl u
      apply Complex.ext
      · rw [hΨre, l1, l2]
        show (1 - μ) * (μ * (1 - |(zf u).im|) + (zf u).re) -
          μ * ((1 - μ) * (1 - |(zf u).im|) - (zf u).re) = (zf u).re
        ring
      · rw [hΨim, l1, l2]
        exact l3

end Edge

end OpenSimplices.Edges

namespace OpenSimplices.Edges
theorem bdOut2 (h1 : FaceCard) (h2 : NotBdCrit) (h3 : BaryCoord) (h4 : EdgeInTri) : BdOut 2 := by
  intro Y s hs hcard x hx hnb
  obtain ⟨lam, hcont, hl⟩ := h3 Y
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨t₁, ht₁, hst₁, hc₁⟩ := h4 Y _ hs hcard
  obtain ⟨t₂, ht₂, hst₂, hc₂, hne⟩ : ∃ t₂ ∈ Y.pl.complex.faces, ({v, w} : Finset _) ⊆ t₂ ∧
      t₂.card = 3 ∧ t₂ ≠ t₁ := by
    by_contra hno
    push Not at hno
    exact hnb (mem_space_iff.2 ⟨{v, w}, ⟨hs, {v, w}, hs, subset_rfl, hcard, t₁,
      ⟨ht₁, hst₁, hc₁⟩, fun t ht => hno t ht.1 ht.2.1 ht.2.2⟩, hx.1⟩)
  obtain ⟨a₁, hv1, hw1, rfl⟩ := apex hvw hst₁ hc₁
  obtain ⟨a₂, hv2, hw2, rfl⟩ := apex hvw hst₂ hc₂
  have h12 : a₁ ≠ a₂ := fun h => hne (by rw [h])
  refine notBd_edge h2 hl hcont hvw hv1 hw1 hv2 hw2 h12 hs ht₁ ht₂ (fun y hv hw => ?_) hx
  obtain ⟨t', ht', hyt'⟩ := mem_space_iff.1 y.2
  have hst' : ({v, w} : Finset _) ⊆ t' := sub_of_pos hl ht' hyt' (by simp [hv, hw])
  have hc2 : 2 ≤ t'.card := by have := Finset.card_le_card hst'; rwa [hcard] at this
  have hc3 := h1 Y t' ht'
  rcases (by omega : t'.card = 2 ∨ t'.card = 3) with hc | hc
  · left
    rwa [Finset.eq_of_subset_of_card_le hst' (by rw [hc, hcard])]
  · obtain ⟨a, hva, hwa, rfl⟩ := apex hvw hst' hc
    exact Or.inr ⟨a, hva, hwa, ht', hyt'⟩
end OpenSimplices.Edges

namespace OpenSimplices.Edges
theorem bdFace2 (a : BdIn 2) (b : BdOut 2) : BdFace 2 :=
  fun Y s hs hcard x hx => ⟨fun hB => by_contra fun hn => b Y s hs hcard x hx hn hB,
    a Y s hs hcard x hx⟩

end OpenSimplices.Edges

end DijkgraafWitten
