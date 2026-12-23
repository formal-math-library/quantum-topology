import Canon.Lemmas.Bordism.Torus.BaseDiscFunctions
import Canon.Lemmas.Bordism.Torus.BaseRing

/-!
# The birth of a disc

On `B × ℝ²` the functions `(s, |x|²)`, cut below and above zero, give the 2-morphism from the
empty 1-morphism to `B × S¹` filling it by `B × D²`.  It is invertible if the closed 1-morphism
`B × S¹` is: the disc is moved to a point of the circle of radius `2`, where it is a part, cut off
by a closed 1-morphism, of the birth of an annulus.

## Main results

* `HigherBord.Torus.fits_lineSquare`: births on a product of spheres and a line fit.
* `HigherBord.Torus.invVert_cell_discBirth`: the birth of a disc is invertible.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  FurtherTheorems.TorusCircles
open scoped ContDiff Topology

namespace HigherBord.Torus

variable {κ : Type} [Fintype κ] {b : κ → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- The square of the coordinate of the line fits intervals below and above zero. -/
theorem fits_lineSquare (N : StructuredSubset F E n (LineSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : LineSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {I : Cuts 1 1} (hI : ∀ v ∈ N.carrier, I.right 0 0 < s v ∧ s v < I.left 0 (1 : Fin 2))
    (h0 : I.right 1 0 < 0) (h1 : 0 < I.left 1 (1 : Fin 2)) :
    N.Fits (fun v => ![s v, v.2 ^ 2]) I := by
  replace h0 : I.right 1 (0 : Fin 2) < 0 := h0
  let R := |I.right 1 (1 : Fin 2)| + 1
  refine ⟨⟨sphereProd b ×ˢ Icc (-R) R, fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩,
    (isCompact_sphereProd _).prod isCompact_Icc, fun v hv hv' =>
      ⟨(hN ▸ hv : v ∈ sphereProd b ×ˢ univ).1, ?_⟩⟩, fun i j v hv _ hlo hhi w => ?_⟩
  · obtain ⟨-, hr⟩ : _ ∧ v.2 ^ 2 < I.right 1 (1 : Fin 2) := hv' 1
    have := le_abs_self (I.right 1 (1 : Fin 2))
    have := abs_nonneg (I.right 1 (1 : Fin 2))
    constructor <;> nlinarith
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨a0, a1⟩ := hI v hv
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · exact absurd hhi (not_le.2 a0)
    · exact absurd hlo (not_le.2 a1)
  · have hv2 : v.2 ≠ 0 := fun h => by
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · change v.2 ^ 2 ≤ I.right 1 (0 : Fin 2) at hhi
        linarith [sq_nonneg v.2]
      · change I.left 1 (1 : Fin 2) ≤ v.2 ^ 2 at hlo
        rw [h] at hlo
        norm_num at hlo
        linarith
    refine ⟨(0, w 1 / (2 * v.2)), line_mem_tangentSpace hN hv _, fun i' hi' => ?_⟩
    obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
    have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(show HasFDerivAt (fun x : LineSpace b => (![s x, x.2 ^ 2] : Fin (1 + 1) → ℝ) 0)
          (fderiv ℝ s v) v from (hs.differentiable (by simp) v).hasFDerivAt),
        (show HasFDerivAt (fun x : LineSpace b => (![s x, x.2 ^ 2] : Fin (1 + 1) → ℝ) 1)
          ((2 * v.2) • ContinuousLinearMap.snd ℝ _ ℝ) v from
            ((ContinuousLinearMap.snd ℝ ((i : κ) → Fin (b i + 1) → ℝ) ℝ).hasFDerivAt.pow
                2).congr_fderiv
              (by simp))⟩ :
        ∀ i : Fin (1 + 1),
            HasFDerivAt (fun x : LineSpace b => (![s x, x.2 ^ 2] : Fin (1 + 1) → ℝ) i)
          ((![fderiv ℝ s v, (2 * v.2) • ContinuousLinearMap.snd ℝ _ ℝ] :
            Fin (1 + 1) → LineSpace b →L[ℝ] ℝ) i) v)
    rw [show fderiv ℝ (fun x : LineSpace b => (![s x, x.2 ^ 2] : Fin (1 + 1) → ℝ)) v = _
      from h.fderiv]
    show 2 * v.2 * (w 1 / (2 * v.2)) = w 1
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hv2)]

/-- Intervals below all values of the dip, round small negative values and round positive values
of the annulus function. -/
def dipCuts (I : Cuts 1 1) : Cuts 1 2 :=
  Cuts.mk (I 0)
    (IntSimplex.ofEnds ![-3, -(3 / 200), 4] ![-2, -(1 / 200), 5]
      (fun j => by fin_cases j <;> norm_num)
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨show (-3 : ℝ) ≤ -(3 / 200) by norm_num, show -(3 / 200 : ℝ) ≤ 4 by norm_num⟩))
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨show (-2 : ℝ) ≤ -(1 / 200) by norm_num, show -(1 / 200 : ℝ) ≤ 5 by norm_num⟩)))

/-- Near the circle cut off by a small negative level the dip is regular. -/
theorem exists_fderiv_dipHeight_ne_zero {x : Fin (1 + 1) → ℝ}
    (h0 : sumSq (x - dipCentre) ≠ 0) (h : sumSq (x - dipCentre) < 1 / 25) :
    ∃ u, fderiv ℝ dipHeight x u ≠ 0 := by
  refine ⟨x - dipCentre, ?_⟩
  have he : dipHeight =ᶠ[𝓝 x] fun y => sumSq (y - dipCentre) - 1 / 50 := by
    filter_upwards [(isOpen_lt (contDiff_sumSq.continuous.comp
      (continuous_id.sub continuous_const)) continuous_const).mem_nhds h] with y hy
    exact dipHeight_of_le (le_of_lt hy)
  rw [he.fderiv_eq, fderiv_sub_const, fderiv_comp_sub]
  exact fderiv_sumSq_ne_zero h0

/-- The function with the dip fits the three intervals. -/
theorem fits_dipCuts (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {I : Cuts 1 1} (hI : BetweenPlane s I) : N.Fits (planeFun s dipHeight) (dipCuts I) := by
  refine fits_planeFun N hN hs contDiff_dipHeight hI (R := 7)
    (fun x _ hr => sumSq_le_of_lerp_dipHeight_lt (p := 1) ?_) fun j x hl hr => ?_
  · change dipHeight x < 5 at hr
    linarith
  · obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd hj (show ¬ j + 3 < 3 by omega)]
    · change dipHeight x ≤ -2 at hr
      have := neg_le_lerp_dipHeight x (p := 1) ⟨zero_le_one, le_rfl⟩
      linarith
    · change -(3 / 200) ≤ dipHeight x at hl
      change dipHeight x ≤ -(1 / 200) at hr
      have hS := le_of_dipHeight_le (by norm_num) hr
      rw [dipHeight_of_le (by linarith)] at hl
      exact exists_fderiv_dipHeight_ne_zero (fun h0 => by linarith) (by linarith)
    · change 4 ≤ dipHeight x at hl
      change dipHeight x ≤ 5 at hr
      refine ⟨x, ?_⟩
      simpa using fderiv_lerp_dipHeight_ne_zero (x := x) (p := 1)
        ⟨zero_le_one, le_rfl⟩ (by linarith) (by linarith)

/-- The lowered round function fits the intervals round small negative values. -/
theorem fits_lowered (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {I : Cuts 1 1} (hI : BetweenPlane s I) :
    N.Fits (planeFun s fun x => sumSq x - 1 / 50)
      ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)) := by
  refine fits_planeFun N hN hs (contDiff_sumSq.sub contDiff_const) hI (R := 1)
    (fun x _ hr => ?_) fun j x hl hr => ⟨x, ?_⟩
  · change sumSq x - 1 / 50 < -(1 / 200) at hr
    linarith
  · rw [fderiv_sub_const]
    refine fderiv_sumSq_ne_zero fun hx => ?_
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · change sumSq x - 1 / 50 ≤ -2 at hr
      linarith [sumSq_nonneg x]
    · change -(3 / 200) ≤ sumSq x - 1 / 50 at hl
      linarith

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- Every birth of a disc is one with cuts round small negative values of `|x|² - 1/50`. -/
theorem piZero_mk_cell_eq_lowered (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {I : Cuts 1 1} (hI : BetweenPlane s I) (h0 : I.right 1 0 < 0)
    (h1 : 0 < I.left 1 (1 : Fin 2)) (h : N.Fits (planeFun s sumSq) I) :
    SSet.π₀.mk (N.cell (planeFun s sumSq) (contDiff_planeFun hs contDiff_sumSq) I h) =
      SSet.π₀.mk (N.cell (planeFun s fun x => sumSq x - 1 / 50)
        (contDiff_planeFun hs (contDiff_sumSq.sub contDiff_const))
        ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)) (fits_lowered N hN hs hI)) := by
  replace h0 : I.right 1 (0 : Fin 2) < 0 := h0
  have hI₂ : BetweenPlane s ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)) := hI
  refine piZero_mk_cell_planeFun_eq N hN hs hs contDiff_sumSq
    (contDiff_sumSq.sub contDiff_const) hI hI₂ (R := |I.right 1 (1 : Fin 2)| + 1)
    (fun p x _ hr => ?_) (fun p j x hl hr => ⟨x, ?_⟩) h (fits_lowered N hN hs hI)
  · obtain ⟨hp0, hp1⟩ := p.2
    change _ < (1 - p.1) * I.right 1 (1 : Fin 2) + p.1 * -(1 / 200) at hr
    have := le_abs_self (I.right 1 (1 : Fin 2))
    have := abs_nonneg (I.right 1 (1 : Fin 2))
    nlinarith
  · obtain ⟨hp0, hp1⟩ := p.2
    rw [show (fun y : Fin (1 + 1) → ℝ => (1 - p.1) * sumSq y + p.1 * (sumSq y - 1 / 50)) =
      fun y => sumSq y - p.1 / 50 from funext fun y => by ring, fderiv_sub_const]
    refine fderiv_sumSq_ne_zero fun hx => ?_
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · change _ ≤ (1 - p.1) * I.right 1 (0 : Fin 2) + p.1 * -2 at hr
      rw [hx] at hr
      rcases hp1.eq_or_lt with he | he
      · rw [he] at hr
        linarith
      · nlinarith [mul_pos (sub_pos.2 he) (neg_pos.2 h0)]
    · change (1 - p.1) * I.left 1 (1 : Fin 2) + p.1 * -(3 / 200) ≤ _ at hl
      rw [hx] at hl
      rcases hp1.eq_or_lt with he | he
      · rw [he] at hl
        linarith
      · nlinarith [mul_pos (sub_pos.2 he) h1]

/-- Functions that agree on an open set containing the parts over the boxes give one cell. -/
theorem _root_.HigherBord.StructuredSubset.cell_eq_of_eqOn_isOpen {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : StructuredSubset F E n V)
    {f f' : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') {p q : ℕ}
    {I : Cuts p q} (h : N.Fits f I) (h' : N.Fits f' I) {O K : Set V} (hO : IsOpen O)
    (hK : IsClosed K) (hKO : K ⊆ O) (hff' : EqOn f f' O)
    (hbox : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ K)
    (hbox' : ∀ v ∈ N.carrier, I.InBox (f' v) → v ∈ K) : N.cell f hf I h = N.cell f' hf' I h' := by
  rw [← N.cell_restrict hf hO h (h.restrict hO hK hKO hbox) fun v hv hb => hKO (hbox v hv hb),
    ← N.cell_restrict hf' hO h' (h'.restrict hO hK hKO hbox') fun v hv hb => hKO (hbox' v hv hb)]
  exact (N.restrict O hO).cell_eq_of_eqOn hf hf' (fun v hv => hff' hv.2) _ _

/-- The lowered disc is the lower part of the dip. -/
theorem piZero_mk_cell_eq_dip (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ fun v : PlaneSpace b => s (v.1, v.2 - dipCentre))
    {I : Cuts 1 1} (hI : BetweenPlane s I)
    (hI' : BetweenPlane (fun v => s (v.1, v.2 - dipCentre)) I) :
    SSet.π₀.mk (N.cell (planeFun s fun x => sumSq x - 1 / 50)
        (contDiff_planeFun hs (contDiff_sumSq.sub contDiff_const))
        ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)) (fits_lowered N hN hs hI)) =
      SSet.π₀.mk (N.cell (planeFun (fun v => s (v.1, v.2 - dipCentre)) dipHeight)
        (contDiff_planeFun hs' contDiff_dipHeight)
        ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2))
        ((fits_dipCuts N hN hs' hI').select _ _)) := by
  have hc : Continuous fun z : PlaneSpace b => sumSq (z.2 - dipCentre) :=
    contDiff_sumSq.continuous.comp (continuous_snd.sub continuous_const)
  obtain ⟨h', e⟩ := exists_piZero_mk_cell_translate N hN dipCentre
    (contDiff_planeFun hs (contDiff_sumSq.sub contDiff_const))
    ((contDiff_planeFun hs (contDiff_sumSq.sub contDiff_const)).comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))) (fits_lowered N hN hs hI)
  refine e.trans (congrArg SSet.π₀.mk (N.cell_eq_of_eqOn_isOpen _ _ h' _
    (O := {z | sumSq (z.2 - dipCentre) < 1 / 25}) (K := {z | sumSq (z.2 - dipCentre) ≤ 3 / 200})
    (isOpen_lt hc continuous_const) (isClosed_le hc continuous_const)
    (fun z hz => lt_of_le_of_lt (show _ ≤ (3 / 200 : ℝ) from hz) (by norm_num)) (fun z hz => ?_)
    (fun z _ hb => ?_) fun z _ hb => ?_))
  · have hz' : sumSq (z.2 - dipCentre) < 1 / 25 := hz
    simp only [planeFun, dipHeight_of_le hz'.le]
  · obtain ⟨-, hr⟩ := hb 1
    change sumSq (z.2 - dipCentre) - 1 / 50 < -(1 / 200) at hr
    show sumSq (z.2 - dipCentre) ≤ 3 / 200
    linarith
  · obtain ⟨-, hr⟩ := hb 1
    change dipHeight z.2 < -(1 / 200) at hr
    exact (le_of_dipHeight_le (by norm_num) hr.le).trans (by norm_num)

/-- Over the whole of the intervals the dip is the birth of an annulus, so invertible with the
circle. -/
theorem invVert_cell_dip_whole (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, b i + 2}
    {N : StructuredSubset F E n (PlaneSpace b)} {hN : N.carrier = sphereProd b ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s) {I : Cuts 1 1}
    (hI : BetweenPlane s I)
    (hd : N.Fits (planeFun s dipHeight) ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 1))) :
    InvVert C Z (N.cell (planeFun s dipHeight) (contDiff_planeFun hs contDiff_dipHeight) _ hd) := by
  let T₁ : Cuts 1 1 := (dipCuts I).select (𝟙 _) (SimplexCategory.δ 1)
  have hI₁ : BetweenPlane s T₁ := hI
  have hA : N.Fits (planeFun s annulusHeight) T₁ := by
    refine fits_planeFun N hN hs contDiff_annulusHeight hI₁ (R := 7)
      (fun x _ hr => sumSq_le_of_lerp_dipHeight_lt (p := 0) ?_) fun j x hl hr => ?_
    · change annulusHeight x < 5 at hr
      linarith
    · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · change annulusHeight x ≤ -2 at hr
        linarith [show 0 ≤ annulusHeight x from sq_nonneg _]
      · change 4 ≤ annulusHeight x at hl
        change annulusHeight x ≤ 5 at hr
        refine ⟨x, ?_⟩
        simpa using fderiv_lerp_dipHeight_ne_zero (x := x) (p := 0)
          ⟨le_rfl, zero_le_one⟩ (by linarith) (by linarith)
  refine (invVert_congr hC (piZero_mk_cell_planeFun_eq N hN hs hs contDiff_annulusHeight
    contDiff_dipHeight hI₁ hI₁ (R := 7)
    (fun p x _ hr => sumSq_le_of_lerp_dipHeight_lt (p := p.1) ?_)
    (fun p j x hl hr => ?_) hA hd)).1 ?_
  · change _ < (1 - p.1) * 5 + p.1 * 5 at hr
    linarith
  · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · change _ ≤ (1 - p.1) * -2 + p.1 * -2 at hr
      linarith [neg_le_lerp_dipHeight x p.2]
    · change (1 - p.1) * 4 + p.1 * 4 ≤ _ at hl
      change _ ≤ (1 - p.1) * 5 + p.1 * 5 at hr
      exact ⟨x, fderiv_lerp_dipHeight_ne_zero p.2 (by linarith) (by linarith)⟩
  let s' : LineSpace (sphereDims b 1) → ℝ := fun z => s (polarParam 0 4 1 z)
  have hs' : ContDiff ℝ ∞ s' := hs.comp (contDiff_polarParam 0 4 1)
  have hI' : ∀ v ∈ sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ),
      T₁.right 0 0 < s' v ∧ s' v < T₁.left 0 (1 : Fin 2) := fun v hv =>
    hI₁ _ ⟨fun i => hv.1 (some i), mem_univ _⟩
  have h0' : T₁.right 1 0 < 0 := show (-2 : ℝ) < 0 by norm_num
  have h1' : 0 < T₁.left 1 (1 : Fin 2) := show (0 : ℝ) < 4 by norm_num
  have hL := fits_lineSquare (polarStr N hN hn 0 4 one_pos) rfl hs' hI' h0' h1'
  refine (invVert_congr hC (piZero_mk_cell_polarStr N hN hn (q := 0) (L := 4)
    one_pos hs contDiff_annulusHeight (σ := fun w => w ^ 2) (contDiff_id.pow 2) (I := T₁)
    (U := univ) (K := Icc (-3) 3) isOpen_univ isClosed_Icc (subset_univ _)
    (fun w hw => by linarith [hw.1])
    (fun x _ _ => by rw [sub_zero]; rfl)
    (fun w _ hw => by
      change w ^ 2 < 5 at hw
      constructor <;> nlinarith)
    (fun x _ hx => by
      change (sumSq x - 4) ^ 2 < 5 at hx
      rw [sub_zero]
      constructor <;> nlinarith) hA hL)).1 ?_
  exact invVert_cell_birth hC _ rfl (hP.axisInvertible_polarStr hC 0 4 one_pos) hs' h0' h1'
    (fun v hv _ => hI' v hv) hL

/-- At a small negative level the dip is the circle. -/
theorem invHor_cell_dip_circle (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, b i + 2}
    {N : StructuredSubset F E n (PlaneSpace b)} {hN : N.carrier = sphereProd b ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s) {I : Cuts 1 1}
    (hI : BetweenPlane s I)
    (hd : N.Fits (planeFun s dipHeight) (((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)).select
      (𝟙 _) (SimplexCategory.δ 0))) :
    InvHor C Z (N.cell (planeFun s dipHeight) (contDiff_planeFun hs contDiff_dipHeight) _ hd) := by
  let T₀ : Cuts 1 0 := ((dipCuts I).select (𝟙 _) (SimplexCategory.δ 2)).select (𝟙 _)
    (SimplexCategory.δ 0)
  have hμ : (0 : ℝ) < 100 := by norm_num
  let s' : LineSpace (sphereDims b 1) → ℝ := fun z => s (polarParam dipCentre (1 / 50) 100 z)
  have hs' : ContDiff ℝ ∞ s' := hs.comp (contDiff_polarParam _ _ _)
  have hb : Between s' T₀ := fun v hv => hI _ ⟨fun i => hv.1 (some i), mem_univ _⟩
  have hL := fits_affine (polarStr N hN hn dipCentre (1 / 50) hμ) rfl hs' (m := 1) (e := 0)
    one_ne_zero hb
  refine (invHor_congr hC (piZero_mk_cell_polarStr N hN hn (q := dipCentre)
    (L := 1 / 50) hμ hs contDiff_dipHeight (σ := affineFun 1 0)
    contDiff_affineFun (I := T₀) (U := Iio (1 / 50)) (K := Icc (-(3 / 200)) (-(1 / 200)))
    isOpen_Iio isClosed_Icc (fun w hw => lt_of_le_of_lt hw.2 (by norm_num))
    (fun w hw => by linarith [hw.1])
    (fun x _ hU => (dipHeight_of_le (by
      change sumSq (x - dipCentre) - 1 / 50 < 1 / 50 at hU
      linarith)).trans (by simp [affineFun]))
    (fun w hl hr => by
      rw [affineFun, one_mul, add_zero] at hl hr
      exact ⟨le_of_lt hl, le_of_lt hr⟩)
    (fun x hl hr => by
      change -(3 / 200) < dipHeight x at hl
      change dipHeight x < -(1 / 200) at hr
      have hS := le_of_dipHeight_le (by norm_num) hr.le
      rw [dipHeight_of_le (by linarith)] at hl hr
      exact ⟨hl.le, hr.le⟩) hd hL)).1 ?_
  exact hP.axisInvertible_polarStr hC dipCentre (1 / 50) hμ s' hs' 1 0 T₀ hL one_ne_zero hb

/-- **The birth of a disc is invertible**, if the circle is. -/
theorem invVert_cell_discBirth (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, b i + 2}
    {N : StructuredSubset F E n (PlaneSpace b)} {hN : N.carrier = sphereProd b ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s) {I : Cuts 1 1}
    (hI : BetweenPlane s I) (h0 : I.right 1 0 < 0) (h1 : 0 < I.left 1 (1 : Fin 2))
    (h : N.Fits (planeFun s sumSq) I) :
    InvVert C Z (N.cell (planeFun s sumSq) (contDiff_planeFun hs contDiff_sumSq) I h) := by
  let s₁ : PlaneSpace b → ℝ := fun v => s (v.1, v.2 - dipCentre)
  have hs₁ : ContDiff ℝ ∞ s₁ := hs.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hI₁ : BetweenPlane s₁ I := fun v hv => hI _ ⟨hv.1, mem_univ _⟩
  refine (invVert_congr hC ((piZero_mk_cell_eq_lowered N hN hs hI h0 h1 h).trans
    (piZero_mk_cell_eq_dip N hN hs hs₁ hI hI₁))).2 ?_
  have key := invVert_sides_of_invVert (Z := Z) hC
    (N.cell (planeFun s₁ dipHeight) (contDiff_planeFun hs₁ contDiff_dipHeight) (dipCuts I)
      (fits_dipCuts N hN hs₁ hI₁)) ?_ ?_ ?_
  · have h2 := key.1
    rwa [Cell.vertFace, StructuredSubset.reindex_cell] at h2
  · rw [Cell.vertFace, StructuredSubset.reindex_cell]
    exact invVert_cell_dip_whole hC hP hs₁ hI₁ _
  · intro i
    simp only [Cell.vertFace, StructuredSubset.reindex_cell]
    obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact invHor_cell_dip_circle hC hP hs₁ hI₁ _
    · refine StructuredSubset.invHor_cell_of_forall_not_inBox hC _ _ _ fun v _ hbox => ?_
      obtain ⟨-, hr⟩ := hbox 1
      change dipHeight v.2 < -2 at hr
      have := neg_le_lerp_dipHeight v.2 (p := 1) ⟨zero_le_one, le_rfl⟩
      linarith
  · refine fun i => ⟨0, ?_⟩
    simp only [Cell.horFace, Cell.vertFace, StructuredSubset.reindex_cell]
    refine StructuredSubset.invObj_cell_of_forall_not_inBox hC _ _ _ fun v hv hbox => ?_
    obtain ⟨hl, -⟩ := hbox 0
    change I.left 0 (1 : Fin 2) < s₁ v at hl
    exact lt_asymm hl (hI₁ v (hN ▸ hv)).2

end HigherBord.Torus
