/-
The two halves of the cylinder over the circle and of a standard pair of pants.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Model.Fill.Planar
import Canon.Lemmas.BordismPresentation.Model.RealPoints
import Canon.Lemmas.Jordan.Arc

/-!
# Halves of the cylinder and of the pants

The reflection in the real line cuts the circle into two half circles, the cylinder over it into
two squares and a standard pair of pants into two hexagons.  Each half is a disc whose rim
consists of the ends and of the other half, and the real points are arcs between the ends.

## Main definitions

* `BordismPresentation.Rigidity.halfCircle`, `pantsHalf`: the halves.
* `BordismPresentation.Rigidity.endsSet`: the two ends of a bordism.

## Main results

* `isBallPair_segmentSet_halfCircle`, `isBallPair_pantsHalf`: the halves are discs.
-/

open scoped Manifold ContDiff ComplexConjugate unitInterval
open Set Function BordismB Manifold BallCut
open BordismPresentation.Model (IsRealSet segmentSet)

noncomputable section

namespace BordismPresentation.Rigidity

/-- The closed upper or lower half of the plane. -/
def halfPlane : Bool → Set ℂ
  | true => {z | 0 ≤ z.im}
  | false => {z | z.im ≤ 0}

/-- The halves of the plane cover it. -/
theorem halfPlane_union : halfPlane true ∪ halfPlane false = univ :=
  eq_univ_of_forall fun z => le_total 0 z.im

/-- The halves of the plane meet in the real line. -/
theorem mem_halfPlane_not_iff {b : Bool} {z : ℂ} (h : z ∈ halfPlane b) :
    z ∈ halfPlane (!b) ↔ z.im = 0 := by
  cases b
  exacts [⟨fun h' => le_antisymm h h', fun e => e.ge⟩, ⟨fun h' => le_antisymm h' h, fun e => e.le⟩]

/-- Conjugation exchanges the halves. -/
theorem conj_mem_halfPlane {b : Bool} {z : ℂ} :
    conj z ∈ halfPlane b ↔ z ∈ halfPlane (!b) := by
  cases b <;> simp [halfPlane]

/-- A real centre and a positive radius do not change the half. -/
theorem add_mul_mem_halfPlane {b : Bool} {c z : ℂ} {R : ℝ} (hc : c.im = 0) (hR : 0 < R) :
    c + (R : ℂ) * z ∈ halfPlane b ↔ z ∈ halfPlane b := by
  have h : (c + (R : ℂ) * z).im = R * z.im := by simp [hc]
  cases b <;> simp [halfPlane, h, hR, mul_nonneg_iff_of_pos_left, mul_nonpos_iff, hR.le]
  

/-- A set carried injectively onto a planar ball pair is a ball pair. -/
theorem isBallPair_of_injOn {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A T : Set X} {B S : Set Y}
    {f : X → Y} (hA : IsCompact A) (hf : ContinuousOn f A) (hi : InjOn f A) (hAB : f '' A = B)
    (hT : ∀ x ∈ A, x ∈ T ↔ f x ∈ S) (hB : IsBallPair E B S) : IsBallPair E A T := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  subst hAB
  obtain ⟨a, ha⟩ := hB
  let g : A → f '' A := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hg : Bijective g := ⟨fun x y h => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h)),
    fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  have hgc : Continuous g := (hf.domRestrict).subtype_mk _
  exact ⟨(hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)).trans a,
    fun x => (hT x x.2).trans (ha (g x))⟩

/-- The point of the plane of a point of the circle. -/
def circleVal (w : circle.carrier) : ℂ :=
  let v : Circle := w
  v

/-- The point of the plane of a point of the circle depends continuously on it. -/
theorem continuous_circleVal : Continuous circleVal := continuous_subtype_val

/-- The upper or lower closed half circle. -/
def halfCircle (b : Bool) : Set circle.carrier := circleVal ⁻¹' halfPlane b

/-- The half circles cover the circle. -/
theorem halfCircle_union : halfCircle true ∪ halfCircle false = univ :=
  by
  rw [halfCircle, halfCircle, ← preimage_union, halfPlane_union, preimage_univ]

/-- The half circles over two circles. -/
def halfCircles (b : Bool) : Set (circle.sum circle).carrier :=
  {x | Sum.elim (· ∈ halfCircle b) (· ∈ halfCircle b) x}

/-- A point of a half circle is given by its real part. -/
theorem eq_of_re_eq {b : Bool} {v w : Circle} (hv : (v : ℂ) ∈ halfPlane b)
    (hw : (w : ℂ) ∈ halfPlane b) (h : (v : ℂ).re = (w : ℂ).re) : v = w := by
  have hsq : ∀ u : Circle, (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := fun u => by
    have e := Circle.normSq_coe u
    rwa [Complex.normSq_apply] at e
  have h2 : (v : ℂ).im * (v : ℂ).im = (w : ℂ).im * (w : ℂ).im := by
    have e₁ := hsq v
    have e₂ := hsq w
    rw [h] at e₁
    linarith
  refine Subtype.ext (Complex.ext h ?_)
  rcases mul_self_eq_mul_self_iff.1 h2 with e | e
  · exact e
  · cases b <;> simp only [halfPlane, mem_ofPred_eq] at hv hw <;> linarith

section Cylinder

/-- The halves of the cylinder over the circle are squares, with the rim made of the two ends and
of the other half. -/
theorem isBallPair_segmentSet_halfCircle (b : Bool) :
    IsBallPair ℂ (segmentSet (halfCircle b))
      ({c : (cylinder circle).carrier |
          (cylinderDiffeomorph circle c).1 = 0 ∨ (cylinderDiffeomorph circle c).1 = 1} ∪
        segmentSet (halfCircle (!b))) := by
  let f : (cylinder circle).carrier → ℂ := fun c =>
    ⟨(circleVal (cylinderDiffeomorph circle c).2).re, (cylinderDiffeomorph circle c).1⟩
  have hcyl : Continuous (cylinderDiffeomorph circle) :=
    (cylinderDiffeomorph circle).continuous
  have hfc : Continuous f := by
    have e : f = fun c => (((circleVal (cylinderDiffeomorph circle c).2).re : ℝ) : ℂ) +
        ((((cylinderDiffeomorph circle c).1 : ℝ)) : ℂ) * Complex.I := by
      funext c
      exact (Complex.re_add_im (f c)).symm
    rw [e]
    have := continuous_circleVal.comp (continuous_snd.comp hcyl)
    fun_prop
  have hclosed : IsClosed (halfCircle b) := by
    have : IsClosed (halfPlane b) := by
      cases b
      exacts [isClosed_le Complex.continuous_im continuous_const,
        isClosed_le continuous_const Complex.continuous_im]
    exact this.preimage continuous_circleVal
  have hB := Model.Fill.isBallPair_between (a := -1) (b := 1) (by norm_num)
    (u := fun _ => 0) (v := fun _ => 1) continuousOn_const continuousOn_const
    (fun _ _ => zero_le_one) fun _ _ => zero_lt_one
  refine isBallPair_of_injOn (hclosed.preimage ((continuous_snd).comp hcyl)).isCompact
    hfc.continuousOn ?_ ?_ ?_ hB
  · intro c hc d hd h
    refine (cylinderDiffeomorph circle).injective (Prod.ext (Subtype.ext ?_) ?_)
    · exact (congrArg Complex.im h :)
    · exact eq_of_re_eq hc hd (congrArg Complex.re h :)
  · ext z
    constructor
    · rintro ⟨c, -, rfl⟩
      exact ⟨abs_le.1 ((Complex.abs_re_le_norm (circleVal _)).trans (Circle.norm_coe _).le),
        (cylinderDiffeomorph circle c).1.2⟩
    · rintro ⟨hre, him⟩
      have hs : 0 ≤ 1 - z.re ^ 2 := by nlinarith [hre.1, hre.2]
      let s : ℝ := if b then 1 else -1
      let w : Circle := ⟨⟨z.re, s * √(1 - z.re ^ 2)⟩, by
        rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
        refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
        rw [Complex.sq_norm, Complex.normSq_apply]
        have := Real.sq_sqrt hs
        cases b <;> simp only [s, if_true, Bool.false_eq_true, if_false] <;> nlinarith⟩
      refine ⟨(cylinderDiffeomorph circle).symm (⟨z.im, him⟩, w), ?_, ?_⟩
      · show (circleVal (cylinderDiffeomorph circle _).2) ∈ halfPlane b
        rw [Diffeomorph.apply_symm_apply]
        have := Real.sqrt_nonneg (1 - z.re ^ 2)
        cases b <;> simp [w, s, halfPlane, this, circleVal]
      · show (⟨_, _⟩ : ℂ) = z
        rw [Diffeomorph.apply_symm_apply]
        exact Complex.ext rfl rfl
  · intro c hc
    have hw := hc
    change (circleVal (cylinderDiffeomorph circle c).2) ∈ halfPlane b at hw
    show ((_ ∨ _) ∨ (circleVal (cylinderDiffeomorph circle c).2) ∈ halfPlane (!b)) ↔ _
    rw [mem_halfPlane_not_iff hw]
    have hsq : Complex.normSq (circleVal (cylinderDiffeomorph circle c).2) = 1 :=
      Circle.normSq_coe _
    rw [Complex.normSq_apply] at hsq
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inr (.inl (congrArg Subtype.val h)))
      · exact .inr (.inr (.inr (congrArg Subtype.val h)))
      · rw [h] at hsq
        rcases mul_self_eq_one_iff.1 (by linarith :
          (circleVal (cylinderDiffeomorph circle c).2).re *
            (circleVal (cylinderDiffeomorph circle c).2).re = 1) with e | e
        exacts [.inr (.inl e), .inl e]
    · rintro (h | h | h | h)
      · refine .inr (mul_self_eq_zero.1 ?_)
        change (circleVal (cylinderDiffeomorph circle c).2).re = -1 at h
        rw [h] at hsq
        linarith
      · refine .inr (mul_self_eq_zero.1 ?_)
        change (circleVal (cylinderDiffeomorph circle c).2).re = 1 at h
        rw [h] at hsq
        linarith
      · exact .inl (.inl (Subtype.ext h))
      · exact .inl (.inr (Subtype.ext h))

end Cylinder

section Pants

/-- The lower edge of the upper half of the pants: the two upper half circles of the holes and
the real segments between them. -/
def pantsFloor (x : ℝ) : ℝ :=
  max √((1 / 12) ^ 2 - (x + 1 / 4) ^ 2) √((1 / 12) ^ 2 - (x - 1 / 4) ^ 2)

/-- A point above a real point avoids the disc of radius `r` about the real point `c` exactly
when it is above the half circle. -/
theorem le_norm_sub_iff {z : ℂ} (hz : 0 ≤ z.im) (c r : ℝ) (hr : 0 ≤ r) :
    r ≤ ‖z - c‖ ↔ √(r ^ 2 - (z.re - c) ^ 2) ≤ z.im := by
  rw [Real.sqrt_le_iff, and_iff_right hz, ← sq_le_sq₀ hr (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith

/-- The upper half of the pants region is the region between the floor and the unit circle. -/
theorem upperPants_eq :
    {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∩ halfPlane true =
      {z : ℂ | z.re ∈ Icc (-1) 1 ∧ z.im ∈ Icc (pantsFloor z.re) √(1 - z.re ^ 2)} := by
  ext z
  have hp : ∀ h : 0 ≤ z.im, (1 / 12 ≤ ‖z + 1 / 4‖ ↔
      √((1 / 12) ^ 2 - (z.re + 1 / 4) ^ 2) ≤ z.im) ∧ (1 / 12 ≤ ‖z - 1 / 4‖ ↔
      √((1 / 12) ^ 2 - (z.re - 1 / 4) ^ 2) ≤ z.im) := fun h => by
    have h₁ := le_norm_sub_iff h (-1 / 4) (1 / 12) (by norm_num)
    have h₂ := le_norm_sub_iff h (1 / 4) (1 / 12) (by norm_num)
    push_cast at h₁ h₂
    rw [show z - -1 / 4 = z + 1 / 4 by ring, show z.re - -1 / 4 = z.re + 1 / 4 by ring] at h₁
    exact ⟨h₁, h₂⟩
  constructor
  · rintro ⟨⟨h₀, h₁, h₂⟩, hi⟩
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans h₀)
    refine ⟨hre, max_le ((hp hi).1.1 h₁) ((hp hi).2.1 h₂), Real.le_sqrt_of_sq_le ?_⟩
    have := pow_le_one₀ (n := 2) (norm_nonneg _) h₀
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  · rintro ⟨⟨ha, hb⟩, hlo, hhi⟩
    have hi : 0 ≤ z.im := (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans hlo)
    refine ⟨⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, (hp hi).1.2 ((le_max_left _ _).trans hlo),
      (hp hi).2.2 ((le_max_right _ _).trans hlo)⟩, hi⟩
    rw [Complex.sq_norm, Complex.normSq_apply]
    have := pow_le_pow_left₀ hi hhi 2
    rw [Real.sq_sqrt (by nlinarith)] at this
    linarith

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The upper or lower half of a standard pair of pants. -/
def pantsHalf (ι : W.carrier → ℂ) (b : Bool) : Set W.carrier := ι ⁻¹' halfPlane b

/-- The halves of the pants lie over the half circles of its ends. -/
theorem isRealSet_pantsHalf (hs : IsStandardPants W ι) (b : Bool) :
    IsRealSet (halfCircles b) (halfCircle b) W (pantsHalf ι b) := by
  have hlt : ∀ t, -(1 / 2 : ℝ) < Real.arctan t / Real.pi ∧ Real.arctan t / Real.pi < 1 / 2 :=
    fun t => ⟨by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan t], by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two t]⟩
  constructor
  · rintro t (w | w)
    · show ι (W.inCollar (t, Sum.inl w)) ∈ halfPlane b ↔ _
      rw [hs.2.2.1 (t, w)]
      exact add_mul_mem_halfPlane (by norm_num) (by linarith [hlt (t.1 0)])
    · show ι (W.inCollar (t, Sum.inr w)) ∈ halfPlane b ↔ _
      rw [hs.2.2.2.1 (t, w)]
      exact add_mul_mem_halfPlane (by norm_num) (by linarith [hlt (t.1 0)])
  · intro t w
    show ι (W.outCollar (t, w)) ∈ halfPlane b ↔ _
    refine (Iff.of_eq (congrArg (· ∈ halfPlane b) (hs.2.2.2.2 (t, w)))).trans ?_
    rw [← zero_add (_ * _ : ℂ)]
    exact add_mul_mem_halfPlane (by simp) (by linarith [hlt (t.1 0)])

/-- The halves of the pants cover it. -/
theorem pantsHalf_union : pantsHalf ι true ∪ pantsHalf ι false = univ := by
  rw [pantsHalf, pantsHalf, ← preimage_union, halfPlane_union, preimage_univ]

/-- The two ends of a bordism. -/
def endsSet {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) : Set S.carrier :=
  range (fun x => S.inCollar (halfLineMk 0, x)) ∪ range fun y => S.outCollar (halfLineMk 0, y)

/-- The points of the ends of a standard pair of pants are those of the three circles. -/
theorem mem_endsSet_pants_iff (hs : IsStandardPants W ι) (x : W.carrier) :
    x ∈ endsSet W ↔ ‖ι x‖ = 1 ∨ ‖ι x + 1 / 4‖ = 1 / 12 ∨ ‖ι x - 1 / 4‖ = 1 / 12 := by
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  have hl : ∀ v : Circle, ι (W.inCollar (halfLineMk 0, Sum.inl v)) =
      -1 / 4 + ((1 / 12 : ℝ) : ℂ) * v := fun v => by
    rw [hs.2.2.1 (halfLineMk 0, v)]
    simp [h0]
  have hr : ∀ v : Circle, ι (W.inCollar (halfLineMk 0, Sum.inr v)) =
      1 / 4 + ((1 / 12 : ℝ) : ℂ) * v := fun v => by
    rw [hs.2.2.2.1 (halfLineMk 0, v)]
    simp [h0]
  have ho : ∀ v : Circle, ι (W.outCollar (halfLineMk 0, v)) = (v : ℂ) := fun v =>
    (hs.2.2.2.2 (halfLineMk 0, v)).trans (by simp [h0])
  constructor
  · have c₁ : ∀ (z : ℂ) (v : Circle), z = -1 / 4 + ((1 / 12 : ℝ) : ℂ) * v →
        ‖z + 1 / 4‖ = 1 / 12 := fun z v e => by
      rw [e, show ∀ q : ℂ, -1 / 4 + q + 1 / 4 = q from fun q => by ring, norm_mul,
        Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have c₂ : ∀ (z : ℂ) (v : Circle), z = 1 / 4 + ((1 / 12 : ℝ) : ℂ) * v →
        ‖z - 1 / 4‖ = 1 / 12 := fun z v e => by
      rw [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    rintro (⟨v | v, rfl⟩ | ⟨v, rfl⟩)
    · exact .inr (.inl (c₁ _ v (hl v)))
    · exact .inr (.inr (c₂ _ v (hr v)))
    · exact .inl ((congrArg norm (ho v)).trans (Circle.norm_coe v))
  · intro h
    rcases h with h | h | h
    · obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = ι x := ⟨⟨ι x, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
      exact .inr ⟨v, hs.1.1 ((ho v).trans hv)⟩
    · obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = 12 * (ι x + 1 / 4) :=
        ⟨⟨12 * (ι x + 1 / 4), mem_sphere_zero_iff_norm.2 (by rw [norm_mul, h]; norm_num)⟩, rfl⟩
      exact .inl ⟨Sum.inl v, hs.1.1 ((hl v).trans (by rw [hv]; push_cast; ring))⟩
    · obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = 12 * (ι x - 1 / 4) :=
        ⟨⟨12 * (ι x - 1 / 4), mem_sphere_zero_iff_norm.2 (by rw [norm_mul, h]; norm_num)⟩, rfl⟩
      exact .inl ⟨Sum.inr v, hs.1.1 ((hr v).trans (by rw [hv]; push_cast; ring))⟩

/-- The rim of the upper half of the pants region, between the two graphs, is its part on the
three circles and on the real line. -/
theorem upperPants_rim_iff {z : ℂ}
    (hz : z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}) (hi : 0 ≤ z.im) :
    ((‖z‖ = 1 ∨ ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12) ∨ z.im = 0) ↔
      z.re = -1 ∨ z.re = 1 ∨ z.im = pantsFloor z.re ∨ z.im = √(1 - z.re ^ 2) := by
  obtain ⟨⟨ha, hb⟩, hlo, hhi⟩ := (Set.ext_iff.1 upperPants_eq z).1 ⟨hz, hi⟩
  have hq : ∀ a : ℝ, ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := fun a => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  have hq0 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by simpa using hq 0
  have hq1 : ‖z + 1 / 4‖ ^ 2 = (z.re + 1 / 4) ^ 2 + z.im ^ 2 := by
    have := hq (-1 / 4)
    push_cast at this
    rwa [show z - -1 / 4 = z + 1 / 4 by ring, show z.re - -1 / 4 = z.re + 1 / 4 by ring] at this
  have hq2 : ‖z - 1 / 4‖ ^ 2 = (z.re - 1 / 4) ^ 2 + z.im ^ 2 := by
    have := hq (1 / 4)
    push_cast at this
    exact this
  have hs0 : 0 ≤ 1 - z.re ^ 2 := by nlinarith
  have hl := (le_max_left _ _).trans hlo
  have hr := (le_max_right _ _).trans hlo
  have hfl : ∀ a : ℝ, ‖z - (a : ℂ)‖ = 1 / 12 →
      z.im ≤ √((1 / 12) ^ 2 - (z.re - a) ^ 2) := fun a h => Real.le_sqrt_of_sq_le (by
    have := hq a
    rw [h] at this
    linarith)
  constructor
  · rintro ((h | h | h) | h)
    · refine .inr (.inr (.inr (le_antisymm hhi ?_)))
      rw [Real.sqrt_le_iff]
      exact ⟨hi, by rw [h] at hq0; linarith⟩
    · refine .inr (.inr (.inl (le_antisymm ?_ hlo)))
      refine le_trans ?_ (le_max_left _ _)
      have h' := hfl (-1 / 4) (by push_cast; rw [show z - -1 / 4 = z + 1 / 4 by ring]; exact h)
      rwa [show z.re - -1 / 4 = z.re + 1 / 4 by ring] at h'
    · refine .inr (.inr (.inl (le_antisymm ?_ hlo)))
      exact le_trans (hfl (1 / 4) (by push_cast; exact h)) (le_max_right _ _)
    · refine .inr (.inr (.inl (le_antisymm ?_ hlo)))
      rw [h]
      exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
  · rintro (h | h | h | h)
    · refine .inr (le_antisymm ?_ hi)
      rw [h] at hhi
      norm_num at hhi
      exact hhi
    · refine .inr (le_antisymm ?_ hi)
      rw [h] at hhi
      norm_num at hhi
      exact hhi
    · rcases hi.eq_or_lt with hi0 | hi0
      · exact .inr hi0.symm
      left; right
      rcases max_choice √((1 / 12) ^ 2 - (z.re + 1 / 4) ^ 2)
          √((1 / 12) ^ 2 - (z.re - 1 / 4) ^ 2) with e | e
      · have he : √((1 / 12) ^ 2 - (z.re + 1 / 4) ^ 2) = z.im := e.symm.trans h.symm
        have := (Real.sqrt_eq_iff_mul_self_eq_of_pos hi0).1 he
        exact .inl ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith))
      · have he : √((1 / 12) ^ 2 - (z.re - 1 / 4) ^ 2) = z.im := e.symm.trans h.symm
        have := (Real.sqrt_eq_iff_mul_self_eq_of_pos hi0).1 he
        exact .inr ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith))
    · refine .inl (.inl ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_))
      rw [hq0, h, Real.sq_sqrt hs0]
      ring

/-- **The halves of a standard pair of pants are discs**, with the rim made of the ends and of the
other half. -/
theorem isBallPair_pantsHalf (hs : IsStandardPants W ι) (b : Bool) :
    IsBallPair ℂ (pantsHalf ι b) (endsSet W ∪ pantsHalf ι (!b)) := by
  have hB := Model.Fill.isBallPair_between (a := -1) (b := 1) (by norm_num) (u := pantsFloor)
    (v := fun x => √(1 - x ^ 2)) (by unfold pantsFloor; fun_prop) (by fun_prop)
    (fun x hx => max_le
      (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2]))
      (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])))
    fun x hx => max_lt
      ((Real.sqrt_lt_sqrt_iff_of_pos (by nlinarith [hx.1, hx.2])).2 (by nlinarith [hx.1, hx.2]))
      ((Real.sqrt_lt_sqrt_iff_of_pos (by nlinarith [hx.1, hx.2])).2 (by nlinarith [hx.1, hx.2]))
  rw [← upperPants_eq] at hB
  let g : ℂ → ℂ := fun z => if b then z else conj z
  have hgc : Continuous g := by
    cases b
    exacts [Complex.continuous_conj, continuous_id]
  have hginv : ∀ z, g (g z) = z := fun z => by cases b <;> simp [g]
  have hgmem : ∀ z, g z ∈ halfPlane true ↔ z ∈ halfPlane b := fun z => by
    cases b
    exacts [conj_mem_halfPlane, Iff.rfl]
  have hgim : ∀ z, (g z).im = 0 ↔ z.im = 0 := fun z => by cases b <;> simp [g]
  have hgn : ∀ z, ‖g z‖ = ‖z‖ ∧ ‖g z + 1 / 4‖ = ‖z + 1 / 4‖ ∧ ‖g z - 1 / 4‖ = ‖z - 1 / 4‖ :=
    fun z => by
    cases b
    · have e : conj (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, map_ofNat]
      refine ⟨Complex.norm_conj z, ?_, ?_⟩
      · show ‖conj z + 1 / 4‖ = _
        rw [← Complex.norm_conj (z + 1 / 4), map_add, e]
      · show ‖conj z - 1 / 4‖ = _
        rw [← Complex.norm_conj (z - 1 / 4), map_sub, e]
    · exact ⟨rfl, rfl, rfl⟩
  have hιc : Continuous ι := hs.1.2.1.continuous
  have hmem : ∀ x, g (ι x) ∈
      {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := fun x => by
    have := hs.2.1.subset (mem_range_self x)
    obtain ⟨e₀, e₁, e₂⟩ := hgn (ι x)
    simpa only [mem_ofPred_eq, e₀, e₁, e₂] using this
  have hclosed : IsClosed (halfPlane b) := by
    cases b
    exacts [isClosed_le Complex.continuous_im continuous_const,
      isClosed_le continuous_const Complex.continuous_im]
  refine isBallPair_of_injOn (hclosed.preimage hιc).isCompact (hgc.comp hιc).continuousOn
    ((Function.LeftInverse.injective hginv).comp hs.1.1).injOn ?_ (fun x hx => ?_) hB
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmem x, (hgmem _).2 hx⟩
    · obtain ⟨hz₁, hz₂⟩ := hz
      have : g z ∈ range ι := by
        rw [hs.2.1]
        obtain ⟨e₀, e₁, e₂⟩ := hgn z
        simpa only [mem_ofPred_eq, e₀, e₁, e₂] using hz₁
      obtain ⟨x, hx⟩ := this
      refine ⟨x, ?_, (congrArg g hx).trans (hginv z)⟩
      show ι x ∈ halfPlane b
      rw [hx, ← hgmem, hginv]
      exact hz₂
  · obtain ⟨e₀, e₁, e₂⟩ := hgn (ι x)
    refine Iff.trans ?_ (upperPants_rim_iff (hmem x) ((hgmem _).2 hx))
    rw [Function.comp_apply, hgim, e₀, e₁, e₂, ← mem_endsSet_pants_iff hs]
    exact or_congr Iff.rfl (mem_halfPlane_not_iff hx)

end Pants

end BordismPresentation.Rigidity
