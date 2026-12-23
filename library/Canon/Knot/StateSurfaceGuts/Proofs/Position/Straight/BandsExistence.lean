/-
A family of bands has collar coordinates over a piece of the plane.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Bands
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Collar coordinates of a family of bands

An annulus is read over a round annulus of the plane and a square over a square, far apart from
each other.  The bicollars are made short so that they are disjoint.  The smooth boundary charts
are Cayley maps at the circles and turns at the sides of the squares; the corners of the squares
go to the curves bounding `P`.

## Main results

* `SkeinStructure.Guts.IsBandFamily.exists_isBandChart`: the collar coordinates.
* `SkeinStructure.Guts.IsBandFamily.finite_inter_curves`: the bands meet the curves finitely often.
-/

open Set Filter Topology Metric
open scoped ContDiff unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- An open embedding of the line in a short interval about zero, keeping zero. -/
theorem exists_squash {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ → ℝ, IsOpenEmbedding e ∧ e 0 = 0 ∧ ∀ v, |e v| < ε := by
  set φ := orderIsoIooNegOneOne ℝ
  have h1 : IsOpenEmbedding fun v => (φ v : ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding
  refine ⟨fun v => ε / 2 * ((φ v : ℝ) - φ 0),
    ((Homeomorph.mulLeft₀ (ε / 2) (by positivity)).isOpenEmbedding).comp
      ((Homeomorph.subRight ((φ 0 : Ioo (-1 : ℝ) 1) : ℝ)).isOpenEmbedding.comp h1), by simp,
    fun v => ?_⟩
  have hv := abs_lt.2 (show -1 < (φ v : ℝ) ∧ (φ v : ℝ) < 1 from (φ v).2)
  have h0 := abs_lt.2 (show -1 < (φ 0 : ℝ) ∧ (φ 0 : ℝ) < 1 from (φ 0).2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
  nlinarith [abs_sub ((φ v : ℝ)) (φ 0)]

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-! ### One band -/

/-- The round annulus. -/
def roundPiece : Set ℂ :=
  {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}

/-- The square. -/
def squarePiece : Set ℂ :=
  {w | |w.re| ≤ 1 ∧ |w.im| ≤ 1}

private theorem exists_cayley {R κ : ℝ} (hR : 0 < R) (hκ : κ = 1 ∨ κ = -1) {V : Set ℂ}
    (hV : IsOpen V) {y : ℂ} (hy : ‖y‖ = R) (hyV : y ∈ V) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, y ∈ ψ.source ∧ (ψ y).im = 0 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ψ.source ⊆ V ∧
      ∀ w ∈ ψ.source, 0 ≤ (ψ w).im ↔ 0 ≤ κ * (R - ‖w‖) := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ hR)
  have hκ2 : (κ : ℂ) * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  set f : ℂ → ℂ := fun w => (κ : ℂ) * Complex.I * ((y - w) / (y + w)) with hf
  set q : ℂ → ℂ := fun z => -(κ : ℂ) * Complex.I * z with hq
  set g : ℂ → ℂ := fun z => y * ((1 - q z) / (1 + q z)) with hg
  have hqf : ∀ w, q (f w) = (y - w) / (y + w) := fun w => by
    simp only [hq, hf]
    linear_combination (-((κ : ℂ) * κ) * ((y - w) / (y + w))) * Complex.I_sq +
      ((y - w) / (y + w)) * hκ2
  have hgf : ∀ w, y + w ≠ 0 → g (f w) = w := fun w hw => by
    simp only [hg, hqf]
    have h1 : (1 - (y - w) / (y + w)) = 2 * w / (y + w) := by field_simp; ring
    have h2 : (1 + (y - w) / (y + w)) = 2 * y / (y + w) := by field_simp; ring
    rw [h1, h2]
    field_simp
  have hne : ∀ z, 1 + q z ≠ 0 → y + g z = 2 * y / (1 + q z) ∧ y + g z ≠ 0 := fun z hz => by
    have h : y + g z = 2 * y / (1 + q z) := by simp only [hg]; field_simp; ring
    exact ⟨h, h ▸ div_ne_zero (mul_ne_zero two_ne_zero hy0) hz⟩
  have hfg : ∀ z, 1 + q z ≠ 0 → f (g z) = z := fun z hz => by
    simp only [hf, (hne z hz).1]
    have h : y - g z = 2 * y * q z / (1 + q z) := by simp only [hg]; field_simp; ring
    rw [h, div_div_div_cancel_right₀ hz, mul_comm (2 * y) (q z),
      mul_div_assoc, div_self (mul_ne_zero two_ne_zero hy0), mul_one]
    simp only [hq]
    linear_combination (-((κ : ℂ) * κ) * z) * Complex.I_sq + z * hκ2
  have hfs : ContDiffOn ℝ ∞ f {w | y + w ≠ 0} :=
    contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).mul
      ((contDiffOn_const.add contDiffOn_id).inv fun w hw => hw))
  have hqs : ContDiff ℝ ∞ q := contDiff_const.mul contDiff_id
  have hgs : ContDiffOn ℝ ∞ g {z | 1 + q z ≠ 0} :=
    contDiffOn_const.mul ((contDiffOn_const.sub hqs.contDiffOn).mul
      ((contDiffOn_const.add hqs.contDiffOn).inv fun z hz => hz))
  have ht : IsOpen {z | 1 + q z ≠ 0} :=
    isOpen_ne_fun (continuous_const.add hqs.continuous) continuous_const
  let ψ : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := g
      source := {w | y + w ≠ 0} ∩ V
      target := {z | 1 + q z ≠ 0} ∩ g ⁻¹' V
      map_source' := fun w hw => by
        refine ⟨?_, show g (f w) ∈ V by rw [hgf w hw.1]; exact hw.2⟩
        show 1 + q (f w) ≠ 0
        rw [hqf, show 1 + (y - w) / (y + w) = 2 * y / (y + w) by field_simp [hw.1.out]; ring]
        exact div_ne_zero (mul_ne_zero two_ne_zero hy0) hw.1
      map_target' := fun z hz => ⟨(hne z hz.1).2, hz.2⟩
      left_inv' := fun w hw => hgf w hw.1
      right_inv' := fun z hz => hfg z hz.1
      open_source := (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).inter hV
      open_target := hgs.continuousOn.isOpen_inter_preimage ht hV
      continuousOn_toFun := hfs.continuousOn.mono inter_subset_left
      continuousOn_invFun := hgs.continuousOn.mono inter_subset_left }
  refine ⟨ψ, ⟨by simp [hy0], hyV⟩, by show (f y).im = 0; simp [hf],
    hfs.mono inter_subset_left, hgs.mono inter_subset_left, inter_subset_right, fun w hw => ?_⟩
  show 0 ≤ (f w).im ↔ _
  have hn : 0 < Complex.normSq (y + w) := Complex.normSq_pos.2 hw.1
  have h1 : (f w).im = κ * ((R - ‖w‖) * (R + ‖w‖)) / Complex.normSq (y + w) := by
    have hre : ((y - w) / (y + w)).re = (‖y‖ ^ 2 - ‖w‖ ^ 2) / Complex.normSq (y + w) := by
      rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← add_div]
      simp [Complex.normSq_apply]
      ring
    simp only [hf, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, hre, hy]
    ring
  rw [h1]
  have h2 : 0 < R + ‖w‖ := by positivity
  constructor
  · intro h
    have := mul_nonneg h hn.le
    rw [div_mul_cancel₀ _ hn.ne'] at this
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ κ * (R - ‖w‖) * (R + ‖w‖)) h2
  · intro h
    exact div_nonneg (by nlinarith) hn.le

private theorem exists_side_chart {y : ℂ} {k : ℂ} (hk : k = 1 ∨ k = -1 ∨ k = Complex.I ∨ k =
    -Complex.I)
    (hre : (conj k * y).re = 1) (him : |(conj k * y).im| < 1) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, y ∈ ψ.source ∧ (ψ y).im = 0 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ w ∈ ψ.source, w ∈ squarePiece ↔ 0 ≤ (ψ w).im := by
  have hkk : k * conj k = 1 := by rcases hk with rfl | rfl | rfl | rfl <;> simp
  set e : ℂ ≃ₜ ℂ :=
    { toFun := fun w => Complex.I * (1 - conj k * w)
      invFun := fun z => k * (1 + Complex.I * z)
      left_inv := fun w => by
        linear_combination (k * (1 - conj k * w)) * Complex.I_sq + w * hkk
      right_inv := fun z => by
        linear_combination (-(Complex.I * (1 + Complex.I * z))) * hkk - z * Complex.I_sq }
  set V : Set ℂ := {w | 0 < (conj k * w).re ∧ |(conj k * w).im| < 1}
  have hVo : IsOpen V := (isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_const.mul continuous_id))).inter (isOpen_lt (Complex.continuous_im.comp
      (continuous_const.mul continuous_id)).abs continuous_const)
  refine ⟨e.toOpenPartialHomeomorph.restrOpen V hVo, ⟨trivial, hre ▸ one_pos, him⟩,
    by show (Complex.I * (1 - conj k * y)).im = 0; simp [hre],
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).contDiffOn,
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn,
    fun w hw => ?_⟩
  have hwV : w ∈ V := hw.2
  show _ ↔ 0 ≤ (Complex.I * (1 - conj k * w)).im
  rw [Complex.I_mul_im, Complex.sub_re, Complex.one_re, sub_nonneg]
  obtain ⟨h1, h2⟩ := hwV
  rcases hk with rfl | rfl | rfl | rfl <;> simp [squarePiece, abs_le, abs_lt] at h1 h2 ⊢ <;>
    constructor <;> intros <;> (try constructor) <;> (try constructor) <;> linarith

private theorem mem_interior_squarePiece {w : ℂ} (h1 : |w.re| < 1) (h2 : |w.im| < 1) :
    w ∈ interior squarePiece := by
  refine interior_maximal (s := squarePiece) (t := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1})
    (fun z hz => ?_) ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)) ?_
  exacts [⟨le_of_lt hz.1, le_of_lt hz.2⟩, ⟨h1, h2⟩]

private theorem mem_interior_roundPiece {w : ℂ} (h1 : 1 < ‖w‖) (h2 : ‖w‖ < 2) :
    w ∈ interior roundPiece := by
  refine interior_maximal (s := roundPiece) (t := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2})
    (fun z hz => ?_) ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) ?_
  exacts [⟨le_of_lt hz.1, le_of_lt hz.2⟩, ⟨h1, h2⟩]

/-- The round annulus is the product of the circle and the interval. -/
def roundPieceHomeomorph : Circle × I ≃ₜ roundPiece where
  toFun p := ⟨(((1 + (p.2 : ℝ) : ℝ)) : ℂ) * (p.1 : ℂ), by
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    simp only [roundPiece, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Circle.norm_coe, mul_one, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.2)]
    constructor <;> linarith⟩
  invFun w := ((⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
      simp [Submonoid.unitSphere, (zero_lt_one.trans_le w.2.1).ne']⟩ : Circle),
    (⟨‖(w : ℂ)‖ - 1, by constructor <;> linarith [w.2.1, w.2.2]⟩ : I))
  left_inv p := by
    have h1 := p.2.2.1
    have h : ‖(((1 + (p.2 : ℝ) : ℝ)) : ℂ) * (p.1 : ℂ)‖ = 1 + p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.2)]
    have h0 : (((1 + (p.2 : ℝ) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · show _ / _ = _
      rw [h]
      field_simp
    · show ‖_‖ - 1 = _
      rw [h]
      ring
  right_inv w := by
    apply Subtype.ext
    show ((1 + (‖(w : ℂ)‖ - 1) : ℝ) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = w
    have : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le w.2.1).ne'
    rw [add_sub_cancel]
    field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun w => ?_) _) (by fun_prop)
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le w.2.1).ne'

/-- The square is the product of two intervals. -/
def squarePieceHomeomorph : I × I ≃ₜ squarePiece where
  toFun p := ⟨((2 * (p.1 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (p.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I, by
    simp only [squarePiece, mem_ofPred_eq, abs_le]
    simp
    exact ⟨⟨p.1.2.1, by linarith [p.1.2.2]⟩, p.2.2.1, by linarith [p.2.2.2]⟩⟩
  invFun w := (⟨((w : ℂ).re + 1) / 2, by
      constructor <;> linarith [(abs_le.1 w.2.1).1, (abs_le.1 w.2.1).2]⟩,
    ⟨((w : ℂ).im + 1) / 2, by constructor <;> linarith [(abs_le.1 w.2.2).1, (abs_le.1 w.2.2).2]⟩)
  left_inv p := by refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
  right_inv w := by apply Subtype.ext; apply Complex.ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An annulus has collar coordinates over the round annulus. -/
private theorem exists_round {A : Set X} (hA : Manifold3.IsEssentialAnnulus P A) :
    ∃ c : ↥roundPiece × ℝ → X, IsOpenEmbedding c ∧ range (fun y => c (y, 0)) = A ∧
      ∀ y : roundPiece, (y : ℂ) ∈ interior roundPiece ∨
        ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (y : ℂ) ∈ ψ.source ∧ (ψ y).im = 0 ∧
          ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
          ∀ w ∈ ψ.source, w ∈ roundPiece ↔ 0 ≤ (ψ w).im := by
  obtain ⟨c, hc, hr, -⟩ := hA
  refine ⟨fun p => c (roundPieceHomeomorph.symm p.1, p.2),
    hc.comp (roundPieceHomeomorph.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id), ?_,
    fun y => ?_⟩
  · rw [← hr]
    exact roundPieceHomeomorph.symm.surjective.range_comp fun p => c (p, 0)
  · obtain ⟨h1, h2⟩ := y.2
    rcases h1.eq_or_lt with h | h
    · obtain ⟨ψ, h3, h4, h5, h6, hV, h7⟩ := exists_cayley (κ := -1) one_pos (.inr rfl)
        (isOpen_lt continuous_norm continuous_const : IsOpen {w : ℂ | ‖w‖ < 2}) h.symm
        (show ‖(y : ℂ)‖ < 2 by linarith)
      refine .inr ⟨ψ, h3, h4, h5, h6, fun w hw => ?_⟩
      have := (hV hw).out
      rw [h7 w hw]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, this.le⟩⟩
    · rcases h2.eq_or_lt with h' | h'
      · obtain ⟨ψ, h3, h4, h5, h6, hV, h7⟩ := exists_cayley (κ := 1) two_pos (.inl rfl)
          (isOpen_lt continuous_const continuous_norm : IsOpen {w : ℂ | 1 < ‖w‖}) h'
          (show 1 < ‖(y : ℂ)‖ by linarith)
        refine .inr ⟨ψ, h3, h4, h5, h6, fun w hw => ?_⟩
        have := (hV hw).out
        rw [h7 w hw]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨this.le, by linarith⟩⟩
      · exact .inl (mem_interior_roundPiece h h')

/-- A square has collar coordinates over the square. -/
private theorem exists_square {Q : Set X} (hQ : Manifold3.IsEssentialProductDisc P Q) :
    ∃ c : ↥squarePiece × ℝ → X, IsOpenEmbedding c ∧ range (fun y => c (y, 0)) = Q ∧
      ∀ y : squarePiece, c (y, 0) ∉ P ∩ parabolic P → (y : ℂ) ∈ interior squarePiece ∨
        ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (y : ℂ) ∈ ψ.source ∧ (ψ y).im = 0 ∧
          ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
          ∀ w ∈ ψ.source, w ∈ squarePiece ↔ 0 ≤ (ψ w).im := by
  obtain ⟨c₀, hc₀, hr, hends, -⟩ := hQ
  set c : ↥squarePiece × ℝ → X := fun p => c₀ (squarePieceHomeomorph.symm p.1, p.2)
  have hc : IsOpenEmbedding c :=
    hc₀.comp (squarePieceHomeomorph.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  refine ⟨c, hc, ?_, fun y hy => ?_⟩
  · rw [← hr]
    exact squarePieceHomeomorph.symm.surjective.range_comp fun p => c₀ (p, 0)
  have hside : ∀ z : squarePiece, ∀ k : ℂ,
      (k = 1 ∨ k = -1 ∨ k = Complex.I ∨ k = -Complex.I) → (conj k * z).re = 1 →
      |(conj k * z).im| < 1 → ∀ v, c (z, v) ∈ TopManifold.boundary 3 X := fun z k hk h1 h2 v => by
    obtain ⟨ψ, h3, h4, -, -, h5⟩ := exists_side_chart hk h1 h2
    exact mem_boundary_of_chart hc h3 h4 h5 v
  have hPc : ∀ z : squarePiece, c (z, 0) ∈ P ↔ (z : ℂ).im = -1 ∨ (z : ℂ).im = 1 := fun z => by
    refine (hends _).trans ?_
    simp [squarePieceHomeomorph, Subtype.ext_iff]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  by_cases hi : |(y : ℂ).im| < 1
  · by_cases hr' : |(y : ℂ).re| < 1
    · exact .inl (mem_interior_squarePiece hr' hi)
    · right
      rcases le_or_gt 0 (y : ℂ).re with h | h
      · refine exists_side_chart (k := 1) (.inl rfl) ?_ (by simpa using hi)
        rw [abs_of_nonneg h, not_lt] at hr'
        simp
        linarith [(abs_le.1 y.2.1).2]
      · refine exists_side_chart (k := -1) (.inr (.inl rfl)) ?_ (by simpa using hi)
        rw [abs_of_neg h, not_lt] at hr'
        simp
        linarith [(abs_le.1 y.2.1).1]
  have him : (y : ℂ).im = -1 ∨ (y : ℂ).im = 1 := by
    rw [not_lt] at hi
    rcases abs_cases (y : ℂ).im with h | h
    · exact .inr (by linarith [(abs_le.1 y.2.2).2])
    · exact .inl (by linarith [(abs_le.1 y.2.2).1])
  by_cases hr' : |(y : ℂ).re| < 1
  · right
    rcases him with h | h
    · exact exists_side_chart (k := -Complex.I) (.inr (.inr (.inr rfl))) (by simp [h])
        (by simpa using hr')
    · exact exists_side_chart (k := Complex.I) (.inr (.inr (.inl rfl))) (by simp [h])
        (by simpa using hr')
  -- a corner, approached along its vertical side
  refine absurd ⟨(hPc y).2 him, ?_⟩ hy
  rw [not_lt] at hr'
  have hy1 : (y : ℂ).re = 1 ∨ (y : ℂ).re = -1 := by
    rcases abs_cases (y : ℂ).re with h | h
    · exact .inl (by linarith [(abs_le.1 y.2.1).2])
    · exact .inr (by linarith [(abs_le.1 y.2.1).1])
  have hcoord : ∀ x s : ℝ, ((x : ℂ) + (s : ℂ) * Complex.I).re = x ∧
      ((x : ℂ) + (s : ℂ) * Complex.I).im = s := fun x s => by simp
  have hu : ∀ n : ℕ, |(1 - 1 / (n + 2 : ℝ)) * (y : ℂ).im| < 1 := fun n => by
    have h1 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h2 : 1 / (n + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    rw [abs_mul, show |(y : ℂ).im| = 1 from him.elim (fun h => by rw [h]; simp)
      fun h => by rw [h]; simp, mul_one, abs_of_nonneg (by linarith)]
    linarith
  set z : ℕ → squarePiece := fun n => ⟨((y : ℂ).re : ℂ) +
      (((1 - 1 / (n + 2 : ℝ)) * (y : ℂ).im : ℝ) : ℂ) * Complex.I,
    ⟨by rw [(hcoord _ _).1]; exact y.2.1, by rw [(hcoord _ _).2]; exact (hu n).le⟩⟩ with hz
  have hzre : ∀ n, (z n : ℂ).re = (y : ℂ).re := fun n => (hcoord _ _).1
  have hzi : ∀ n, |(z n : ℂ).im| < 1 := fun n => by
    rw [show (z n : ℂ).im = _ from (hcoord _ _).2]
    exact hu n
  have hlim : Tendsto (fun n => c (z n, 0)) atTop (𝓝 (c (y, 0))) := by
    refine (hc.continuous.tendsto _).comp (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    refine tendsto_subtype_rng.2 ?_
    have h0 : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hf : Continuous fun s : ℝ =>
        ((y : ℂ).re : ℂ) + (((1 - s) * (y : ℂ).im : ℝ) : ℂ) * Complex.I := by fun_prop
    have := (hf.tendsto 0).comp h0
    simpa [Function.comp_def, hz, Complex.re_add_im] using this
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ⟨?_, fun h => ?_⟩)
  · rcases hy1 with h | h
    · exact hside (z n) 1 (.inl rfl) (by simp [hzre, h]) (by simpa using hzi n) 0
    · exact hside (z n) (-1) (.inr (.inl rfl)) (by simp [hzre, h]) (by simpa using hzi n) 0
  · rcases (hPc _).1 h with h' | h' <;> simpa [h'] using hzi n

/-! ### All bands -/

/-- Pieces with collar coordinates of disjoint sets go to one piece, far apart. -/
theorem exists_isBandChart_iUnion [T2Space X] {N : ℕ} {T : Fin N → Set X}
    (hd : Pairwise fun i j => Disjoint (T i) (T j)) (B : Fin N → Set ℂ)
    (hB : ∀ j, IsCompact (B j)) (hB3 : ∀ j, ∀ w ∈ B j, ‖w‖ ≤ 3)
    (c : ∀ j, ↥(B j) × ℝ → X) (hc : ∀ j, IsOpenEmbedding (c j))
    (hT : ∀ j, range (fun y => c j (y, 0)) = T j)
    (hchart : ∀ j, ∀ y : B j, c j (y, 0) ∉ P ∩ parabolic P → (y : ℂ) ∈ interior (B j) ∨
      ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (y : ℂ) ∈ ψ.source ∧ (ψ y).im = 0 ∧
        ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
        ∀ w ∈ ψ.source, w ∈ B j ↔ 0 ≤ (ψ w).im)
    (ρ : Fin N → ℂ → ℝ) (hρ : ∀ j, ContinuousOn (ρ j) (frontier (B j)))
    (hρv : ∀ j, ∀ y ∈ frontier (B j), y ≠ 0 ∧ (ρ j y = 1 ∨ ρ j y = 2))
    (hρi : ∀ j, InjOn (fun y => ρ j y • (‖y‖⁻¹ • y)) (frontier (B j))) :
    ∃ (base : Set ℂ) (c' : ↥base × ℝ → X), IsBandChart P (⋃ j, T j) base c' := by
  classical
  -- short collars
  have hTc : ∀ j, IsCompact (T j) := fun j => by
    rw [← hT j]
    have := isCompact_iff_compactSpace.1 (hB j)
    exact isCompact_range ((hc j).continuous.comp (continuous_id.prodMk continuous_const))
  have hsep : ∀ i j, i ≠ j → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ T i ⊆ U ∧ T j ⊆ V ∧
      Disjoint U V := fun i j hij =>
    SeparatedNhds.of_isCompact_isCompact (hTc i) (hTc j) (hd hij)
  choose U V hU hV hTU hTV hUV using hsep
  set W : Fin N → Set X := fun i =>
    ⋂ j, if h : i = j then univ else U i j h ∩ V j i (Ne.symm h)
  have hW : ∀ i, IsOpen (W i) ∧ T i ⊆ W i := fun i => by
    refine ⟨isOpen_iInter_of_finite fun j => ?_, subset_iInter fun j => ?_⟩
    · split_ifs
      exacts [isOpen_univ, (hU _ _ _).inter (hV _ _ _)]
    · split_ifs
      exacts [subset_univ _, subset_inter (hTU _ _ _) (hTV _ _ _)]
  have hWd : ∀ i j, i ≠ j → Disjoint (W i) (W j) := fun i j hij => by
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 := mem_iInter.1 hx j
    have h2 := mem_iInter.1 hx' i
    rw [dif_neg hij] at h1
    rw [dif_neg (Ne.symm hij)] at h2
    exact disjoint_left.1 (hUV i j hij) h1.1 h2.2
  have hε : ∀ j, ∃ ε > (0 : ℝ), ∀ (y : B j) (v : ℝ), |v| < ε → c j (y, v) ∈ W j := fun j => by
    have := isCompact_iff_compactSpace.1 (hB j)
    obtain ⟨u, v, hu, hv, huu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := B j))
      (isCompact_singleton (x := (0 : ℝ))) ((hW j).1.preimage (hc j).continuous) (by
        rintro ⟨y, t⟩ ⟨-, rfl : t = 0⟩
        exact (hW j).2 (hT j ▸ mem_range_self y))
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    exact ⟨ε, hε, fun y t ht => huv ⟨huu trivial, hεv (by simpa using ht)⟩⟩
  choose ε hε hεW using hε
  choose e he he0 heε using fun j => exists_squash (hε j)
  -- the pieces far apart
  set a : Fin N → ℂ := fun j => ((20 * (j : ℕ) : ℝ) : ℂ) with ha
  have hfar : ∀ i j (w : ℂ), ‖w - a i‖ < 10 → ‖w - a j‖ < 10 → i = j := fun i j w hi hj => by
    by_contra hne
    have h1 : ‖a i - a j‖ < 20 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (a i) w (a j), norm_sub_rev w (a i)]
    have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [ha, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h1
    linarith
  set base : Set ℂ := ⋃ j, (fun w => w + a j) '' B j with hbase
  have hbc : IsCompact base :=
    isCompact_iUnion fun j => (hB j).image (continuous_add_const (a j))
  have hmem : ∀ j (w : ℂ), ‖w - a j‖ < 10 → (w ∈ base ↔ w - a j ∈ B j) := fun j w hw => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, w - a j, h, by simp⟩⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
    obtain rfl : i = j := hfar i j _ (by simpa using (hB3 i z hz).trans_lt (by norm_num)) hw
    simpa using hz
  set ι : ∀ j, ↥(B j) × ℝ → ↥base × ℝ := fun j p =>
    (⟨(p.1 : ℂ) + a j, mem_iUnion.2 ⟨j, p.1, p.1.2, rfl⟩⟩, p.2)
  have hιo : ∀ j, IsOpenEmbedding (ι j) := fun j => by
    set f : ↥(B j) → ↥base := fun z => ⟨(z : ℂ) + a j, mem_iUnion.2 ⟨j, z, z.2, rfl⟩⟩ with hf
    suffices hfo : IsOpenEmbedding f from hfo.prodMap IsOpenEmbedding.id
    refine ⟨IsEmbedding.of_comp (g := (Subtype.val : base → ℂ))
      ((continuous_subtype_val.add continuous_const).subtype_mk _) continuous_subtype_val
      ((Homeomorph.addRight (a j)).isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    convert ((isOpen_ball (x := a j) (ε := 10)).preimage
      (continuous_subtype_val : Continuous fun w : base => (w : ℂ))) using 1
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      simpa [hf, mem_ball, Complex.dist_eq] using (hB3 j z z.2).trans_lt (by norm_num)
    · intro hw
      have hw' : ‖(w : ℂ) - a j‖ < 10 := by simpa [mem_ball, Complex.dist_eq] using hw
      exact ⟨⟨(w : ℂ) - a j, (hmem j w hw').1 w.2⟩, Subtype.ext (by simp [hf])⟩
  set E : (Σ j, ↥(B j) × ℝ) → ↥base × ℝ := fun s => ι s.1 s.2
  have hEb : Function.Bijective E := by
    refine ⟨?_, fun ⟨w, v⟩ => ?_⟩
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      have h' : (p.1 : ℂ) + a i = q.1 + a j := congrArg (fun z => ((z.1 : base) : ℂ)) h
      obtain rfl : i = j := hfar i j (q.1 + a j)
        (by rw [← h']; simpa using (hB3 i _ p.1.2).trans_lt (by norm_num))
        (by simpa using (hB3 j _ q.1.2).trans_lt (by norm_num))
      exact congrArg (Sigma.mk i) ((hιo i).injective h)
    · obtain ⟨j, z, hz, hzw⟩ := mem_iUnion.1 w.2
      exact ⟨⟨j, ⟨z, hz⟩, v⟩, Prod.ext (Subtype.ext hzw) rfl⟩
  let eE : (Σ j, ↥(B j) × ℝ) ≃ₜ ↥base × ℝ := (Equiv.ofBijective E hEb).toHomeomorphOfContinuousOpen
    (continuous_sigma fun j => (hιo j).continuous) (isOpenMap_sigma.2 fun j => (hιo j).isOpenMap)
  set d : (Σ j, ↥(B j) × ℝ) → X := fun s => c s.1 (s.2.1, e s.1 s.2.2) with hd'
  have hdj : ∀ j, IsOpenEmbedding fun p : ↥(B j) × ℝ => d ⟨j, p⟩ := fun j =>
    (hc j).comp (IsOpenEmbedding.id.prodMap (he j))
  have hdo : IsOpenEmbedding d := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sigma fun j => (hdj j).continuous) ?_
          (isOpenMap_sigma.2 fun j => (hdj j).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain rfl : i = j := by
      by_contra hne
      refine disjoint_left.1 (hWd i j hne) (hεW i p.1 _ (heε i p.2)) ?_
      rw [show c i (p.1, e i p.2) = c j (q.1, e j q.2) from h]
      exact hεW j q.1 _ (heε j q.2)
    exact congrArg (Sigma.mk i) ((hdj i).injective h)
  have hE : ∀ j p, eE.symm (ι j p) = ⟨j, p⟩ := fun j p =>
    eE.symm_apply_eq.2 (show ι j p = E ⟨j, p⟩ from rfl)
  refine ⟨base, d ∘ eE.symm, hbc, hdo.comp eE.symm.isOpenEmbedding, ?_, fun y hy => ?_, ?_⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨w, rfl⟩
      obtain ⟨⟨j, p⟩, hp⟩ := hEb.2 (w, 0)
      obtain hp0 : p.2 = 0 := congrArg Prod.snd hp
      refine mem_iUnion.2 ⟨j, hT j ▸ ⟨p.1, ?_⟩⟩
      show c j (p.1, 0) = d (eE.symm (w, 0))
      rw [← hp, show E ⟨j, p⟩ = ι j p from rfl, hE, hd']
      simp [hp0, he0]
    · rw [← hT j]
      rintro _ ⟨z, rfl⟩
      refine ⟨(ι j (z, 0)).1, ?_⟩
      show d (eE.symm (ι j (z, 0))) = c j (z, 0)
      rw [hE, hd']
      simp [he0]
  · obtain ⟨⟨j, p⟩, hp⟩ := hEb.2 (y, 0)
    have hp1 : (p.1 : ℂ) + a j = y := congrArg (fun z => ((z.1 : base) : ℂ)) hp
    have hp0 : p.2 = 0 := congrArg Prod.snd hp
    have hy' : c j (p.1, 0) ∉ P ∩ parabolic P := fun h => hy (by
      show d (eE.symm (y, 0)) ∈ _
      rw [← hp, show E ⟨j, p⟩ = ι j p from rfl, hE, hd']
      simpa [hp0, he0] using h)
    rcases hchart j p.1 hy' with h | ⟨ψ, h1, h2, h3, h4, h5⟩
    · refine .inl (interior_mono (show (fun w => w + a j) '' B j ⊆ base from fun w hw =>
        mem_iUnion.2 ⟨j, hw⟩) ?_)
      rw [show (fun w => w + a j) = Homeomorph.addRight (a j) from rfl, ← Homeomorph.image_interior]
      exact ⟨_, h, hp1⟩
    · set τ : OpenPartialHomeomorph ℂ ℂ :=
        ((Homeomorph.addRight (a j)).symm.toOpenPartialHomeomorph.trans ψ).restrOpen
          (ball (a j) 10) isOpen_ball with hτ
      have hτa : ∀ w, τ w = ψ (w - a j) := fun w => by simp
          [hτ, Homeomorph.addRight, sub_eq_add_neg]
      have hτs : ∀ w ∈ τ.source, w - a j ∈ ψ.source ∧ ‖w - a j‖ < 10 := fun w hw => by
        simpa [hτ, Homeomorph.addRight, sub_eq_add_neg, mem_ball, Complex.dist_eq] using hw
      refine .inr ⟨τ, ?_, by rw [hτa, ← hp1, add_sub_cancel_right]; exact h2, ?_, ?_,
          fun w hw => ?_⟩
      · simp [hτ, Homeomorph.addRight, ← hp1, mem_ball, h1]
        linarith [hB3 j _ p.1.2]
      · exact (h3.comp (contDiff_id.sub contDiff_const).contDiffOn fun w hw => (hτs w hw).1).congr
          fun w _ => hτa w
      · have hts : ∀ z ∈ τ.target, z ∈ ψ.target := fun z hz => by
          have := τ.map_target hz
          rw [← τ.right_inv hz, hτa]
          exact ψ.map_source (hτs _ this).1
        refine ((h4.add contDiffOn_const (g := fun _ => a j)).mono hts).congr fun z _ => ?_
        simp [hτ, Homeomorph.addRight]
      · rw [hτa, hmem j w (hτs w hw).2]
        exact h5 _ (hτs w hw).1
  · -- the circles
    obtain ⟨s, hs, hs0, hs1⟩ := exists_squash one_pos
    set ξ : Fin N → ℂ × ℝ → ℂ := fun j p =>
      a j + (1 + s p.2 / 5) • (ρ j (p.1 - a j) • (‖p.1 - a j‖⁻¹ • (p.1 - a j))) with hξ
    set idx : ℂ → ℂ × ℝ → ℂ := fun w p =>
      if h : ∃ j, ‖w - a j‖ < 10 then ξ h.choose p else 0
    set ξ' : ℂ × ℝ → ℂ := fun p => idx p.1 p
    have hξ' : ∀ j p, ‖p.1 - a j‖ < 10 → ξ' p = ξ j p := fun j p hp => by
      have h : ∃ i, ‖p.1 - a i‖ < 10 := ⟨j, hp⟩
      show (if h : ∃ i, ‖p.1 - a i‖ < 10 then ξ h.choose p else 0) = _
      rw [dif_pos h, hfar _ _ _ h.choose_spec hp]
    have hfr : ∀ y ∈ frontier base, ∃ j, ‖y - a j‖ < 10 ∧ y - a j ∈ frontier (B j) := fun y hy => by
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (hbc.isClosed.frontier_subset hy)
      have hn : ‖z + a j - a j‖ < 10 := by simpa using (hB3 j z hz).trans_lt (by norm_num)
      refine ⟨j, hn, subset_closure (by simpa using hz), fun h => hy.2 ?_⟩
      refine interior_mono (show (fun w => w + a j) '' B j ⊆ base from fun w hw =>
        mem_iUnion.2 ⟨j, hw⟩) ?_
      rw [show (fun w => w + a j) = Homeomorph.addRight (a j) from rfl, ← Homeomorph.image_interior]
      exact ⟨_, h, by simp⟩
    have hnorm : ∀ j y v, y - a j ∈ frontier (B j) →
        ‖ξ j (y, v) - a j‖ = (1 + s v / 5) * ρ j (y - a j) := fun j y v h => by
      obtain ⟨h0, h12⟩ := hρv j _ h
      have h1 : 0 < 1 + s v / 5 := by linarith [neg_lt_of_abs_lt (hs1 v)]
      simp only [hξ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_inv, abs_norm]
      rw [abs_of_pos h1, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one, abs_of_pos]
      rcases h12 with h' | h' <;> linarith
    have hlt : ∀ j y v, y - a j ∈ frontier (B j) → ‖ξ j (y, v) - a j‖ < 10 := fun j y v h => by
      rw [hnorm j y v h]
      rcases (hρv j _ h).2 with h' | h' <;> rw [h'] <;> linarith [lt_of_abs_lt (hs1 v)]
    refine ⟨ξ', N * 2, fun k => a (finProdFinEquiv.symm k).1,
      fun k => ((finProdFinEquiv.symm k).2 : ℕ) + 1, ?_, ?_, fun k => by positivity,
      fun y hy v => ?_⟩
    · refine fun p hp => ?_
      obtain ⟨j, hj, hjf⟩ := hfr p.1 hp.1
      have hnear : ∀ᶠ q in 𝓝[frontier base ×ˢ univ] p, ‖q.1 - a j‖ < 10 :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_fst.sub continuous_const).norm
          continuous_const).mem_nhds hj)
      set S : Set (ℂ × ℝ) := {q | q.1 - a j ∈ frontier (B j)}
      have hcon : ContinuousOn (ξ j) S := by
        have h1 : ContinuousOn (fun q : ℂ × ℝ => q.1 - a j) S := by fun_prop
        have h2 : ContinuousOn (fun q : ℂ × ℝ => ‖q.1 - a j‖⁻¹) S :=
          h1.norm.inv₀ fun q hq => norm_ne_zero_iff.2 (hρv j _ hq).1
        exact continuousOn_const.add ((continuousOn_const.add
          ((hs.continuous.comp continuous_snd).continuousOn.div_const _)).smul
            (((hρ j).comp h1 fun q hq => hq).smul (h2.smul h1)))
      refine ((hcon p hjf).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
        (hnear.mono fun q hq => hξ' j q hq) (hξ' j p hj)
      filter_upwards [hnear, self_mem_nhdsWithin] with q hq hq'
      obtain ⟨i, hi, hif⟩ := hfr q.1 hq'.1
      obtain rfl := hfar i j _ hi hq
      exact hif
    · rintro ⟨y, v⟩ ⟨hy, -⟩ ⟨y', v'⟩ ⟨hy', -⟩ h
      obtain ⟨j, hj, hjf⟩ := hfr y hy
      obtain ⟨j', hj', hjf'⟩ := hfr y' hy'
      rw [hξ' j _ hj, hξ' j' _ hj'] at h
      obtain rfl : j = j' := hfar j j' _ (hlt j y v hjf) (by rw [h]; exact hlt j' y' v' hjf')
      have hn := congrArg (fun z => ‖z - a j‖) h
      simp only [hnorm j y v hjf, hnorm j y' v' hjf'] at hn
      have e1 := abs_lt.1 (hs1 v)
      have e2 := abs_lt.1 (hs1 v')
      have hρeq : ρ j (y - a j) = ρ j (y' - a j) := by
        rcases (hρv j _ hjf).2 with h' | h' <;> rcases (hρv j _ hjf').2 with h'' | h'' <;>
          rw [h', h''] at hn ⊢ <;> linarith
      have hss : s v = s v' := by
        rcases (hρv j _ hjf').2 with h'' | h'' <;> rw [hρeq, h''] at hn <;> linarith
      have hne : (1 : ℝ) + s v' / 5 ≠ 0 := by linarith
      simp only [hξ, hss, add_right_inj] at h
      have := hρi j hjf hjf' (smul_right_injective ℂ hne h)
      exact Prod.ext (sub_left_inj.1 this) (hs.injective hss)
    · obtain ⟨j, hj, hjf⟩ := hfr y hy
      have e1 := abs_lt.1 (hs1 v)
      constructor
      · rintro ⟨k, hk⟩
        rw [hξ' j (y, v) hj] at hk
        obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective k
        simp only [Equiv.symm_apply_apply] at hk
        have hr : ((r : ℕ) : ℝ) + 1 = 1 ∨ ((r : ℕ) : ℝ) + 1 = 2 := by
          fin_cases r <;> norm_num
        obtain rfl : i = j := hfar i j _ (by rw [hk]; rcases hr with h | h <;> linarith)
          (hlt j y v hjf)
        rw [hnorm i y v hjf] at hk
        refine hs.injective (hs0.symm ▸ ?_)
        rcases hr with hr | hr <;> rcases (hρv i _ hjf).2 with h' | h' <;>
          rw [h', hr] at hk <;> linarith
      · rintro rfl
        rcases (hρv j _ hjf).2 with h' | h'
        · refine ⟨finProdFinEquiv (j, 0), ?_⟩
          rw [hξ' j (y, 0) hj]
          simp only [Equiv.symm_apply_apply]
          rw [ hnorm j y 0 hjf, hs0, h']
          norm_num
        · refine ⟨finProdFinEquiv (j, 1), ?_⟩
          rw [hξ' j (y, 0) hj]
          simp only [Equiv.symm_apply_apply]
          rw [ hnorm j y 0 hjf, hs0, h']
          norm_num

private theorem frontier_roundPiece {y : ℂ} (hy : y ∈ frontier roundPiece) :
    ‖y‖ = 1 ∨ ‖y‖ = 2 := by
  have hc : IsClosed roundPiece :=
    (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  obtain ⟨h1, h2⟩ := hc.frontier_subset hy
  by_contra h
  rw [not_or] at h
  exact hy.2 (mem_interior_roundPiece (lt_of_le_of_ne h1 (Ne.symm h.1)) (lt_of_le_of_ne h2 h.2))

private theorem frontier_squarePiece {y : ℂ} (hy : y ∈ frontier squarePiece) :
    max |y.re| |y.im| = 1 := by
  have hc : IsClosed squarePiece := (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨h1, h2⟩ := hc.frontier_subset hy
  refine le_antisymm (max_le h1 h2) (not_lt.1 fun h => hy.2 ?_)
  exact mem_interior_squarePiece ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)

/-- **A family of bands has collar coordinates.** -/
theorem IsBandFamily.exists_isBandChart [T2Space X] {k l : ℕ} {a : Fin k → C(Circle × I, X)}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q) :
    ∃ (base : Set ℂ) (c : ↥base × ℝ → X), IsBandChart P (bandUnion a q) base c := by
  set T : Fin (k + l) → Set X := fun j =>
    Sum.elim (fun i => range (a i)) (fun i => range (q i)) (finSumFinEquiv.symm j)
  have hU : bandUnion a q = ⋃ j, T j := by
    rw [finSumFinEquiv.symm.surjective.iUnion_comp
      (fun s => Sum.elim (fun i => range (a i)) (fun i => range (q i)) s), iUnion_sum]
    rfl
  have hdata : ∀ s : Fin k ⊕ Fin l, ∃ (B : Set ℂ) (c : ↥B × ℝ → X) (ρ : ℂ → ℝ),
      (IsCompact B ∧ (∀ w ∈ B, ‖w‖ ≤ 3) ∧ IsOpenEmbedding c ∧
      range (fun y => c (y, 0)) = Sum.elim (fun i => range (a i)) (fun i => range (q i)) s) ∧
      (∀ y : B, c (y, 0) ∉ P ∩ parabolic P → (y : ℂ) ∈ interior B ∨
        ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (y : ℂ) ∈ ψ.source ∧ (ψ y).im = 0 ∧
          ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
          ∀ w ∈ ψ.source, w ∈ B ↔ 0 ≤ (ψ w).im) ∧
      ContinuousOn ρ (frontier B) ∧ (∀ y ∈ frontier B, y ≠ 0 ∧ (ρ y = 1 ∨ ρ y = 2)) ∧
      InjOn (fun y => ρ y • (‖y‖⁻¹ • y)) (frontier B) := fun s => by
    rcases s with i | j
    · obtain ⟨c, hc, hr, hch⟩ := exists_round (H.annulus i).2.1
      refine ⟨roundPiece, c, fun y => ‖y‖, ⟨?_, fun w hw => hw.2.trans (by norm_num), hc, hr⟩,
        fun y _ => hch y, continuous_norm.continuousOn, fun y hy => ⟨?_, frontier_roundPiece hy⟩,
        fun y hy z hz h => ?_⟩
      · exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) fun w hw =>
              mem_closedBall_zero_iff.2 hw.2
      · rintro rfl
        rcases frontier_roundPiece hy with h | h <;> simp at h
      · have hy0 : ‖y‖ ≠ 0 := by rcases frontier_roundPiece hy with h' | h' <;> simp [h']
        have hz0 : ‖z‖ ≠ 0 := by rcases frontier_roundPiece hz with h' | h' <;> simp [h']
        simpa [smul_smul, hy0, hz0] using h
    · obtain ⟨c, hc, hr, hch⟩ := exists_square (H.square j).2.1
      have hn : ∀ y ∈ frontier squarePiece, y ≠ 0 := fun y hy h => by
        simpa [h] using frontier_squarePiece hy
      refine ⟨squarePiece, c, fun _ => 1, ⟨?_, fun w hw => ?_, hc, hr⟩, hch, continuousOn_const,
        fun y hy => ⟨hn y hy, .inl rfl⟩, fun y hy z hz h => ?_⟩
      · exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
          ((isClosed_le Complex.continuous_re.abs continuous_const).inter
            (isClosed_le Complex.continuous_im.abs continuous_const)) fun w hw =>
              mem_closedBall_zero_iff.2 (by
                linarith [Complex.norm_le_abs_re_add_abs_im w, hw.1, hw.2])
      · linarith [Complex.norm_le_abs_re_add_abs_im w, hw.1, hw.2]
      · simp only [one_smul] at h
        have hy1 := frontier_squarePiece hy
        have hz1 := frontier_squarePiece hz
        have hy0 := norm_pos_iff.2 (hn y hy)
        have hz0 := norm_pos_iff.2 (hn z hz)
        have hyz : y = (‖y‖ / ‖z‖) • z := by
          rw [div_eq_mul_inv, mul_smul, ← h, smul_inv_smul₀ hy0.ne']
        have hl : ‖y‖ / ‖z‖ = 1 := by
          have := hy1
          rw [hyz, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
            ← mul_max_of_nonneg _ _ (abs_nonneg _), hz1, mul_one,
            abs_of_pos (div_pos hy0 hz0)] at this
          exact this
        rw [hyz, hl, one_smul]
  choose B c ρ hB hch hρc hρv hρi using hdata
  rw [hU]
  refine exists_isBandChart_iUnion (fun i j hij => H.disjoint
      (finSumFinEquiv.symm.injective.ne hij))
    (fun j => B _) (fun j => (hB _).1) (fun j => (hB _).2.1) (fun j => c _)
    (fun j => (hB _).2.2.1) (fun j => (hB _).2.2.2) (fun j => hch _) (fun j => ρ _)
    (fun j => hρc _) (fun j => hρv _) fun j => hρi _

/-- A family of bands meets the curves bounding `P` in finitely many points, corners of its
squares. -/
theorem IsBandFamily.finite_inter_curves {k l : ℕ} {a : Fin k → C(Circle × I, X)}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q) (hsub : P ⊆ TopManifold.boundary 3 X) :
    (bandUnion a q ∩ (P ∩ parabolic P)).Finite := by
  have hcor : ({p : I × I | (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)}).Finite :=
    ((Set.toFinite ({0, 1} : Set I)).prod (Set.toFinite ({0, 1} : Set I))).subset fun p hp => by
      simpa using hp
  refine (finite_iUnion fun j => hcor.image (q j)).subset ?_
  rintro x ⟨hx | hx, hP, hpar⟩ <;> obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  · obtain ⟨-, ⟨c, hc, hr, hends, -⟩, hmem⟩ := H.annulus i
    exfalso
    obtain ⟨p', hp'⟩ := hr.ge (mem_range_self p)
    change c (p', 0) = a i p at hp'
    set c' : ↥roundPiece × ℝ → X := fun w => c (roundPieceHomeomorph.symm w.1, w.2) with hc'
    have hfr : (roundPieceHomeomorph p' : ℂ) ∈ frontier roundPiece :=
      mem_frontier_of_mem_boundary (c := c') (v := 0)
        (hc.comp (roundPieceHomeomorph.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
        (by simpa [hc', hp'] using hsub hP)
    obtain ⟨z, s⟩ := p'
    have hs : s = 0 ∨ s = 1 := by
      have hn : ‖(roundPieceHomeomorph (z, s) : ℂ)‖ = 1 + (s : ℝ) := by
        show ‖((1 + (s : ℝ) : ℝ) : ℂ) * (z : ℂ)‖ = _
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [s.2.1] : (0 : ℝ) ≤ 1 + s)]
      rcases frontier_roundPiece hfr with h | h <;> rw [hn] at h
      · exact .inl (Subtype.ext (by simpa using h))
      · exact .inr (Subtype.ext (by show (s : ℝ) = 1; linarith))
    rw [← hp'] at hpar
    rcases hs with rfl | rfl
    exacts [(hends z).1.2 hpar, (hends z).2.2 hpar]
  · exact mem_iUnion.2 ⟨i, p, ⟨H.corner i p hP hpar, ((H.square i).2.2 p).1 hP⟩, rfl⟩

end SkeinStructure.Guts

end
