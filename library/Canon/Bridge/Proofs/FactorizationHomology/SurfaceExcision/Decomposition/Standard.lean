/-
Surfaces of finite type without boundary are built by collar-gluings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Annulus
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Slit
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardSurface
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Surfaces of finite type without boundary

The standard surface of genus `g` is the double of a disc with `g` holes. A collar of the
boundary circles of this disc, read on both sheets, cuts the surface into two open discs with
holes and a disjoint union of `g + 1` annuli. When the punctures are moved to the upper sheet,
off the collar and onto the axis of the centres of the holes, the two pieces are discs with
round holes and punctures on a diameter.

## Main results

* `FactorizationHomology.IsCollarBuilt.of_isOfType`: a surface of type `(g, 0, p)` is built by
  collar-gluings.
-/

universe u v

open Set TopologicalSpace Metric Surface Surface.StandardModel

noncomputable section

namespace FactorizationHomology

/-- A product of a finite discrete space with the circle is a curve without end points. -/
theorem isManifoldWithCorners_one_discrete_prod_circle (ι : Type*) [TopologicalSpace ι]
    [DiscreteTopology ι] [Finite ι] : IsManifoldWithCorners 1 (ι × Circle) := by
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  have he : Topology.IsOpenEmbedding fun θ : Circle => (p.1, θ) :=
    ⟨isEmbedding_prodMkRight p.1, by
      have : range (fun θ : Circle => (p.1, θ)) = Prod.fst ⁻¹' {p.1} := by
        ext x
        exact ⟨fun ⟨θ, h⟩ => h ▸ rfl, fun h => ⟨x.2, Prod.ext (Eq.symm h) rfl⟩⟩
      rw [this]
      exact (isOpen_discrete _).preimage continuous_fst⟩
  have : Nonempty Circle := ⟨1⟩
  refine ⟨0, 1, (he.toOpenPartialHomeomorph _).symm.trans
    ((chartAt (EuclideanSpace ℝ (Fin 1)) p.2).trans
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.uniqueProd (Fin 0 → NNReal) (Fin 1 → ℝ)).symm).toOpenPartialHomeomorph),
    rfl, ?_⟩
  have : (he.toOpenPartialHomeomorph _).symm p = p.2 :=
    he.toOpenPartialHomeomorph_left_inv _
  simp [this]

/-- The direction of a non-zero complex number. -/
def circleDir (z : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨z.1 / ‖z.1‖, mem_sphere_zero_iff_norm.2 (by simp [z.2])⟩

theorem continuous_circleDir : Continuous circleDir :=
  Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun z => by simp [z.2]) _

theorem norm_mul_circleDir (z : {z : ℂ // z ≠ 0}) : (‖z.1‖ : ℂ) * circleDir z = z.1 :=
  mul_div_cancel₀ _ (by simp [z.2])

theorem circleDir_mul {ρ : ℝ} (hρ : 0 < ρ) (θ : Circle) (h : (ρ : ℂ) * θ ≠ 0) :
    circleDir ⟨_, h⟩ = θ := by
  refine Subtype.ext ?_
  change (ρ : ℂ) * θ / ‖(ρ : ℂ) * θ‖ = θ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, Circle.norm_coe, mul_one,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]

/-- A subset read as a subset of a larger one. -/
def nestHomeomorph {E : Type*} [TopologicalSpace E] {A B : Set E} {P : B → Prop}
    (h : ∀ q, q ∈ A ↔ ∃ hq : q ∈ B, P ⟨q, hq⟩) : A ≃ₜ {x : B // P x} where
  toFun q := ⟨⟨q.1, ((h _).1 q.2).1⟩, ((h _).1 q.2).2⟩
  invFun x := ⟨x.1.1, (h _).2 ⟨x.1.2, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

namespace IsCollarBuilt

variable {s : Bool}

/-- The open cylinder is built by collar-gluings. -/
theorem circle_real : IsCollarBuilt.{u} s (Circle × ℝ) :=
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
  (circle_prod (isManifoldWithCorners_one_of_isOpen isOpen_univ)).congr
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.Set.univ ℝ))

/-- A finite disjoint union of open cylinders is built by collar-gluings. -/
theorem discrete_prod_circle_real (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] :
    IsCollarBuilt.{u} s ((ι × Circle) × ℝ) :=
  of_partition (fun a : ι => {y | y.1.1 = a})
    (fun a => (isOpen_discrete {a}).preimage (continuous_fst.comp continuous_fst))
    (fun a b hab => Set.disjoint_left.2 fun y h h' => hab (h.symm.trans h'))
    (eq_univ_of_forall fun y => mem_iUnion.2 ⟨y.1.1, rfl⟩) fun a => circle_real.congr
      { toFun := fun q => ⟨((a, q.1), q.2), rfl⟩
        invFun := fun y => (y.1.1.2, y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun y => Subtype.ext (Prod.ext (Prod.ext y.2.symm rfl) rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end IsCollarBuilt

namespace StandardCollar

variable {g : ℕ}

/-- The centre of a boundary circle of the holed disc: `none` is the outer circle. -/
def centre (g : ℕ) : Option (Fin g) → ℂ
  | none => 0
  | some k => (standardCentre g k : ℂ)

/-- The radius of a boundary circle of the holed disc. -/
def radius (g : ℕ) : Option (Fin g) → ℝ
  | none => 1
  | some _ => standardRadius g

/-- The side of a boundary circle on which the holed disc lies. -/
def side : Option (Fin g) → ℝ
  | none => -1
  | some _ => 1

/-- The signed distance from a boundary circle, non-negative on the holed disc. -/
def bd (g : ℕ) (a : Option (Fin g)) (w : ℂ) : ℝ :=
  side a * (‖w - centre g a‖ - radius g a)

/-- The distance to the boundary of the holed disc. -/
def depth (g : ℕ) (w : ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a => bd g a w

/-- A length up to which the boundary circles are separated. -/
def margin (g : ℕ) : ℝ := 1 / (3 * ((g : ℝ) + 1))

theorem margin_pos (g : ℕ) : 0 < margin g := by unfold margin; positivity

theorem margin_le_radius (a : Option (Fin g)) : margin g ≤ radius g a := by
  cases a with
  | none =>
    change 1 / (3 * ((g : ℝ) + 1)) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) g]
  | some k =>
    have := cast_pos_of_fin k
    change 1 / (3 * ((g : ℝ) + 1)) ≤ 1 / (3 * (g : ℝ))
    gcongr
    linarith

theorem margin_le_bd_add {a b : Option (Fin g)} (hab : a ≠ b) (w : ℂ) :
    margin g ≤ bd g a w + bd g b w := by
  have hk : ∀ k : Fin g, margin g ≤ bd g none w + bd g (some k) w := fun k => by
    have hg := cast_pos_of_fin k
    have hi : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    have h1 : (2 * (k : ℝ) + 2) / g ≤ 2 := by rw [div_le_iff₀ hg]; linarith
    have h2 : 0 ≤ 2 * (k : ℝ) / g := by positivity
    have hc : |standardCentre g k| + 3 * standardRadius g ≤ 1 := by
      rw [show 3 * standardRadius g = 1 / g by unfold standardRadius; field_simp]
      unfold standardCentre
      rw [← le_sub_iff_add_le, abs_le, add_div] at *
      constructor <;> linarith [show 1 / (g : ℝ) * 2 = 2 / g by ring]
    have ht := norm_le_norm_add_norm_sub' w (centre g (some k))
    have hm : margin g ≤ standardRadius g := margin_le_radius (some k)
    simp only [bd, centre, radius, side, sub_zero, Complex.norm_real, Real.norm_eq_abs] at ht ⊢
    linarith [margin_pos g]
  match a, b with
  | none, none => exact absurd rfl hab
  | none, some k => exact hk k
  | some k, none => rw [add_comm]; exact hk k
  | some k, some l =>
    have h : 3 * standardRadius g < |standardCentre g k - standardCentre g l| :=
      three_radius_lt_abs_centre_sub fun h => hab (congrArg some h)
    have ht := norm_sub_le_norm_sub_add_norm_sub (centre g (some k)) w (centre g (some l))
    rw [norm_sub_rev (centre g (some k)) w] at ht
    have hm : margin g ≤ standardRadius g := margin_le_radius (some k)
    simp only [bd, centre, radius, side, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at ht ⊢
    linarith

theorem norm_sub_centre (a : Option (Fin g)) (w : ℂ) :
    ‖w - centre g a‖ = radius g a + side a * bd g a w := by
  cases a <;> simp [bd, side]

theorem radius_add_side_mul_pos {a : Option (Fin g)} {t : ℝ} (h : |t| < radius g a) :
    0 < radius g a + side a * t := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  cases a <;> simp only [side] <;> linarith

theorem profile_eq_prod (w : ℂ) :
    profile g w.re w.im =
      ∏ a, bd g a w * (‖w - centre g a‖ + radius g a) := by
  have hd : 1 - w.re ^ 2 - w.im ^ 2 = (1 - ‖w‖) * (‖w‖ + 1) := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hh : ∀ k : Fin g, hole g k w.re w.im = (‖w - (standardCentre g k : ℂ)‖ - standardRadius g) *
      (‖w - (standardCentre g k : ℂ)‖ + standardRadius g) := fun k => by
    have h := Complex.sq_norm (w - (standardCentre g k : ℂ))
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at h
    change (w.re - standardCentre g k) ^ 2 + w.im ^ 2 - standardRadius g ^ 2 = _
    linear_combination -h
  rw [profile_eq, hd, Fintype.prod_option]
  simp only [hh, bd, centre, radius, side, sub_zero, one_mul, neg_one_mul, neg_sub]

theorem norm_add_radius_pos (a : Option (Fin g)) (w : ℂ) :
    0 < ‖w - centre g a‖ + radius g a := by
  linarith [norm_nonneg (w - centre g a), margin_pos g, margin_le_radius a]

theorem profile_nonneg_iff_bd {w : ℂ} :
    0 ≤ profile g w.re w.im ↔ ∀ a, 0 ≤ bd g a w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hd, hh⟩ := profile_nonneg_iff.1 h
    have hn := Complex.sq_norm w
    rw [Complex.normSq_apply] at hn
    rintro (_ | k)
    · simp only [bd, side, centre, radius, sub_zero]
      nlinarith [norm_nonneg w]
    · have hk : 0 ≤ (w.re - standardCentre g k) ^ 2 + w.im ^ 2 - standardRadius g ^ 2 := hh k
      have hn := Complex.sq_norm (w - (standardCentre g k : ℂ))
      rw [Complex.normSq_apply] at hn
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] at hn
      simp only [bd, side, centre, radius, one_mul]
      nlinarith [norm_nonneg (w - (standardCentre g k : ℂ)), standardRadius_pos k]
  · rw [profile_eq_prod]
    exact Finset.prod_nonneg fun a _ => mul_nonneg (h a) (norm_add_radius_pos a w).le

theorem profile_pos_iff_bd {w : ℂ} : 0 < profile g w.re w.im ↔ ∀ a, 0 < bd g a w := by
  refine ⟨fun h a => (profile_nonneg_iff_bd.1 h.le a).lt_of_ne fun h0 => h.ne' ?_, fun h => ?_⟩
  · rw [profile_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [← h0, zero_mul])
  · rw [profile_eq_prod]
    exact Finset.prod_pos fun a _ => mul_pos (h a) (norm_add_radius_pos a w)

theorem profile_pos_iff_depth {w : ℂ} : 0 < profile g w.re w.im ↔ 0 < depth g w := by
  rw [profile_pos_iff_bd, depth, Finset.lt_inf'_iff]
  exact ⟨fun h a _ => h a, fun h a => h a (Finset.mem_univ a)⟩

theorem depth_nonneg {w : ℂ} (h : 0 ≤ profile g w.re w.im) : 0 ≤ depth g w :=
  Finset.le_inf' _ _ fun a _ => profile_nonneg_iff_bd.1 h a

theorem depth_eq {δ : ℝ} (hδ : 2 * δ ≤ margin g) {a : Option (Fin g)} {w : ℂ}
    (h : bd g a w < δ) : depth g w = bd g a w := by
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ a)) (Finset.le_inf' _ _ fun b _ => ?_)
  rcases eq_or_ne b a with rfl | hba
  · exact le_rfl
  · linarith [margin_le_bd_add hba w]

theorem eq_of_bd_lt {δ : ℝ} (hδ : 2 * δ ≤ margin g) {a b : Option (Fin g)} {w : ℂ}
    (ha : bd g a w < δ) (hb : bd g b w < δ) : a = b := by
  by_contra h
  linarith [margin_le_bd_add h w]

theorem exists_bd_lt {δ : ℝ} {w : ℂ} (h : depth g w < δ) : ∃ a, bd g a w < δ := by
  obtain ⟨a, -, ha⟩ := (Finset.inf'_lt_iff _).1 h
  exact ⟨a, ha⟩

theorem continuous_bd (a : Option (Fin g)) : Continuous (bd g a) := by
  unfold bd
  fun_prop

theorem continuous_depth : Continuous (depth g) :=
  Continuous.finset_inf'_apply _ fun a _ => continuous_bd a

/-- The point of the holed disc below a point of space. -/
def base (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨q 0, q 1⟩

theorem continuous_base : Continuous base :=
  Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

@[simp]
theorem base_sheet (σ : ℝ) (w : ℂ) : base (sheet g σ w) = w := by
  refine Complex.ext ?_ ?_ <;> simp [base, sheet]

theorem sheet_two (σ : ℝ) (w : ℂ) : sheet g σ w 2 = σ * √(profile g w.re w.im) := by
  simp [sheet]

theorem sq_two {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    q 2 ^ 2 = profile g (base q).re (base q).im := hq

theorem profile_base_nonneg {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    0 ≤ profile g (base q).re (base q).im := sq_two hq ▸ sq_nonneg _

theorem profile_base_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) (hz : q 2 ≠ 0) :
    0 < profile g (base q).re (base q).im := by
  rw [← sq_two hq]
  positivity

theorem sheet_base {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hz : 0 ≤ σ * q 2) : sheet g σ (base q) = q := by
  ext i
  fin_cases i
  · simp [sheet, base]
  · simp [sheet, base]
  · change sheet g σ (base q) 2 = q 2
    rw [sheet_two, ← sq_two hq, ← one_mul (q 2 ^ 2), ← hσ, ← mul_pow, Real.sqrt_sq hz,
      ← mul_assoc, ← sq, hσ, one_mul]

/-- The abscissa of a puncture on the upper sheet. -/
def puncture (g j : ℕ) : ℝ := 1 - margin g / ((j : ℝ) + 2)

theorem margin_le_bd_puncture (j : ℕ) :
    bd g none (puncture g j) = margin g / ((j : ℝ) + 2) ∧
      ∀ k : Fin g, margin g / 2 ≤ bd g (some k) (puncture g j) := by
  have h1 : margin g ≤ 1 := margin_le_radius (g := g) none
  have h2 : margin g / ((j : ℝ) + 2) ≤ margin g / 2 :=
    div_le_div_of_nonneg_left (margin_pos g).le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h3 : bd g none (puncture g j) = margin g / ((j : ℝ) + 2) := by
    simp only [bd, side, centre, radius, puncture, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    ring
  refine ⟨h3, fun k => ?_⟩
  have := margin_le_bd_add (g := g) (a := none) (b := some k) (by simp) (puncture g j)
  linarith

theorem profile_puncture_pos (j : ℕ) :
    0 < profile g (puncture g j : ℂ).re (puncture g j : ℂ).im := by
  obtain ⟨h1, h2⟩ := margin_le_bd_puncture (g := g) j
  refine profile_pos_iff_bd.2 ?_
  rintro (_ | k)
  · rw [h1]
    exact div_pos (margin_pos g) (by positivity)
  · linarith [h2 k, margin_pos g]

theorem puncture_injective (g : ℕ) : Function.Injective (puncture g) := fun i j h => by
  have := (margin_pos g).ne'
  unfold puncture at h
  field_simp at h
  have h' : margin g * ((i : ℝ) - j) = 0 := by linear_combination h
  exact Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left this))

theorem mem_holedSet_iff {x y : ℝ} :
    (x, y) ∈ IsCollarBuilt.holedSet (standardCentre g) (fun _ => standardRadius g) ↔
      0 < profile g x y := by
  constructor
  · rintro ⟨hd, hh⟩
    rw [profile_eq]
    exact mul_pos (by linarith) (Finset.prod_pos fun i _ => sub_pos.2 (hh i))
  · intro h
    obtain ⟨hd, hh⟩ := profile_nonneg_iff.1 h.le
    have h0 := fun hne => h.ne' (profile_eq_zero_iff.2 hne)
    exact ⟨by linarith [hd.lt_of_ne fun e => h0 (Or.inl e.symm)],
      fun i => sub_pos.1 ((hh i).lt_of_ne fun e => h0 (Or.inr ⟨i, e.symm⟩))⟩

/-- The part of a sheet of the standard surface in a set whose shadow is a holed disc. -/
theorem isCollarBuilt_halfSheet {s : Bool} {ι : Type*} [Fintype ι] {c r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, |c i| + r i < 1)
    (hd : Pairwise fun i j => r i + r j < |c i - c j|) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (Q : Set (EuclideanSpace ℝ (Fin 3)))
    (hQ : ∀ w : ℂ, (w.re, w.im) ∈ IsCollarBuilt.holedSet c r ↔
      0 < profile g w.re w.im ∧ sheet g σ w ∈ Q) :
    IsCollarBuilt.{u} s {q | q ∈ carrier g ∧ q ∈ Q ∧ 0 < σ * q 2} := by
  have hto : ∀ p : IsCollarBuilt.holedSet c r, sheet g σ ⟨p.1.1, p.1.2⟩ ∈
      {q | q ∈ carrier g ∧ q ∈ Q ∧ 0 < σ * q 2} := fun p => by
    obtain ⟨hp, hpQ⟩ := (hQ ⟨p.1.1, p.1.2⟩).1 p.2
    refine ⟨sheet_mem_carrier hσ hp.le, hpQ, ?_⟩
    rw [sheet_two, ← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.2 hp
  have hinv : ∀ q : {q | q ∈ carrier g ∧ q ∈ Q ∧ 0 < σ * q 2},
      ((base q.1).re, (base q.1).im) ∈ IsCollarBuilt.holedSet c r := fun q => by
    obtain ⟨hq, hqQ, hz⟩ := q.2
    refine (hQ _).2 ⟨profile_base_pos hq fun h => ?_, by rwa [sheet_base hq hσ hz.le]⟩
    simp [h] at hz
  refine (IsCollarBuilt.holedDisc c r hr hc hd).congr
    { toFun := fun p => ⟨_, hto p⟩
      invFun := fun q => ⟨_, hinv q⟩
      left_inv := fun p => by simp
      right_inv := fun q => Subtype.ext (sheet_base q.2.1 hσ q.2.2.2.le)
      continuous_toFun := Continuous.subtype_mk ((continuous_sheet g σ).comp
        (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        ((Complex.continuous_re.comp (continuous_base.comp continuous_subtype_val)).prodMk
          (Complex.continuous_im.comp (continuous_base.comp continuous_subtype_val))) _ }

/-- The standard surface without punctures on the upper sheet over the axis. -/
def punctured (g p : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ carrier g ∧ ∀ j : Fin p, q ≠ sheet g 1 (puncture g j)}

theorem two_standardRadius_lt {i j : Fin g} (hij : i ≠ j) :
    standardRadius g + standardRadius g < |standardCentre g i - standardCentre g j| := by
  have h : 3 * standardRadius g < |standardCentre g i - standardCentre g j| :=
    three_radius_lt_abs_centre_sub hij
  linarith [standardRadius_pos i]

/-- The lower sheet is built by collar-gluings, being a disc with round holes. -/
theorem isCollarBuilt_lower (s : Bool) (g p : ℕ) :
    IsCollarBuilt.{u} s {x : punctured g p // x.1 2 < 0} := by
  refine (isCollarBuilt_halfSheet (g := g) (σ := -1) (c := standardCentre g)
    (r := fun _ => standardRadius g) (fun k => (standardRadius_pos k).le)
    abs_standardCentre_add_standardRadius_lt (fun i j => two_standardRadius_lt) (by norm_num) univ
    fun w => by simp [mem_holedSet_iff]).congr (nestHomeomorph fun q =>
      ⟨fun ⟨hq, _, hz⟩ => ⟨⟨hq, fun j h => ?_⟩, show q 2 < 0 by linarith⟩,
        fun ⟨hq, hz⟩ => ⟨hq.1, mem_univ _, show 0 < -1 * q 2 by linarith⟩⟩)
  rw [h, sheet_two] at hz
  linarith [Real.sqrt_nonneg (profile g (puncture g j : ℂ).re (puncture g j : ℂ).im)]

/-- The upper sheet is built by collar-gluings, being a disc with round holes and punctures. -/
theorem isCollarBuilt_upper (s : Bool) (g p : ℕ) :
    IsCollarBuilt.{u} s {x : punctured g p // 0 < x.1 2} := by
  refine (isCollarBuilt_halfSheet (g := g) (σ := 1)
    (c := Sum.elim (standardCentre g) fun j : Fin p => puncture g j)
    (r := Sum.elim (fun _ => standardRadius g) fun _ => 0) ?_ ?_ ?_ (by norm_num)
    {q | ∀ j : Fin p, q ≠ sheet g 1 (puncture g j)} fun w => ?_).congr
    (nestHomeomorph fun q => ⟨fun ⟨hq, hqQ, hz⟩ => ⟨⟨hq, hqQ⟩, show 0 < q 2 by linarith⟩,
      fun ⟨hq, hz⟩ => ⟨hq.1, hq.2, show 0 < 1 * q 2 by linarith⟩⟩)
  · rintro (k | j)
    exacts [(standardRadius_pos k).le, le_rfl]
  · rintro (k | j)
    · exact abs_standardCentre_add_standardRadius_lt k
    · obtain ⟨h1, -⟩ := margin_le_bd_puncture (g := g) j
      have h2 : 0 < margin g / ((j : ℝ) + 2) := div_pos (margin_pos g) (by positivity)
      simp only [bd, side, centre, radius, sub_zero, Complex.norm_real, Real.norm_eq_abs] at h1
      simp only [Sum.elim_inr, add_zero]
      linarith
  · have hkj : ∀ (k : Fin g) (j : Fin p),
        standardRadius g < |puncture g j - standardCentre g k| := fun k j => by
      have h := (margin_le_bd_puncture (g := g) j).2 k
      simp only [bd, side, centre, radius, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h
      linarith [margin_pos g]
    rintro (k | j) (k' | j') hne
    · exact two_standardRadius_lt fun h => hne (congrArg _ h)
    · simpa [abs_sub_comm] using hkj k j'
    · simpa using hkj k' j
    · simpa [sub_eq_zero] using fun h => hne (congrArg _ (Fin.ext (puncture_injective g h)))
  · constructor
    · rintro ⟨hd, hh⟩
      refine ⟨mem_holedSet_iff.1 ⟨hd, fun k => hh (Sum.inl k)⟩, fun j h => ?_⟩
      have h' : w = (puncture g j : ℂ) := by simpa using congrArg base h
      simpa [h'] using hh (Sum.inr j)
    · rintro ⟨hP, hQ⟩
      obtain ⟨hd, hh⟩ := mem_holedSet_iff.2 hP
      refine ⟨hd, Sum.rec hh fun j => ?_⟩
      by_contra hcon
      simp only [Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        not_lt] at hcon
      refine hQ j (congrArg _ (Complex.ext ?_ ?_)) <;> simp only [Complex.ofReal_re,
        Complex.ofReal_im] <;> nlinarith [sq_nonneg (w.re - puncture g j), sq_nonneg w.im]

/-- The signed distance of a point of the surface from the equator `q 2 = 0`. -/
def height (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 ≤ q 2 then depth g (base q) else -depth g (base q)

theorem depth_base_pos_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    0 < depth g (base q) ↔ q 2 ≠ 0 := by
  rw [← profile_pos_iff_depth, ← sq_two hq, sq_pos_iff]

theorem abs_height {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    |height g q| = depth g (base q) := by
  have := depth_nonneg (profile_base_nonneg hq)
  unfold height
  split_ifs <;> simp [abs_of_nonneg this]

theorem height_neg_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    height g q < 0 ↔ q 2 < 0 := by
  have hd := depth_nonneg (profile_base_nonneg hq)
  unfold height
  split_ifs with h
  · exact iff_of_false (not_lt.2 hd) (not_lt.2 h)
  · exact iff_of_true (neg_lt_zero.2 ((depth_base_pos_iff hq).2 (ne_of_lt (not_le.1 h))))
      (not_le.1 h)

theorem height_pos_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    0 < height g q ↔ 0 < q 2 := by
  have hd := depth_nonneg (profile_base_nonneg hq)
  unfold height
  split_ifs with h
  · rw [depth_base_pos_iff hq, h.lt_iff_ne']
  · exact iff_of_false (by linarith) fun h' => h h'.le

theorem continuousOn_height (g : ℕ) : ContinuousOn (height g) (carrier g) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hd : Continuous fun x : carrier g => depth g (base x.1) :=
    continuous_depth.comp (continuous_base.comp continuous_subtype_val)
  have h2 : Continuous fun x : carrier g => x.1 2 :=
    (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2).comp continuous_subtype_val
  refine continuous_if_le continuous_const h2 hd.continuousOn hd.neg.continuousOn fun x hx => ?_
  have : ¬ 0 < depth g (base x.1) := fun h => (depth_base_pos_iff x.2).1 h hx.symm
  linarith [depth_nonneg (profile_base_nonneg x.2), not_lt.1 this]

theorem height_sheet {σ : ℝ} {v : ℝ} {w : ℂ} (hw : depth g w = |v|)
    (hσ : σ = if 0 ≤ v then 1 else -1) : height g (sheet g σ w) = v := by
  unfold height
  rw [base_sheet, hw, sheet_two]
  by_cases h : 0 ≤ v
  · rw [hσ, if_pos h, one_mul, if_pos (Real.sqrt_nonneg _), abs_of_nonneg h]
  · have hp : 0 < √(profile g w.re w.im) := Real.sqrt_pos.2 (profile_pos_iff_depth.2 (by
      rw [hw]
      exact abs_pos.2 (ne_of_lt (not_le.1 h))))
    rw [hσ, if_neg h, if_neg (by linarith), abs_of_neg (not_le.1 h), neg_neg]

/-- The standard surface without punctures on the upper sheet is built by collar-gluings. -/
theorem isCollarBuilt_punctured (s : Bool) (g p : ℕ) :
    IsCollarBuilt.{u} s (punctured g p) := by
  set δ := margin g / (2 * ((p : ℝ) + 2)) with hδdef
  have hδ : 0 < δ := div_pos (margin_pos g) (by positivity)
  have hδ2 : 2 * δ ≤ margin g := by
    rw [hδdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [margin_pos g, Nat.cast_nonneg (α := ℝ) p]
  have hδr : ∀ a, δ < radius g a := fun a => by linarith [margin_le_radius a]
  have hfar : ∀ (j : Fin p) a, δ ≤ bd g a (puncture g j) := by
    intro j a
    obtain ⟨h1, h2⟩ := margin_le_bd_puncture (g := g) j
    cases a with
    | none =>
      rw [h1]
      have : (j : ℝ) + 1 ≤ p := by exact_mod_cast j.2
      exact div_le_div_of_nonneg_left (margin_pos g).le (by positivity) (by linarith)
    | some k => linarith [h2 k]
  let w : punctured g p → ℂ := fun x => base x.1
  have hw : Continuous w := continuous_base.comp continuous_subtype_val
  let u : punctured g p → ℝ := fun x => height g x.1
  have hu : Continuous u :=
    (continuousOn_height g).comp_continuous continuous_subtype_val fun x => x.2.1
  have habs : ∀ x, |u x| = depth g (w x) := fun x => abs_height x.2.1
  let f : C(punctured g p, ℝ) :=
    ⟨fun x => max (-1) (min 1 (u x / δ)), continuous_const.max (continuous_const.min
      (hu.div_const δ))⟩
  have hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf0 : ∀ x, (f x < 0 ↔ u x < 0) ∧ (0 < f x ↔ 0 < u x) := fun x => by
    constructor
    · simp [f, div_neg_iff, hδ, hδ.not_gt]
    · simp [f, hδ]
  have hIoo : ∀ x, f x ∈ Ioo (-1 : ℝ) 1 → depth g (w x) < δ ∧ f x = u x / δ := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    change -1 < max (-1) (min 1 (u x / δ)) at h1
    change max (-1) (min 1 (u x / δ)) < 1 at h2
    have h3 : u x / δ ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · by_contra h
        rw [max_eq_left ((min_le_right _ _).trans (not_lt.1 h))] at h1
        exact lt_irrefl _ h1
      · by_contra h
        rw [min_eq_left (not_lt.1 h), max_eq_right (by norm_num)] at h2
        exact lt_irrefl _ h2
    refine ⟨?_, ?_⟩
    · rw [← habs, abs_lt]
      exact ⟨by have := (lt_div_iff₀ hδ).1 h3.1; linarith,
        by have := (div_lt_iff₀ hδ).1 h3.2; linarith⟩
    · change max (-1) (min 1 (u x / δ)) = _
      rw [min_eq_right h3.2.le, max_eq_right h3.1.le]
  let : TopologicalSpace (Option (Fin g)) := ⊥
  have : DiscreteTopology (Option (Fin g)) := ⟨rfl⟩
  -- the index, the direction and the height of a point of the collar
  choose idx hidx using fun x : {x : punctured g p // f x ∈ Ioo (-1 : ℝ) 1} =>
    exists_bd_lt (hIoo x.1 x.2).1
  have hidxc : Continuous idx := IsLocallyConstant.continuous <|
    IsLocallyConstant.iff_isOpen_fiber.2 fun a => by
      have : idx ⁻¹' {a} = {x | bd g a (w x.1) < δ} := by
        ext x
        exact ⟨fun h => h ▸ hidx x, fun h => eq_of_bd_lt hδ2 (hidx x) h⟩
      rw [this]
      exact isOpen_lt ((continuous_bd a).comp (hw.comp continuous_subtype_val)) continuous_const
  have hcen : Continuous (centre g) := continuous_of_discreteTopology
  have hrad : ∀ x : {x : punctured g p // f x ∈ Ioo (-1 : ℝ) 1},
      w x.1 - centre g (idx x) ≠ 0 := fun x => norm_pos_iff.1 <| by
    rw [norm_sub_centre]
    refine radius_add_side_mul_pos ?_
    rw [abs_of_nonneg (profile_nonneg_iff_bd.1 (profile_base_nonneg x.1.2.1) (idx x))]
    exact (hidx x).trans (hδr _)
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let v : ℝ → ℝ := fun t => δ * (ψ t : ℝ)
  have hv : ∀ t, |v t| < δ := fun t => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 (ψ t).2)
  let ρ : (Option (Fin g) × Circle) × ℝ → ℝ := fun y => radius g y.1.1 + side y.1.1 * |v y.2|
  let W : (Option (Fin g) × Circle) × ℝ → ℂ := fun y => centre g y.1.1 + (ρ y : ℂ) * y.1.2
  have hρ : ∀ y, 0 < ρ y := fun y =>
    radius_add_side_mul_pos (by rw [abs_abs]; exact (hv _).trans (hδr _))
  have hbdW : ∀ y, bd g y.1.1 (W y) = |v y.2| := fun y => by
    simp only [bd, W, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hρ y), Circle.norm_coe, mul_one, ρ]
    cases y.1.1 <;> simp [side]
  have hWnn : ∀ y, 0 ≤ profile g (W y).re (W y).im := fun y => by
    refine profile_nonneg_iff_bd.2 fun b => ?_
    rcases eq_or_ne b y.1.1 with rfl | hb
    · rw [hbdW]
      exact abs_nonneg _
    · linarith [margin_le_bd_add hb (W y), hbdW y, hv y.2]
  have hdW : ∀ y, depth g (W y) = |v y.2| := fun y => by
    rw [depth_eq hδ2 (a := y.1.1) (by rw [hbdW]; exact hv _), hbdW]
  let lift : (Option (Fin g) × Circle) × ℝ → EuclideanSpace ℝ (Fin 3) := fun y =>
    if 0 ≤ v y.2 then sheet g 1 (W y) else sheet g (-1) (W y)
  have hlift' : ∀ y, lift y = sheet g (if 0 ≤ v y.2 then 1 else -1) (W y) := fun y =>
    (apply_ite (sheet g · (W y)) _ _ _).symm
  have hbase : ∀ y, base (lift y) = W y := fun y => by rw [hlift', base_sheet]
  have hlift : ∀ y, lift y ∈ punctured g p := fun y => by
    refine ⟨?_, fun j h => ?_⟩
    · rw [hlift']
      exact sheet_mem_carrier (by split_ifs <;> norm_num) (hWnn y)
    · have := hfar j y.1.1
      rw [← base_sheet (g := g) 1 (puncture g j : ℂ), ← h, hbase, hbdW] at this
      linarith [hv y.2]
  let L : (Option (Fin g) × Circle) × ℝ → punctured g p := fun y => ⟨lift y, hlift y⟩
  have huL : ∀ y, u (L y) = v y.2 := fun y => by
    change height g (lift y) = _
    rw [hlift']
    exact height_sheet (hdW y) rfl
  have hfL : ∀ y, f (L y) = ψ y.2 := fun y => by
    change max (-1) (min 1 (u (L y) / δ)) = _
    rw [huL, mul_div_cancel_left₀ _ hδ.ne', min_eq_right (ψ y.2).2.2.le,
      max_eq_right (ψ y.2).2.1.le]
  have hLmem : ∀ y, f (L y) ∈ Ioo (-1 : ℝ) 1 := fun y => hfL y ▸ (ψ y.2).2
  have hψc : Continuous fun t => (ψ t : ℝ) :=
    continuous_subtype_val.comp ψ.toHomeomorph.continuous
  have hvc : Continuous v := continuous_const.mul hψc
  have hWc : Continuous W := by
    have h1 : Continuous (radius g) := continuous_of_discreteTopology
    have h2 : Continuous (side (g := g)) := continuous_of_discreteTopology
    fun_prop
  have hLc : Continuous L := by
    refine Continuous.subtype_mk (continuous_if_le continuous_const (hvc.comp continuous_snd)
      ((continuous_sheet g 1).comp hWc).continuousOn
      ((continuous_sheet g (-1)).comp hWc).continuousOn fun y hy => ?_) hlift
    have h0 : profile g (W y).re (W y).im = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (hWnn y)
      have := profile_pos_iff_depth.1 h
      rw [hdW, show v y.2 = 0 from hy.symm, abs_zero] at this
      exact lt_irrefl _ this
    simp [sheet, h0]
  let e : {x : punctured g p // f x ∈ Ioo (-1 : ℝ) 1} ≃ₜ (Option (Fin g) × Circle) × ℝ :=
    { toFun := fun x => ((idx x, circleDir ⟨_, hrad x⟩), ψ.symm ⟨f x.1, x.2⟩)
      invFun := fun y => ⟨L y, hLmem y⟩
      left_inv := fun x => by
        have hd : depth g (w x.1) = bd g (idx x) (w x.1) := depth_eq hδ2 (hidx x)
        have hvx : v (ψ.symm ⟨f x.1, x.2⟩) = u x.1 := by
          simp only [v, ψ.apply_symm_apply, (hIoo x.1 x.2).2]
          field_simp
        have hWx : W ((idx x, circleDir ⟨_, hrad x⟩), ψ.symm ⟨f x.1, x.2⟩) = w x.1 := by
          simp only [W, ρ, hvx, habs, hd, ← norm_sub_centre, norm_mul_circleDir ⟨_, hrad x⟩,
            add_sub_cancel]
        refine Subtype.ext (Subtype.ext ?_)
        change lift _ = x.1.1
        simp only [lift, hvx, hWx]
        rcases lt_or_ge (x.1.1 2) 0 with h | h
        · rw [if_neg (not_le.2 ((height_neg_iff x.1.2.1).2 h))]
          exact sheet_base x.1.2.1 (by norm_num) (by linarith)
        · rw [if_pos (not_lt.1 fun h' => absurd ((height_neg_iff x.1.2.1).1 h') (not_lt.2 h))]
          exact sheet_base x.1.2.1 (by norm_num) (by rw [one_mul]; exact h)
      right_inv := fun y => by
        have hi : idx ⟨L y, hLmem y⟩ = y.1.1 := by
          refine eq_of_bd_lt hδ2 (hidx ⟨L y, hLmem y⟩) ?_
          change bd g y.1.1 (base (lift y)) < δ
          rw [hbase, hbdW]
          exact hv _
        refine Prod.ext (Prod.ext hi ?_) ?_
        · have hne : (ρ y : ℂ) * y.1.2 ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ y).ne') (Circle.coe_ne_zero _)
          refine Eq.trans (congrArg circleDir (Subtype.ext ?_)) (circleDir_mul (hρ y) y.1.2 hne)
          change base (lift y) - centre g (idx ⟨L y, hLmem y⟩) = _
          rw [hi, hbase]
          exact add_sub_cancel_left _ _
        · rw [ψ.symm_apply_eq]
          exact Subtype.ext (hfL y)
      continuous_toFun := (hidxc.prodMk (continuous_circleDir.comp (Continuous.subtype_mk
        ((hw.comp continuous_subtype_val).sub (hcen.comp hidxc)) hrad))).prodMk
          (ψ.symm.toHomeomorph.continuous.comp (Continuous.subtype_mk
            (f.continuous.comp continuous_subtype_val) fun x => x.2))
      continuous_invFun := hLc.subtype_mk hLmem }
  refine IsCollarBuilt.of_gluing_zero f hf (isManifoldWithCorners_one_discrete_prod_circle _)
    e ψ (fun x => (congrArg Subtype.val (ψ.apply_symm_apply ⟨f x.1, x.2⟩)).symm) ?_ ?_ ?_
  · exact (isCollarBuilt_lower s g p).congr ((Homeomorph.refl _).subtype fun x =>
      ((hf0 x).1.trans (height_neg_iff x.2.1)).symm)
  · exact (isCollarBuilt_upper s g p).congr ((Homeomorph.refl _).subtype fun x =>
      ((hf0 x).2.trans (height_pos_iff x.2.1)).symm)
  · exact IsCollarBuilt.discrete_prod_circle_real (Option (Fin g))

end StandardCollar

open StandardCollar in
/-- A surface of finite type without boundary is built by collar-gluings. -/
theorem IsCollarBuilt.of_isOfType {s : Bool} {S : Type v} [TopologicalSpace S] {g p : ℕ}
    (h : Surface.IsOfType S g 0 p) : IsCollarBuilt.{u} s S := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  let x : Fin p → standard g := fun j => (P.equivFinOfCardEq hP).symm j
  let y : Fin p → standard g := fun j =>
    ⟨sheet g 1 (puncture g j), sheet_mem_carrier (by norm_num) (profile_puncture_pos j).le⟩
  have hy : Function.Injective y := fun i j hij => by
    have : (puncture g i : ℂ) = puncture g j := by
      simpa [y] using congrArg (fun q : standard g => base q.1) hij
    exact Fin.ext (puncture_injective g (Complex.ofReal_injective this))
  obtain ⟨F, hF⟩ : ∃ F : standard g ≃ₜ standard g, ∀ j, F (x j) = y j :=
    have : ConnectedSpace (carrier g) :=
      Subtype.connectedSpace (isPathConnected_carrier g).isConnected
    Surface.exists_homeomorph_map_family (M := carrier g) (fun q => exists_chart g q) (Fin p) x y
      (Subtype.val_injective.comp (P.equivFinOfCardEq hP).symm.injective) hy
  have hset : ∀ q : standard g, q ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ ↔
      (F q).1 ∈ punctured g p := by
    intro q
    simp only [mem_compl_iff, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or,
      Finset.mem_coe]
    refine ⟨fun hq => ⟨(F q).2, fun j hj => hq ?_⟩, fun hq hqP => ?_⟩
    · have : q = x j := F.injective (by rw [hF]; exact Subtype.ext hj)
      rw [this]
      exact ((P.equivFinOfCardEq hP).symm j).2
    · refine hq.2 (P.equivFinOfCardEq hP ⟨q, hqP⟩) (congrArg Subtype.val
        (show F q = y _ from ?_))
      rw [← hF]
      simp [x]
  let k : {q : standard g // (F q).1 ∈ punctured g p} ≃ₜ punctured g p :=
    { toFun := fun q => ⟨(F q.1).1, q.2⟩
      invFun := fun q => ⟨F.symm ⟨q.1, q.2.1⟩, by simp⟩
      left_inv := fun q => Subtype.ext (F.symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext
        (congrArg (fun z : standard g => z.1) (F.apply_symm_apply ⟨q.1, q.2.1⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (isCollarBuilt_punctured s g p).congr
    ((e.trans (((Homeomorph.refl _).subtype hset).trans k)).symm)

end FactorizationHomology
