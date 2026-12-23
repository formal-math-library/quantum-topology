/-
The pieces of the standard genus-one decomposition of a solid torus.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A solid torus cut along a parallel of its boundary

The solid torus `‖z‖ ≤ 2`, `v` in the circle, is the union of the solid torus `‖z‖ ≤ 1` and the
collar `1 ≤ ‖z‖`.  Two radial annuli of the collar, over a longitude and over the curve
`u ↦ (u, u⁻¹)`, cut the collar into an open ball.  The facts are stated for the image of the
solid torus under an embedding, together with a set `X` of further points.
-/

open Set Topology Metric

namespace BorderedFloer.SolidTorus

noncomputable section

/-- The solid torus of radius two. -/
abbrev Space : Type := closedBall (0 : ℂ) 2 × Circle

/-- The inner solid torus. -/
def core : Set Space :=
  {x | ‖(x.1 : ℂ)‖ ≤ 1}

/-- The collar of the boundary. -/
def collar : Set Space :=
  {x | 1 ≤ ‖(x.1 : ℂ)‖}

/-- The boundary torus. -/
def edge : Set Space :=
  {x | ‖(x.1 : ℂ)‖ = 2}

/-- A point of the solid torus from a point of the torus and a radius in `[0, 2]`. -/
def polar (r : Icc (0 : ℝ) 2) (u v : Circle) : Space :=
  (⟨(r : ℝ) * (u : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1,
      Circle.norm_coe, mul_one]
    exact r.2.2⟩, v)

/-- The norm of a point in polar coordinates is its radius. -/
theorem norm_polar (r : Icc (0 : ℝ) 2) (u v : Circle) : ‖((polar r u v).1 : ℂ)‖ = r := by
  simp [polar, Complex.norm_real, abs_of_nonneg r.2.1, Circle.norm_coe]

/-- Polar coordinates are continuous. -/
theorem continuous_polar {α : Type*} [TopologicalSpace α] {r : α → Icc (0 : ℝ) 2}
    {u v : α → Circle} (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => polar (r x) (u x) (v x) := by
  unfold polar
  fun_prop

/-- Polar coordinates with a positive radius are unique. -/
theorem polar_eq_iff {r r' : Icc (0 : ℝ) 2} (hr : 0 < (r : ℝ)) {u u' v v' : Circle} :
    polar r u v = polar r' u' v' ↔ r = r' ∧ u = u' ∧ v = v' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
  have hn : (r : ℝ) = r' := by
    have := congrArg (fun x : Space => ‖(x.1 : ℂ)‖) h
    simpa only [norm_polar] using this
  have h1 : ((r : ℝ) : ℂ) * (u : ℂ) = ((r' : ℝ) : ℂ) * (u' : ℂ) :=
    congrArg (fun x : Space => (x.1 : ℂ)) h
  rw [← hn] at h1
  exact ⟨Subtype.ext hn, Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h1),
    congrArg Prod.snd h⟩

/-- The radius `1 + r` of a point of an annulus. -/
def radius (r : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 2 :=
  ⟨1 + r, by linarith [r.2.1], by linarith [r.2.2]⟩

/-- The two radial annuli: over the longitude, and over `u ↦ (u, u⁻¹)`. -/
def annulus (s : Fin 2) (x : Circle × Icc (0 : ℝ) 1) : Space :=
  if s = 0 then polar (radius x.2) 1 x.1 else polar (radius x.2) x.1 x.1⁻¹

/-- The two annuli are embedded. -/
theorem isEmbedding_annulus (s : Fin 2) : IsEmbedding (annulus s) := by
  have hc : Continuous (annulus s) := by
    have hr : Continuous fun x : Circle × Icc (0 : ℝ) 1 => radius x.2 := by
      unfold radius
      fun_prop
    fin_cases s
    · exact continuous_polar hr continuous_const continuous_fst
    · exact continuous_polar hr continuous_fst continuous_fst.inv
  refine (hc.isClosedEmbedding fun x y h => ?_).isEmbedding
  have hp : 0 < ((radius x.2 : Icc (0 : ℝ) 2) : ℝ) := by
    simp only [radius]; linarith [x.2.2.1]
  fin_cases s
  · obtain ⟨h1, -, h3⟩ := (polar_eq_iff hp).1 h
    exact Prod.ext h3 (Subtype.ext (by simpa [radius] using congrArg Subtype.val h1))
  · obtain ⟨h1, h2, -⟩ := (polar_eq_iff hp).1 h
    exact Prod.ext h2 (Subtype.ext (by simpa [radius] using congrArg Subtype.val h1))

/-- The distance of a point of an annulus from the core circle. -/
theorem norm_annulus (s : Fin 2) (x : Circle × Icc (0 : ℝ) 1) :
    ‖((annulus s x).1 : ℂ)‖ = 1 + x.2 := by
  fin_cases s <;> exact norm_polar _ _ _

/-- The annuli meet in the segment over the common point of their curves. -/
theorem annulus_eq_iff (x y : Circle × Icc (0 : ℝ) 1) :
    annulus 0 x = annulus 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2 := by
  have hp : 0 < ((radius x.2 : Icc (0 : ℝ) 2) : ℝ) := by
    simp only [radius]; linarith [x.2.2.1]
  change polar (radius x.2) 1 x.1 = polar (radius y.2) y.1 y.1⁻¹ ↔ _
  rw [polar_eq_iff hp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa [← h2] using h3, h2.symm, Subtype.ext ?_⟩
    simpa [radius] using congrArg Subtype.val h1
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

/-- What the collar keeps off the tori and the two annuli. -/
def cell : Set Space :=
  {x | 1 < ‖(x.1 : ℂ)‖ ∧ ‖(x.1 : ℂ)‖ < 2 ∧ -(x.1 : ℂ) ∈ Complex.slitPlane ∧
    -((x.2 : ℂ) * (x.1 : ℂ)) ∈ Complex.slitPlane}

/-- The negative of a number leaves the slit plane exactly when the number is its norm. -/
theorem neg_notMem_slitPlane_iff (z : ℂ) : -z ∉ Complex.slitPlane ↔ z = ‖z‖ := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.neg_re, Complex.neg_im, Left.neg_pos_iff, ne_eq, neg_eq_zero, not_or, not_lt,
    not_not]
  constructor
  · rintro ⟨h1, h2⟩
    refine Complex.ext ?_ (by simpa using h2)
    rw [Complex.ofReal_re]
    exact ((Complex.abs_re_eq_norm.2 h2).symm.trans (abs_of_nonneg h1)).symm
  · intro h
    exact ⟨by rw [h]; simp, by rw [h]; simp⟩

/-- The cell is the collar without the tori and the annuli. -/
theorem cell_eq :
    cell = collar \ (core ∪ edge ∪ ⋃ s, range (annulus s)) := by
  ext x
  simp only [cell, collar, core, edge, mem_sdiff, mem_ofPred_eq, mem_union, mem_iUnion, not_or,
    not_exists, not_le]
  have hx : ‖(x.1 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 x.1.2
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.le, ⟨h1, h2.ne⟩, fun s ⟨⟨u, r⟩, hs⟩ => ?_⟩
    fin_cases s
    · apply absurd h3
      rw [neg_notMem_slitPlane_iff, ← hs, norm_annulus]
      simp [annulus, polar, radius]
    · apply absurd h4
      rw [neg_notMem_slitPlane_iff, norm_mul, Circle.norm_coe, one_mul, ← hs, norm_annulus]
      simp only [annulus, polar, radius, Fin.isValue, Fin.mk_one, one_ne_zero, if_false]
      rw [Circle.coe_inv]
      field_simp [Circle.coe_ne_zero u]
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    have hlt : ‖(x.1 : ℂ)‖ < 2 := lt_of_le_of_ne hx h2
    have hr : ‖(x.1 : ℂ)‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨h1, hlt, not_not.1 fun h => h3 0 ⟨(x.2, ⟨_, hr⟩), ?_⟩,
      not_not.1 fun h => h3 1 ⟨(x.2⁻¹, ⟨_, hr⟩), ?_⟩⟩
    · rw [neg_notMem_slitPlane_iff] at h
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [annulus, polar, radius]
      linear_combination -h
    · rw [neg_notMem_slitPlane_iff, norm_mul, Circle.norm_coe, one_mul] at h
      refine Prod.ext (Subtype.ext ?_) (inv_inv x.2)
      have h0 := Circle.coe_ne_zero x.2
      simp [annulus, polar, radius]
      field_simp
      linear_combination -h

/-- The open cube in `ℂ × ℝ`. -/
def cube : Set (ℂ × ℝ) :=
  {p | |p.1.re| < 1 ∧ |p.1.im| < 1 ∧ |p.2| < 1}

/-- The cube is an open ball up to homeomorphism. -/
theorem nonempty_homeomorph_cube : Nonempty (cube ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  have he : cube = (fun p : ℂ × ℝ => p.1.re) ⁻¹' Ioo (-1) 1 ∩
      ((fun p : ℂ × ℝ => p.1.im) ⁻¹' Ioo (-1) 1 ∩ (fun p : ℂ × ℝ => p.2) ⁻¹' Ioo (-1) 1) := by
    ext p
    simp [cube, abs_lt]
  have ho : IsOpen cube := by
    rw [he]
    exact (isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))
  have hc : Convex ℝ cube := by
    rw [he]
    exact ((convex_Ioo _ _).linear_preimage
      (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter (((convex_Ioo _ _).linear_preimage
      (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
      ((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))
  have hb : Bornology.IsBounded cube := by
    refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 2)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hp.1, hp.2.1]),
      by linarith [hp.2.2]⟩
  obtain ⟨h, hi, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    ⟨0, by rw [ho.interior_eq]; simp [cube]⟩ hb
  rw [ho.interior_eq] at hi
  exact ⟨(h.image cube).trans (Homeomorph.setCongr hi)⟩

/-- The point of the cell with the coordinates `p` in the cube. -/
def cellPoint (p : ℂ × ℝ) : ℝ × Circle × Circle :=
  ((3 + p.1.re) / 2, Circle.exp (Real.pi * p.1.im + Real.pi),
    Circle.exp (Real.pi * (p.2 - p.1.im)))

/-- The coordinates in the cube of a point of the cell. -/
def cellCoords (x : Space) : ℂ × ℝ :=
  (⟨2 * ‖(x.1 : ℂ)‖ - 3, Complex.arg (-(x.1 : ℂ)) / Real.pi⟩,
    Complex.arg (-((x.2 : ℂ) * (x.1 : ℂ))) / Real.pi)

open Real in
/-- The cell is an open ball. -/
theorem nonempty_homeomorph_cell : Nonempty (cell ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_cube
  have harg : ∀ {z : ℂ}, z ∈ Complex.slitPlane → |Complex.arg z / π| < 1 := fun {z} hz => by
    rw [abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨(Complex.arg_mem_Ioc z).1,
      (Complex.arg_mem_Ioc z).2.lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hz).1⟩
  have hneg : ∀ t : ℝ, -(Circle.exp (t + π) : ℂ) = Circle.exp t := fun t => by
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]
    ring
  have hargexp : ∀ {c t : ℝ}, 0 < c → |t| < 1 →
      Complex.arg ((c : ℂ) * Circle.exp (π * t)) = π * t := fun {c t} hc ht => by
    rw [Complex.arg_real_mul _ hc]
    exact Circle.arg_exp (by nlinarith [pi_pos, (abs_lt.1 ht).1])
      (by nlinarith [pi_pos, (abs_lt.1 ht).2])
  have hmem : ∀ p ∈ cube, (cellPoint p).1 ∈ Icc (0 : ℝ) 2 := fun p hp => by
    have := abs_lt.1 hp.1
    constructor <;> simp only [cellPoint] <;> linarith
  let f : cube → Space := fun p =>
    polar ⟨(cellPoint p).1, hmem p p.2⟩ (cellPoint p).2.1 (cellPoint p).2.2
  have hf1 : ∀ p : cube, -((f p).1 : ℂ) =
      ((cellPoint p).1 : ℂ) * Circle.exp (π * (p : ℂ × ℝ).1.im) := fun p => by
    simp only [f, polar, cellPoint]
    rw [← mul_neg, hneg]
  have hf2 : ∀ p : cube, -(((f p).2 : ℂ) * ((f p).1 : ℂ)) =
      ((cellPoint p).1 : ℂ) * Circle.exp (π * (p : ℂ × ℝ).2) := fun p => by
    rw [← mul_neg, hf1]
    simp only [f, polar, cellPoint, mul_left_comm _ ((_ : ℝ) : ℂ)]
    rw [← Circle.coe_mul, ← Circle.exp_add]
    ring_nf
  have hpos : ∀ p : cube, 0 < (cellPoint p).1 := fun p => by
    have := abs_lt.1 p.2.1
    simp only [cellPoint]; linarith
  have hslit : ∀ {c t : ℝ}, 0 < c → |t| < 1 →
      ((c : ℂ) * Circle.exp (π * t)) ∈ Complex.slitPlane := fun {c t} hc ht => by
    rw [Complex.mem_slitPlane_iff_arg, hargexp hc ht]
    exact ⟨fun h => by nlinarith [pi_pos, (abs_lt.1 ht).2],
      mul_ne_zero (by exact_mod_cast hc.ne') (Circle.coe_ne_zero _)⟩
  have hfcell : ∀ p : cube, f p ∈ cell := fun p => by
    obtain ⟨h1, h2, h3⟩ := p.2
    refine ⟨?_, ?_, hf1 p ▸ hslit (hpos p) h2, hf2 p ▸ hslit (hpos p) h3⟩ <;>
      simp only [f, norm_polar, cellPoint] <;> linarith [abs_lt.1 h1]
  have hg : ∀ x : cell, cellCoords x ∈ cube := fun x => by
    obtain ⟨h1, h2, h3, h4⟩ := x.2
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, harg h3, harg h4⟩ <;> simp only [cellCoords] <;> linarith
  have hleft : ∀ p : cube, cellCoords (f p) = p := fun p => by
    simp only [cellCoords, hf1, hf2, hargexp (hpos p) p.2.2.1, hargexp (hpos p) p.2.2.2]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp only [f, norm_polar, cellPoint]; ring
    · exact mul_div_cancel_left₀ _ pi_ne_zero
    · exact mul_div_cancel_left₀ _ pi_ne_zero
  have hright : ∀ x : cell, f ⟨cellCoords x, hg x⟩ = x := fun x => by
    have hz := Complex.norm_mul_exp_arg_mul_I (-(x : Space).1.1)
    have hw := Complex.norm_mul_exp_arg_mul_I (-(((x : Space).2 : ℂ) * (x : Space).1.1))
    have h1 : -((f ⟨cellCoords x, hg x⟩).1 : ℂ) = -((x : Space).1 : ℂ) := by
      rw [hf1, ← hz]
      simp only [cellCoords, cellPoint, Circle.coe_exp, norm_neg]
      rw [mul_div_cancel₀ _ pi_ne_zero]
      push_cast
      ring
    have h2 : -(((f ⟨cellCoords x, hg x⟩).2 : ℂ) * (f ⟨cellCoords x, hg x⟩).1.1) =
        -(((x : Space).2 : ℂ) * (x : Space).1.1) := by
      rw [hf2, ← hw]
      simp only [cellCoords, cellPoint, Circle.coe_exp, norm_neg, norm_mul, Circle.norm_coe]
      rw [mul_div_cancel₀ _ pi_ne_zero]
      push_cast
      ring
    have h1' := neg_inj.1 h1
    refine Prod.ext (Subtype.ext h1') (Circle.ext (mul_right_cancel₀ ?_ ((h1' ▸ neg_inj.1 h2))))
    exact norm_pos_iff.1 (lt_trans one_pos x.2.1)
  refine ⟨(Homeomorph.symm
    { toFun := fun p => (⟨f p, hfcell p⟩ : cell)
      invFun := fun x => ⟨cellCoords x, hg x⟩
      left_inv := fun p => Subtype.ext (hleft p)
      right_inv := fun x => Subtype.ext (hright x)
      continuous_toFun := Continuous.subtype_mk ?_ _
      continuous_invFun := Continuous.subtype_mk ?_ _ }).trans e⟩
  · refine continuous_polar ?_ ?_ ?_ <;> simp only [cellPoint] <;> fun_prop
  · have h : ∀ {g : cell → ℂ}, Continuous g → (∀ x, g x ∈ Complex.slitPlane) →
        Continuous fun x => Complex.arg (g x) / π := fun {g} hg hs =>
      (continuous_iff_continuousAt.2 fun x =>
        (Complex.continuousAt_arg (hs x)).comp hg.continuousAt).div_const π
    have hx : Continuous fun x : cell => ((x : Space).1 : ℂ) := by fun_prop
    have hy : Continuous fun x : cell => ((x : Space).2 : ℂ) := by fun_prop
    refine Continuous.prodMk ?_ (h (hy.mul hx).neg fun x => x.2.2.2.2)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul hx.norm).sub continuous_const).prodMk (h hx.neg fun x => x.2.2.2.1))

variable {M : Type*} [TopologicalSpace M] {J : Space → M} (hJ : IsEmbedding J) {X : Set M}

include hJ in
/-- The image of the inner torus is a handlebody of genus one whose frontier is its common part
with the image of the collar. -/
theorem exists_homeomorph_core (hX : Disjoint X (range J)) :
    ∃ e : (J '' core) ≃ₜ Manifold3.handlebody 1, ∀ x : (J '' core),
      (x : M) ∈ J '' collar ∪ X ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_one
  let c : core ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => (⟨(x : Space).1, mem_closedBall_zero_iff.2 x.2⟩, (x : Space).2)
      invFun := fun y => ⟨(⟨y.1, mem_closedBall_zero_iff.2 <|
        (mem_closedBall_zero_iff.1 y.1.2).trans one_le_two⟩, y.2), mem_closedBall_zero_iff.1 y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(hJ.homeomorphImage core).symm.trans (c.trans e.symm), ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  have hs : (hJ.homeomorphImage core).symm ⟨J y, y, hy, rfl⟩ = ⟨y, hy⟩ :=
    (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)
  rw [he, Homeomorph.trans_apply, Homeomorph.trans_apply, e.apply_symm_apply, hs]
  change J y ∈ J '' collar ∪ X ↔ ‖(y.1 : ℂ)‖ = 1
  rw [mem_union, hJ.injective.mem_set_image,
    or_iff_left fun h => disjoint_right.1 hX (mem_range_self y) h]
  exact ⟨fun h => le_antisymm hy h, fun h => h.ge⟩

include hJ in
/-- The two annuli cut the image of the collar, with the further points, into a ball. -/
theorem exists_annuli (hX : Disjoint X (range J)) :
    ∃ G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M,
      (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ J '' collar ∪ X ∧
        (∀ u r, G s (u, r) ∈ J '' core ↔ r = 0) ∧
        (∀ u r, G s (u, r) ∈ J '' edge ∪ X ↔ r = 1) ∧ ∀ x, G s x = J (annulus s x)) ∧
      (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
      Nonempty (↥((J '' collar ∪ X) \ (J '' core ∪ (J '' edge ∪ X) ∪ ⋃ s, range (G s))) ≃ₜ
        ball (0 : ℂ × ℝ) 1) := by
  have hnot : ∀ x, J x ∉ X := fun x h => disjoint_right.1 hX (mem_range_self x) h
  refine ⟨fun s x => J (annulus s x), fun s => ⟨hJ.comp (isEmbedding_annulus s), ?_, ?_, ?_,
    fun _ => rfl⟩, fun x y => hJ.injective.eq_iff.trans (annulus_eq_iff x y), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨_, by simp [collar, norm_annulus, x.2.2.1], rfl⟩
  · intro u r
    rw [hJ.injective.mem_set_image]
    simp only [core, mem_ofPred_eq, norm_annulus, add_le_iff_nonpos_right]
    exact ⟨fun h => Subtype.ext (le_antisymm h r.2.1), fun h => by simp [h]⟩
  · intro u r
    rw [mem_union, hJ.injective.mem_set_image, or_iff_left (hnot _)]
    simp only [edge, mem_ofPred_eq, norm_annulus]
    exact ⟨fun h => Subtype.ext (by linarith : (r : ℝ) = 1), fun h => by simp [h]; norm_num⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_cell
    refine ⟨(Homeomorph.setCongr ?_).trans ((hJ.homeomorphImage cell).symm.trans e)⟩
    rw [cell_eq, Set.image_sdiff hJ.injective, image_union, image_union, image_iUnion]
    simp only [← range_comp, Function.comp_def]
    ext y
    simp only [mem_sdiff, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, fun h => h2 (h.imp_left (Or.imp_right Or.inl))⟩
      · exact absurd (Or.inl (Or.inr (Or.inr h1))) h2
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inl h1, ?_⟩
      rintro ((h | h | h) | h)
      · exact h2 (Or.inl (Or.inl h))
      · exact h2 (Or.inl (Or.inr h))
      · obtain ⟨x, -, rfl⟩ := h1
        exact hnot x h
      · exact h2 (Or.inr h)

/-- The meridian circle at height `-1`, without which the inner boundary torus is connected. -/
def meridian (u : Circle) : Space :=
  polar ⟨1, zero_le_one, one_le_two⟩ u (-1)

/-- The meridian is embedded. -/
theorem isEmbedding_meridian : IsEmbedding meridian :=
  ((continuous_polar continuous_const continuous_id continuous_const).isClosedEmbedding
    fun _ _ h => ((polar_eq_iff one_pos).1 h).2.1).isEmbedding

/-- The meridian does not separate the inner boundary torus. -/
theorem isConnected_diff_meridian :
    IsConnected ((collar ∩ core) \ range meridian) := by
  have he : (collar ∩ core) \ range meridian =
      (fun q : Circle × ℝ => polar ⟨1, zero_le_one, one_le_two⟩ q.1 (Circle.exp q.2)) ''
        (univ ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hn : ‖(x.1 : ℂ)‖ = 1 := le_antisymm h2 h1
      let u : Circle := ⟨x.1, mem_sphere_zero_iff_norm.2 hn⟩
      have hu : polar ⟨1, zero_le_one, one_le_two⟩ u x.2 = x :=
        Prod.ext (Subtype.ext (by simp [polar, u])) rfl
      refine ⟨(u, Complex.arg x.2), ⟨trivial, (Complex.arg_mem_Ioc _).1,
        (Complex.arg_mem_Ioc _).2.lt_of_ne fun h => h3 ⟨u, ?_⟩⟩, ?_⟩
      · have hv : x.2 = -1 := by
          rw [← Circle.exp_arg x.2, h]
          exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
        rw [← hu, hv]
        rfl
      · simp only [Circle.exp_arg]
        exact hu
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨⟨by simp [collar, norm_polar], by simp [core, norm_polar]⟩, ?_⟩
      rintro ⟨w, hw⟩
      have h := congrArg (fun z : Circle => Complex.arg z) ((polar_eq_iff one_pos).1 hw).2.2
      simp only [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one,
        Circle.arg_exp ht.1 ht.2.le] at h
      exact ht.2.ne h.symm
  rw [he]
  refine IsConnected.image (isConnected_univ.prod (isConnected_Ioo ?_)) _
    (continuous_polar continuous_const continuous_fst
      (Circle.exp.continuous.comp continuous_snd)).continuousOn
  linarith [Real.pi_pos]

/-- The meridian disc of the inner torus at height `-1`. -/
def disc (z : closedBall (0 : ℂ) 1) : Space :=
  (⟨z, closedBall_subset_closedBall one_le_two z.2⟩, -1)

/-- The disc is embedded, lies in the inner torus, meets the collar in its rim and bounds the
meridian. -/
theorem disc_spec :
    IsEmbedding disc ∧ range disc ⊆ core ∧ (∀ z, disc z ∈ collar ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → disc z = meridian u := by
  refine ⟨?_, range_subset_iff.2 fun z => mem_closedBall_zero_iff.1 z.2, fun z =>
    ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 z.2) h, fun h => h.ge⟩, fun z u h => ?_⟩
  · refine ((?_ : Continuous disc).isClosedEmbedding fun x y h => ?_).isEmbedding
    · unfold disc; fun_prop
    · exact Subtype.ext (congrArg (fun p : Space => (p.1 : ℂ)) h)
  · exact Prod.ext (Subtype.ext (by simp [disc, meridian, polar, h])) rfl

end

end BorderedFloer.SolidTorus
