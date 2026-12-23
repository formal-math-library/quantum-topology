/-
Tests for bifold atlases and bifold metrics.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.ComplementaryLemmas.Bifold.SmoothNotAnalytic
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.GaugeAnalysis.BifoldCone.Models
import Canon.Lemmas.GaugeAnalysis.WebsExamples.RadialChart
import Canon.Lemmas.GaugeAnalysis.WebsExamples.SecondOrder
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Tests for bifolds

The groups of even sign changes have orders two, four and eight for two, three and four axes. Space
with no singular set is a bifold, and so is space with the line `ℝ × 0` as singular set, through the
chart `(t, z) ↦ (t, z²)`; both carry the flat metric of their chart.  Three and four axes give a
vertex and a tetrahedral point, through the product of the coordinates and the differences of their
squares, where there are flat metrics too.  An isolated point is not the singular set of a bifold,
nor is the whole of space.  Coverings of other degrees are no charts of the singular line.  Metrics
are smooth on the singular line, and charts are smooth off it; neither need be analytic.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Topology
open Set Filter

namespace BifoldSanity

open FlatModel

/-! ### The local groups -/

/-- Along an edge or on a facet the local group has two elements. -/
theorem card_signGroup_edge :
    Nat.card {s : Fin 3 → ℤˣ // s ∈ signGroup ({1, 2} : Finset (Fin 3))} = 2 := by
  have e : ∀ s : Fin 3 → ℤˣ, s ∈ signGroup ({1, 2} : Finset (Fin 3)) ↔
      s = 1 ∨ s = ![1, -1, -1] := by
    intro s
    simp only [signGroup, mem_ofPred_eq]
    revert s
    decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  decide

/-- At a vertex the local group is the Klein four-group. -/
theorem card_signGroup_vertex :
    Nat.card {s : Fin 3 → ℤˣ // s ∈ signGroup (Finset.univ : Finset (Fin 3))} = 4 ∧
      ∀ s ∈ signGroup (Finset.univ : Finset (Fin 3)), s * s = 1 := by
  have e : ∀ s : Fin 3 → ℤˣ, s ∈ signGroup (Finset.univ : Finset (Fin 3)) ↔
      s = 1 ∨ s = ![1, -1, -1] ∨ s = ![-1, 1, -1] ∨ s = ![-1, -1, 1] := by
    intro s
    simp only [signGroup, mem_ofPred_eq]
    revert s
    decide
  refine ⟨?_, fun s _ => funext fun k => Int.units_mul_self (s k)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  decide

/-- At a tetrahedral point the local group has eight elements. -/
theorem card_signGroup_tetrahedral :
    Nat.card {s : Fin 4 → ℤˣ // s ∈ signGroup (Finset.univ : Finset (Fin 4))} = 8 := by
  have e : ∀ s : Fin 4 → ℤˣ, s ∈ signGroup (Finset.univ : Finset (Fin 4)) ↔ ∏ k, s k = 1 :=
    fun s => ⟨fun h => h.2, fun h => ⟨fun k hk => absurd (Finset.mem_univ k) hk, h⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  decide

/-- The non-trivial sign change along the axis `0`. -/
def turn : Fin 3 → ℤˣ := ![1, -1, -1]

theorem turn_ne_one : turn ≠ 1 := by decide

theorem mem_signGroup_edge {s : Fin 3 → ℤˣ} :
    s ∈ signGroup ({1, 2} : Finset (Fin 3)) ↔ s = 1 ∨ s = turn := by
  simp only [signGroup, mem_ofPred_eq, turn]
  revert s
  decide

theorem signAct_turn (x : Coord 3) : signAct turn x = pt (x 0) (-x 1) (-x 2) :=
  coord_ext fun k => by fin_cases k <;> simp [turn]

theorem isFree_edge_iff (x : Coord 3) :
    IsFree ({1, 2} : Finset (Fin 3)) x ↔ ¬ (x 1 = 0 ∧ x 2 = 0) := by
  constructor
  · rintro h ⟨h1, h2⟩
    refine turn_ne_one (h turn (mem_signGroup_edge.2 (Or.inr rfl)) ?_)
    rw [signAct_turn]
    exact coord_ext fun k => by fin_cases k <;> simp [h1, h2]
  · intro h s hs he
    rcases mem_signGroup_edge.1 hs with rfl | rfl
    · rfl
    · refine absurd ⟨?_, ?_⟩ h
      · have := congrArg (fun y : Coord 3 => y 1) he
        simp [turn] at this
        linarith
      · have := congrArg (fun y : Coord 3 => y 2) he
        simp [turn] at this
        linarith

/-- A vertex is fixed by the whole group, a point of an edge by part of it, and a general point
by none of it. -/
theorem isFree_vertex :
    ¬ IsFree (Finset.univ : Finset (Fin 3)) (pt 0 0 0) ∧
      ¬ IsFree (Finset.univ : Finset (Fin 3)) (pt 1 0 0) ∧
        IsFree (Finset.univ : Finset (Fin 3)) (pt 1 1 0) := by
  have ht : turn ∈ signGroup (Finset.univ : Finset (Fin 3)) :=
    ⟨fun k hk => absurd (Finset.mem_univ k) hk, by decide⟩
  refine ⟨fun h => turn_ne_one (h turn ht ?_), fun h => turn_ne_one (h turn ht ?_),
    fun s hs he => ?_⟩
  · rw [signAct_turn]; exact coord_ext fun k => by fin_cases k <;> simp
  · rw [signAct_turn]; exact coord_ext fun k => by fin_cases k <;> simp
  · have h0 : ((s 0 : ℤ) : ℝ) = 1 := by simpa using congrArg (fun y : Coord 3 => y 0) he
    have h1 : ((s 1 : ℤ) : ℝ) = 1 := by simpa using congrArg (fun y : Coord 3 => y 1) he
    have e0 : s 0 = 1 := Units.ext (Int.cast_eq_one.1 h0)
    have e1 : s 1 = 1 := Units.ext (Int.cast_eq_one.1 h1)
    have h2 := hs.2
    rw [Fin.prod_univ_three, e0, e1, one_mul, one_mul] at h2
    funext k
    fin_cases k <;> assumption

/-! ### Space without singular points -/

/-! ### Space with a singular line -/

/-- Three-space as a line times the complex plane. -/
def toPlane : Coord 3 ≃ₜ ℝ × ℂ where
  toFun x := (x 0, Complex.equivRealProdCLM.symm (x 1, x 2))
  invFun p := pt p.1 p.2.re p.2.im
  left_inv x := coord_ext fun k => by fin_cases k <;> simp [Complex.equivRealProdCLM_symm_apply]
  right_inv p := by simp [Complex.equivRealProdCLM_symm_apply]
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 2)))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd

/-- The branched double covering `(t, z) ↦ (t, z²)`. -/
def square (x : Coord 3) : Coord 3 := pt (x 0) (x 1 ^ 2 - x 2 ^ 2) (2 * x 1 * x 2)

theorem square_eq : square = toPlane.symm ∘ Prod.map id (· ^ 2) ∘ toPlane := by
  funext x
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [square, toPlane, Complex.equivRealProdCLM_symm_apply, pow_two] <;> ring

theorem isOpenMap_square : IsOpenMap square := by
  rw [square_eq]
  exact toPlane.symm.isOpenMap.comp
    ((IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap).comp toPlane.isOpenMap)

theorem contDiff_square : ContDiff ℝ ∞ square := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact c 0
  · exact ((c 1).pow 2).sub ((c 2).pow 2)
  · exact (contDiff_const.mul (c 1)).mul (c 2)

theorem square_eq_iff (x y : Coord 3) : square x = square y ↔ y = x ∨ y = signAct turn x := by
  constructor
  · intro h
    have h' : (toPlane x).1 = (toPlane y).1 ∧ (toPlane x).2 ^ 2 = (toPlane y).2 ^ 2 := by
      rw [square_eq] at h
      exact Prod.ext_iff.1 (toPlane.symm.injective h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h'.2 with e | e
    · exact Or.inl (toPlane.injective (Prod.ext h'.1 e)).symm
    · refine Or.inr (toPlane.injective (Prod.ext ?_ ?_))
      · simpa [toPlane, turn, Complex.equivRealProdCLM_symm_apply] using h'.1.symm
      · have e1 := congrArg Complex.re e
        have e2 := congrArg Complex.im e
        simp [toPlane, Complex.equivRealProdCLM_symm_apply] at e1 e2
        refine Complex.ext ?_ ?_ <;>
          simp [toPlane, turn, Complex.equivRealProdCLM_symm_apply] <;> linarith
  · rintro (rfl | rfl)
    · rfl
    · rw [signAct_turn]
      exact coord_ext fun k => by fin_cases k <;> simp [square]

theorem square_mem_axis (x : Coord 3) : square x ∈ axis ↔ x 1 = 0 ∧ x 2 = 0 := by
  simp only [axis, mem_ofPred_eq, square, pt_one, pt_two]
  constructor
  · rintro ⟨h1, h2⟩
    have : (x 1 ^ 2 + x 2 ^ 2) ^ 2 = 0 := by
      linear_combination (x 1 ^ 2 - x 2 ^ 2) * h1 + 2 * x 1 * x 2 * h2
    have h0 : x 1 ^ 2 + x 2 ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem fderiv_square (x v : Coord 3) :
    fderiv ℝ square x v =
      pt (v 0) (2 * x 1 * v 1 - 2 * x 2 * v 2) (2 * x 2 * v 1 + 2 * x 1 * v 2) := by
  have c : ∀ k : Fin 3, HasFDerivAt (fun x : Coord 3 => x k)
      (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd := (contDiff_square.differentiable (by simp) x).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun y => square y k) x v = fderiv ℝ square x v k := fun k =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd).fderiv) v
  refine coord_ext fun k => ?_
  rw [← key k]
  fin_cases k
  · have e : HasFDerivAt (fun y => square y 0) (EuclideanSpace.proj 0 : Coord 3 →L[ℝ] ℝ) x := c 0
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => square y 1) _ x := ((c 1).pow 2).sub ((c 2).pow 2)
    simp [e.fderiv]
  · have e : HasFDerivAt (fun y => square y 2) _ x := ((c 1).const_mul 2).mul (c 2)
    simp [e.fderiv]
    ring

/-- Space with a singular line is a bifold, through the chart `(t, z) ↦ (t, z²)`. -/
def lineAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) axis where
  Index := Unit
  axes _ := {1, 2}
  card_axes _ := by decide
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := square
  continuousOn_chart _ := contDiff_square.continuous.continuousOn
  isOpen_image _ U hU _ := isOpenMap_square U hU
  chart_eq_iff _ x _ y _ := by
    rw [square_eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, one_mem_signGroup _, by simp [h]⟩
      · exact ⟨turn, mem_signGroup_edge.2 (Or.inr rfl), h⟩
    · rintro ⟨s, hs, rfl⟩
      rcases mem_signGroup_edge.1 hs with rfl | rfl
      · simp
      · exact Or.inr rfl
  chart_mem_iff _ x _ := by rw [isFree_edge_iff, not_not]; exact square_mem_axis x
  exists_chart p := by
    obtain ⟨z, hz⟩ := (Complex.isOpenQuotientMap_pow 2).surjective (toPlane p).2
    refine ⟨(), toPlane.symm ((toPlane p).1, z), mem_univ _, ?_⟩
    rw [square_eq]
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, Prod.map_apply, id]
    rw [show z ^ 2 = (toPlane p).2 from hz]
    exact toPlane.symm_apply_apply p
  contMDiffAt_chart _ x _ _ := contMDiffAt_iff_contDiffAt.2 contDiff_square.contDiffAt
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fderiv ℝ square x)
    have inj : Function.Injective (fderiv ℝ square x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [fderiv_square] at hv
      have e0 := congrArg (fun y : Coord 3 => y 0) hv
      have e1 := congrArg (fun y : Coord 3 => y 1) hv
      have e2 := congrArg (fun y : Coord 3 => y 2) hv
      simp at e0 e1 e2
      have hne : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun h => (isFree_edge_iff x).1 hx
        ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
          by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩
      have f1 : (x 1 ^ 2 + x 2 ^ 2) * v 1 = 0 := by
        linear_combination (x 1 / 2) * e1 + (x 2 / 2) * e2
      have f2 : (x 1 ^ 2 + x 2 ^ 2) * v 2 = 0 := by
        linear_combination (-x 2 / 2) * e1 + (x 1 / 2) * e2
      refine coord_ext fun k => ?_
      fin_cases k
      · simpa using e0
      · simpa using (mul_eq_zero.1 f1).resolve_left hne
      · simpa using (mul_eq_zero.1 f2).resolve_left hne
    exact ⟨inj, (fderiv ℝ square x).toLinearMap.injective_iff_surjective.1 inj⟩
  exists_lift _ _ x _ y _ h := by
    rcases (square_eq_iff x y).1 h with e | e
    · exact ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, e.symm, fun _ _ => mem_univ _,
        contDiffOn_id, fun _ _ => rfl⟩
    · refine ⟨univ, signAct turn, isOpen_univ, mem_univ _, subset_rfl, e.symm,
        fun _ _ => mem_univ _, ?_, fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩
      exact contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn)

/-- The chart of the singular line is two to one off the line. -/
theorem lineAtlas_fibre : lineAtlas.chart () (pt 0 1 0) = lineAtlas.chart () (pt 0 (-1) 0) ∧
    pt 0 1 0 ≠ pt 0 (-1) 0 := by
  refine ⟨coord_ext fun k => ?_, fun h => ?_⟩
  · fin_cases k <;> simp [lineAtlas, square]
  · have := congrArg (fun y : Coord 3 => y 1) h
    norm_num at this

/-- In the chart of the singular line the axis is singular and the rest is regular. -/
theorem lineAtlas_isRegularPoint (x : Coord 3) :
    lineAtlas.IsRegularPoint () x ↔ ¬ (x 1 = 0 ∧ x 2 = 0) :=
  ⟨fun h => (isFree_edge_iff x).1 h.2, fun h => ⟨mem_univ _, (isFree_edge_iff x).2 h⟩⟩

/-- Of the coverings `(t, z) ↦ (t, z ^ m)` of space only the double one is a chart of a bifold whose
singular set is the line `ℝ × 0`: the cone angle along the line is `π`. -/
theorem eq_two_of_chart_eq_pow (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) axis) (i : A.Index)
    {m : ℕ} (hi : A.domain i = univ)
    (h : A.chart i = toPlane.symm ∘ Prod.map id (· ^ m) ∘ toPlane) : m = 2 := by
  have hx : ∀ x : Coord 3, x ∈ A.domain i := fun x => hi ▸ mem_univ x
  have hroot : ∀ w : ℂ, w ^ m = 1 → w ^ 2 = 1 := by
    intro w hw
    obtain ⟨s, -, hs⟩ := (A.chart_eq_iff i (toPlane.symm (0, 1)) (hx _) (toPlane.symm (0, w))
      (hx _)).1 (by simp [h, hw])
    change pt 0 w.re w.im = signAct s (pt 0 (1 : ℂ).re (1 : ℂ).im) at hs
    have h1 : w.re = ((s 1 : ℤ) : ℝ) := by simpa using congrArg (fun y : Coord 3 => y 1) hs
    have h2 : w.im = 0 := by simpa using congrArg (fun y : Coord 3 => y 2) hs
    have h3 : w = ((s 1 : ℤ) : ℂ) := Complex.ext (by simpa using h1) (by simpa using h2)
    rcases Int.units_eq_one_or (s 1) with e | e <;> simp [h3, e]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num at hroot
    exact absurd (hroot 2) (by norm_num)
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  have hle := Nat.le_of_dvd two_pos (hz.dvd_of_pow_eq_one 2 (hroot _ hz.pow_eq_one))
  refine hle.antisymm (Nat.succ_le_of_lt (lt_of_le_of_ne hm fun e => ?_))
  subst e
  have hid : ∀ x, A.chart i x = x := fun x => by
    rw [h, Function.comp_apply, Function.comp_apply]
    simp only [pow_one]
    exact toPlane.symm_apply_apply x
  refine (A.chart_mem_iff i 0 (hx 0)).1 (by simp [hid, axis]) fun s hs _ => ?_
  have he := (A.chart_eq_iff i (FlatModel.pt 1 1 1) (hx _) _ (hx _)).2 ⟨s, hs, rfl⟩
  rw [hid, hid] at he
  funext k
  have hk : ((s k : ℤ) : ℝ) = 1 := by
    have := congrArg (fun y : Coord 3 => y k) he
    fin_cases k <;> simpa using this.symm
  exact Units.ext (Int.cast_eq_one.1 hk)

/-- The same line through the covering after `z ↦ |z|² z` is another smooth covering with the same
fibres, but not of the same bifold: no atlas has both charts, as the change between them is not
smooth along the line. -/
theorem not_bifoldAtlas_two_smoothnesses {S : Set (Coord 3)}
    (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i j : A.Index) (hi : (0 : Coord 3) ∈ A.domain i)
    (hj : (0 : Coord 3) ∈ A.domain j) (hi' : EqOn (A.chart i) square (A.domain i))
    (hj' : EqOn (A.chart j)
      (fun x => pt (x 0) ((x 1 ^ 2 + x 2 ^ 2) ^ 2 * (x 1 ^ 2 - x 2 ^ 2))
        ((x 1 ^ 2 + x 2 ^ 2) ^ 2 * (2 * x 1 * x 2))) (A.domain j)) : False :=
  GaugeAnalysis.WebsExamples.not_bifoldAtlas_radialChart A i j hi hj hi' hj'

/-- The changes of charts are smooth along the singular line: the covering of the line and its
composite with `z ↦ (1 + |z|) z`, which has one derivative there, are not charts of one atlas. -/
theorem not_exists_bifoldAtlas_once :
    ¬ ∃ (S : Set (Coord 3)) (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i j : A.Index),
      A.domain i = univ ∧ A.domain j = univ ∧ A.chart i = square ∧
        A.chart j = fun x => square (pt (x 0) ((1 + √(x 1 ^ 2 + x 2 ^ 2)) * x 1)
          ((1 + √(x 1 ^ 2 + x 2 ^ 2)) * x 2)) := by
  rintro ⟨S, A, i, j, hi, hj, hi', hj'⟩
  refine GaugeAnalysis.WebsExamples.not_bifoldAtlas_kinkChart A i j (hi ▸ mem_univ _)
    (hj ▸ mem_univ _) (fun x _ => congrFun hi' x) fun x _ => ?_
  rw [hj']
  exact coord_ext fun k => by
    fin_cases k <;> simp [square, GaugeAnalysis.WebsExamples.kinkChart, FlatModel.pt] <;> ring

/-- Nor is any finite order of differentiability enough: the covering of the line and its composite
with `z ↦ (1 + |z| ^ (2 * m + 1)) z` are not charts of one atlas. -/
theorem not_exists_bifoldAtlas_finite_order (m : ℕ) :
    ¬ ∃ (S : Set (Coord 3)) (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i j : A.Index),
      A.domain i = univ ∧ A.domain j = univ ∧ A.chart i = square ∧
        A.chart j = fun x => square (pt (x 0) ((1 + √(x 1 ^ 2 + x 2 ^ 2) ^ (2 * m + 1)) * x 1)
          ((1 + √(x 1 ^ 2 + x 2 ^ 2) ^ (2 * m + 1)) * x 2)) := by
  rintro ⟨S, A, i, j, hi, hj, hi', hj'⟩
  let p : ℝ → Coord 3 := fun t => pt 0 t 0
  have hp : ContDiff ℝ ∞ p := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [contDiff_const, contDiff_id, contDiff_const]
  obtain ⟨U, ψ, hU, h0, -, -, -, hψ, hc⟩ := A.exists_lift j i (p 0) (hj ▸ mem_univ _) 0
    (hi ▸ mem_univ _) (by rw [hi', hj']; simp [square, p])
  have hu : ContDiffAt ℝ ∞ (fun t : ℝ => ψ (p t) 1) 0 :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := 1)).contDiffAt.comp
      (0 : ℝ) ((hψ.contDiffAt (hU.mem_nhds h0)).comp (0 : ℝ) hp.contDiffAt)
  refine Real.not_eventually_sq_eq m hu ?_
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)] with t ht
  have h := hc _ ht
  rw [hi', hj'] at h
  rcases (square_eq_iff _ _).1 h.symm with e | e <;> rw [e] <;>
    simp [turn, p, Real.sqrt_sq_eq_abs] <;> ring

/-! ### Vertices and tetrahedral points -/

section Corner

variable (m : ℕ)

/-- The quotient of `m + 1` axes by their even sign changes: the product of the coordinates and
the differences of their squares. -/
def cornerMap (x : Coord (m + 1)) : Coord (m + 1) :=
  WithLp.toLp 2 fun i => if i = 0 then ∏ j, x j else x i ^ 2 - x 0 ^ 2

/-- The singular set of a corner: the images of the points with a non-trivial stabiliser. -/
def cornerSet : Set (Coord (m + 1)) :=
  cornerMap m '' {x | ¬ IsFree (Finset.univ : Finset (Fin (m + 1))) x}

variable {m}

@[simp] theorem cornerMap_zero (x : Coord (m + 1)) : cornerMap m x 0 = ∏ j, x j := by
  simp [cornerMap]

theorem cornerMap_of_ne (x : Coord (m + 1)) {i : Fin (m + 1)} (h : i ≠ 0) :
    cornerMap m x i = x i ^ 2 - x 0 ^ 2 := by
  simp [cornerMap, h]

theorem prod_intCast_sign {n : ℕ} (s : Fin n → ℤˣ) :
    ∏ k, ((s k : ℤ) : ℝ) = ((∏ k, s k : ℤˣ) : ℤ) := by
  simp [Units.coe_prod]

theorem sign_sq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem cornerMap_signAct {s : Fin (m + 1) → ℤˣ}
    (hs : s ∈ signGroup (Finset.univ : Finset (Fin (m + 1)))) (x : Coord (m + 1)) :
    cornerMap m (signAct s x) = cornerMap m x := by
  refine coord_ext fun i => ?_
  by_cases h : i = 0
  · subst h
    simp [Finset.prod_mul_distrib, prod_intCast_sign, hs.2]
  · simp [cornerMap_of_ne _ h, mul_pow, sign_sq]

/-- The fibres of the quotient map are the orbits. -/
theorem cornerMap_eq_iff (x y : Coord (m + 1)) : cornerMap m x = cornerMap m y ↔
    ∃ s ∈ signGroup (Finset.univ : Finset (Fin (m + 1))), y = signAct s x := by
  classical
  constructor
  swap
  · rintro ⟨s, hs, rfl⟩
    exact (cornerMap_signAct hs x).symm
  intro h
  have hp : ∏ j, x j = ∏ j, y j := by
    simpa using congrArg (fun z : Coord (m + 1) => z 0) h
  have hd : ∀ i, x i ^ 2 - y i ^ 2 = x 0 ^ 2 - y 0 ^ 2 := fun i => by
    by_cases hi : i = 0
    · rw [hi]
    · have := congrArg (fun z : Coord (m + 1) => z i) h
      simp only [cornerMap_of_ne _ hi] at this
      linarith
  have hd0 : x 0 ^ 2 = y 0 ^ 2 := by
    have hp2 : ∏ j, x j ^ 2 = ∏ j, y j ^ 2 := by rw [Finset.prod_pow, Finset.prod_pow, hp]
    rcases lt_trichotomy (x 0 ^ 2) (y 0 ^ 2) with hl | he | hg
    · have hlt : ∀ j, x j ^ 2 < y j ^ 2 := fun j => by linarith [hd j]
      by_cases hz : ∃ j, x j = 0
      · obtain ⟨j, hj⟩ := hz
        have : ∏ j, y j ^ 2 = 0 := hp2 ▸ Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
        exact absurd (hlt k) (by rw [hk]; exact not_lt.2 (sq_nonneg _))
      · exact absurd hp2 (ne_of_lt (Finset.prod_lt_prod_of_nonempty
          (fun j _ => sq_pos_of_ne_zero fun e => hz ⟨j, e⟩) (fun j _ => hlt j)
          Finset.univ_nonempty))
    · exact he
    · have hlt : ∀ j, y j ^ 2 < x j ^ 2 := fun j => by linarith [hd j]
      by_cases hz : ∃ j, y j = 0
      · obtain ⟨j, hj⟩ := hz
        have : ∏ j, x j ^ 2 = 0 := hp2.trans
          (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
        obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
        exact absurd (hlt k) (by rw [hk]; exact not_lt.2 (sq_nonneg _))
      · exact absurd hp2.symm (ne_of_lt (Finset.prod_lt_prod_of_nonempty
          (fun j _ => sq_pos_of_ne_zero fun e => hz ⟨j, e⟩) (fun j _ => hlt j)
          Finset.univ_nonempty))
  let r : Fin (m + 1) → ℤˣ := fun j => if y j = x j then 1 else -1
  have hr : ∀ j, y j = ((r j : ℤ) : ℝ) * x j := fun j => by
    by_cases e : y j = x j
    · simp [r, e]
    · have : y j ^ 2 = x j ^ 2 := by linarith [hd j]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e' | e'
      · exact absurd e' e
      · rw [show r j = -1 from if_neg e]
        simp [e']
  rcases Int.units_eq_one_or (∏ j, r j) with h1 | h1
  · exact ⟨r, ⟨fun k hk => absurd (Finset.mem_univ k) hk, h1⟩,
      coord_ext fun j => by simp [hr j]⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j, x j = 0 := by
      by_contra hz
      have hne : ∏ j, x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ e => hz ⟨j, e⟩
      have h3 := hp
      rw [Finset.prod_congr rfl fun j _ => hr j, Finset.prod_mul_distrib, prod_intCast_sign,
        h1] at h3
      simp at h3
      exact hne (by linarith)
    refine ⟨r * Pi.mulSingle j₀ (-1), ⟨fun k hk => absurd (Finset.mem_univ k) hk, ?_⟩,
      coord_ext fun j => ?_⟩
    · rw [Finset.prod_congr rfl fun k _ => Pi.mul_apply r _ k, Finset.prod_mul_distrib,
        Fintype.prod_pi_mulSingle', h1]
      rfl
    · by_cases e : j = j₀
      · subst e
        simp [hr j, hj₀]
      · simp [hr j, e]

/-- A free point has at most one vanishing coordinate. -/
theorem eq_of_isFree {x : Coord (m + 1)} (hx : IsFree (Finset.univ : Finset (Fin (m + 1))) x)
    {i j : Fin (m + 1)} (hi : x i = 0) (hj : x j = 0) : i = j := by
  classical
  by_contra h
  have := hx (Pi.mulSingle i (-1) * Pi.mulSingle j (-1))
    ⟨fun k hk => absurd (Finset.mem_univ k) hk, by
      simp [Finset.prod_mul_distrib]⟩
    (coord_ext fun k => by
      by_cases e : k = i
      · subst e; simp [hi]
      · by_cases e' : k = j
        · subst e'; simp [hj]
        · simp [e, e'])
  have := congrFun this i
  simp [h] at this

theorem isFree_signAct (s : Fin (m + 1) → ℤˣ) {x : Coord (m + 1)}
    (hx : IsFree (Finset.univ : Finset (Fin (m + 1))) x) :
    IsFree (Finset.univ : Finset (Fin (m + 1))) (signAct s x) := fun t ht he =>
  hx t ht <| coord_ext fun k => by
    have h := congrArg (fun z : Coord (m + 1) => z k) he
    simp only [signAct_apply] at h ⊢
    rcases Int.units_eq_one_or (s k) with e | e <;> simp [e] at h ⊢ <;> linarith

theorem contDiff_cornerMap : ContDiff ℝ ∞ (cornerMap m) := by
  have c : ∀ k : Fin (m + 1), ContDiff ℝ ∞ fun x : Coord (m + 1) => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin (m + 1) => ℝ) (i := k)
  refine contDiff_euclidean.2 fun i => ?_
  by_cases h : i = 0
  · subst h
    simp only [cornerMap_zero]
    exact contDiff_prod fun j _ => c j
  · simp only [cornerMap_of_ne _ h]
    exact ((c i).pow 2).sub ((c 0).pow 2)

theorem fderiv_cornerMap (x v : Coord (m + 1)) (i : Fin (m + 1)) :
    fderiv ℝ (cornerMap m) x v i = if i = 0 then ∑ j, (∏ k ∈ Finset.univ.erase j, x k) * v j
      else 2 * x i * v i - 2 * x 0 * v 0 := by
  classical
  have c : ∀ k : Fin (m + 1), HasFDerivAt (fun x : Coord (m + 1) => x k)
      (EuclideanSpace.proj k : Coord (m + 1) →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd := (contDiff_cornerMap.differentiable (by simp) x).hasFDerivAt
  rw [← show fderiv ℝ (fun y => cornerMap m y i) x v = fderiv ℝ (cornerMap m) x v i from
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).fderiv) v]
  by_cases h : i = 0
  · subst h
    simp only [cornerMap_zero, if_true]
    rw [(HasFDerivAt.finsetProd fun j _ => c j).fderiv]
    simp
  · have e : (fun y => cornerMap m y i) = fun y : Coord (m + 1) => y i ^ 2 - y 0 ^ 2 :=
      funext fun y => cornerMap_of_ne y h
    have e' : HasFDerivAt (fun y : Coord (m + 1) => y i ^ 2 - y 0 ^ 2) _ x :=
      ((c i).pow 2).sub ((c 0).pow 2)
    rw [e, e'.fderiv]
    simp [h]

/-- At a free point the quotient map is a local diffeomorphism. -/
theorem bijective_fderiv_cornerMap {x : Coord (m + 1)}
    (hx : IsFree (Finset.univ : Finset (Fin (m + 1))) x) :
    Function.Bijective (fderiv ℝ (cornerMap m) x) := by
  classical
  have inj : Function.Injective (fderiv ℝ (cornerMap m) x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hi : ∀ i, (if i = 0 then ∑ j, (∏ k ∈ Finset.univ.erase j, x k) * v j
        else 2 * x i * v i - 2 * x 0 * v 0) = 0 := fun i => by
      rw [← fderiv_cornerMap, hv]; rfl
    have hxv : ∀ i, x i * v i = x 0 * v 0 := fun i => by
      by_cases h : i = 0
      · rw [h]
      · have := hi i
        rw [if_neg h] at this
        linarith
    have hsum := hi 0
    rw [if_pos rfl] at hsum
    by_cases hz : ∃ j, x j = 0
    · obtain ⟨j, hj⟩ := hz
      have hc : x 0 * v 0 = 0 := by rw [← hxv j, hj, zero_mul]
      have hne : ∀ i, i ≠ j → x i ≠ 0 := fun i h e => h (eq_of_isFree hx e hj)
      have hv' : ∀ i, i ≠ j → v i = 0 := fun i h =>
        ((mul_eq_zero.1 ((hxv i).trans hc)).resolve_left (hne i h))
      refine coord_ext fun i => ?_
      by_cases h : i = j
      · subst h
        rw [Finset.sum_eq_single i (fun b _ hb => by rw [hv' b hb, mul_zero])
          (fun e => absurd (Finset.mem_univ i) e)] at hsum
        simpa using (mul_eq_zero.1 hsum).resolve_left
          (Finset.prod_ne_zero_iff.2 fun b hb => hne b (Finset.ne_of_mem_erase hb))
      · simpa using hv' i h
    · have hne : ∀ i, x i ≠ 0 := fun i e => hz ⟨i, e⟩
      have hterm : ∀ j, (∏ k ∈ Finset.univ.erase j, x k) * v j =
          (∏ k, x k) * (x 0 * v 0) * (1 / x j ^ 2) := fun j => by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← hxv j]
        field_simp [hne j]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum] at hsum
      have hpos : 0 < ∑ j, 1 / x j ^ 2 := Finset.sum_pos
        (fun j _ => by have := hne j; positivity) Finset.univ_nonempty
      have hc : x 0 * v 0 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_right
        hpos.ne')).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => hne j)
      exact coord_ext fun i => by
        simpa using (mul_eq_zero.1 ((hxv i).trans hc)).resolve_left (hne i)
  exact ⟨inj, (fderiv ℝ (cornerMap m) x).toLinearMap.injective_iff_surjective.1 inj⟩

theorem sq_le_of_norm_cornerMap_le {x : Coord (m + 1)} {R : ℝ} (h : ‖cornerMap m x‖ ≤ R)
    (i : Fin (m + 1)) : x i ^ 2 ≤ 2 * R + 1 + R ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h
  have hk : ∀ k, |cornerMap m x k| ≤ R := fun k =>
    le_trans (by simpa using PiLp.norm_apply_le (cornerMap m x) k) h
  have hdiff : ∀ k, |x k ^ 2 - x 0 ^ 2| ≤ R := fun k => by
    by_cases e : k = 0
    · simp [e, hR]
    · simpa [cornerMap_of_ne _ e] using hk k
  have h0 : x 0 ^ 2 ≤ R + 1 + R ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hone : ∀ k, 1 ≤ x k ^ 2 := fun k => by
      have := abs_le.1 (hdiff k)
      nlinarith
    have hprod : x 0 ^ 2 ≤ (∏ k, x k) ^ 2 := by
      rw [← Finset.prod_pow]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      exact le_mul_of_one_le_right (sq_nonneg _) (Finset.one_le_prod fun k _ => hone k)
    have := hk 0
    rw [cornerMap_zero] at this
    nlinarith [abs_le.1 this, sq_abs (∏ k, x k)]
  linarith [abs_le.1 (hdiff i)]

theorem isProperMap_cornerMap : IsProperMap (cornerMap m) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contDiff_cornerMap.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage contDiff_cornerMap.continuous) ?_
  refine isBounded_iff_forall_norm_le.2
    ⟨Real.sqrt ((m + 1) * (2 * R + 1 + R ^ 2)), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ (2 * R + 1 + R ^ 2)
    fun i _ => ?_).trans_eq
    (by simp; ring))
  simpa using sq_le_of_norm_cornerMap_le (hR _ hx) i

theorem surjective_cornerMap : Function.Surjective (cornerMap m) := by
  classical
  intro q
  let e : Fin (m + 1) → ℝ := fun i => if i = 0 then 0 else q i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  let f : ℝ → ℝ := fun t => ∏ i, (t + (e i - e i₀))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  have hnn : ∀ i, 0 ≤ e i - e i₀ := fun i => sub_nonneg.2 (hi₀ i (Finset.mem_univ i))
  have hbig : q 0 ^ 2 ≤ f (q 0 ^ 2 + 1) := by
    have h1 : ∏ _i : Fin (m + 1), (q 0 ^ 2 + 1) ≤ f (q 0 ^ 2 + 1) :=
      Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by linarith [hnn i]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    linarith [le_self_pow₀ (show (1 : ℝ) ≤ q 0 ^ 2 + 1 by linarith [sq_nonneg (q 0)])
      (show m + 1 ≠ 0 from m.succ_ne_zero)]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ q 0 ^ 2 + 1 by positivity)
    hf.continuousOn (show q 0 ^ 2 ∈ Icc (f 0) (f (q 0 ^ 2 + 1)) from
      ⟨by rw [hf0]; positivity, hbig⟩)
  let w : Coord (m + 1) := WithLp.toLp 2 fun i => Real.sqrt (t + (e i - e i₀))
  have hw : ∀ i, w i ^ 2 = t + (e i - e i₀) := fun i => by
    simp [w, Real.sq_sqrt (add_nonneg ht.1 (hnn i))]
  have hp : (∏ i, w i) ^ 2 = q 0 ^ 2 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => hw i]
    exact hft
  have hdiff : ∀ i, i ≠ 0 → w i ^ 2 - w 0 ^ 2 = q i := fun i hi => by
    simp [hw, e, hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with hp | hp
  · refine ⟨w, coord_ext fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi; simpa using hp
    · rw [cornerMap_of_ne _ hi, hdiff i hi]
  · refine ⟨signAct (Pi.mulSingle 0 (-1)) w, coord_ext fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp [Finset.prod_mul_distrib, prod_intCast_sign, hp]
    · rw [cornerMap_of_ne _ hi]
      simp [hi, hdiff i hi]

theorem isOpenMap_cornerMap : IsOpenMap (cornerMap m) := by
  intro U hU
  have hq := isProperMap_cornerMap.isClosedMap.isQuotientMap contDiff_cornerMap.continuous
    (surjective_cornerMap (m := m))
  rw [← hq.isOpen_preimage]
  have e : cornerMap m ⁻¹' (cornerMap m '' U) =
      ⋃ s ∈ signGroup (Finset.univ : Finset (Fin (m + 1))), signAct s ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨s, hs, rfl⟩ := (cornerMap_eq_iff x u).1 hux.symm
      exact ⟨s, hs, hu⟩
    · rintro ⟨s, hs, hu⟩
      exact ⟨_, hu, cornerMap_signAct hs x⟩
  rw [e]
  exact isOpen_biUnion fun s _ => hU.preimage (by unfold signAct; fun_prop)

variable (m)

/-- The corner of at most four axes: space over the quotient by their even sign changes. -/
def cornerAtlas (hm : m + 1 ≤ 4) :
    BifoldAtlas (m + 1) 𝓘(ℝ, Coord (m + 1)) (Coord (m + 1)) (cornerSet m) where
  Index := Unit
  axes _ := Finset.univ
  card_axes _ := by simpa using hm
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := cornerMap m
  continuousOn_chart _ := contDiff_cornerMap.continuous.continuousOn
  isOpen_image _ U hU _ := isOpenMap_cornerMap U hU
  chart_eq_iff _ x _ y _ := cornerMap_eq_iff x y
  chart_mem_iff _ x _ := by
    constructor
    · rintro ⟨z, hz, he⟩ hx
      obtain ⟨s, -, rfl⟩ := (cornerMap_eq_iff x z).1 he.symm
      exact hz (isFree_signAct s hx)
    · exact fun hx => ⟨x, hx, rfl⟩
  exists_chart p := (surjective_cornerMap p).elim fun x hx => ⟨(), x, mem_univ _, hx⟩
  contMDiffAt_chart _ x _ _ := contMDiffAt_iff_contDiffAt.2 contDiff_cornerMap.contDiffAt
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_cornerMap hx
  exists_lift _ _ x _ y _ h := by
    obtain ⟨s, hs, e⟩ := (cornerMap_eq_iff x y).1 h
    exact ⟨univ, signAct s, isOpen_univ, mem_univ _, subset_rfl, e.symm, fun _ _ => mem_univ _,
      contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin (m + 1) => ℝ)
          (i := k)).contDiffOn), fun r _ => cornerMap_signAct hs r⟩

end Corner

/-- A vertex of a web: a singular point of a bifold of dimension three where the local group is
the Klein four-group. -/
theorem exists_bifoldAtlas_vertex :
    ∃ (S : Set (Coord 3)) (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i : A.Index),
      pt 0 0 0 ∈ A.domain i ∧ A.chart i (pt 0 0 0) ∈ S ∧ A.chart i (pt 1 1 0) ∉ S ∧
        Nat.card {s : Fin 3 → ℤˣ // s ∈ signGroup (A.axes i)} = 4 :=
  ⟨cornerSet 2, cornerAtlas 2 (by norm_num), (), mem_univ _,
    ((cornerAtlas 2 (by norm_num)).chart_mem_iff () _ (mem_univ _)).2 isFree_vertex.1,
    fun h => ((cornerAtlas 2 (by norm_num)).chart_mem_iff () _ (mem_univ _)).1 h isFree_vertex.2.2,
    card_signGroup_vertex.1⟩

/-- A tetrahedral point of a foam: a singular point of a bifold of dimension four where the local
group has order eight. -/
theorem exists_bifoldAtlas_tetrahedral :
    ∃ (S : Set (Coord 4)) (A : BifoldAtlas 4 𝓘(ℝ, Coord 4) (Coord 4) S) (i : A.Index),
      0 ∈ A.domain i ∧ A.chart i 0 ∈ S ∧
        Nat.card {s : Fin 4 → ℤˣ // s ∈ signGroup (A.axes i)} = 8 :=
  ⟨cornerSet 3, cornerAtlas 3 (by norm_num), (), mem_univ _,
    ((cornerAtlas 3 (by norm_num)).chart_mem_iff () _ (mem_univ _)).2 fun h =>
      absurd (eq_of_isFree h (i := (0 : Fin 4)) (j := 1) rfl rfl) (by decide),
    card_signGroup_tetrahedral⟩

/-! ### What is no bifold -/

/-- Near every point of a chart there is a free point. -/
theorem exists_isFree {n : ℕ} (S : Finset (Fin n)) {V : Set (Coord n)} (hV : IsOpen V)
    {x : Coord n} (hx : x ∈ V) : ∃ y ∈ V, IsFree S y := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
  have hc : Continuous fun d : ℝ =>
      (WithLp.toLp 2 (fun k => if x k = 0 then d else x k) : Coord n) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have h0 : (WithLp.toLp 2 (fun k => if x k = 0 then (0 : ℝ) else x k) : Coord n) = x :=
    coord_ext fun k => by by_cases h : x k = 0 <;> simp [h]
  have hev := hc.tendsto 0 (hV.mem_nhds (h0.symm ▸ hx))
  obtain ⟨d, hd, hdV⟩ : ∃ d : ℝ, d ≠ 0 ∧
      (WithLp.toLp 2 (fun k => if x k = 0 then d else x k) : Coord n) ∈ V := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨δ / 2, by positivity, hδV ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  refine ⟨_, hdV, fun s _ he => funext fun k => ?_⟩
  rcases Int.units_eq_one_or (s k) with h | h
  · exact h
  · have := congrArg (fun y : Coord n => y k) he
    by_cases hk : x k = 0 <;> simp [h, hk] at this
    · exact absurd (show d = 0 by linarith) hd
    · exact absurd (show x k = 0 by linarith) hk

/-- The singular set of a bifold is never the whole space. -/
theorem not_bifoldAtlas_univ :
    ¬ Nonempty (BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) univ) := by
  rintro ⟨A⟩
  obtain ⟨i, x, hx, -⟩ := A.exists_chart 0
  obtain ⟨y, hy, hf⟩ := exists_isFree (A.axes i) (A.isOpen_domain i) hx
  exact (A.chart_mem_iff i y hy).1 (mem_univ _) hf

/-- No local group has more than eight elements, even where its action is free. -/
theorem card_localGroup_le_eight
    (A : BifoldAtlas 5 𝓘(ℝ, Coord 5) (Coord 5) ∅) (i : A.Index) :
    Nat.card {s // s ∈ signGroup (A.axes i)} ≤ 8 := by
  have key : ∀ T : Finset (Fin 5), T.card ≤ 4 → Fintype.card
      {s : Fin 5 → ℤˣ // (∀ k, k ∉ T → s k = 1) ∧ ∏ k, s k = 1} ≤ 8 := by decide +kernel
  calc Nat.card {s // s ∈ signGroup (A.axes i)}
      ≤ Nat.card {s : Fin 5 → ℤˣ // (∀ k, k ∉ A.axes i → s k = 1) ∧ ∏ k, s k = 1} :=
        Nat.card_le_card_of_injective (fun s => ⟨s.1, s.2⟩)
          fun s t e => Subtype.ext (congrArg (fun u => u.1) e)
    _ ≤ 8 := by
        rw [Nat.card_eq_fintype_card]
        exact key _ (A.card_axes i)

/-- An isolated point is not the singular set of a bifold of dimension three. -/
theorem not_bifoldAtlas_singleton :
    ¬ Nonempty (BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) {0}) := by
  rintro ⟨A⟩
  obtain ⟨i, x, hx, hxp⟩ := A.exists_chart 0
  have hS : ¬ IsFree (A.axes i) x := (A.chart_mem_iff i x hx).1 hxp
  obtain ⟨s, hs, hsx, hs1⟩ : ∃ s ∈ signGroup (A.axes i), signAct s x = x ∧ s ≠ 1 := by
    by_contra h
    exact hS fun s hs he => by_contra fun h1 => h ⟨s, hs, he, h1⟩
  obtain ⟨k, hk⟩ : ∃ k, s k = 1 := by
    by_contra h
    have h2 := hs.2
    rw [Fin.prod_univ_three] at h2
    have hn : ∀ k, s k = -1 := fun k =>
      (Int.units_eq_one_or (s k)).resolve_left fun e => h ⟨k, e⟩
    rw [hn 0, hn 1, hn 2] at h2
    exact absurd h2 (by decide)
  have hline : ∀ c : ℝ, signAct s (x + c • EuclideanSpace.single k 1) =
      x + c • EuclideanSpace.single k 1 := fun c => coord_ext fun j => by
    have hj : ((s j : ℤ) : ℝ) * x j = x j := congrArg (fun y : Coord 3 => y j) hsx
    by_cases e : j = k
    · subst e
      simp [hk]
    · simp [e, hj]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (A.isOpen_domain i) x hx
  have hy : ∀ c : ℝ, |c| < ε → x + c • EuclideanSpace.single k (1 : ℝ) ∈ A.domain i :=
    fun c hc => hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_smul] using hc)
  have key : ∀ c : ℝ, |c| < ε → ∃ t ∈ signGroup (A.axes i),
      x + c • EuclideanSpace.single k (1 : ℝ) = signAct t x := by
    intro c hc
    refine (A.chart_eq_iff i x hx _ (hy c hc)).1 ?_
    have hns : ¬ IsFree (A.axes i) (x + c • EuclideanSpace.single k (1 : ℝ)) :=
      fun h => hs1 (h s hs (hline c))
    rw [hxp]
    exact ((A.chart_mem_iff i _ (hy c hc)).2 hns).symm
  have val : ∀ c : ℝ, |c| < ε → x k + c = x k ∨ x k + c = -x k := by
    intro c hc
    obtain ⟨t, -, he⟩ := key c hc
    have := congrArg (fun y : Coord 3 => y k) he
    rcases Int.units_eq_one_or (t k) with h | h <;> simp [h] at this
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h1 := val (ε / 2) (by rw [abs_of_pos] <;> linarith)
  have h2 := val (ε / 4) (by rw [abs_of_pos] <;> linarith)
  rcases h1 with a | a <;> rcases h2 with b | b <;> linarith

/-- Every point off the singular set is the image of a free point of a chart, so a bifold with
such a point has the dimension of the space beneath. -/
theorem dimension_eq {n m : ℕ} {S : Set (Coord m)}
    (A : BifoldAtlas n 𝓘(ℝ, Coord m) (Coord m) S) {p : Coord m} (hp : p ∉ S) : n = m := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have h := A.bijective_mfderiv i x hx (not_not.1 fun h => hp ((A.chart_mem_iff i x hx).2 h))
  rw [mfderiv_eq_fderiv] at h
  simpa using (LinearEquiv.ofBijective (fderiv ℝ (A.chart i) x).toLinearMap h).finrank_eq

/-- Space without singular points is a bifold, and has its flat metric. -/
theorem exists_bifoldMetric :
    ∃ A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅, ∃ g : BifoldMetric A,
      ∀ i x, g.gram i x = 1 :=
  ⟨smoothAtlas 3, flatMetric, fun _ _ => rfl⟩

/-- Charts are smooth and need not be analytic: the identity and a shear by a smooth function that
is not analytic at zero are charts of one atlas. -/
theorem exists_bifoldAtlas_shear :
    ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅) (i j : A.Index),
      A.domain i = univ ∧ A.domain j = univ ∧ A.chart i = id ∧
        A.chart j = fun x => pt (x 0) (x 1 + expNegInvGlue (x 0)) (x 2) :=
  ComplementaryLemmas.Bifold.exists_atlas_shear

/-- Metrics are smooth and need not be analytic. -/
theorem exists_bifoldMetric_not_analyticAt :
    ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅) (g : BifoldMetric A) (i : A.Index),
      0 ∈ A.domain i ∧ ¬ AnalyticAt ℝ (fun x => g.gram i x 0 0) 0 :=
  let ⟨g, _, h⟩ := ComplementaryLemmas.Bifold.exists_metric_not_analytic
  ⟨smoothAtlas 3, g, (), mem_univ _, h⟩

/-! ### Metrics -/

theorem jacobian_turn (x : Coord 3) :
    jacobian (signAct turn) x = Matrix.diagonal ![1, -1, -1] := by
  let L : Coord 3 →L[ℝ] Coord 3 :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (pt 1 0 0) -
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (pt 0 1 0) -
      (EuclideanSpace.proj (2 : Fin 3)).smulRight (pt 0 0 1)
  have hL : signAct turn = (L : Coord 3 → Coord 3) := funext fun y => coord_ext fun k => by
    fin_cases k <;> simp [L, turn]
  ext a b
  rw [jacobian, hL, Matrix.of_apply, L.fderiv]
  fin_cases a <;> fin_cases b <;> simp [L, Matrix.diagonal]

/-- A change of charts of the singular line is near each point off the axis the identity or the
half turn about the axis. -/
theorem lineAtlas_lift_eventually {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : lineAtlas.IsLift () () U ψ) {r : Coord 3} (hr : r ∈ U)
    (hf : ¬ (r 1 = 0 ∧ r 2 = 0)) :
    ψ =ᶠ[𝓝 r] id ∨ ψ =ᶠ[𝓝 r] signAct turn := by
  obtain ⟨hU, -, -, hψ, hc⟩ := h
  have hcs : ∀ q ∈ U, ψ q = q ∨ ψ q = signAct turn q := fun q hq => by
    rcases (square_eq_iff q (ψ q)).1 (hc q hq).symm with e | e
    · exact Or.inl e
    · exact Or.inr e
  have hne : signAct turn r ≠ r := fun e => hf
    ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
      by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩
  have hct : Continuous fun y : Coord 3 => signAct turn y := by
    simp only [signAct]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k))
  have hψc : ContinuousAt ψ r := hψ.continuousOn.continuousAt (hU.mem_nhds hr)
  rcases hcs r hr with e | e
  · left
    have : ∀ᶠ q in 𝓝 r, ψ q ≠ signAct turn q :=
      ((hψc.sub hct.continuousAt).eventually_ne
        (sub_ne_zero.2 (fun h => hne (h.symm.trans e)))).mono
        fun q hq h => hq (sub_eq_zero.2 h)
    filter_upwards [this, hU.mem_nhds hr] with q hq hqU
    exact (hcs q hqU).resolve_right hq
  · right
    have : ∀ᶠ q in 𝓝 r, ψ q ≠ q :=
      ((hψc.sub continuousAt_id).eventually_ne
        (sub_ne_zero.2 (fun h => hne (e.symm.trans h)))).mono
        fun q hq h => hq (sub_eq_zero.2 h)
    filter_upwards [this, hU.mem_nhds hr] with q hq hqU
    exact (hcs q hqU).resolve_left hq

/-- The points off the axis are dense. -/
theorem dense_offAxis : Dense {r : Coord 3 | ¬ (r 1 = 0 ∧ r 2 = 0)} :=
  dense_iff_inter_open.2 fun _ hV ⟨_, hx⟩ =>
    let ⟨y, hy, hf⟩ := exists_isFree ({1, 2} : Finset (Fin 3)) hV hx
    ⟨y, hy, (isFree_edge_iff y).1 hf⟩

/-- The flat metric of the chart of the singular line: the half turn is an isometry. -/
def lineMetric : BifoldMetric lineAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have hl' : lineAtlas.IsLift () () U ψ := hl
    obtain ⟨hU, -, -, hψ, -⟩ := id hl'
    have hj : ∀ a b, ContinuousOn (fun q => jacobian ψ q a b) U := fun a b => by
      refine (PiLp.continuous_apply 2 _ a).comp_continuousOn ?_
      exact (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
    have hsum : ∀ q ∈ U ∩ {r : Coord 3 | ¬ (r 1 = 0 ∧ r 2 = 0)},
        (jacobian ψ q)ᵀ * 1 * jacobian ψ q = 1 := by
      rintro q ⟨hq, hqf⟩
      rcases lineAtlas_lift_eventually hl' hq hqf with e | e
      · have : jacobian ψ q = jacobian id q := by ext a b; simp [jacobian, e.fderiv_eq]
        simp [this, jacobian_id]
      · have : jacobian ψ q = jacobian (signAct turn) q := by
          ext a b; simp [jacobian, e.fderiv_eq]
        rw [this, jacobian_turn]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    change (jacobian ψ r)ᵀ * 1 * jacobian ψ r = 1
    ext a b
    have hcont : ContinuousOn
        (fun q => ((jacobian ψ q)ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) * jacobian ψ q) a b) U := by
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply]
      exact continuousOn_finsetSum _ fun c _ => (hj c a).mul (hj c b)
    exact Set.EqOn.of_subset_closure (fun q hq => by rw [hsum q hq]) hcont continuousOn_const
      inter_subset_left (hU.inter_closure.trans' (by rw [dense_offAxis.closure_eq]; simp)) hr

/-- The metric of a bifold is non-degenerate and symmetric in every chart. -/
theorem det_pos {S : Set (Coord 3)} {A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S}
    (g : BifoldMetric A) (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) :
    0 < (g.gram i x).det ∧ (g.gram i x)ᵀ = g.gram i x :=
  ⟨(g.posDef_gram i x hx).det_pos, by simpa using (g.posDef_gram i x hx).isHermitian.eq⟩

/-- A metric of space without singular points is continuous. -/
theorem continuousOn_gram (g : BifoldMetric (smoothAtlas 3)) (a b : Fin 3) :
    ContinuousOn (fun x => g.gram () x a b) univ :=
  (g.contDiffOn_gram () a b).continuousOn

/-- A metric on the singular line takes one value on each orbit of the half turn. -/
theorem gram_turn (g : BifoldMetric lineAtlas) :
    g.gram () (pt 0 1 0) 0 0 = g.gram () (pt 0 (-1) 0) 0 0 := by
  have hl : lineAtlas.IsLift () () univ (signAct turn) :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
      contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn),
      fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩
  have := congrFun (congrFun (g.gram_lift () () univ _ hl (pt 0 1 0) (mem_univ _)) 0) 0
  rw [jacobian_turn, signAct_turn] at this
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this.symm

/-- A metric measures each tangent vector of `M` off the singular set in one way, in whatever
chart and at whatever preimage it is read: so it is a Riemannian metric there. -/
theorem length_chart_independent {n : ℕ} {S : Set (Coord n)}
    {A : BifoldAtlas n 𝓘(ℝ, Coord n) (Coord n) S} (g : BifoldMetric A) {i j : A.Index}
    {x y : Coord n} (hx : x ∈ A.domain i) (hy : A.IsRegularPoint j y)
    (he : A.chart i x = A.chart j y) {v w : Coord n}
    (hv : mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (A.chart i) x v =
      mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (A.chart j) y w) :
    ⇑v ⬝ᵥ g.gram i x *ᵥ ⇑v = ⇑w ⬝ᵥ g.gram j y *ᵥ ⇑w :=
  GaugeAnalysis.BifoldCone.gram_eq_of_mfderiv_eq g hx hy he hv

/-- For every metric of the singular line, the line is orthogonal to its normal discs. -/
theorem gram_edge_orthogonal (g : BifoldMetric lineAtlas) (t : ℝ) :
    g.gram () (pt t 0 0) 0 1 = 0 ∧ g.gram () (pt t 0 0) 0 2 = 0 := by
  constructor <;>
    exact GaugeAnalysis.BifoldCone.gram_eq_zero_of_sign_ne g (mem_univ _)
      ((mem_signGroup_edge).2 (Or.inr rfl))
      (by rw [signAct_turn]; exact coord_ext fun k => by fin_cases k <;> simp)
      (by decide)

/-- **Cone angle `π`.**  In the metric of the singular line a circle of radius `ρ` about the line
is covered once by half a turn in the chart, so its length is `πρ`, half that of a circle in a
smooth metric. -/
theorem lineMetric_coneAngle {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    InjOn (fun θ => lineAtlas.chart () (GaugeAnalysis.BifoldCone.circlePath t ρ θ)) (Ico 0 Real.pi) ∧
      (∀ θ, lineAtlas.chart () (GaugeAnalysis.BifoldCone.circlePath t ρ (θ + Real.pi)) =
        lineAtlas.chart () (GaugeAnalysis.BifoldCone.circlePath t ρ θ)) ∧
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sqrt (⇑(deriv (GaugeAnalysis.BifoldCone.circlePath t ρ) θ) ⬝ᵥ
          lineMetric.gram () (GaugeAnalysis.BifoldCone.circlePath t ρ θ) *ᵥ
            ⇑(deriv (GaugeAnalysis.BifoldCone.circlePath t ρ) θ)) = Real.pi * ρ :=
  ⟨GaugeAnalysis.BifoldCone.injOn_chart_circlePath (A := lineAtlas) rfl (fun _ => mem_univ _) hρ,
    GaugeAnalysis.BifoldCone.chart_circlePath_pi (A := lineAtlas) rfl (fun _ => mem_univ _),
    GaugeAnalysis.BifoldCone.circle_length_flat (A := lineAtlas) (fun _ => mem_univ _) lineMetric
      hρ.le fun _ _ => rfl⟩

/-- A metric of the singular line is no metric of the smooth space beneath it pulled back by the
chart, which is degenerate on the line. -/
theorem gram_not_pullback (g : BifoldMetric lineAtlas) (t : ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    g.gram () (pt t 0 0) ≠
      (jacobian (lineAtlas.chart ()) (pt t 0 0))ᵀ * G * jacobian (lineAtlas.chart ()) (pt t 0 0) :=
  GaugeAnalysis.BifoldCone.gram_ne_pullback g (mem_univ _)
    (fun h => (isFree_edge_iff _).1 h ⟨by simp, by simp⟩)
    (contDiff_square.differentiable (by simp) _) G

/-- Vertices and tetrahedral points have metrics, and the chart's own flat one will do. -/
theorem exists_cornerMetric (m : ℕ) (hm : m + 1 ≤ 4) :
    ∃ g : BifoldMetric (cornerAtlas m hm), g.gram () 0 = 1 :=
  haveI : Subsingleton (cornerAtlas m hm).Index := inferInstanceAs (Subsingleton Unit)
  GaugeAnalysis.BifoldCone.exists_flatMetric.imp fun _ h => h () 0

/-- An orbifold metric is smooth on the singular line as well: multiplying the flat one by
`1 + ρ`, a positive function of the orbit that is smooth only off the line, gives none. -/
theorem not_exists_metric_radial_factor :
    ¬ ∃ g : BifoldMetric lineAtlas,
      ∀ x, g.gram () x = (1 + √(x 1 ^ 2 + x 2 ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  fun ⟨g, h⟩ => GaugeAnalysis.BifoldCone.not_gram_eq_one_add_radius (mem_univ _) g fun x _ => h x

/-- No finite order of differentiability is enough: the flat metric times `1 + ρ ^ (2 * m + 1)`,
which has `2 * m` continuous derivatives on the line, is no metric either. -/
theorem not_exists_metric_odd_radial_factor (m : ℕ) :
    ¬ ∃ g : BifoldMetric lineAtlas, ∀ x,
      g.gram () x = (1 + √(x 1 ^ 2 + x 2 ^ 2) ^ (2 * m + 1)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rintro ⟨g, h⟩
  refine Real.not_contDiffAt_pow_mul_abs_pow 0 m ?_
  have hg : ContDiff ℝ ∞ fun x => g.gram () x 0 0 := contDiffOn_univ.1 (g.contDiffOn_gram () 0 0)
  have hp : ContDiff ℝ ∞ fun t : ℝ => g.gram () (pt 0 t 0) 0 0 - 1 := by
    refine (hg.comp (contDiff_euclidean.2 fun k => ?_)).sub contDiff_const
    fin_cases k
    exacts [contDiff_const, contDiff_id, contDiff_const]
  refine hp.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [h, Real.sqrt_sq_eq_abs]

/-- Off the singular set the smooth structure is that of the manifold: with no singular set, a
homeomorphism of space with one continuous derivative is the chart of no atlas. -/
theorem not_exists_once_differentiable_chart :
    ¬ ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) (∅ : Set (Coord 3))) (i : A.Index),
      A.domain i = univ ∧ A.chart i = fun x => pt (x 0 + x 0 * |x 0|) (x 1) (x 2) :=
  fun ⟨_, _, hd, hc⟩ =>
    GaugeAnalysis.BifoldCone.not_chart_eq_addMulAbs (hd ▸ mem_univ _) fun x _ => congrFun hc x

/-- A finite order is not enough there either: with no singular set, a homeomorphism of space with
`2 * m + 1` continuous derivatives and no more is the chart of no atlas. -/
theorem not_exists_chart_finite_order (m : ℕ) :
    ¬ ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) (∅ : Set (Coord 3))) (i : A.Index),
      A.domain i = univ ∧
        A.chart i = fun x => pt (x 0 + x 0 * |x 0| ^ (2 * m + 1)) (x 1) (x 2) := by
  rintro ⟨A, i, hd, hc⟩
  let p : ℝ → Coord 3 := fun t => pt t 0 0
  have hp : ContDiff ℝ ∞ p := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [contDiff_id, contDiff_const, contDiff_const]
  have hm : p 0 ∈ A.domain i := hd ▸ mem_univ _
  have hf : IsFree (A.axes i) (p 0) := not_not.1 fun hn => ((A.chart_mem_iff i _ hm).2 hn).elim
  have hu : ContDiffAt ℝ ∞ (fun t : ℝ => A.chart i (p t) 0) 0 :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := 0)).contDiffAt.comp
      (0 : ℝ) ((contMDiffAt_iff_contDiffAt.1 (A.contMDiffAt_chart i _ hm hf)).comp (0 : ℝ)
        hp.contDiffAt)
  refine Real.not_contDiffAt_pow_mul_abs_pow 1 m ((hu.sub contDiffAt_id).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  simp [hc, p]

end BifoldSanity

end InstantonWeb

end
