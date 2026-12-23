import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Canon.Geometry.Hyperbolic.StraightenedMap

namespace Given_feabb7fa

namespace GivenExample

def target : Prop :=
    ∃ (N : TopCat.{0})
      (M : TopCat.{0})
      (n : Nat)
      (T : TopCat.OneVertexTriangulation.{0} N)
      (U : Hyperboloid.Uniformization.{0} n M)
      (f : Quiver.Hom.{0, 1} N M),
      Nontrivial.{0} ↑N ∧
      Nontrivial.{0} ↑M ∧
      LE.le.{0} 2 n ∧
      Nonempty.{1} (TopCat.OneVertexTriangulation.GeodesicLoopData.{0} T U f)

end GivenExample

namespace GivenExample
namespace Sol

open Hyperboloid
open scoped Matrix
open CategoryTheory Opposite

noncomputable section

/-- The boost matrix with `e^ℓ = 2^k`. -/
def mat (k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![((2:ℝ)^k + (2:ℝ)^(-k))/2, ((2:ℝ)^k - (2:ℝ)^(-k))/2, 0;
     ((2:ℝ)^k - (2:ℝ)^(-k))/2, ((2:ℝ)^k + (2:ℝ)^(-k))/2, 0;
     0, 0, 1]

theorem lorentz_apply (v : Fin 3 → ℝ) :
    lorentzForm 2 v = -(v 0 * v 0) + v 1 * v 1 + v 2 * v 2 := by
  simp [lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]

theorem mat_mulVec_zero (k : ℤ) (v : Fin 3 → ℝ) :
    (mat k *ᵥ v) 0 = ((2:ℝ)^k * (v 0 + v 1) + (2:ℝ)^(-k) * (v 0 - v 1))/2 := by
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem mat_mulVec_one (k : ℤ) (v : Fin 3 → ℝ) :
    (mat k *ᵥ v) 1 = ((2:ℝ)^k * (v 0 + v 1) - (2:ℝ)^(-k) * (v 0 - v 1))/2 := by
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem mat_mulVec_two (k : ℤ) (v : Fin 3 → ℝ) :
    (mat k *ᵥ v) 2 = v 2 := by
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem two_zpow_mul_neg (k : ℤ) : (2:ℝ)^k * (2:ℝ)^(-k) = 1 := by
  rw [← zpow_add₀ (two_ne_zero), add_neg_cancel, zpow_zero]

theorem vec_ext {v w : Fin 3 → ℝ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem mat_zero_mulVec (v : Fin 3 → ℝ) : mat 0 *ᵥ v = v := by
  apply vec_ext
  · rw [mat_mulVec_zero]
    simp
  · rw [mat_mulVec_one]
    simp
  · rw [mat_mulVec_two]

theorem mat_add_mulVec (k l : ℤ) (v : Fin 3 → ℝ) :
    mat (k + l) *ᵥ v = mat k *ᵥ (mat l *ᵥ v) := by
  have h1 : (2:ℝ)^(k + l) = (2:ℝ)^k * (2:ℝ)^l := zpow_add₀ two_ne_zero k l
  have h2 : (2:ℝ)^(-(k + l)) = (2:ℝ)^(-k) * (2:ℝ)^(-l) := by
    rw [neg_add, zpow_add₀ two_ne_zero]
  apply vec_ext
  · simp only [mat_mulVec_zero, mat_mulVec_one, h1, h2]
    ring
  · simp only [mat_mulVec_zero, mat_mulVec_one, h1, h2]
    ring
  · simp only [mat_mulVec_two]

theorem lorentz_mat (k : ℤ) (v : Fin 3 → ℝ) :
    lorentzForm 2 (mat k *ᵥ v : Fin 3 → ℝ) = lorentzForm 2 v := by
  have h := two_zpow_mul_neg k
  simp only [lorentz_apply, mat_mulVec_zero, mat_mulVec_one, mat_mulVec_two]
  linear_combination (-(v 0 * v 0) + v 1 * v 1) * h

theorem sheet_bounds {v : Fin 3 → ℝ} (hv : v ∈ sheet 2) :
    0 < v 0 + v 1 ∧ 0 < v 0 - v 1 := by
  obtain ⟨h1, h2⟩ := hv
  rw [lorentz_apply] at h1
  have h3 : v 1 ^ 2 < v 0 ^ 2 := by nlinarith [mul_self_nonneg (v 2)]
  have h4 := abs_lt_of_sq_lt_sq' h3 h2.le
  constructor <;> linarith [h4.1, h4.2]

theorem mat_mem_sheet (k : ℤ) {v : Fin 3 → ℝ} (hv : v ∈ sheet 2) :
    mat k *ᵥ v ∈ sheet 2 := by
  refine ⟨?_, ?_⟩
  · rw [lorentz_mat]
    exact hv.1
  · rw [mat_mulVec_zero]
    obtain ⟨h1, h2⟩ := sheet_bounds hv
    have h3 : (0:ℝ) < (2:ℝ)^k := zpow_pos two_pos k
    have h4 : (0:ℝ) < (2:ℝ)^(-k) := zpow_pos two_pos (-k)
    positivity

/-- The action of `ℤ` on the hyperboloid by the powers of the boost. -/
instance instVAdd : VAdd ℤ (sheet 2) :=
  ⟨fun k x => ⟨mat k *ᵥ x.1, mat_mem_sheet k x.2⟩⟩

theorem vadd_val (k : ℤ) (x : sheet 2) :
    ((k +ᵥ x : sheet 2) : Fin 3 → ℝ) = mat k *ᵥ x.1 := rfl

instance instAddAction : AddAction ℤ (sheet 2) where
  zero_vadd x := Subtype.ext (mat_zero_mulVec x.1)
  add_vadd k l x := Subtype.ext (mat_add_mulVec k l x.1)

theorem continuous_vadd (k : ℤ) : Continuous (fun x : sheet 2 => k +ᵥ x) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  have h0 : Continuous fun x : sheet 2 => (x : Fin 3 → ℝ) 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous fun x : sheet 2 => (x : Fin 3 → ℝ) 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h2 : Continuous fun x : sheet 2 => (x : Fin 3 → ℝ) 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  have key : ∀ i : Fin 3, Continuous fun x : sheet 2 => (mat k *ᵥ (x : Fin 3 → ℝ)) i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, mat_mulVec_zero]
      exact ((continuous_const.mul (h0.add h1)).add
        (continuous_const.mul (h0.sub h1))).div_const 2
    · simp only [Fin.mk_one, mat_mulVec_one]
      exact ((continuous_const.mul (h0.add h1)).sub
        (continuous_const.mul (h0.sub h1))).div_const 2
    · simp only [Fin.reduceFinMk, mat_mulVec_two]
      exact h2
  exact key i

instance instContinuousConstVAdd : ContinuousConstVAdd ℤ (sheet 2) := ⟨continuous_vadd⟩

/-- The light-cone coordinate `x₀ + x₁`. -/
def ucoord (x : sheet 2) : ℝ := x.1 0 + x.1 1

theorem ucoord_pos (x : sheet 2) : 0 < ucoord x := (sheet_bounds x.2).1

theorem ucoord_vadd (k : ℤ) (x : sheet 2) : ucoord (k +ᵥ x) = (2:ℝ)^k * ucoord x := by
  simp only [ucoord, vadd_val, mat_mulVec_zero, mat_mulVec_one]
  ring

theorem continuous_ucoord : Continuous ucoord :=
  ((continuous_apply 0).comp continuous_subtype_val).add
    ((continuous_apply 1).comp continuous_subtype_val)

theorem disjoint_nhds (e : sheet 2) :
    ∃ U ∈ nhds e, ∀ k : ℤ, ((fun x : sheet 2 => k +ᵥ x) '' U ∩ U).Nonempty → k = 0 := by
  have he : 0 < ucoord e := ucoord_pos e
  refine ⟨{y | 2/3 * ucoord e < ucoord y ∧ ucoord y < 4/3 * ucoord e}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const continuous_ucoord).inter
        (isOpen_lt continuous_ucoord continuous_const)
    · constructor <;> linarith
  · rintro k ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, hz1, hz2⟩
    rw [ucoord_vadd] at hz1 hz2
    have hy : 0 < ucoord y := ucoord_pos y
    have h1 : (2:ℝ)^k < 2 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have h2 : 1/2 < (2:ℝ)^k := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    by_contra hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have h3 : (2:ℝ)^k ≤ (2:ℝ)^(-1:ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      norm_num at h3
      linarith
    · have h3 : (2:ℝ)^(1:ℤ) ≤ (2:ℝ)^k := zpow_le_zpow_right₀ one_le_two (by omega)
      norm_num at h3
      linarith

theorem isAQCM :
    IsAddQuotientCoveringMap (Quotient.mk (AddAction.orbitRel ℤ (sheet 2))) ℤ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstVAdd := instContinuousConstVAdd
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint := disjoint_nhds

/-- The hyperbolic cylinder `H² / ⟨g⟩`. -/
def M : TopCat.{0} := TopCat.of (Quotient (AddAction.orbitRel ℤ (sheet 2)))

/-- The quotient map. -/
def cover : C(sheet 2, M) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem cover_vadd (k : ℤ) (z : sheet 2) : cover (k +ᵥ z) = cover z :=
  Quotient.sound ⟨k, rfl⟩

theorem cover_exists_deck (x y : sheet 2) (h : cover x = cover y) :
    ∃ (g : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) (φ : sheet 2 → sheet 2),
      (∀ v, lorentzForm 2 (g *ᵥ v) = lorentzForm 2 v) ∧
      (∀ z, (φ z : Fin (2 + 1) → ℝ) = g *ᵥ z) ∧ φ x = y ∧ cover ∘ φ = cover := by
  obtain ⟨k, hk⟩ := Quotient.exact h
  refine ⟨mat (-k), fun z => (-k) +ᵥ z, lorentz_mat (-k), fun z => rfl, ?_, ?_⟩
  · change (-k) +ᵥ x = y
    rw [← hk]
    exact neg_vadd_vadd k y
  · funext z
    exact cover_vadd (-k) z

/-- The uniformization of the hyperbolic cylinder. -/
def U : Uniformization 2 M where
  cover := cover
  isCoveringMap := isAQCM.isCoveringMap
  surjective := Quotient.mk_surjective
  exists_deck := cover_exists_deck

/-- `t` is one of the two endpoints of the 1-simplex. -/
def IsVtx (t : stdSimplex ℝ (Fin 2)) : Prop := t 0 = 0 ∨ t 1 = 0

theorem loopRel_equiv :
    Equivalence (fun a b : stdSimplex ℝ (Fin 2) => a = b ∨ (IsVtx a ∧ IsVtx b)) := by
  refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
  · rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  · rintro a b c (rfl | h1) h2
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr ⟨h1.1, h2.2⟩

/-- The relation gluing the two endpoints. -/
def loopSetoid : Setoid (stdSimplex ℝ (Fin 2)) :=
  ⟨fun a b => a = b ∨ (IsVtx a ∧ IsVtx b), loopRel_equiv⟩

/-- The circle: the 1-simplex with its endpoints glued. -/
def N : TopCat.{0} := TopCat.of (Quotient loopSetoid)

/-- The quotient map, i.e. the loop. -/
def q : C(stdSimplex ℝ (Fin 2), N) := ⟨Quotient.mk loopSetoid, continuous_quotient_mk'⟩

/-- The vertex of the circle. -/
def vtx : N := q (stdSimplex.vertex 0)

theorem q_eq_iff (a b : stdSimplex ℝ (Fin 2)) : q a = q b ↔ (a = b ∨ (IsVtx a ∧ IsVtx b)) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem isVtx_vertex (j : Fin 2) : IsVtx (stdSimplex.vertex j) := by
  fin_cases j
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

theorem q_vertex (j : Fin 2) : q (stdSimplex.vertex j) = vtx :=
  (q_eq_iff _ _).2 (Or.inr ⟨isVtx_vertex j, isVtx_vertex 0⟩)

theorem q_of_isVtx {t : stdSimplex ℝ (Fin 2)} (ht : IsVtx t) : q t = vtx :=
  (q_eq_iff _ _).2 (Or.inr ⟨ht, isVtx_vertex 0⟩)

theorem not_isVtx_of_pos {t : stdSimplex ℝ (Fin 2)} (ht : ∀ j, 0 < t j) : ¬ IsVtx t := by
  rintro (h | h)
  · exact (ht 0).ne' h
  · exact (ht 1).ne' h

theorem pos_of_not_isVtx {t : stdSimplex ℝ (Fin 2)} (ht : ¬ IsVtx t) : ∀ j, 0 < t j := by
  intro j
  refine lt_of_le_of_ne (stdSimplex.zero_le t j) ?_
  intro h
  fin_cases j
  · exact ht (Or.inl h.symm)
  · exact ht (Or.inr h.symm)

/-- The `0`-simplex. -/
def s0 : (TopCat.toSSet.obj N).obj (op (SimplexCategory.mk 0)) :=
  (N.toSSetObjEquiv (op (SimplexCategory.mk 0))).symm (ContinuousMap.const _ vtx)

/-- The `1`-simplex. -/
def s1 : (TopCat.toSSet.obj N).obj (op (SimplexCategory.mk 1)) :=
  (N.toSSetObjEquiv (op (SimplexCategory.mk 1))).symm q

/-- The simplices of the triangulation. -/
def simplices : ∀ k : ℕ, Set ((TopCat.toSSet.obj N).obj (op (SimplexCategory.mk k)))
  | 0 => {s0}
  | 1 => {s1}
  | _ + 2 => ∅

theorem simplices_finite (k : ℕ) : (simplices k).Finite := by
  match k with
  | 0 => exact Set.finite_singleton _
  | 1 => exact Set.finite_singleton _
  | _ + 2 => exact Set.finite_empty

theorem simplices_eq_empty (k : ℕ) (hk : 2 < k) : simplices k = ∅ := by
  match k, hk with
  | k + 3, _ => rfl

theorem simplices_δ_mem (k : ℕ)
    (σ : (TopCat.toSSet.obj N).obj (op (SimplexCategory.mk (k + 1))))
    (hσ : σ ∈ simplices (k + 1)) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj N).δ i σ ∈ simplices k := by
  match k, σ, hσ, i with
  | 0, σ, hσ, i =>
    obtain rfl : σ = s1 := hσ
    change _ = s0
    apply (N.toSSetObjEquiv _).injective
    refine ContinuousMap.ext fun (t : stdSimplex ℝ (Fin 1)) => ?_
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    change q (stdSimplex.map _ (stdSimplex.vertex 0)) = vtx
    rw [stdSimplex.map_vertex]
    exact q_vertex _
  | k + 1, σ, hσ, i => exact hσ.elim

theorem simplices_vertex_eq (k : ℕ) (σ : (TopCat.toSSet.obj N).obj (op (SimplexCategory.mk k)))
    (hσ : σ ∈ simplices k) (i : Fin (k + 1)) :
    N.toSSetObjEquiv (op (SimplexCategory.mk k)) σ (stdSimplex.vertex i) = vtx := by
  match k, σ, hσ, i with
  | 0, σ, hσ, i =>
    obtain rfl : σ = s0 := hσ
    rfl
  | 1, σ, hσ, i =>
    obtain rfl : σ = s1 := hσ
    exact q_vertex i
  | k + 2, σ, hσ, i => exact hσ.elim

theorem simplices_existsUnique_cell (x : N) :
    ∃! p : Σ k : ℕ, (TopCat.toSSet.obj N).obj (op (SimplexCategory.mk k)) ×
        stdSimplex ℝ (Fin (k + 1)),
      p.2.1 ∈ simplices p.1 ∧ (∀ j, 0 < p.2.2 j) ∧
        N.toSSetObjEquiv (op (SimplexCategory.mk p.1)) p.2.1 p.2.2 = x := by
  obtain ⟨t, rfl⟩ : ∃ t, q t = x := Quotient.exists_rep x
  by_cases ht : IsVtx t
  · refine ⟨⟨0, s0, stdSimplex.vertex 0⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro j
      fin_cases j
      simp
    · exact (q_of_isVtx ht).symm
    · rintro ⟨k, σ, t'⟩ ⟨h1, h2, h3⟩
      match k, σ, t', h1, h2, h3 with
      | 0, σ, t', h1, h2, h3 =>
        obtain rfl : σ = s0 := h1
        obtain rfl : t' = stdSimplex.vertex 0 :=
          @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ t' (stdSimplex.vertex 0)
        rfl
      | 1, σ, t', h1, h2, h3 =>
        obtain rfl : σ = s1 := h1
        exfalso
        rcases (q_eq_iff _ _).1 h3 with rfl | h
        · exact not_isVtx_of_pos h2 ht
        · exact not_isVtx_of_pos h2 h.1
      | k + 2, σ, t', h1, h2, h3 => exact h1.elim
  · refine ⟨⟨1, s1, t⟩, ⟨rfl, pos_of_not_isVtx ht, rfl⟩, ?_⟩
    rintro ⟨k, σ, t'⟩ ⟨h1, h2, h3⟩
    match k, σ, t', h1, h2, h3 with
    | 0, σ, t', h1, h2, h3 =>
      obtain rfl : σ = s0 := h1
      exfalso
      rcases (q_eq_iff _ _).1 h3 with rfl | h
      · exact ht (isVtx_vertex 0)
      · exact ht h.2
    | 1, σ, t', h1, h2, h3 =>
      obtain rfl : σ = s1 := h1
      rcases (q_eq_iff _ _).1 h3 with rfl | h
      · rfl
      · exact (ht h.2).elim
    | k + 2, σ, t', h1, h2, h3 => exact h1.elim

/-- The one-vertex triangulation of the circle. -/
def T : N.OneVertexTriangulation where
  simplices := simplices
  finite_simplices := simplices_finite
  simplices_eq_empty := simplices_eq_empty
  δ_mem := simplices_δ_mem
  existsUnique_cell := simplices_existsUnique_cell
  vertex := vtx
  vertex_eq := simplices_vertex_eq

/-- The base point `(1, 0, 0)`. -/
def basePt : sheet 2 := ⟨![1, 0, 0], by
  refine ⟨?_, ?_⟩
  · rw [lorentz_apply]
    change -((1 : ℝ) * 1) + (0 : ℝ) * 0 + (0 : ℝ) * 0 = -1
    norm_num
  · change (0 : ℝ) < 1
    norm_num⟩

/-- Its translate. -/
def nextPt : sheet 2 := (1 : ℤ) +ᵥ basePt

/-- The lift of the loop: the straight segment from `basePt` to `nextPt`. -/
def lift : C(stdSimplex ℝ (Fin 2), sheet 2) := straightSimplex ![basePt, nextPt]

theorem straightSimplex_vertex {n k : ℕ} (v : Fin (k + 1) → sheet n) (i : Fin (k + 1)) :
    straightSimplex v (stdSimplex.vertex i) = v i := by
  apply Subtype.ext
  change (√(-lorentzForm n
      (∑ j, (stdSimplex.vertex (S := ℝ) i) j • (v j : Fin (n + 1) → ℝ))))⁻¹ •
        ∑ j, (stdSimplex.vertex (S := ℝ) i) j • (v j : Fin (n + 1) → ℝ) =
      (v i : Fin (n + 1) → ℝ)
  have h : ∑ j, (stdSimplex.vertex (S := ℝ) i) j • (v j : Fin (n + 1) → ℝ) = v i := by
    simp [Pi.single_apply]
  rw [h, (v i).2.1]
  simp

theorem lift_vertex_zero : lift (stdSimplex.vertex 0) = basePt :=
  straightSimplex_vertex ![basePt, nextPt] 0

theorem lift_vertex_one : lift (stdSimplex.vertex 1) = nextPt :=
  straightSimplex_vertex ![basePt, nextPt] 1

theorem lift_eq : lift = straightSimplex fun i => lift (stdSimplex.vertex i) :=
  congrArg straightSimplex (funext fun i => (straightSimplex_vertex ![basePt, nextPt] i).symm)

theorem isVtx_cases {t : stdSimplex ℝ (Fin 2)} (ht : IsVtx t) :
    t = stdSimplex.vertex 0 ∨ t = stdSimplex.vertex 1 := by
  have hsum := stdSimplex.add_eq_one t
  rcases ht with h | h
  · right
    apply stdSimplex.ext
    funext j
    fin_cases j
    · simpa using h
    · simp
      linarith
  · left
    apply stdSimplex.ext
    funext j
    fin_cases j
    · simp
      linarith
    · simpa using h

theorem cover_lift_of_isVtx {t : stdSimplex ℝ (Fin 2)} (ht : IsVtx t) :
    cover (lift t) = cover basePt := by
  rcases isVtx_cases ht with rfl | rfl
  · rw [lift_vertex_zero]
  · rw [lift_vertex_one]
    exact cover_vadd 1 basePt

theorem cover_lift_wd (a b : stdSimplex ℝ (Fin 2)) (h : loopSetoid.r a b) :
    cover (lift a) = cover (lift b) := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · rw [cover_lift_of_isVtx ha, cover_lift_of_isVtx hb]

/-- The map from the circle onto the closed geodesic, as a function. -/
def fFun : N → M := Quotient.lift (fun t => cover (lift t)) cover_lift_wd

theorem continuous_fFun : Continuous fFun :=
  Continuous.quotient_lift (cover.continuous.comp lift.continuous) cover_lift_wd

/-- The map from the circle onto the closed geodesic. -/
def f : N ⟶ M := TopCat.ofHom ⟨fFun, continuous_fFun⟩

theorem deck_lift_eq :
    (1 : ℤ) +ᵥ lift (stdSimplex.vertex 0) = lift (stdSimplex.vertex 1) := by
  rw [lift_vertex_zero, lift_vertex_one]
  rfl

theorem axial' :
    mat 1 *ᵥ (basePt : Fin 3 → ℝ) ≠ (basePt : Fin 3 → ℝ) ∧
    mat 1 *ᵥ (mat 1 *ᵥ (basePt : Fin 3 → ℝ)) ≠ (basePt : Fin 3 → ℝ) ∧
    ∃ a b : ℝ, mat 1 *ᵥ (mat 1 *ᵥ (basePt : Fin 3 → ℝ)) =
      a • (basePt : Fin 3 → ℝ) + b • (mat 1 *ᵥ (basePt : Fin 3 → ℝ)) := by
  have hb0 : (basePt : Fin 3 → ℝ) 0 = 1 := rfl
  have hb1 : (basePt : Fin 3 → ℝ) 1 = 0 := rfl
  have hb2 : (basePt : Fin 3 → ℝ) 2 = 0 := rfl
  refine ⟨?_, ?_, -1, 5/2, ?_⟩
  · intro h
    have h' := congrFun h 1
    rw [mat_mulVec_one, hb0, hb1] at h'
    norm_num at h'
  · intro h
    have h' := congrFun h 1
    rw [mat_mulVec_one, mat_mulVec_zero, mat_mulVec_one, hb0, hb1] at h'
    norm_num at h'
  · apply vec_ext
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mat_mulVec_zero, mat_mulVec_one,
        hb0, hb1]
      norm_num
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mat_mulVec_zero, mat_mulVec_one,
        hb0, hb1]
      norm_num
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mat_mulVec_two, hb2]
      norm_num

theorem axial :
    IsAxialTranslation (mat 1) ((lift (stdSimplex.vertex 0) : sheet 2) : Fin 3 → ℝ) := by
  rw [lift_vertex_zero]
  exact axial'

/-- The geodesic loop data. -/
def data : TopCat.OneVertexTriangulation.GeodesicLoopData T U f where
  loop := s1
  loop_mem := Set.mem_singleton s1
  lift := lift
  cover_lift := fun _ => rfl
  lift_eq_straightSimplex := lift_eq
  deck := fun z => (1 : ℤ) +ᵥ z
  deckMatrix := mat 1
  deckMatrix_isometry := lorentz_mat 1
  deck_apply := fun _ => rfl
  cover_deck := cover_vadd 1
  deck_lift := deck_lift_eq
  isAxialTranslation := axial

/-- An interior point of the 1-simplex. -/
def midPt : stdSimplex ℝ (Fin 2) :=
  ⟨![1/2, 1/2], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩⟩

theorem nontrivial_N : Nontrivial N := by
  refine ⟨⟨q (stdSimplex.vertex 0), q midPt, ?_⟩⟩
  intro h
  have h1 : ¬ IsVtx midPt := by
    rintro (h | h)
    · have h' : (1/2 : ℝ) = 0 := h
      norm_num at h'
    · have h' : (1/2 : ℝ) = 0 := h
      norm_num at h'
  rcases (q_eq_iff _ _).1 h with h | h
  · exact h1 (h ▸ isVtx_vertex 0)
  · exact h1 h.2

/-- A point of the hyperboloid off the axis. -/
def offPt : sheet 2 := ⟨![5/4, 0, 3/4], by
  refine ⟨?_, ?_⟩
  · rw [lorentz_apply]
    change -((5/4 : ℝ) * (5/4)) + (0 : ℝ) * 0 + (3/4) * (3/4) = -1
    norm_num
  · change (0 : ℝ) < 5/4
    norm_num⟩

theorem nontrivial_M : Nontrivial M := by
  refine ⟨⟨cover basePt, cover offPt, ?_⟩⟩
  intro h
  obtain ⟨k, hk⟩ := Quotient.exact h
  have h1 : ((k +ᵥ offPt : sheet 2) : Fin 3 → ℝ) 2 = (basePt : Fin 3 → ℝ) 2 := by
    rw [← hk]
  rw [vadd_val, mat_mulVec_two] at h1
  have h2 : (3/4 : ℝ) = 0 := h1
  norm_num at h2

end

end Sol

theorem solution : GivenExample.target :=
  ⟨Sol.N, Sol.M, 2, Sol.T, Sol.U, Sol.f, Sol.nontrivial_N, Sol.nontrivial_M, le_refl 2,
    ⟨Sol.data⟩⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for `GeodesicLoopData`, written out
explicitly as a witness. -/
theorem example_GeodesicLoopData : Nonempty (GivenExample.Sol.T.GeodesicLoopData GivenExample.Sol.U GivenExample.Sol.f) :=
  Nonempty.intro GivenExample.Sol.data

end Given_feabb7fa

noncomputable section

open CategoryTheory Simplicial Opposite Hyperboloid TopCat EuclideanGeometry Filter Topology
open scoped Matrix

universe u

namespace StraightenedMapSanity

/-- `Hⁿ` with its trivial uniformization, `cover = id`. -/
def trivialUniformization (n : ℕ) : Uniformization n (TopCat.of (sheet n)) where
  cover := ContinuousMap.id _
  isCoveringMap x := IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PUnit.{1})
    ⟨inferInstance, Set.univ, Set.mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩
  surjective y := ⟨y, rfl⟩
  exists_deck x y h := ⟨1, id, fun v => by rw [Matrix.one_mulVec],
    fun z => (Matrix.one_mulVec _).symm, h, rfl⟩

/-- The circle `ℝ/ℤ`. -/
abbrev circle : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))

/-- The vertex `0` of the circle, as a singular `0`-simplex. -/
def circleVertex : (toSSet.obj circle) _⦋0⦌ :=
  (circle.toSSetObjEquiv _).symm (ContinuousMap.const _ 0)

/-- The edge `t ↦ t₁ mod 1` of the circle. -/
def circleEdgeMap : C(stdSimplex ℝ (Fin 2), circle) :=
  ⟨fun t => ((t 1 : ℝ) : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The edge of the circle, as a singular `1`-simplex. -/
def circleEdge : (toSSet.obj circle) _⦋1⦌ := (circle.toSSetObjEquiv _).symm circleEdgeMap

/-- The simplices of the one-vertex triangulation of the circle. -/
def circleSimplices (k : ℕ) : Set ((toSSet.obj circle) _⦋k⦌) :=
  match k with
  | 0 => {circleVertex}
  | 1 => {circleEdge}
  | _ + 2 => ∅

theorem straightSimplex_const {n k : ℕ} (w : sheet n) (t : stdSimplex ℝ (Fin (k + 1))) :
    straightSimplex (fun _ => w) t = w := by
  apply Subtype.ext
  have hs : ∑ i, t i • (w : Fin (n + 1) → ℝ) = w := by
    rw [← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]
  change (√(-lorentzForm n (∑ i, t i • (w : Fin (n + 1) → ℝ))))⁻¹ •
      ∑ i, t i • (w : Fin (n + 1) → ℝ) = w
  rw [hs, w.2.1, neg_neg, Real.sqrt_one, inv_one, one_smul]

theorem straightenSimplex_apply_of_injective {n : ℕ} {M : TopCat.{u}} (U : Uniformization n M)
    (hU : Function.Injective U.cover) {k : ℕ} (τ : (toSSet.obj M) _⦋k⦌) (y : M)
    (hτ : ∀ i, M.toSSetObjEquiv _ τ (stdSimplex.vertex i) = y) (t : stdSimplex ℝ (Fin (k + 1))) :
    M.toSSetObjEquiv _ (U.straightenSimplex τ) t = y := by
  have key : ∀ (e : sheet n) (hex : ∃ F : C(stdSimplex ℝ (Fin (k + 1)), sheet n),
      F (stdSimplex.vertex 0) = e ∧ ⇑U.cover ∘ ⇑F = ⇑(M.toSSetObjEquiv _ τ)),
      U.cover (straightSimplex (fun i => hex.choose (stdSimplex.vertex i)) t) = y := by
    intro e hex
    have hL (i : Fin (k + 1)) : U.cover (hex.choose (stdSimplex.vertex i)) = y := by
      rw [← hτ i]
      exact congrFun hex.choose_spec.2 _
    rw [show (fun i => hex.choose (stdSimplex.vertex i)) =
        fun _ => hex.choose (stdSimplex.vertex 0) from
      funext fun i => hU ((hL i).trans (hL 0).symm), straightSimplex_const, hL 0]
  simp only [Uniformization.straightenSimplex, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  exact key _ _

theorem toSSetObjEquiv_map_app {N M : TopCat.{u}} (f : N ⟶ M) {k : ℕ}
    (σ : (toSSet.obj N) _⦋k⦌) (z : stdSimplex ℝ (Fin (k + 1))) :
    M.toSSetObjEquiv _ ((toSSet.map f).app _ σ) z = f (N.toSSetObjEquiv _ σ z) :=
  rfl

theorem stdSimplexEquivIcc_symm_one_coord (y : Set.Icc (0 : ℝ) 1) :
    (stdSimplexEquivIcc ℝ).symm y 1 = y :=
  rfl

theorem stdSimplexEquivIcc_symm_zero_coord (y : Set.Icc (0 : ℝ) 1) :
    (stdSimplexEquivIcc ℝ).symm y 0 = 1 - y :=
  rfl

theorem addCircle_coe_fract (s : ℝ) :
    ((Int.fract s : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) := by
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨⌊s⌋, ?_⟩)
  rw [Int.fract, zsmul_eq_mul, mul_one]
  ring

theorem circleVertex_apply (t : stdSimplex ℝ (Fin 1)) :
    circle.toSSetObjEquiv _ circleVertex t = 0 := by
  simp [circleVertex]

theorem circleEdge_apply (t : stdSimplex ℝ (Fin 2)) :
    circle.toSSetObjEquiv _ circleEdge t = ((t 1 : ℝ) : AddCircle (1 : ℝ)) := by
  simp only [circleEdge, Equiv.apply_symm_apply]
  rfl

theorem circle_vertex_coord (j : Fin 2) :
    (((stdSimplex.vertex j : stdSimplex ℝ (Fin 2)) 1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  fin_cases j <;> simp [AddCircle.coe_period]

theorem circle_existsUnique_cell (x : AddCircle (1 : ℝ)) :
    ∃! p : Σ k : ℕ, (toSSet.obj circle) _⦋k⦌ × stdSimplex ℝ (Fin (k + 1)),
      p.2.1 ∈ circleSimplices p.1 ∧ (∀ j, 0 < p.2.2 j) ∧
        circle.toSSetObjEquiv _ p.2.1 p.2.2 = x := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  by_cases hx : x = 0
  · subst hx
    refine ⟨⟨0, circleVertex, stdSimplex.vertex 0⟩,
      ⟨Set.mem_singleton _, fun j => ?_, circleVertex_apply _⟩, ?_⟩
    · fin_cases j
      simp
    · rintro ⟨k, σ, t⟩ ⟨hσ, ht, hxt⟩
      rcases k with _ | _ | k
      · have hσ' : σ = circleVertex := hσ
        subst hσ'
        obtain rfl : t = stdSimplex.vertex 0 :=
          Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
        rfl
      · have hσ' : σ = circleEdge := hσ
        subst hσ'
        exfalso
        have h0 := ht 0
        have h1 := ht 1
        have hsum := stdSimplex.add_eq_one t
        have hxt' : ((t 1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
          (circleEdge_apply t).symm.trans hxt
        have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
          ⟨h1.le, by linarith⟩ ⟨le_rfl, by norm_num⟩).1 hxt'
        linarith
      · exact absurd hσ (Set.notMem_empty σ)
  · set s : ℝ := (AddCircle.equivIco 1 0 x : ℝ) with hs_def
    have hsI : s ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 x).2
    have hsx : (s : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
    have hs0 : 0 < s := lt_of_le_of_ne hsI.1 fun h => hx (by rw [← hsx, ← h]; rfl)
    have hs1 : s < 1 := by simpa using hsI.2
    refine ⟨⟨1, circleEdge, (stdSimplexEquivIcc ℝ).symm ⟨s, hsI.1, hs1.le⟩⟩,
      ⟨Set.mem_singleton _, fun j => ?_, ?_⟩, ?_⟩
    · fin_cases j
      · show 0 < (stdSimplexEquivIcc ℝ).symm ⟨s, hsI.1, hs1.le⟩ 0
        rw [stdSimplexEquivIcc_symm_zero_coord]
        show 0 < 1 - s
        linarith
      · show 0 < (stdSimplexEquivIcc ℝ).symm ⟨s, hsI.1, hs1.le⟩ 1
        rw [stdSimplexEquivIcc_symm_one_coord]
        exact hs0
    · exact (circleEdge_apply _).trans hsx
    · rintro ⟨k, σ, t⟩ ⟨hσ, ht, hxt⟩
      rcases k with _ | _ | k
      · have hσ' : σ = circleVertex := hσ
        subst hσ'
        exact (hx (hxt.symm.trans (circleVertex_apply t))).elim
      · have hσ' : σ = circleEdge := hσ
        subst hσ'
        have h0 := ht 0
        have h1 := ht 1
        have hsum := stdSimplex.add_eq_one t
        have hxt' : ((t 1 : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) :=
          (circleEdge_apply t).symm.trans (hxt.trans hsx.symm)
        have hts : t 1 = s :=
          (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨h1.le, by linarith⟩ hsI).1 hxt'
        have htq : t = (stdSimplexEquivIcc ℝ).symm ⟨s, hsI.1, hs1.le⟩ := by
          rw [Equiv.eq_symm_apply]
          exact Subtype.ext hts
        subst htq
        rfl
      · exact absurd hσ (Set.notMem_empty σ)

/-- The Δ-complex structure on `ℝ/ℤ` with one vertex and one edge. -/
def circleDeltaComplex : circle.DeltaComplexStructure where
  simplices := circleSimplices
  finite_simplices
    | 0 => Set.finite_singleton _
    | 1 => Set.finite_singleton _
    | _ + 2 => Set.finite_empty
  simplices_eq_empty k hk := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rfl
  δ_mem
    | 0, σ, hσ, i => by
      have hσ' : σ = circleEdge := hσ
      subst hσ'
      show _ = circleVertex
      apply (circle.toSSetObjEquiv _).injective
      ext z
      obtain rfl : z = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
      show circle.toSSetObjEquiv _ circleEdge (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) =
        circle.toSSetObjEquiv _ circleVertex (stdSimplex.vertex 0)
      rw [stdSimplex.map_vertex, circleEdge_apply, circleVertex_apply]
      exact circle_vertex_coord _
    | 1, σ, hσ, _ => absurd hσ (Set.notMem_empty σ)
    | _ + 2, σ, hσ, _ => absurd hσ (Set.notMem_empty σ)
  existsUnique_cell := circle_existsUnique_cell

/-- The one-vertex triangulation of `ℝ/ℤ`: vertex `0`, one edge. -/
def circleTriangulation : circle.OneVertexTriangulation where
  toDeltaComplexStructure := circleDeltaComplex
  vertex := 0
  vertex_eq
    | 0, σ, hσ, _ => by
      have hσ' : σ = circleVertex := hσ
      subst hσ'
      exact circleVertex_apply _
    | 1, σ, hσ, i => by
      have hσ' : σ = circleEdge := hσ
      subst hσ'
      rw [circleEdge_apply]
      exact circle_vertex_coord i
    | _ + 2, σ, hσ, _ => absurd hσ (Set.notMem_empty σ)

/-- The rotation isotopy `x ↦ x + s` of `ℝ/ℤ`, sliding the vertex once around the edge per unit
time. -/
def circleSlide : circleTriangulation.VertexSlide where
  loop := circleEdge
  loop_mem := Set.mem_singleton _
  isotopy s := Homeomorph.addRight ((s : ℝ) : AddCircle (1 : ℝ))
  continuous_isotopy :=
    continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst)
  isotopy_zero := by
    ext x
    simp
  isotopy_vertex s := by
    rw [circleEdge_apply, stdSimplexEquivIcc_symm_one_coord]
    show (0 : AddCircle (1 : ℝ)) + (s : AddCircle (1 : ℝ)) = ((Int.fract s : ℝ) : AddCircle (1 : ℝ))
    rw [zero_add, addCircle_coe_fract]
  isotopy_loop s := by
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have h : Set.range (circle.toSSetObjEquiv _ circleEdge) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have hs := (AddCircle.equivIco 1 0 x).2
      have hs1 : (AddCircle.equivIco 1 0 x : ℝ) < 1 := by simpa using hs.2
      refine ⟨(stdSimplexEquivIcc ℝ).symm ⟨AddCircle.equivIco 1 0 x, hs.1, hs1.le⟩, ?_⟩
      rw [circleEdge_apply, stdSimplexEquivIcc_symm_one_coord]
      exact AddCircle.coe_equivIco
    rw [h, Set.image_univ_of_surjective (Homeomorph.surjective _)]

end StraightenedMapSanity

open StraightenedMapSanity

/-- The cell chosen by `straightenedMap` exists and is unique. -/
theorem TopCat.DeltaComplexStructure.existsUnique_cell_spec {N : TopCat.{u}}
    (T : N.DeltaComplexStructure) (x : N) :
    ∃! p : Σ k : ℕ, (toSSet.obj N) _⦋k⦌ × stdSimplex ℝ (Fin (k + 1)),
      p.2.1 ∈ T.simplices p.1 ∧ (∀ j, 0 < p.2.2 j) ∧ N.toSSetObjEquiv _ p.2.1 p.2.2 = x :=
  T.existsUnique_cell x

/-- On the open simplex `σ`, the straightened map is the straightened simplex `straight(f ∘ σ)`. -/
theorem TopCat.DeltaComplexStructure.straightenedMap_apply_cell {N M : TopCat.{u}}
    (T : N.DeltaComplexStructure) {n : ℕ} (U : Uniformization n M) (f : N ⟶ M) {k : ℕ}
    {σ : (toSSet.obj N) _⦋k⦌} (hσ : σ ∈ T.simplices k) {t : stdSimplex ℝ (Fin (k + 1))}
    (ht : ∀ j, 0 < t j) :
    T.straightenedMap U f (N.toSSetObjEquiv _ σ t) =
      TopCat.toSSetObjEquiv M _ (U.straightenSimplex ((toSSet.map f).app _ σ)) t := by
  have h := (T.existsUnique_cell (N.toSSetObjEquiv _ σ t)).unique
    (Classical.choose_spec (T.existsUnique_cell (N.toSSetObjEquiv _ σ t)).exists)
    (y₂ := (⟨k, σ, t⟩ : Σ k : ℕ, (toSSet.obj N) _⦋k⦌ × stdSimplex ℝ (Fin (k + 1))))
    ⟨hσ, ht, rfl⟩
  unfold DeltaComplexStructure.straightenedMap
  rw [h]

/-- In `Hⁿ` (injective cover), straightening along a one-vertex triangulation collapses `N` to the
image of the vertex: every straight edge is a geodesic loop in a simply connected space. -/
theorem TopCat.OneVertexTriangulation.straightenedMap_eq_vertex {N M : TopCat.{u}}
    (T : N.OneVertexTriangulation) {n : ℕ} (U : Uniformization n M)
    (hU : Function.Injective U.cover) (f : N ⟶ M) (x : N) :
    T.straightenedMap U f x = f T.vertex := by
  have hc := Classical.choose_spec (T.existsUnique_cell x).exists
  exact straightenSimplex_apply_of_injective U hU _ (f T.vertex)
    (fun i => by rw [toSSetObjEquiv_map_app, T.vertex_eq _ _ hc.1 i]) _

/-- The straightened map of any loop `ℝ/ℤ → H³` along the one-vertex triangulation is the constant
map at the image of `0`. -/
theorem StraightenedMapSanity.circleTriangulation_straightenedMap
    (f : circle ⟶ TopCat.of (sheet 3)) (x : circle) :
    circleTriangulation.straightenedMap (trivialUniformization 3) f x = f 0 :=
  circleTriangulation.straightenedMap_eq_vertex _ (fun _ _ h => h) f x

/-- The boost `(cosh u, sinh u) = (5/4, 3/4)` translates `e₀ ∈ H¹` along its axis. -/
theorem Hyperboloid.isAxialTranslation_boost :
    IsAxialTranslation (n := 1) !![5 / 4, 3 / 4; 3 / 4, 5 / 4] ![1, 0] := by
  have h1 : (!![5 / 4, 3 / 4; 3 / 4, 5 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] =
      ![5 / 4, 3 / 4] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (!![5 / 4, 3 / 4; 3 / 4, 5 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![5 / 4, 3 / 4] =
      ![17 / 8, 15 / 8] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, -1, 5 / 2, ?_⟩
  · rw [h1]
    intro h
    have := congrFun h 0
    norm_num at this
  · rw [h1, h2]
    intro h
    have := congrFun h 0
    norm_num at this
  · rw [h1, h2]
    ext i
    fin_cases i <;> norm_num

/-- The Lorentz reflection swapping `e₀` and `(5/4, 3/4)` is not an axial translation: the broken
geodesic `x, g x, g² x = x` backtracks. -/
theorem Hyperboloid.not_isAxialTranslation_reflection :
    ¬ IsAxialTranslation (n := 1) !![5 / 4, -3 / 4; 3 / 4, -5 / 4] ![1, 0] := by
  rintro ⟨-, h, -⟩
  have h1 : (!![5 / 4, -3 / 4; 3 / 4, -5 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] =
      ![5 / 4, 3 / 4] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (!![5 / 4, -3 / 4; 3 / 4, -5 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![5 / 4, 3 / 4] =
      ![1, 0] := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact h (by rw [h1, h2])

/-- The quarter-turn about `e₀ ∈ H²` moves `(5/4, 3/4, 0)` but bends: `g² x` is off the geodesic
through `x` and `g x`. -/
theorem Hyperboloid.not_isAxialTranslation_rotation :
    ¬ IsAxialTranslation (n := 2) !![1, 0, 0; 0, 0, -1; 0, 1, 0] ![5 / 4, 3 / 4, 0] := by
  rintro ⟨-, -, a, b, h⟩
  have g1 : (!![1, 0, 0; 0, 0, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![5 / 4, 3 / 4, 0] =
      ![5 / 4, 0, 3 / 4] := by
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
  have g2 : (!![1, 0, 0; 0, 0, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![5 / 4, 0, 3 / 4] =
      ![5 / 4, -3 / 4, 0] := by
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
  rw [g1, g2] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  linarith

/-- In `Hⁿ` (injective cover) there is no method-(b) data: every deck transformation is the
identity, so no loop has a closed geodesic representative. -/
theorem TopCat.OneVertexTriangulation.isEmpty_geodesicLoopData {N M : TopCat.{u}}
    (T : N.OneVertexTriangulation) {n : ℕ} (U : Uniformization n M)
    (hU : Function.Injective U.cover) (f : N ⟶ M) : IsEmpty (T.GeodesicLoopData U f) :=
  ⟨fun D => D.isAxialTranslation.1 (by rw [← D.deck_apply, hU (D.cover_deck _)])⟩

/-- At time `0` the family is the method-(a)/(b) map. -/
theorem TopCat.OneVertexTriangulation.VertexSlide.straightenedFamily_zero {N M : TopCat.{u}}
    {T : N.OneVertexTriangulation} (P : T.VertexSlide) {n : ℕ} (U : Uniformization n M)
    (f : N ⟶ M) : P.straightenedFamily U f 0 = T.straightenedMap U f := by
  unfold VertexSlide.straightenedFamily
  rw [P.isotopy_zero]
  rfl

/-- In `Hⁿ` (injective cover) the map at time `s` is constant at the image of the point reached by
the sliding vertex, `loop(1 - {s}, {s})`. -/
theorem TopCat.OneVertexTriangulation.VertexSlide.straightenedFamily_eq_of_injective
    {N M : TopCat.{u}} {T : N.OneVertexTriangulation} (P : T.VertexSlide) {n : ℕ}
    (U : Uniformization n M) (hU : Function.Injective U.cover) (f : N ⟶ M) (s : ℝ) (x : N) :
    P.straightenedFamily U f s x = f (N.toSSetObjEquiv _ P.loop
      ((stdSimplexEquivIcc ℝ).symm
        ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)) := by
  rw [← P.isotopy_vertex s]
  exact T.straightenedMap_eq_vertex U hU _ _

/-- Rotating `ℝ/ℤ` by `s`, the straightened loop in `H³` at time `s` is constant at `f(s)`. -/
theorem StraightenedMapSanity.circleSlide_straightenedFamily (f : circle ⟶ TopCat.of (sheet 3))
    (s : ℝ) (x : circle) :
    circleSlide.straightenedFamily (trivialUniformization 3) f s x = f (s : AddCircle (1 : ℝ)) := by
  rw [circleSlide.straightenedFamily_eq_of_injective _ (fun _ _ h => h)]
  exact congrArg (fun y => f y) ((circleEdge_apply _).trans (addCircle_coe_fract s))

/-- At `t = log 2` (`cosh = 5/4`, `sinh = 3/4`) the box is at `(log 2 - 3/5, 4/5)`. -/
theorem EuclideanGeometry.tractrixCurve_log_two :
    tractrixCurve (Real.log 2) = WithLp.toLp 2 ![Real.log 2 - 3 / 5, 4 / 5] := by
  have hc : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hs : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [tractrixCurve, Real.tanh_eq_sinh_div_cosh, hc, hs]
  norm_num

/-- The chain has unit length: the box is at distance `1` from the oxen at `(t, 0)`. -/
theorem EuclideanGeometry.dist_tractrixCurve (t : ℝ) :
    dist (tractrixCurve t) (WithLp.toLp 2 ![t, 0]) = 1 := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have key : Real.tanh t ^ 2 + (Real.cosh t)⁻¹ ^ 2 = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq t]
  have e0 : tractrixCurve t 0 = t - Real.tanh t := rfl
  have e1 : tractrixCurve t 1 = (Real.cosh t)⁻¹ := rfl
  have f0 : (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
  have f1 : (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, e0, e1, f0, f1, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, sub_sub_cancel_left, neg_sq, sub_zero, key]

/-- The box moves towards the oxen: the velocity is `tanh t` times the chain vector
`(t, 0) - γ(t)`, so every tangent line meets the `x`-axis at unit distance. -/
theorem EuclideanGeometry.hasDerivAt_tractrixCurve (t : ℝ) :
    HasDerivAt (fun s => tractrixCurve s 0) (Real.tanh t * (t - tractrixCurve t 0)) t ∧
      HasDerivAt (fun s => tractrixCurve s 1) (Real.tanh t * (0 - tractrixCurve t 1)) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have e0 : (fun s => tractrixCurve s 0) = fun s => s - Real.sinh s / Real.cosh s := by
    funext s
    show s - Real.tanh s = s - Real.sinh s / Real.cosh s
    rw [Real.tanh_eq_sinh_div_cosh]
  have e1 : (fun s => tractrixCurve s 1) = fun s => (Real.cosh s)⁻¹ := rfl
  have d0 : tractrixCurve t 0 = t - Real.tanh t := rfl
  have d1 : tractrixCurve t 1 = (Real.cosh t)⁻¹ := rfl
  constructor
  · rw [e0, d0]
    refine ((hasDerivAt_id' (x := t)).sub
      ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc)).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · rw [e1, d1]
    refine ((Real.hasDerivAt_cosh t).inv hc).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring

/-- The tractrix lies in the strip `x ≥ 0`, `0 < y ≤ 1`: the oxen walk along the positive axis. -/
theorem EuclideanGeometry.tractrix_subset :
    tractrix ⊆ {p | 0 ≤ p 0 ∧ 0 < p 1 ∧ p 1 ≤ 1} := by
  rintro _ ⟨t, ht, rfl⟩
  have hmono : Monotone fun s => tractrixCurve s 0 := by
    refine monotone_of_deriv_nonneg
      (fun s => (hasDerivAt_tractrixCurve s).1.differentiableAt) fun s => ?_
    rw [(hasDerivAt_tractrixCurve s).1.deriv]
    show 0 ≤ Real.tanh s * (s - (s - Real.tanh s))
    rw [sub_sub_cancel]
    exact mul_self_nonneg _
  have hz : tractrixCurve 0 0 = 0 := by
    show (0 : ℝ) - Real.tanh 0 = 0
    rw [Real.tanh_zero, sub_zero]
  show 0 ≤ tractrixCurve t 0 ∧ 0 < tractrixCurve t 1 ∧ tractrixCurve t 1 ≤ 1
  exact ⟨hz ▸ hmono (show (0 : ℝ) ≤ t from ht), inv_pos.2 (Real.cosh_pos t),
    inv_le_one_of_one_le₀ (Real.one_le_cosh t)⟩

/-- The tractrix starts at `(0, 1)` and does not reach `(-1, 1)`. -/
theorem EuclideanGeometry.mem_tractrix_zero_one :
    (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ tractrix ∧
      (WithLp.toLp 2 ![-1, 1] : EuclideanSpace ℝ (Fin 2)) ∉ tractrix := by
  refine ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_⟩, fun h => ?_⟩
  · rw [tractrixCurve, Real.tanh_zero, Real.cosh_zero, sub_zero, inv_one]
  · have h0 := (tractrix_subset h).1
    norm_num at h0

/-- Revolving the point `(log 2 - 3/5, 4/5)` of the tractrix about the `x`-axis. -/
theorem EuclideanGeometry.mem_pseudosphere_log_two :
    (WithLp.toLp 2 ![Real.log 2 - 3 / 5, 0, 4 / 5] : EuclideanSpace ℝ (Fin 3)) ∈ pseudosphere := by
  have hsq : √((0 : ℝ) ^ 2 + (4 / 5) ^ 2) = 4 / 5 := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
  show (WithLp.toLp 2 ![Real.log 2 - 3 / 5, √((0 : ℝ) ^ 2 + (4 / 5) ^ 2)] :
      EuclideanSpace ℝ (Fin 2)) ∈ tractrix \ {WithLp.toLp 2 ![0, 1]}
  rw [hsq]
  refine ⟨⟨Real.log 2, (Real.log_pos one_lt_two).le, tractrixCurve_log_two⟩, fun h => ?_⟩
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (Set.mem_singleton_iff.1 h)
  norm_num at h1

/-- The pseudosphere has an edge: the circle over the cusp is in its closure but not in it. -/
theorem EuclideanGeometry.not_isClosed_pseudosphere : ¬ IsClosed pseudosphere := by
  intro hcl
  set c : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => WithLp.toLp 2 ![t - Real.tanh t, (Real.cosh t)⁻¹, 0] with hc_def
  have hcont : Continuous c := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · show Continuous fun a : ℝ => a - Real.tanh a
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact continuous_id.sub
        (Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne')
    · exact Real.continuous_cosh.inv₀ fun t => (Real.cosh_pos t).ne'
    · exact continuous_const
  have hmem : ∀ t > (0 : ℝ), c t ∈ pseudosphere := by
    intro t ht
    have hsq : √((Real.cosh t)⁻¹ ^ 2 + (0 : ℝ) ^ 2) = (Real.cosh t)⁻¹ := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (inv_pos.2 (Real.cosh_pos t)).le]
    show (WithLp.toLp 2 ![t - Real.tanh t, √((Real.cosh t)⁻¹ ^ 2 + (0 : ℝ) ^ 2)] :
        EuclideanSpace ℝ (Fin 2)) ∈ tractrix \ {WithLp.toLp 2 ![0, 1]}
    rw [hsq]
    refine ⟨⟨t, ht.le, rfl⟩, fun h => ?_⟩
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (Set.mem_singleton_iff.1 h)
    change (Real.cosh t)⁻¹ = 1 at h1
    rw [inv_eq_one] at h1
    linarith [Real.one_lt_cosh.2 ht.ne']
  have h0 : c 0 = WithLp.toLp 2 ![0, 1, 0] := by
    show WithLp.toLp 2 ![0 - Real.tanh 0, (Real.cosh 0)⁻¹, 0] = _
    rw [Real.tanh_zero, Real.cosh_zero, sub_zero, inv_one]
  have hq : c 0 ∈ pseudosphere :=
    hcl.mem_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) hmem)
  rw [h0] at hq
  have hq' : (WithLp.toLp 2 ![(0 : ℝ), √((1 : ℝ) ^ 2 + 0 ^ 2)] : EuclideanSpace ℝ (Fin 2)) ∈
      tractrix \ {WithLp.toLp 2 ![0, 1]} := hq
  have hs : √((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
  rw [hs] at hq'
  exact hq'.2 (Set.mem_singleton _)

/-- The pseudosphere is not complete. -/
theorem EuclideanGeometry.not_completeSpace_pseudosphere : ¬ CompleteSpace pseudosphere :=
  fun h => not_isClosed_pseudosphere (completeSpace_coe_iff_isComplete.1 h).isClosed

/-- The revolution parametrisation: for the tractrix profile `tractrixCurve t = (x(t), r(t))`, the
pseudosphere is `{(x(t), r(t) cos θ, r(t) sin θ) | t > 0, θ ∈ ℝ}`. -/
theorem EuclideanGeometry.pseudosphere_eq_revolution :
    pseudosphere = {p | ∃ t > (0 : ℝ), ∃ θ : ℝ,
      p = WithLp.toLp 2 ![tractrixCurve t 0, tractrixCurve t 1 * Real.cos θ,
        tractrixCurve t 1 * Real.sin θ]} := by
  ext p
  constructor
  · rintro ⟨⟨t, ht, hpt⟩, hne⟩
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht fun h => hne ?_
      rw [← hpt, ← h, tractrixCurve, Real.tanh_zero, Real.cosh_zero, sub_zero, inv_one]
      exact Set.mem_singleton _
    have h0 : tractrixCurve t 0 = p 0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hpt
    have h1 : tractrixCurve t 1 = √(p 1 ^ 2 + p 2 ^ 2) :=
      congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hpt
    set z : ℂ := ⟨p 1, p 2⟩
    have hz : ‖z‖ = √(p 1 ^ 2 + p 2 ^ 2) := Complex.norm_eq_sqrt_sq_add_sq z
    refine ⟨t, ht0, z.arg, ?_⟩
    ext i
    fin_cases i
    · exact h0.symm
    · show p 1 = tractrixCurve t 1 * Real.cos z.arg
      rw [h1, ← hz, Complex.norm_mul_cos_arg]
    · show p 2 = tractrixCurve t 1 * Real.sin z.arg
      rw [h1, ← hz, Complex.norm_mul_sin_arg]
  · rintro ⟨t, ht, θ, rfl⟩
    have hpos : 0 < tractrixCurve t 1 := inv_pos.2 (Real.cosh_pos t)
    have hsq : √((tractrixCurve t 1 * Real.cos θ) ^ 2 + (tractrixCurve t 1 * Real.sin θ) ^ 2) =
        tractrixCurve t 1 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hpos.le]
    show (WithLp.toLp 2 ![tractrixCurve t 0, √((tractrixCurve t 1 * Real.cos θ) ^ 2 +
        (tractrixCurve t 1 * Real.sin θ) ^ 2)] : EuclideanSpace ℝ (Fin 2)) ∈
      tractrix \ {WithLp.toLp 2 ![0, 1]}
    rw [hsq]
    refine ⟨⟨t, ht.le, rfl⟩, fun h => ?_⟩
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) (Set.mem_singleton_iff.1 h)
    change (Real.cosh t)⁻¹ = 1 at h1
    rw [inv_eq_one] at h1
    linarith [Real.one_lt_cosh.2 ht.ne']

/-- The curvature: the Gauss curvature of the surface of revolution of
the profile `(x, r) = tractrixCurve` about the `x`-axis,
`K = x' (x'' r' - x' r'') / (r (x'² + r'²)²)`, is `-1` at every `t > 0`. -/
theorem EuclideanGeometry.revolutionCurvature_tractrixCurve_eq_neg_one : ∀ t > (0 : ℝ),
    let x : ℝ → ℝ := fun s => tractrixCurve s 0
    let r : ℝ → ℝ := fun s => tractrixCurve s 1
    deriv x t * (deriv (deriv x) t * deriv r t - deriv x t * deriv (deriv r) t) /
      (r t * (deriv x t ^ 2 + deriv r t ^ 2) ^ 2) = -1 := by
  intro t ht x r
  have hc (s : ℝ) : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have dx : deriv x = fun s => Real.sinh s ^ 2 / Real.cosh s ^ 2 := by
    funext s
    refine ((hasDerivAt_tractrixCurve s).1.congr_deriv ?_).deriv
    show Real.tanh s * (s - (s - Real.tanh s)) = _
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have dr : deriv r = fun s => -(Real.sinh s / Real.cosh s ^ 2) := by
    funext s
    refine ((hasDerivAt_tractrixCurve s).2.congr_deriv ?_).deriv
    show Real.tanh s * (0 - (Real.cosh s)⁻¹) = _
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have ddx : deriv (deriv x) t = 2 * Real.sinh t / Real.cosh t ^ 3 := by
    rw [dx]
    refine ((((Real.hasDerivAt_sinh t).pow 2).div ((Real.hasDerivAt_cosh t).pow 2)
      (pow_ne_zero 2 (hc t))).congr_deriv ?_).deriv
    simp only [Pi.pow_apply]
    field_simp
    linear_combination (2 * Real.sinh t * Real.cosh t) * Real.cosh_sq t
  have ddr : deriv (deriv r) t = -(Real.cosh t ^ 2 - 2 * Real.sinh t ^ 2) / Real.cosh t ^ 3 := by
    rw [dr]
    refine (((Real.hasDerivAt_sinh t).div ((Real.hasDerivAt_cosh t).pow 2)
      (pow_ne_zero 2 (hc t))).neg.congr_deriv ?_).deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hr : r t = (Real.cosh t)⁻¹ := rfl
  have hs : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.2 ht).ne'
  rw [ddx, ddr, dx, dr, hr]
  field_simp
  linear_combination (Real.cosh t ^ 2 - Real.sinh t ^ 2 - 1) * Real.cosh_sq t

