import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Lemmas

/-!
# The centraliser of `diag(1, -1)` in `PGL₂(ℂ)`

`PGL₂(ℂ)` is the dual group of `SL₂`. The centraliser of the class `κ` of `diag(1, -1)` is the
normaliser of the diagonal torus: it has two components, its identity component is the torus, and
the other component acts on the torus by inversion. So the elements of the torus fixed by the whole
centraliser are `1` and `κ` alone. This is the endoscopic datum of the norm-one torus of a quadratic
extension, an elliptic endoscopic group of `SL₂` whose dual group is not semisimple.
-/

open Matrix

noncomputable section

namespace ComplementaryLemmas.ProjectiveTorus

/-- The topological group `PGL₂(ℂ)`. -/
abbrev PGL2 : Type := GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ)

/-- The diagonal matrix `diag(t, 1)`. -/
def diagOne : ℂˣ →* GL (Fin 2) ℂ where
  toFun t := ⟨!![(t : ℂ), 0; 0, 1], !![((t⁻¹ : ℂˣ) : ℂ), 0; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := Units.ext (by simp [Matrix.one_fin_two])
  map_mul' a b := Units.ext (by simp)

/-- The antidiagonal matrix `w` that interchanges the two coordinates. -/
def swap : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The diagonal torus of `PGL₂(ℂ)`, `t ↦ [diag(t, 1)]`. -/
def torusHom : ℂˣ →* PGL2 := (QuotientGroup.mk' _).comp diagOne

/-- The element `κ = [diag(-1, 1)] = [diag(1, -1)]` of order two. -/
def kappa : PGL2 := torusHom (-1)

/-- Two invertible matrices have the same class in `PGL₂(ℂ)` exactly when they are proportional. -/
theorem mk_eq_mk_iff (g h : GL (Fin 2) ℂ) :
    (QuotientGroup.mk g : PGL2) = QuotientGroup.mk h ↔
      ∃ c : ℂ, (h : Matrix (Fin 2) (Fin 2) ℂ) = c • (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [QuotientGroup.eq, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : (h : Matrix (Fin 2) (Fin 2) ℂ) = g * (g⁻¹ * h : GL (Fin 2) ℂ) := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [this, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [Units.val_mul, hc, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- An element of `PGL₂(ℂ)` centralises `κ` exactly when it is diagonal or antidiagonal. -/
theorem mk_mem_centralizer_iff (g : GL (Fin 2) ℂ) :
    (QuotientGroup.mk g : PGL2) ∈ Subgroup.centralizer {kappa} ↔
      (g.1 0 1 = 0 ∧ g.1 1 0 = 0) ∨ (g.1 0 0 = 0 ∧ g.1 1 1 = 0) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h : (QuotientGroup.mk g : PGL2) * kappa = kappa * QuotientGroup.mk g ↔
      (QuotientGroup.mk (g * diagOne (-1)) : PGL2) = QuotientGroup.mk (diagOne (-1) * g) := Iff.rfl
  rw [h, mk_eq_mk_iff]
  have hg : (g * diagOne (-1) : GL (Fin 2) ℂ).1 = !![-g.1 0 0, g.1 0 1; -g.1 1 0, g.1 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hg' : (diagOne (-1) * g : GL (Fin 2) ℂ).1 = !![-g.1 0 0, -g.1 0 1; g.1 1 0, g.1 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagOne, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hg, hg']
  constructor
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp at h00 h01 h10 h11
    by_cases hc1 : c = 1
    · subst hc1
      refine Or.inl ⟨?_, ?_⟩
      · linear_combination (-1 / 2 : ℂ) * h01
      · linear_combination (1 / 2 : ℂ) * h10
    · have hc2 : 1 - c ≠ 0 := sub_ne_zero.2 fun h => hc1 h.symm
      refine Or.inr ⟨?_, ?_⟩
      · exact (mul_eq_zero.1 (show (1 - c) * g.1 0 0 = 0 by linear_combination h00)).resolve_left
          hc2
      · exact (mul_eq_zero.1 (show (1 - c) * g.1 1 1 = 0 by linear_combination h11)).resolve_left
          hc2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨1, by simp [h1, h2]⟩
    · exact ⟨-1, by simp [h1, h2]⟩

/-- The function `g ↦ g₀₁ g₁₀ / det g` on `PGL₂(ℂ)`. -/
def offDiagonal : PGL2 → ℂ :=
  Quotient.lift (fun g : GL (Fin 2) ℂ => g.1 0 1 * g.1 1 0 / g.1.det) fun g h hgh => by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff g h).1 (Quotient.sound hgh)
    have hdet : h.1.det = c ^ 2 * g.1.det := by rw [hc, Matrix.det_smul, Fintype.card_fin]
    have hc0 : c ≠ 0 := by
      rintro rfl
      have := h.isUnit.map (Matrix.detMonoidHom)
      rw [Matrix.coe_detMonoidHom, hdet] at this
      simp at this
    have hg0 : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    change g.1 0 1 * g.1 1 0 / g.1.det = h.1 0 1 * h.1 1 0 / h.1.det
    rw [hdet, hc]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp

/-- The function `g ↦ g₀₁ g₁₀ / det g` is continuous. -/
theorem continuous_offDiagonal : Continuous offDiagonal := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have h : ∀ i j, Continuous fun g : GL (Fin 2) ℂ => g.1 i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  exact ((h 0 1).mul (h 1 0)).div Units.continuous_val.matrix_det fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

/-- On the centraliser of `κ` the function takes the values `0` (on the torus) and `-1` alone. -/
theorem offDiagonal_eq {x : PGL2} (hx : x ∈ Subgroup.centralizer {kappa}) :
    (offDiagonal x = 0 ∧ x ∈ torusHom.range) ∨
      (offDiagonal x = -1 ∧ (QuotientGroup.mk swap : PGL2) * x ∈ torusHom.range) := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  have hg0 : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hval : offDiagonal (QuotientGroup.mk g) = g.1 0 1 * g.1 1 0 / g.1.det := rfl
  rw [hval]
  rw [Matrix.det_fin_two] at hg0 ⊢
  rcases (mk_mem_centralizer_iff g).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2, mul_zero, sub_zero] at hg0
    refine ⟨by rw [h1, zero_mul, zero_div], Units.mk0 (g.1 0 0 / g.1 1 1)
      (div_ne_zero (left_ne_zero_of_mul hg0) (right_ne_zero_of_mul hg0)), ?_⟩
    refine (mk_eq_mk_iff _ _).2 ⟨g.1 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagOne, h1, h2, mul_div_cancel₀, right_ne_zero_of_mul hg0]
  · right
    rw [h1, h2, mul_zero, zero_sub, neg_ne_zero] at hg0
    refine ⟨by rw [h1, zero_mul, zero_sub, div_neg, div_self hg0], Units.mk0 (g.1 1 0 / g.1 0 1)
      (div_ne_zero (right_ne_zero_of_mul hg0) (left_ne_zero_of_mul hg0)), ?_⟩
    refine (mk_eq_mk_iff _ _).2 ⟨g.1 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagOne, swap, h1, h2, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀,
        left_ne_zero_of_mul hg0]

/-- The diagonal torus centralises `κ`. -/
theorem range_torusHom_le : torusHom.range ≤ Subgroup.centralizer {kappa} := by
  rintro _ ⟨t, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff, kappa, ← map_mul, ← map_mul, mul_comm]

/-- The homomorphism `t ↦ [diag(t, 1)]` is continuous. -/
theorem continuous_torusHom : Continuous torusHom := by
  refine QuotientGroup.continuous_mk.comp (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [Units.continuous_val, continuous_const, continuous_const, continuous_const]
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [Units.continuous_val.comp continuous_inv, continuous_const, continuous_const,
      continuous_const]

/-- The group `ℂˣ` is connected. -/
theorem isPreconnected_units : IsPreconnected (Set.univ : Set ℂˣ) := by
  have hc : Continuous fun z : ℂ => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) :=
    Units.continuous_iff.2 ⟨Complex.continuous_exp,
      (Complex.continuous_exp.inv₀ Complex.exp_ne_zero).congr fun _ => by simp⟩
  have h := (convex_univ (𝕜 := ℝ) (E := ℂ)).isPreconnected.image _ hc.continuousOn
  rwa [Set.image_univ_of_surjective fun u : ℂˣ =>
    ⟨Complex.log u, Units.ext (Complex.exp_log u.ne_zero)⟩] at h

/-- The identity component of the centraliser of `κ` in `PGL₂(ℂ)` is the diagonal torus. -/
theorem map_connectedComponentOfOne_centralizer :
    (Subgroup.connectedComponentOfOne (Subgroup.centralizer ({kappa} : Set PGL2))).map
      (Subgroup.centralizer {kappa}).subtype = torusHom.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hpre := (isPreconnected_connectedComponent (x := (1 : Subgroup.centralizer {kappa}))).image
      (fun y => offDiagonal (y : PGL2))
      (continuous_offDiagonal.comp continuous_subtype_val).continuousOn
    have hsub : (fun y : Subgroup.centralizer {kappa} => offDiagonal (y : PGL2)) ''
        connectedComponent 1 ⊆ {0, -1} := by
      rintro _ ⟨y, -, rfl⟩
      rcases offDiagonal_eq y.2 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hss := Set.Countable.isTotallyDisconnected (Set.toFinite ({0, -1} : Set ℂ)).countable _ hsub
      hpre
    have h1 : offDiagonal (1 : PGL2) = 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / _ = 0
      simp
    have hx0 : offDiagonal (x : PGL2) = 0 :=
      (hss ⟨x, hx, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩).trans h1
    rcases offDiagonal_eq x.2 with h | h
    · exact h.2
    · exact absurd (hx0.symm.trans h.1) (by norm_num)
  · rintro _ ⟨t, rfl⟩
    have hc : Continuous fun t : ℂˣ => (⟨torusHom t, range_torusHom_le ⟨t, rfl⟩⟩ :
        Subgroup.centralizer {kappa}) := continuous_torusHom.subtype_mk _
    have hs := (isPreconnected_units.image _ hc.continuousOn).subset_connectedComponent
      (x := (1 : Subgroup.centralizer {kappa})) ⟨1, trivial, Subtype.ext (map_one _)⟩
    exact ⟨_, hs ⟨t, trivial, rfl⟩, rfl⟩

/-- The class of `w` centralises `κ`. -/
theorem mk_swap_mem : (QuotientGroup.mk swap : PGL2) ∈ Subgroup.centralizer {kappa} :=
  (mk_mem_centralizer_iff swap).2 (Or.inr ⟨rfl, rfl⟩)

/-- The class of `w` does not lie in the torus. -/
theorem mk_swap_notMem : (QuotientGroup.mk swap : PGL2) ∉ torusHom.range := by
  rintro ⟨t, ht⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff (diagOne t) swap).1 ht
  have := congrFun (congrFun hc 0) 1
  simp [swap, diagOne] at this

/-- The class of `w` acts on the torus by inversion. -/
theorem swap_conj (t : ℂˣ) :
    (QuotientGroup.mk swap : PGL2) * torusHom t * (QuotientGroup.mk swap)⁻¹ = (torusHom t)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, ← map_inv]
  refine (mk_eq_mk_iff (swap * diagOne t) (diagOne t⁻¹ * swap)).2 ⟨((t⁻¹ : ℂˣ) : ℂ), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap, diagOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- The centraliser of `κ` has two components: the torus has index two in it. -/
theorem index_torus : (torusHom.range.subgroupOf (Subgroup.centralizer {kappa})).index = 2 := by
  refine Subgroup.index_eq_two_iff'.2 ⟨⟨_, mk_swap_mem⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  rcases offDiagonal_eq b.2 with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr ⟨h, fun hb => mk_swap_notMem ((torusHom.range.mul_mem_cancel_right h).1 hb)⟩
  · exact Or.inl ⟨h, fun hb => mk_swap_notMem ((torusHom.range.mul_mem_cancel_right hb).1 h)⟩

/-- The elements of the torus that the whole centraliser of `κ` fixes are `1` and `κ`. -/
theorem torus_fixed_iff (t : ℂˣ) :
    (∀ x ∈ Subgroup.centralizer ({kappa} : Set PGL2), x * torusHom t * x⁻¹ = torusHom t) ↔
      t = 1 ∨ t = -1 := by
  constructor
  · intro h
    have h1 := (swap_conj t).symm.trans (h _ mk_swap_mem)
    rw [← map_inv] at h1
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff (diagOne t⁻¹) (diagOne t)).1 h1
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp only [diagOne, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h00 h11
    rw [← h11, one_mul] at h00
    have hsq : (t : ℂ) ^ 2 = 1 := by
      rw [pow_two]
      nth_rw 2 [h00]
      exact t.mul_inv
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl) x hx
    · rw [map_one, mul_one, mul_inv_cancel]
    · rw [mul_inv_eq_iff_eq_mul]
      exact Subgroup.mem_centralizer_singleton_iff.1 hx

end ComplementaryLemmas.ProjectiveTorus
