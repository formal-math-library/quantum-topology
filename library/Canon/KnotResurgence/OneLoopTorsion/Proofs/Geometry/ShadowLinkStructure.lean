/-
The geometry of the octahedral splittings of fundamental shadow link complements.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.CuspHolonomy
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralEdges

/-!
# Octahedral splittings are complete

With every diagonal of length one and the other edges of length `1 / √2` the horospheres of the
split octahedra fit, and each tetrahedron has finite volume, so the shapes are complete and develop
with the holonomy of a complete structure of finite volume on the complement of the cusp tori.

## Main results

* `SpineCalculus.exists_structure_of_isOctahedralSplitting`
-/

noncomputable section

open Finset Canon Canon.IdealTetrahedron TuraevViro FundamentalShadowLink
open scoped MatrixGroups

namespace SpineCalculus

open GluedTetrahedra

/-- A tetrahedron of the splitting of a regular ideal octahedron has finite volume. -/
theorem hyperbolicMeasure_cell_rightAngleShape_lt_top (j : Fin 3) :
    UpperHalfSpace3.hyperbolicMeasure (cell (standardVector (rightAngleShape j))) < ⊤ := by
  have he : Complex.exp (2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring, Complex.exp_mul_I]
    simp
  obtain ⟨p, σ, hne, hp, hcell⟩ : ∃ (p : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 4)), p 1 ≠ p 0 ∧
      p 2 - p 0 = Complex.I * (p 1 - p 0) ∧
      finiteVertices p = standardVector (rightAngleShape j) ∘ σ := by
    fin_cases j
    · refine ⟨![0, 1, Complex.I], 1, by simp, by simp, ?_⟩
      funext a b
      fin_cases a <;> fin_cases b <;> simp [finiteVertices, standardVector, rightAngleShape]
    · refine ⟨![1, 1 + Complex.I, 0], Equiv.swap 1 2 * Equiv.swap 2 3,
        by simp [Complex.I_ne_zero], by simp, ?_⟩
      funext a b
      fin_cases a <;> fin_cases b <;>
        simp [finiteVertices, standardVector, rightAngleShape,
          Equiv.swap_apply_of_ne_of_ne]
    · refine ⟨![(1 + Complex.I) / 2, 0, 1], Equiv.swap 1 3 * Equiv.swap 2 3,
        by simp [Complex.ext_iff], by simp [Complex.ext_iff]; norm_num, ?_⟩
      funext a b
      fin_cases a <;> fin_cases b <;>
        simp [finiteVertices, standardVector, rightAngleShape,
          Equiv.swap_apply_of_ne_of_ne]
  rw [← cell_comp_perm _ σ, ← hcell, hyperbolicMeasure_cell (θ := Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hne (by rw [he]; exact hp)]
  exact ENNReal.ofReal_lt_top

/-- The diagonal is the only opposite pair in a tetrahedron. -/
theorem exists_opposite_iff : ∀ d k (q : TetEdge),
    (∃ x ∈ q.1.image (row d k), x + 3 ∈ q.1.image (row d k)) ↔ q.1 = {0, 1} := by
  decide +kernel

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ}

namespace OctahedralData

variable (O : OctahedralData D T z)

/-- The edges that are diagonals have opposite strands in every tetrahedron, the others in none. -/
theorem opposite_iff_of_edge_eq {x y : T.Tet × TetEdge} (h : T.edge x.1 x.2 = T.edge y.1 y.2) :
    (∃ a ∈ (O.key x).2, a + 3 ∈ (O.key x).2) ↔ ∃ a ∈ (O.key y).2, a + 3 ∈ (O.key y).2 := by
  have := O.key_mem_iff (K := univ.filter fun κ => ∃ a ∈ κ.2, a + 3 ∈ κ.2)
    (fun t a s ha hk => ?_) h
  · simpa using this
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  rcases O.key_crossing t ha with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ | h
  · obtain ⟨a, ha1, ha2⟩ := hk
    exact absurd (hi.2 ha2) (add_three_notMem i a (hi.2 ha1))
  · obtain ⟨a, ha1, ha2⟩ := hk
    exact absurd (hi.2 ha2) (add_three_notMem i a (hi.2 ha1))
  · rwa [h]

include O in
/-- The lengths of the edges of an octahedral splitting. -/
theorem exists_lengths : ∃ len : T.Edge → ℝ, (∀ e, 0 < len e) ∧
    (∀ t, len (T.edge t ⟨{0, 1}, rfl⟩) * len (T.edge t ⟨{2, 3}, rfl⟩) =
      ‖1 - z t‖ * (len (T.edge t ⟨{0, 3}, rfl⟩) * len (T.edge t ⟨{1, 2}, rfl⟩))) ∧
    ∀ t, len (T.edge t ⟨{0, 2}, rfl⟩) * len (T.edge t ⟨{1, 3}, rfl⟩) =
      ‖z t‖ * (len (T.edge t ⟨{0, 3}, rfl⟩) * len (T.edge t ⟨{1, 2}, rfl⟩)) := by
  classical
  let len : T.Edge → ℝ := fun e =>
    if ∃ x, T.edge x.1 x.2 = e ∧ ∃ a ∈ (O.key x).2, a + 3 ∈ (O.key x).2 then 1 else (√2)⁻¹
  have hlen : ∀ t s, len (T.edge t s) = if s = leadingEdge (O.place t) then 1 else (√2)⁻¹ := by
    intro t s
    refine if_congr ?_ rfl rfl
    have hlead : leadingEdge (O.place t) = permEdge (O.place t) ⟨{0, 1}, rfl⟩ :=
      Subtype.ext (by simp [leadingEdge, permEdge])
    have hk := O.key_permEdge t (permEdge (O.place t)⁻¹ s)
    rw [← permEdge_mul, mul_inv_cancel, permEdge_one] at hk
    have : (∃ a ∈ (O.key (t, s)).2, a + 3 ∈ (O.key (t, s)).2) ↔ s = leadingEdge (O.place t) := by
      rw [hk, exists_opposite_iff, hlead]
      constructor
      · intro e
        rw [← show permEdge (O.place t)⁻¹ s = ⟨{0, 1}, rfl⟩ from Subtype.ext e, ← permEdge_mul,
          mul_inv_cancel, permEdge_one]
      · intro e
        rw [e, permEdge_inv_permEdge]
    exact ⟨fun ⟨x, hx, hp⟩ => this.1 ((O.opposite_iff_of_edge_eq (y := (t, s)) hx).1 hp),
      fun e => ⟨(t, s), rfl, this.2 e⟩⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsix : ∀ E : TetEdge, E = ⟨{0, 1}, rfl⟩ ∨ E = ⟨{2, 3}, rfl⟩ ∨ E = ⟨{0, 2}, rfl⟩ ∨
      E = ⟨{1, 3}, rfl⟩ ∨ E = ⟨{0, 3}, rfl⟩ ∨ E = ⟨{1, 2}, rfl⟩ := by decide +kernel
  have hshape : ∀ j : Fin 3, ‖1 - rightAngleShape j‖ = ![√2, 1, (√2)⁻¹] j ∧
      ‖rightAngleShape j‖ = ![1, √2, (√2)⁻¹] j := by
    have hn : ‖(1 : ℂ) - Complex.I‖ = √2 ∧ ‖(1 : ℂ) + Complex.I‖ = √2 := by
      constructor <;> rw [Complex.norm_def] <;> simp [Complex.normSq_apply] <;> norm_num
    intro j
    fin_cases j
    · exact ⟨hn.1, by simp [rightAngleShape]⟩
    · exact ⟨by simp [rightAngleShape], hn.2⟩
    · simp only [rightAngleShape, Matrix.cons_val, Fin.reduceFinMk]
      rw [show (1 : ℂ) - (1 + Complex.I) / 2 = (1 - Complex.I) / 2 by ring, norm_div, norm_div,
        hn.1, hn.2]
      constructor <;> simp <;> field_simp <;> linear_combination h2
  refine ⟨len, fun e => ?_, fun t => ?_, fun t => ?_⟩
  · show 0 < if _ then (1 : ℝ) else _
    split_ifs <;> positivity
  all_goals
    simp only [hlen, O.shape t, (hshape _).1, (hshape _).2]
    rcases hsix (leadingEdge (O.place t)) with e | e | e | e | e | e <;>
      simp (config := { decide := true }) only [e, if_true, if_false, TetEdge.parameterIndex,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      field_simp

end OctahedralData

/-- **The geometry of an octahedral splitting**: its shapes are complete, and the complement of
the cusp tori has a complete structure of finite volume whose holonomy is that of their developing
map. -/
theorem exists_structure_of_isOctahedralSplitting (D : FundamentalShadowLink g)
    (hD : D.IsOctahedralSplitting T z) :
    T.IsCompleteShape z ∧
      ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
        (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        T.HasDevelopingHolonomy z ρ := by
  obtain ⟨O⟩ := exists_octahedralData D T hD
  have : Nonempty T.Tet := ⟨O.octa.symm ((⟨0, D.pos⟩, false), 0)⟩
  have hz : ∀ t, 0 < (z t).im := fun t => by
    rw [O.shape]
    generalize (leadingEdge (O.place t)).parameterIndex = j
    fin_cases j <;> simp [rightAngleShape]
  obtain ⟨len, hlen, h01, h02⟩ := O.exists_lengths
  obtain ⟨c, hf⟩ := exists_isFitted O.oriented hz len hlen h01 h02
  obtain ⟨f, hconn⟩ := exists_connected_frames hf O.connected
  have hg := isGauge_idealGluing hf O.prod_edgeParameters O.sum_arg hconn
  obtain ⟨S, hS, hvol, hpair, hproj⟩ := exists_gluedStructure hf hg fun t => by
    rw [O.shape]
    exact hyperbolicMeasure_cell_rightAngleShape_lt_top _
  obtain ⟨x₀, ρ, hρ, hdev⟩ := exists_developingHolonomy hf S hS hpair hproj
  exact ⟨isCompleteShape_of_structure hf O.prod_edgeParameters S hpair, S, x₀, ρ, hvol, hρ, hdev⟩

end SpineCalculus

end
