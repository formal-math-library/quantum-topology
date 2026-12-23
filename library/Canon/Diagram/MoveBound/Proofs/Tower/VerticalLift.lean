/-
Vertical lifts over the cusps.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.MovedVertices
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood

/-!
# Vertical lifts over the cusps

In the coordinate of a cusp a straight simplex whose vertices lie vertically above those of
another one lies vertically above that one, which says in the hyperboloid model that it is in the
cone on that simplex and the null vector of the cusp.  Given a map of the points that commutes with
the group, the points of high horoballs can be sent, commuting with the group, to a fixed height
above their images.

## Main definitions

* `LowDimensionalTopology.Tower.IsAboveSimplex`: a point vertically above a straight simplex.

## Main results

* `LowDimensionalTopology.Tower.isAboveSimplex_straightPoint`: simplices on vertices above others.
* `LowDimensionalTopology.Tower.exists_verticalLift`: the equivariant lift.
* `LowDimensionalTopology.Tower.vertex_mem_of_mem_support_homotopyTo`: the vertices of the homotopy.
-/

open Finsupp Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Manifold3.Straighten Set
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The point `w` is vertically above a point of the straight simplex with vertices `u`. -/
def IsAboveSimplex (u : ι → UpperHalfSpace) (w : UpperHalfSpace) : Prop :=
  ∃ s, w.z = (straightPoint u s).z ∧ (straightPoint u s).t ≤ w.t

/-- The sum of the first and last coordinates of a point of the hyperboloid. -/
theorem toHyperboloid_zero_add_three (p : UpperHalfSpace) :
    toHyperboloid p 0 + toHyperboloid p 3 = (Complex.normSq p.z + p.t ^ 2) / p.t := by
  have hp := p.t_pos
  simp only [toHyperboloid, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  ring

/-- A straight simplex on vertices vertically above others is vertically above their simplex. -/
theorem isAboveSimplex_straightPoint_of_le {v u : ι → UpperHalfSpace}
    (hz : ∀ j, (v j).z = (u j).z) (ht : ∀ j, (u j).t ≤ (v j).t) (w : stdSimplex ℝ ι) :
    IsAboveSimplex u (straightPoint v w) := by
  classical
  set α : ι → ℝ := fun j => w j * ((u j).t / (v j).t) with hα
  have hα0 : ∀ j, 0 ≤ α j := fun j =>
    mul_nonneg (stdSimplex.zero_le w j) (div_nonneg (u j).t_pos.le (v j).t_pos.le)
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < w j := by
    by_contra! h
    exact one_ne_zero ((stdSimplex.sum_eq_one w).symm.trans
      (Finset.sum_eq_zero fun i _ => (h i).antisymm (stdSimplex.zero_le w i)))
  have hS : 0 < ∑ j, α j := Finset.sum_pos' (fun j _ => hα0 j)
    ⟨j₀, Finset.mem_univ _, mul_pos hj₀ (div_pos (u j₀).t_pos (v j₀).t_pos)⟩
  set s : stdSimplex ℝ ι := ⟨fun j => α j / ∑ i, α i, fun j => div_nonneg (hα0 j) hS.le,
    by rw [← Finset.sum_div, div_self hS.ne']⟩ with hs
  set X := weightedSum v w
  set Y := weightedSum u α with hY
  have hYmem : Y ∈ futureCone := by
    have e : Y = (∑ i, α i) • weightedSum u s := by
      simp only [hY, weightedSum, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      show α j = (∑ i, α i) * (α j / ∑ i, α i)
      field_simp
    rw [e]
    have h := weightedSum_mem_futureCone u s
    refine ⟨?_, by simpa using mul_pos hS h.2⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hS (mul_neg_of_pos_of_neg hS h.1)
  have hray : straightPoint u s = rayPoint Y := by
    have e : weightedSum u s = (∑ i, α i)⁻¹ • Y := by
      simp only [hY, weightedSum, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      show α j / (∑ i, α i) = _
      rw [div_eq_inv_mul]
    rw [straightPoint, e, rayPoint_smul (inv_pos.2 hS) hYmem]
  have hX : X ∈ futureCone := weightedSum_mem_futureCone v w
  have hcomp : ∀ f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, (∀ j, f (toHyperboloid (v j)) =
      (u j).t / (v j).t * f (toHyperboloid (u j))) → f X = f Y := fun f hf => by
    simp only [X, hY, weightedSum, map_sum, map_smul, smul_eq_mul, hα, hf, mul_assoc]
  have h1 : X 1 = Y 1 := hcomp (LinearMap.proj 1) fun j => by
    have := (u j).t_pos
    have := (v j).t_pos
    simp only [LinearMap.proj_apply, toHyperboloid, Matrix.cons_val_one, Matrix.cons_val, hz j]
    field_simp
  have h2 : X 2 = Y 2 := hcomp (LinearMap.proj 2) fun j => by
    have := (u j).t_pos
    have := (v j).t_pos
    simp only [LinearMap.proj_apply, toHyperboloid, Matrix.cons_val, hz j]
    field_simp
  have h03 : X 0 - X 3 = Y 0 - Y 3 := by
    have h := hcomp ((LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 3) fun j => by
      have := (u j).t_pos
      have := (v j).t_pos
      simp only [LinearMap.sub_apply, LinearMap.proj_apply, toHyperboloid_zero_sub_three]
      field_simp
    simpa only [LinearMap.sub_apply, LinearMap.proj_apply] using h
  have hsum : Y 0 + Y 3 ≤ X 0 + X 3 := by
    simp only [X, hY, weightedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add, toHyperboloid_zero_add_three]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (u j).t_pos
    have hv := (v j).t_pos
    rw [hα, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (stdSimplex.zero_le w j)
    rw [show (u j).t / (v j).t * ((Complex.normSq (u j).z + (u j).t ^ 2) / (u j).t) =
      (Complex.normSq (u j).z + (u j).t ^ 2) / (v j).t by field_simp, hz j]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (pow_le_pow_left₀ (u j).t_pos.le (ht j) 2)) hv.le
  refine ⟨s, ?_, ?_⟩
  · change (rayPoint X).z = _
    rw [rayPoint_z hX, hray, rayPoint_z hYmem, h1, h2, h03]
  · change _ ≤ (rayPoint X).t
    rw [rayPoint_t hX, hray, rayPoint_t hYmem, h03]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (sub_pos_of_mem_futureCone hYmem).le
    rw [lorentz_apply, lorentz_apply]
    have hd := sub_pos_of_mem_futureCone hYmem
    have e : (X 0 - X 3) * (X 0 + X 3) = (Y 0 - Y 3) * (X 0 + X 3) := by rw [h03]
    rw [h1, h2]
    linarith [mul_le_mul_of_nonneg_left hsum hd.le]

/-- A straight simplex whose vertices are vertically above those of `u`, with repetitions, is
vertically above the simplex on `u`. -/
theorem isAboveSimplex_straightPoint {v : ι → UpperHalfSpace} {u : κ → UpperHalfSpace} (f : ι → κ)
    (hz : ∀ j, (v j).z = (u (f j)).z) (ht : ∀ j, (u (f j)).t ≤ (v j).t) (w : stdSimplex ℝ ι) :
    IsAboveSimplex u (straightPoint v w) := by
  obtain ⟨s, h1, h2⟩ := isAboveSimplex_straightPoint_of_le (u := u ∘ f) hz ht w
  exact ⟨stdSimplex.map f s, by rwa [straightPoint_map], by rwa [straightPoint_map]⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- **The vertical lift.**  For a map `φ` commuting with the group there is one sending a point
`γ (g i • w)` above height `T ≥ 1` to `γ` of the point of height `H` over `φ (g i • w)`. -/
theorem exists_verticalLift (C : CuspSystem S k) {T H : ℝ} (hT : 1 ≤ T) (hH : 0 < H)
    {φ : UpperHalfSpace → UpperHalfSpace} (hφ : ∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p)) :
    ∃ ψ : UpperHalfSpace → UpperHalfSpace, (∀ g ∈ S.Γ, ∀ p, ψ (g p) = g (ψ p)) ∧
      ∀ i, ∀ γ ∈ S.Γ, ∀ w : UpperHalfSpace, T < w.t →
        ψ (γ (C.g i • w)) = γ (C.g i • mk ((C.g i)⁻¹ • φ (C.g i • w)).z H hH) := by
  classical
  let ψ : UpperHalfSpace → UpperHalfSpace := fun x =>
    if h : ∃ u : Fin k × S.Γ, x ∈ u.2.1 '' highPart (C.g u.1) T then
      h.choose.2.1 (C.g h.choose.1 •
        mk ((C.g h.choose.1)⁻¹ • h.choose.2.1⁻¹ (φ x)).z H hH)
    else x
  have hdef : ∀ i, ∀ γ ∈ S.Γ, ∀ w : UpperHalfSpace, T < w.t →
      ψ (γ (C.g i • w)) = γ (C.g i • mk ((C.g i)⁻¹ • φ (C.g i • w)).z H hH) := by
    intro i γ hγ w hw
    have h : ∃ u : Fin k × S.Γ, γ (C.g i • w) ∈ u.2.1 '' highPart (C.g u.1) T :=
      ⟨(i, ⟨γ, hγ⟩), _, ⟨w, hw, rfl⟩, rfl⟩
    simp only [ψ, dif_pos h]
    obtain ⟨_, ⟨w', hw', rfl⟩, hxy⟩ := h.choose_spec
    set δ := h.choose.2.1
    set j := h.choose.1
    have hmem : δ⁻¹ * γ ∈ S.Γ := S.Γ.mul_mem (S.Γ.inv_mem h.choose.2.2) hγ
    have hmap : (δ⁻¹ * γ) (C.g i • w) = C.g j • w' := by
      rw [IsometryEquiv.mul_apply, ← hxy]
      exact δ.symm_apply_apply _
    obtain ⟨hij, hcl⟩ := C.eq_of_meet i j _ hmem
      ⟨_, ⟨_, ⟨w, hT.trans_lt hw, rfl⟩, hmap⟩, ⟨w', hT.trans_lt hw', rfl⟩⟩
    rw [← hij]
    obtain ⟨b, hb⟩ := exists_translation_of_mem_closure (C.apply_m i) (C.apply_l i) hcl
    have h1 : δ⁻¹ (φ (γ (C.g i • w))) = (δ⁻¹ * γ) (φ (C.g i • w)) := by
      rw [hφ γ hγ, IsometryEquiv.mul_apply]
    rw [h1, ← smul_inv_smul (C.g i) (φ (C.g i • w)), hb, inv_smul_smul, inv_smul_smul, mk_z]
    have h2 := hb (mk ((C.g i)⁻¹ • φ (C.g i • w)).z H hH)
    simp only [mk_z, mk_t] at h2
    rw [← h2, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  refine ⟨ψ, fun g hg p => ?_, hdef⟩
  by_cases hp : ∃ u : Fin k × S.Γ, p ∈ u.2.1 '' highPart (C.g u.1) T
  · obtain ⟨⟨i, γ, hγ⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := hp
    rw [hdef i γ hγ w hw]
    exact hdef i (g * γ) (S.Γ.mul_mem hg hγ) w hw
  · have hgp : ¬∃ u : Fin k × S.Γ, g p ∈ u.2.1 '' highPart (C.g u.1) T := by
      rintro ⟨⟨i, γ, hγ⟩, y, hy, hyp⟩
      exact hp ⟨(i, ⟨g⁻¹ * γ, S.Γ.mul_mem (S.Γ.inv_mem hg) hγ⟩), y, hy, by
        rw [IsometryEquiv.mul_apply, hyp]; exact g.symm_apply_apply p⟩
    simp only [ψ, dif_neg hp, dif_neg hgp]

/-- A cone has its apex as first vertex and then the vertices of its base. -/
theorem cone_apply_vertex_mem {n : ℕ} {b : UpperHalfSpace} {ρ : C(Splx n, UpperHalfSpace)}
    {V : Set UpperHalfSpace} (hb : b ∈ V) (hρ : ∀ i, ρ (stdSimplex.vertex i) ∈ V)
    (i : Fin (n + 2)) : cone b ρ (stdSimplex.vertex i) ∈ V := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cone_apply, show coneWeights (stdSimplex.vertex 0 : Splx (n + 1)) = stdSimplex.vertex 0 from
      Subtype.ext (funext fun i => by fin_cases i <;> simp [coneWeights]), straightPoint_vertex]
    exact hb
  · have h := ContinuousMap.congr_fun (cone_comp_face_zero b ρ) (stdSimplex.vertex j)
    rw [ContinuousMap.comp_apply,
      show face n 0 (stdSimplex.vertex j) = stdSimplex.vertex ((0 : Fin (n + 2)).succAbove j) from
        stdSimplex.map_vertex _ j, Fin.succAbove_zero] at h
    rw [h]
    exact hρ j

/-- The simplices of the homotopy have their vertices among those of the simplex and their
images. -/
theorem vertex_mem_of_mem_support_homotopyTo (φ : UpperHalfSpace → UpperHalfSpace)
    {V : Set UpperHalfSpace} :
    ∀ {n : ℕ} {σ : C(Splx n, UpperHalfSpace)}, (∀ i, σ (stdSimplex.vertex i) ∈ V) →
      (∀ i, φ (σ (stdSimplex.vertex i)) ∈ V) →
      homotopyTo φ n (single σ 1) ∈
        supported ℤ ℤ {ρ : C(Splx (n + 1), UpperHalfSpace) | ∀ i, ρ (stdSimplex.vertex i) ∈ V} := by
  have hcone : ∀ {n : ℕ} {b : UpperHalfSpace} {ρ : C(Splx n, UpperHalfSpace)}, b ∈ V →
      (∀ i, ρ (stdSimplex.vertex i) ∈ V) → coneChain b n (single ρ 1) ∈
        supported ℤ ℤ {τ : C(Splx (n + 1), UpperHalfSpace) | ∀ i, τ (stdSimplex.vertex i) ∈ V} :=
    fun hb hρ => by
      rw [coneChain_single]
      exact single_mem_supported ℤ 1 fun i => cone_apply_vertex_mem hb hρ i
  have hstr : ∀ {n : ℕ} {σ : C(Splx n, UpperHalfSpace)},
      (∀ i, φ (σ (stdSimplex.vertex i)) ∈ V) →
      ∀ i, straightenTo φ σ (stdSimplex.vertex i) ∈ V := fun hv i => by
    rw [straightenTo, straightSimplex_apply, straightPoint_vertex]
    exact hv i
  intro n
  induction n with
  | zero => exact fun hσ hv => by rw [homotopyTo_single_zero]; exact hcone (hσ 0) (hstr hv)
  | succ n ih =>
    intro σ hσ hv
    rw [homotopyTo_single, map_sub, map_sub]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (hcone (hσ 0) (hstr hv)) (hcone (hσ 0) hσ)) ?_
    have hface : homotopyTo φ n (sbdry UpperHalfSpace n (single σ 1)) ∈ supported ℤ ℤ
        {ρ : C(Splx (n + 1), UpperHalfSpace) | ∀ i, ρ (stdSimplex.vertex i) ∈ V} := by
      simp only [sbdry_single, map_sum, map_zsmul]
      have he : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)),
          σ.comp (face n i) (stdSimplex.vertex j) = σ (stdSimplex.vertex (i.succAbove j)) :=
        fun i j => congrArg σ (stdSimplex.map_vertex i.succAbove j)
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (ih (fun j => by rw [he]; exact hσ _) fun j => by rw [he]; exact hv _)
    rw [supported_eq_span_single] at hface
    refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.comap
      (coneChain (σ (stdSimplex.vertex 0)) (n + 1))
      (supported ℤ ℤ {τ : C(Splx (n + 1 + 1), UpperHalfSpace) |
        ∀ i, τ (stdSimplex.vertex i) ∈ V})) hface
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hcone (hσ 0) hρ

end LowDimensionalTopology.Tower

end
