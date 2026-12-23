import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.AlgebraicTopology.Bordism.Basic

open Set Topology
open scoped Manifold ContDiff

namespace FinRealProjectiveSpace

/-- The point `[1 : 2 : 3]` of `RP²` has coordinates `(2, 3)` in the chart `x₀ ≠ 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineCoord_zero_one_two_three :
    affineCoord (n := 2) 0 (affineInv 0 (WithLp.toLp 2 ![2, 3])) = WithLp.toLp 2 ![2, 3] := by
  rw [affineCoord_affineInv]

/-- The same point `[1 : 2 : 3]`, reached as the line through `(2, 4, 6)`, has coordinates
`(1/2, 3/2)` in the chart `x₁ ≠ 0` and `(1/3, 2/3)` in the chart `x₂ ≠ 0`: the coordinates are
the ratios to the chart's own coordinate, independent of the representative.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineCoord_two_four_six (h : (WithLp.toLp 2 ![2, 4, 6] : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    affineCoord (n := 2) 1 (Projectivization.mk ℝ (WithLp.toLp 2 ![2, 4, 6]) h) =
        WithLp.toLp 2 ![1 / 2, 3 / 2] ∧
      affineCoord (n := 2) 2 (Projectivization.mk ℝ (WithLp.toLp 2 ![2, 4, 6]) h) =
        WithLp.toLp 2 ![1 / 3, 2 / 3] ∧
      affineCoord (n := 2) 0 (Projectivization.mk ℝ (WithLp.toLp 2 ![2, 4, 6]) h) =
        WithLp.toLp 2 ![2, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [affineCoord_mk]
    ext i
    fin_cases i <;> simp [Fin.succAbove] <;> norm_num

/-- `[0 : 1 : 0]` lies in the chart `x₁ ≠ 0` and not in the chart `x₀ ≠ 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineDomain_zero_one_zero (h : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    (Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1, 0]) h : FinRealProjectiveSpace 2) ∉
        affineDomain 2 0 ∧
      (Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1, 0]) h : FinRealProjectiveSpace 2) ∈
        affineDomain 2 1 := by
  simp [mk_mem_affineDomain]

/-- The transition map of `RP¹` from the chart `x₀ ≠ 0` to the chart `x₁ ≠ 0` is `t ↦ 1/t`:
`[1 : t] = [1/t : 1]` for `t ≠ 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineCoord_one_affineInv_zero (t : ℝ) :
    affineCoord (n := 1) 1 (affineInv 0 (WithLp.toLp 2 ![t])) = WithLp.toLp 2 ![t⁻¹] := by
  ext i
  fin_cases i
  simp [affineInv, affineCoord_mk, affineLift, Fin.succAbove]

/-- The transition `(affineChart 0)⁻¹ ≫ affineChart 1` of `RP²` lies in the `C^∞` groupoid of
`ℝ²`: the smooth structure, applied at `RP²`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineChart_trans_mem_contDiffGroupoid :
    (affineChart (n := 2) 0).symm ≫ₕ affineChart 1 ∈ contDiffGroupoid ∞ (𝓡 2) :=
  (instIsManifold 2).compatible (mem_range_self 0) (mem_range_self 1)

/-- Milnor–Stasheff's smoothness structure, applied at `RP²`: `[v] ↦ v₀² / ‖v‖²` (the entry
`f₀₀` of part b)) is `C^∞` for the affine charts, because `v ↦ v₀² / ‖v‖²` is `C^∞` on `ℝ³ ∖ 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Gathmann, Algebraic Topology of Smooth Manifolds, Example 10.17.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contMDiff_sq_coord_div_normSq :
    ContMDiff (M := FinRealProjectiveSpace 2) (𝓡 2) 𝓘(ℝ) ∞ (Projectivization.lift
      (fun v : {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} => v.1 0 ^ 2 / ‖v.1‖ ^ 2) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
        have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [h, zero_smul])
        have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
        simp only [h, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp) : FinRealProjectiveSpace 2 → ℝ) := by
  refine contMDiff_iff_contDiffOn_comp_mk.2 ?_
  have h : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 / ‖v‖ ^ 2) {v | v ≠ 0} :=
    ((contDiff_piLp_apply 2).pow 2).contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn
      fun v hv => pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  refine h.congr fun v hv => ?_
  have hv' : v ≠ 0 := hv
  simp only [hv', dite_false]
  rfl

/-- `RP²` is Hausdorff, applied to the distinct points `[1 : 0 : 0]` and `[0 : 1 : 0]`, told apart
by the chart `x₀ ≠ 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_disjoint_open_e₀_e₁
    (h₀ : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0)
    (h₁ : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    ∃ U V : Set (FinRealProjectiveSpace 2), IsOpen U ∧ IsOpen V ∧
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0, 0]) h₀ ∈ U ∧
      Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1, 0]) h₁ ∈ V ∧ Disjoint U V := by
  apply t2_separation
  intro e
  have h : (Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0, 0]) h₀ : FinRealProjectiveSpace 2) ∈
      affineDomain 2 0 := by
    rw [mk_mem_affineDomain]
    simp
  rw [e, mk_mem_affineDomain] at h
  exact h (by simp)

/-- `RP²` is compact: every continuous real function on it is bounded.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
Definition 1.76.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem bounded_of_continuous (g : FinRealProjectiveSpace 2 → ℝ) (hg : Continuous g) :
    ∃ C, ∀ p, |g p| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hg.abs).isBounded.bddAbove
  exact ⟨C, fun p => hC ⟨p, mem_univ _, rfl⟩⟩

/-- Milnor–Stasheff's clause c): `V ⊆ P²` is open iff its preimage in `ℝ³ ∖ 0` is open.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
Definition 1.76.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isOpen_iff_isOpen_preimage (V : Set (FinRealProjectiveSpace 2)) :
    IsOpen V ↔ IsOpen ((fun v : {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} =>
      (Projectivization.mk ℝ v.1 v.2 : FinRealProjectiveSpace 2)) ⁻¹' V) :=
  (isQuotientMap_mk 2).isOpen_preimage.symm

/-- The closed manifold `RP²` over a point has two distinct points, `[1 : 0 : 0] ≠ [0 : 1 : 0]`;
it is not the degenerate `RP⁰`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem singularManifold_two_nontrivial : Nontrivial (singularManifold 2).M := by
  refine ⟨⟨affineInv (n := 2) 0 0, affineInv (n := 2) 1 0, fun e => ?_⟩⟩
  have h : affineInv (n := 2) 1 0 ∉ affineDomain 2 0 := by
    show ¬ affineLift (n := 2) 1 0 0 ≠ 0
    simp [affineLift]
  exact h (e ▸ (show affineLift (n := 2) 0 0 0 ≠ 0 by simp))

/-- The class `[RP²]` in the unoriented cobordism ring `𝔑_*`: the closed manifold of this file
is accepted by the library's `UnorientedCobordismRing.mk`.
See more: May, A concise course in algebraic topology, p. 220 (pdf p. 228), prose (`u₂ᵢ = [RP²ⁱ]`).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
noncomputable example : UnorientedCobordismRing.{0} :=
  haveI : T2Space (singularManifold 2).M := instT2Space 2
  UnorientedCobordismRing.mk (singularManifold 2)

/-- The homeomorphism to `ℙ ℝ (Fin 3 → ℝ)` sends `[1 : 2 : 3]`, reached through the chart `x₀ ≠ 0`
at `(2, 3)`, to the line of `(1, 2, 3)` and not to the line of `(1, 3, 2)` (the order of the
coordinates is kept).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem homeomorphPi_one_two_three (h : (![1, 2, 3] : Fin 3 → ℝ) ≠ 0)
    (h' : (![1, 3, 2] : Fin 3 → ℝ) ≠ 0) :
    homeomorphPi 2 (affineInv 0 (WithLp.toLp 2 ![2, 3])) = Projectivization.mk ℝ ![1, 2, 3] h ∧
      homeomorphPi 2 (affineInv 0 (WithLp.toLp 2 ![2, 3])) ≠
        Projectivization.mk ℝ ![1, 3, 2] h' := by
  have e : homeomorphPi 2 (affineInv 0 (WithLp.toLp 2 ![2, 3])) =
      Projectivization.mk ℝ ![1, 2, 3] h := by
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    ext a
    fin_cases a <;> simp [affineLift]
  refine ⟨e, fun e' => ?_⟩
  rw [e, Projectivization.mk_eq_mk_iff'] at e'
  obtain ⟨t, ht⟩ := e'
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp at h0 h1
  rw [h0] at h1
  norm_num at h1

/-- The tie to the library's `unorientedGenerator`: in even degree `i` its space `ℝPⁱ`
(`ℙ ℝ (Fin (i + 1) → ℝ)`) is homeomorphic to the closed manifold `RPⁱ` of this file.
See more: May, A concise course in algebraic topology, p. 220 (pdf p. 228), prose (`u₂ᵢ = [RP²ⁱ]`).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem singularManifold_homeomorph_unorientedGenerator {i : ℕ} (hi : Even i) :
    Nonempty ((singularManifold i).M ≃ₜ unorientedGenerator i) := by
  unfold unorientedGenerator
  rw [if_pos hi]
  exact ⟨homeomorphPi i⟩

/-- The tie applied at `i = 2`: `RP²` of this file is the space of `unorientedGenerator 2`.
See more: May, A concise course in algebraic topology, p. 220 (pdf p. 228), prose (`u₂ᵢ = [RP²ⁱ]`).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem singularManifold_two_homeomorph_unorientedGenerator :
    Nonempty ((singularManifold 2).M ≃ₜ unorientedGenerator 2) :=
  singularManifold_homeomorph_unorientedGenerator (by decide)

/-- Degenerate: `RP⁰` is a single point.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem singularManifold_zero_subsingleton : Subsingleton (singularManifold 0).M := by
  refine ⟨fun p q => ?_⟩
  have hp := affineInv_affineCoord (n := 0) 0 (p := p)
  have hq := affineInv_affineCoord (n := 0) 0 (p := q)
  obtain ⟨j, hj⟩ := exists_mem_affineDomain (n := 0) p
  obtain ⟨k, hk⟩ := exists_mem_affineDomain (n := 0) q
  fin_cases j
  fin_cases k
  rw [← hp hj, ← hq hk, Subsingleton.elim (affineCoord 0 p) (affineCoord 0 q)]

end FinRealProjectiveSpace
