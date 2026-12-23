import Canon.Topology.Instances.ProjectiveSpace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace FinRealProjectiveSpace

variable {n : ℕ}

/-- The quotient map `ℝⁿ⁺¹ ∖ 0 → RPⁿ`, `v ↦ ℝv`, is a quotient map for the topology of `RPⁿ`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isQuotientMap_mk (n : ℕ) :
    @IsQuotientMap _ (FinRealProjectiveSpace n) _ _
      (fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} => Projectivization.mk ℝ v.1 v.2) :=
  isQuotientMap_quotient_mk'

/-- The affine open set `Uⱼ = {[v] | vⱼ ≠ 0}` of `RPⁿ`, the domain of the `j`-th affine chart.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def affineDomain (n : ℕ) (j : Fin (n + 1)) : Set (FinRealProjectiveSpace n) :=
  {p | Projectivization.lift (fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} => v.1 j ≠ 0)
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
      have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [h, zero_smul])
      simp only [h, PiLp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ht, false_or]) p}

/-- `[v] ∈ Uⱼ` iff `vⱼ ≠ 0`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem mk_mem_affineDomain {j : Fin (n + 1)} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n) ∈ affineDomain n j ↔ v j ≠ 0 :=
  Iff.rfl

/-- `Uⱼ` is open in `RPⁿ`: its preimage `{vⱼ ≠ 0}` in `ℝⁿ⁺¹ ∖ 0` is open.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isOpen_affineDomain (j : Fin (n + 1)) : IsOpen (affineDomain n j) := by
  rw [← (isQuotientMap_mk n).isOpen_preimage]
  exact isOpen_ne_fun ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
    continuous_const

/-- The `j`-th affine coordinates `[v] ↦ (v_{σ i} / vⱼ)ᵢ ∈ ℝⁿ`, `σ = j.succAbove` the increasing
enumeration of the indices `≠ j`; a chart on `Uⱼ`. Off `Uⱼ` (`vⱼ = 0`) it is `0`, Lean's `x / 0`,
a convention outside the chart's domain; `affineCoord_mk` holds there too.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def affineCoord (j : Fin (n + 1)) : FinRealProjectiveSpace n → EuclideanSpace ℝ (Fin n) :=
  Projectivization.lift
    (fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} =>
      WithLp.toLp 2 fun i => v.1 (j.succAbove i) / v.1 j)
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
      have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [h, zero_smul])
      ext i
      simp only [h, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht])

/-- The affine coordinates of `[v]` are `(v_{σ i} / vⱼ)ᵢ`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineCoord_mk (j : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    affineCoord j (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n) =
      WithLp.toLp 2 fun i => v (j.succAbove i) / v j :=
  rfl

/-- The point `(y₀, …, 1, …, yₙ₋₁) ∈ ℝⁿ⁺¹` with `1` in place `j` and `y` in the other places.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def affineLift (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) j 1 (WithLp.ofLp y))

/-- The `j`-th coordinate of `(y₀, …, 1, …, yₙ₋₁)` is `1`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
@[simp] theorem affineLift_apply_same (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    affineLift j y j = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j 1 (WithLp.ofLp y)

/-- The coordinate `σ i` of `(y₀, …, 1, …, yₙ₋₁)` is `yᵢ`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
@[simp] theorem affineLift_apply_succAbove (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : affineLift j y (j.succAbove i) = y i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 1 (WithLp.ofLp y) i

/-- `(y₀, …, 1, …, yₙ₋₁) ≠ 0`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineLift_ne_zero (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    affineLift j y ≠ 0 := fun h => by
  have := affineLift_apply_same j y
  rw [h] at this
  exact zero_ne_one this

/-- Each coordinate of `y ↦ (y₀, …, 1, …, yₙ₋₁)` is `C^∞` (a constant or a coordinate of `y`).

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_affineLift_apply (j a : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin n) => affineLift j y a := by
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp only [affineLift_apply_same]
    exact contDiff_const
  · simp only [affineLift_apply_succAbove]
    exact contDiff_piLp_apply 2

/-- The inverse `y ↦ [y₀ : … : 1 : … : yₙ₋₁]` of the `j`-th affine chart, `ℝⁿ → Uⱼ`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def affineInv (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) : FinRealProjectiveSpace n :=
  Projectivization.mk ℝ (affineLift j y) (affineLift_ne_zero j y)

/-- The inverse chart `y ↦ [y₀ : … : 1 : … : yₙ₋₁]` is continuous.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem continuous_affineInv (j : Fin (n + 1)) : Continuous (affineInv (n := n) j) := by
  have h : Continuous (affineLift (n := n) j) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun a => (contDiff_affineLift_apply j a).continuous)
  exact (isQuotientMap_mk n).continuous.comp (h.subtype_mk (affineLift_ne_zero j))

/-- The affine coordinates of `[y₀ : … : 1 : … : yₙ₋₁]` are `y`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineCoord_affineInv (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    affineCoord j (affineInv j y) = y := by
  ext i
  simp [affineInv, affineCoord_mk]

/-- On `Uⱼ`, the inverse chart undoes the affine coordinates: `[v] = [v / vⱼ]`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem affineInv_affineCoord (j : Fin (n + 1)) {p : FinRealProjectiveSpace n}
    (hp : p ∈ affineDomain n j) : affineInv j (affineCoord j p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
  have hj : v j ≠ 0 := hp
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(v j)⁻¹, ?_⟩
  ext a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp [affineCoord_mk, inv_mul_cancel₀ hj]
  · simp [affineCoord_mk, div_eq_inv_mul]

/-- The `j`-th affine chart of `RPⁿ`: `Uⱼ → ℝⁿ`, `[v] ↦ (v_{σ i} / vⱼ)ᵢ`, a homeomorphism of the
open set `Uⱼ = {vⱼ ≠ 0}` onto all of `ℝⁿ`, with inverse `y ↦ [y₀ : … : 1 : … : yₙ₋₁]`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def affineChart (j : Fin (n + 1)) :
    OpenPartialHomeomorph (FinRealProjectiveSpace n) (EuclideanSpace ℝ (Fin n)) where
  toFun := affineCoord j
  invFun := affineInv j
  source := affineDomain n j
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    show affineLift j y j ≠ 0
    simp
  left_inv' _ hp := affineInv_affineCoord j hp
  right_inv' y _ := affineCoord_affineInv j y
  open_source := isOpen_affineDomain j
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [(isQuotientMap_mk n).continuousOn_isOpen_iff (isOpen_affineDomain j)]
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousOn.div
      ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousOn fun v hv => hv
  continuousOn_invFun := (continuous_affineInv j).continuousOn

/-- The `n + 1` sets `Uⱼ` cover `RPⁿ`: a nonzero `v` has a nonzero coordinate.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_mem_affineDomain (p : FinRealProjectiveSpace n) : ∃ j, p ∈ affineDomain n j := by
  induction p using Projectivization.ind with
  | h v hv =>
  by_contra h
  push Not at h
  exact hv (by ext a; exact not_not.1 (h a))

/-- `RPⁿ` is a charted space over `ℝⁿ`: its atlas is the `n + 1` affine charts, and the chart at
`p` is an affine chart whose domain holds `p`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (FinRealProjectiveSpace n) where
  atlas := range affineChart
  chartAt p := affineChart (Classical.choose (exists_mem_affineDomain p))
  mem_chart_source p := Classical.choose_spec (exists_mem_affineDomain p)
  chart_mem_atlas _ := mem_range_self _

/-- The transition `y ↦ (w_{σ i} / w_k)ᵢ`, `w = (y₀, …, 1, …, yₙ₋₁)`, from the chart `j` to the
chart `k` is `C^∞` where `w_k ≠ 0`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiffOn_affineCoord_comp_affineInv (j k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (affineCoord k ∘ affineInv (n := n) j) {y | affineLift j y k ≠ 0} := by
  have e : affineCoord k ∘ affineInv (n := n) j =
      fun y => WithLp.toLp 2 fun i => affineLift j y (k.succAbove i) / affineLift j y k := rfl
  rw [e]
  refine contDiffOn_piLp' 2 fun i => ?_
  exact ((contDiff_affineLift_apply j _).contDiffOn).div
    (contDiff_affineLift_apply j k).contDiffOn fun y hy => hy

/-- `RPⁿ` is a smooth (`C^∞`) manifold modelled on `ℝⁿ`: the transition map between the affine
charts `j` and `k` is `y ↦ (w_{σ i} / w_k)ᵢ`, `w = (y₀, …, 1, …, yₙ₋₁)`, smooth where `w_k ≠ 0`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instIsManifold (n : ℕ) : IsManifold (𝓡 n) ∞ (FinRealProjectiveSpace n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩
  refine (contDiffOn_affineCoord_comp_affineInv j k).mono ?_
  rintro y ⟨⟨-, hy⟩, -⟩
  exact hy

/-- `y ↦ (y₀, …, 1, …, yₙ₋₁)` is `C^∞`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiff_affineLift (j : Fin (n + 1)) : ContDiff ℝ ∞ (affineLift (n := n) j) :=
  contDiff_piLp' 2 fun a => contDiff_affineLift_apply j a

/-- `w ↦ (w_{σ i} / wⱼ)ᵢ`, the chart `j` read on `ℝⁿ⁺¹`, is `C^∞` on `{wⱼ ≠ 0}`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contDiffOn_affineCoord_mk (j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
      (WithLp.toLp 2 fun i => w (j.succAbove i) / w j : EuclideanSpace ℝ (Fin n)))
      {w | w j ≠ 0} :=
  contDiffOn_piLp' 2 fun _ =>
    (contDiff_piLp_apply 2).contDiffOn.div (contDiff_piLp_apply 2).contDiffOn fun _ hw => hw

/-- The smooth structure of the affine charts is Milnor–Stasheff's: a function `f : RPⁿ → ℝ` is
`C^∞` for it iff `f ∘ q` is `C^∞` on `ℝⁿ⁺¹ ∖ 0`, `q v = ℝv`. (`f ∘ q` is written on all of
`ℝⁿ⁺¹` with the value `0` at `v = 0`, a value that smoothness on the open set `v ≠ 0` ignores.)

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem contMDiff_iff_contDiffOn_comp_mk {f : FinRealProjectiveSpace n → ℝ} :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ↔
      ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
        if h : v = 0 then 0 else f (Projectivization.mk ℝ v h)) {v | v ≠ 0} := by
  have hmem : ∀ j : Fin (n + 1),
      affineChart (n := n) j ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (FinRealProjectiveSpace n) :=
    fun j => IsManifold.subset_maximalAtlas (mem_range_self j)
  constructor
  · intro hf
    have hg : ∀ j, ContDiff ℝ ∞ (f ∘ affineInv (n := n) j) := fun j => by
      rw [← contMDiff_iff_contDiff]
      exact contMDiffOn_univ.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hmem j)))
    intro v hv
    obtain ⟨j, hj⟩ :=
      exists_mem_affineDomain (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n)
    have hW : {w : EuclideanSpace ℝ (Fin (n + 1)) | w j ≠ 0} ∈ 𝓝 v :=
      (isOpen_ne_fun (PiLp.continuous_apply 2 _ j) continuous_const).mem_nhds hj
    refine (ContDiffOn.contDiffAt ?_ hW).contDiffWithinAt
    refine ((hg j).comp_contDiffOn (contDiffOn_affineCoord_mk j)).congr fun w hw => ?_
    have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0]; rfl)
    simp only [hw0, dite_false, Function.comp_apply]
    rw [← affineCoord_mk j w hw0]
    exact (congrArg f (affineInv_affineCoord j (p := Projectivization.mk ℝ w hw0) hw)).symm
  · intro hF
    have hg : ∀ j, ContDiff ℝ ∞ (f ∘ affineInv (n := n) j) := fun j => by
      have e : f ∘ affineInv (n := n) j = (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
          if h : v = 0 then 0 else f (Projectivization.mk ℝ v h)) ∘ affineLift j := by
        funext y
        simp [affineLift_ne_zero, affineInv]
      rw [e]
      exact hF.comp_contDiff (contDiff_affineLift j) fun y => affineLift_ne_zero j y
    intro p
    obtain ⟨j, hj⟩ := exists_mem_affineDomain p
    have h : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (affineDomain n j) :=
      ((contMDiff_iff_contDiff.2 (hg j)).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (hmem j))).congr fun q hq => by
          simp only [Function.comp_apply]
          exact (congrArg f (affineInv_affineCoord j hq)).symm
    exact h.contMDiffAt ((isOpen_affineDomain j).mem_nhds hj)

/-- Two nonzero vectors with the same `(vₐ v_b / ‖v‖²)_{a b}` span the same line.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; §3.3 (projection matrices); Gallier, Notes on Convex
Sets, Polytopes, Polyhedra, arXiv:0805.0292, Definition 5.1.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_smul_eq_of_mul_div_eq {m : ℕ} {v w : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0)
    (hw : w ≠ 0) (h : ∀ a b, v a * v b / ‖v‖ ^ 2 = w a * w b / ‖w‖ ^ 2) : ∃ t : ℝ, t • v = w := by
  obtain ⟨a, hva⟩ : ∃ a, v a ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (by ext a; exact h0 a)
  have hN : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hM : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have haa := h a a
  rw [div_eq_div_iff hN.ne' hM.ne'] at haa
  have hwa : w a ≠ 0 := by
    intro h0
    exact mul_ne_zero (mul_ne_zero hva hva) hM.ne' (by rw [haa, h0]; ring)
  refine ⟨w a / v a, ?_⟩
  ext b
  have hab := h a b
  rw [div_eq_div_iff hN.ne' hM.ne'] at hab
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_iff hva]
  apply mul_left_cancel₀ (mul_ne_zero hwa hN.ne')
  linear_combination (-v b) * haa + v a * hab

/-- `RPⁿ` is Hausdorff: `[v] ↦ (vₐ v_b / ‖v‖²)_{a b}` (the matrix of orthogonal projection onto the
line, Milnor–Stasheff's `f_ij`) is continuous and injective into a Hausdorff space.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §3.3.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instT2Space (n : ℕ) : T2Space (FinRealProjectiveSpace n) := by
  let F : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} → Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun v a b => v.1 a * v.1 b / ‖v.1‖ ^ 2
  have hF : ∀ (a b : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0}) (t : ℝ),
      a = t • (b : EuclideanSpace ℝ (Fin (n + 1))) → F a = F b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
    have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [h, zero_smul])
    have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
    funext i k
    simp only [F, h, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  let Φ : FinRealProjectiveSpace n → Fin (n + 1) → Fin (n + 1) → ℝ := Projectivization.lift F hF
  have hΦ : Continuous Φ := by
    refine (isQuotientMap_mk n).continuous_iff.2 ?_
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have hc : ∀ c, Continuous fun v : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0} => v.1 c :=
      fun c => (PiLp.continuous_apply 2 _ c).comp continuous_subtype_val
    exact ((hc a).mul (hc b)).div (continuous_subtype_val.norm.pow 2)
      fun v => pow_ne_zero 2 (norm_ne_zero_iff.2 v.2)
  refine T2Space.of_injective_continuous (f := Φ) ?_ hΦ
  intro p q hpq
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h w hw =>
  obtain ⟨t, ht⟩ := exists_smul_eq_of_mul_div_eq hw hv fun a b =>
    (congrFun (congrFun hpq a) b).symm
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨t, ht⟩

/-- `proj : Sⁿ → RPⁿ`, `x ↦ ℝx`, is continuous.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem continuous_proj (n : ℕ) : Continuous (proj n) :=
  (isQuotientMap_mk n).continuous.comp
    (continuous_subtype_val.subtype_mk fun x => ne_zero_of_mem_unit_sphere x)

/-- `proj : Sⁿ → RPⁿ` is onto: `[v] = [v / ‖v‖]`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem surjective_proj (n : ℕ) : Function.Surjective (proj n) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])⟩, ?_⟩
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖v‖⁻¹, rfl⟩

/-- `RPⁿ` is compact: it is the image of the compact sphere `Sⁿ` under `proj`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Gallier, Notes on Convex Sets, Polytopes, Polyhedra,
arXiv:0805.0292.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
instance instCompactSpace (n : ℕ) : CompactSpace (FinRealProjectiveSpace n) :=
  (surjective_proj n).compactSpace (continuous_proj n)

/-- `RPⁿ` is homeomorphic to `ℙ ℝ (Fin (n + 1) → ℝ)` (both with the quotient topology of the
nonzero vectors), by `[v] ↦ [v]` along `EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ (Fin (n + 1) → ℝ)`:
the form in which the library's `unorientedGenerator` writes `ℝPⁱ`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def homeomorphPi (n : ℕ) : FinRealProjectiveSpace n ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ) where
  toFun := Projectivization.map (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).injective
  invFun := Projectivization.map (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => rfl
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => rfl
  continuous_toFun := by
    refine (isQuotientMap_mk n).continuous_iff.2 ?_
    exact continuous_quotient_mk'.comp
      (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine (isQuotientMap_quotient_mk' (X := {v : Fin (n + 1) → ℝ // v ≠ 0})).continuous_iff.2 ?_
    exact (isQuotientMap_mk n).continuous.comp
      (((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk
        fun (v : {v : Fin (n + 1) → ℝ // v ≠ 0}) h => v.2 (congrArg (WithLp.ofLp (p := 2)) h))

/-- `RPⁿ` as a closed smooth `n`-manifold over a point: the compact Hausdorff `C^∞` manifold
`FinRealProjectiveSpace n` modelled on `ℝⁿ` without boundary, with the constant map to `PUnit`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Ch. 6, opening section,
construction (2) 'Grassmann manifolds again'; Møller, From singular chains to Alexander Duality,
1.77; Friedl, Algebraic topology I-VI.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
def singularManifold (n : ℕ) : SingularManifold.{0} PUnit.{1} ∞ (𝓡 n) where
  M := FinRealProjectiveSpace n
  f _ := PUnit.unit
  hf := continuous_const

end FinRealProjectiveSpace
