import Canon.Analysis.Convex.LatticeRegion
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Set Submodule PointedCone

namespace LatticeRegionSanity

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The coordinate forms `f₀, f₁` on `ℝ²`. -/
abbrev proj2 : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ) := fun i => LinearMap.proj i

abbrev checker : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ {![1, 1], ![1, -1]}

/-- The lattice `2ℤ × 2ℤ ⊆ ℝ²`. -/
abbrev even2 : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ {![2, 0], ![0, 2]}

/-- If the forms `fᵢ` span the dual space, then `V_I = {v | fᵢ v = 0 for all i} = 0`.
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
theorem coordSubspace_univ_eq_bot (f : ι → Module.Dual ℝ V)
    (hf : Submodule.span ℝ (range f) = ⊤) : coordSubspace f univ = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  simp only [coordSubspace, Submodule.mem_iInf, LinearMap.mem_ker, mem_univ,
    forall_const] at hv
  have hle : Submodule.span ℝ (range f) ≤ LinearMap.ker (Module.Dual.eval ℝ V v) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [hv i])
  rw [hf] at hle
  exact (Submodule.mem_bot ℝ).2 <| (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => by
    simpa using hle (Submodule.mem_top (x := φ))

/-- `V_∅ = V`: no condition is imposed.
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
theorem coordSubspace_empty (f : ι → Module.Dual ℝ V) : coordSubspace f ∅ = ⊤ := by
  simp [coordSubspace]

/-- `V_J` agrees with Mathlib's common kernel: it is the dual coannihilator of the span of the
forms `fᵢ` with `i ∈ J`.
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
theorem coordSubspace_eq_dualCoannihilator (f : ι → Module.Dual ℝ V) (J : Set ι) :
    coordSubspace f J = (Submodule.span ℝ (f '' J)).dualCoannihilator := by
  ext v
  simp only [coordSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
    Submodule.mem_dualCoannihilator]
  constructor
  · intro h φ hφ
    refine Submodule.span_induction (p := fun φ _ => φ v = 0) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun a _ _ h => by simp [h]) hφ
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- In `ℝ²` with the coordinate forms, `(0, 1) ∈ V_{0}` and `(1, 0) ∉ V_{0}`.
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
theorem coordSubspace_proj2 :
    ![0, 1] ∈ coordSubspace proj2 {0} ∧ ![1, 0] ∉ coordSubspace proj2 {0} := by
  simp [coordSubspace]

/-- Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
theorem coordSublattice_checker :
    ![0, 2] ∈ checker.coordSublattice proj2 {0} ∧
      ![0, 1] ∉ checker.coordSublattice proj2 {0} := by
  refine ⟨Submodule.mem_inf.2 ⟨Submodule.mem_span_pair.2 ⟨1, -1, ?_⟩, ?_⟩, fun h => ?_⟩
  · ext i; fin_cases i <;> norm_num
  · simp [coordSubspace]
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (Submodule.mem_inf.1 h).1
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp [zsmul_eq_mul] at h0 h1
    have h2 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * a = 1 := by exact_mod_cast h2
    omega

/-- For `n = 1` the only codimension-one piece is `L_∅ = L`, so `M = L`.
Catalogue: nt-def-the-finite-index-sublattice-m-spanned-by-codimension-one-pie. -/
theorem axisSublattice_of_unique [Unique ι] (L : Submodule ℤ V) (f : ι → Module.Dual ℝ V) :
    L.axisSublattice f = L := by
  have h : ∀ i : ι, ({i}ᶜ : Set ι) = ∅ := fun i => by
    ext j
    simp only [mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_not]
    exact Subsingleton.elim j i
  have h0 : coordSubspace f (∅ : Set ι) = ⊤ := by simp [coordSubspace]
  simp [axisSublattice, coordSublattice, h, h0]

/-- Catalogue: nt-def-the-finite-index-sublattice-m-spanned-by-codimension-one-pie. -/
theorem axisSublattice_checker :
    ![1, 1] ∈ checker ∧ ![1, 1] ∉ checker.axisSublattice proj2 := by
  refine ⟨Submodule.subset_span (by simp), fun h => ?_⟩
  have hle : checker.axisSublattice proj2 ≤ even2 := by
    refine iSup_le (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> intro v hv <;>
      obtain ⟨hv, hJ⟩ := Submodule.mem_inf.1 hv <;>
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv <;>
      simp only [Submodule.restrictScalars_mem, coordSubspace, Submodule.mem_iInf,
        LinearMap.mem_ker] at hJ
    · have h1 := hJ 1 (by simp)
      simp [zsmul_eq_mul] at h1
      have hab : a = b := by exact_mod_cast (by linarith : (a : ℝ) = b)
      subst hab
      exact Submodule.mem_span_pair.2 ⟨a, 0, by ext j; fin_cases j <;> simp [zsmul_eq_mul]; ring⟩
    · have h0 := hJ 0 (by simp)
      simp [zsmul_eq_mul] at h0
      have hab : b = -a := by exact_mod_cast (by linarith : (b : ℝ) = -a)
      subst hab
      exact Submodule.mem_span_pair.2 ⟨0, a, by ext j; fin_cases j <;> simp [zsmul_eq_mul]; ring⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hle h)
  have h0 := congrFun hab 0
  simp [zsmul_eq_mul] at h0
  have h2 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * a = 1 := by exact_mod_cast h2
  omega

/-- Catalogue: nt-def-the-finite-index-sublattice-m-spanned-by-codimension-one-pie. -/
theorem latticeFace_checker :
    ![0, 2] ∈ checker.latticeFace proj2 {0} ∧ ![0, -2] ∉ checker.latticeFace proj2 {0} ∧
      ![2, 0] ∉ checker.latticeFace proj2 {0} := by
  have h02 : ![0, 2] ∈ checker :=
    Submodule.mem_span_pair.2 ⟨1, -1, by ext i; fin_cases i <;> norm_num⟩
  simp only [latticeFace, AddSubmonoid.mem_inf, Submodule.mem_toAddSubmonoid, coordFace,
    Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, coordCone, PointedCone.mem_dual,
    Set.forall_mem_range, LinearMap.id_apply]
  norm_num [coordSubspace, Fin.forall_fin_two, h02]

/-- If the forms `fᵢ` span the dual space, then `V_I⁺ = V_I ∩ V⁺ = 0`.
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
theorem coordFace_univ_eq_bot (f : ι → Module.Dual ℝ V)
    (hf : Submodule.span ℝ (range f) = ⊤) : coordFace f univ = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  have hv' : v ∈ coordSubspace f univ :=
    PointedCone.mem_ofSubmodule_iff.1 (Submodule.mem_inf.1 hv).1
  rw [coordSubspace_univ_eq_bot f hf] at hv'
  exact (Submodule.mem_bot _).2 ((Submodule.mem_bot ℝ).1 hv')

/-- In `ℝ²`, `(1, 0) ∈ V⁺`, while `(-1, 0) ∉ V⁺` and `(0, -1) ∉ V⁺`.
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
theorem coordCone_proj2 :
    ![1, 0] ∈ coordCone proj2 ∧ ![-1, 0] ∉ coordCone proj2 ∧ ![0, -1] ∉ coordCone proj2 := by
  simp only [coordCone, PointedCone.mem_dual, Set.forall_mem_range, LinearMap.id_apply]
  norm_num [Fin.forall_fin_two]

/-- In `ℝ²`, `(0, 1) ∈ V_{0}⁺`, while `(1, 1) ∉ V_{0}⁺` (it is not in `V_{0}`) and
`(0, -1) ∉ V_{0}⁺` (it is not in `V⁺`).
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
theorem coordFace_proj2 :
    ![0, 1] ∈ coordFace proj2 {0} ∧ ![1, 1] ∉ coordFace proj2 {0} ∧
      ![0, -1] ∉ coordFace proj2 {0} := by
  simp only [coordFace, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, coordCone,
    PointedCone.mem_dual, Set.forall_mem_range, LinearMap.id_apply]
  norm_num [coordSubspace, Fin.forall_fin_two]

/-- For `c` with all `cᵢ ≥ 0`, `V⁺` is the disjoint union of the regions `_J V⁺(c)` over all
`J ⊆ I`: a point lies in `V⁺` if and only if it lies in exactly one region.
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
theorem mem_coordCone_iff_existsUnique (f : ι → Module.Dual ℝ V) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (v : V) :
    v ∈ coordCone f ↔ ∃! J : Set ι, v ∈ coordRegion f J c := by
  have hcone : v ∈ coordCone f ↔ ∀ i, 0 ≤ f i v := by simp [coordCone]
  simp only [hcone, coordRegion, coordSlab, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hv
    refine ⟨{i | f i v < c i}, ⟨fun i hi => ⟨hv i, hi⟩, fun i hi => not_lt.1 hi⟩, ?_⟩
    rintro J ⟨hJ, hJ'⟩
    ext i
    by_cases hi : i ∈ J
    · simp [hi, (hJ i hi).2]
    · simp [hi, hJ' i hi]
  · rintro ⟨J, ⟨hJ, hJ'⟩, -⟩ i
    by_cases hi : i ∈ J
    · exact (hJ i hi).1
    · exact (hc i).trans (hJ' i hi)

/-- `_∅ V(c) = V`: no condition is imposed.
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
theorem coordSlab_empty (f : ι → Module.Dual ℝ V) (c : ι → ℝ) : coordSlab f ∅ c = univ := by
  simp [coordSlab]

/-- `_∅ V⁺(c) = {v | fᵢ v ≥ cᵢ for all i}` and `_I V⁺(c) = _I V(c)`.
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
theorem coordRegion_empty_univ (f : ι → Module.Dual ℝ V) (c : ι → ℝ) :
    coordRegion f ∅ c = {v | ∀ i, c i ≤ f i v} ∧ coordRegion f univ c = coordSlab f univ c := by
  constructor <;> ext v <;> simp [coordRegion, coordSlab]

/-- The lattice `L_J` acts on `_J V(c)` by translation.
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
theorem coordSlab_add_mem (L : Submodule ℤ V) (f : ι → Module.Dual ℝ V) {J : Set ι}
    {c : ι → ℝ} {v w : V} (hv : v ∈ coordSlab f J c) (hw : w ∈ L.coordSublattice f J) :
    v + w ∈ coordSlab f J c := by
  have hw' : ∀ i ∈ J, f i w = 0 := by
    simpa [coordSublattice, coordSubspace, Submodule.mem_iInf] using (Submodule.mem_inf.1 hw).2
  intro i hi
  rw [map_add, hw' i hi, add_zero]
  exact hv i hi

/-- In `ℝ²` with `c = (1, 1)` and `J = {0}`: `(1/2, 5) ∈ _J V⁺(c)`, while `(1, 5) ∉ _J V⁺(c)`
(the bound `f₀ < c₀` is strict) and `(1/2, 1/2) ∉ _J V⁺(c)` (`f₁ ≥ c₁` fails).
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
theorem coordRegion_proj2 :
    ![1 / 2, 5] ∈ coordRegion proj2 {0} (fun _ => 1) ∧
      ![1, 5] ∉ coordRegion proj2 {0} (fun _ => 1) ∧
      ![1 / 2, 1 / 2] ∉ coordRegion proj2 {0} (fun _ => 1) := by
  norm_num [coordRegion, coordSlab, Fin.forall_fin_two]

end LatticeRegionSanity
