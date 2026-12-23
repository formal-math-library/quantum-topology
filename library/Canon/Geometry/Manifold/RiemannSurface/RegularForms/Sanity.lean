/-
Tests for the regular differentials of a curve with nodes.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Canon.Lemmas.GromovWitten.Hodge.Dimension

/-!
# Regular differentials: tests

* Without nodes the regular differentials are the holomorphic ones.
* On a stable curve of genus `g` they form a space of dimension `g`.
* On the plane with the points `0` and `1` glued, `dz/z - dz/(z - 1)` is regular, and `dz/z` and
  `dz/z + dz/(z - 1)` are not.
-/

noncomputable section

namespace RiemannSurface.RegularFormsSanity

open Filter Set
open scoped Topology

/-- A curve without nodes has its holomorphic differentials. -/
theorem regularOneForms_of_isEmpty {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [IsEmpty κ] (node : κ → X × X) :
    regularOneForms node = holomorphicOneForms X := by
  have h : branches node = ∅ := by simp [branches, range_eq_empty]
  ext ω
  simp only [regularOneForms, holomorphicOneForms, h, compl_empty, preimage_univ, inter_univ,
    IsEmpty.forall_iff, and_true]

/-- **The dimension** of the space of regular differentials is the arithmetic genus. -/
theorem finrank_stableNodalCurve {g n : ℕ} (C : StableNodalCurve g n) :
    Module.finrank ℂ (regularOneForms C.node) = g :=
  finrank_regularOneForms C

/-- The plane with `0` and `1` glued. -/
def node : Unit → ℂ × ℂ := fun _ => (0, 1)

/-- The differential `a dz/z + b dz/(z - 1)` on the plane. -/
def form (a b : ℂ) : atlas ℂ ℂ → ℂ → ℂ :=
  fun _ z => if z = 0 ∨ z = 1 then 0 else a / z + b / (z - 1)

theorem branches_node : branches node = {0, 1} := by
  simp only [branches, node, range_const, singleton_union]

theorem chart_eq (e : atlas ℂ ℂ) : e.1 = OpenPartialHomeomorph.refl ℂ :=
  chartedSpaceSelf_atlas.1 e.2

theorem hasSimplePole_zero {a b r : ℂ} : HasSimpleResidue (form a b) (0 : ℂ) r ↔ r = a := by
  have h : Tendsto (fun z : ℂ => (z - 0) * form a b ⟨_, chart_mem_atlas ℂ (0 : ℂ)⟩ z) (𝓝[≠] 0)
      (𝓝 a) := by
    have h₁ : Tendsto (fun z : ℂ => a + z * (b / (z - 1))) (𝓝[≠] 0) (𝓝 (a + 0 * (b / (0 - 1)))) :=
      ((continuousAt_const.add (continuousAt_id.mul (continuousAt_const.div
        (continuousAt_id.sub continuousAt_const) (by norm_num)))).tendsto).mono_left
          nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ne.mem_nhds (zero_ne_one' ℂ))] with z hz hz'
    have hz₀ : z ≠ 0 := hz
    rw [form, if_neg (not_or.2 ⟨hz₀, hz'⟩), sub_zero, mul_add, mul_div_cancel₀ _ hz₀]
  exact ⟨fun h' => tendsto_nhds_unique h' h, fun e => e ▸ h⟩

theorem hasSimplePole_one {a b r : ℂ} : HasSimpleResidue (form a b) (1 : ℂ) r ↔ r = b := by
  have h : Tendsto (fun z : ℂ => (z - 1) * form a b ⟨_, chart_mem_atlas ℂ (1 : ℂ)⟩ z) (𝓝[≠] 1)
      (𝓝 b) := by
    have h₁ : Tendsto (fun z : ℂ => (z - 1) * (a / z) + b) (𝓝[≠] 1) (𝓝 ((1 - 1) * (a / 1) + b)) :=
      (((continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div continuousAt_id
        one_ne_zero)).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self, zero_mul, zero_add] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ne.mem_nhds (one_ne_zero' ℂ))] with z hz hz'
    have hz₁ : z ≠ 1 := hz
    rw [form, if_neg (not_or.2 ⟨hz', hz₁⟩), mul_add, mul_div_cancel₀ _ (sub_ne_zero.2 hz₁)]
  exact ⟨fun h' => tendsto_nhds_unique h' h, fun e => e ▸ h⟩

/-- **The residues are opposite**: `a dz/z + b dz/(z - 1)` is regular exactly when `b = -a`. -/
theorem form_mem_regularOneForms_iff {a b : ℂ} : form a b ∈ regularOneForms node ↔ b = -a := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨r, h₁, h₂⟩ := h ()
    rw [← hasSimplePole_zero.1 h₁]
    exact (hasSimplePole_one.1 h₂).symm
  · rintro rfl
    refine ⟨fun e e' => ?_, fun _ => ⟨a, hasSimplePole_zero.2 rfl, hasSimplePole_one.2 rfl⟩⟩
    rw [chart_eq e, chart_eq e', branches_node]
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z _ => ?_⟩
    · have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
      have h : DifferentiableAt ℂ (fun z => a / z + -a / (z - 1)) z :=
        ((differentiableAt_const a).div differentiableAt_id hz'.1).add
          ((differentiableAt_const (-a)).div (differentiableAt_id.sub (differentiableAt_const 1))
            (sub_ne_zero.2 hz'.2))
      refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz'.1, isOpen_ne.mem_nhds hz'.2] with w h₀ h₁
      exact if_neg (not_or.2 ⟨h₀, h₁⟩)
    · have hz' : z = 0 ∨ z = 1 := by simpa [or_iff_not_imp_left] using hz
      exact if_pos hz'
    · simp [form]

end RiemannSurface.RegularFormsSanity

end
