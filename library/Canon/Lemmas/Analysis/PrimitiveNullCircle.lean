/-
Circle-valued functions that are locally primitives of `a db`.
-/
import Canon.Lemmas.Analysis.PrimitiveNullImage
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Circle-valued primitives of `a db` are constant

A continuous function on a connected compact space with values in `ℝ / pℤ` which, near every
point, is the class of `F (γ x) - G (τ x)` for data as in `PrimitiveNullImage.IsPrimitiveAlong` is
constant: its values form a connected null set.

## Main results

* `PrimitiveNullImage.exists_eq_const`.
-/

open MeasureTheory Set Filter Topology

namespace PrimitiveNullImage

universe u

/-- A connected subset of the circle whose preimage in the line is null has at most one point. -/
theorem subsingleton_of_isPreconnected {p : ℝ} [hp : Fact (0 < p)] {S : Set (AddCircle p)}
    (hS : IsPreconnected S) (h0 : volume ((QuotientAddGroup.mk : ℝ → AddCircle p) ⁻¹' S) = 0) :
    S.Subsingleton := by
  intro c hc d hd
  by_contra hne
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  -- a gap on the right of `r` separates the two points
  set T : Set ℝ := (QuotientAddGroup.mk : ℝ → AddCircle p) ⁻¹' S
  obtain ⟨s, hs, hsd⟩ : ∃ s ∈ Ioo r (r + p), (s : AddCircle p) = d := by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico r (r + p), (s : AddCircle p) = d :=
      ⟨_, (AddCircle.equivIco p r d).2, AddCircle.coe_equivIco⟩
    exact ⟨s, ⟨hs.1.lt_of_ne fun h => hne (congrArg _ h), hs.2⟩, rfl⟩
  have hgap : ∀ u v : ℝ, u < v → ∃ w ∈ Ioo u v, w ∉ T := fun u v huv => by
    by_contra hcon
    push Not at hcon
    exact absurd (measure_mono_null hcon h0) (by simp [Real.volume_Ioo, huv])
  obtain ⟨u, hu, huT⟩ := hgap r s hs.1
  obtain ⟨v, hv, hvT⟩ := hgap s (r + p) hs.2
  let π : ℝ → AddCircle p := QuotientAddGroup.mk
  have hA : IsOpen (π '' Ioo u v) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hB : IsOpen (π '' Ioo v (u + p)) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have huv : u < v := hu.2.trans hv.1
  have hvu : v < u + p := hv.2.trans_le (add_le_add hu.1.le le_rfl)
  have hcov : S ⊆ π '' Ioo u v ∪ π '' Ioo v (u + p) := by
    intro e he
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Ico u (u + p), (w : AddCircle p) = e :=
      ⟨_, (AddCircle.equivIco p u e).2, AddCircle.coe_equivIco⟩
    rcases lt_trichotomy w v with h | h | h
    · exact Or.inl ⟨w, ⟨hw.1.lt_of_ne fun h' => huT (h' ▸ he : u ∈ T), h⟩, rfl⟩
    · exact absurd he (h ▸ hvT)
    · exact Or.inr ⟨w, ⟨h, hw.2⟩, rfl⟩
  have hrA : ((r + p : ℝ) : AddCircle p) = r := AddCircle.coe_add_period p r
  obtain ⟨e, -, ⟨w₁, hw₁, rfl⟩, w₂, hw₂, he⟩ := hS _ _ hA hB hcov
    ⟨d, hd, s, ⟨hu.2, hv.1⟩, hsd⟩
    ⟨r, hc, r + p, ⟨hv.2, by linarith [hu.1]⟩, hrA⟩
  have hw₁' : w₁ ∈ Ico u (u + p) := ⟨hw₁.1.le, hw₁.2.trans hvu⟩
  have hw₂' : w₂ ∈ Ico u (u + p) := ⟨(huv.trans hw₂.1).le, hw₂.2⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hw₂' hw₁').1 he
  linarith [hw₁.2, hw₂.1]

/-- **Constancy.**  A continuous circle-valued function on a connected compact space that is
locally the class of `F (γ x) - G (τ x)` is constant. -/
theorem exists_eq_const {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    {p : ℝ} [Fact (0 < p)] {ψ : X → AddCircle p} (hψ : Continuous ψ) {τ : X → ℝ} {G : ℝ → ℝ}
    (hloc : ∀ x, ∃ V : Set X, V ∈ 𝓝 x ∧ ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (U : Set E) (F a b : E → ℝ) (γ : ↥V → E) (T : Set ℝ)
      (α β : ℝ → ℝ) (C : ℝ), IsPrimitiveAlong U F a b γ (fun y : ↥V => τ (y : X)) T α β G C ∧
        ∀ y : ↥V, ψ (y : X) = ((F (γ y) - G (τ (y : X)) : ℝ) : AddCircle p)) :
    ∃ c, ∀ x, ψ x = c := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨0, fun x => h.elim x⟩
  obtain ⟨x₀⟩ := h
  refine ⟨ψ x₀, fun x => ?_⟩
  choose V hV E i₁ i₂ i₃ U F a b γ T α β C hdata hψeq using hloc
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover V hV
  let R : Set ℝ := ⋃ y ∈ s, ⋃ k : ℤ,
    (fun r => r + k • p) '' range fun z : V y => F y (γ y z) - G (τ z)
  have hR : volume R = 0 := (measure_biUnion_null_iff s.countable_toSet).2 fun y _ =>
    measure_iUnion_null fun k => by
      rw [image_add_right, measure_preimage_add_right]
      exact volume_range_sub_eq_zero (hdata y)
  refine subsingleton_of_isPreconnected (isPreconnected_range hψ) (measure_mono_null ?_ hR)
    (mem_range_self x) (mem_range_self x₀)
  intro r hr
  obtain ⟨z, hz⟩ := hr
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hs.symm ▸ mem_univ z : z ∈ ⋃ y ∈ s, V y)
  rw [hψeq y ⟨z, hzy⟩, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hz
  obtain ⟨k, hk⟩ := hz
  refine mem_iUnion₂.2 ⟨y, hy, mem_iUnion.2 ⟨k, _, ⟨⟨z, hzy⟩, rfl⟩, ?_⟩⟩
  simp only [hk]
  ring

end PrimitiveNullImage
