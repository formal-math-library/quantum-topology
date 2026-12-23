/-
The intersection number of a circle and an arc that joins its two sides.
-/
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# A separating curve and an arc from one side to the other

Let `X` be a Hausdorff space without a closed set `P` of punctures, and let `f` be a continuous
function on the whole space. An arc from a puncture with `f < c` to a puncture with `f > c` meets
the level set `f = c` after all isotopies of `X` with compact support, because these extend to the
punctures by the identity. So if the arc meets the level set once, the geometric intersection
number is one.

## Main results

* `ComplementaryLemmas.geometricIntersection_eq_one_of_separating`: the intersection number of a level set
  and an arc between punctures on its two sides.
* `ComplementaryLemmas.geometricIntersection_parallel_eq_one`: a parallel of the punctured sphere and an
  arc from pole to pole.
-/

open Set Topology
open scoped unitInterval

namespace ComplementaryLemmas

variable {M : Type*} {P : Set M}

open Classical in
/-- The extension of a self-map of the complement of `P` by the identity on `P`. -/
noncomputable def fill (h : ↥Pᶜ → ↥Pᶜ) (x : M) : M := if hx : x ∈ Pᶜ then h ⟨x, hx⟩ else x

/-- On the complement of `P` the extension is the given map. -/
theorem fill_coe (h : ↥Pᶜ → ↥Pᶜ) (x : ↥Pᶜ) : fill h x = h x := dif_pos x.2

/-- The extension is the identity on `P`. -/
theorem fill_of_mem (h : ↥Pᶜ → ↥Pᶜ) {x : M} (hx : x ∈ P) : fill h x = x := dif_neg fun h => h hx

variable [TopologicalSpace M]

/-- A continuous map with compact support extends continuously. -/
theorem continuous_fill [T2Space M] (hP : IsClosed P) {h : ↥Pᶜ → ↥Pᶜ} (hc : Continuous h)
    {K : Set ↥Pᶜ} (hK : IsCompact K) (hs : ∀ x ∉ K, h x = x) : Continuous (fill h) := by
  have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ P
  · refine continuousAt_id.congr ?_
    have : (Subtype.val '' K)ᶜ ∈ 𝓝 x := hK'.isOpen_compl.mem_nhds fun ⟨y, _, hy⟩ => y.2 (hy ▸ hx)
    filter_upwards [this] with y hy
    by_cases hyP : y ∈ P
    · exact (fill_of_mem h hyP).symm
    · rw [← Subtype.coe_mk (p := (· ∈ Pᶜ)) y hyP, fill_coe, hs]
      · rfl
      · exact fun hyK => hy ⟨_, hyK, rfl⟩
  · have h1 : IsOpenEmbedding (Subtype.val : ↥Pᶜ → M) := hP.isOpen_compl.isOpenEmbedding_subtypeVal
    rw [← Subtype.coe_mk (p := (· ∈ Pᶜ)) x hx, ← h1.continuousAt_iff]
    exact (continuous_subtype_val.comp hc).continuousAt.congr
      (Filter.Eventually.of_forall fun y => (fill_coe h y).symm)

/-- An arc between punctures on the two sides of a level set meets it after all isotopies with
compact support. -/
theorem nonempty_inter_image [T2Space M] (hP : IsClosed P) {f : M → ℝ} (hf : Continuous f) {c : ℝ}
    (hPc : ∀ p ∈ P, f p ≠ c) {a : C(I, M)} (h0 : a 0 ∈ P) (h1 : a 1 ∈ P) (hc0 : f (a 0) < c)
    (hc1 : c < f (a 1)) {h k : ↥Pᶜ ≃ₜ ↥Pᶜ} {K L : Set ↥Pᶜ} (hK : IsCompact K)
    (hs : ∀ x ∉ K, h x = x) (hL : IsCompact L) (ks : ∀ x ∉ L, k x = x) :
    (h '' {x : ↥Pᶜ | f x = c} ∩ k '' {x : ↥Pᶜ | ↑x ∈ range a}).Nonempty := by
  have hs' : ∀ x ∉ K, h.symm x = x := fun x hx => by rw [h.symm_apply_eq, hs x hx]
  have hcont : Continuous fun t => f (fill h.symm (fill k (a t))) :=
    hf.comp ((continuous_fill hP h.symm.continuous hK hs').comp
      ((continuous_fill hP k.continuous hL ks).comp a.continuous))
  have hfix : ∀ p ∈ P, fill h.symm (fill k p) = p := fun p hp => by
    rw [fill_of_mem k hp, fill_of_mem _ hp]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨0, by simpa only [hfix _ h0] using hc0.le⟩ ⟨1, by simpa only [hfix _ h1] using hc1.le⟩
  have htP : a t ∉ P := fun hp => hPc _ hp (by simpa only [hfix _ hp] using ht)
  let x : ↥Pᶜ := ⟨a t, htP⟩
  have hx : fill k (a t) = k x := fill_coe k x
  refine ⟨k x, ⟨h.symm (k x), ?_, h.apply_symm_apply _⟩, ⟨x, ⟨t, rfl⟩, rfl⟩⟩
  simp only [hx, fill_coe] at ht
  exact ht

/-- **A separating level set and an arc that meets it once.** Let `P` be a closed set of punctures
on which `f` does not take the value `c`. If an arc leads from a puncture with `f < c` to a puncture
with `f > c` and meets the level set `f = c` in one point, their geometric intersection number in
the complement of `P` is one. -/
theorem geometricIntersection_eq_one_of_separating [T2Space M] (hP : IsClosed P) {f : M → ℝ}
    (hf : Continuous f) {c : ℝ} (hPc : ∀ p ∈ P, f p ≠ c) {a : C(I, M)} (h0 : a 0 ∈ P)
    (h1 : a 1 ∈ P) (hc0 : f (a 0) < c) (hc1 : c < f (a 1)) {C D : Set ↥Pᶜ}
    (hC : C = {x : ↥Pᶜ | f x = c}) (hD : D = {x : ↥Pᶜ | ↑x ∈ range a})
    (hCD : (C ∩ D).encard = 1) : geometricIntersection C D = 1 := by
  refine le_antisymm ?_ ?_
  · have hid : ∀ A : Set ↥Pᶜ, Surface.IsotopicWithCompactSupport A A := fun A =>
      ⟨fun _ => .refl _, continuous_snd, rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩, image_id A⟩
    exact (iInf₂_le_of_le C D (iInf₂_le_of_le (hid C) (hid D) le_rfl)).trans hCD.le
  · refine le_iInf₂ fun C' D' => le_iInf₂ fun hC' hD' => ?_
    obtain ⟨h, -, -, ⟨K, hK, hs⟩, rfl⟩ := hC'
    obtain ⟨k, -, -, ⟨L, hL, ks⟩, rfl⟩ := hD'
    rw [Set.one_le_encard_iff_nonempty, hC, hD]
    exact nonempty_inter_image hP hf hPc h0 h1 hc0 hc1 hK (hs 1) hL (ks 1)

/-- **A parallel of a punctured sphere and an arc from pole to pole** that meets it once have
geometric intersection number one. The poles `(±1, 0, 0)` are punctures, and no puncture lies on
the parallel. -/
theorem geometricIntersection_parallel_eq_one
    {P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hP : P.Finite) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hPc : ∀ p ∈ P, p.1 0 ≠ c)
    {a : C(I, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (h0 : a 0 ∈ P) (h1 : a 1 ∈ P)
    (ha0 : (a 0).1 0 = -1) (ha1 : (a 1).1 0 = 1) {C D : Set ↥Pᶜ}
    (hC : C = {x : ↥Pᶜ | x.1.1 0 = c}) (hD : D = {x : ↥Pᶜ | ↑x ∈ range a})
    (hCD : (C ∩ D).encard = 1) : geometricIntersection C D = 1 :=
  geometricIntersection_eq_one_of_separating hP.isClosed
    (f := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 0) (by fun_prop) hPc h0 h1
    (by rw [ha0]; exact hc.1) (by rw [ha1]; exact hc.2) hC hD hCD

end ComplementaryLemmas
