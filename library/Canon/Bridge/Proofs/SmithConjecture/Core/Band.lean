/-
The levels of the band of a part of a level, and the manifold left without the open band.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.PL.BandComplement

/-!
# Levels of a band

Every level of the band of a compact part `S` of the level zero is the image of `S` under the
flow, so is compact, and connected with `S`; invariant data give invariant levels and an invariant
complement. The two rims of the band are open and closed in the boundary of the complement.

## Main results

* `SmithConjecture.bandLevel_eq_image`, `isCompact_bandLevel`, `isConnected_bandLevel`,
  `hasPLEulerChar_bandLevel`: one level.
* `SmithConjecture.isCompact_closedBand`: the closed band.
* `SmithConjecture.bandLevel_subset_plBoundary`, `exists_isOpen_bandLevel`: a rim in the boundary.
* `SmithConjecture.mapsTo_levelBand`: the band of an invariant part is invariant.
-/

open Set Function Topology Geometry
open scoped Classical

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {P : E → ℝ} {S : Set E} {η r t : ℝ}

/-- A point of the level zero slid to a level. -/
theorem levelFlow_spec_level (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0) (ht : |t| < η) {y : E} (hy : y ∈ S) :
    levelFlow K P y t ∈ levelBand K P η S ∧ vertexMap K P (levelFlow K P y t) = t ∧
      levelFlow K P (levelFlow K P y t) 0 = y := by
  obtain ⟨hyK, hy0⟩ := hS y hy
  have hyη : |vertexMap K P y| < η := by rw [hy0, abs_zero]; exact (abs_nonneg t).trans_lt ht
  refine ⟨levelFlow_mem_levelBand hP hy hyK hy0 ht, (levelFlow_spec hP hyK hyη ht).2.1, ?_⟩
  rw [levelFlow_levelFlow hP hyK hyη ht, ← hy0, levelFlow_self]

/-- A point of the band slid back to its level from the level zero. -/
theorem levelFlow_zero_levelFlow (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {x : E}
    (hx : x ∈ levelBand K P η S) :
    levelFlow K P (levelFlow K P x 0) (vertexMap K P x) = x := by
  rw [levelFlow_levelFlow hP hx.1 hx.2.1 (by simpa using (abs_nonneg _).trans_lt hx.2.1),
    levelFlow_self]

/-- A point of the band slid to a level stays in the band. -/
theorem levelFlow_mem_band (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {x : E}
    (hx : x ∈ levelBand K P η S) (ht : |t| < η) :
    levelFlow K P x t ∈ levelBand K P η S ∧ vertexMap K P (levelFlow K P x t) = t := by
  have h := (levelFlow_spec hP hx.1 hx.2.1 ht).2.1
  refine ⟨⟨levelFlow_mem hP hx.1 hx.2.1 ht, by rwa [h], ?_⟩, h⟩
  rw [levelFlow_levelFlow hP hx.1 hx.2.1 ht]
  exact hx.2.2

/-- A level of the band is the flowed image of the part of the level zero. -/
theorem bandLevel_eq_image (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0) (ht : |t| < η) :
    {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} = (fun y ↦ levelFlow K P y t) '' S := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨levelFlow K P x 0, hx.1.2.2, ?_⟩) ?_
  · show levelFlow K P (levelFlow K P x 0) t = x
    have h := levelFlow_zero_levelFlow hP hx.1
    rwa [show vertexMap K P x = t from hx.2] at h
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(levelFlow_spec_level hP hS ht hy).1, (levelFlow_spec_level hP hS ht hy).2.1⟩

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite)
  (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0)
include hK hP hS

omit [FiniteDimensional ℝ E] hK hP in
/-- A point of the level zero is in the band of a positive width. -/
theorem mem_levelBand_of_mem (hη : 0 < η) {y : E} (hy : y ∈ S) : y ∈ levelBand K P η S := by
  obtain ⟨hyK, hy0⟩ := hS y hy
  refine ⟨hyK, by rwa [hy0, abs_zero], ?_⟩
  rwa [← hy0, levelFlow_self]

/-- Sliding to a level is continuous on a part of the band. -/
theorem continuousOn_levelFlow_level (hη : 0 < η) :
    ContinuousOn (fun y ↦ levelFlow K P y t) S :=
  (continuousOn_levelFlow hP hK).comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
    ⟨⟨(hS y hy).1, by show |vertexMap K P y| < η; rwa [(hS y hy).2, abs_zero]⟩, trivial⟩

/-- A level of the band of a compact part is compact. -/
theorem isCompact_bandLevel (hSc : IsCompact S) (ht : |t| < η) :
    IsCompact {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} :=
  bandLevel_eq_image hP hS ht ▸ hSc.image_of_continuousOn
    (continuousOn_levelFlow_level hK hP hS ((abs_nonneg t).trans_lt ht))

/-- A level of the band of a connected part is connected. -/
theorem isConnected_bandLevel (hSc : _root_.IsConnected S) (ht : |t| < η) :
    _root_.IsConnected {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} :=
  bandLevel_eq_image hP hS ht ▸ hSc.image _
    (continuousOn_levelFlow_level hK hP hS ((abs_nonneg t).trans_lt ht))

/-- The closed band of a compact part is compact. -/
theorem isCompact_closedBand (hSc : IsCompact S) (hrη : r < η) :
    IsCompact {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ r} := by
  convert (isCompact_levelBand hP hK hSc hS hrη).1 using 1
  ext x
  exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1.trans_lt hrη, h.2.2⟩, h.2.1⟩⟩

/-- A level of the band of a part open in the level zero has the Euler characteristic of the
part. -/
theorem hasPLEulerChar_bandLevel (hSc : IsCompact S)
    (hSo : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}) {χ : ℤ}
    (hχ : HasPLEulerChar S χ) (ht : |t| < η) :
    HasPLEulerChar {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} χ := by
  have h0 : |(0 : ℝ)| < η := by simpa using (abs_nonneg t).trans_lt ht
  have h := (hasPLEulerChar_level hK hP hS hSc hSo h0).1
  rw [show {x | x ∈ levelBand K P η S ∧ vertexMap K P x = 0} = S by
    rw [bandLevel_eq_image hP hS h0]
    exact (image_congr fun y hy ↦
      (by rw [← (hS y hy).2]; exact levelFlow_self : levelFlow K P y 0 = y)).trans (image_id' S)] at h
  exact hχ.unique h ▸ (hasPLEulerChar_level hK hP hS hSc hSo ht).1

omit hK hP hS

omit [FiniteDimensional ℝ E]

variable (hr : 0 < r) (ht : t = r ∨ t = -r)
include hr ht

omit [FiniteDimensional ℝ E] in
/-- The absolute value of the level of a rim. -/
theorem abs_rimLevel : |t| = r := by
  rcases ht with rfl | rfl <;> simp [abs_of_pos hr]

variable (hWb : plBoundary 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) =
    {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
      plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r})
include hWb

omit [FiniteDimensional ℝ E] in
/-- A rim lies in the boundary of the complement of the open band. -/
theorem bandLevel_subset_plBoundary : {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} ⊆
    plBoundary 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) :=
  fun _ hx ↦ hWb ▸ .inl ⟨hx.1, hx.2 ▸ abs_rimLevel hr ht⟩

/-- A rim is open in the boundary of the complement of the open band, in a closed manifold. -/
theorem exists_isOpen_bandLevel [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hS : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0) (hSc : IsCompact S) (hrη : r < η)
    (hb : plBoundary 3 K.space = ∅) :
    ∃ U, IsOpen U ∧ {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} = U ∩
      plBoundary 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) := by
  have htη : |(-t)| < η := by rw [abs_neg, abs_rimLevel hr ht]; exact hrη
  refine ⟨_, (isCompact_bandLevel hK hP hS hSc htη).isClosed.isOpen_compl, Set.Subset.antisymm
    (fun x hx ↦ ⟨fun h ↦ ?_, bandLevel_subset_plBoundary hr ht hWb hx⟩) ?_⟩
  · have : t = -t := hx.2.symm.trans h.2
    rcases ht with rfl | rfl <;> linarith
  · rintro x ⟨hn, hx⟩
    rw [hWb, hb, empty_sdiff, union_empty] at hx
    refine ⟨hx.1, ?_⟩
    have he : |vertexMap K P x| = |t| := hx.2.trans (abs_rimLevel hr ht).symm
    exact (abs_eq_abs.1 he).resolve_right fun e ↦ hn ⟨hx.1, e⟩

omit hr ht hWb

variable {g : E ≃L[ℝ] E} (hg : ∀ s ∈ K.faces, s.image g ∈ K.faces)
  (hgP : ∀ v, {v} ∈ K.faces → P (g v) = P v) (hgS : MapsTo g S S) (hgK : MapsTo g K.space K.space)
include hg hgP hgS hgK

omit [FiniteDimensional ℝ E] in
/-- The band of an invariant part is invariant, and so is the value on it. -/
theorem mapsTo_levelBand {x : E} (hx : x ∈ levelBand K P η S) :
    g x ∈ levelBand K P η S ∧ vertexMap K P (g x) = vertexMap K P x := by
  have h := vertexMap_symm_eq hg hx.1 hgP
  refine ⟨⟨hgK hx.1, by rw [h]; exact hx.2.1, ?_⟩, h⟩
  rw [levelFlow_symm hg hgP hx.1]
  exact hgS hx.2.2

omit [FiniteDimensional ℝ E] in
/-- The complement of an open invariant band is invariant. -/
theorem mapsTo_exterior {p : ℕ} (hp : ∀ x, g^[p + 1] x = x) :
    MapsTo g (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r})
      (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) := by
  have hit : ∀ (i : ℕ) (y : E), y ∈ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r} →
      g^[i] y ∈ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r} := fun i ↦ by
    refine MapsTo.iterate (fun y hy ↦ ?_) i
    obtain ⟨h₁, h₂⟩ := mapsTo_levelBand hg hgP hgS hgK hy.1
    exact ⟨h₁, h₂ ▸ hy.2⟩
  intro x hx
  refine ⟨hgK hx.1, fun h ↦ hx.2 ?_⟩
  have := hit p _ h
  rwa [← iterate_succ_apply, hp] at this

end SmithConjecture
