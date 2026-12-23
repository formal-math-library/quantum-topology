import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcChart
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereLists

/-!
# The path of a list in a window over a boundary point

A sphere of open bordisms is shrunk when over each face it is another one restricted to smaller
intervals about the same centres.  In a window between the two radii each list of crossings then
lies on one path along the framings, on which a parameter of the window increases.

## Main definitions

* `CobordismLow.DimensionOne.IsSphereShrinking`: a sphere restricted to smaller intervals.
* `CobordismLow.DimensionOne.IsListPath`: the path of a list in the window.
* `CobordismLow.DimensionOne.timeBand`: the times spanned by the intervals.

## Main results

* `CobordismLow.DimensionOne.IsSphereShrinking.exists_isListPath`: each list has a path.
-/

open CategoryTheory Simplicial Set Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ}

/-- A sphere is another one restricted to intervals of a smaller radius about the same centres. -/
structure IsSphereShrinking (σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d)
    (D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len) : Prop where
  /-- The wide bordisms have the intervals of `D`. -/
  intervals_wide : ∀ f, (sphereFace σw f).family.intervals = D.grid (facePoint f)
  /-- The small bordisms have the intervals of `D'`. -/
  intervals_small : ∀ f, (sphereFace σs f).family.intervals = D'.grid (facePoint f)
  /-- The centres agree. -/
  centre_eq : D'.centre = D.centre
  /-- The small radii are smaller. -/
  radius_lt : ∀ s, D'.radius s < D.radius s
  /-- On each face the small bordism shrinks the wide one. -/
  shrinking : ∀ f, IsShrinking (sphereFace σw f).str (sphereFace σs f).str

variable (D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len)

/-- The lower edge of the window between two radii. -/
noncomputable def windowStart : C(BoundaryPoints (l + 1), ℝ) :=
  ⟨fun s ↦ D.centre 0 s - (D.radius s + D'.radius s) / 2, by fun_prop⟩

/-- The upper edge of the window between two radii. -/
noncomputable def windowEnd : C(BoundaryPoints (l + 1), ℝ) :=
  ⟨fun s ↦ D.centre (Fin.last _) s + (D.radius s + D'.radius s) / 2, by fun_prop⟩

/-- The times from the lower edge of the first interval to the upper edge of the last. -/
def timeBand (s : BoundaryPoints (l + 1)) : Set ℝ :=
  Icc (D.centre 0 s - D.radius s) (D.centre (Fin.last _) s + D.radius s)

variable {D D'} {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}

namespace IsSphereShrinking

variable (H : IsSphereShrinking σw σs D D')

include H

/-- The window lies between the intervals of the two radii. -/
theorem window_lt (s : BoundaryPoints (l + 1)) :
    (D.centre 0 s - D.radius s < windowStart D D' s ∧
      windowStart D D' s < D.centre 0 s - D'.radius s) ∧
    (D.centre (Fin.last _) s + D'.radius s < windowEnd D D' s ∧
      windowEnd D D' s < D.centre (Fin.last _) s + D.radius s) := by
  have := H.radius_lt s
  simp only [windowStart, windowEnd, ContinuousMap.coe_mk]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The window is not empty. -/
theorem windowStart_le (s : BoundaryPoints (l + 1)) : windowStart D D' s ≤ windowEnd D D' s := by
  obtain ⟨⟨-, h₁⟩, h₂, -⟩ := H.window_lt s
  linarith [D'.radius_pos s, D.monotone_centre s (Fin.zero_le (Fin.last (d.2.unop 0).len))]

end IsSphereShrinking

variable (σw σs) (τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len))

/-- The position in the small sphere of a crossing of the first vertex carried to a point of a
face. -/
noncomputable def carriedPos (f : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    (p : Lists.Pt (d.2.unop 0).len) : Canon.Bordism.Ambient 1 :=
  (crossingPos (k := fun i ↦ (d.2.unop i).len) (sphereFace σs f).family t (spherePt σs τ f t p)).1

variable (D D')

/-- A path through the crossings of a list over a point of a face, in the window, on which a
function increases. -/
structure IsListPath {N : ℕ}
    (h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ) (β : Fin d.1)
    (c : List (Lists.Pt (d.2.unop 0).len)) (f : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    (γ : ℝ → Canon.Bordism.Ambient 1) (x₀ x₁ : ℝ) (x : Fin c.length → ℝ) : Prop where
  /-- The parameters form an interval. -/
  lt : x₀ < x₁
  /-- The path follows the framing. -/
  isFramingPath : IsFramingPath (sphereFace σw f).str t γ (Icc x₀ x₁)
  /-- It lies in the part of the label. -/
  mem_part : ∀ z ∈ Icc x₀ x₁, (γ z, t) ∈ (sphereFace σw f).family.part β
  /-- Its image is the piece in the window of the component of each crossing of the list. -/
  image_eq : ∀ p ∈ c, γ '' Icc x₀ x₁ =
    connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p) ∩
      (fun e ↦ e.2 0) ⁻¹' Icc (windowStart D D' (facePoint f t)) (windowEnd D D' (facePoint f t))
  /-- It starts on an end of the window. -/
  end₀ : (γ x₀).2 0 = windowStart D D' (facePoint f t) ∨
    (γ x₀).2 0 = windowEnd D D' (facePoint f t)
  /-- It stops on an end of the window. -/
  end₁ : (γ x₁).2 0 = windowStart D D' (facePoint f t) ∨
    (γ x₁).2 0 = windowEnd D D' (facePoint f t)
  /-- In between it is inside the window. -/
  inner : ∀ z ∈ Ioo x₀ x₁, (γ z).2 0 ∈
    Ioo (windowStart D D' (facePoint f t)) (windowEnd D D' (facePoint f t))
  /-- The crossings come in the order of the list. -/
  strictMono : StrictMono x
  /-- They come strictly between the ends. -/
  mem_Ioo : ∀ j, x j ∈ Ioo x₀ x₁
  /-- They are the carried crossings of the list. -/
  pos : ∀ j, γ (x j) = carriedPos σs τ f t c[j]
  /-- It meets the centres only at these crossings. -/
  centre : ∀ z ∈ Icc x₀ x₁, ∀ j', (γ z).2 0 = D'.centre j' (facePoint f t) →
    ∃ j : Fin c.length, z = x j ∧ c[j].1.1 = j'
  /-- The function is continuous along the path. -/
  continuousOn : ContinuousOn (fun z ↦ h (projLinear 1 N (γ z), facePoint f t)) (Icc x₀ x₁)
  /-- The function increases along the path. -/
  increasing : StrictMonoOn (fun z ↦ h (projLinear 1 N (γ z), facePoint f t)) (Icc x₀ x₁)

variable {D D' σw σs τ}

/-- The time of a carried crossing is the centre of its level. -/
theorem IsSphereShrinking.time_carriedPos (H : IsSphereShrinking σw σs D D') (f : Fin (l + 2))
    (t : Canon.TopologicalSimplex l) (p : Lists.Pt (d.2.unop 0).len) :
    (carriedPos σs τ f t p).2 0 = D'.centre p.1.1 (facePoint f t) := by
  show ((sphereFace σs f).family.intervals 0).midTime (spherePt σs τ f t p).1.1 t = _
  rw [H.intervals_small, IntervalData.mid_grid, spherePt_mark]

/-- A path of a framing in coordinates has the field as derivative. -/
theorem hasDerivWithinAt_projLinear {N : ℕ} (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0)
    {f : Fin (l + 2)} {t : Canon.TopologicalSimplex l} {γ : ℝ → Canon.Bordism.Ambient 1}
    {X : Set ℝ} (hγ : IsFramingPath (sphereFace σw f).str t γ X) {z : ℝ} (hz : z ∈ X) :
    (projLinear 1 N (γ z), facePoint f t) ∈ sphereCoords σw N ∧
      HasDerivWithinAt (fun z ↦ projLinear 1 N (γ z))
        (sphereField σw N (projLinear 1 N (γ z), facePoint f t)) X z := by
  have hN' : ∀ p ∈ (sphereFace σw f).family.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦
    hN _ (mem_sphereTotal_facePoint_iff.2 hp) j hj
  obtain ⟨hmem, hd⟩ := hγ.isFlowPath hN' z hz
  refine ⟨(mem_sphereCoords_facePoint_iff σw).2 hmem, ?_⟩
  refine hd.congr_deriv ?_
  simp only [coordField, sphereField, sphereVec_facePoint, inclPoint_eq]

/-- Each list has a path in the window over each point of a face, on which a parameter of the
window increases. -/
theorem IsSphereShrinking.exists_isListPath (H : IsSphereShrinking σw σs D D')
    (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ) {N : ℕ}
    (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0)
    {h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ}
    (hh : IsSmoothAlongFibres h univ)
    (hpos : ∀ q ∈ sphereCoords σw N,
      q.1.2 0 ∈ Icc (windowStart D D' q.2) (windowEnd D D' q.2) →
        0 < fibreDeriv h q (sphereField σw N q))
    {β : Fin d.1} {c : List (Lists.Pt (d.2.unop 0).len)}
    (hc : c ∈ ((simplexFunctor τ).obj 0).lists β) (f : Fin (l + 2))
    (t : Canon.TopologicalSimplex l) :
    ∃ γ x₀ x₁ x, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x := by
  obtain ⟨⟨hlo₀, hlo⟩, hhi, hhi₀⟩ := H.window_lt (facePoint f t)
  have hmid : ∀ j, ((sphereFace σw f).family.intervals 0).midTime j t =
      D.centre j (facePoint f t) :=
    fun j ↦ by
      rw [H.intervals_wide]; exact IntervalData.mid_grid (k := fun i ↦ (d.2.unop i).len) D _ j t
  have hr := D'.radius_pos (facePoint f t)
  have hmap := (mem_lists_crossingFamily (k := fun i ↦ (d.2.unop i).len)
    (hasNoCompactPiece_sphereFace σs f) (sphereFace σs f).str t).1 (map_spherePt_mem_lists w f t hc)
  obtain ⟨γ, x₀, x₁, x, hlt, hγ, -, himg, h₀, h₁, hint, hx, hxj, hcent⟩ :=
    (H.shrinking f).exists_listArc (hasNoCompactPiece_sphereFace σw f)
      (hasNoCompactPiece_sphereFace σs f) hmap.1
      (α := windowStart D D' (facePoint f t)) (β := windowEnd D D' (facePoint f t))
      (by rw [H.intervals_wide]; exact hlo₀) (by rw [hmid]; linarith) (by rw [hmid]; linarith)
      (by rw [H.intervals_wide]; exact hhi₀)
  let x' : Fin c.length → ℝ := fun j ↦ x (Fin.cast (List.length_map _).symm j)
  have hget : ∀ j : Fin c.length, (c.map (spherePt σs τ f t))[Fin.cast (List.length_map _).symm j] =
      spherePt σs τ f t c[j] := fun j ↦ by simp
  have hpx : ∀ j, γ (x' j) = carriedPos σs τ f t c[j] := fun j ↦
    (hxj _).2.trans (by rw [hget]; rfl)
  have hne : 0 < c.length := List.length_pos_of_ne_nil fun e ↦
    hmap.1.1 (by rw [e]; rfl)
  -- the label along the path
  have hpart : ∀ z ∈ Icc x₀ x₁, (γ z, t) ∈ (sphereFace σw f).family.part β := by
    have hflow : ∀ {y z}, y ∈ Icc x₀ x₁ → z ∈ Icc x₀ x₁ → y < z →
        Flows (σ := (sphereFace σw f).family) (sphereFace σw f).str t (γ y) (γ z) :=
      fun {y z} hy hz hyz ↦ ⟨γ, y, z, hyz, hγ.mono (Icc_subset_Icc hy.1 hz.2), rfl, rfl⟩
    have hbase : (γ (x' ⟨0, hne⟩), t) ∈ (sphereFace σw f).family.part β := by
      have hp := isCrossing_spherePt w f t (Lists.Family.mem_points hc (List.getElem_mem hne))
      have hlab := hmap.2 _ (List.mem_map_of_mem (List.getElem_mem hne))
      rw [hp.crossingLab_eq] at hlab
      have hm := mem_part_crossingLabel (sphereFace σs f).family
        (⟨_, hp.mem⟩ : crossings (sphereFace σs f).family _)
      rw [Option.some.inj hlab, (H.shrinking f).part_eq] at hm
      rw [hpx]
      exact hm.1
    intro z hz
    rcases lt_trichotomy z (x' ⟨0, hne⟩) with hlt | rfl | hlt
    · obtain ⟨β', hβ'⟩ := mem_iUnion.1 (hγ.mem hz)
      by_contra hne'
      exact disjoint_left.1 ((sphereFace σw f).family.disjoint (fun e : β' = β ↦ hne' (e ▸ hβ')))
        ((hflow hz (Ioo_subset_Icc_self (hxj _).1) hlt).mem_part hβ') hbase
    · exact hbase
    · exact (hflow (Ioo_subset_Icc_self (hxj _).1) hz hlt).mem_part hbase
  -- the parameter along the path
  have hd : ∀ z ∈ Icc x₀ x₁, HasDerivWithinAt
      (fun z ↦ h (projLinear 1 N (γ z), facePoint f t))
      (fibreDeriv h (projLinear 1 N (γ z), facePoint f t)
        (sphereField σw N (projLinear 1 N (γ z), facePoint f t))) (Icc x₀ x₁) z := fun z hz ↦
    (hh.hasFDerivAt (q := (projLinear 1 N (γ z), facePoint f t)) trivial).comp_hasDerivWithinAt
      (f := fun z ↦ projLinear 1 N (γ z)) z (hasDerivWithinAt_projLinear hN hγ hz).2
  have hcont : ContinuousOn (fun z ↦ h (projLinear 1 N (γ z), facePoint f t)) (Icc x₀ x₁) :=
    fun z hz ↦ (hd z hz).continuousWithinAt
  refine ⟨γ, x₀, x₁, x', hlt, hγ, hpart, fun p hp ↦ ?_, h₀, h₁, hint,
    fun i j hij ↦ hx hij, fun j ↦ (hxj _).1, hpx, fun z hz j' hzt ↦ ?_, hcont,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun z hz ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [himg (Fin.cast (List.length_map _).symm ⟨j, hj⟩), hget]
    rfl
  · rw [H.centre_eq, ← hmid] at hzt
    obtain ⟨j, hj, hlev⟩ := hcent z hz j' hzt
    refine ⟨Fin.cast (List.length_map _) j, hj, ?_⟩
    rw [show (c.map (spherePt σs τ f t))[j] = spherePt σs τ f t c[Fin.cast (List.length_map _) j]
      from hget (Fin.cast (List.length_map _) j), spherePt_mark] at hlev
    exact hlev
  · rw [interior_Icc] at hz
    have hz' := Ioo_subset_Icc_self hz
    rw [((hd z hz').hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv]
    refine hpos _ (hasDerivWithinAt_projLinear hN hγ hz').1 ?_
    exact Ioo_subset_Icc_self (hint z hz)

end CobordismLow.DimensionOne
