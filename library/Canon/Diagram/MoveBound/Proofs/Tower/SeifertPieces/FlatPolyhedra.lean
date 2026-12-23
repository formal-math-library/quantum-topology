/-
The flat discs of a triangulated level and their rims as polyhedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCollarRims
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Lemmas.LowDimensionalTopology.Tower.FlatDiscs
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels

/-!
# Polyhedra in a triangulated level

A level carried linearly by a list of tetrahedra is a polyhedron of that many simplices, the flat
discs of numbers in it and their part in the frontier are polyhedra of bounded size, and a
relabelling of the frontier faces makes the map of the frontiers affine on boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.IsBandTriangulation.isPolyhedronWith`: the level.
* `LowDimensionalTopology.Tower.IsBandTriangulation.isPolyhedronWith_flat`: the flat discs.
* `LowDimensionalTopology.Tower.IsBandTriangulation.isPolyhedronWith_rims`: their part in the frontier.
* `LowDimensionalTopology.Tower.IsFrontierRelabelling.hasPiecesOn`: the map of the frontiers.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound for the image of one slice of a simplex under an affine map. -/
def sliceBound : ℕ := (6 * 1 ^ 2 + 128 * 200 ^ 12 + 2) ^ 12

variable {B W : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {d : ℕ × List (List ℕ)}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}

/-- **The space of the sorted labels.** -/
theorem IsBandTriangulation.space_eq (hT : IsBandTriangulation B X d P)
    (hV : ∀ t b, cornerLabel (tetraList d) (t : Fin (tetraList d).length) (b : Fin 4) = V t b) :
    tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) :=
  (iUnion_placeMap_eq_space_of_perm hT.isList fun t => ⟨1, fun a => (hV t a).symm⟩).symm

variable (hT : IsBandTriangulation B X d P)
  (hV : ∀ t b, cornerLabel (tetraList d) (t : Fin (tetraList d).length) (b : Fin 4) = V t b)
include hT hV

/-- **The level is a polyhedron.** -/
theorem IsBandTriangulation.isPolyhedronWith : IsPolyhedronWith B X := by
  refine ⟨_, hT.card_tetraList_le, fun t i => P (placeMap V t (Pi.single i 1)), ?_⟩
  rw [← hT.image_eq, hT.space_eq hV, image_iUnion]
  refine iUnion_congr fun t => ?_
  rw [← image_comp, ← convexHull_range_single]
  exact ((P ∘ₗ placeMap V t).image_convexHull _).trans (by rw [← range_comp]; rfl)

variable {y : Fin (tetraList d).length × Fin 10 → ℕ} (hW : ∀ i, y i ≤ W)
include hW

omit hV in
/-- **The flat discs are a polyhedron.** -/
theorem IsBandTriangulation.isPolyhedronWith_flat :
    IsPolyhedronWith (B * (7 * W * sliceBound)) (P '' placedBand V y {0}) := by
  classical
  have h : P '' placedBand V y {0} = ⋃ t ∈ (Finset.univ : Finset (Fin (tetraList d).length)),
      (fun v => P (placeMap V t v)) '' (Subtype.val '' flatBand y t {0}) := by
    simp only [placedBand, image_iUnion, ← image_comp, Finset.mem_univ, iUnion_true]
    rfl
  rw [h]
  refine (IsPolyhedronWith.biUnion_finset (B := 7 * W * sliceBound) Finset.univ fun t _ => ?_).mono
    ?_
  · exact isPolyhedronWith_image_flatBand (K := 1) (fun k => hW _)
      (hasPiecesOn_affine (P ∘ₗ placeMap V t).toAffineMap _)
      (P ∘ₗ placeMap V t).continuous_of_finiteDimensional.continuousOn
  · rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hT.card_tetraList_le

/-- **The rims are a polyhedron**, when points of the frontier are in faces of at most three
labels. -/
theorem IsBandTriangulation.isPolyhedronWith_rims :
    IsPolyhedronWith (B * (256 * (7 * W * sliceBound)))
      (P '' placedBand V y {0} ∩ frontier X) := by
  classical
  choose f hf using fun t => exists_discLevel_affine (x := y) (t := t)
  let E : Fin (tetraList d).length → Finset (Fin 4 → Fin 4) := fun t => Finset.univ.filter fun e =>
    ∀ v ∈ stdSimplex ℝ (Fin 4), (∀ b, b ∉ range e → v b = 0) → P (placeMap V t v) ∈ frontier X
  let S : Fin (tetraList d).length → Finset (Σ _ : Fin 7, ℕ) := fun t =>
    Finset.univ.sigma fun k : Fin 7 => Finset.range (y (t, k.castLE (by norm_num)))
  let Q : (Fin 4 → Fin 4) → Fin 4 → Fin 4 → ℝ := fun e i => Pi.single (e i) 1
  have hhull : ∀ (e : Fin 4 → Fin 4) v,
      v ∈ convexHull ℝ (range (Q e)) ↔
        v ∈ stdSimplex ℝ (Fin 4) ∧ ∀ b, b ∉ range e → v b = 0 := by
    intro e v
    constructor
    · intro hv
      refine convexHull_min (t := stdSimplex ℝ (Fin 4) ∩ {w | ∀ b, b ∉ range e → w b = 0}) ?_
        ((convex_stdSimplex ℝ (Fin 4)).inter ?_) hv
      · rintro _ ⟨i, rfl⟩
        exact ⟨single_mem_stdSimplex ℝ _, fun b hb =>
          Pi.single_eq_of_ne (fun h => hb ⟨i, h.symm⟩) _⟩
      · intro a ha c hc r s _ _ _ b hb
        simp [ha b hb, hc b hb]
    · rintro ⟨hv, hz⟩
      have hv' : v = ∑ b ∈ Finset.univ.image e, v b • (Pi.single b 1 : Fin 4 → ℝ) := by
        rw [Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
          rw [hz b fun ⟨i, hi⟩ => hb (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), zero_smul]]
        exact pi_eq_sum_univ' v
      rw [hv']
      refine (convex_convexHull ℝ _).sum_mem (fun b _ => hv.1 b) ?_ fun b hb => ?_
      · rw [← hv.2, Finset.sum_subset (Finset.subset_univ _)]
        exact fun b _ hb => hz b fun ⟨i, hi⟩ => hb (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
        exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have h : P '' placedBand V y {0} ∩ frontier X =
      ⋃ t ∈ (Finset.univ : Finset (Fin (tetraList d).length)), ⋃ m ∈ E t ×ˢ S t,
        (fun v => P (placeMap V t v)) '' (convexHull ℝ (range (Q m.1)) ∩
          {v : Fin 4 → ℝ |
            (f t m.2.1 - AffineMap.const ℝ (Fin 4 → ℝ) ((m.2.2 : ℝ) + 1)) v = 0}) := by
    ext p
    simp only [mem_inter_iff, mem_image, placedBand, mem_iUnion, Finset.mem_univ, exists_const,
      Finset.mem_product, E, S, Finset.mem_sigma, true_and, Finset.mem_range,
      Finset.mem_filter, mem_ofPred_eq, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
      ← hf, flatBand, mem_singleton_iff, hhull, Prod.exists, Sigma.exists, exists_prop]
    constructor
    · rintro ⟨⟨_, ⟨t, v, ⟨k, j, hj, hv0⟩, rfl⟩, rfl⟩, hfr⟩
      have hne : (Finset.univ.filter fun b => (v : Fin 4 → ℝ) b ≠ 0).Nonempty := by
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (ne_of_eq_of_ne (coord_sum v) one_ne_zero)
        exact ⟨b, by simp [hb]⟩
      obtain ⟨b₀, hb₀⟩ := hne
      refine ⟨t, fun b => if (v : Fin 4 → ℝ) b ≠ 0 then b else b₀, k, j, ⟨?_, hj⟩, v,
        ⟨⟨v.2, fun b hb => ?_⟩, hv0⟩, rfl⟩
      · intro w hw hzero
        have hmem : ∀ {w}, w ∈ stdSimplex ℝ (Fin 4) → placeMap V t w ∈ tetrahedraSpace d :=
          fun {w} hw => by rw [hT.space_eq hV]; exact mem_iUnion.2 ⟨t, w, hw, rfl⟩
        refine hT.frontier_face _ (hmem v.2) _ (hmem hw) (fun i hi => ?_) hfr
        by_cases hi' : ∃ b, V t b = i
        · obtain ⟨b, rfl⟩ := hi'
          have hinj : ∀ t, Injective (V t) := by
            obtain ⟨W, hW', hinj, -⟩ := exists_memberLabels hT.isList
            obtain rfl : W = V :=
              funext fun t => funext fun b => Fin.ext ((hW' t b).symm.trans (hV t b))
            exact hinj
          rw [placeMap_apply_label hinj] at hi ⊢
          refine hzero b ?_
          rintro ⟨c, hc⟩
          simp only at hc
          split_ifs at hc with h'
          · exact h' (hc ▸ hi)
          · exact (Finset.mem_filter.1 hb₀).2 (hc ▸ hi)
        · push Not at hi'
          exact placeMap_apply_of_notMem t w hi'
      · by_contra hne
        exact hb ⟨b, if_pos hne⟩
    · rintro ⟨t, e, k, j, ⟨he, hj⟩, v, ⟨⟨hv, hz⟩, hlev⟩, rfl⟩
      exact ⟨⟨_, ⟨t, ⟨v, hv⟩, ⟨k, j, hj, hlev⟩, rfl⟩, rfl⟩, he v hv hz⟩
  rw [h]
  refine (IsPolyhedronWith.biUnion_finset (B := 256 * (7 * W * sliceBound)) Finset.univ fun t _ =>
    (IsPolyhedronWith.biUnion_finset (E t ×ˢ S t) fun m _ =>
      (hasPiecesOn_affine (P ∘ₗ placeMap V t).toAffineMap _).isPolyhedronWith_image_slice _ _
        (P ∘ₗ placeMap V t).continuous_of_finiteDimensional.continuousOn).mono ?_).mono ?_
  · refine le_trans (Nat.mul_le_mul_right _ ?_) (le_of_eq (mul_assoc 256 (7 * W) sliceBound))
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ ?_
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [Finset.card_sigma]
      exact (Finset.sum_le_card_nsmul _ _ W fun k _ => by simpa using hW _).trans (by simp)
  · rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hT.card_tetraList_le

omit hW in
/-- **The map of the frontiers has few pieces.** -/
theorem IsFrontierRelabelling.hasPiecesOn
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {d' : ℕ × List (List ℕ)}
    {P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {σ : Fin (d.1 + 1) → Fin (d'.1 + 1)} (hσ : IsFrontierRelabelling X g P P' σ) :
    HasPiecesOn B g (frontier X) := by
  classical
  have hinj : ∀ t, Injective (V t) := by
    obtain ⟨W, hW', hinj, -⟩ := exists_memberLabels hT.isList
    obtain rfl : W = V := funext fun t => funext fun b => Fin.ext ((hW' t b).symm.trans (hV t b))
    exact hinj
  have hmem : ∀ {t w}, w ∈ stdSimplex ℝ (Fin 4) → placeMap V t w ∈ tetrahedraSpace d :=
    fun {t w} hw => by rw [hT.space_eq hV]; exact mem_iUnion.2 ⟨t, w, hw, rfl⟩
  have hinv : ∀ t, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin 4 → ℝ),
      ∀ w ∈ stdSimplex ℝ (Fin 4), A (P (placeMap V t w)) = w := fun t =>
    exists_affine_leftInverse (convex_stdSimplex ℝ _) (P ∘ₗ placeMap V t).toAffineMap
      fun a ha b hb hab => placeMap_injective hinj t (hT.injOn (hmem ha) (hmem hb) hab)
  choose A hA using hinv
  let L : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (d'.1 + 1) → ℝ :=
    Fintype.linearCombination ℝ fun i => (Pi.single (σ i) 1 : Fin (d'.1 + 1) → ℝ)
  refine HasPiecesOn.mono ⟨fun t => (P' ∘ₗ L ∘ₗ placeMap V t).toAffineMap.comp (A t),
    fun x hx => ?_⟩ hT.card_tetraList_le
  have hclosed : IsClosed X := (hT.isPolyhedronWith hV).isClosed
  obtain ⟨u, hu, rfl⟩ := (hT.image_eq.symm ▸ hclosed.frontier_subset hx :
    x ∈ P '' tetrahedraSpace d)
  obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 (hT.space_eq hV ▸ hu)
  refine ⟨t, ?_⟩
  obtain ⟨-, -, e⟩ := hσ _ (hmem hw) hx
  rw [← e]
  simp [L, hA t w hw, Fintype.linearCombination_apply]

end LowDimensionalTopology.Tower
