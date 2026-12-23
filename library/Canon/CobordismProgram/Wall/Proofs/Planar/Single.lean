import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts
import Canon.CobordismProgram.Strata.Proofs.Excision.OneRegion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Topology.Separation.Hausdorff

/-!
# Sheets: parts determined by their times

Where the times of a family of bordisms are a submersion of each member onto `ℝⁿ`, the points of
the family are locally determined by their times and parameters.  A part of a family on which they
are so determined globally is a sheet.  Sheets form a property of parts, as injectivity on a
compact set of a locally injective map passes to an open neighbourhood.  So inside a side
condition that makes the times submersions, the families consisting of one sheet include locally in
all families with the side condition.

## Main definitions

* `CobordismProgram.Walls.Planar.sheetParts P`: the parts with `P` at all points which are sheets.

## Main results

* `CobordismProgram.Walls.Planar.exists_isOpen_injOn_timeParam`: local injectivity of times.
* `CobordismProgram.Walls.Planar.isPartProperty_sheetParts`, `mem_singleSub_sheetParts_iff`.
* `CobordismProgram.Walls.Planar.isLocal_sheets_le_sideSub`: one sheet includes locally.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty PartProperty IsPartProperty pointParts
  singleSub)
open CobordismProgram.Excision (Side sideSub)
open scoped Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {n : ℕ}

/-- Where the times are onto on the vertical tangent space, the points of a family nearby are
determined by their times and parameters. -/
theorem exists_isOpen_injOn_timeParam {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : BordismFamily n m k a.len) {p : Point n a.len} (hp : p ∈ σ.total)
    (h : ∀ w, ∃ v ∈ verticalTangent σ.total p, v.2 = w) :
    ∃ W : Set (Point n a.len), IsOpen W ∧ p ∈ W ∧ InjOn timeParam (σ.total ∩ W) := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let τ := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  rw [verticalTangent_inclPoint hN] at h
  obtain ⟨T, π, O, W, g, hT, -, hπτ, -, hW, hqW, -, -, huniq⟩ :=
    hfam.exists_graph_preserving_map hp τ fun w ↦ by
      obtain ⟨v, ⟨u, hu, rfl⟩, hvw⟩ := h w
      exact ⟨u, hu, hvw⟩
  -- the times are injective on the space `T`
  have hs : Function.Surjective (τ.toLinearMap ∘ₗ T.subtype) := fun w ↦
    ⟨π (0, w), hπτ (0, w)⟩
  have hinj : Function.Injective (τ.toLinearMap ∘ₗ T.subtype) := by
    have : FiniteDimensional ℝ T := inferInstance
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := τ.toLinearMap ∘ₗ T.subtype) (by simp [hT])).2 hs
  refine ⟨(fun r ↦ (projLinear n N r.1, r.2)) ⁻¹' W,
    hW.preimage (((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
  · change (projLinear n N (inclPoint N q).1, (inclPoint N q).2) ∈ W
    rw [inclPoint_eq, projLinear_inclLinear]
    exact hqW
  rintro x ⟨hx, hxW⟩ y ⟨hy, hyW⟩ hxy
  obtain ⟨ht, hs'⟩ := Prod.ext_iff.1 hxy
  have ex := inclPoint_projLinear (hN x hx)
  have ey := inclPoint_projLinear (hN y hy)
  have hxS : ((projLinear n N x.1, x.2) : _ × _) ∈ inclPoint N ⁻¹' σ.total :=
    mem_preimage.2 (by rw [ex]; exact hx)
  have hyS : ((projLinear n N y.1, y.2) : _ × _) ∈ inclPoint N ⁻¹' σ.total :=
    mem_preimage.2 (by rw [ey]; exact hy)
  have hπ : π (projLinear n N x.1) = π (projLinear n N y.1) := hinj <| by
    change τ (π _ : (Fin N → ℝ) × (Fin n → ℝ)) = τ (π _ : (Fin N → ℝ) × (Fin n → ℝ))
    rw [hπτ, hπτ]
    exact ht
  have gx : g (π (projLinear n N x.1), x.2) = projLinear n N x.1 := (huniq _ hxW hxS).2
  have gy : g (π (projLinear n N y.1), y.2) = projLinear n N y.1 := (huniq _ hyW hyS).2
  rw [← ex, ← ey, ← gx, ← gy, hπ, show x.2 = y.2 from hs']

variable {D : FieldType n}

/-- The parts all of whose points satisfy a condition and which are sheets: their points are
determined by the times and the parameters. -/
def sheetParts (P : PointProperty D) : PartProperty D :=
  fun _ _ _ σ W ↦ pointParts P σ W ∧ InjOn timeParam (σ.family.total ∩ W)

variable {P : PointProperty D} (hP : IsPointProperty P)
  (hreg : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total), P σ p →
      ∀ w, ∃ v ∈ verticalTangent σ.family.total p.1, v.2 = w)

include hP hreg in
/-- Sheets with an open condition under which the times are submersions form a property of
parts. -/
theorem isPartProperty_sheetParts : IsPartProperty (sheetParts P) where
  piece := by
    intro m m' k k' a b σ τ c hτ W h
    refine ⟨hP.isPartProperty.piece hτ W h.1, ?_⟩
    rintro q ⟨hq, hqW⟩ q' ⟨hq', hqW'⟩ hqq
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 hqq
    have he := h.2 ⟨hτ.mem_total q hq, hqW⟩ ⟨hτ.mem_total q' hq', hqW'⟩
      (Prod.ext ht (congrArg c hs :))
    exact Prod.ext (congrArg Prod.fst he :) hs
  window := by
    intro m m' k k' a σ x c ρ hw W hWo h K hK hKW
    obtain ⟨W₁, hW₁, hKW₁, h₁⟩ := hP.isPartProperty.window hw W hWo h.1 K hK hKW
    have hKσ : K ⊆ σ.family.total := fun z hz ↦ by
      obtain ⟨rfl, -, hzρ⟩ := hKW z hz
      exact ((hw.mem_iff _).1 hzρ).2
    let K' : Set σ.family.total := Subtype.val ⁻¹' K
    have hK' : IsCompact K' := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 hKσ]
      exact hK
    have hinj : InjOn (fun z : σ.family.total ↦ timeParam z.1) K' := fun z hz z' hz' he ↦ by
      obtain ⟨hzx, hzW⟩ := hKW _ hz
      obtain ⟨hzx', hzW'⟩ := hKW _ hz'
      have h' := h.2 ⟨hzW.2, hzW.1⟩ ⟨hzW'.2, hzW'.1⟩ (Prod.ext (congrArg Prod.fst he :) rfl)
      exact Subtype.ext (Prod.ext (congrArg Prod.fst h' :) (hzx.trans hzx'.symm))
    obtain ⟨t, ht, hKt, htinj⟩ := hinj.exists_isOpen_superset hK'
      (fun z _ ↦ (continuous_timeParam.comp continuous_subtype_val).continuousAt) fun z hz ↦ by
        obtain ⟨V, hV, hzV, hVinj⟩ := exists_isOpen_injOn_timeParam σ.family z.2
          (hreg σ z (h₁ z (hKW₁ hz)))
        exact ⟨Subtype.val ⁻¹' V, (hV.preimage continuous_subtype_val).mem_nhds hzV,
          fun u hu u' hu' he ↦ Subtype.ext (hVinj ⟨u.2, hu⟩ ⟨u'.2, hu'⟩ he)⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 ht
    refine ⟨W₁ ∩ V, hW₁.inter hV, fun z hz ↦ ⟨hKW₁ hz, hKt (show (⟨z, hKσ hz⟩ : σ.family.total)
      ∈ K' from hz)⟩, fun p hp ↦ h₁ p hp.1, ?_⟩
    rintro u ⟨hu, -, huV⟩ u' ⟨hu', -, huV'⟩ he
    exact congrArg Subtype.val (htinj (x₁ := ⟨u, hu⟩) huV (x₂ := ⟨u', hu'⟩) huV' he)

/-- A family inside one sheet is one whose points satisfy the condition and are determined by
their times and parameters. -/
theorem mem_singleSub_sheetParts_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((Opens.fieldBord D).obj d).obj L} :
    (singleSub (isPartProperty_sheetParts hP hreg)).Mem x ↔
      (∀ p, P (x : StructuredFamily (fieldStructure D) _ _ _) p) ∧
        InjOn timeParam (StructuredFamily.family
          (x : StructuredFamily (fieldStructure D) _ _ _)).total := by
  let x' : StructuredFamily (fieldStructure D) _ _ _ := x
  refine (Tower.mem_singleSub_iff (isPartProperty_sheetParts hP hreg) fun W _ hW h ↦ ?_).trans
    ⟨fun h ↦ ⟨fun p ↦ h.1 p trivial, fun u hu u' hu' ↦ h.2 ⟨hu, trivial⟩ ⟨hu', trivial⟩⟩,
      fun h ↦ ⟨fun p _ ↦ h.1 p, h.2.mono inter_subset_left⟩⟩
  refine ⟨fun p _ ↦ (h ⟨p.1, p.2⟩).1 p (hW p.2), ?_⟩
  rintro u ⟨hu, -⟩ u' ⟨hu', -⟩
  exact (h ⟨u, hu⟩).2 ⟨hu, hW hu⟩ ⟨hu', hW hu'⟩

include hP hreg in
/-- Each point with the condition lies in a sheet. -/
theorem exists_sheetParts_nhds {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (y : StructuredFamily (fieldStructure D) m k a) (p : y.family.total) (hp : P y p) :
    ∃ W : Set (Point n a.len), IsOpen W ∧ p.1 ∈ W ∧ sheetParts P y W := by
  obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP.isOpen y)
  obtain ⟨W, hW, hpW, hinj⟩ := exists_isOpen_injOn_timeParam y.family p.2 (hreg y p hp)
  exact ⟨V ∩ W, hV.inter hW, ⟨(Set.ext_iff.1 hVP p).2 hp, hpW⟩,
    fun q hq ↦ (Set.ext_iff.1 hVP q).1 hq.1, hinj.mono (inter_subset_inter_right _
      inter_subset_right)⟩

variable {S : Side D}

/-- **One sheet includes locally.** When a side condition gives at every point the condition under
which the times are submersions and fails over cuts at regular points only at critical points of
the wall, the families consisting of one sheet include locally in all families with the side
condition. -/
theorem isLocal_sheets_le_sideSub
    (hcut : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (θ : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (p : θ.family.total),
        SurjectsOntoTimesFrom (verticalTangent θ.family.total p.1) i →
        (p.1.1.1 0 = 0 → Strata.SurjectsOntoWallTimesFrom
          (verticalTangent θ.family.total p.1) i) → S.overCut i θ p)
    (hSP : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌)
      (p : y.family.total), S.everywhere y p → P y p) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right
      (singleSub (isPartProperty_sheetParts hP hreg)) (sideSub S))) :=
  Excision.isLocal_singleSub_le_sideSub_of_wallThin _ hcut fun y hy e he ↦
    let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
    exists_sheetParts_nhds hP hreg y' ⟨(e, stdSimplex.vertex 0), he⟩ (hSP y' _ (hy.1 _))

end CobordismProgram.Walls.Planar
