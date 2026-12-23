import Canon.CobordismLow.DimensionOne.Proofs.Open.Shrink
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereWindow

/-!
# Spheres of open bordisms moved to shrunk spheres

The spread centres and small radii of the faces of a sphere glue to centres and radii over the
boundary of the simplex.  So every sphere is moved by a homotopy to one which is another sphere
restricted to smaller intervals about the same strictly increasing centres.

## Main results

* `CobordismLow.DimensionOne.exists_continuousMap_facePoint`: gluing functions on the faces.
* `CobordismLow.DimensionOne.exists_isSphereShrinking`: every sphere moves to a shrunk one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ}

/-- Continuous functions on the faces which agree where the faces meet glue to one on the
boundary. -/
theorem exists_continuousMap_facePoint {F : Fin (l + 2) → C(Canon.TopologicalSimplex l, ℝ)}
    (h : ∀ {i j a b}, facePoint i a = facePoint j b → F i a = F j b) :
    ∃ c : C(BoundaryPoints (l + 1), ℝ), ∀ i t, c (facePoint i t) = F i t := by
  choose fi ft hft using exists_facePoint_eq (l := l)
  let c : BoundaryPoints (l + 1) → ℝ := fun s ↦ F (fi s) (ft s)
  have hc : Continuous c := by
    refine (locallyFinite_of_finite fun i : Fin (l + 2) ↦ range (facePoint (l := l) i)).continuous
      (iUnion_eq_univ_iff.2 fun s ↦ ⟨fi s, ft s, hft s⟩) isClosed_range_facePoint fun i ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((F i).continuous.comp
      (isEmbedding_facePoint i).toHomeomorph.symm.continuous).congr fun y ↦ ?_
    change F i _ = c y
    exact h ((congrArg Subtype.val
      ((isEmbedding_facePoint i).toHomeomorph.apply_symm_apply y)).trans (hft y).symm)
  exact ⟨⟨c, hc⟩, fun i t ↦ h (hft _)⟩

variable (σ : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d)

/-- The spread centres and the step of the faces agree where the faces meet. -/
theorem shiftedCentre_sphereFace_eq {i i' : Fin (l + 2)} {a b : Canon.TopologicalSimplex l}
    (h : facePoint i a = facePoint i' b) :
    spread ((sphereFace σ i).family.intervals 0) a =
        spread ((sphereFace σ i').family.intervals 0) b ∧
      ∀ j, shiftedCentre ((sphereFace σ i).family.intervals 0) j a =
        shiftedCentre ((sphereFace σ i').family.intervals 0) j b := by
  have e : ∀ j, ((sphereFace σ i).family.intervals 0).lo j a =
        ((sphereFace σ i').family.intervals 0).lo j b ∧
      ((sphereFace σ i).family.intervals 0).hi j a =
        ((sphereFace σ i').family.intervals 0).hi j b := (sameMember_sphereFace σ h).1.1 0
  have hs : spread ((sphereFace σ i).family.intervals 0) a =
      spread ((sphereFace σ i').family.intervals 0) b := by
    simp only [spread, minHalfLength, fun j ↦ (e j).1, fun j ↦ (e j).2]
  refine ⟨hs, fun j ↦ ?_⟩
  simp only [shiftedCentre, ContinuousMap.coe_mk]
  rw [hs, IntervalFamily.midTime, IntervalFamily.midTime, (e j).1, (e j).2]

/-- The faces of a sphere cut to small intervals are the faces cut to small intervals. -/
theorem sphereFace_comp_shrunkMap (r : Ioc (0 : ℝ) 1) (f : Fin (l + 2)) :
    sphereFace (σ ≫ shrunkMap d r) f =
      ((shrunkMap d r).app (op ⦋l⦌) ⟨sphereFace σ f, hasNoCompactPiece_sphereFace σ f⟩).1 := by
  rw [sphereFace, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- Every sphere moves to one which is another sphere restricted to smaller intervals about the
same centres. -/
theorem exists_isSphereShrinking :
    ∃ (σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d)
      (D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len)
      (S₁ : (∂Δ[l + 1] : SSet.{0}) ⊗ Δ[1] ⟶ openBord.obj d),
      IsSphereShrinking σw σs D D' ∧ SSet.ι₀ ≫ S₁ = σ ∧ SSet.ι₁ ≫ S₁ = σs := by
  obtain ⟨η, hη⟩ := exists_continuousMap_facePoint (l := l)
    (F := fun i ↦ shrunkRadius ((sphereFace σ i).family.intervals 0) ⟨1, one_pos, le_rfl⟩)
    fun h ↦ congrArg (fun x : ℝ ↦ 1 * (x / 4)) (shiftedCentre_sphereFace_eq σ h).1
  choose c hc using fun j ↦ exists_continuousMap_facePoint (l := l)
    (F := fun i ↦ shiftedCentre ((sphereFace σ i).family.intervals 0) j)
    fun h ↦ (shiftedCentre_sphereFace_eq σ h).2 j
  have hη₀ : ∀ s, 0 < η s := fun s ↦ by
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    exact (hη i t).symm ▸ shrunkRadius_pos _ _ t
  have hc₀ : ∀ s, Monotone fun j ↦ c j s := fun s ↦ by
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    simp only [hc]
    exact (strictMono_shiftedCentre _ t).monotone
  let D : Ioc (0 : ℝ) 1 → IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len := fun r ↦
    ⟨c, ⟨fun s ↦ r * η s, by fun_prop⟩, hc₀, fun s ↦ mul_pos r.2.1 (hη₀ s)⟩
  let one : Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  let quarter : Ioc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hgrid : ∀ r f, (sphereFace (σ ≫ shrunkMap d r) f).family.intervals =
      (D r).grid (facePoint f) := fun r f ↦ by
    rw [sphereFace_comp_shrunkMap]
    refine (intervals_shrunkMap (L := op ⦋l⦌) r _).trans ?_
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine IntervalFamily.ext (funext₂ fun j t ↦ ?_) (funext₂ fun j t ↦ ?_) <;>
      simp [D, shrunkData, hc, hη, shrunkRadius]
  refine ⟨σ ≫ shrunkMap d one, σ ≫ shrunkMap d quarter, D one, D quarter,
    σ ▷ Δ[1] ≫ shrinkHomotopy d quarter,
    ⟨hgrid one, hgrid quarter, rfl, fun s ↦ ?_, fun f ↦ ?_⟩, ?_, ?_⟩
  · change (1 / 4 : ℝ) * η s < 1 * η s
    linarith [hη₀ s]
  · rw [sphereFace_comp_shrunkMap, sphereFace_comp_shrunkMap]
    set x : (openBord.obj d).obj (op ⦋l⦌) :=
      ⟨sphereFace σ f, hasNoCompactPiece_sphereFace σ f⟩
    have hmid : ∀ r j t, (((shrunkMap d r).app _ x).1.family.intervals 0).midTime j t =
        shiftedCentre (x.1.family.intervals 0) j t := fun r j t ↦ by
      rw [intervals_shrunkMap, IntervalData.mid_grid]
      rfl
    refine ⟨fun β ↦ Set.ext fun p ↦ ?_, fun j t ↦ (hmid _ j t).trans (hmid _ j t).symm,
      fun t ↦ ?_, fun p hp hp' ↦ rfl⟩
    · rw [mem_inter_iff, mem_part_shrunkMap, mem_part_shrunkMap, mem_preimage,
        intervals_shrunkMap]
      refine ⟨fun h ↦ ⟨⟨?_, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
      have hb := (IntervalData.mem_box_grid _ _).1 h.1
      refine (IntervalData.mem_box_grid _ _).2 ⟨lt_of_le_of_lt ?_ hb.1, hb.2.trans_le ?_⟩ <;>
      · have := shrunkRadius_pos (x.1.family.intervals 0) one (timeParam p).2
        simp only [shrunkData, shrunkRadius, ContinuousMap.coe_mk, ContinuousMap.id_apply, one,
          quarter] at this ⊢
        linarith
    · simp only [hmid]
      exact strictMono_shiftedCentre _ t
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ι₀_shrinkHomotopy, Category.comp_id]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ι₁_shrinkHomotopy]

end CobordismLow.DimensionOne
