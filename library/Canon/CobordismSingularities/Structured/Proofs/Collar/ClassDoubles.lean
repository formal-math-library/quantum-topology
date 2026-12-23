import Canon.CobordismSingularities.Structured.Proofs.Collar.Identification

/-!
# The doubles of families of classes

As in a configuration, the points of a part of a class configuration over the standard point of a
sphere give the double of a stratum: a family of bordisms with the intervals of the configuration,
symmetric in the radial coordinates, which consists of the points that fold to the folded points of
the part.  At folded points the vectors of every representative are tangent to it.

## Main results

* `CobordismSingularities.Collar.IsClassConfigPart.mem_classDouble_of_fold`: it is symmetric.
* `CobordismSingularities.Collar.IsClassConfigPart.mem_classDouble_of_mem_liftStrata`,
  `exists_mem_liftStrata`: its folded points are those of the part.
* `CobordismSingularities.Collar.IsClassConfigPart.isBordismFamilyOfDim_classDouble`: it is a
  family of bordisms.
* `CobordismSingularities.Collar.IsClassConfigPart.frame_mem_liftStrata`: its tangent vectors.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision
open CobordismSingularities.Structured.Excision (ConfigShape)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {β : Fin m} {j : ℕ} (h : IsClassConfigPart σ β)

include h

/-- The points over the standard point of the `j`-sphere are of codimension `j`. -/
theorem IsClassConfigPart.classCodim_place {w : Point n a.len} (hw : w ∈ classDouble σ β j) :
    classCodim (value σ ⟨placePoint j w, σ.family.mem_total_of_mem_part hw⟩) = j :=
  Nat.cast_injective (R := ℝ)
    ((h.standIn ⟨_, σ.family.mem_total_of_mem_part hw⟩ hw).tag.symm.trans
      (by simp [placePoint, placeCoord]))

/-- The double uses only the coordinates of its stratum. -/
theorem IsClassConfigPart.classDouble_support {w : Point n a.len} (hw : w ∈ classDouble σ β j)
    {q : ℕ} (hq : q ∉ stratumCoords (k + 1) j) : w.1.1 q = 0 := by
  have hs := h.support ⟨_, σ.family.mem_total_of_mem_part hw⟩ hw q (by rwa [h.classCodim_place hw])
  simpa [placePoint, coordPart_placeCoord] using hs

/-- The double is symmetric in the radial coordinates. -/
theorem IsClassConfigPart.mem_classDouble_of_fold (hj : j ≤ n) {w w' : Point n a.len}
    (hw : w ∈ classDouble σ β j) (ht : w'.1.2 = w.1.2) (hs : w'.2 = w.2)
    (hfold : fold (k + 1 - j) w'.1.1 = fold (k + 1 - j) w.1.1) : w' ∈ classDouble σ β j := by
  obtain ⟨v, u, he⟩ := exists_classMk_eq
    (value σ ⟨placePoint j w, σ.family.mem_total_of_mem_part hw⟩)
  have hc : codim v = j := by
    rw [← classCodim_classMk v u, he, h.classCodim_place hw]
  obtain ⟨h', -⟩ := h.invariant ⟨_, σ.family.mem_total_of_mem_part hw⟩ hw v u he.symm
    (placeCoord n j w'.1.1) (hc.symm ▸ isStandIn_placeCoord hj _)
    (by simp [foldedCoord, placePoint, coordPart_placeCoord, hc, hfold])
  show ((placeCoord n j w'.1.1, w'.1.2), w'.2) ∈ σ.family.part β
  rw [ht, hs]
  exact h'

/-- A point of the double folds to a folded point of the part. -/
theorem IsClassConfigPart.exists_mem_liftStrata {w : Point n a.len} (hw : w ∈ classDouble σ β j) :
    ∃ v u, (((fold (k + 1 - j) w.1.1, w.1.2), w.2), (v, u)) ∈ liftStrata σ β ∧ codim v = j := by
  obtain ⟨v, u, he⟩ := exists_classMk_eq
    (value σ ⟨placePoint j w, σ.family.mem_total_of_mem_part hw⟩)
  have hc : codim v = j := by
    rw [← classCodim_classMk v u, he, h.classCodim_place hw]
  exact ⟨v, u, ⟨placePoint j w, hw, he.symm,
    by simp [foldedCoord, placePoint, coordPart_placeCoord, hc]⟩, hc⟩

/-- A folded point of the part lies in the double, over it with the same class. -/
theorem IsClassConfigPart.exists_place_of_mem_liftStrata (hj : j ≤ n)
    {z : Point n a.len × (ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hc : codim z.2.1 = j) :
    ∃ hw : z.1 ∈ classDouble σ β j,
      value σ ⟨placePoint j z.1, σ.family.mem_total_of_mem_part hw⟩ = classMk z.2.1 z.2.2 := by
  obtain ⟨p, hp, hv, he⟩ := hz
  obtain ⟨h', hv'⟩ := h.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp z.2.1 z.2.2 hv
    (placeCoord n j z.1.1.1) (hc.symm ▸ isStandIn_placeCoord hj _)
    (by
      funext q
      simp only [foldedCoord, coordPart_placeCoord, fold, he]
      split_ifs <;> simp)
  have e : ((placeCoord n j z.1.1.1, p.1.2), p.2) = placePoint j z.1 := by
    rw [he]
    rfl
  refine ⟨show placePoint j z.1 ∈ σ.family.part β from e ▸ h', ?_⟩
  exact ((congrArg (value σ) (Subtype.ext e.symm)).trans hv').trans hv

/-- A folded point of the part lies in the double, in the orthant. -/
theorem IsClassConfigPart.mem_classDouble_of_mem_liftStrata (hj : j ≤ n)
    {z : Point n a.len × (ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hc : codim z.2.1 = j) :
    z.1 ∈ classDouble σ β j ∧ ∀ q < k + 1 - j, 0 ≤ z.1.1.1 q := by
  refine ⟨(h.exists_place_of_mem_liftStrata hj hz hc).1, fun q hq ↦ ?_⟩
  obtain ⟨p, -, -, he⟩ := hz
  rw [he]
  show 0 ≤ foldedCoord p.1.1 z.2.1 q
  simp [foldedCoord, fold, hc, hq]

/-- The parts of class configurations are turnable. -/
theorem IsClassConfigPart.isTurnable (j : ℕ) : IsTurnable (σ.family.part β) j where
  standIn p hp := ⟨_, h.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp⟩
  turn w hw y hy hcoord := by
    obtain ⟨v, u, he⟩ := exists_classMk_eq
      (value σ ⟨placePoint j w, σ.family.mem_total_of_mem_part hw⟩)
    have hc : codim v = j := by
      rw [← classCodim_classMk v u, he, h.classCodim_place hw]
    exact (h.invariant ⟨_, σ.family.mem_total_of_mem_part hw⟩ hw v u he.symm y (hc.symm ▸ hy)
      (by simp [foldedCoord, placePoint, coordPart_placeCoord, hcoord])).1

/-- **Doubles are bordisms.** -/
theorem IsClassConfigPart.isBordismFamilyOfDim_classDouble (hj : j ≤ n) :
    IsBordismFamilyOfDim (n - j) σ.family.intervals (classDouble σ β j) :=
  (h.isTurnable j).isBordismFamilyOfDim (σ.family.isBordismFamily β) hj

/-- **The vectors of representatives** at folded points are independent, tangent to the double,
and as many as its dimension. -/
theorem IsClassConfigPart.frame_mem_liftStrata (hj : j ≤ n)
    {z : Point n a.len × (ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hc : codim z.2.1 = j) :
    LinearIndependent ℝ (fun d : Fin (n - j) ↦ z.2.1.2 (d.castLE (Nat.sub_le n j))) ∧
      ∀ d : Fin n, z.2.1.2 d ∈ verticalTangent (classDouble σ β j) z.1 ∧
        (n - j ≤ d → z.2.1.2 d = 0) := by
  obtain ⟨hw, hv⟩ := h.exists_place_of_mem_liftStrata hj hz hc
  obtain ⟨hli, hd⟩ := h.frame ⟨_, σ.family.mem_total_of_mem_part hw⟩ hw z.2.1 z.2.2 hv
    fun q hq ↦ by
      simpa [placePoint, coordPart_placeCoord] using
        (h.mem_classDouble_of_mem_liftStrata hj hz hc).2 q (hc ▸ hq)
  refine ⟨hli.comp (Fin.cast (by rw [hc])) (Fin.cast_injective _), fun d ↦
    ⟨?_, fun hdj ↦ (hd d).2 (hc.symm ▸ hdj)⟩⟩
  show z.2.1.2 d ∈ verticalTangent (placePoint j ⁻¹' σ.family.part β) z.1
  rw [((h.isTurnable j).verticalTangent_eq (σ.family.isBordismFamily β) hj hw).1,
    Submodule.mem_comap, σ.family.verticalTangent_part hw]
  exact (hd d).1

end CobordismSingularities.Collar
