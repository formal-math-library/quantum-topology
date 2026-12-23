import Canon.CobordismProgram.Wall.Proofs.Relative.BirthStep
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseAttached

/-!
# The star part of a step of births on the wall

When all centres are on the wall the conditions at the points of the wall are the conditions at all
critical points.  So inside a class the star families of a step with all centres on the wall cover,
with the middle of the step along the wall, the bordisms of the step; those of them in the class
before the step have no critical point, and those new in its middle are the pairs.

## Main definitions

* `CobordismProgram.Relative.wallStarPart`, `wallPairPart`: the star families and the pairs of the
  class with all centres on the wall.

## Main results

* `CobordismProgram.Relative.wallStarPart_sup_wallMiddle`: the cover.
* `CobordismProgram.Relative.mem_wallPairPart_iff`: the new star families of the middle.
* `CobordismProgram.Relative.wallStarPart_inf_wallOld`: the old ones have no critical point.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Sub Index)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (CriticalData labelType IsCriticalIn HasCriticalPointsIn)
open CobordismGeneral.Generation (starPart pairPart nonempty_birthChart birthFormPart_univ)

noncomputable section

namespace CobordismProgram.Relative

section OnWall

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- With all centres on the wall the data at the wall are all the data. -/
theorem CentresOnWall.atWall_isCriticalIn_iff
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a} (h : CentresOnWall σ)
    {Q : CriticalData (n + 1) → Prop} :
    (∀ q, atWall (IsCriticalIn Q) σ q) ↔ HasCriticalPointsIn Q σ :=
  ⟨fun hQ q c hc hcrit ↦ hQ q (h q
    ((CobordismGeneral.Generation.isCentre_iff_exists_frameChart σ q).2 ⟨c, hc, hcrit⟩))
      c hc hcrit, fun hQ q _ ↦ hQ q⟩

end OnWall

variable {j : ℕ} (p : Fin (j + 2))

/-- The axis data of the step. -/
abbrev AxisData (p : Fin (j + 2)) (J : CriticalData (j + 2)) : Prop :=
  J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)

variable (C : Sub (fieldBord (labelType (j + 2)))) (d : Index (j + 2))

/-- The star families of the class with all centres on the wall. -/
def wallStarPart : ((fieldBord (labelType (j + 2))).obj d).Subcomplex :=
  starPart p (AxisData p) d ⊓ (Sub.inter C (centresOnWallSub _)).set d

/-- The pairs of the class with all centres on the wall. -/
def wallPairPart : ((fieldBord (labelType (j + 2))).obj d).Subcomplex :=
  pairPart p (AxisData p) d ⊓ (Sub.inter C (centresOnWallSub _)).set d

variable {C d}

/-- **The cover.** The star part and the middle of the step are the bordisms of the step. -/
theorem wallStarPart_sup_wallMiddle :
    wallStarPart p C d ⊔ (wallMiddle (j + 1) ((p : ℕ) + 1) C).set d =
      (wallBirthStep p C).set d := by
  refine le_antisymm (sup_le (fun L z hz ↦ ?_) fun L z hz ↦
    ⟨⟨wallCriticalSub_le_wallBirthSub p z hz.1, hz.2⟩, Or.inl hz.1⟩) fun L z hz ↦ ?_
  · obtain ⟨⟨⟨K⟩, hdata⟩, hC, hwall⟩ := hz
    refine ⟨⟨(CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
      fun σ W hW ↦ birthFormPart_univ σ W hW).2 ⟨fun q _ h0 ↦ hdata q,
        Or.inr ⟨K.size, K.dom, K.map, K.func, K.shift, K.form⟩⟩, hC⟩, Or.inr hwall⟩
  · by_cases hmid : (wallCriticalSub (n := j + 1)
        (CobordismGeneral.Generation.isOpenCondition_isBeforeBirths ((p : ℕ) + 1))).Mem z
    · exact Or.inr ⟨hmid, hz.1.2⟩
    · have hwall : CentresOnWall
          (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop) :=
        hz.2.resolve_left hmid
      obtain ⟨hdata, hor⟩ := (CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
        fun σ W hW ↦ birthFormPart_univ σ W hW).1 hz.1.1
      refine Or.inl ⟨⟨?_, hwall.atWall_isCriticalIn_iff.1 fun q ↦ hdata q trivial⟩, hz.1.2, hwall⟩
      exact nonempty_birthChart (hor.resolve_left fun h ↦ hmid fun q ↦ h q trivial)
        (fun _ h ↦ h.1) fun h ↦ hmid fun q _ ↦ h q

/-- **The new star families of the middle** are the pairs. -/
theorem mem_wallPairPart_iff {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (labelType (j + 2))).obj d).obj L) :
    z ∈ (wallPairPart p C d).obj L ↔ z ∈ (wallStarPart p C d).obj L ∧
      (wallMiddle (j + 1) ((p : ℕ) + 1) C).Mem z ∧
        ¬ (wallOld (j + 1) ((p : ℕ) + 1) C).Mem z := by
  constructor
  · rintro ⟨hE, hC⟩
    obtain ⟨hZ, hU, hV⟩ := (CobordismGeneral.Generation.mem_pairPart_iff (fun _ h ↦ h.1) z).1 hE
    exact ⟨⟨hZ, hC⟩, ⟨fun q _ ↦ hU q, hC.1⟩,
      fun h ↦ hV ((CentresOnWall.atWall_isCriticalIn_iff hC.2).1 h.1)⟩
  · rintro ⟨⟨hZ, hC⟩, hU, hV⟩
    exact ⟨(CobordismGeneral.Generation.mem_pairPart_iff (fun _ h ↦ h.1) z).2
      ⟨hZ, (CentresOnWall.atWall_isCriticalIn_iff hC.2).1 hU.1,
        fun h ↦ hV ⟨fun q _ ↦ h q, hC.1⟩⟩, hC⟩

/-- **The old star families have no critical point.** -/
theorem wallStarPart_inf_wallOld :
    wallStarPart p C d ⊓ (wallOld (j + 1) ((p : ℕ) + 1) C).set d =
      wallStarPart p C d ⊓ (CobordismGeneral.Generation.filtration (j + 1) 0).set d := by
  refine le_antisymm (fun L z hz ↦ ⟨hz.1, ?_⟩) fun L z hz ↦ ⟨hz.1, fun q _ ↦
    CobordismGeneral.Generation.monotone_filtration (Nat.zero_le _) z hz.2 q, hz.1.2.1⟩
  exact ((CobordismGeneral.Generation.starPart_inf_filtration (fun _ h ↦ h.1)).le L
    (show z ∈ (starPart p (AxisData p) d ⊓
      (CobordismGeneral.Generation.filtration (j + 1) ((p : ℕ) + 1)).set d).obj L from
        ⟨hz.1.1, (CentresOnWall.atWall_isCriticalIn_iff hz.1.2.2).1 hz.2.1⟩)).2

/-- The bordisms of the step lie in the class after it. -/
theorem wallBirthStep_le_wallOld :
    wallBirthStep p C ≤ wallOld (j + 1) ((p : ℕ) + 2) C :=
  fun _ _ z h ↦ ⟨fun q h0 c hc hcrit ↦ (CriticalData.isInFiltration_succ _).2
    ((wallBirthSub_le p z h.1.1 q h0 c hc hcrit).1), h.1.2⟩

end CobordismProgram.Relative
