import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPart
import Mathlib.Logic.Relation

/-!
# Links of a straightening along the wall

The straightening of the collared stars with their fold on the wall is a path of deformations.
Each of them keeps the collar, the fold on the wall, the families without critical points and the
pairs; it does so when its families have charts which keep the signs of the slopes.  A path of
such links is a chain of deformations, each starting where the one before ends.  The squeeze is
the first link: its families are pieces of the given ones.

## Main definitions

* `CobordismProgram.Transfer.KeepsFoldClasses`: deformations inside the parts.
* `CobordismProgram.Transfer.FoldLink`: the links.
* `CobordismProgram.Transfer.foldStar x`: a star with its fold on the wall as a star.
* `CobordismProgram.Transfer.foldSqueeze`: the squeeze.

## Main results

* `CobordismProgram.Transfer.keepsFoldClasses_of_charts`: the criterion.
* `CobordismProgram.Transfer.exists_chain_of_transGen`: paths give chains.
* `CobordismProgram.Transfer.foldLink_squeeze`: the first link.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep isPiece_regrid)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (BirthChart filtration chartSqueezeSweep chartSqueezeChart
  isRegridding_chartSqueeze mem_foldSet_chartSqueezeChart chartSqueezeSweep_start)
open CobordismGeneral.Sites (familyOf)
open CobordismProgram.Collar (HasCollar collarSub)
open Relation (TransGen)

noncomputable section

namespace CobordismProgram.Transfer

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- Families over the simplices of the stars with their fold on the wall. -/
abbrev FoldValues (p : Fin (j + 2)) (d : Local.Index (j + 2)) : Type _ :=
  ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
    ((fieldBord (labelType (j + 2))).obj d).obj L

/-- A deformation of the stars with their fold on the wall keeps its classes. -/
structure KeepsFoldClasses
    (H : Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)) : Prop where
  /-- The families stay stars with a collar and their fold on the wall. -/
  star : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) ⦃b : ℕ⦄
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
      H.value x w ∈ (foldStarPart p d).obj _
  /-- Those without critical points stay so. -/
  old : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    x.1 ∈ ((filtration (j + 1) 0).set d).obj L → ∀ ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        H.value x w ∈ ((filtration (j + 1) 0).set d).obj _
  /-- The pairs stay pairs. -/
  pair : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    x.1 ∈ (Relative.wallPairPart p (collarSub (j + 1)) d).obj L → ∀ ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        H.value x w ∈ (Relative.wallPairPart p (collarSub (j + 1)) d).obj _

/-- **Collars, folds on the wall and charts which keep the signs of the slopes make a deformation
keep the classes.** -/
theorem keepsFoldClasses_of_charts
    {H : Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L)
      (C : BirthChart p (Relative.AxisData p) (familyOf (foldStarPart p d).ι x)) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
            J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ))
          (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌) ∧
        HasCollar (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌) ∧
        FoldOnWall (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌) ∧
          ∃ C' : BirthChart p (Relative.AxisData p) (a := ⦋b⦌)
              (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌),
            ∀ s, ((∀ X ∈ C.foldSet (w s).1, deriv (fun Y ↦ C.profile (Y, (w s).1)) X ≠ 0) →
                ∀ X ∈ C'.foldSet s, deriv (fun Y ↦ C'.profile (Y, s)) X ≠ 0) ∧
              ((∃ X ∈ C.foldSet (w s).1, deriv (fun Y ↦ C.profile (Y, (w s).1)) X < 0) →
                ∃ X ∈ C'.foldSet s, deriv (fun Y ↦ C'.profile (Y, s)) X < 0)) :
    KeepsFoldClasses H where
  star L x b w := by
    obtain ⟨hdata, hcol, hfold, C', -⟩ := h x x.2.1.1.1.some w
    exact ⟨⟨⟨⟨C'⟩, hdata⟩, hcol, centresOnWall_of_foldOnWall hfold⟩, hfold⟩
  old L x hx b w := by
    obtain ⟨hdata, -, -, C', hC'⟩ := h x x.2.1.1.1.some w
    have hno := (x.2.1.1.1.some.hasCriticalPointsIn_old_iff fun _ h ↦ h.1).1
      (CobordismGeneral.Generation.monotone_filtration (Nat.zero_le _) _ hx)
    exact ((CobordismGeneral.Generation.starPart_inf_filtration fun _ h ↦ h.1).le _
      ⟨(⟨⟨C'⟩, hdata⟩ : H.value x w ∈
          (CobordismGeneral.Generation.starPart p (Relative.AxisData p) d).obj _),
        (C'.hasCriticalPointsIn_old_iff fun _ h ↦ h.1).2 fun z hz ↦
          (hC' z.2).1 (fun X hX ↦ hno (X, (w z.2).1) hX) z.1 hz⟩).2
  pair L x hx b w := by
    obtain ⟨⟨C, hC⟩, -⟩ := hx
    obtain ⟨-, hcol, hfold, C', hC'⟩ := h x x.2.1.1.1.some w
    refine ⟨⟨C', fun s ↦ (hC' s).2 ?_⟩, hcol, centresOnWall_of_foldOnWall hfold⟩
    obtain ⟨X, hX, hd⟩ := hC (w s).1
    exact ⟨X, (C.fold_congr x.2.1.1.1.some hX).1,
      (C.deriv_profile_eq x.2.1.1.1.some hX).trans_lt hd⟩

/-- A deformation keeping the classes leads from the first families to the second. -/
def FoldLink (f g : FoldValues p d) : Prop :=
  ∃ H : Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d),
    KeepsFoldClasses H ∧
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
        H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = f x) ∧
      ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
        H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) = g x

/-- **A path of links is a chain of deformations.** -/
theorem exists_chain_of_transGen {f g : FoldValues p d} (h : TransGen FoldLink f g) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
      Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)),
      (∀ l, KeepsFoldClasses (H l)) ∧
        (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
          (H 0).value x (b := L.unop.len)
            ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = f x) ∧
        (∀ (l : Fin n) ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
          (H l.succ).value x (b := L.unop.len)
              ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
            (H l.castSucc).value x (b := L.unop.len)
              ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))) ∧
        ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
          (H (Fin.last n)).value x (b := L.unop.len)
            ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) = g x := by
  induction h with
  | single h =>
    obtain ⟨H, hk, hs, hf⟩ := h
    exact ⟨0, fun _ ↦ H, fun _ ↦ hk, hs, fun l ↦ l.elim0, hf⟩
  | tail _ h ih =>
    obtain ⟨n, H, hk, hs, hl, hf⟩ := ih
    obtain ⟨H', hk', hs', hf'⟩ := h
    refine ⟨n + 1, Fin.snoc H H', fun l ↦ ?_, fun L x ↦ ?_, fun l L x ↦ ?_, fun L x ↦ ?_⟩
    · cases l using Fin.lastCases with
      | last => simpa using hk'
      | cast l => simpa using hk l
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact hs x
    · cases l using Fin.lastCases with
      | last => simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
          (hs' x).trans (hf x).symm
      | cast l => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hl l x
    · simpa only [Fin.snoc_last] using hf' x

/-! ### The squeeze -/

/-- A collared star with its fold on the wall as a simplex of the star part. -/
abbrev foldStar {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) :
    (CobordismGeneral.Generation.starPart p (Relative.AxisData p) d : SSet.{0}).obj L :=
  ⟨x.1, x.2.1.1⟩

/-- A chart chosen for a star with its fold on the wall. -/
def foldChart {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) :
    BirthChart p (Relative.AxisData p) (familyOf (foldStarPart p d).ι x) :=
  x.2.1.1.1.some

variable (p d) in
/-- **The squeeze**, along charts chosen for the families. -/
def foldSqueeze : Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) :=
  chartSqueezeSweep (foldStarPart p d).ι fun _ x ↦ foldChart x

/-- **The squeeze keeps the classes.** -/
theorem keepsFoldClasses_foldSqueeze : KeepsFoldClasses (foldSqueeze p d) := by
  refine keepsFoldClasses_of_charts fun L x C b w ↦ ?_
  have hpiece := isPiece_regrid (isRegridding_chartSqueeze (foldStarPart p d).ι
    (fun _ x ↦ foldChart x) x w)
  refine ⟨x.2.1.1.2.piece hpiece, x.2.1.2.1.piece hpiece, x.2.2.piece hpiece,
    chartSqueezeChart _ (fun _ x ↦ foldChart x) x w,
    fun s ↦ ⟨fun hno X hX ↦ ?_, fun ⟨X, hX, hd⟩ ↦ ⟨X, ?_, ?_⟩⟩⟩
  · have hX' := (mem_foldSet_chartSqueezeChart _ (fun _ x ↦ foldChart x) x w s).1 hX
    exact ((C.deriv_profile_eq (foldChart x) ((foldChart x).fold_congr C hX').1).trans_ne
      (hno X ((foldChart x).fold_congr C hX').1) :)
  · exact (mem_foldSet_chartSqueezeChart _ (fun _ x ↦ foldChart x) x w s).2
      (C.fold_congr (foldChart x) hX).1 ((C.deriv_profile_eq (foldChart x) hX).trans_lt hd).le
  · exact (C.deriv_profile_eq (foldChart x) hX).trans_lt hd

/-- **The first link** leads from the inclusion to the squeezed families. -/
theorem foldLink_squeeze :
    FoldLink (fun _ x ↦ x.1 : FoldValues p d) fun L x ↦ (foldSqueeze p d).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  ⟨foldSqueeze p d, keepsFoldClasses_foldSqueeze,
    fun _ x ↦ chartSqueezeSweep_start _ _ x, fun _ _ ↦ rfl⟩

end CobordismProgram.Transfer
