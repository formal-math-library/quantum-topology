import Canon.CobordismGeneral.Generation.Proofs.Legs.ChartSqueeze
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightTilt
import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.SweepChain

/-!
# Chains of deformations from star families to straight data

Both comparisons of a step of births deform the star families to families of straight data.  Such a
deformation keeps star families so when it has charts at every time whose fold has no critical
point where the given one has none and descends where it does: then the families of the class
before the step and the new ones of the middle stay in their parts.  A straightening is a chain of
these deformations which starts at the inclusion and ends at natural straight data.  The squeeze
is the first link of one, whatever follows it.

## Main definitions

* `CobordismGeneral.Generation.KeepsStarClasses`: deformations inside the parts of the star.
* `CobordismGeneral.Generation.starPartSqueeze`: the squeeze of the star part.
* `CobordismGeneral.Generation.IsStarStraightening`: chains ending at straight data.

## Main results

* `CobordismGeneral.Generation.keepsStarClasses_starPartSqueeze`.
* `CobordismGeneral.Generation.IsStarStraightening.exists_isHomotopic`: the straightening inside
  any part which the chain keeps, and `exists_isHomotopic_pairPart`.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep isPiece_regrid)
open CobordismGeneral.Sites (familyOf)

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}

namespace BirthChart

variable {m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C C' : BirthChart p Q σ)

/-- Two charts have the same slopes on the fold. -/
theorem deriv_profile_eq {s : Canon.TopologicalSimplex a.len} {X : ℝ} (hX : X ∈ C.foldSet s) :
    deriv (fun Y ↦ C'.profile (Y, s)) X = deriv (fun Y ↦ C.profile (Y, s)) X := by
  simpa only [iteratedDeriv_one] using C.fold_eq C' hX 1

end BirthChart

variable {d : Local.Index (j + 2)}

/-- A deformation of the star part keeps its classes: the families stay star families, and stay
in the class before the step, or among the new ones of the middle, where they are in it. -/
structure KeepsStarClasses
    (H : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)) : Prop where
  /-- The families stay in the star part. -/
  star : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) ⦃b : ℕ⦄
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
      H.value x w ∈ (starPart p Q d).obj _
  /-- Those before the step stay there. -/
  old : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    x.1 ∈ ((filtration (j + 1) ((p : ℕ) + 1)).set d).obj L → ∀ ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        H.value x w ∈ ((filtration (j + 1) ((p : ℕ) + 1)).set d).obj _
  /-- The new ones of the middle stay new. -/
  pair : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    x.1 ∈ (pairPart p Q d).obj L → ∀ ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        H.value x w ∈ (pairPart p Q d).obj _

/-- **Charts along a deformation which keep the sign of the slope make it keep the classes.** -/
theorem keepsStarClasses_of_charts (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    {H : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L)
      (C : BirthChart p Q (familyOf (starPart p Q d).ι x)) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        HasCriticalPointsIn
            (fun J : CriticalData (j + 1 + 1) ↦
              J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ))
            (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌) ∧
          ∃ C' : BirthChart p Q (a := ⦋b⦌)
              (H.value x w : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ ⦋b⦌),
            ∀ s, ((∀ X ∈ C.foldSet (w s).1, deriv (fun Y ↦ C.profile (Y, (w s).1)) X ≠ 0) →
                ∀ X ∈ C'.foldSet s, deriv (fun Y ↦ C'.profile (Y, s)) X ≠ 0) ∧
              ((∃ X ∈ C.foldSet (w s).1, deriv (fun Y ↦ C.profile (Y, (w s).1)) X < 0) →
                ∃ X ∈ C'.foldSet s, deriv (fun Y ↦ C'.profile (Y, s)) X < 0)) :
    KeepsStarClasses H where
  star L x b w := by
    obtain ⟨hdata, C', -⟩ := h x x.2.1.some w
    exact ⟨⟨C'⟩, hdata⟩
  old L x hx b w := by
    obtain ⟨-, C', hC'⟩ := h x x.2.1.some w
    have hno := (x.2.1.some.hasCriticalPointsIn_old_iff hQ).1 hx
    exact (C'.hasCriticalPointsIn_old_iff hQ).2 fun z hz ↦
      (hC' z.2).1 (fun X hX ↦ hno (X, (w z.2).1) hX) z.1 hz
  pair L x hx b w := by
    obtain ⟨C, hC⟩ := hx
    obtain ⟨-, C', hC'⟩ := h x x.2.1.some w
    refine ⟨C', fun s ↦ (hC' s).2 ?_⟩
    obtain ⟨X, hX, hd⟩ := hC (w s).1
    exact ⟨X, (C.fold_congr x.2.1.some hX).1, (C.deriv_profile_eq x.2.1.some hX).trans_lt hd⟩

/-- A chart chosen for a family of the star part. -/
def starChart {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    BirthChart p Q (familyOf (starPart p Q d).ι x) :=
  x.2.1.some

variable (p Q d) in
/-- **The squeeze of the star part**, along charts chosen for its families. -/
def starPartSqueeze :
    Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) :=
  chartSqueezeSweep (starPart p Q d).ι fun _ x ↦ starChart x

/-- It starts at the inclusion. -/
theorem starPartSqueeze_start {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (starPartSqueeze p Q d).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = x.1 :=
  chartSqueezeSweep_start _ _ x

/-- **The squeeze keeps the classes.** -/
theorem keepsStarClasses_starPartSqueeze (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1)) :
    KeepsStarClasses (starPartSqueeze p Q d) := by
  refine keepsStarClasses_of_charts hQ fun L x C b w ↦
    ⟨x.2.2.piece (isPiece_regrid (isRegridding_chartSqueeze (starPart p Q d).ι
      (fun _ x ↦ starChart x) x w)), chartSqueezeChart _ (fun _ x ↦ starChart x) x w,
      fun s ↦ ⟨fun hno X hX ↦ ?_, fun ⟨X, hX, hd⟩ ↦ ⟨X, ?_, ?_⟩⟩⟩
  · have hX' := (mem_foldSet_chartSqueezeChart _ (fun _ x ↦ starChart x) x w s).1 hX
    exact ((C.deriv_profile_eq (starChart x) ((starChart x).fold_congr C hX').1).trans_ne
      (hno X ((starChart x).fold_congr C hX').1) :)
  · exact (mem_foldSet_chartSqueezeChart _ (fun _ x ↦ starChart x) x w s).2
      (C.fold_congr (starChart x) hX).1 ((C.deriv_profile_eq (starChart x) hX).trans_lt hd).le
  · exact (C.deriv_profile_eq (starChart x) hX).trans_lt hd

variable {n i : ℕ}

/-- **A straightening of the star part**: a chain of deformations keeping the classes, from the
inclusion to the families of straight data which agree on faces. -/
structure IsStarStraightening
    (H : Fin (n + 1) → Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
    (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card i) : Prop where
  /-- Each deformation keeps the classes. -/
  keeps : ∀ l, KeepsStarClasses (H l)
  /-- The first starts at the inclusion. -/
  start : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    (H 0).value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = x.1
  /-- Each starts where the one before ends. -/
  link : ∀ (l : Fin n) ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    (H l.succ).value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (H l.castSucc).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  /-- The last ends at the families of the data. -/
  finish : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    (H (Fin.last n)).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (T x).family (a := L.unop) (ContinuousMap.id _)
  /-- The data agree on faces. -/
  natural : StraightData.IsNatural T

namespace IsStarStraightening

variable
  {H : Fin (n + 1) → Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card i}

variable (h : IsStarStraightening H T)
include h

/-- **Straightening inside a part** which the chain keeps: its inclusion into the star part is
homotopic inside it to the families of the data. -/
theorem exists_isHomotopic {S : ((fieldBord (labelType (j + 2))).obj d).Subcomplex}
    (hle : S ≤ starPart p Q d)
    (hS : ∀ l ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L), x.1 ∈ S.obj L →
      ∀ ⦃b : ℕ⦄
        (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
          (H l).value x w ∈ S.obj _) :
    ∃ v : (S : SSet.{0}) ⟶ (S : SSet.{0}),
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (S : SSet.{0}).obj L),
        (v.app L x).1 = (T ⟨x.1, hle L x.2⟩).family (a := L.unop) (ContinuousMap.id _)) ∧
      Canon.IsHomotopic (𝟙 (S : SSet.{0})) v := by
  let inS : ∀ _ : Fin (n + 1), Sweep (S : SSet.{0}) (S : SSet.{0}) := fun l ↦
    ((H l).comp (SSet.Subcomplex.homOfLE hle)).lift S fun L x _ w ↦ hS l _ x.2 w
  have hh : ∀ l, Canon.IsHomotopic (𝟙 (S : SSet.{0})) (inS l).finish := fun l ↦ by
    induction l using Fin.induction with
    | zero => exact (inS 0).isHomotopic_finish fun L x ↦ Subtype.ext (h.start _)
    | succ l ih =>
      exact ih.trans ((inS l.succ).isHomotopic_finish fun L x ↦ Subtype.ext (h.link l _))
  exact ⟨_, fun L x ↦ h.finish _, hh (Fin.last n)⟩

/-- **The new star families of the middle straighten inside their part.** -/
theorem exists_isHomotopic_pairPart (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1)) :
    ∃ v : (pairPart p Q d : SSet.{0}) ⟶ (pairPart p Q d : SSet.{0}),
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart p Q d : SSet.{0}).obj L),
        (v.app L x).1 = (T ⟨x.1, ((mem_pairPart_iff hQ x.1).1 x.2).1⟩).family (a := L.unop)
          (ContinuousMap.id _)) ∧
      Canon.IsHomotopic (𝟙 (pairPart p Q d : SSet.{0})) v :=
  h.exists_isHomotopic (fun _ z hz ↦ ((mem_pairPart_iff hQ z).1 hz).1)
    fun l _ x hx _ w ↦ (h.keeps l).pair x hx w

end IsStarStraightening

end CobordismGeneral.Generation
