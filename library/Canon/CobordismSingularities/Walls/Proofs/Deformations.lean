import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Test.Proofs.Deformations
import Canon.CobordismSingularities.Walls.Proofs.Flatten
import Canon.CobordismSingularities.Walls.Proofs.Spread

/-!
# Deforming bordisms with a domain wall into the model of two points as link

Flattening and then spreading deforms the bordisms with a domain wall into those with exactly
collared sides, supported wall and translated sides apart, and both motions keep these.  So the
model includes by a weak equivalence at every index, and an injective map onto it is one.

## Main results

* `CobordismSingularities.Walls.isWeakEquivalence_modelSub_ι`: the model costs nothing.
* `CobordismSingularities.Walls.isWeakEquivalence_of_range_modelSub`: the criterion.
* `CobordismSingularities.Walls.isOffset_linkEmb`: the two places of a link of two points qualify.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Walls

open Test CobordismProgram CobordismProgram.Fold

variable {n d l m : ℕ} {k : Fin d → ℕ} {e e' : ℕ → ℝ}

/-- A link of codimension one puts its coordinate `p` at the odd coordinate `2 * p + 1`. -/
theorem linkCoord_one_zero (p : ℕ) : linkCoord 1 0 p = 2 * p + 1 := by
  simp only [linkCoord, linkBody, Nat.not_lt_zero, if_false, pow_zero, one_dvd, if_true,
    Nat.div_one, one_mul, Nat.sub_zero]
  omega

/-- Two different places of points of a link of codimension one qualify as translations. -/
theorem isOffset_linkEmb {a b : ℝ} (h : a ≠ b) :
    IsOffset (linkEmb 1 0 (shiftInf a 0)) (linkEmb 1 0 (shiftInf b 0)) := by
  have hinj : Function.Injective (linkCoord 1 0) := fun p q e => by
    rw [linkCoord_one_zero, linkCoord_one_zero] at e
    omega
  have hout : ∀ i (v : ℕ → ℝ), i % 2 = 0 → linkEmb 1 0 v i = 0 := fun i v hi =>
    Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; rw [linkCoord_one_zero] at hp; omega)
  refine ⟨fun i hi => by rw [hout i _ hi, hout i _ hi], fun he => h ?_⟩
  have h1 := congrFun he (linkCoord 1 0 0)
  rwa [linkEmb, linkEmb, hinj.extend_apply, hinj.extend_apply] at h1

/-- Flattening keeps a collared and supported free boundary. -/
theorem flattenTuple_collaredSupported (p : StableFrBdryTuple n d m k l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hs : ∀ β, IsWallSupported (p.1.1.2 β))
    (w : Fin (l + 1) → ℝ) :
    (∀ β, IsCollared (flattenTuple w p).1.1.1 ((flattenTuple w p).1.1.2 β)) ∧
      ∀ β, IsWallSupported ((flattenTuple w p).1.1.2 β) :=
  ⟨fun β => (hc β).flattenGraph p β w, fun β => (hs β).flattenGraph p β w⟩

/-- Spreading keeps a collared and supported free boundary. -/
theorem spreadTuple_collaredSupported (p : StableFrBdryTuple n d m k l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hs : ∀ β, IsWallSupported (p.1.1.2 β))
    (w : Fin (l + 1) → ℝ) :
    (∀ β, IsCollared (spreadTuple w p).1.1.1 ((spreadTuple w p).1.1.2 β)) ∧
      ∀ β, IsWallSupported ((spreadTuple w p).1.1.2 β) :=
  ⟨fun β => isCollared_spread _ (hc β), fun β => isWallSupported_spread _ (hs β)⟩

/-- Membership in the collared bordisms, on the two sides. -/
theorem mem_collaredWallSub_iff {a : Index d} {L : SimplexCategoryᵒᵖ}
    (p : ((wallDiagram n d).obj a).obj L) :
    (collaredWallSub n d).Mem p ↔
      (Local.Sub.inter (collaredSub n d) (supportedSub n d)).Mem (d := a) (l := L)
          (StableWallTuple.plus p) ∧
        (Local.Sub.inter (collaredSub n d) (supportedSub n d)).Mem (d := a) (l := L)
          (StableWallTuple.plus (reflTuple p)) :=
  Iff.rfl

/-- Flattening keeps the model. -/
theorem flattenWall_mem_modelSub (he : IsOffset e e') {a : Index d} {L : SimplexCategoryᵒᵖ}
    (p : StableWallTuple n d a.1 (fun i => (a.2.unop i).len) L.unop.len)
    (h : (modelSub n d e e').Mem (d := a) (l := L) p) (w : Fin (L.unop.len + 1) → ℝ) :
    (modelSub n d e e').Mem (d := a) (l := L) (flattenWall w p) := by
  refine ⟨(mem_collaredWallSub_iff _).2 ⟨?_, ?_⟩, IsSeparated.flattenWall (he.even 0 rfl) h.2 w⟩
  · rw [plus_flattenWall]
    exact flattenTuple_collaredSupported _ h.1.1.1 h.1.1.2 w
  · rw [← flattenWall_reflTuple, plus_flattenWall]
    exact flattenTuple_collaredSupported _ h.1.2.1 h.1.2.2 w

/-- Spreading keeps the model. -/
theorem spreadWall_mem_modelSub (he : IsOffset e e') {a : Index d} {L : SimplexCategoryᵒᵖ}
    (p : StableWallTuple n d a.1 (fun i => (a.2.unop i).len) L.unop.len)
    (h : (modelSub n d e e').Mem (d := a) (l := L) p) (w : Fin (L.unop.len + 1) → ℝ) :
    (modelSub n d e e').Mem (d := a) (l := L) (spreadWall w p) := by
  refine ⟨(mem_collaredWallSub_iff _).2 ⟨?_, ?_⟩, IsSeparated.spreadWall he h.2 w⟩
  · rw [plus_spreadWall]
    exact spreadTuple_collaredSupported _ h.1.1.1 h.1.1.2 w
  · rw [← spreadWall_reflTuple, plus_spreadWall]
    exact spreadTuple_collaredSupported _ h.1.2.1 h.1.2.2 w

/-- Flattened and spread tuples are in the model. -/
theorem spreadWall_flattenWall_one_mem (he : IsOffset e e') {a : Index d} {L : SimplexCategoryᵒᵖ}
    (p : StableWallTuple n d a.1 (fun i => (a.2.unop i).len) L.unop.len) :
    (modelSub n d e e').Mem (d := a) (l := L)
      (spreadWall (fun _ => 1) (flattenWall (fun _ => 1) p)) := by
  refine ⟨(mem_collaredWallSub_iff _).2 ⟨?_, ?_⟩, isSeparated_spreadWall_one he _⟩
  · rw [plus_spreadWall, plus_flattenWall]
    exact ⟨fun β => isCollared_spread _ (isCollared_flattenGraph_one p.plus β),
      fun β => isWallSupported_spread_one _⟩
  · rw [← spreadWall_reflTuple, ← flattenWall_reflTuple, plus_spreadWall, plus_flattenWall]
    exact ⟨fun β => isCollared_spread _ (isCollared_flattenGraph_one (reflTuple p).plus β),
      fun β => isWallSupported_spread_one _⟩

/-- **The model costs nothing.** -/
theorem isWeakEquivalence_modelSub_ι (he : IsOffset e e') (a : Index d) :
    IsWeakEquivalence ((modelSub n d e e').ι.app a) := by
  refine ((IsSubHomotopicId.of_pairing_end (S := (modelSub n d e e').set a)
      (flattenWallPairing n d a.1 a.2) (fun _ x _ h => flattenWall_mem_modelSub he x h _)
      (flattenWallPairing_zero a.1 a.2) rfl (IsSubHomotopicId.id _)).comp
    (IsSubHomotopicId.of_pairing_end (spreadWallPairing n d a.1 a.2)
      (fun _ x _ h => spreadWall_mem_modelSub he x h _)
      (spreadWallPairing_zero a.1 a.2) rfl (IsSubHomotopicId.id _))).isWeakEquivalence_ι
    fun L x => ?_
  have hw : ∀ y : (((PBordFrWallGamma n d).obj a.1).obj a.2).obj L,
      Retract.interWeight (SSet.ι₁.app L y).2 = fun _ => 1 :=
    fun y => funext fun _ => Nat.cast_one
  show (modelSub n d e e').Mem (d := a) (l := L)
    (spreadWall (Retract.interWeight (SSet.ι₁.app L _).2)
      (flattenWall (Retract.interWeight (SSet.ι₁.app L x).2) x))
  rw [hw, hw]
  exact spreadWall_flattenWall_one_mem he x

/-- **An injective map onto the model is a weak equivalence.** -/
theorem isWeakEquivalence_of_range_modelSub (he : IsOffset e e') {a : Index d} {A : SSet.{0}}
    (F : A ⟶ (wallDiagram n d).obj a) (hinj : ∀ L, Function.Injective (F.app L))
    (hrange : ∀ L, Set.range (F.app L) = ((modelSub n d e e').set a).obj L) :
    IsWeakEquivalence F := by
  let S := (modelSub n d e e').set a
  let F' : A ⟶ (S : SSet.{0}) := SSet.Subcomplex.lift F (by
    rintro L _ ⟨x, rfl⟩
    exact (hrange L).le ⟨x, rfl⟩)
  have : ∀ L, IsIso (F'.app L) := fun L => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => hinj L (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hrange L).ge y.2
    exact ⟨x, Subtype.ext hx⟩
  have : IsIso F' := NatIso.isIso_of_isIso_app F'
  exact (isWeakEquivalence_of_isIso F').comp (isWeakEquivalence_modelSub_ι he a)

end CobordismSingularities.Walls
