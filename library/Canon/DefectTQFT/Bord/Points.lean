import Canon.DefectTQFT.Bord.DefectMap
import Canon.Lemmas.DefectTQFT.Bord.Cone
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Point defects from states on spheres

Let `D` be defect data without labels of points.  A set `P` with a decorated sphere for each of its
elements gives the data `D` with the points `P`.  A defect theory on these data turns a label of
points into a vector, its value on the ball around such a point, and this state on the sphere
around the point is invariant.  The theory is complete when every invariant state comes from
exactly one label.

## Main definitions

* `FurtherTheory.withPoints σ`: defect data with added points.
* `FurtherTheory.addPoints σ`: the map from the data without points.
* `FurtherTheory.invariantStates Z S`: the invariant states on a decorated sphere.
* `FurtherTheory.IsPointComplete Z`: completeness.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u w

namespace FurtherTheory

variable {n : ℕ} (D : DefectData.{u} (n + 1))

/-- The decorated spheres that can surround a point. -/
def PointSphere : Type u :=
  {S : DefectObj D // IsDefectSphere D.adjacency (i := 0) S.complex}

/-- The labels of `D`, with the set `P` for points. -/
def pointedLabel (P : Type u) (i : Fin (n + 2)) : Type u :=
  Fin.cases P (fun j => D.Label j.succ) i

variable {D}
variable [IsEmpty (D.Label 0)] {P : Type u}

variable (P) in
/-- The labels of `D` as labels of the data with points. -/
def toPointedLabel : ∀ i, D.Label i → pointedLabel D P i :=
  Fin.cases (fun x => isEmptyElim x) fun _ x => x

/-- The spheres around strata in the data with points: around a positive point of label `x` it is
`σ x` and around a negative one the reversed sphere, and around other strata it is that of `D`. -/
def pointedAdjacency (σ : P → PointSphere D) :
    ∀ i : Fin (n + 1), pointedLabel D P i.castSucc → ℤˣ → Class (pointedLabel D P) (i + 1) :=
  Fin.cases (fun x ε => if ε = 1 then .mk ((σ x).1.complex.mapLabel (toPointedLabel P))
      else .mk ((σ x).1.complex.mapLabel (toPointedLabel P)).reverse)
    fun i x ε => Quot.map (StratifiedComplex.mapLabel (toPointedLabel P))
      (fun _ _ h => h.mapLabel (toPointedLabel P)) (D.adjacency i.succ x ε)

theorem mk_mapLabel_toPointedLabel (σ : P → PointSphere D)
    (i : Fin (n + 1)) (x : D.Label i.castSucc) (ε : ℤˣ) (S : StratifiedComplex D.Label (i + 1))
    (hS : Class.mk S = D.adjacency i x ε) :
    Class.mk (S.mapLabel (toPointedLabel P)) = pointedAdjacency σ i (toPointedLabel P _ x) ε := by
  induction i using Fin.cases with
  | zero => exact isEmptyElim (α := D.Label 0) x
  | succ i => exact congrArg (Quot.map (StratifiedComplex.mapLabel (toPointedLabel P))
      fun _ _ h => h.mapLabel (toPointedLabel P)) hS

/-- The defect data `D`, which have no points, with the set `P` of labels of points: a point of
label `x` is surrounded by the decorated sphere `σ x`.  Spheres may occur for many labels or for
none.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26 -/
def withPoints (σ : P → PointSphere D) : DefectData.{u} (n + 1) where
  Label := pointedLabel D P
  adjacency := pointedAdjacency σ
  adjacency_neg i x := by
    induction i using Fin.cases with
    | zero =>
      have h : ∀ S : Class (pointedLabel D P) 1, ∀ R : Class (pointedLabel D P) 1, S.reverse = R →
          (if (-1 : ℤˣ) = 1 then S else R) = Class.reverse (if (1 : ℤˣ) = 1 then S else R) :=
        fun S R h => by rw [if_neg (by decide), if_pos rfl, h]
      exact h _ _ rfl
    | succ i =>
      have h : ∀ C : Class D.Label (i.succ + 1),
          Quot.map (StratifiedComplex.mapLabel (toPointedLabel P))
            (fun _ _ h => h.mapLabel (toPointedLabel P)) C.reverse =
          Class.reverse (Quot.map (StratifiedComplex.mapLabel (toPointedLabel P))
            (fun _ _ h => h.mapLabel (toPointedLabel P)) C) := fun C => by
        induction C using Quot.ind with
        | _ S => exact congrArg (Quot.mk _) (mapLabel_reverse (toPointedLabel P) S)
      exact (congrArg _ (D.adjacency_neg i.succ x)).trans (h _)
  exists_isDefectSphere i x ε := by
    induction i using Fin.cases with
    | zero =>
      have h := (σ x).2.mapLabel (toPointedLabel P) (mk_mapLabel_toPointedLabel σ)
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h⟩
      · exact ⟨_, (if_neg hε).symm, h.reverse⟩
    | succ i =>
      obtain ⟨S, hS, h⟩ := D.exists_isDefectSphere i.succ x ε
      exact ⟨S.mapLabel (toPointedLabel P),
        congrArg (Quot.map (StratifiedComplex.mapLabel (toPointedLabel P))
          fun _ _ h => h.mapLabel (toPointedLabel P)) hS,
        h.mapLabel (toPointedLabel P) (mk_mapLabel_toPointedLabel σ)⟩

/-- The map of defect data from the data without points to those with points, the identity on
labels of strata of positive dimension.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26 -/
def addPoints (σ : P → PointSphere D) : DefectMap D (withPoints σ) where
  label := toPointedLabel P
  mk_mapLabel := mk_mapLabel_toPointedLabel σ

omit [IsEmpty (D.Label 0)] in
/-- The bordism `B` is the ball around a point with the label `x` and the sign `ε`: the cone on its
boundary `S`, with that point as apex. -/
def IsPointBall {S : DefectObj D} (B : DefectBordism (DefectObj.empty D) S) (x : D.Label 0)
    (ε : ℤˣ) : Prop :=
  ∃ a, IsConeAt B.complex a ∧ B.complex.label {a} = some ⟨0, x⟩ ∧ B.complex.orient {a} = ε ∧
    ∀ s ∈ B.complex.faces, a ∉ s → ∃ t ∈ S.complex.faces, t.image B.outMap = s

/-- The bordism `H` from the sphere `S` to itself is what remains of the ball on `S` when its image
under an embedding into itself is removed: glued around the ball it gives the ball. -/
def IsShell (S : PointSphere D) (H : S.1 ⟶ S.1) : Prop :=
  ∀ B : DefectBordism (DefectObj.empty _) ((addPoints fun _ : PUnit => S).obj S.1),
    IsPointBall B (D := withPoints fun _ : PUnit => S) ⟨⟩ 1 →
      B.toHom ≫ (addPoints fun _ : PUnit => S).functor.map H = B.toHom

variable {k : Type w} [Field k]

/-- The space of invariant states on the decorated sphere `S`: the vectors that `Z` assigns to `S`
which are fixed by every bordism left over when the ball on `S` is embedded into itself.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.25 -/
def invariantStates (Z : DefectObj D ⥤ ModuleCat.{w} k) (S : PointSphere D) :
    Submodule k (Z.obj S.1) where
  carrier := {ψ | ∀ H, IsShell S H → (Z.map H).hom ψ = ψ}
  add_mem' hψ hφ H hH := by rw [map_add, hψ H hH, hφ H hH]
  zero_mem' _ _ := map_zero _
  smul_mem' c ψ hψ H hH := by rw [map_smul, hψ H hH]

omit [IsEmpty (D.Label 0)] in
/-- The vector that a theory assigns to a bordism out of the empty object. -/
def stateOf (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.LaxMonoidal] {S : DefectObj D}
    (B : DefectBordism (DefectObj.empty D) S) : Z.obj S :=
  (Functor.LaxMonoidal.ε Z ≫ Z.map B.toHom).hom (1 : k)

/-- A defect theory on data with points is **complete** for points: at every decorated sphere `S`
the labels of points with the sphere `S` are in bijection with the invariant states on `S`, a label
going to the state of the ball around a positive point.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26 -/
def IsPointComplete {σ : P → PointSphere D} (Z : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k)
    [Z.LaxMonoidal] : Prop :=
  ∀ S : PointSphere D, ∀ ψ ∈ invariantStates ((addPoints σ).functor ⋙ Z) S,
    ∃! x : P, Class.mk (σ x).1.complex = Class.mk S.1.complex ∧
      ∀ B : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).obj S.1),
        IsPointBall B (D := withPoints σ) x 1 → stateOf Z B = ψ

end FurtherTheory
