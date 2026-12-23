/-
The homotopy spectral sequence of a tower of based spaces.
-/
import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.HomotopyGroup.MappingFiber
import Canon.Topology.PointedTop
import Mathlib.CategoryTheory.Limits.Cones

/-!
# The homotopy spectral sequence of a tower of based spaces

A tower `⋯ → X₂ → X₁ → X₀` of based spaces has homotopy fibres `F(i, j)` of the maps `Xᵢ → Xⱼ`,
`j ≤ i`. The term `E_r^{s,t}`, `r ≥ 1`, `t ≥ s`, of its homotopy spectral sequence consists of the
elements of `π_{t-s} F(s + 1, s + 1 - r)` that come from `π_{t-s} F(s + r, s)`. It is a group for
`t > s` and a based set for `t = s`. The differential `d_r : E_r^{s,t} → E_r^{s+r,t+r-1}`, `t > s`,
is the boundary map of homotopy groups.

The fibre of filtration `s` is that of `X_{s+1} → X_s`. So for the tower of total spaces of a
cosimplicial space, `X_s` is the stage that uses the levels below `s`, and `X₀` is a point.

## Main definitions

* `ComplementaryLemmas.basedHomotopyMap`: the map that a based map induces on homotopy groups.
* `ComplementaryLemmas.PointedTower.fiber`: the homotopy fibre `F(i, j)`.
* `ComplementaryLemmas.PointedTower.page`: the terms of the spectral sequence.
* `ComplementaryLemmas.PointedTower.differential`: its differentials.
* `ComplementaryLemmas.PointedTower.ConvergesCompletely`: complete convergence to the homotopy groups of a
  space over the tower.
-/

universe u

open CategoryTheory Opposite
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The map `πₙ(X) → πₙ(Y)` of a based map `f : X → Y`: the class of a cube `γ` goes to the class of
`f ∘ γ`. -/
def basedHomotopyMap {X Y : PointedTop.{u}} (f : X ⟶ Y) (n : ℕ) :
    HomotopyGroup (Fin n) X X.base → HomotopyGroup (Fin n) Y Y.base :=
  Quotient.map (fun γ => ⟨f.1.comp γ.1, fun y hy => (congrArg f.1 (γ.2 y hy)).trans f.2⟩)
    fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f.1

/-- The based space of loops of a based space. -/
def pointedLoops (X : PointedTop.{u}) : PointedTop.{u} := ⟨Path X.base X.base, Path.refl X.base⟩

/-- The map `πₙ₊₁(X) → πₙ(ΩX)` that reads the last coordinate of a cube as the time of a loop. -/
def toBasedLoops (X : PointedTop.{u}) (n : ℕ) : HomotopyGroup (Fin (n + 1)) X X.base →
    HomotopyGroup (Fin n) (pointedLoops X) (pointedLoops X).base :=
  Quotient.map GenLoop.toLoops fun _ _ h => GenLoop.toLoops_homotopic h

namespace PointedTower

variable (T : ℕᵒᵖ ⥤ PointedTop.{u}) {i j i' j' : ℕ}

/-- The map `Xᵢ → Xⱼ` of a tower, `j ≤ i`. -/
abbrev restriction (h : j ≤ i) : T.obj (op i) ⟶ T.obj (op j) := T.map (homOfLE h).op

/-- Restricting in two steps is restricting once. -/
theorem restriction_restriction {k : ℕ} (h : j ≤ i) (h' : k ≤ j) (x : T.obj (op i)) :
    (restriction T h').1 ((restriction T h).1 x) = (restriction T (h'.trans h)).1 x := by
  rw [show restriction T (h'.trans h) = restriction T h ≫ restriction T h' from
    T.map_comp (homOfLE h).op (homOfLE h').op]
  rfl

/-- The homotopy fibre `F(i, j)` of the map `Xᵢ → Xⱼ` of a tower, `j ≤ i`: a point of `Xᵢ` with a
path in `Xⱼ` from its image to the base point. -/
def fiber (h : j ≤ i) : PointedTop.{u} :=
  ⟨(restriction T h).1.MappingFiber (T.obj (op j)).base,
    ContinuousMap.MappingFiber.base _ (restriction T h).2⟩

/-- The projection `F(i, j) → Xᵢ`. -/
def fiberProj (h : j ≤ i) : fiber T h ⟶ T.obj (op i) :=
  ⟨ContinuousMap.MappingFiber.proj _, rfl⟩

/-- The inclusion `ΩXⱼ → F(i, j)` of the loops of `Xⱼ` in the homotopy fibre. -/
def ofLoops (h : j ≤ i) : pointedLoops (T.obj (op j)) ⟶ fiber T h :=
  ⟨ContinuousMap.MappingFiber.ofLoop _ (restriction T h).2, rfl⟩

/-- The map `F(i, j) → F(i', j')` for `i' ≤ i` and `j' ≤ j`. -/
def fiberMap (h : j ≤ i) (h' : j' ≤ i') (hi : i' ≤ i) (hj : j' ≤ j) : fiber T h ⟶ fiber T h' :=
  ⟨⟨fun q => ⟨((restriction T hi).1 q.1.1, (restriction T hj).1.comp q.1.2), by
      rw [ContinuousMap.comp_apply, q.2.1, restriction_restriction, restriction_restriction], by
      rw [ContinuousMap.comp_apply, q.2.2, (restriction T hj).2]⟩,
    (((restriction T hi).1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp _).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩,
    Subtype.ext (Prod.ext (restriction T hi).2 (ContinuousMap.ext fun _ => (restriction T hj).2))⟩

/-- The term `E_{r+1}^{s,s+n}` of the homotopy spectral sequence of a tower: the elements of
`πₙ F(s + 1, s - r)` that come from `πₙ F(s + r + 1, s)`. Here `s - r` is `0` for `s < r`. -/
def page (r s n : ℕ) : Set (HomotopyGroup (Fin n) (fiber T (show s - r ≤ s + 1 by omega))
    (fiber T (show s - r ≤ s + 1 by omega)).base) :=
  Set.range (basedHomotopyMap (fiberMap T (show s ≤ s + r + 1 by omega)
    (show s - r ≤ s + 1 by omega) (by omega) (by omega)) n)

/-- The boundary map `πₙ₊₁ F(i, j) → πₙ₊₁ Xᵢ → πₙ₊₁ Xⱼ' = πₙ ΩXⱼ' → πₙ F(i', j')`, for `j' ≤ i` and
`j' ≤ i'`. -/
def boundary (h : j ≤ i) (h' : j' ≤ i') (hij : j' ≤ i) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base) :
    HomotopyGroup (Fin n) (fiber T h') (fiber T h').base :=
  basedHomotopyMap (ofLoops T h') n (toBasedLoops _ n
    (basedHomotopyMap (fiberProj T h ≫ restriction T hij) (n + 1) x))

/-- The boundary map commutes with the maps between the homotopy fibres. -/
theorem boundary_fiberMap {k l k' l' : ℕ} (h : j ≤ i) (h' : j' ≤ i') (hij : j' ≤ i)
    (g : l ≤ k) (g' : l' ≤ k') (gkl : l' ≤ k) (hi : k ≤ i) (hj : l ≤ j) (hi' : k' ≤ i')
    (hj' : l' ≤ j') (n : ℕ) (x : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base) :
    boundary T g g' gkl n (basedHomotopyMap (fiberMap T h g hi hj) (n + 1) x) =
      basedHomotopyMap (fiberMap T h' g' hi' hj') n (boundary T h h' hij n x) := by
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine congrArg Quotient.mk' (GenLoop.ext _ _ fun y => Subtype.ext (Prod.ext ?_
      (ContinuousMap.ext fun t => ?_)))
    · exact (restriction T hi').2.symm
    · exact (restriction_restriction T hi gkl _).trans (restriction_restriction T hij hj' _).symm

/-- The differential `d_{r+1} : E_{r+1}^{s,s+n+1} → E_{r+1}^{s+r+1,s+r+1+n}`: the boundary map
`πₙ₊₁ F(s + 1, s - r) → πₙ₊₁ X_{s+1} → πₙ F(s + r + 2, s + 1)`. -/
def differential (r s n : ℕ) (x : page T r s (n + 1)) : page T r (s + r + 1) n :=
  ⟨boundary T (by omega) (by omega) (by omega) n x.1, by
    obtain ⟨y, hy⟩ := x.2
    exact ⟨boundary T (by omega) (by omega) (by omega) n y, by
      rw [← hy, boundary_fiberMap]⟩⟩

/-- On the first page there is no condition: `E₁^{s,s+n}` is all of `πₙ F(s + 1, s)`. -/
theorem page_zero (s n : ℕ) : page T 0 s n = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ⟨x, ?_⟩
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine congrArg Quotient.mk' (GenLoop.ext _ _ fun y => ?_)
    have h (k : ℕ) (z : T.obj (op k)) : (restriction T le_rfl).1 z = z := by
      rw [show restriction T (le_refl k) = 𝟙 _ from T.map_id (op k)]
      rfl
    exact Subtype.ext (Prod.ext (h (s + 1) _) (ContinuousMap.ext fun t => h s _))

variable {T} (c : Limits.Cone T)

/-- The map `πₙ(X) → πₙ(X_s)` of a based space `X` over a tower. -/
def toStage (s n : ℕ) : HomotopyGroup (Fin n) c.pt c.pt.base →
    HomotopyGroup (Fin n) (T.obj (op s)) (T.obj (op s)).base :=
  basedHomotopyMap (X := c.pt) (c.π.app (op s)) n

/-- The homotopy spectral sequence of a tower of based spaces `X_s` with `X₀` a point *converges
completely* to `πₙ(X)`, for a based space `X` over the tower: an element of `πₙ(X)` is the same as a
compatible family of elements of the `πₙ(X_s)`, and every element of `E_∞^{s,s+n}` is the image of
an element of `πₙ(X)` that becomes trivial in `πₙ(X_s)`. For `r ≥ s` the term `E_{r+1}^{s,s+n}` lies
in `πₙ F(s + 1, 0) = πₙ(X_{s+1})`, and `E_∞^{s,s+n}` is the intersection of these terms. -/
structure ConvergesCompletely (n : ℕ) : Prop where
  /-- An element of `πₙ(X)` is determined by its images in the `πₙ(X_s)`. -/
  ext (x y : HomotopyGroup (Fin n) c.pt c.pt.base) :
    (∀ s, toStage c s n x = toStage c s n y) → x = y
  /-- Compatible elements of the `πₙ(X_s)` come from an element of `πₙ(X)`. -/
  exists_lift (x : ∀ s : ℕ, HomotopyGroup (Fin n) (T.obj (op s)) (T.obj (op s)).base) :
    (∀ s, basedHomotopyMap (restriction T (Nat.le_succ s)) n (x (s + 1)) = x s) →
      ∃ y, ∀ s, toStage c s n y = x s
  /-- Every element of `E_∞^{s,s+n}` comes from an element of `πₙ(X)` of filtration `s`. -/
  exists_of_mem_page (s : ℕ)
    (x : HomotopyGroup (Fin n) (T.obj (op (s + 1))) (T.obj (op (s + 1))).base) :
    (∀ r, s ≤ r → ∃ y ∈ page T r s n, basedHomotopyMap (fiberProj T _) n y = x) →
      ∃ y, toStage c (s + 1) n y = x ∧ toStage c s n y = Quotient.mk' GenLoop.const

end PointedTower

end ComplementaryLemmas
