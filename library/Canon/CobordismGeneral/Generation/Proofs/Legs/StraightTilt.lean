import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightData
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# Tilting away the critical points of straight births

The tilt of straight data is straight data with the amount of the tilt as a further parameter.  It
starts at the given data and is natural in the parameters, so straight data natural in the
simplices of a simplicial set give a deformation.  At the end there are no critical points, and
families without critical points have none on the way.

## Main definitions

* `CobordismGeneral.Generation.StraightData.tilt`: the tilted data.
* `CobordismGeneral.Generation.StraightData.tiltSweep`: the deformation of natural data.

## Main results

* `CobordismGeneral.Generation.StraightData.family_tilt_zero`, `family_tilt_comap`: starts and
  naturality.
* `CobordismGeneral.Generation.StraightData.tiltSweep_finish_mem`, `tiltSweep_mem`: the end has no
  critical point, and none appears where there is none.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation.StraightData

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j i m : ℕ}
  {k : Fin (j + 2) → ℕ} (X : StraightData P k m i)

/-- The tilted data. -/
def tilt : StraightData (P × I) k m i where
  grid := X.straight.tiltGrid
  profile := X.straight.fold.tilt
  left := X.left.comp ⟨Prod.fst, continuous_fst⟩
  right := X.right.comp ⟨Prod.fst, continuous_fst⟩
  framing := X.framing.comp ⟨Prod.fst, continuous_fst⟩
  colour := X.colour
  one_le := X.one_le
  le_top := X.le_top
  straight := X.straight.isStraightBirth_tilt

variable [T2Space P] {a : SimplexCategory}

/-- **The tilt starts at the data.** -/
theorem family_tilt_zero (g : C(Canon.TopologicalSimplex a.len, P)) :
    X.tilt.family (g.prodMk (ContinuousMap.const _ 0)) = X.family g :=
  (X.tilt.family_comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0)) g).symm.trans
    ((X.tilt.comap _).family_congr g X g rfl
      (congrArg (fun D : MovingGrid P k ↦ D.grid g) X.straight.tiltGrid_zero)
      (fun x s ↦ (X.straight.fold.tilt_zero x (g s)).symm) fun _ ↦ rfl)

/-- **The tilt is natural in the parameters.** -/
theorem family_tilt_comap [T2Space P'] {Y : StraightData P' k m i} (φ : C(P', P))
    (hc : Y.colour = X.colour) (hI : Y.grid = X.grid.comap φ)
    (hμ : ∀ x s, Y.profile (x, s) = X.profile (x, φ s)) (hp : ∀ s, Y.left s = X.left (φ s))
    (hq : ∀ s, Y.right s = X.right (φ s)) (hB : ∀ s, Y.framing s = X.framing (φ s))
    (w : C(Canon.TopologicalSimplex a.len, P' × I)) :
    Y.tilt.family w = X.tilt.family ((φ.prodMap (ContinuousMap.id I)).comp w) :=
  X.tilt.family_eq_of_comap (Y := Y.tilt) _ hc (X.straight.tiltGrid_comap Y.straight φ hI hμ hp hq)
    (fun x s ↦ X.straight.fold.tilt_comap Y.straight.fold φ hμ hp hq x s) (fun s ↦ hB s.1) w

omit [T2Space P] in
/-- The slope of the tilt is positive at its end and where that of the fold is. -/
theorem deriv_tilt_profile_pos (r : P × I)
    (h : r.2 = 1 ∨ ∀ x ∈ Icc (X.left r.1) (X.right r.1), 0 < deriv (fun x ↦ X.profile (x, r.1)) x)
    {x : ℝ} (hx : x ∈ Icc (X.tilt.left r) (X.tilt.right r)) :
    0 < deriv (fun x ↦ X.tilt.profile (x, r)) x := by
  change 0 < deriv (fun x ↦ X.straight.fold.tilt (x, r)) x
  rcases h with e | hpos
  · rw [show r = (r.1, (1 : I)) from Prod.ext rfl e]
    exact X.straight.fold.deriv_tilt_pos hx
  · rw [X.straight.fold.deriv_tilt]
    exact add_pos_of_pos_of_nonneg (hpos x hx)
      (mul_nonneg r.2.2.1 (X.straight.fold.tiltBound_pos r.1).le)

/-- Data over each simplex of a simplicial set which agree on faces. -/
structure IsNatural {K : SSet.{0}} {k : Fin (j + 2) → ℕ}
    (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) k m i) : Prop where
  /-- The colour of a face. -/
  colour : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    (T (K.map f x)).colour = (T x).colour
  /-- The intervals of a face. -/
  grid : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    (T (K.map f x)).grid = (T x).grid.comap (Canon.TopologicalSimplex.map f.unop)
  /-- The fold of a face. -/
  profile : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) X s,
    (T (K.map f x)).profile (X, s) = (T x).profile (X, Canon.TopologicalSimplex.map f.unop s)
  /-- The time before the fold of a face. -/
  left : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    (T (K.map f x)).left s = (T x).left (Canon.TopologicalSimplex.map f.unop s)
  /-- The time after the fold of a face. -/
  right : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    (T (K.map f x)).right s = (T x).right (Canon.TopologicalSimplex.map f.unop s)
  /-- The framings of a face. -/
  framing : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    (T (K.map f x)).framing s = (T x).framing (Canon.TopologicalSimplex.map f.unop s)

section Sweep

variable {d : Local.Index (j + 2)} {K : SSet.{0}}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → StraightData (Canon.TopologicalSimplex L.unop.len)
    (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card i}
  (hT : IsNatural T)

/-- The deformation of natural straight data by their tilts. -/
def tiltSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := (T x).tilt.family (a := ⦋b⦌) w
  map_value _ x b _ α w := ((T x).tilt.family_comp_map (a := ⦋b⦌) w α).symm
  value_map _ _ f x _ w := (T x).family_tilt_comap _ (hT.colour f x) (hT.grid f x)
    (hT.profile f x) (hT.left f x) (hT.right f x) (hT.framing f x) w

/-- It starts at the families of the data. -/
theorem tiltSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (tiltSweep hT).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (T x).family (a := L.unop) (ContinuousMap.id _) :=
  (T x).family_tilt_zero (a := L.unop) _

/-- **Without critical points at the start there are none during the tilt.** -/
theorem tiltSweep_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    (hx : (T x).family (a := L.unop) (ContinuousMap.id _) ∈
      ((filtration (j + 1) 0).set d).obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)) :
    (tiltSweep hT).value x w ∈ ((filtration (j + 1) 0).set d).obj (op ⦋b⦌) :=
  ((T x).tilt.mem_filtration_zero_iff (a := ⦋b⦌) w).2 fun s _ hy ↦
    (T x).deriv_tilt_profile_pos (w s)
      (Or.inr (((T x).mem_filtration_zero_iff (a := L.unop) _).1 hx (w s).1)) hy

/-- **At the end there are no critical points.** -/
theorem tiltSweep_finish_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (tiltSweep hT).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) ∈
      ((filtration (j + 1) 0).set d).obj L :=
  ((T x).tilt.mem_filtration_zero_iff (a := L.unop) _).2 fun _ _ hy ↦
    (T x).deriv_tilt_profile_pos _ (Or.inl rfl) hy

end Sweep

end CobordismGeneral.Generation.StraightData
