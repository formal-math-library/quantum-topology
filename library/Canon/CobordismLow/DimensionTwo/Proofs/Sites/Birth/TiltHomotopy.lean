import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Moving

/-!
# Tilting away the critical points of straight families

The tilt of a straight fold, with frames and labels constant on each member and aligned with every
fold, gives moving star folds with the parameter of the tilt as a further parameter.  They start
at the given data and are natural in the parameters, so on the simplices of a simplicial set they
give a deformation.  At the end there are no critical points, and members without critical points
have none on the way.

## Main definitions

* `CobordismLow.Sites.IsStraightFold.tiltData`: the tilted data.

## Main results

* `CobordismLow.Sites.IsStraightFold.tiltData_zero`: they start at the given data.
* `CobordismLow.Sites.IsStraightFold.tiltData_comap`: they agree on faces.
* `CobordismLow.Sites.IsStraightFold.tiltData_mem_noCriticalSub`: where the tilt is complete or
  the slope was positive there are no critical points.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P P' R : Type} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace R]
  {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ}

/-- With a positive slope between the two times a family of straight data has no critical
point. -/
theorem BirthData.hasCriticalPointsIn_false [T2Space P] {a : SimplexCategory}
    (X : BirthData P k m ε) {p q : C(P, ℝ)} (h : IsStraightFold X.grid X.profile p q)
    (g : C(Canon.TopologicalSimplex a.len, P))
    (hpos : ∀ s, ∀ x ∈ Icc (p (g s)) (q (g s)), 0 < deriv (fun x ↦ X.profile (x, g s)) x) :
    HasCriticalPointsIn (fun _ ↦ False) (X.family g) := by
  rw [← show (X.comap g).family (ContinuousMap.id _) = X.family g from X.family_comap g _]
  refine (X.comap g).model.hasCriticalPointsIn (X.comap g).continuousOn_tag
    (ContinuousMap.id _) (fun _ _ _ _ _ _ h ↦ h)
    (fun x hx ↦ (X.aligned (x.1, g x.2) hx).1) fun _ s x hx hd J _ ↦ ?_
  exact absurd hd (hpos s x (Ioo_subset_Icc_self (h.mem_Ioo_of_mem_span hx))).ne'

namespace IsStraightFold

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q)
  (A : PairData R ε) (hε : ε = 1 ∨ ε = -1) (o : Fin m) (b : C(P, R))

/-- The tilted data, with the amount of the tilt as a parameter. -/
abbrev tiltData : BirthData (P × I) k m ε :=
  BirthData.ofPair A hε h.isStraightFold_tilt o (b.comp ⟨Prod.fst, continuous_fst⟩)

/-- **The tilt starts at the data.** -/
theorem tiltData_zero :
    (BirthData.ofPair A hε h o b).Agrees
      ((h.tiltData A hε o b).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) :=
  ⟨rfl, rfl, fun x s ↦ h.tilt_zero x s, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **The tilt is natural in the parameters.** -/
theorem tiltData_comap {D' : MovingGrid P' k} {μ' : ℝ × P' → ℝ} {p' q' : C(P', ℝ)}
    (h' : IsStraightFold D' μ' p' q') (b' : C(P', R)) (φ : C(P', P)) (hD : D' = D.comap φ)
    (hμ : ∀ x s, μ' (x, s) = μ (x, φ s)) (hp : ∀ s, p' s = p (φ s)) (hq : ∀ s, q' s = q (φ s))
    (hb : ∀ s, b' s = b (φ s)) :
    (h'.tiltData A hε o b').Agrees
      ((h.tiltData A hε o b).comap (φ.prodMap (ContinuousMap.id I))) where
  colour := rfl
  grid := by subst hD; rfl
  profile x s := (h.tilt_comap h' φ hμ hp hq x s).symm
  coords _ s _ :=
    ⟨(congrArg A.frame (hb s.1)).symm, (congrArg A.label (hb s.1)).symm⟩

/-- **At the end there are no critical points, and none appear where there are none.** -/
theorem tiltData_mem_noCriticalSub [T2Space P] {d : Local.Index 2}
    {D : MovingGrid P fun i ↦ (d.2.unop i).len} (h : IsStraightFold D μ p q)
    (o : Fin (Bridge.toCanonGamma.obj d.1).card) {n : ℕ}
    (w : C(Canon.TopologicalSimplex n, P × I))
    (hpos : ∀ s, (w s).2 = 1 ∨
      ∀ x ∈ Icc (p (w s).1) (q (w s).1), 0 < deriv (fun x ↦ μ (x, (w s).1)) x) :
    (h.tiltData A hε o b).family (a := ⦋n⦌) w ∈
      (CobordismLow.DimensionTwo.Generation.noCriticalSub.set d).obj (op ⦋n⦌) :=
  (h.tiltData A hε o b).hasCriticalPointsIn_false h.isStraightFold_tilt (a := ⦋n⦌) w fun s x hx ↦ by
    show 0 < deriv (fun x ↦ h.tilt (x, w s)) x
    rcases hpos s with e | hs
    · rw [show w s = ((w s).1, (1 : I)) from Prod.ext rfl e]
      exact h.deriv_tilt_pos hx
    · rw [h.deriv_tilt]
      exact add_pos_of_pos_of_nonneg (hs x hx)
        (mul_nonneg (w s).2.2.1 (h.tiltBound_pos (w s).1).le)

end IsStraightFold

end CobordismLow.Sites
