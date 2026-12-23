/-
Smooth families of almost complex structures on the sheets of a curve, and charts of their curves.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Linear.Curve

/-!
# Charts of curves with parameters

The almost complex structures may differ on the sheets of a curve.  If they have enough parameters,
the curves near a given one form one smooth family, up to reparametrisation.

## Main definitions

* `BareCurves.IsSheetFamily`: smooth families of structures that depend on the sheet.
* `BareCurves.sheetEquation`: the linearised equation, with a change of the parameter.
* `BareCurves.IsOntoFor`: the linearised equation is onto.
* `BareCurves.IsChart`: charts of the curves near a given one.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Sheets

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The almost complex structures `J' e p` of `X` depend smoothly on the parameter `e` near `e₀`,
and near the curve `u` only on the sheet of the point `p`. -/
def IsSheetFamily (J' : P → S → EndoField E X) (e₀ : P) (u : S → X) : Prop :=
  (∀ p, IsSmoothFamily (fun e => J' e p) e₀) ∧
    ∀ p, ∀ᶠ q in 𝓝 (e₀, p, u p), J' q.1 q.2.1 q.2.2 = J' q.1 p q.2.2

/-- The linearised equation of the curve `u` for a change `c` of the parameter `e` and a field `ξ`
along `u`. -/
def sheetEquation (J' : P → S → EndoField E X) (e : P) (u : S → X) (c : P) (ξ : S → E) (p : S)
    (b : EuclideanSpace ℝ (Fin 2)) : E :=
  linearisedEquation (J' e p) u ξ p b +
    fderiv ℝ (fun e' => structureAt (J' e' p) (u p) (curveDeriv u p (turn b))) e c

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The linearised equation of the curve `u` at the parameter `e` is onto. -/
def IsOntoFor (i : M → X) (J' : P → S → EndoField E X) (e : P) (u : S → X) : Prop :=
  ∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨u b.1, f b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
    (∀ p b, f p (turn b) = -structureAt (J' e p) (u p) (f p b)) →
      ∃ c, ∃ ξ ∈ bundleSections i u fun _ => .id ℝ E, ∀ p b, sheetEquation J' e u c ξ p b = f p b

end Sheets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A chart** of the solutions near the curve `u` with parameters near zero, up to
reparametrisation: the curve `v z` solves the equation with the parameter `y z`. -/
structure IsChart (i : M → X) (u : BareMap (range i)) (J' : P → u.carrier → EndoField E X) (r : ℝ)
    (y : V → P) (v : V → BareMap (range i))
    (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier) : Prop where
  pos : 0 < r
  apply_zero : y 0 = 0 ∧ BorderedRiemannSurface.IsBiholomorphism (θ 0) ∧
    (v 0).toFun ∘ θ 0 = u.toFun
  contDiffOn : ContDiffOn ℝ ∞ y (ball 0 r)
  contMDiffOn : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
    (fun x : V × u.carrier => (v x.1).toFun (θ x.1 x.2)) (ball 0 r ×ˢ univ)
  /-- The complex structures of the domains depend smoothly on `z`. -/
  exists_surface : ∃ j : V → u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
    ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : V × TangentBundle (𝓡∂ 2) u.carrier =>
        (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) u.carrier)) (ball 0 r ×ˢ univ) ∧
      ∀ z ∈ ball (0 : V) r, ∀ p b,
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ z) p (j z p b) = turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ z) p b)
  isSheetFamily : ∀ z ∈ ball (0 : V) r, IsSheetFamily J' (y z) ((v z).toFun ∘ θ z)
  isHolomorphic : ∀ z ∈ ball (0 : V) r, (v z).IsHolomorphic fun q => J' (y z) ((θ z).symm q)
  isOntoFor : ∀ z ∈ ball (0 : V) r,
    IsOntoFor i (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun
  /-- The solutions of the linearised equation, up to changes `β` of the complex structure of the
  domain, are the derivatives of the chart, up to tangent fields `η` of the domain. -/
  existsUnique_tangent : ∀ z ∈ ball (0 : V) r, ∀ (c : P),
    ∀ ξ ∈ bundleSections i (v z).toFun fun _ => .id ℝ E,
      ∀ β : (v z).carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) (v z).carrier =>
        (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) (v z).carrier)) →
      (∀ q b, sheetEquation (fun e q => J' e ((θ z).symm q)) (y z) (v z).toFun c ξ q b =
        curveDeriv (v z).toFun q (β q b)) →
      ∃! a : V, fderiv ℝ y z a = c ∧ ∃ η : (v z).carrier → EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) (v z).carrier)) ∧
        (∀ q ∈ (𝓡∂ 2).boundary (v z).carrier, η q 0 = 0) ∧
        ∀ p, let d : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) z
          ξ (θ z p) = d a + curveDeriv (v z).toFun (θ z p) (η (θ z p))
  /-- Each solution near a curve of the chart is in the chart once, with a parametrisation as near
  as one likes. -/
  exists_unique : ∃ D ∈ 𝓝ˢ (diagonal u.carrier), ∀ D' ∈ 𝓝ˢ (diagonal u.carrier),
    ∀ z₀ ∈ ball (0 : V) r, ∀ O ∈ 𝓝 z₀, ∀ A, ∀ᶠ q in 𝓝 (y z₀) ×ˢ (v z₀).exactApproach A,
      ∀ θ' : (v z₀).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, ⇑θ' = q.2.2 →
        q.2.1.IsHolomorphic (fun x => J' q.1 ((θ z₀).symm (θ'.symm x))) →
          let R (D : Set (u.carrier × u.carrier)) (z : V) : Prop := y z = q.1 ∧
            ∃ e : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier,
              BorderedRiemannSurface.IsBiholomorphism e ∧ q.2.1.toFun ∘ e = (v z).toFun ∧
                ∀ p, (p, (θ z₀).symm (θ'.symm (e (θ z p)))) ∈ D
          ∃ z ∈ O, R D' z ∧ ∀ z' ∈ ball (0 : V) r, R D z' → z' = z
  /-- Isomorphic curves of the chart have the same parametrisation. -/
  comp_eq : ∃ D ∈ 𝓝ˢ (diagonal u.carrier), ∀ z ∈ ball (0 : V) r, ∀ z' ∈ ball (0 : V) r,
    ∀ e : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z').carrier,
      BorderedRiemannSurface.IsBiholomorphism e → (v z').toFun ∘ e = (v z).toFun →
        (∀ p, (p, (θ z').symm (e (θ z p))) ∈ D) → e ∘ θ z = θ z'

end BareCurves
