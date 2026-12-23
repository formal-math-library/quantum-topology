/-
The equation of holomorphic maps near a given one, for functions.
-/
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Persistence.Equation

/-!
# The equation of maps near a given one

The tangent spaces along a map `u` are a summand of a trivial bundle.  Small functions `z` with
values in the summand give the maps near `u`, and these are holomorphic when `z` solves a
Cauchy-Riemann equation.  In the complement of the summand the equation is linear.

## Main definitions

* `BareCurves.IsTangentSummand`: the summand.
* `BareCurves.mapStructure`, `BareCurves.mapForm`: the terms of the equation.

## Main results

* `BareCurves.IsAddition.apply_familyTerm`: the part of the equation along the summand.
* `BareCurves.IsTangentSummand.proj_familyTerm`: the functions with values in the summand solve the
  equation in the complement.

The definitions are for lemmas only.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : ℕ}

/-- The tangent spaces of `X` along `u`, with the complex structures `I` and the real subspaces `R`
at the boundary, are a summand of the trivial bundle `ℂ ^ n` with the real subspaces `ℝ ^ n`. -/
structure IsTangentSummand [IsManifold 𝓘(ℝ, E) ∞ X] (u : S → X) (I : S → E →L[ℝ] E)
    (R : S → Set E) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E) : Prop where
  contMDiff : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)
  isSmoothAlong : ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)
  apply_apply : ∀ p e, b p (a p e) = e
  map_structure : ∀ p e, a p (I p e) = Complex.I • a p e
  map_smul : ∀ p z, b p (Complex.I • z) = I p (b p z)
  im_eq_zero : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ e ∈ R p, ∀ k, (a p e k).im = 0
  mem : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ z : Fin n → ℂ, (∀ k, (z k).im = 0) → b p z ∈ R p

variable {Q : Type}

/-- The complex structures of `ℂ ^ n` for the maps `F · (z ·)`. -/
def mapStructure (J' : Q → S → EndoField E X) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) (F : S → (Fin n → ℂ) → X) (q : Q) (x : S × (Fin n → ℂ)) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  pullbackStructure (a x.1) (b x.1) (fibreDeriv F x.1 x.2) (structureAt (J' q x.1) (F x.1 x.2))

/-- The derivative of the projection to the summand. -/
def projDeriv (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E) (p : S)
    (z : Fin n → ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (fun p => a p (b p z)) p

/-- The terms of order zero for the maps `F · (z ·)`, with the terms `τ` in the complement. -/
def mapForm (J' : Q → S → EndoField E X)
    (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E) (F : S → (Fin n → ℂ) → X)
    (τ : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) (q : Q)
    (x : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ)) : Fin n → ℂ :=
  pullbackForm (a x.1.1) (b x.1.1) (fibreDeriv F x.1.1 x.2)
    (structureAt (J' q x.1.1) (F x.1.1 x.2)) (j q x.1.1) (curveDeriv (fun p => F p x.2) x.1.1)
    (τ q x.1.1 - projDeriv a b x.1.1 x.2) x.1.2

variable [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {u : S → X} {I : S → E →L[ℝ] E} {R : S → Set E}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ : ℝ}
  {J' : Q → S → EndoField E X}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} {q : Q} {z : S → Fin n → ℂ} {p : S}
  (h : IsTangentSummand u I R a b)
include h

/-- The part of the equation along the summand is the equation of the maps. -/
theorem IsAddition.apply_familyTerm [FiniteDimensional ℝ E] (hF : IsAddition L u a b F ρ)
    (hz : z p ∈ ball 0 ρ) (hzp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fibreDeriv F p (z p)
      (familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v) =
      curveDeriv (E := E) (fun p => F p (z p)) p v + structureAt (J' q p) (F p (z p))
        (curveDeriv (fun p => F p (z p)) p (j q p v)) := by
  have h1 := curveDeriv_function ((hF.contMDiffAt hz).mdifferentiableAt (by simp)) hzp
  have h2 := hF.fibreDeriv_proj h.apply_apply (p := p) hz
  have h3 := hF.eq_zero p _ hz
  have h4 : fibreDeriv F p (z p)
      (familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v) =
      (fibreDeriv F p (z p) (mvfderiv (𝓡∂ 2) z p v) : E) + structureAt (J' q p) (F p (z p))
        (fibreDeriv F p (z p) (mvfderiv (𝓡∂ 2) z p (j q p v))) +
      (curveDeriv (fun q => F q (z p)) p v + structureAt (J' q p) (F p (z p))
        (curveDeriv (fun q => F q (z p)) p (j q p v))) := by
    refine (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
      (congrArg (_ + ·) ?_)) ?_)
    · exact apply_pullbackStructure (h.map_structure p) (h.map_smul p) h2 h3 _
    · exact apply_pullbackForm h2 h3 v
  rw [h4, h1, h1, map_add]
  abel

/-- The projection of the trivial bundle to the summand is smooth. -/
theorem IsTangentSummand.contMDiff_comp :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞ fun p => (a p).comp (b p) :=
  fun _ => contMDiffAt_clm fun _ => h.contMDiff _ (h.isSmoothAlong _ contMDiff_const) _

/-- The derivatives of functions with values in the summand. -/
theorem IsTangentSummand.projDeriv_apply (hz : ∀ᶠ p in 𝓝 p, a p (b p (z p)) = z p)
    (hzp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p) (v : EuclideanSpace ℝ (Fin 2)) :
    projDeriv a b p (z p) v = mvfderiv (𝓡∂ 2) z p v - a p (b p (mvfderiv (𝓡∂ 2) z p v)) := by
  have h1 := ((h.contMDiff_comp p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hasMFDerivAt_clm_apply h1 hzp.hasMFDerivAt).congr_of_eventuallyEq
    (hz.mono fun p hp => hp.symm)
  have h3 := hasMFDerivAt_clm_apply h1 (hasMFDerivAt_const (z p) p)
  have h4 : projDeriv a b p (z p) v = _ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    (Fin n → ℂ) => L v) h3.mfderiv
  have h5 : mvfderiv (𝓡∂ 2) z p v = _ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    (Fin n → ℂ) => L v) h2.mfderiv
  rw [h4, eq_sub_iff_add_eq]
  refine Eq.trans ?_ h5.symm
  refine (congrArg (· + _) (congrArg (· + _) (map_zero ((a p).comp (b p))))).trans ?_
  exact (congrArg (· + _) (zero_add _)).trans (add_comm _ _)

/-- Functions with values in the summand solve the equation in the complement. -/
theorem IsTangentSummand.proj_familyTerm (hz : ∀ᶠ p in 𝓝 p, a p (b p (z p)) = z p)
    (hzp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p) (hτ : τ q p = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    a p (b p (familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v)) =
      familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v := by
  have h1 := h.projDeriv_apply hz hzp
  set A := structureAt (J' q p) (F p (z p))
  set B : (Fin n → ℂ) →L[ℝ] E := fibreDeriv F p (z p)
  set d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := mvfderiv (𝓡∂ 2) z p
  have h2 : familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v =
      d v + pullbackStructure (a p) (b p) B A (d (j q p v)) + pullbackForm (a p) (b p) B A (j q p)
        (curveDeriv (fun q => F q (z p)) p) (τ q p - projDeriv a b p (z p)) v := rfl
  have h3 := sub_pullbackStructure (B := B) (A := A) (h.apply_apply p) (h.map_structure p)
    (h.map_smul p) (d (j q p v))
  have h4 := sub_pullbackForm (B := B) (A := A) (j := j q p) (τ := τ q p - projDeriv a b p (z p))
    (G := curveDeriv (fun q => F q (z p)) p) (h.apply_apply p) v
  have h5 (v) : (τ q p - projDeriv a b p (z p)) v = -(d v - a p (b p (d v))) := by
    rw [hτ, zero_sub]
    exact congrArg Neg.neg (h1 v)
  have h6 (v) : a p (b p (d v - a p (b p (d v)))) = 0 := by
    rw [map_sub, h.apply_apply, sub_self, map_zero]
  rw [h5, h5, map_add, map_add, smul_neg, map_neg, map_neg, map_neg, map_neg, h6, h.map_smul,
    h.map_structure, h6] at h4
  rw [h2, map_add, map_add, map_add, map_add]
  linear_combination (norm := module) -h3 - h4

end BareCurves
