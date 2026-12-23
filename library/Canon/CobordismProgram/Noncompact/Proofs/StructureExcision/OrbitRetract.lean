import Canon.CobordismLow.Structured.Proofs.Frames.OrbitSection
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Orbits of a diagram over a space with an equivariant retraction onto one orbit

Let the simplices of the orthogonal group act on a diagram `F`, let `φ : P → O(n)` be equivariant
with `φ p₀ = 1` and let the identity of `P` be equivariantly homotopic to `p ↦ φ p • p₀`.  Then
pairing with the point is a weak equivalence from `F` to the orbits of `F` and `P`, at every index.

## Main definitions

* `CobordismProgram.orbitsAtPoint F p₀`: pairing with a point.

## Main results

* `CobordismProgram.isWeakEquivalence_orbitsAtPoint_app`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord CobordismLow

noncomputable section

namespace CobordismProgram

variable {n : ℕ} (F : Local.Diagram n) {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [∀ d, ModObj (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (F.obj d)]
  [∀ (d d' : Local.Index n) (f : d ⟶ d'),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (F.map f)]

/-- Pairing with a point, into the orbits. -/
def orbitsAtPoint (p₀ : P) :
    F ⟶ PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P) where
  app d := lift (𝟙 _) (SSet.const (pointVertex p₀)) ≫
    PairOrbit.pairing (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P) d
  naturality _ _ _ := rfl

variable {p₀ : P} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
  (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p)

include hφ in
/-- The retraction of the orbits onto the diagram. -/
def orbitsRetract :
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P) ⟶ F :=
  PairOrbit.desc
    (fun d ↦ lift (snd _ _ ≫ retractInv φ) (fst _ _) ≫
      ModObj.smul (M := (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))) (X := F.obj d))
    (fun d d' f ↦ by
      ext c ⟨x, u⟩
      exact ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _
        (F.map f)).1 inferInstance c _ x).symm)
    fun d c g x u ↦ by
      show smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _
          ((retractInv φ).app c (smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g u))
          (smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x) =
        smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ ((retractInv φ).app c u) x
      rw [← mulApp_smulApp, retractInv_smulApp φ hφ]

variable (L : C(unitInterval × P, P))
  (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, L (t, g • p) = g • L (t, p))

include hL in
/-- A homotopy of the space moves the orbits along the simplices of the interval. -/
def orbitsHomotopy (d : Local.Index n) :
    (PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P)).obj d ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop unitInterval ⟶
      (PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P)).obj d
      where
  app c := ↾fun z ↦ Quot.map
    (fun y : (F.obj d).obj c × (extComplex P).obj c ↦
      (y.1, (L.comp (ContinuousMap.prodMk
        (show C(extSimplexTop.obj c.unop, unitInterval) from z.2)
        (show C(extSimplexTop.obj c.unop, P) from y.2)) : (extComplex P).obj c)))
    (fun y _ ⟨g, hg⟩ ↦ ⟨g, by
      subst hg
      exact Prod.ext rfl (ContinuousMap.ext fun s ↦ hL _
        ((show C(extSimplexTop.obj c.unop, Matrix.orthogonalGroup (Fin n) ℝ) from g) s) _)⟩) z.1
  naturality c c' θ := by
    ext ⟨⟨x, u⟩, t⟩
    rfl

variable (h₁ : φ p₀ = 1) (hL₀ : ∀ p, L (0, p) = p) (hL₁ : ∀ p, L (1, p) = φ p • p₀)

include hφ h₁ hL hL₀ hL₁ in
/-- **Pairing with a point is a weak equivalence** onto the orbits of a space that retracts
equivariantly onto the orbit of the point. -/
theorem isWeakEquivalence_orbitsAtPoint_app (d : Local.Index n) :
    IsWeakEquivalence ((orbitsAtPoint F p₀).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ ((orbitsRetract F φ hφ).app d) ?_ ?_
  · refine congrArg HomotopyClass.mk ?_
    ext c x
    refine Eq.trans ?_ (oneApp_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ x)
    refine congrArg (fun g ↦ smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x)
      (ContinuousMap.ext fun s ↦ ?_)
    show (φ p₀)⁻¹ = 1
    rw [h₁, inv_one]
  · obtain ⟨σ, hσ₀, hσ₁⟩ := (extSing.exists_edge_iff_joined (1 : unitInterval) 0).2
      ⟨⟨⟨unitInterval.symm, unitInterval.continuous_symm⟩, unitInterval.symm_zero,
        unitInterval.symm_one⟩⟩
    have e : SSet.Edge (X := ContinuousMap.yonedaPresheaf extSimplexTop unitInterval)
        (ContinuousMap.const _ 1) (ContinuousMap.const _ 0) :=
      SSet.Edge.mk σ ((extSing_δ_one_edge σ).trans (congrArg (ContinuousMap.const _) hσ₀))
        ((extSing_δ_zero_edge σ).trans (congrArg (ContinuousMap.const _) hσ₁))
    have key := HomotopyClass.mk_comp_congr_left
      (mk_lift_const_eq_of_edge (X := (PairOrbit.diagram
        (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P)).obj d) e)
      (orbitsHomotopy F L hL d)
    refine (congrArg HomotopyClass.mk ?_).trans (key.trans (congrArg HomotopyClass.mk ?_))
    · ext c ⟨x, u⟩
      let b : C(ExtSimplex c.unop.len, P) := u
      refine Quot.sound ⟨(extSing.map φ).app c u, Prod.ext ?_ (ContinuousMap.ext fun s ↦ hL₁ (b s))⟩
      refine Eq.trans (oneApp_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ x).symm
        ((congrArg (fun g ↦ smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x) ?_).trans
        (mulApp_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _ _ x))
      exact ContinuousMap.ext fun s ↦ (mul_inv_cancel (φ (b s))).symm
    · ext c ⟨x, u⟩
      exact congrArg (fun v ↦ Quot.mk _ (x, v)) (ContinuousMap.ext fun s ↦ hL₀ _)

end CobordismProgram
