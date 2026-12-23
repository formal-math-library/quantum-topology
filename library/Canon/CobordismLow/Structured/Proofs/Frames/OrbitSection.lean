import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.CobordismLow.PairingHomotopy

/-!
# Orbits over a space with an equivariant retraction onto one orbit

Let `φ` be an equivariant map from a space `P` of points to the orthogonal group with `φ p₀ = 1`
and suppose that the identity of `P` is equivariantly homotopic to `p ↦ φ p • p₀`.  Then pairing
framed bordisms with the point `p₀` is a weak equivalence from the framed bordisms to the orbits
of framed bordisms and points, at every index.

## Main definitions

* `CobordismLow.orbitAtPoint p₀`: pairing with a point, into the orbits.

## Main results

* `CobordismLow.isWeakEquivalence_orbitAtPoint_app`: it is a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ}

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The vertex of the singular simplices given by a point. -/
def pointVertex (p₀ : P) : (ContinuousMap.yonedaPresheaf extSimplexTop P) _⦋0⦌ :=
  ContinuousMap.const _ p₀

/-- Pairing a framed bordism with a point, into the orbits. -/
noncomputable def orbitAtPoint (p₀ : P) :
    Functor.uncurry.obj (PBordFrGamma n n) ⟶ pointOrbits P where
  app d := lift (𝟙 _) (SSet.const (pointVertex p₀)) ≫
    PairOrbit.pairing (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _
      (ContinuousMap.yonedaPresheaf extSimplexTop P) d
  naturality _ _ _ := rfl

variable {p₀ : P} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))

/-- The simplices of the inverses of the matrices of a retraction. -/
def retractInv : ContinuousMap.yonedaPresheaf extSimplexTop P ⟶
    (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  extSing.map ⟨fun p ↦ (φ p)⁻¹, φ.continuous.inv⟩

variable (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p)

include hφ in
/-- The inverse matrices of a moved simplex are those of the simplex times the inverse. -/
theorem retractInv_smulApp {c : SimplexCategoryᵒᵖ}
    (g : (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    mulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
        ((retractInv φ).app c (smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g u)) g =
      (retractInv φ).app c u :=
  ContinuousMap.ext fun s ↦ by
    let a : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) := g
    let b : C(ExtSimplex c.unop.len, P) := u
    show (φ (a s • b s))⁻¹ * a s = (φ (b s))⁻¹
    rw [hφ, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

include hφ in
/-- The retraction of the orbits onto the framed bordisms. -/
noncomputable def orbitRetract :
    pointOrbits P ⟶ Functor.uncurry.obj (PBordFrGamma n n) :=
  PairOrbit.desc
    (fun d ↦ lift (snd _ _ ≫ retractInv φ) (fst _ _) ≫
      ModObj.smul (M := (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)))
        (X := (Functor.uncurry.obj (PBordFrGamma n n)).obj d))
    (fun d d' f ↦ by
      ext c ⟨x, u⟩
      exact ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _
        ((Functor.uncurry.obj (PBordFrGamma n n)).map f)).1
        inferInstance c _ x).symm)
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
noncomputable def orbitHomotopy (d : Local.Index n) :
    (pointOrbits (n := n) P).obj d ⊗ ContinuousMap.yonedaPresheaf extSimplexTop unitInterval ⟶
      (pointOrbits P).obj d where
  app c := ↾fun z ↦ Quot.map
    (fun y : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj c ×
        (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c ↦
      (y.1, (L.comp (ContinuousMap.prodMk
        (show C(extSimplexTop.obj c.unop, unitInterval) from z.2)
        (show C(extSimplexTop.obj c.unop, P) from y.2)) :
          (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c)))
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
theorem isWeakEquivalence_orbitAtPoint_app (d : Local.Index n) :
    IsWeakEquivalence ((orbitAtPoint (n := n) p₀).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ ((orbitRetract φ hφ).app d) ?_ ?_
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
      (mk_lift_const_eq_of_edge (X := (pointOrbits (n := n) P).obj d) e) (orbitHomotopy L hL d)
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

end CobordismLow
