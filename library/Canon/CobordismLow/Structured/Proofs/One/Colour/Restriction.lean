import Canon.CobordismLow.Structured.Proofs.One.Colour.Singular
import Canon.CobordismLow.Structured.Proofs.One.ColourPairing
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Restriction of extended simplices of colours to singular colours

Restriction to the standard simplices carries the simplices on extended simplices of a space with
an action of the orthogonal group of the line to its singular colours, equivariantly. For a
principal bundle both have the singular simplices of the base as orbits, so on orbits restriction
is a weak equivalence.

## Main definitions

* `CobordismLow.DimensionOne.restrictColour P`: the restriction.
* `CobordismLow.DimensionOne.singColourProj h`: the projection of the orbits to the base.

## Main results

* `CobordismLow.DimensionOne.isWeakEquivalence_orbitMap_restrictColour`: the map of orbits.
* `CobordismLow.DimensionOne.kanComplex_orbitSSet_singColour`: the orbits form a Kan complex.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

namespace CobordismLow.DimensionOne

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

attribute [local instance] singColourModObj

/-- Restriction of simplices on extended simplices to singular colours. -/
noncomputable def restrictColour :
    ContinuousMap.yonedaPresheaf extSimplexTop P ⟶ singColourSSet P where
  app c := ↾(fun u ↦ stdRestrict u : C(ExtSimplex c.unop.len, P) → SingColour P c.unop)
  naturality c d θ := by
    ext u
    exact ContinuousMap.ext fun s ↦
      congrArg (show C(ExtSimplex c.unop.len, P) from u) (stdToExt_map θ.unop s).symm

/-- The restriction is restriction to topological simplices. -/
theorem restrictColour_app {c : SimplexCategoryᵒᵖ} (u : C(ExtSimplex c.unop.len, P)) :
    (restrictColour P).app c u = stdRestrict u :=
  rfl

/-- Restriction commutes with the actions. -/
instance isModHom_restrictColour :
    IsModHom
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (restrictColour P) :=
  (isModHom_iff_smulApp
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (ContinuousMap.yonedaPresheaf extSimplexTop P) (singColourSSet P) _).2 fun _ g u ↦
    ContinuousMap.ext fun s ↦
      congrArg (· • (show C(ExtSimplex _, P) from u) (stdToExt s)) (apply_eq_signOf g (stdToExt s))

variable {P} {X : Type} [TopologicalSpace X] {π : P → X}

/-- The simplices of the group act freely on the singular colours of a principal bundle. -/
theorem smulApp_singColour_injective
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) (c : SimplexCategoryᵒᵖ)
    (u : (singColourSSet P).obj c) :
    Function.Injective fun
        g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).obj c ↦
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (singColourSSet P) g u := by
  intro g g' e
  let p : SingColour P c.unop := u
  let x := p (Classical.arbitrary _)
  have e' : signOf g • x = signOf g' • x :=
    congrArg (fun q : SingColour P c.unop ↦ q (Classical.arbitrary _)) e
  have hx : ((signOf g')⁻¹ * signOf g) • x = x := by rw [mul_smul, e', inv_smul_smul]
  refine ContinuousMap.ext fun s ↦ (apply_eq_signOf g s).trans (Eq.trans ?_
    (apply_eq_signOf g' s).symm)
  exact (inv_mul_eq_one.1 (h.eq_one_of_smul_eq hx)).symm

/-- The projection of the orbits of the singular colours to the simplices of the base. -/
noncomputable def singColourProj (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (singColourSSet P) ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app c := ↾Quot.lift
    (fun u : SingColour P c.unop ↦ ((TopCat.of X).toSSetObjEquiv c).symm
      ((⟨π, h.continuous⟩ : C(P, X)).comp (show C(Canon.TopologicalSimplex c.unop.len, P) from u)))
    (by
      rintro u _ ⟨g, rfl⟩
      exact congrArg _ (ContinuousMap.ext fun s ↦ (h.map_smul _ _).symm))
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ u =>
      let v : C(Canon.TopologicalSimplex c.unop.len, X) :=
        (⟨π, h.continuous⟩ : C(P, X)).comp (show C(Canon.TopologicalSimplex c.unop.len, P) from u)
      refine ((TopCat.of X).toSSetObjEquiv d).injective
        ((Equiv.apply_symm_apply _ _).trans (ContinuousMap.ext fun s ↦ ?_))
      refine Eq.symm ((toSSet_map_apply (TopCat.of X) θ
        (((TopCat.of X).toSSetObjEquiv c).symm v) s).trans ?_)
      exact (congrArg (fun f : C(Canon.TopologicalSimplex c.unop.len, X) ↦ f _)
        (Equiv.apply_symm_apply ((TopCat.of X).toSSetObjEquiv c) v)).trans rfl

/-- The projections commute with restriction. -/
theorem orbitMap_restrictColour_singColourProj
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    orbitMap (G := (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)))
        (restrictColour P) ≫ singColourProj h =
      singOrbitMap h ≫ extSing.toSing X := by
  ext c x
  induction x using Quot.ind with
  | _ u => rfl

/-- The orbits of the singular colours of a principal bundle are the singular simplices of its
base. -/
theorem isIso_singColourProj (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    IsIso (singColourProj h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun c ↦ (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun τ ↦ ?_⟩
  · induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        let a : C(Canon.TopologicalSimplex c.unop.len, P) := u
        let b : C(Canon.TopologicalSimplex c.unop.len, P) := v
        have e' : ∀ z, π (a z) = π (b z) := fun z ↦
          congrArg (fun f : C(Canon.TopologicalSimplex c.unop.len, X) ↦ f z)
            (((TopCat.of X).toSSetObjEquiv c).symm.injective e)
        obtain ⟨g, hg⟩ := exists_continuous_smul_eq h a b e'
        have := discreteTopology_orthogonalGroup_one
        refine Quot.sound ⟨ContinuousMap.const _ (g (Classical.arbitrary _)), ?_⟩
        exact ContinuousMap.ext fun z ↦ (congrArg (· • a z)
          (PreconnectedSpace.constant inferInstance g.continuous)).trans (hg z)
  · obtain ⟨σ, rfl⟩ := extSing.toSing_app_surjective X c τ
    have := isIso_singOrbitMap h
    obtain ⟨x, rfl⟩ :=
      ((isIso_iff_bijective ((singOrbitMap h).app c)).1 inferInstance).2 σ
    exact ⟨(orbitMap
      (G := (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)))
      (restrictColour P)).app c x, ConcreteCategory.congr_hom
      (NatTrans.congr_app (orbitMap_restrictColour_singColourProj h) c) x⟩

/-- The orbits of the singular colours of a principal bundle form a Kan complex. -/
theorem kanComplex_orbitSSet_singColour
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    SSet.KanComplex (orbitSSet
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (singColourSSet P)) := by
  have := isIso_singColourProj h
  exact HomotopicalAlgebra.isFibrant_of_fibration (singColourProj h)

/-- On orbits, restriction to singular colours is a weak equivalence. -/
theorem isWeakEquivalence_orbitMap_restrictColour
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    IsWeakEquivalence (orbitMap
      (G := (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)))
      (restrictColour P)) := by
  have := isIso_singOrbitMap h
  have := isIso_singColourProj h
  refine (isWeakEquivalence_of_isIso (singColourProj h)).of_comp_right ?_
  rw [orbitMap_restrictColour_singColourProj h]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_toSing X)

end CobordismLow.DimensionOne
