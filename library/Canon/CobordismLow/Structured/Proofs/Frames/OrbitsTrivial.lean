import Canon.CobordismLow.Structured.Proofs.Frames.OrbitSection

/-!
# Orbits over a trivial principal space

Let `σ` be a section of a projection `π : P → B` and `φ : P → O(n)` equivariant with
`p = φ p • σ (π p)`.  Then the orbits of framed bordisms and points of `P` are the pairs of a framed
bordism and a simplex of `B`, by moving each point back to the section.

## Main definitions

* `CobordismLow.orbitAtSection σ`: pairing along a section.

## Main results

* `CobordismLow.isIso_orbitAtSection`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- Framed bordisms and simplices of the base, as orbits, along a section. -/
noncomputable def orbitAtSection (σ : C(B, P)) :
    Functor.uncurry.obj (PBordFrGamma n n) ⊗
      (Functor.const _).obj (ContinuousMap.yonedaPresheaf extSimplexTop B) ⟶ pointOrbits P where
  app d := (𝟙 _ ⊗ₘ extSing.map σ) ≫
    PairOrbit.pairing (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _
      (ContinuousMap.yonedaPresheaf extSimplexTop P) d
  naturality _ _ _ := rfl

variable {σ : C(B, P)} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ)) (π : C(P, B))
  (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p)
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
  (hp : ∀ p, φ p • σ (π p) = p) (hσφ : ∀ b, φ (σ b) = 1) (hσπ : ∀ b, π (σ b) = b)

include hφ hπ hp hσφ hσπ in
/-- **Pairing along a section is an isomorphism onto the orbits.** -/
theorem isIso_orbitAtSection : IsIso (orbitAtSection (n := n) σ) := by
  have : ∀ d, IsIso ((orbitAtSection (n := n) σ).app d) := fun d => by
    have : ∀ c, IsIso (((orbitAtSection (n := n) σ).app d).app c) := fun c => by
      let G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)
      let F := (Functor.uncurry.obj (PBordFrGamma n n)).obj d
      let S := ContinuousMap.yonedaPresheaf extSimplexTop P
      let back : ((pointOrbits (n := n) P).obj d).obj c →
          F.obj c × (ContinuousMap.yonedaPresheaf extSimplexTop B).obj c :=
        Quot.lift (fun z => (smulApp G F ((retractInv φ).app c z.2) z.1, (extSing.map π).app c z.2))
          fun z w ⟨g, hg⟩ => by
            subst hg
            refine Prod.ext ?_ (ContinuousMap.ext fun s => (hπ _ _).symm)
            show smulApp G F ((retractInv φ).app c z.2) z.1 =
              smulApp G F ((retractInv φ).app c (smulApp G S g z.2)) (smulApp G F g z.1)
            rw [← mulApp_smulApp, retractInv_smulApp φ hφ]
      refine (isIso_iff_bijective _).2
        ⟨Function.LeftInverse.injective (g := back) fun z => ?_, fun y => ⟨back y, ?_⟩⟩
      · refine Prod.ext (Eq.trans ?_ (oneApp_smulApp G F z.1)) (ContinuousMap.ext fun s => hσπ _)
        refine congrArg (fun g => smulApp G F g z.1) (ContinuousMap.ext fun s => ?_)
        show (φ (σ ((show C(ExtSimplex c.unop.len, B) from z.2) s)))⁻¹ = 1
        rw [hσφ, inv_one]
      · induction y using Quot.ind with
        | _ y =>
          refine Quot.sound ⟨(extSing.map φ).app c y.2, Prod.ext ?_ (ContinuousMap.ext fun s => ?_)⟩
          · refine ((oneApp_smulApp G F y.1).symm.trans ?_).trans
              (mulApp_smulApp G F ((extSing.map φ).app c y.2) ((retractInv φ).app c y.2) y.1)
            exact congrArg (fun g => smulApp G F g y.1)
              (ContinuousMap.ext fun s => (mul_inv_cancel _).symm)
          · exact (hp _).symm
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismLow
