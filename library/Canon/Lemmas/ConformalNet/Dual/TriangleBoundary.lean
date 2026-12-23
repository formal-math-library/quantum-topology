/-
The triangle identities on the coevaluation, for the unit of the boundary algebra.
-/
import Canon.Lemmas.ConformalNet.Dual.BoundaryRep
import Canon.Lemmas.ConformalNet.Dual.TriangleSecondIdentity

/-!
# The triangle identities on the coevaluation

The representation of the boundary algebra on the standard space of the inner arc takes the
boundary of the coevaluation to the left and that of the evaluation, reflected, to the right
action of the arc. The modular conjugation exchanges the two, so this unit is its own mirror and
in both adjunctions the triangle identity on the coevaluation follows from that on the evaluation.

## Main results

* `ConformalNet.Net.IsEvaluation.boundaryRep_left`, `boundaryRep_right`: the values of the
  representation.
* `ConformalNet.Net.IsEvaluation.triangles_of_boundaryRep`: the two triangle identities.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  (hA : A.IsConformal) {C : CircleRep A} {S₁ : StandardForm (A.alg innerArc).alg}

section Values

variable {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))
  (hW'' : ∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
    C.act innerArc separated_innerArc_outerArc.left_length
      (A.map innerArcReflect x) (W v))
  {M : VonNeumannAlgebra a.fusion.toBimodule.space}
  (π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space))

/-- The boundary of the coevaluation goes to the left action of the inner arc. -/
theorem boundaryRep_left (Φl : (s.alg standard.leftPart).Elements → M.toStarSubalgebra)
    (hΦl : ∀ x, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x) (Φl x).1)
    (hl : ∀ u, ∃ x, π (Φl x) = S₁.rep u ∧
      (Φl x).1 = a.fusion.toBimodule.left (leftFactor _ u))
    (x : (s.alg standard.leftPart).Elements) :
    π (Φl x) = S₁.rep (A.map toInnerArc (hs.fold standard.leftPart x)) := by
  refine (hl (A.map toInnerArc (hs.fold standard.leftPart x))).elim fun x' h => ?_
  have e : (Φl x).1 = (Φl x').1 :=
    (eq_left_of_actsOnFirst hr hs hA a W hW hW' x (hΦl x)).trans h.2.symm
  exact (congrArg π (Subtype.ext e)).trans h.1

include hW'' in
/-- The boundary of the evaluation goes to the right action of the reflected inner arc. -/
theorem boundaryRep_right (Φr : (r.alg standard.rightPart).Elements → M.toStarSubalgebra)
    (hΦr : ∀ y, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y) (Φr y).1)
    (hr' : ∀ u, ∃ y, π (Φr y) = (S₁.right u).unop ∧
      (Φr y).1 = (a.fusion.toBimodule.right (leftFactor _ u)).unop)
    (y : (r.alg standard.rightPart).Elements) :
    π (Φr y) = (S₁.right (A.map reflectToInnerArc (hr.fold standard.rightPart y))).unop := by
  refine (hr' (A.map reflectToInnerArc (hr.fold standard.rightPart y))).elim fun y' h => ?_
  have e : (Φr y).1 = (Φr y').1 :=
    (eq_right_of_actsOnSecond hr hs hA a W hW hW' hW'' y (hΦr y)).trans h.2.symm
  exact (congrArg π (Subtype.ext e)).trans h.1

end Values

variable {ρ : TensorProduct T trivial T} {ρ' : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ ρ' r s F) (hu : UnitsStandard ρ ρ')

/-- **The triangle identities on the coevaluation.** With the unit of the boundary representation,
each follows from the identity on the evaluation in the same adjunction. -/
theorem triangles_of_boundaryRep (hC : C.IsVacuum) (hT : T.IsConformal) (hF : F.IsDefect)
    {φ : BicolouredNet.Fusion r s F}
    (hφl : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hφr : ∀ y, tp.iso standard (φ.right standard y) =
      rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    {G : BicolouredNet trivial trivial} (hG : G.IsDefect) {ψ : BicolouredNet.Fusion s r G}
    {M : VonNeumannAlgCat.{0}}
    {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}
    (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
    (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
    (π : M.Elements →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space)) (hπ : IsNormalMap fun m => π m)
    (hπl : ∀ x, π (θ' standard (ψ.left standard x)) =
      S₁.rep (A.map toInnerArc (hs.fold standard.leftPart x)))
    (hπr : ∀ y, π (θ' standard (ψ.right standard y)) =
      (S₁.right (A.map reflectToInnerArc (hr.fold standard.rightPart y))).unop)
    {j₀ : S₁.space ≃ₗᵢ⋆[ℂ] S₁.space} (hj₀ : ∀ v, j₀ (j₀ v) = v)
    {k : S₁.space ≃ₗᵢ⋆[ℂ] S₁.space} (hk : ∀ v, k (k v) = v)
    {k' : C.space ≃ₗᵢ⋆[ℂ] C.space} (hk' : ∀ v, k' (k' v) = v) :
    let η := (BicolouredNet.constantSector θ' hθ' π hnat hπ).turned (j := j₀) hj₀
    let ε := counitSector hr hs tp hA C hu
    (BicolouredNet.SatisfiesTriangle φ ψ η ε → BicolouredNet.SatisfiesTriangle' φ ψ η ε) ∧
      (BicolouredNet.SatisfiesTriangle' ψ φ (ε.turned (j := k') hk') (η.turned (j := k) hk) →
        BicolouredNet.SatisfiesTriangle ψ φ (ε.turned (j := k') hk') (η.turned (j := k) hk)) := by
  refine triangles_of_mirror hr hs tp hA C hu hC hT hF hφl hφr hG hθ' hnat π hπ S₁.J_J
    (fun g hg x y h => ?_) (fun g hg x y h => ?_) hj₀ hk hk'
  · rw [hπl, hπr, S₁.transpose_right, h]
    refine congrArg S₁.rep (A.map_map_eq reflectToInnerArc g toInnerArc (fun t => ?_) _)
    show (0 : ℝ) - (g t : ℝ) = t
    rw [hg, zero_sub, neg_neg]
  · rw [hπl, hπr, S₁.transpose_rep, h]
    refine congrArg (fun u => (S₁.right u).unop)
      (A.map_map_eq toInnerArc g reflectToInnerArc (fun t => ?_) _)
    show (g t : ℝ) = 0 - (t : ℝ)
    rw [hg, zero_sub]

end Net.IsEvaluation

end ConformalNet
