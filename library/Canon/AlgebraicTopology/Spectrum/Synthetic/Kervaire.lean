import Canon.AlgebraicTopology.Spectrum.Synthetic.Basic

universe w u

open CategoryTheory MonoidalCategory

noncomputable section

namespace SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [Limits.HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- The deformation parameter `λ` on the bigraded spheres, `λ_{s,w} : S^{s,w-1} ⟶ S^{s,w}`: the
`(s-w)`-fold suspension of the comparison `σ : Σν(S^{w-1}) ⟶ ν(ΣS^{w-1})`, read through
`S^{s,w-1} ≅ Σ^{s-w} Σν(S^{w-1})` and `ν(ΣS^{w-1}) ≅ ν(S^w)`. It is `λ ∧ id` on `S^{s,w}`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (p. 5).
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
def lambdaBigradedSphere (s w : ℤ) :
    S.nu.bigradedSphere s (w - 1) ⟶ S.nu.bigradedSphere s w :=
  (shiftFunctorAdd' _ (1 : ℤ) (s - w) (s - (w - 1)) (by ring)).hom.app _ ≫
    (S.σ.app ((𝟙_ _)⟦w - 1⟧))⟦s - w⟧' ≫
      (S.nu.map ((shiftFunctorAdd' _ (w - 1) 1 w (by ring)).inv.app (𝟙_ _)))⟦s - w⟧'

/-- The synthetic deformation parameter `λ ∈ π_{0,-1} S^{0,0} = [S^{0,-1}, S^{0,0}]`, the element
of the bigraded homotopy of the `H`-synthetic sphere `S^{0,0} = ν(S⁰)` that plays the role of the
motivic `τ`: `λ = λ_{0,0}`, the comparison `σ` at `S^{-1}` on `S^{0,-1} = Σν(S^{-1})`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (p. 5).
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
def lambdaClass : S.nu.bigradedSphere 0 (-1) ⟶ S.nu.bigradedSphere 0 0 :=
  S.lambdaBigradedSphere 0 0

/-- Multiplication by `λ` on bigraded homotopy, `π_{s,w} X ⟶ π_{s,w-1} X`, `x ↦ λ·x = x ∘ λ_{s,w}`
(the stem is unchanged and the weight drops by one).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, §1, unnumbered prose (p. 5).
Catalogue: ht-not-synthetic-deformation-parameter-lambda. -/
def lambdaMul {s w : ℤ} {X : hoFunctor.obj S.carrier} (x : S.nu.bigradedSphere s w ⟶ X) :
    S.nu.bigradedSphere s (w - 1) ⟶ X :=
  S.lambdaBigradedSphere s w ≫ x

end SSet.SyntheticSpectra
