import Canon.Algebra.Lie.Bialgebra.Quantization

/-!
# Quasitriangular QUE algebras

The structure maps of a `QUEAlgebra` are given by the sequences of their coefficients. An element
`R` of the completed tensor square is then the sequence of its coefficients in `U(g) ⊗ U(g)`, and
this file says when it makes the QUE algebra quasitriangular.

* `QUEAlgebra.IsQuasitriangular`: `R` is a universal R-matrix of the Hopf algebra and is `1`
  modulo `h`.
-/

noncomputable section

universe u v

open scoped TensorProduct

open TensorProduct (lid rid tensorTensorTensorComm)

namespace FormalLinearMap

variable {k : Type u} [CommRing k] {W : Type v} [AddCommMonoid W] [Module k W]

/-- The multiplication of the completed tensor product of `V⟦h⟧` and `W⟦h⟧`, from multiplications
`μ` and `ν` of the factors: `(a ⊗ b) (c ⊗ d) = a c ⊗ b d`. -/
def seriesPairMul {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W]
    [Module k W] (μ : ℕ → V ⊗[k] V →ₗ[k] V) (ν : ℕ → W ⊗[k] W →ₗ[k] W) :
    ℕ → (V ⊗[k] W) ⊗[k] (V ⊗[k] W) →ₗ[k] V ⊗[k] W :=
  seriesComp (seriesTensor μ ν) (seriesConst (tensorTensorTensorComm k V W V W).toLinearMap)

/-- The product of two elements `x` and `y` for the multiplication `μ`, all given by coefficients,
an element being a sequence of maps from `k`. -/
def seriesProd {V : Type*} [AddCommMonoid V] [Module k V] (μ : ℕ → V ⊗[k] V →ₗ[k] V)
    (x y : ℕ → k →ₗ[k] V) : ℕ → k →ₗ[k] V :=
  seriesComp μ (seriesComp (seriesTensor x y) (seriesConst (lid k k).symm.toLinearMap))

end FormalLinearMap

open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul seriesProd)

/-- The pair `(A, R)` is a quasitriangular QUE algebra. `A` is one, and in particular a Hopf
algebra, by its type. The element `R = ∑ R n hⁿ` of its completed tensor square is a universal
R-matrix: it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for every `x`, `(Δ ⊗ id) R = R₁₃ R₂₃` and
`(id ⊗ Δ) R = R₁₃ R₁₂`. Moreover `R ≡ 1` modulo `h`.

See more: standard; egno-tensor-categories p.215
Convention: the ground ring is any commutative ring, the page's being the complex numbers; `A` and `R` are given by their coefficients in `h`, so that `R ≡ 1` modulo `h` says that the term of index `0` is `1`. The two hexagons are read in the two bracketings of the triple tensor product. -/
structure QUEAlgebra.IsQuasitriangular {k : Type u} [CommRing k] {g : Type v} [LieRing g]
    [LieAlgebra k g] (A : QUEAlgebra k g)
    (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) : Prop where
  /-- `R` is invertible. -/
  exists_inverse : ∃ R' : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
    let r : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R n)
    let r' : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R' n)
    let one₂ := seriesComp (seriesTensor A.unit A.unit) (seriesConst (lid k k).symm.toLinearMap)
    seriesProd (seriesPairMul A.mul A.mul) r r' = one₂ ∧
      seriesProd (seriesPairMul A.mul A.mul) r' r = one₂
  /-- `R Δ(x) = Δᵒᵖ(x) R`. -/
  mul_comul :
    let r : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R n)
    let comulOp := seriesComp (seriesConst (TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g)).toLinearMap) A.comul
    seriesComp (seriesPairMul A.mul A.mul) (seriesComp (seriesTensor r A.comul)
        (seriesConst (lid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap)) =
      seriesComp (seriesPairMul A.mul A.mul) (seriesComp (seriesTensor comulOp r)
        (seriesConst (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap))
  /-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
  comul_fst :
    let r : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R n)
    let idₛ : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] _ := seriesConst LinearMap.id
    let inl := seriesComp (seriesTensor idₛ A.unit) (seriesConst (rid k _).symm.toLinearMap)
    let inr := seriesComp (seriesTensor A.unit idₛ) (seriesConst (lid k _).symm.toLinearMap)
    seriesComp (seriesTensor A.comul idₛ) r =
      seriesProd (seriesPairMul (seriesPairMul A.mul A.mul) A.mul)
        (seriesComp (seriesTensor inl idₛ) r) (seriesComp (seriesTensor inr idₛ) r)
  /-- `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
  comul_snd :
    let r : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R n)
    let idₛ : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] _ := seriesConst LinearMap.id
    let inl := seriesComp (seriesTensor idₛ A.unit) (seriesConst (rid k _).symm.toLinearMap)
    let inr := seriesComp (seriesTensor A.unit idₛ) (seriesConst (lid k _).symm.toLinearMap)
    seriesComp (seriesTensor idₛ A.comul) r =
      seriesProd (seriesPairMul A.mul (seriesPairMul A.mul A.mul))
        (seriesComp (seriesTensor idₛ inr) r) (seriesComp (seriesTensor idₛ inl) r)
  /-- `R ≡ 1` modulo `h`. -/
  apply_zero : R 0 = 1

end
