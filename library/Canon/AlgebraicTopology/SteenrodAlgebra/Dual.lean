import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker
import Canon.AlgebraicTopology.SteenrodAlgebra.PowerOperation
import Canon.AlgebraicTopology.CohomologyOperation.Basic

universe u v w

open CategoryTheory MonoidalCategory DirectSum TensorProduct

noncomputable section

namespace SteenrodAlgebra

variable {A M N : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (M i)]
  [∀ i, AddCommGroup (N i)]

/-- See more: Schwede, Symmetric spectra, p. 323, unnumbered (equation 10.15).
Catalogue: ht-con-steenrod-algebra-acts-on-a-tensor-product-of-modules-via-com. -/
def tensorAction (Δ : ∀ k, A k →ₗ[ℤ] ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = k}, A ij.1.1 ⊗[ℤ] A ij.1.2)
    (actM : ∀ i m, A i →ₗ[ℤ] M m →ₗ[ℤ] M (i + m)) (actN : ∀ i n, A i →ₗ[ℤ] N n →ₗ[ℤ] N (i + n))
    (k m n : ℤ) : A k →ₗ[ℤ] M m ⊗[ℤ] N n →ₗ[ℤ] ⨁ j : ℤ × ℤ, M j.1 ⊗[ℤ] N j.2 :=
  toModule ℤ _ _ (fun ij => TensorProduct.lift
    (((mapBilinear (RingHom.id ℤ) (M m) (N n) (M (ij.1.1 + m)) (N (ij.1.2 + n))).compl₁₂
      (actM ij.1.1 m) (actN ij.1.2 n)).compr₂
      (LinearMap.llcomp ℤ _ _ _ ((((ij.1.2 * m).negOnePow : ℤˣ) : ℤ) •
        lof ℤ (ℤ × ℤ) (fun j => M j.1 ⊗[ℤ] N j.2) (ij.1.1 + m, ij.1.2 + n))))) ∘ₗ Δ k

/-- The Milnor basis element `Sq^{(r₁, …, rₙ)}` of `A₂ = (A_*)^∨ = ⊕ₙ Hom((A_*)ₙ, F₂)` (the type
of `DualTwo.GradedDual`), dual to `ξ₁^{r₁} ⋯ ξₙ^{rₙ}` in the monomial basis of
`A_* = F₂[ξ₁, ξ₂, …]` (`R i = r_{i+1}`; the variable `i` is `ξ_{i+1}`): the coefficient of `ξ^R`
on `(A_*)_{|R|}`, in degree `|R| = Σ r_k (2ᵏ − 1)`.
See more: Schwede, Symmetric spectra, p. 327–328, prose (unnumbered).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 45, prose.
Catalogue: ht-def-milnor-basis-of-the-steenrod-algebra. -/
def milnorBasis (R : ℕ →₀ ℕ) : ⨁ n : ℕ, Module.Dual (ZMod 2) (DualTwo.homogeneous n) :=
  DirectSum.of _ (Finsupp.weight DualTwo.degree R)
    ((MvPolynomial.lcoeff (ZMod 2) R).comp (DualTwo.homogeneous _).subtype)

end SteenrodAlgebra

/-- The Steenrod algebra `A(A)` with coefficients in the abelian group `A`. Its part of degree `n`
consists of the stable cohomology operations of degree `n`: `A(A)ⁿ = StOp(A, A, n)`.
See more: Schwede, Symmetric spectra, Remark 10.28 (first part).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
abbrev GeneralizedSteenrodAlgebra (A : Type u) [AddCommGroup A] (n : ℕ) : Type (u + 1) :=
  PointedSSet.StableCohomologyOperation A A n

/-- The product of `A(A)`: composition `θ · φ = θ ∘ φ` (apply `φ` first).
See more: Schwede, Symmetric spectra, Remark 10.28 (first part).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
instance GeneralizedSteenrodAlgebra.gMul (A : Type u) [AddCommGroup A] :
    GradedMonoid.GMul (GeneralizedSteenrodAlgebra A) where
  mul θ φ := θ.comp φ

/-- The unit of `A(A)`: the identity operation in degree `0`.
See more: Schwede, Symmetric spectra, Remark 10.28 (first part).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
instance GeneralizedSteenrodAlgebra.gOne (A : Type u) [AddCommGroup A] :
    GradedMonoid.GOne (GeneralizedSteenrodAlgebra A) where
  one := PointedSSet.StableCohomologyOperation.id A

namespace SSet.SymmetricSpectrum

/-- May's input for the evaluation pairing, read stably: `γ`, spheres with `S⁰ ≅ 𝕊` and a unital
`Sᵏ ∧ Sˡ ≅ Sᵏ⁺ˡ`, the preferred isomorphisms `π₀ HA ≅ A`, `π₀ HB ≅ B`, `π₀ H(A ⊗ B) ≅ A ⊗ B`,
and the product `φ : HA ∧ HB → H(A ⊗ B)` (the `φ_{n,q}` assembled), normalised by
`π₀ φ (a × b) = a ⊗ b`, which pins `φ` in `SHC` (`[HA ∧ HB, H(A ⊗ B)] = Hom(A ⊗ B, A ⊗ B)`).
See more: May, A concise course in algebraic topology, §3, unnumbered (p. 181).
Catalogue: ht-con-kronecker-pairing-2. -/
structure EvaluationSetting (T : Type w) [Category.{v} T] [Preadditive T] [MonoidalCategory T]
    [SymmetricCategory T] (A B : Type u) [AddCommGroup A] [AddCommGroup B] where
  /-- `γ : Sp^Σ → T`. -/
  γ : SSet.SymmetricSpectrum.{u} ⥤ T
  /-- The spheres `Sᵏ`. -/
  sphere : ℤ → T
  /-- `S⁰ ≅ 𝕊`. -/
  sphereZero : sphere 0 ≅ 𝟙_ T
  /-- `Sᵏ ∧ Sˡ ≅ Sᵏ⁺ˡ`. -/
  sphereAdd (k l : ℤ) : sphere k ⊗ sphere l ≅ sphere (k + l)
  /-- `S⁰ ∧ Sᵏ ≅ Sᵏ` is `S⁰ ≅ 𝕊` followed by the left unitor. -/
  sphereAdd_zero_left (k : ℤ) : (sphereAdd 0 k).hom =
    (sphereZero.hom ▷ sphere k) ≫ (λ_ (sphere k)).hom ≫
      eqToHom (congrArg sphere (zero_add k).symm)
  /-- `Sᵏ ∧ S⁰ ≅ Sᵏ` is `S⁰ ≅ 𝕊` followed by the right unitor. -/
  sphereAdd_zero_right (k : ℤ) : (sphereAdd k 0).hom =
    (sphere k ◁ sphereZero.hom) ≫ (ρ_ (sphere k)).hom ≫
      eqToHom (congrArg sphere (add_zero k).symm)
  /-- The product `φ : HA ∧ HB → H(A ⊗ B)`. -/
  φ : γ.obj (eilenbergMacLane A) ⊗ γ.obj (eilenbergMacLane B) ⟶
    γ.obj (eilenbergMacLane (A ⊗[ℤ] B))
  /-- The preferred isomorphism `π₀ HA ≅ A`. -/
  coeffA : (sphere 0 ⟶ γ.obj (eilenbergMacLane A)) ≃+ A
  /-- The preferred isomorphism `π₀ HB ≅ B`. -/
  coeffB : (sphere 0 ⟶ γ.obj (eilenbergMacLane B)) ≃+ B
  /-- The preferred isomorphism `π₀ H(A ⊗ B) ≅ A ⊗ B`. -/
  coeff : (sphere 0 ⟶ γ.obj (eilenbergMacLane (A ⊗[ℤ] B))) ≃+ A ⊗[ℤ] B
  /-- `φ` on `π₀`: `S⁰ ≅ S⁰ ∧ S⁰ → HA ∧ HB → H(A ⊗ B)` of `a` and `b` is `coeffA a ⊗ coeffB b`. -/
  coeff_φ (a : sphere 0 ⟶ γ.obj (eilenbergMacLane A)) (b : sphere 0 ⟶ γ.obj (eilenbergMacLane B)) :
    coeff (eqToHom (congrArg sphere (add_zero (0 : ℤ)).symm) ≫ (sphereAdd 0 0).inv ≫
      (a ⊗ₘ b) ≫ φ) = coeffA a ⊗ₜ coeffB b

/-- The evaluation pairing `H̃ⁿ(X; A) ⊗ H̃ₙ(X; B) → A ⊗ B`: `⟨f, x⟩` is `S⁰ ≅ S⁻ⁿ ∧ Sⁿ →
S⁻ⁿ ∧ HB ∧ X → HB ∧ (S⁻ⁿ ∧ X) → HB ∧ HA → HA ∧ HB → H(A ⊗ B)` (`x`, twist, `ε = f`, `φ`).
See more: May, A concise course in algebraic topology, §3, unnumbered (p. 181).
Catalogue: ht-con-kronecker-pairing-2. -/
def EvaluationSetting.evaluationPairing {T : Type w} [Category.{v} T] [Preadditive T]
    [MonoidalCategory T] [SymmetricCategory T] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (E : EvaluationSetting T A B) (X : T) (n : ℤ)
    (f : E.sphere (-n) ⊗ X ⟶ E.γ.obj (eilenbergMacLane A))
    (x : E.sphere n ⟶ E.γ.obj (eilenbergMacLane B) ⊗ X) : A ⊗[ℤ] B :=
  E.coeff (eqToHom (congrArg E.sphere (neg_add_cancel n).symm) ≫ (E.sphereAdd (-n) n).inv ≫
    (E.sphere (-n) ◁ x) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom ≫
      (_ ◁ f) ≫ (β_ _ _).hom ≫ E.φ)

namespace OrdinarySetting

variable {T : Type w} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [SymmetricCategory T] {p : ℕ} (S : OrdinarySetting T (ZMod p))

/-- `(A ⊗ A)ᵏ = ⊕_{i+j=k} Aⁱ ⊗ Aʲ`, `Aᵏ = Hᵏ(HF_p, F_p)`.
See more: Schwede, Symmetric spectra, §10.2, unnumbered (before Proposition 10.16).
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
abbrev steenrodTensor (k : ℤ) := ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = k},
  S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2

/-- The exterior product `× : ⊕_{i+j=k} Aⁱ ⊗ Aʲ → Hᵏ(HF_p ∧ HF_p, F_p)`.
See more: Schwede, Symmetric spectra, §10.2, unnumbered (before Proposition 10.16).
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
def kunnethCross (k : ℤ) :
    S.steenrodTensor k →+ S.cohomology (S.coeffSpectrum ⊗ S.coeffSpectrum) k :=
  toAddMonoid fun ij => (Preadditive.leftComp _ (eqToHom (by rw [ij.2]))).comp
    (liftAddHom S.cohomologyCross fun r f x => by rw [map_zsmul, map_zsmul]; rfl)

/-- `μ^* : Hᵏ(HF_p) → Hᵏ(HF_p ∧ HF_p)`, `f ↦ f ∘ (S⁻ᵏ ∧ μ)`.
See more: Schwede, Symmetric spectra, §10.2, unnumbered (before Proposition 10.16).
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
def steenrodPullback (k : ℤ) :
    S.cohomology S.coeffSpectrum k →+ S.cohomology (S.coeffSpectrum ⊗ S.coeffSpectrum) k :=
  Preadditive.leftComp _ (S.sphere (-k) ◁ S.μ)

/-- The diagonal `Δ : A_p → A_p ⊗ A_p`: `Δ(f)` is the unique class with `× (Δ f) = μ^* f`, given
the Künneth theorem (`hK`: the cross product is bijective in every degree).
See more: Schwede, Symmetric spectra, §10.2, unnumbered (before Proposition 10.16).
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
def steenrodDiagonal (hK : ∀ k, Function.Bijective (S.kunnethCross k)) (k : ℤ) :
    S.cohomology S.coeffSpectrum k →+ S.steenrodTensor k :=
  (AddEquiv.ofBijective (S.kunnethCross k) (hK k)).symm.toAddMonoidHom.comp (S.steenrodPullback k)

/-- The augmentation `ε : A_p⁰ → F_p`, `ε(f) = f_*(1)`, `1 : S⁰ ≅ S⁻⁰ ∧ 𝕊 → S⁻⁰ ∧ HF_p`.
See more: Schwede, Symmetric spectra, §10.2, unnumbered (before Proposition 10.16).
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
def steenrodAugmentation : S.cohomology S.coeffSpectrum 0 →+ ZMod p :=
  S.coeff.toAddMonoidHom.comp (Preadditive.leftComp _
    (eqToHom (congrArg S.sphere neg_zero.symm) ≫ (ρ_ _).inv ≫ (S.sphere (-0) ◁ S.ι)))

/-- The dual Steenrod algebra in degree `k`: `(A_*)ₖ = Hom(Aᵏ, F_p)`, the graded dual of `A_p`.
See more: Schwede, Symmetric spectra, p. 325, prose (unnumbered).
Catalogue: ht-def-dual-steenrod-algebra-3. -/
abbrev DualSteenrod (k : ℤ) : Type v := S.cohomology S.coeffSpectrum k →+ ZMod p

/-- The product of `A_*`, dual to `Δ`: `(φ · ψ)(f) = Σ φ(f') ψ(f'')`, `(i, j)` part of `Δ f`.
See more: Schwede, Symmetric spectra, p. 325, prose (unnumbered).
Catalogue: ht-def-dual-steenrod-algebra-3. -/
def dualMul (hK : ∀ k, Function.Bijective (S.kunnethCross k)) {i j : ℤ} (φ : S.DualSteenrod i)
    (ψ : S.DualSteenrod j) : S.DualSteenrod (i + j) :=
  (LinearMap.mul' ℤ (ZMod p) ∘ₗ TensorProduct.map φ.toIntLinearMap ψ.toIntLinearMap ∘ₗ
    component ℤ _ _ (⟨(i, j), rfl⟩ : {ij : ℤ × ℤ // ij.1 + ij.2 = i + j})).toAddMonoidHom.comp
      (S.steenrodDiagonal hK (i + j))

/-- The composition product `Aᵏ ⊗ Aˡ → Aᵏ⁺ˡ` of `A_p`, `f · g = f ∘ (S⁻ᵏ ∧ g)`:
`S⁻⁽ᵏ⁺ˡ⁾ ∧ HF_p ≅ S⁻ᵏ ∧ (S⁻ˡ ∧ HF_p) → S⁻ᵏ ∧ HF_p → HF_p` (`g` first, then `f`).
See more: Schwede, Symmetric spectra, p. 325, prose (unnumbered).
Catalogue: ht-def-dual-steenrod-algebra-3. -/
def steenrodComp {k l : ℤ} :
    S.cohomology S.coeffSpectrum k →+ S.cohomology S.coeffSpectrum l →+
      S.cohomology S.coeffSpectrum (k + l) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g =>
      ((eqToHom (congrArg S.sphere (by omega : -(k + l) = -k + -l)) ≫
        (S.sphereAdd (-k) (-l)).inv) ▷ S.coeffSpectrum) ≫ (α_ _ _ _).hom ≫
          (S.sphere (-k) ◁ g) ≫ f)
      fun g g' => by
        simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add])
    fun f f' => AddMonoidHom.ext fun g => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Preadditive.comp_add]

/-- The composition product on `(A ⊗ A)ᵏ = ⊕_{i+j=k} Aⁱ ⊗ Aʲ → Aᵏ`.
See more: Schwede, Symmetric spectra, p. 325, prose (unnumbered).
Catalogue: ht-def-dual-steenrod-algebra-3. -/
def compositionProduct (k : ℤ) : S.steenrodTensor k →+ S.cohomology S.coeffSpectrum k :=
  toAddMonoid fun ij => (Preadditive.leftComp _ (eqToHom (by rw [ij.2]))).comp
    (liftAddHom S.steenrodComp fun r f x => by rw [map_zsmul, map_zsmul]; rfl)

/-- The coproduct of `A_*`, dual to composition in `A_p`: `(Δ_* ψ)(f ⊗ g) = ψ(f ∘ g)`, valued in
the dual of `(A ⊗ A)ᵏ = ⊕_{i+j=k} Aⁱ ⊗ Aʲ`, which is `⊕_{i+j=k} (A_*)ᵢ ⊗ (A_*)ⱼ` when `A_p` is of
finite type.
See more: Schwede, Symmetric spectra, p. 325, prose (unnumbered).
Catalogue: ht-def-dual-steenrod-algebra-3. -/
def dualComul {k : ℤ} (ψ : S.DualSteenrod k) : S.steenrodTensor k →+ ZMod p :=
  ψ.comp (S.compositionProduct k)

/-- `Σ^∞ (HF_p)₁ = Σ^∞ F_p[S¹]`, a `K(F_p, 1)`, in `T`.
See more: Schwede, Symmetric spectra, p. 326–327, prose (unnumbered, before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
abbrev firstSpace : T :=
  S.γ.obj (suspensionSpectrum ((eilenbergMacLane (ZMod p)).X 1)
    ((eilenbergMacLane (ZMod p)).base 1))

/-- The map `H_j(X, F_p) ≅ H_{j−n}(S⁻ⁿ ∧ X, F_p) → H_{j−n}(HF_p, F_p)` that a cohomology
class `f : S⁻ⁿ ∧ X → HF_p` of degree `n` induces.
See more: Schwede, Symmetric spectra, p. 325, eq. (10.24).
Catalogue: ht-def-milnor-generators. -/
def _root_.ComplementaryLemmas.homologyImage {X : T} {n : ℤ} (f : S.cohomology X n) (j : ℤ) :
    S.homology X j →+ S.homology S.coeffSpectrum (j - n) :=
  AddMonoidHom.mk' (fun x => eqToHom (congrArg S.sphere (by omega)) ≫ (S.sphereAdd (-n) j).inv ≫
      (S.sphere (-n) ◁ x) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ f))
    fun x y => by simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]

/-- The input for the Milnor generators: the fundamental class `i₁ : S⁻¹ ∧ F_p[S¹] → HF_p`
of the space `F_p[S¹] = K(F_p, 1)`, its Bockstein `b`, and a generator `x_j` of `H_j(F_p[S¹], F_p)`
for every `j ≥ 1`, with `⟨i₁, x₁⟩ = 1` and `⟨b, x₂⟩ = 1`.

The source takes for `x_{2n}` the class dual to `bⁿ`. Here it may be any generator, so for odd `p`
and `i ≥ 1` the Milnor generators `ξᵢ` and `τᵢ` are determined only up to a nonzero factor in `F_p`.
See more: Schwede, Symmetric spectra, p. 325–326, prose (before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
structure MilnorInput where
  /-- `i₁`. -/
  taut : S.sphere (-1) ⊗ S.firstSpace ⟶ S.coeffSpectrum
  /-- `b`, the Bockstein of `i₁`. It has degree `2`, and all classes of degree `2` are its
  multiples. -/
  bockstein : S.sphere (-2) ⊗ S.firstSpace ⟶ S.coeffSpectrum
  /-- `x_j ∈ H_j(F_p[S¹], F_p)`. -/
  x (j : ℕ) : S.homology S.firstSpace j
  /-- `x_j` generates `H_j(F_p[S¹], F_p)` for `j ≥ 1`. -/
  generates (j : ℕ) (hj : 0 < j) (y : S.homology S.firstSpace j) : ∃ c : ℤ, y = c • x j
  /-- `x_j ≠ 0` for `j ≥ 1`. -/
  ne_zero (j : ℕ) (hj : 0 < j) : x j ≠ 0
  /-- `i₁` is the fundamental class of `K(F_p, 1)` with `x₁` dual to it: `⟨i₁, x₁⟩ = 1`. -/
  taut_pairing : S.kroneckerPairing S.firstSpace 1 (taut ⊗ₜ x 1) = 1
  /-- `x₂` is dual to `b`: `⟨b, x₂⟩ = 1`. -/
  bockstein_pairing : S.kroneckerPairing S.firstSpace 2 (bockstein ⊗ₜ x 2) = 1

namespace MilnorInput

variable {S} (M : S.MilnorInput)

/-- The map (10.24) `H_j(F_p[S¹]) ≅ H_{j−1}(S⁻¹ ∧ F_p[S¹]) → H_{j−1}(HF_p)` of `i₁`.
See more: Schwede, Symmetric spectra, p. 326–327, prose (unnumbered, before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
def tautologicalImage (j : ℤ) : S.homology S.firstSpace j →+ S.homology S.coeffSpectrum (j - 1) :=
  ComplementaryLemmas.homologyImage S M.taut j

/-- The degree of the homology class of `F_p[S¹]` that gives `ξᵢ`: it is `x_{2ⁱ}` for
`p = 2` and `x_{2pⁱ}` for odd `p`.

For odd `p` the source prints `x_{2pⁱ−1}`, but for `i ≥ 1` its image under (10.24) is `0`: no
operation takes `i₁` to a multiple of the class dual to it.
See more: Schwede, Symmetric spectra, p. 326, prose (before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
def xiIndex (p i : ℕ) : ℕ := if p = 2 then 2 ^ i else 2 * p ^ i

/-- The Milnor generator `ξᵢ ∈ π_*(HF_p ∧ HF_p)`, of degree `2ⁱ − 1` for `p = 2` and `2pⁱ − 2` for
odd `p`. For `p = 2` it is the image of `x_{2ⁱ}` under the map (10.24) of `i₁`, for odd `p` the
image of `x_{2pⁱ}` under the same map for the class `b` of degree `2`. For odd `p` and `i ≥ 1` it is
determined up to a nonzero factor in `F_p`, see `MilnorInput`.

The source uses `i₁` for odd `p` too, with the class `x_{2pⁱ−1}`; for `i ≥ 1` this gives `0` and not
the generator of its Theorem 10.25.
See more: Schwede, Symmetric spectra, p. 326, prose (before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
def xi (i : ℕ) : S.homology S.coeffSpectrum ((xiIndex p i : ℕ) - if p = 2 then 1 else 2) :=
  if h : p = 2 then
    eqToHom (congrArg S.sphere (by rw [if_pos h])) ≫ M.tautologicalImage _ (M.x (xiIndex p i))
  else eqToHom (congrArg S.sphere (by rw [if_neg h])) ≫
    ComplementaryLemmas.homologyImage S M.bockstein _ (M.x (xiIndex p i))

/-- The Milnor generator `τᵢ ∈ π_{2pⁱ−1}(HF_p ∧ HF_p)` for odd `p`, the image of `x_{2pⁱ}`.
See more: Schwede, Symmetric spectra, p. 326–327, prose (unnumbered, before Theorem 10.25).
Catalogue: ht-def-milnor-generators. -/
def tau (_hp : p ≠ 2) (i : ℕ) : S.homology S.coeffSpectrum ((2 * p ^ i : ℕ) - 1) :=
  M.tautologicalImage _ (M.x (2 * p ^ i))

end MilnorInput

end OrdinarySetting

end SSet.SymmetricSpectrum

end
