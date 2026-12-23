import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal
import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Basic

universe u v w

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial
open scoped TensorProduct

namespace Representation

variable (k : Type u) [CommRing k] (V : Type v) [AddCommGroup V] [Module k V]

/-- The *cyclic power* of `V`: the `p`-fold tensor power `V^{⊗p}` with `C_p` acting by rotating the
factors, `g · (v₁ ⊗ ⋯ ⊗ v_p) = v_{g⁻¹(1)} ⊗ ⋯ ⊗ v_{g⁻¹(p)}`; fibrewise, Atiyah's `C_p`-equivariant
bundle `V^{⊗p}` whose class in `KU⁰(X) ⊗ R(C_p)` is `(V^p, θ^p(V))`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 104, prose, citing [Ati66, Equation
(2.6), page 180].
Catalogue: ht-con-cyclic-power-operation. -/
def cyclicPower (p : ℕ) :
    Representation k (FinPointed.cyclicGroup.{w} p) (⨂[k] _ : Fin p, V) where
  toFun g := (PiTensorProduct.reindex k (fun _ : Fin p => V)
    (FinPointed.cyclicRotation p g)).toLinearMap
  map_one' := PiTensorProduct.ext (MultilinearMap.ext fun f => by
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod, map_one]
    rfl)
  map_mul' g h := PiTensorProduct.ext (MultilinearMap.ext fun f => by
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod, Module.End.mul_apply, map_mul]
    rfl)

end Representation

open TopPair in
/-- The *stable `p`-th Adams operation* `ψ^p : E → F` (`E = KU`, `F = KU[1/p]`): a stable operation
of degree `0` that is unital and multiplicative, with `p` acting invertibly on `F`, normalised by
`ψ(β) = p·β` on the Bott classes `β ∈ E⁻²(∗)`, `F⁻²(∗)` (Snaith: induced by `z ↦ z^p` on `ℂP^∞`),
each invertible in the coefficient ring with inverse in degree `2` (as in `IsPeriodic`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 103, footnote 30.
Catalogue: ht-con-adams-operation-2. -/
structure StableAdamsOperation (E F : MultiplicativeCohomologyTheory.{u}) (p : ℕ)
    (βE : (incl.op ⋙ E.A (-2)).obj (op (TopCat.of PUnit)))
    (βF : (incl.op ⋙ F.A (-2)).obj (op (TopCat.of PUnit))) where
  /-- The underlying stable operation `ψ : E → F` of degree `0`. -/
  ψ : StableOperation E.toCohomologyTheory F.toCohomologyTheory 0
  /-- `p` acts invertibly on `F`. -/
  bijective_nsmul (n : ℤ) (P : TopPair.{u}) : Function.Bijective fun x : (F.A n).obj (op P) => p • x
  /-- `ψ(1) = 1`. -/
  map_one (X : TopCat.{u}) : ψ.φ 0 0 (add_zero 0) (incl.obj X) (E.one X) = F.one X
  /-- `ψ(xy) = ψ(x)ψ(y)`. -/
  map_mul (X : TopCat.{u}) {n m l : ℤ} (h : n + m = l) (x : (incl.op ⋙ E.A n).obj (op X))
    (y : (incl.op ⋙ E.A m).obj (op X)) : ψ.φ l l (add_zero l) (incl.obj X) (E.mul X h x y) =
      F.mul X h (ψ.φ n n (add_zero n) (incl.obj X) x) (ψ.φ m m (add_zero m) (incl.obj X) y)
  /-- `ψ(β) = p·β`. -/
  map_bott : ψ.φ (-2) (-2) (add_zero _) (incl.obj (TopCat.of PUnit)) βE = p • βF
  /-- `βE` is a Bott class: invertible, with inverse in `E²(∗)`. -/
  isUnit_bottE : ∃ β' : (incl.op ⋙ E.A 2).obj (op (TopCat.of PUnit)),
    E.mul _ (by omega : (-2 : ℤ) + 2 = 0) βE β' = E.one _ ∧
      E.mul _ (by omega : (2 : ℤ) + -2 = 0) β' βE = E.one _
  /-- `βF` is a Bott class: invertible, with inverse in `F²(∗)`. -/
  isUnit_bottF : ∃ β' : (incl.op ⋙ F.A 2).obj (op (TopCat.of PUnit)),
    F.mul _ (by omega : (-2 : ℤ) + 2 = 0) βF β' = F.one _ ∧
      F.mul _ (by omega : (2 : ℤ) + -2 = 0) β' βF = F.one _

namespace CategoryTheory.CommMon

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The *commutative algebra norm* `N_H^G : Comm^H → Comm^G`: the left adjoint of restriction
along `H ≤ G` (precomposition with `BH → BG`), `Comm^G` the `G`-objects in commutative monoids of
`V`; its existence (Corollary A.56) is the instance argument.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Remark A.57.
Catalogue: ht-def-norm-functor-2. -/
def equivariantNorm {G : Type w} [Group G] (H : Subgroup G)
    [((Functor.whiskeringLeft (SingleObj H) (SingleObj G) (CommMon V)).obj
      (SingleObj.mapHom H G H.subtype)).IsRightAdjoint] :
    (SingleObj H ⥤ CommMon V) ⥤ (SingleObj G ⥤ CommMon V) :=
  ((Functor.whiskeringLeft (SingleObj H) (SingleObj G) (CommMon V)).obj
    (SingleObj.mapHom H G H.subtype)).leftAdjoint

end CategoryTheory.CommMon

namespace SSet

/-- `Ω̃^{∞-n} : PSp(C) ⟶ C`, evaluation of a prespectrum object (`SSet.prespectrumObjects`) at
`(n, n)`.
See more: Groth, A short course on ∞-categories, p. 65, unnumbered (construction of Σ̃^{∞-n},
Ω̃^{∞-n}).
Catalogue: ht-con-the-functors-n-and-n-and-their-adjunction. -/
def prespectrumEval (C : SSet.{u}) (n : ℤ) : (prespectrumObjects C : SSet.{u}) ⟶ C :=
  (prespectrumObjects C).ι ≫ evalAt C (gridVertex (n, n))

/-- `Σ̃^{∞-n} : C ⟶ PSp(C)` with an adjunction `Σ̃^{∞-n} ⊣ Ω̃^{∞-n}` in `SSet.QCat` (the source's
`C = S∗` is `infinityCategoryOfPointedSpaces`): data unique up to equivalence; that it is a
section of `ev_n` through `D_n` is a lemma.
See more: Groth, A short course on ∞-categories, p. 65, unnumbered (construction of Σ̃^{∞-n},
Ω̃^{∞-n}).
Catalogue: ht-con-the-functors-n-and-n-and-their-adjunction. -/
structure ShiftedSuspensionAdjunction (C : SSet.{u}) [C.Quasicategory]
    [(prespectrumObjects C : SSet.{u}).Quasicategory] (n : ℤ) where
  /-- The functor `Σ̃^{∞-n} : C ⟶ PSp(C)`. -/
  sigma : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨prespectrumObjects C, ‹_›⟩
  /-- The adjunction `Σ̃^{∞-n} ⊣ Ω̃^{∞-n}`. -/
  adj : Bicategory.Adjunction sigma (ObjectProperty.homMk (prespectrumEval C n))

end SSet

namespace CategoryTheory.Pretriangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]

/-- The *quotient* `M/(x₁, x₂, …)` in the homotopy category `C` of `R`-modules, `xₙ ∈ π_{dₙ}R`
acting as `xₙ : Σ^{dₙ} ⟶ 𝟭`: stages `M/(x₁, …, xₙ)` with cofibre sequences
`Σ^{dₙ} M/(x_{<n}) → M/(x_{<n}) → M/(x_{≤n})`, and their homotopy colimit (the cone of `1 - shift`).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (2.37).
Catalogue: ht-con-koszul-type-quotient-by-a-regular-sequence-stable-homotopy-v. -/
structure KoszulQuotient (d : ℕ → ℤ) (x : ∀ n, shiftFunctor C (d n) ⟶ 𝟭 C) (M : C) where
  /-- The stage `M/(x₁, …, xₙ)`. -/
  stage : ℕ → C
  /-- `M/() ≅ M`. -/
  stageZero : stage 0 ≅ M
  /-- The quotient map `M/(x_{<n}) → M/(x_{≤n})`. -/
  toSucc (n : ℕ) : stage n ⟶ stage (n + 1)
  /-- The connecting map of the cofibre sequence. -/
  δ (n : ℕ) : stage (n + 1) ⟶ ((stage n)⟦d n⟧)⟦(1 : ℤ)⟧
  /-- `Σ^{dₙ} M/(x_{<n}) → M/(x_{<n}) → M/(x_{≤n})` is a cofibre sequence. -/
  dist (n : ℕ) : Triangle.mk ((x n).app (stage n)) (toSucc n) (δ n) ∈ distTriang C
  /-- The homotopy colimit `M/(x₁, x₂, …)`. -/
  colim : C
  /-- The map `∐ M/(x_{<n}) ⟶ M/(x₁, x₂, …)`. -/
  π : ∐ stage ⟶ colim
  /-- The connecting map of the telescope triangle. -/
  δColim : colim ⟶ (∐ stage)⟦(1 : ℤ)⟧
  /-- `∐ stage → ∐ stage → colim` is a cofibre sequence, the first map `1 - shift`. -/
  distColim : Triangle.mk (Limits.Sigma.desc fun n =>
    Limits.Sigma.ι stage n - toSucc n ≫ Limits.Sigma.ι stage (n + 1)) π δColim ∈ distTriang C

end CategoryTheory.Pretriangulated

namespace FormalGroup

/-- The *coefficients of the logarithm* `mᵢ ∈ A ⊗ ℚ`, the coefficient of `x^{i+1}` in `log_F`
(`m₀ = 1`); for the universal law pushed along the Hurewicz map `MU_* → H_*MU`, the classes
`mᵢ ∈ H_{2i}MU ⊗ ℚ` of the source.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §5.4.1,
unnumbered.
Catalogue: ht-def-coefficients-of-the-logarithm-of-the-universal-formal-group. -/
def logCoeff {A : Type*} [CommRing A] [IsAddTorsionFree A] (F : FGL A) (i : ℕ) : ℚ ⊗[ℤ] A :=
  PowerSeries.coeff (i + 1) (logarithm F)

end FormalGroup

namespace Setoid

variable (I : Type u)

/-- `Equiv⁺(I) = Equiv(I) - {E_⊤}`, the equivalence relations other than the indiscrete one.
See more: Lurie, Higher Algebra, Definition 6.3.3.1.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
def equivPlus : Set (Setoid I) := {⊤}ᶜ

/-- `Equiv⁻(I) = Equiv(I) - {E_⊥}`, the equivalence relations other than the discrete one.
See more: Lurie, Higher Algebra, Definition 6.3.3.1.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
def equivMinus : Set (Setoid I) := {⊥}ᶜ

/-- `Equiv^±(I) = Equiv⁺(I) ∩ Equiv⁻(I)`.
See more: Lurie, Higher Algebra, Definition 6.3.3.1.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
def equivPlusMinus : Set (Setoid I) := equivPlus I ∩ equivMinus I

variable {S T : Type*} (p : S → T)

/-- `Equiv_p(S)`: the `E` with `p` constant on `E`-classes, i.e. `E ≤ E_p = ker p`.
See more: Lurie, Higher Algebra, Notation 6.3.5.1.
Catalogue: ht-not-p-admissible-equivalence-relations-on-a-finite-set. -/
def fiberwise : Set (Setoid S) := Set.Iic (ker p)

/-- `Equiv_p⁺(S) = Equiv_p(S) - {E_p}`.
See more: Lurie, Higher Algebra, Notation 6.3.5.1.
Catalogue: ht-not-p-admissible-equivalence-relations-on-a-finite-set. -/
def fiberwisePlus : Set (Setoid S) := Set.Iio (ker p)

end Setoid
