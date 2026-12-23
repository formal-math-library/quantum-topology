import Canon.AlgebraicTopology.Spectrum.SModule.Homology
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.Basis.Defs

universe w w₁ w₂ u v

open CategoryTheory Limits Opposite Module MonoidalCategory
open scoped unitInterval

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

/-- The *Eilenberg–Mac Lane S-algebra* `Hk = K(k, 0)` of a discrete ring `k`, over a universe
`U`: an S-algebra with `πₙ(Hk) = 0` for `n ≠ 0`, an additive isomorphism `k ≅ π₀(Hk)` at each
level, a commutative product (a commutative S-algebra) when `k` is commutative, and the product
of `k` realised on `π₀`: for each `a : k`, a map of `Hk`-modules `ΓHk → Hk` out of a cell
approximation `ΓHk ≃ Hk` inducing `b ↦ b * a` on `π₀`, and `1 : k` the class of the unit
`𝕃S → S → Hk` on `π₀` (so `k ≅ π₀(Hk)` is a ring isomorphism).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §6, Theorem 6.2
and after; §8, before Theorem 8.8; Schwede, Global homotopy theory, arXiv:1802.09382, Construction
5.3.8; Bergsaker, Homotopy theory of presheaves of Γ-spaces, arXiv:0805.1529.
Catalogue: ht-con-eilenberg-maclane-spectrum-3. -/
structure LSmashStructure.EilenbergMacLaneSAlgebra [IsUniverse U] (k : Type w₁) [Ring k] where
  /-- The S-algebra `Hk`. -/
  alg : L.SAlgebra
  isEM : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
    Subsingleton (alg.carrier.obj.A.homotopyGroup n V h)
  /-- `k ≅ π₀(Hk)`, additively. -/
  π₀Equiv : ∀ (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)],
    k ≃+ Additive (alg.carrier.obj.A.homotopyGroup 0 V h)
  mul_comm : (∀ a b : k, a * b = b * a) →
    (L.braid alg.carrier.obj alg.carrier.obj).hom ≫ alg.mul = alg.mul
  /-- A cell approximation `γ : ΓHk → Hk` of `Hk` as a module over itself. -/
  cellApprox : alg.CellApprox (L.selfRModule alg)
  /-- For `a : k`, a map of `Hk`-modules `ΓHk → Hk`. -/
  mulRightHom : k → (cellApprox.obj ⟶ L.selfRModule alg)
  /-- `mulRightHom a` realises `b ↦ b * a` on `π₀`, through `γ` and `k ≅ π₀(Hk)`. -/
  mulRightHom_π₀ : ∀ (a : k) (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1)
    [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)]
    (x : Spectrum.homotopyGroup cellApprox.obj.obj.carrier.A 0 V h),
    Additive.ofMul (Spectrum.homotopyGroupMap (mulRightHom a).hom.hom.f 0 V h x) =
      π₀Equiv V h ((π₀Equiv V h).symm
        (Additive.ofMul (Spectrum.homotopyGroupMap cellApprox.hom.hom.hom.f 0 V h x)) * a)
  /-- `1 : k` is, on `π₀`, the class of the unit `𝕃S → S → Hk` (`ε : 𝕃S → S` the structure map of
  `S`) of some class of `π₀(𝕃S)`. -/
  π₀Equiv_one_mem : ∀ (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1)
    [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)], (π₀Equiv V h 1).toMul ∈
      Set.range (Spectrum.homotopyGroupMap (𝕃.adj.counit.app L.sphere ≫ alg.unit).f 0 V h)

/-- The class `z ∈ π_{n-1}(X)` is the *boundary* of `y ∈ πₙ(Z)` for maps `f : X → Y` and `p : Y → Z`
of spectra: some cube in `Y` has the class `y` in `Z`, its face `t₀ = 0` is a cube in `X` of the
class `z`, and its other faces lie at the base point. -/
def Spectrum.IsBoundary {X Y Z : Spectrum.{u, v} 𝕌} (f : X ⟶ Y) (p : Y ⟶ Z) {n : ℤ} {V : 𝕌}
    {h : 0 ≤ n + finrank ℝ V.1} {h' : 0 ≤ n - 1 + finrank ℝ V.1} (y : Z.homotopyGroup n V h)
    (z : X.homotopyGroup (n - 1) V h') : Prop :=
  ∃ (u : C(Fin (n + finrank ℝ V.1).toNat → I, Y.obj.space V))
    (b : GenLoop (Fin (n + finrank ℝ V.1).toNat) (Z.obj.space V) (Z.obj.base V))
    (w : GenLoop (Fin (n - 1 + finrank ℝ V.1).toNat) (X.obj.space V) (X.obj.base V)),
    y = Quotient.mk _ b ∧ z = Quotient.mk _ w ∧ ∀ t, b t = p.hom.map V (u t) ∧
      (t ⟨0, by omega⟩ = 0 → u t = f.hom.map V (w fun j => t ⟨j + 1, by omega⟩)) ∧
      ((t ⟨0, by omega⟩ = 1 ∨ ∃ j : Fin _, 0 < j.1 ∧ (t j = 0 ∨ t j = 1)) → u t = Y.obj.base V)

namespace LSmashStructure.SAlgebra

variable {L} [IsUniverse U] {R : L.SAlgebra} {S D : ℤ → R.Mod} {i : ∀ n, S n ⟶ D n} {X M : R.Mod}
  {f : X ⟶ M}

/-- The *cellular chain complex* `C_*(M)` of a CW `R`-module `M`, for a connective `R` with
zeroth Postnikov section `π : R → Hk` and `Hk` the Eilenberg–Mac Lane S-algebra of `k` (so
`k = π₀R`): skeleta `M^n` with inclusions `M^{n-1} → M^n` and quotients `M^n/M^{n-1}`, a chain
complex of `k`-modules with `Cₙ(M)` free on the `n`-cells and `Cₙ(M) ≅ πₙ(M^n/M^{n-1})`, each
`a • (-)` the action of `a ∈ k = π₀R` through `R` (`μ ∘ (r_a ∧ 1)` for a map `r_a : 𝕃S → R` that
is `a` on `π₀`, read through `π` and `k ≅ π₀(Hk)`), and `d` the connecting map of the triple
`(M^n, M^{n-1}, M^{n-2})`: it takes the class of a relative cube to that of its boundary.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.3.3.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 3.31; Friedl, Algebraic topology I-VI,
Lemma 48.3.
Catalogue: ht-def-cellular-chain-complex-extended-to-cw-r-modules. -/
structure CellularChains (k : Type w₁) [Ring k] (c : RelCellStructure.{w} i f) where
  /-- The zeroth Postnikov section `π : R → Hk` (`R` connective). -/
  post : ZerothPostnikovSection R
  /-- `Hk` as the Eilenberg–Mac Lane S-algebra of `k`: `k = π₀(Hk) = π₀(R)`. -/
  em : L.EilenbergMacLaneSAlgebra k
  em_alg : em.alg = post.hk
  isCW : c.IsCW
  /-- The `n`-skeleton `M^n`. -/
  skeleton : ℤ → c.Subcomplex
  isSkeleton : ∀ n, (skeleton n).IsSkeleton n
  /-- The inclusion `M^{n-1} → M^n`. -/
  incl : ∀ n, (skeleton (n - 1)).obj ⟶ (skeleton n).obj
  incl_ι : ∀ n, incl n ≫ (skeleton n).ι = (skeleton (n - 1)).ι
  /-- The quotient `M^n/M^{n-1}`. -/
  quotient : ℤ → R.Mod
  /-- The projection `M^n → M^n/M^{n-1}`. -/
  proj : ∀ n, (skeleton n).obj ⟶ quotient n
  isQuotient : ∀ n, ∃ (Z : R.Mod) (hZ : IsZero Z),
    IsPushout (incl n) (hZ.from_ _) (proj n) (hZ.to_ _)
  /-- The chain complex `C_*(M)`. -/
  chains : ChainComplex (ModuleCat.{w₁} k) ℤ
  /-- `Cₙ(M)` is free on the `n`-cells. -/
  basis : ∀ n, Basis {γ : c.Cells // (γ.i : ℤ) = n} k (chains.X n)
  /-- `Cₙ(M) ≅ πₙ(M^n/M^{n-1})`, additively. -/
  XEquiv : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) [Fact (2 ≤ n + finrank ℝ V.1)],
    chains.X n ≃+ Additive (Spectrum.homotopyGroup (quotient n).obj.carrier.A n V h)
  /-- The differential takes a class of `πₙ(M^n/M^{n-1})` with the boundary `z ∈ π_{n-1}(M^{n-1})`
  to the image of `z`. -/
  d_eq : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) (h' : 0 ≤ n - 1 + finrank ℝ V.1)
    [Fact (2 ≤ n - 1 + finrank ℝ V.1)] [Fact (2 ≤ n + finrank ℝ V.1)] (x : chains.X n)
    (z : Spectrum.homotopyGroup (skeleton (n - 1)).obj.obj.carrier.A (n - 1) V h'),
    Spectrum.IsBoundary (incl n).hom.hom.f (proj n).hom.hom.f (XEquiv n V h x).toMul z →
      XEquiv (n - 1) V h' ((chains.d n (n - 1)).hom x) = Additive.ofMul
        (Spectrum.homotopyGroupMap (proj (n - 1)).hom.hom.f (n - 1) V h' z)
  /-- For `a : k`, a map `r_a : 𝕃S → R` of `𝕃`-spectra. -/
  smulRep : k → (𝕃.free.obj L.sphere.A ⟶ R.carrier.obj)
  /-- `r_a` is `a ∈ k = π₀R` on `π₀`: read through `π : R → Hk` and `k ≅ π₀(Hk)`, it is the unit
  `𝕃S → S → Hk` followed by `· * a`. -/
  smulRep_π₀ : ∀ (a : k) (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1)
    [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)] (x : (𝕃.free.obj L.sphere.A).A.homotopyGroup 0 V h),
    (em.π₀Equiv V h).symm (Additive.ofMul (Spectrum.homotopyGroupMap (smulRep a ≫ post.π ≫
        eqToHom (congrArg (fun A : L.SAlgebra => A.carrier.obj) em_alg.symm)).f 0 V h x)) =
      (em.π₀Equiv V h).symm (Additive.ofMul (Spectrum.homotopyGroupMap
        (𝕃.adj.counit.app L.sphere ≫ em.alg.unit).f 0 V h x)) * a
  /-- `a • (-)` on `Cₙ(M) ≅ πₙ(M^n/M^{n-1})` is `μ ∘ (r_a ∧ 1)`, read through
  `λ ∘ (ε ∧ 1) : 𝕃S ∧ M^n/M^{n-1} → M^n/M^{n-1}`. -/
  XEquiv_smul : ∀ (n : ℤ) (a : k) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1)
    [Fact (2 ≤ n + finrank ℝ V.1)]
    (y : Spectrum.homotopyGroup
      ((L.smash.obj (𝕃.free.obj L.sphere.A)).obj (quotient n).obj.carrier).A n V h),
    XEquiv n V h (a • (XEquiv n V h).symm (Additive.ofMul (Spectrum.homotopyGroupMap
        ((L.smash.map (𝕃.adj.counit.app L.sphere)).app _ ≫ L.unitMap.app _).f n V h y))) =
      Additive.ofMul (Spectrum.homotopyGroupMap
        ((L.smash.map (smulRep a)).app _ ≫ (quotient n).obj.act).f n V h y)

variable {c : RelCellStructure.{w} i f}

/-- The chain complex `C_*(M; j′) = j′ ⊗_k C_*(M)` with coefficients in a `k`-module `j′`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.3.3.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 3.31; Friedl, Algebraic topology I-VI,
Lemma 48.3.
Catalogue: ht-def-cellular-chain-complex-extended-to-cw-r-modules. -/
def CellularChains.withCoeff {k : Type w₁} [CommRing k] (C : CellularChains k c)
    (j' : ModuleCat.{w₁} k) : ChainComplex (ModuleCat.{w₁} k) ℤ :=
  ((tensorLeft j').mapHomologicalComplex _).obj C.chains

/-- The cochain complex `C^*_R(M; j) = Hom_k(C_*(M), j)` with coefficients in a `k`-module `j`,
coboundary `φ ↦ φ ∘ d`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.3.3.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 3.31; Friedl, Algebraic topology I-VI,
Lemma 48.3.
Catalogue: ht-def-cellular-chain-complex-extended-to-cw-r-modules. -/
def CellularChains.cochains {k : Type w₁} [Ring k] (C : CellularChains k c)
    (j : ModuleCat.{w₁} k) : CochainComplex AddCommGrpCat.{w₁} ℤ :=
  ((preadditiveYoneda.obj j).mapHomologicalComplex _).obj C.chains.op

end LSmashStructure.SAlgebra

namespace LSmashStructure.EilenbergMacLaneSAlgebra

variable {L} [IsUniverse U] {k : Type w₁} [Ring k] (H : L.EilenbergMacLaneSAlgebra k)
  {S D : ℤ → H.alg.Mod} (i : ∀ n, S n ⟶ D n)

/-- The *cellular chain complex* `C_*(M)` of a CW `Hk`-module `M`: a chain complex of `k`-modules,
`Cₙ(M) = πₙ(M^n, M^{n-1})`, free on the `n`-cells, `d` the connecting map of the triple, with
`k = π₀(Hk)` through `H` itself: the Eilenberg–Mac Lane S-algebra of the complex is `H`, and the
Postnikov section `Hk → Hk` is the identity.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition IV.2.2.
See more: Baker, Homotopy theory of modules over a commutative S-algebra, arXiv:2003.12003, Section 2.
Catalogue: ht-def-cellular-chain-complex-2. -/
abbrev CellularChains {X M : H.alg.Mod} {f : X ⟶ M} (c : SAlgebra.RelCellStructure.{w} i f) :=
  {C : SAlgebra.CellularChains k c // ∃ h : C.em = H, C.post.π = eqToHom (congrArg
    (fun A : L.SAlgebra => A.carrier.obj) ((congrArg alg h).symm.trans C.em_alg))}

/-- The *Eilenberg–Mac Lane `Hk`-module* `HM = K(M, 0)` of a `k`-module `M` as a CW `Hk`-module:
a CW `Hk`-module built from a zero module with `πₙ(HM) = 0` for `n ≠ 0` and `π₀(HM) ≅ M`, the
`k`-module structure of `M` realised on `π₀`: for each `x : M`, a map of `Hk`-modules
`ΓHk → HM` out of the cell approximation of `Hk` inducing `a ↦ a • x` on `π₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, 4.2.
Catalogue: ht-con-eilenberg-maclane-spectrum-2. -/
structure EMModule (N : Type w₂) [AddCommGroup N] [Module k N] where
  /-- The `Hk`-module `HM`. -/
  obj : H.alg.Mod
  /-- The zero module `*` the cells are attached to. -/
  zero : H.alg.Mod
  isZero_zero : IsZero zero
  /-- The CW structure of `HM`. -/
  cells : SAlgebra.RelCellStructure.{w} i (isZero_zero.to_ obj)
  isCW : cells.IsCW
  isEM : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
    Subsingleton (Spectrum.homotopyGroup obj.obj.carrier.A n V h)
  /-- `M ≅ π₀(HM)`, additively. -/
  π₀Equiv : ∀ (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)],
    N ≃+ Additive (Spectrum.homotopyGroup obj.obj.carrier.A 0 V h)
  /-- For `x : M`, a map of `Hk`-modules `ΓHk → HM`. -/
  actHom : N → (H.cellApprox.obj ⟶ obj)
  /-- `actHom x` realises `a ↦ a • x` on `π₀`, through `γ : ΓHk → Hk` and `k ≅ π₀(Hk)`. -/
  actHom_π₀ : ∀ (x : N) (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1)
    [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)]
    (y : Spectrum.homotopyGroup H.cellApprox.obj.obj.carrier.A 0 V h),
    Additive.ofMul (Spectrum.homotopyGroupMap (actHom x).hom.hom.f 0 V h y) =
      π₀Equiv V h ((H.π₀Equiv V h).symm
        (Additive.ofMul (Spectrum.homotopyGroupMap H.cellApprox.hom.hom.hom.f 0 V h y)) • x)

variable {H i}

/-- The map `Hf : HM → HM'` of a map of `k`-modules `g : M → M'`: a cellular map of CW
`Hk`-modules realising `g` on `π₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, 4.2.
Catalogue: ht-con-eilenberg-maclane-spectrum-2. -/
structure EMModule.Map {N N' : Type w₂} [AddCommGroup N] [Module k N] [AddCommGroup N']
    [Module k N'] (P : H.EMModule i N) (P' : H.EMModule i N') (g : N →ₗ[k] N') where
  /-- The map `Hf`. -/
  hom : P.obj ⟶ P'.obj
  isCellular : P.cells.IsCellular P'.cells hom
  π₀_comm : ∀ (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)]
    (x : N), P'.π₀Equiv V h (g x) = Additive.ofMul
      (Spectrum.homotopyGroupMap hom.hom.hom.f 0 V h (P.π₀Equiv V h x).toMul)

end LSmashStructure.EilenbergMacLaneSAlgebra

end CoordinateFree
