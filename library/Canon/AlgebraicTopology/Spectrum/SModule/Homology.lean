import Canon.AlgebraicTopology.Spectrum.HomotopySpectralObject
import Canon.AlgebraicTopology.Spectrum.SModule.RelativeFunctors
import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

universe w u v

open CategoryTheory Limits Opposite Module HomotopicalAlgebra

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

variable {R : L.SAlgebra} {S D : ℤ → R.Mod} (i : ∀ n, S n ⟶ D n)

/-- A *relative cell `R`-module* `(M, X)`: `M = colim M_j`, `M_0 = X`, `M_{j+1}` obtained from `M_j`
by attaching cells `i n` along a wedge of attaching maps (Mathlib's `RelativeCellComplex`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition III.2.5.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, before
Theorems 6.6 and 6.8 (CW, relative cell R-modules); §1 before Theorem 1.3 (skeleta); Malkiewich,
Spectra and stable homotopy theory, Proposition 2.6.11; Ullmann, Controlled Algebra for Simplicial
Rings and Algebraic K-theory, arXiv:1401.7852.
Catalogue: ht-def-cw-spectrum-r-module-analogue. -/
abbrev RelCellStructure {X M : R.Mod} (f : X ⟶ M) :=
  RelativeCellComplex.{w} (fun (_ : ℕ) (n : ℤ) => i n) f

/-- A *subcomplex* of a relative cell `R`-module `c` on `f : X ⟶ M`: a relative cell `R`-module on
`X ⟶ N` with `N ⟶ M` under `X`, and an injection of cells preserving stage and dimension along which
the cell inclusions agree.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition III.2.5.
See more: Miller, Lectures on Algebraic Topology, Definition 15.1; Brooke-Taylor, Products of CW
complexes, arXiv:1710.05296.
Catalogue: ht-def-cw-spectrum-r-module-analogue. -/
structure RelCellStructure.Subcomplex {X M : R.Mod} {f : X ⟶ M} (c : RelCellStructure.{w} i f) where
  /-- The `R`-module `N`. -/
  obj : R.Mod
  /-- The base map `X ⟶ N`. -/
  base : X ⟶ obj
  /-- The cell structure of `N` relative to `X`. -/
  str : RelCellStructure.{w} i base
  /-- The inclusion `N ⟶ M`. -/
  ι : obj ⟶ M
  base_ι : base ≫ ι = f
  /-- The cells of `N` as cells of `M`. -/
  cellMap : str.Cells ↪ c.Cells
  cellMap_j : ∀ γ, (cellMap γ).j = γ.j
  cellMap_i : ∀ γ, ((cellMap γ).i : ℤ) = γ.i
  cell_ι : ∀ γ, γ.ι ≫ ι = eqToHom (congrArg D (cellMap_i γ).symm) ≫ (cellMap γ).ι

variable {i} {X M : R.Mod} {f : X ⟶ M}

/-- `K` is the *`n`-skeleton* `M^n`: its cells are exactly the cells of dimension at most `n`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition III.2.5.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, before
Theorems 6.6 and 6.8 (CW, relative cell R-modules); §1 before Theorem 1.3 (skeleta); Malkiewich,
Spectra and stable homotopy theory, Proposition 2.6.11; Ullmann, Controlled Algebra for Simplicial
Rings and Algebraic K-theory, arXiv:1401.7852.
Catalogue: ht-def-cw-spectrum-r-module-analogue. -/
def RelCellStructure.Subcomplex.IsSkeleton {c : RelCellStructure.{w} i f} (K : c.Subcomplex)
    (n : ℤ) : Prop :=
  ∀ γ : c.Cells, γ ∈ Set.range K.cellMap ↔ (γ.i : ℤ) ≤ n

/-- A (relative) cell `R`-module is *CW* if the attaching map of every cell factors through a
subcomplex, which contains `X`, all of whose cells have lower dimension.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition III.2.5.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, before
Theorems 6.6 and 6.8 (CW, relative cell R-modules); §1 before Theorem 1.3 (skeleta); Malkiewich,
Spectra and stable homotopy theory, Proposition 2.6.11; Ullmann, Controlled Algebra for Simplicial
Rings and Algebraic K-theory, arXiv:1401.7852.
Catalogue: ht-def-cw-spectrum-r-module-analogue. -/
def RelCellStructure.IsCW (c : RelCellStructure.{w} i f) : Prop :=
  ∀ γ : c.Cells, ∃ K : c.Subcomplex, (∀ δ, ((K.cellMap δ).i : ℤ) < γ.i) ∧
    ∃ a : S γ.i ⟶ K.obj, a ≫ K.ι = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫
      (c.attachCells γ.j γ.hj).g₁ ≫ c.incl.app γ.j

/-- A map `g : M ⟶ M'` is *cellular* if `g(M^n) ⊂ M'^n` for all `n`: it maps every `n`-skeleton of
`M` into an `n`-skeleton of `M'`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition III.2.5.
See more: Miller, Lectures on Algebraic Topology, Definition 15.1; Brooke-Taylor, Products of CW
complexes, arXiv:1710.05296.
Catalogue: ht-def-cw-spectrum-r-module-analogue. -/
def RelCellStructure.IsCellular {X' M' : R.Mod} {f' : X' ⟶ M'} (c : RelCellStructure.{w} i f)
    (c' : RelCellStructure.{w} i f') (g : M ⟶ M') : Prop :=
  ∀ (n : ℤ) (K : c.Subcomplex), K.IsSkeleton n →
    ∃ (K' : c'.Subcomplex) (h : K.obj ⟶ K'.obj), K'.IsSkeleton n ∧ h ≫ K'.ι = K.ι ≫ g

variable {c : RelCellStructure.{w} i f}

/-- `P` is the *combinatorial intersection* `K ∩ K'`: its cells are those in both, and it is a
subcomplex of both.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.2.
See more: Miller, Lectures on Algebraic Topology, Remark 15.4.
Catalogue: ht-def-combinatorial-and-categorical-intersection-union-of-subcompl. -/
def RelCellStructure.Subcomplex.IsCombinatorialInter (K K' P : c.Subcomplex) : Prop :=
  Set.range P.cellMap = Set.range K.cellMap ∩ Set.range K'.cellMap ∧
    (∃ a : P.obj ⟶ K.obj, a ≫ K.ι = P.ι) ∧ ∃ b : P.obj ⟶ K'.obj, b ≫ K'.ι = P.ι

/-- `P` is the *combinatorial union* `K ∪ K'`: its cells are those in either, and it contains both.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.2.
See more: Miller, Lectures on Algebraic Topology, Remark 15.4.
Catalogue: ht-def-combinatorial-and-categorical-intersection-union-of-subcompl. -/
def RelCellStructure.Subcomplex.IsCombinatorialUnion (K K' P : c.Subcomplex) : Prop :=
  Set.range P.cellMap = Set.range K.cellMap ∪ Set.range K'.cellMap ∧
    (∃ a : K.obj ⟶ P.obj, a ≫ P.ι = K.ι) ∧ ∃ b : K'.obj ⟶ P.obj, b ≫ P.ι = K'.ι

/-- The *categorical intersection* of subcomplexes: the pullback of `K → M ← K'` in `𝓜_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.2.
See more: Miller, Lectures on Algebraic Topology, Remark 15.4.
Catalogue: ht-def-combinatorial-and-categorical-intersection-union-of-subcompl. -/
abbrev RelCellStructure.Subcomplex.catInter [HasPullbacks R.Mod] (K K' : c.Subcomplex) : R.Mod :=
  pullback K.ι K'.ι

/-- The *categorical union* of subcomplexes: the pushout of `K ← K ×_M K' → K'` in `𝓜_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.2.
See more: Miller, Lectures on Algebraic Topology, Remark 15.4.
Catalogue: ht-def-combinatorial-and-categorical-intersection-union-of-subcompl. -/
abbrev RelCellStructure.Subcomplex.catUnion [HasPullbacks R.Mod] [HasPushouts R.Mod]
    (K K' : c.Subcomplex) : R.Mod :=
  pushout (pullback.fst K.ι K'.ι) (pullback.snd K.ι K'.ι)

/-- A *CW structure* on an `R`-module `N`, with the filtration of `N` by its skeleta: `N` is built
from the zero module by attaching cells, an `n`-cell is the cone on a sphere module `S_R^{n-1}`,
the attaching maps of the `n`-cells land in cells of lower dimension, and the skeleta `N^n`, with
their inclusions into one another, form the filtration. -/
structure _root_.ComplementaryLemmas.SkeletalFiltration (N : R.Mod) where
  /-- The zero module. -/
  zero : R.Mod
  /-- It is initial. -/
  isInitial : IsInitial zero
  /-- The boundary of an `n`-cell. -/
  sphere : ℤ → R.Mod
  /-- An `n`-cell. -/
  disc : ℤ → R.Mod
  /-- The inclusion of the boundary in the cell. -/
  boundary : ∀ n, sphere n ⟶ disc n
  /-- The cells of `N`. -/
  cells : RelCellStructure.{v} boundary (isInitial.to N)
  /-- The `n`-cells are cones on sphere modules of dimension `n - 1`. -/
  exists_sphereCell : ∀ γ : cells.Cells, ∃ a, a.1 + 1 = (γ.i : ℤ) ∧
    Nonempty (Arrow.mk (boundary γ.i) ≅ Arrow.mk (L.sphereCell R a))
  /-- The cell structure is a CW structure. -/
  isCW : cells.IsCW
  /-- The skeleta `N^n`, with the inclusions `N^m → N^n` for `m ≤ n`. -/
  skeleton : ℤ ⥤ R.Mod
  /-- The inclusions `N^n → N`. -/
  incl : skeleton ⟶ (Functor.const ℤ).obj N
  /-- `N^n` is the `n`-skeleton of the cell structure. -/
  exists_isSkeleton : ∀ n, ∃ K : cells.Subcomplex, K.IsSkeleton n ∧
    ∃ e : K.obj ≅ skeleton.obj n, e.hom ≫ incl.app n = K.ι

variable (R) in
/-- `π : R → Hk` for a connective S-algebra `R`: a map of S-algebras to an S-algebra `Hk` with
`πₙHk = 0` for `n ≠ 0`, bijective on `π₀` (so `k = π₀R = π₀Hk`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Proposition IV.3.1.
See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, Theorem
4.3 and its proof (n = 0); Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy
theory; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
structure ZerothPostnikovSection where
  connective : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n < 0 →
    Subsingleton (R.carrier.obj.A.homotopyGroup n V h)
  /-- The S-algebra `Hk`. -/
  hk : L.SAlgebra
  /-- The map `π : R → Hk`. -/
  π : R.carrier.obj ⟶ hk.carrier.obj
  π_unit : R.unit ≫ π = hk.unit
  π_mul : R.mul ≫ π = (L.smash.map π).app _ ≫ (L.smash.obj hk.carrier.obj).map π ≫ hk.mul
  isEM : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
    Subsingleton (hk.carrier.obj.A.homotopyGroup n V h)
  bijective_π₀ : ∀ (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1),
    Function.Bijective (Spectrum.homotopyGroupMap π.f 0 V h)

namespace ZerothPostnikovSection

variable (P : ZerothPostnikovSection R)

/-- `Hk` as an `(R, R)`-bimodule through `π`: `r · x · r' = π(r) x π(r')`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
def hkBimod : R.Bimod R where
  toModuleSpectrum := ((restrictScalars P.π P.π_unit P.π_mul).obj (L.selfRModule P.hk)).obj
  ract := (rightModOfHom P.π P.π_unit P.π_mul).ract
  ract_assoc := (rightModOfHom P.π P.π_unit P.π_mul).ract_assoc
  ract_unit := (rightModOfHom P.π P.π_unit P.π_mul).ract_unit
  isSModule := P.hk.carrier.property
  comm := by
    change (L.assoc _ _ _).hom ≫ (L.smash.obj R.carrier.obj).map
        ((L.smash.obj P.hk.carrier.obj).map P.π ≫ P.hk.mul) ≫ (L.smash.map P.π).app _ ≫
          P.hk.mul = (L.smash.map ((L.smash.map P.π).app _ ≫ P.hk.mul)).app R.carrier.obj ≫
        (L.smash.obj P.hk.carrier.obj).map P.π ≫ P.hk.mul
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [(L.smash.map P.π).naturality_assoc, (L.smash.map P.π).naturality_assoc,
      ← reassoc_of% (L.assoc_naturality_left P.π P.hk.carrier.obj R.carrier.obj),
      ← reassoc_of% (L.assoc_naturality_right P.hk.carrier.obj P.hk.carrier.obj P.π),
      ← P.hk.mul_assoc, (L.smash.map P.hk.mul).naturality_assoc]

/-- An *Eilenberg–Mac Lane `Hk`-module* `Hj`: an `Hk`-module with `πₙ = 0` for `n ≠ 0` (`j = π₀`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
structure EMModule where
  /-- The `Hk`-module `Hj`. -/
  obj : P.hk.Mod
  isEM : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
    Subsingleton (Spectrum.homotopyGroup obj.obj.carrier.A n V h)

/-- A right *Eilenberg–Mac Lane `Hk`-module* `Hj′`: a right `Hk`-module with `πₙ = 0` for `n ≠ 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
structure EMRightModule where
  /-- The right `Hk`-module `Hj′`. -/
  obj : P.hk.RightMod
  isEM : ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
    Subsingleton (Spectrum.homotopyGroup obj.carrier.A n V h)

variable {P}

/-- `Hj` as an `R`-module: the pullback `π^* Hj` (restriction of scalars along `π`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
def EMModule.toRModule (j : P.EMModule) : R.Mod :=
  (restrictScalars P.π P.π_unit P.π_mul).obj j.obj

/-- `Hj′` as a right `R`-module along `π`: action `Hj′ ∧ R → Hj′ ∧ Hk → Hj′`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 78.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Malkiewich,
Spectra and stable homotopy theory, Example 2.2.2; Cohen, Bundles, Homotopy, and Manifolds, 10.9.
Catalogue: ht-con-eilenberg-mac-lane-module-spectrum-over-a-ring-spectrum. -/
def EMRightModule.toRightMod (j : P.EMRightModule) : R.RightMod where
  carrier := j.obj.carrier
  ract := (L.smash.obj j.obj.carrier).map P.π ≫ j.obj.ract
  ract_assoc := by
    have h1 := reassoc_of% (L.assoc_naturality_right j.obj.carrier P.hk.carrier.obj P.π)
    have h2 := reassoc_of% (L.assoc_naturality_middle j.obj.carrier P.π R.carrier.obj)
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      ← (L.smash.map j.obj.ract).naturality_assoc, j.obj.ract_assoc, h1, h2,
      ← Functor.map_comp_assoc (L.smash.obj j.obj.carrier) R.mul P.π, P.π_mul]
    simp only [Functor.map_comp, Category.assoc]
  ract_unit := by rw [← Functor.map_comp_assoc, P.π_unit, j.obj.ract_unit]
  isSModule := j.obj.isSModule

/-- *Ordinary homology* `H^R_n(M; j′) = (Hj′)^R_n(M) = πₙ(Hj′ ∧_R ΓM)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory.
Catalogue: ht-not-notation-for-ordinary-homology-and-cohomology-of-r-modules-w. -/
abbrev ordinaryHomology [HasCoequalizers 𝕃.Algebra] (j' : P.EMRightModule) (M : R.Mod)
    (Γ : CellApprox R M) (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) : Type v :=
  homology j'.toRightMod M Γ n V h

/-- *Ordinary cohomology* `H^n_R(M; j) = (Hj)^n_R(M) = π_{-n} F_R(ΓM, Hj)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory.
Catalogue: ht-not-notation-for-ordinary-homology-and-cohomology-of-r-modules-w. -/
abbrev ordinaryCohomology [HasEqualizers 𝕃.Algebra] (j : P.EMModule) (M : R.Mod)
    (Γ : CellApprox R M) (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) : Type v :=
  cohomology j.toRModule M Γ n V h

variable (P) in
/-- The map `N ≅ S ∧ N → R ∧ N → Hk ∧ N → Hk ∧_R N` (`λ⁻¹`, `η ∧ 1`, `π ∧ 1`, quotient): under
`N ≅ R ∧_R N`, the map `π ∧_R 1 : R ∧_R N → Hk ∧_R N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 80.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-hurewicz-homomorphism. -/
def hurewiczMap [HasCoequalizers 𝕃.Algebra] (N : R.Mod) :
    N.obj.carrier ⟶ relSmash (rightModOfHom P.π P.π_unit P.π_mul) N :=
  @inv _ _ _ _ (L.unitMap.app N.obj.carrier) (@id (IsIso _) N.property) ≫
    (L.smash.map R.unit).app _ ≫ (L.smash.map P.π).app _ ≫
      relSmashπ (rightModOfHom P.π P.π_unit P.π_mul) N

variable (P) in
/-- The *Hurewicz homomorphism* `h : πₙ(M) → H^R_n(M; k)`: `πₙ` of
`M ≃ ΓM ≅ R ∧_R ΓM → Hk ∧_R ΓM` (`π ∧ 1`), with `πₙ(M) ≅ πₙ(ΓM)` by the weak equivalence `γ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 80.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-hurewicz-homomorphism. -/
def hurewicz [HasCoequalizers 𝕃.Algebra] {M : R.Mod} (Γ : CellApprox R M) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ n + finrank ℝ V.1) : Spectrum.homotopyGroup M.obj.carrier.A n V h →
      homology (rightModOfHom P.π P.π_unit P.π_mul) M Γ n V h :=
  Spectrum.homotopyGroupMap (P.hurewiczMap Γ.obj).f n V h ∘
    (Equiv.ofBijective (Spectrum.homotopyGroupMap Γ.hom.hom.hom.f n V h) (by
      have key : ∀ (y : M.obj.carrier.A.obj.space V)
          (hxy : Γ.hom.hom.hom.f.hom.map V (Γ.obj.obj.carrier.A.obj.base V) = y),
          Function.Bijective (Prespectrum.Hom.mapHomotopyGroup Γ.hom.hom.hom.f.hom V
            (Fin (n + finrank ℝ V.1).toNat) (Γ.obj.obj.carrier.A.obj.base V) y hxy) := by
        rintro y rfl
        exact Γ.weq V _ _
      exact key _ (Γ.hom.hom.hom.f.hom.map_base V))).symm

/-- An isomorphism `πₙX ≅ πₘY`, computed at the level `V`: a bijection that respects the products
wherever both sets are groups. -/
abbrev _root_.ComplementaryLemmas.HomotopyGroupIso (X Y : Spectrum.{u, v} 𝕌) (n m : ℤ) (V : 𝕌)
    (h : 0 ≤ n + finrank ℝ V.1) (h' : 0 ≤ m + finrank ℝ V.1) : Type v :=
  {e : X.homotopyGroup n V h ≃ Y.homotopyGroup m V h' //
    ∀ [Fact (1 ≤ n + finrank ℝ V.1)] [Fact (1 ≤ m + finrank ℝ V.1)] x y, e (x * y) = e x * e y}

variable (P) in
/-- The *Atiyah–Hirzebruch spectral sequence* `E²_{p,q} = H^R_p(M; π_q E′) ⇒ E′^R_{p+q}(M)` of a
right `R`-module `E′` and a left `R`-module `M`: the spectral sequence of the exact couple that
`E′`-homology makes of the filtration of a CW approximation `ΓM` by its skeleta, together with the
identification of its second page.

In place of the exact couple stands a spectral object: the groups `E′^R_*(M^j, M^i)` of all pairs of
skeleta with the exact sequences of all triples. It fixes all pages and differentials. That the
spectral sequence exists is a standard theorem, and so is its convergence, which is no field here.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.93.
See more: Cohen, Bundles, Manifolds, and Homotopy; Rognes, Spectral Sequences, Definition 5.2.6; Miller,
Lectures on Algebraic Topology
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence. -/
structure AtiyahHirzebruch [HasCoequalizers 𝕃.Algebra] (E' : R.RightMod) (M : R.Mod)
    (Γ : CellApprox R M) where
  /-- The CW structure of `ΓM` and its filtration by skeleta. -/
  filtration : ComplementaryLemmas.SkeletalFiltration Γ.obj
  /-- The groups `E′^R_*(M^j, M^i)` of the pairs of skeleta, with their exact sequences. -/
  pairs : ComplementaryLemmas.HomotopySpectralObject
    (filtration.skeleton ⋙ ComplementaryLemmas.relativeSmash E' ⋙ 𝕃.forget)
  /-- The coefficient modules `Hπ_q E′`. -/
  coeff : ℤ → P.EMRightModule
  /-- `π₀(Hπ_q E′)` is the group `π_q E′`. -/
  coeff_π₀ : ∀ (q : ℤ) (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) (h' : 0 ≤ q + finrank ℝ V.1),
    Nonempty (ComplementaryLemmas.HomotopyGroupIso (coeff q).obj.carrier.A E'.carrier.A 0 q V h h')
  /-- `π₀(Hπ_q E′)` is `π_q E′` as a module over `k = π₀R`. The ring `k` acts through the
  endomorphisms of a cell approximation `ΓR` of `R`, so this is an isomorphism
  `H^R_0(R; π_q E′) ≅ E′^R_q(R)` that commutes with the maps induced by these endomorphisms. -/
  coeff_linear : ∀ (ΓR : CellApprox R (L.selfRModule R)) (q : ℤ) (V : 𝕌)
    (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) (h' : 0 ≤ q + finrank ℝ V.1),
    ∃ e : ComplementaryLemmas.HomotopyGroupIso (relSmash (coeff q).toRightMod ΓR.obj).A
        (relSmash E' ΓR.obj).A 0 q V h h',
      ∀ (a : ΓR.obj ⟶ ΓR.obj) (x : ordinaryHomology (coeff q) _ ΓR 0 V h),
        e.1 (Spectrum.homotopyGroupMap (relSmashMap (coeff q).toRightMod a).f 0 V h x) =
          Spectrum.homotopyGroupMap (relSmashMap E' a).f q V h' (e.1 x)
  /-- `E²_{p,q} ≅ H^R_p(M; π_q E′)`. -/
  e₂ : ∀ (p q : ℤ) (V : 𝕌) (h : 0 ≤ p + finrank ℝ V.1) [Fact (2 ≤ p + finrank ℝ V.1)],
    Nonempty (((pairs.obj.spectralSequence ComplementaryLemmas.filtrationCore).page 2).X (p, q) ≅
      ModuleCat.of ℤ (Additive (ordinaryHomology (coeff q) M Γ p V h)))

/-- The Atiyah–Hirzebruch spectral sequence as a homological spectral sequence, from its first page
on: `d^r` has bidegree `(-r, r - 1)`. -/
def AtiyahHirzebruch.ss [HasCoequalizers 𝕃.Algebra] {E' : R.RightMod} {M : R.Mod}
    {Γ : CellApprox R M} (A : P.AtiyahHirzebruch E' M Γ) :
    HomologicalSpectralSequence (ModuleCat.{v} ℤ) 1 :=
  A.pairs.obj.spectralSequence ComplementaryLemmas.filtrationCore

variable (P) in
/-- The *cohomological Atiyah–Hirzebruch spectral sequence*
`E₂^{p,q} = H^p_R(M; π_{-q} E) ⇒ E^{p+q}_R(M)` of left `R`-modules `E` and `M`: the spectral
sequence of the exact couple that `E`-cohomology makes of the filtration of a CW approximation `ΓM`
by its skeleta, together with the identification of its second page.

In place of the exact couple stands a spectral object: the groups `E_R^*(M^j, M^i)` of all pairs of
skeleta with the exact sequences of all triples. It fixes all pages and differentials. That the
spectral sequence exists is a standard theorem, and so is its convergence, which is no field here.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.93.
See more: Cohen, Bundles, Manifolds, and Homotopy; Rognes, Spectral Sequences, Definition 5.2.6; Miller,
Lectures on Algebraic Topology
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence. -/
structure CohomologicalAtiyahHirzebruch [HasEqualizers 𝕃.Algebra] (E M : R.Mod)
    (Γ : CellApprox R M) where
  /-- The CW structure of `ΓM` and its filtration by skeleta. -/
  filtration : ComplementaryLemmas.SkeletalFiltration Γ.obj
  /-- The groups `E_R^*(M^j, M^i)` of the pairs of skeleta, with their exact sequences: those of the
  tower of the `F_R(M^n, E)`. -/
  pairs : ComplementaryLemmas.HomotopySpectralObject ((orderDualEquivalence ℤ).functor ⋙
    filtration.skeleton.op ⋙ ComplementaryLemmas.relativeFunction E ⋙ 𝕃.forget)
  /-- The coefficient modules `Hπ_{-q} E`. -/
  coeff : ℤ → P.EMModule
  /-- `π₀(Hπ_{-q} E)` is the group `π_{-q} E`. -/
  coeff_π₀ : ∀ (q : ℤ) (V : 𝕌) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) (h' : 0 ≤ -q + finrank ℝ V.1),
    Nonempty (ComplementaryLemmas.HomotopyGroupIso (coeff q).obj.obj.carrier.A E.obj.carrier.A 0 (-q) V h
      h')
  /-- `π₀(Hπ_{-q} E)` is `π_{-q} E` as a module over `k = π₀R`. The ring `k` acts through the
  endomorphisms of a cell approximation `ΓR` of `R`, so this is an isomorphism
  `H_R^0(R; π_{-q} E) ≅ E_R^q(R)` that commutes with the maps induced by these endomorphisms. -/
  coeff_linear : ∀ (ΓR : CellApprox R (L.selfRModule R)) (q : ℤ) (V : 𝕌)
    (h : 0 ≤ -(0 : ℤ) + finrank ℝ V.1) (h' : 0 ≤ -q + finrank ℝ V.1),
    ∃ e : ComplementaryLemmas.HomotopyGroupIso (R.functionSModule ΓR.obj (coeff q).toRModule).A
        (R.functionSModule ΓR.obj E).A (-0) (-q) V h h',
      ∀ (a : ΓR.obj ⟶ ΓR.obj) (x : ordinaryCohomology (coeff q) _ ΓR 0 V h),
        e.1 (Spectrum.homotopyGroupMap
            ((ComplementaryLemmas.relativeFunction (coeff q).toRModule).map a.op).f (-0) V h x) =
          Spectrum.homotopyGroupMap ((ComplementaryLemmas.relativeFunction E).map a.op).f (-q) V h'
            (e.1 x)
  /-- `E₂^{p,q} ≅ H_R^p(M; π_{-q} E)`. -/
  e₂ : ∀ (p q : ℤ) (V : 𝕌) (h : 0 ≤ -p + finrank ℝ V.1) [Fact (2 ≤ -p + finrank ℝ V.1)],
    Nonempty (((pairs.obj.spectralSequence ComplementaryLemmas.Tower.towerCore).page 2).X (p, q) ≅
      ModuleCat.of ℤ (Additive (ordinaryCohomology (coeff q) M Γ p V h)))

/-- The cohomological Atiyah–Hirzebruch spectral sequence as a cohomological spectral sequence, from
its first page on: `d_r` has bidegree `(r, 1 - r)`. -/
def CohomologicalAtiyahHirzebruch.ss [HasEqualizers 𝕃.Algebra] {E M : R.Mod}
    {Γ : CellApprox R M} (A : P.CohomologicalAtiyahHirzebruch E M Γ) :
    CohomologicalSpectralSequence (ModuleCat.{v} ℤ) 1 :=
  A.pairs.obj.spectralSequence ComplementaryLemmas.Tower.towerCore

end ZerothPostnikovSection

end LSmashStructure.SAlgebra

end CoordinateFree
