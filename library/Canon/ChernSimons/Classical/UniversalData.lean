/-
Universal connections with a cochain refinement of a level.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.DifferentialForm
import Canon.Manifold.FundamentalCycle
import Canon.Topology.ClassifyingMap

/-!
# Universal connections with a cochain refinement of a level

Freed's classical Chern–Simons theory with gauge group a compact Lie group `G` starts from a
level `λ ∈ H⁴(BG; ℤ)` and two kinds of universal data: a bundle with connection from which every
connection over a manifold of dimension at most four is pulled back, uniquely up to homotopy in
dimension at most three, and a cochain refinement of `λ` on its base.

## Main definitions

* `PrincipalBundle.connectionMaps`: the bundle maps that pull a connection back to a given one.
* `PrincipalBundle.IsConnectionFamily`: families of such maps with a parameter manifold.
* `ChernSimons.IsFormOfLevel`: the invariant form whose Chern–Weil class is the level.
* `ChernSimons.UniversalData`: the universal data.
-/

open Bundle MulOpposite CategoryTheory Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
  (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)

/-- The bundle maps from `(Q, A)` to `(P, Θ)`: the smooth maps `F : Q → P` of total spaces that
commute with the action of the group and satisfy `A = F^*Θ`. For `P` with a universal connection
they are the classifying maps of the connection `A`, the set `C_A`. Every connection has such a map
to the frame bundle of `ℓ²` (`ChernSimons.Universal.connectionMaps_frameBundle_nonempty`). A smooth
map of total spaces that commutes with the group pulls a connection back to exactly one connection,
and so lies in one of these sets (`PrincipalBundle.existsUnique_mem_connectionMaps`); those over a
diffeomorphism of the bases have inverses (`PrincipalBundle.exists_inverse_mem_connectionMaps`).

See more: freed-classical-chern-simons p.8
See more: freed-classical-chern-simons p.12
See more: freed-quinn-finite-gauge-group p.6
Convention: the bundle maps of p.8, over any map of bases as a classifying map must be, with the law on connections of p.12, whose morphisms are the case over the identity; `Θ` and `A` may be any one-forms, connections being the case meant; for a discrete group the law holds of every bundle map. -/
def connectionMaps : Set (Q.E → P.E) :=
  {F | ContMDiff IQ IP ∞ F ∧ (∀ (g : G) q, F (op g • q) = op g • F q) ∧
    ∀ q, Θ (F q) ∘L mfderiv IQ IP F q = A q}

/-- A family `K : X × Q → P` of bundle maps with parameter manifold `X` that pulls `Θ` back to
`pr^*A`, the connection on `X × Q` with no component along `X`: it is a classifying map of that
connection. That connection is the only one with no component along `X` that is `A` on every slice,
and the families are exactly its classifying maps:
`PrincipalBundle.exists_connection_isConnectionFamily_iff`. For `X = ℝ` this is the connection of
the constant path at `A`; the slices are then a path in `C_A`, moving in directions that `Θ`
annihilates, and for the circle a loop. A smooth map `K` is such a family exactly when its slices
lie in `C_A` and move in directions that `Θ` annihilates
(`PrincipalBundle.isConnectionFamily_iff_slice`), and for a discrete group exactly when it commutes
with the action (`PrincipalBundle.isConnectionFamily_iff_of_subsingleton`).

See more: freed-classical-chern-simons p.23
See more: freed-classical-chern-simons p.21
See more: freed-quinn-finite-gauge-group p.6
Convention: a path at a fixed connection is one bundle map of `X × Q` pulling `Θ` back to the connection of the constant path, which has no component along `X`; maps that are classifying only slice by slice may turn the fibres, and their loops need not have phase one; for a discrete group and `X = ℝ` these are Freed–Quinn's homotopies, for all real parameters. -/
def IsConnectionFamily (K : X × Q.E → P.E) : Prop :=
  ContMDiff (IX.prod IQ) IP ∞ K ∧ (∀ (g : G) x q, K (x, op g • q) = op g • K (x, q)) ∧
    ∀ z, Θ (K z) ∘L mfderiv (IX.prod IQ) IP K z =
      A z.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd z

end PrincipalBundle

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] (ξ : EG → BG)

/-- The invariant symmetric bilinear form `⟨·,·⟩` on the Lie algebra whose Chern–Weil class is
the real image of the class `λ ∈ H⁴(BG; ℤ)`: the Chern–Weil homomorphism to `H⁴(BG; ℝ)` takes it to
this image, by `ChernSimons.isFormOfLevel_iff_chernWeilClass_eq`; that homomorphism is characterised
by `ChernSimons.chainIntegral_eq_chernWeilClass`. The definition says so by periods: for every
connection on a principal bundle over a closed oriented four-manifold, every four-form `Ω` on the
base that pulls back to `⟨F ∧ F⟩`, every classifying map `γ` and every fundamental cycle `z`, the
period of `Ω` on `z` is the value of `λ` on `γ_* z`.

See more: freed-classical-chern-simons p.4
See more: hopkins-singer-quadratic-functions p.27
Convention: real classes of degree four on `BG` are compared through their values on closed oriented four-manifolds, which span the rational homology; `⟨F ∧ F⟩` is `LieGroup.invariantForms.chernWeilForm`. -/
def IsFormOfLevel (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4)
    (pol : LieGroup.InvariantQuadraticForm I G) : Prop :=
  IsUniversalPrincipalBundle G ξ ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
      [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X] (o : Manifold.Orientation (𝓡 4) X)
      {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
      (IP : ModelWithCorners ℝ EP HP) (P : PrincipalBundle.{0} G X) [ChartedSpace HP P.E]
      [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡 4) I IP)
      (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G),
      P.IsConnection I IP hP Θ →
      ∀ Ω : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ,
        Manifold.pullback IP (𝓡 4) P.proj Ω =
          LieGroup.invariantForms.chernWeilForm I IP pol Θ →
      ∀ γ : C(X, BG),
        letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
        IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ →
      ∀ z : Manifold.SmoothSimplex (𝓡 4) X 4 →₀ ℤ,
        Manifold.IsFundamentalCycle o (Manifold.toSingularChain 4 z) →
      ∀ α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ 4,
        (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) = lam →
          Manifold.chainIntegral (𝓡 4) Ω z =
            ((z.sum fun σ m => m * AlgebraicTopology.singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular :
              ℤ) : ℝ)

/-- A model space has dimension at most `n`. -/
def HasDimensionAtMost (EX : Type) [NormedAddCommGroup EX] [NormedSpace ℝ EX] (n : ℕ) : Prop :=
  Module.finrank ℝ EX ≤ n

/-- The universal data of classical Chern–Simons theory at the level `λ`: a smooth principal
`G`-bundle `E → B` over a manifold, of finite or infinite dimension, with a connection `Θ` from
which every connection over a manifold of dimension at most four, possibly with boundary or
corners, is pulled back, uniquely up to homotopy in dimension at most three; an integral
four-cocycle `c` on `B` whose class is the image of `λ` under a classifying map of `E`; and a real
three-cochain `h` with `δh = ω - c`, where `ω` is the Chern–Weil form of the real image of `λ` at
`Θ`. The invariant form of `ω` is the one that the Chern–Weil homomorphism takes to the real image
of `λ` (`ChernSimons.isFormOfLevel_iff_chernWeilClass_eq`). They exist for every universal bundle
and every level: `ChernSimons.Universal.nonempty_universalData`. A homotopy is defined for all real
parameters and read on `[0, 1]`, which loses nothing
(`PrincipalBundle.exists_isConnectionFamily_iff_unitInterval`). Any two universal data of one level
give a connection over a closed oriented three-manifold the same Chern–Simons invariant
(`ChernSimons.UniversalData.isClosedActionValue_iff`).

Convention: `G` is compact; `B` is a smooth manifold, maybe infinite-dimensional (finite approximations are the special case), classifying up to dimension 4, with classifying maps homotopic through such maps up to dimension 3; manifolds are Hausdorff, second countable, maybe with corners; cochains are smooth. 

See more: hopkins-singer-quadratic-functions p.27
See more: standard textbooks
See more: freed-classical-chern-simons p.4 -/
structure UniversalData (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) where
  /-- The group is compact. -/
  [compactSpaceG : CompactSpace G]
  /-- The model space of the base. -/
  EB : Type
  /-- The chart space of the base. -/
  HB : Type
  [normedAddCommGroupEB : NormedAddCommGroup EB]
  [normedSpaceEB : NormedSpace ℝ EB]
  [topologicalSpaceHB : TopologicalSpace HB]
  /-- The model of the base. -/
  IB : ModelWithCorners ℝ EB HB
  /-- The base. -/
  B : Type
  [topologicalSpaceB : TopologicalSpace B]
  [t2SpaceB : T2Space B]
  [secondCountableB : SecondCountableTopology B]
  [chartedSpaceB : ChartedSpace HB B]
  [isManifoldB : IsManifold IB ∞ B]
  /-- The universal bundle. -/
  bundle : PrincipalBundle.{0} G B
  /-- The model space of the total space. -/
  EP : Type
  /-- The chart space of the total space. -/
  HP : Type
  [normedAddCommGroupEP : NormedAddCommGroup EP]
  [normedSpaceEP : NormedSpace ℝ EP]
  [topologicalSpaceHP : TopologicalSpace HP]
  /-- The model of the total space. -/
  IP : ModelWithCorners ℝ EP HP
  [chartedSpaceE : ChartedSpace HP bundle.E]
  [isManifoldE : IsManifold IP ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth IB I IP
  /-- The universal connection. -/
  connection : ∀ p : bundle.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G
  /-- It is a connection. -/
  isConnection : bundle.IsConnection I IP isSmooth connection
  /-- Every connection over a manifold of dimension at most four is pulled back. -/
  exists_connectionMap : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [FiniteDimensional ℝ EX] [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
    [IsManifold IX ∞ X],
    HasDimensionAtMost EX 4 → ∀ {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X)
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX I IQ)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
      Q.IsConnection I IQ hQ A → (PrincipalBundle.connectionMaps connection A).Nonempty
  /-- Over a manifold of dimension at most three two such maps are homotopic through such maps. -/
  exists_homotopy : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [FiniteDimensional ℝ EX] [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
    [IsManifold IX ∞ X],
    HasDimensionAtMost EX 3 → ∀ {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X)
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX I IQ)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
      Q.IsConnection I IQ hQ A →
      ∀ F₀ ∈ PrincipalBundle.connectionMaps connection A,
      ∀ F₁ ∈ PrincipalBundle.connectionMaps connection A,
        ∃ K : ℝ × Q.E → bundle.E,
          PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) connection A K ∧
            (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q
  /-- The invariant form of the level. -/
  form : LieGroup.InvariantQuadraticForm I G
  /-- Its Chern–Weil class is the real image of the level. -/
  isFormOfLevel : IsFormOfLevel I G ξ lam form
  /-- The Chern–Weil four-form of the connection, on the base. -/
  chernWeilForm : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ
  /-- It is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm IB chernWeilForm
  /-- It pulls back to the Chern–Weil form of the connection. -/
  pullback_chernWeilForm : Manifold.pullback IP IB bundle.proj chernWeilForm =
    LieGroup.invariantForms.chernWeilForm I IP form connection
  /-- The integral four-cocycle. -/
  cocycle : Manifold.smoothCocycles IB B 3
  /-- Its class is the image of the level under a classifying map. -/
  cocycle_class : ∃ γ : C(B, BG),
    (letI : MulAction G bundle.E := MulAction.compHom bundle.E (MulEquiv.inv' G).toMonoidHom
     IsPrincipalBundle.IsClassifyingMap G ξ bundle.proj γ) ∧
      ∃ α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ 4,
        (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) = lam ∧
          cocycle.1 - Finsupp.linearCombination ℤ (fun σ : Manifold.SmoothSimplex IB B 4 =>
              AlgebraicTopology.singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular) ∈
            Manifold.smoothCoboundaries IB B 3
  /-- The real three-cochain. -/
  cochain : (Manifold.SmoothSimplex IB B 3 →₀ ℤ) →+ ℝ
  /-- Its coboundary is the form less the cocycle. -/
  cochain_boundary : ∀ C : Manifold.SmoothSimplex IB B 4 →₀ ℤ,
    cochain (Manifold.chainBoundary 3 C) =
      Manifold.chainIntegral IB chernWeilForm C - (cocycle.1 C : ℝ)

namespace UniversalData

variable {I G ξ} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : UniversalData I G ξ lam)

instance : NormedAddCommGroup D.EB := D.normedAddCommGroupEB

instance : NormedSpace ℝ D.EB := D.normedSpaceEB

instance : TopologicalSpace D.HB := D.topologicalSpaceHB

instance : TopologicalSpace D.B := D.topologicalSpaceB

instance : T2Space D.B := D.t2SpaceB

instance : SecondCountableTopology D.B := D.secondCountableB

instance : ChartedSpace D.HB D.B := D.chartedSpaceB

instance : IsManifold D.IB ∞ D.B := D.isManifoldB

instance : NormedAddCommGroup D.EP := D.normedAddCommGroupEP

instance : NormedSpace ℝ D.EP := D.normedSpaceEP

instance : TopologicalSpace D.HP := D.topologicalSpaceHP

instance : ChartedSpace D.HP D.bundle.E := D.chartedSpaceE

instance : IsManifold D.IP ∞ D.bundle.E := D.isManifoldE

end UniversalData

end ChernSimons
