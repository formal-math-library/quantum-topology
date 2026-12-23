import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.ClassicalLanglands.DModule.TopForm
import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.LanglandsSatake.Torus.Convolution
import Canon.LanglandsSatake.Torus.PointDivisor
import Canon.LanglandsStatement.Satake.Torus
import Canon.LanglandsStatement.TorusDivisor
import Mathlib.Algebra.DirectSum.Module
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.DFinsupp.Module

/-!
# Fusion products on the Grassmannian of a torus

Let `T` be a torus over `k` and `X` a smooth connected curve.  A rational point of the
Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` is a pair of points of `X` with a torsor trivialised
away from them.  Those with `a` over the first and `b` over the second of two different points of
the curve form a stratum, whose closure is a copy of `X²`.  The fusion product of `A` and `B`
extends their exterior product from the pairs of different points: it is constant with stalk
`A_a ⊗ B_b` on each of these closures, and over two equal points it is the convolution.

## Main definitions

* `LanglandsStatement.HasLoopClassAt`: the point of `Gr_T` of a trivialised torsor at a point.
* `LanglandsStatement.horizontalFunctions`: the functions killed by all vector fields.
* `LanglandsStatement.IsFusionSection`: the factorisation isomorphism on a section over `X²`.
* `LanglandsStatement.exchangeGrassmannian`: the involution exchanging the two points of the curve.
* `LanglandsStatement.exchangeSection`: this involution on sections over `X²`.
* `LanglandsStatement.IsFusionProductSection`: the sections of the fusion product of two objects.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits

namespace LanglandsStatement

open scoped Classical
open DerivedGeometry ClassicalLanglands AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A loop in the torus, as a map from the punctured disc. -/
def loopMap (g : LoopGroup k (AddMonoidAlgebra k M) k) :
    puncturedDiscOver k k ⟶ torusScheme k M :=
  Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k) g.val

variable {X : Over (Spec (CommRingCat.of k))}

/-- The torsor `a` trivialised on `U` has the point `y` of `Gr_T` at the rational point `p`: for a
uniformiser at `p` the torsor has a section `e` on the disc, on the punctured disc `e` is the
trivialisation times a loop `g`, and `y` is the class of `g`. If `U` is not empty there is exactly
one such point (`LanglandsSatake.existsUnique_hasLoopClassAt`).

See more: zhu-intro-affine-grassmannians p.14 -/
def HasLoopClassAt {U : X.left.Opens}
    (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (y : TorusGrassmannianPoints k M) : Prop :=
  ∃ (t : X.left.presheaf.stalk (ratPointImage p)) (ht : IsUniformizerAt p t)
    (e : discOver k k ⟶ a.torsor.tot)
    (q : puncturedDiscOver k k ⟶ Over.mk (U.ι ≫ X.hom))
    (g : LoopGroup k (AddMonoidAlgebra k M) k),
    e ≫ a.torsor.proj = discMap ht ∧
      q ≫ openInclusion U = puncturedDiscInclusion k k ≫ discMap ht ∧
      puncturedDiscInclusion k k ≫ e = lift (q ≫ a.triv) (loopMap g) ≫ a.torsor.act ∧
      Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k g) = y

section Horizontal

attribute [local instance] sectionsAlgebra

variable (X)

/-- The horizontal functions: the functions on `X` killed by every vector field on every open.

See more: standard textbooks -/
def horizontalFunctions : Submodule k Γ(X.left, ⊤) :=
  ⨅ (U : X.left.Opens), ⨅ (θ : vectorFields X U),
    LinearMap.ker (vectorFieldApply θ ∘ₗ (restrictSections X (le_top : U ≤ ⊤)).toLinearMap)

end Horizontal

/-- The inverse image of a class of torsors on `X × T` trivialised off the graphs of a tuple, on
the copy of `X` over a rational point of `T`. -/
def fibreClass {I : Type u} [Finite I] [IsSeparated X.hom] {T : Over (Spec (CommRingCat.of k))}
    {x : T ⟶ power X I}
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x)))
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T) :
    TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs x)) :=
  c.pullbackOpen (lift (𝟙 X) (toUnit X ≫ z)) le_rfl

/-- The factorisation isomorphism takes the section `s` over `X²` of the Beilinson–Drinfeld
Grassmannian of a torus to the pair `(a, b)` of points of `Gr_T`: over each pair `(x₁, x₂)` of
different points of `X` the torsor has the point `a` at `x₁` and the point `b` at `x₂`.

See more: zhu-intro-affine-grassmannians p.44
Convention: the page identifies the fibres over pairs of different points with `Gr × Gr`; a section with prescribed values `a`, `b` in them is named here for a torus, and the page does not name it. `X` is any separated scheme over `k`, a smooth connected curve in the source; the values are asked at the rational points of `X²`, which are its closed points when `X` is of finite type, as `k` is algebraically closed. -/
def IsFusionSection [IsAlgClosed k] [IsSeparated X.hom] (a b : TorusGrassmannianPoints k M)
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) : Prop :=
  ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
    coord z ⟨false⟩ ≠ coord z ⟨true⟩ →
      ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧
        HasLoopClassAt r (coord z ⟨false⟩) a ∧ HasLoopClassAt r (coord z ⟨true⟩) b

variable (X) in
/-- The exchange `(x₁, x₂) ↦ (x₂, x₁)` of the square of `X`. -/
def exchangePair : power X (ULift.{u} Bool) ⟶ power X (ULift.{u} Bool) :=
  powerMap X fun i => ⟨!i.down⟩

/-- The exchange of the square sends the complement of the two graphs into itself. -/
theorem offGraphs_le_exchangePair [IsSeparated X.hom] :
    offGraphs (𝟙 (power X (ULift.{u} Bool))) ≤
      (X ◁ exchangePair X).left ⁻¹ᵁ offGraphs (𝟙 (power X (ULift.{u} Bool))) :=
  calc offGraphs (𝟙 (power X (ULift.{u} Bool)))
      ≤ offGraphs (𝟙 _ ≫ exchangePair X) := offGraphs_le_powerMap _ _
    _ = offGraphs (exchangePair X ≫ 𝟙 _) := by rw [Category.id_comp, Category.comp_id]
    _ ≤ _ := offGraphs_comp_le _ _

/-- The involution `Δ_σ` of the Beilinson–Drinfeld Grassmannian over `X²` given by the exchange
`σ` of the two points, on sections over `X²`: the torsor and its trivialisation are pulled back
along `σ`, the union of the two graphs being the same.  It carries a section through `a` and `b`
to one through `b` and `a`.

See more: zhu-intro-affine-grassmannians p.44
Convention: the page has an automorphism of the whole Grassmannian over `X²` lying over `σ`; on all points it is `BeilinsonDrinfeld.diagonal` of the exchange, and this notion is its effect `s ↦ Δ_σ ∘ s ∘ σ` on sections over `X²`, all that fusion for a torus uses. -/
def exchangeSection [IsSeparated X.hom]
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))) :=
  s.pullbackOpen (X ◁ exchangePair X) offGraphs_le_exchangePair

section FusionProduct

open LanglandsSatake.Torus Topology DirectSum

attribute [local instance] zariskiTopologyPoints

variable [IsSeparated X.hom]

/-- The exchange of two indices is surjective. -/
theorem exchangeIndex_surjective :
    Function.Surjective fun i : ULift.{u} Bool => (⟨!i.down⟩ : ULift.{u} Bool) :=
  fun i => ⟨⟨!i.down⟩, by simp⟩

/-- The diagonal map of the exchange of two indices is its own inverse. -/
theorem diagonal_exchange_comp_self (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    diagonal X G (ULift.{u} Bool) exchangeIndex_surjective ≫
      diagonal X G (ULift.{u} Bool) exchangeIndex_surjective = 𝟙 _ := by
  ext R a
  refine Point.ext_of_pullbackOpen (power_hom_ext fun i => ?_) ?_
  · exact (coord_comp_powerMap _ _ i).trans ((coord_comp_powerMap _ _ _).trans (by simp))
  · refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
    refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
    exact (TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _).trans
      (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

variable (X) in
/-- The **involution** `Δ(σ)` of the Beilinson–Drinfeld Grassmannian over `X²`, for the exchange `σ`
of the two points of `X`: `(x₁, x₂, E, β)` goes to `(x₂, x₁, E, β)`.

See more: zhu-intro-affine-grassmannians p.40, zhu-intro-affine-grassmannians p.74 -/
def exchangeGrassmannian (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    grassmannian X G (ULift.{u} Bool) ≅ grassmannian X G (ULift.{u} Bool) where
  hom := diagonal X G (ULift.{u} Bool) (φ := fun i => ⟨!i.down⟩) exchangeIndex_surjective
  inv := diagonal X G (ULift.{u} Bool) (φ := fun i => ⟨!i.down⟩) exchangeIndex_surjective
  hom_inv_id := diagonal_exchange_comp_self G
  inv_hom_id := diagonal_exchange_comp_self G

variable (M X) in
/-- A rational point of the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` of the torus: two rational
points `x₁`, `x₂` of `X` and a torsor on `X` trivialised away from them. -/
abbrev PairPoint : Type (u + 1) :=
  (grassmannian X (torusScheme k M) (ULift.{u} Bool)).obj (CommAlgCat.of k k)

/-- The two points of the curve over which a point of `Gr_{T,X²}` lies. -/
def PairPoint.coordinate (y : PairPoint M X) (i : Bool) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
  coord (algebraPoint k ≫ Point.x y) ⟨i⟩

/-- The image of a rational point of `Gr_{T,X²}` under the involution `Δ(σ)`. -/
def PairPoint.exchange (y : PairPoint M X) : PairPoint M X :=
  (exchangeGrassmannian X (torusScheme k M)).hom.app (CommAlgCat.of k k) y

/-- The points of `Gr_{T,X²}` over two different points of the curve which the factorisation
isomorphism takes to `(a, b)`: they lie on a section over `X²` which it takes to `(a, b)`. -/
def pairStratum [IsAlgClosed k] (a b : TorusGrassmannianPoints k M) : Set (PairPoint M X) :=
  {y | y.coordinate false ≠ y.coordinate true ∧
    ∃ s, IsFusionSection a b s ∧ Point.map (Point.x y) ⟨𝟙 _, s⟩ = y}

/-- The tensor product `H^*(A) ⊗ H^*(B)` of the cohomology of two objects of the Satake category
of a torus, as the sum of `A_a ⊗ B_b` over all pairs `(a, b)` of points of `Gr_T`. -/
abbrev pairCohomology (A B : TorusSatakeCat k M) : Type u :=
  ⨁ p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M,
    ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k)

/-- A family `f` of vectors, one for each rational point of `Gr_{T,X²}`, is over `V` a **section of
the fusion product** of `A` and `B`, the D-module on `Gr_{T,X²}` which extends their exterior
product from the pairs of different points of the curve `X`.  In characteristic zero these sections
are the solutions of the intermediate extension `j_!*` of the exterior product, its maps to the
structure sheaf (`LanglandsStatement.exists_iso_forall_isFusionProductSection_iff`).  The exterior
product is constant, with stalk `A_a ⊗ B_b`, on the points with `a` over the first and `b` over the
second point of the curve, and so is its extension on their closure.  Hence near each point of `V`
there is one vector `v` in the sum of all `A_a ⊗ B_b` such that `f z` consists of the components of
`v` at the pairs `(a, b)` for which `z` lies in that closure.

See more: beilinson-drinfeld-hitchin p.208, zhu-intro-affine-grassmannians p.72, zhu-intro-affine-grassmannians p.74
Convention: `A` and `B` stand for their D-modules on `Gr_{T,X}`. Each closure is a copy of `X²`, so the minimal extension of a constant D-module from `X² − Δ` is constant. The fusion product is given by its horizontal sections for the Zariski topology on rational points, with no shift. -/
def IsFusionProductSection [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left] (A B : TorusSatakeCat k M) (f : PairPoint M X → pairCohomology A B)
    (V : Set (PairPoint M X)) : Prop :=
  ∀ y ∈ V, ∃ v : pairCohomology A B, ∀ᶠ z in 𝓝 y,
    f z = v.filter fun p => z ∈ closure (pairStratum p.1 p.2)

/-- The exchange `v ⊗ w ↦ w ⊗ v` of `H^*(A) ⊗ H^*(B)`, with no sign. -/
def exchangeFactors (A B : TorusSatakeCat k M) : pairCohomology A B →ₗ[k] pairCohomology B A :=
  toModule k _ _ fun p => lof k _ (fun q : TorusGrassmannianPoints k M × _ =>
    ((stalks k M).obj B q.1 ⊗ (stalks k M).obj A q.2 : ModuleCat.{u} k)) p.swap ∘ₗ
      (β_ ((stalks k M).obj A p.1) ((stalks k M).obj B p.2)).hom.hom

/-- The isomorphism `H^*(A) ⊗ H^*(B) ≅ H^*(A ⋆ B)`: the summand `A_a ⊗ B_b` goes to its place in
the stalk of the convolution at `a + b`. -/
def pairToConvolution (A B : TorusSatakeCat k M) :
    pairCohomology A B →ₗ[k] TorusSatakeCat.deRhamCohomology.obj (convolve A B) :=
  toModule k _ _ fun p =>
    (ιConvolution ((stalks k M).obj A) ((stalks k M).obj B) (TwistedPoints.ofPair p.1 p.2)
      (TwistedPoints.basePoint_ofPair _ _) (TwistedPoints.fibrePoint_ofPair _ _) (p.1 + p.2)
      (TwistedPoints.convolutionMap_ofPair _ _) ≫ (stalksConvolveIso A B).inv (p.1 + p.2) ≫
      Sigma.ι ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
        (p.1 + p.2)).hom

end FusionProduct

end LanglandsStatement
