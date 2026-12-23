/-
Correlators of oriented world sheets.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.DefectTQFT.RT.Theory

/-!
# Correlators of oriented world sheets

The connecting manifold of a world sheet with the ribbon graph of the construction of Fuchs,
Runkel and Schweigert is a decorated cobordism from the empty surface to the double, of weight
zero.  Its vector in a Reshetikhin–Turaev theory is the correlator.

## Main definitions

* `DefectTQFT.FRS.IsFRSCobordism D M`: the cobordism is the connecting manifold with a ribbon
  graph of the construction.
* `DefectTQFT.FRS.IsCorrelator Z D x`: the vector `x` is a correlator in the theory `Z`.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

section

universe w

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The ribbon points of a network inside the region `t² < h`: each with a positive multiple of
its velocity, a framing vector up to positive multiples and multiples of the velocity, and its
colour. -/
def Network.strandFigure (N : Network X) (h : X.carrier → ℝ) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 ^ 2 < h (N.strand r s).1 ∧
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨N.strand r s, a • curveVelocity (N.strand r) s,
        b • N.framing r s + c • curveVelocity (N.strand r) s, N.colouring.ribbon r⟩}

/-- The coupons of a network in the slice `t = 0`, each with all its parametrisations. -/
def Network.couponFigure (N : Network X) :
    Set ((RibbonGraphB.unitSquare → X.carrier × ℝ) × Arrow C) :=
  {w | ∃ c, w.2 = Arrow.mk (N.colouring.coupon c) ∧
    RibbonGraphB.IsSameCoupon (fun q => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))) w.1}

/-- The decorated cobordism `M` from the empty surface to the double is the connecting manifold
of the world sheet with a ribbon graph of the construction: it has weight `0`, and an
identification of its manifold with the connecting manifold carries its graph to a network made
by the prescription.

See more: ffrs-tft-construction-rcft p.54 ; ffrs-tft-construction-rcft p.53
Convention: oriented sheets, `or₂(X)` at every vertex: the source's oriented case, the unoriented one asking for a Jandl algebra; the graph is compared as a figure in `X × ℝ`, off the double; the choices are not recorded, `existsUnique_correlator` showing them harmless. -/
def IsFRSCobordism (D : Double X)
    (M : DecoratedCobordism DecoratedSurface.empty D.surface) : Prop :=
  M.weight = 0 ∧ ∃ (e : M.toBordismB.carrier → X.carrier × ℝ) (N : Network X),
    D.IsConnectingManifold M.toBordismB e ∧ N.IsFRS D ∧
    (fun z => (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' M.graph.figure.1 =
      N.strandFigure D.height ∧
    (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = N.couponFigure

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- The vector `x` is `map M 1` for a cobordism `M` of the construction. -/
def IsCorrelatorVector (D : Double X) (x : obj D.surface) : Prop :=
  ∃ M, IsFRSCobordism D M ∧ fillingVector map unit M = x

/-- The vector `x` in the space of the double is a correlator `C(X) = Z(M_X)(1)` of the world
sheet in the Reshetikhin–Turaev theory `Z`, for some choices in the construction of the ribbon
graph.

See more: ffrs-tft-construction-rcft p.51 ; ffrs-tft-construction-rcft p.56
Convention: `Z` is the Reshetikhin–Turaev theory of `(C, θ, D)`, one up to isomorphism, naming the twist and root of the dimension which the source fixes with `C`; a relation, all choices giving one vector by `existsUnique_correlator`; any Frobenius `A`, that theorem asks for special symmetric. -/
def IsCorrelator {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) (D : Double X)
    (x : Z.obj D.surface) : Prop :=
  IsCorrelatorVector Z.map Z.unit D x

end DefectTQFT.FRS

end
