import Canon.DGGPR.StateSpace.Witnesses.Pairings
import Canon.Lemmas.DGGPR.Bichrome.LineValue
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.FurtherNotions.DualGraph.CouponCount

/-!
# State spaces of rational lines

For the integral `1` and `D = δ = 1` the values of closed bichrome cobordisms of rational lines are
the products of the scalars of their coupons, so all pairings are multiples of this product.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe v u

namespace DGGPR.StateSpaceTest

/-- The coupons of a composite are those of its parts. -/
theorem finprod_patches_of_isGluing {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RightRigidCategory K] {R S T : DecoratedSurface K} {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism R T} (h : M.IsGluing N X) {A : Type*}
    [CommMonoid A] (m : Arrow K → A) :
    ∏ᶠ s ∈ patches X.graph.figure.2, m s.2 = (∏ᶠ s ∈ patches M.graph.figure.2, m s.2) *
      ∏ᶠ s ∈ patches N.graph.figure.2, m s.2 := by
  obtain ⟨j₁, j₂, hg, -, -, hfig, -⟩ := h
  have hX : patches X.graph.figure.2 =
      (fun s : Set M.toBordismB.carrier × Arrow K => (j₁ '' s.1, s.2)) '' patches M.graph.figure.2 ∪
        (fun s : Set N.toBordismB.carrier × Arrow K => (j₂ '' s.1, s.2)) ''
          patches N.graph.figure.2 := by
    rw [hfig, ← patches_comp, ← patches_comp]
    exact image_union _ _ _
  have hM := (FurtherNotions.DualGraph.finprod_patches_graph m M.graph).1
  have hN := (FurtherNotions.DualGraph.finprod_patches_graph m N.graph).1
  have hinj {Y : Type} {j : Y → X.toBordismB.carrier} (hj : Function.Injective j) (Q) :
      InjOn (fun s : Set Y × Arrow K => (j '' s.1, s.2)) Q := fun s _ s' _ e =>
    Prod.ext (hj.image_injective (congrArg Prod.fst e)) (congrArg (fun s => s.2) e)
  rw [hX, finprod_mem_union ?_ (hM.image _) (hN.image _),
    finprod_mem_image (hinj hg.injective_left _), finprod_mem_image (hinj hg.injective_right _)]
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨_, ⟨w', hw', rfl⟩, e⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ : j₁ (w.1 ⟨_, h0⟩) ∈ j₂ '' range w'.1 :=
    (congrArg Prod.fst e).superset ⟨_, ⟨_, rfl⟩, rfl⟩
  obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 hq.symm
  obtain ⟨h, p, ⟨hp, hpc⟩, hpw⟩ := mem_iUnion.1 (M.graph.iUnion_chart_image_support_eq.superset
    (.inr (mem_iUnion₂.2 ⟨w, hw, ⟨_, h0⟩, rfl⟩)))
  exact M.graph.chart_ne_outEnd h (M.graph.support_subset_nhd ⟨hp, hpc⟩) y (hpw.trans hy)

open Lyubashenko Lyubashenko.LabelledLine

variable {R S T : DecoratedSurface Line}

/-- The product of the scalars of the coupons. -/
def couponProduct (M : BichromeCobordism legs S T) : ℚ :=
  ∏ᶠ s ∈ patches M.toDecorated.graph.figure.2, v (s.2.hom.app ⟨𝟙_ Line⟩)

theorem couponProduct_of_isGluing {M : BichromeCobordism legs R S} {N : BichromeCobordism legs S T}
    {X : BichromeCobordism legs R T} (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    couponProduct X = couponProduct M * couponProduct N :=
  finprod_patches_of_isGluing h fun f : Arrow (BichromeColour Line) => v (f.hom.app ⟨𝟙_ Line⟩)

theorem couponProduct_congr {M N : BichromeCobordism legs S T}
    (h : M.toDecorated.IsDiffeomorphic N.toDecorated) : couponProduct M = couponProduct N := by
  obtain ⟨ψ, -, h, -⟩ := h
  have hN : patches N.toDecorated.graph.figure.2 = (fun s : Set M.toDecorated.toBordismB.carrier ×
      Arrow (BichromeColour Line) => (ψ '' s.1, s.2)) '' patches M.toDecorated.graph.figure.2 := by
    rw [← h, ← patches_comp]
    rfl
  rw [couponProduct, couponProduct, hN, finprod_mem_image]
  exact fun s _ s' _ e => Prod.ext (ψ.injective.image_injective (congrArg Prod.fst e))
    (congrArg (fun s => s.2) e)

/-- The values of closed cobordisms for the integral `1` and `D = δ = 1`. -/
theorem eq_couponProduct_of_isClosedValue
    {X : BichromeCobordism legs (DecoratedSurface.empty : DecoratedSurface Line)
      DecoratedSurface.empty} {z : ℚ}
    (h : IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1 X z) :
    z = couponProduct X := by
  induction h with
  | empty X h =>
    have h0 : patches X.toDecorated.graph.figure.2 = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨w, -, rfl⟩
      exact h.false (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
    rw [couponProduct, h0, finprod_mem_empty, one_zpow]
  | connected X h T hT V z hz =>
    rw [one_zpow, one_mul, eq_of_isRenormalizedGraphValueAt hz (Classical.arbitrary _), one_pow,
      one_mul, show v (ofScalar 1 : 𝟙_ Line ⟶ 𝟙_ Line) = 1 from rfl, one_zpow, one_mul]
    exact congrArg (fun f : BordismFigure (BichromeColour Line) X.toDecorated.toBordismB.carrier =>
      ∏ᶠ s ∈ patches f.2, v (s.2.hom.app ⟨𝟙_ Line⟩)) hT
  | union M N X y z _ _ h ihM ihN => rw [ihM, ihN, couponProduct_of_isGluing h]

/-- Once all admissible closed cobordisms have values, the state space of a surface with a nonzero
pairing is a line. -/
theorem exists_equiv_couponProduct
    (hL : ∀ X : BichromeCobordism legs (DecoratedSurface.empty : DecoratedSurface Line)
      DecoratedSurface.empty, X.IsAdmissible → ∃ z, IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend
        (ofScalar 1) scalarForm 1 1 X z)
    {N₀ : BichromeCobordism legs DecoratedSurface.empty S}
    {M₀ : BichromeCobordism legs S DecoratedSurface.empty}
    {X₀ : BichromeCobordism legs DecoratedSurface.empty DecoratedSurface.empty} {z₀ : ℚ}
    (hN₀ : N₀.IsAdmissible) (hM₀ : M₀.IsAdmissible)
    (h₀ : N₀.toDecorated.IsGluing M₀.toDecorated X₀.toDecorated)
    (hz₀ : IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1 X₀ z₀)
    (hne : z₀ ≠ 0) :
    ∃ e : StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1 S ≃ₗ[ℚ] ℚ,
      ∀ N, e (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1)) = couponProduct N.1 := by
  have key : ∀ (M' : BichromeCobordism legs S DecoratedSurface.empty) (l), M'.IsAdmissible →
      IsPairing ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1 M' l →
        ∀ N, l (Quot.mk _ N) = couponProduct M' * couponProduct N.1 := fun M' l hM' hl N => by
    obtain ⟨X, hX⟩ := N.1.exists_isGluing M'
    obtain ⟨z, hz⟩ := hL X (N.2.of_isGluing hM' hX)
    rw [eq_couponProduct_of_isClosedValue ((hl N X hX).resolve_right fun h => h.1 z hz),
      couponProduct_of_isGluing hX, mul_comm]
  obtain ⟨l, hl, hlz⟩ := exists_isPairing_eq M₀ ⟨N₀, hN₀⟩ h₀ hz₀
  refine (exists_equiv_of_isPairing (Quot.lift (fun N => couponProduct N.1) fun _ _ h =>
    couponProduct_congr h) (fun M' l hM' hl => ⟨couponProduct M', funext fun N => ?_⟩)
    ⟨M₀, l, _, hM₀, hl, hlz ▸ hne⟩).imp fun e he N => he _
  obtain ⟨N, rfl⟩ := Quot.exists_rep N
  exact key M' l hM' hl N

end DGGPR.StateSpaceTest

end
