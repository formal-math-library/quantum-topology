/-
The straightened legs of a coupon read in a chart of the bordism, with the map of the graph.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Ports

/-!
# Straightened legs read in a chart of the bordism

The straightened legs of a coupon are described by the chart of the bordism around it alone: the
chart of the graph carries them, their velocities and their framings to the paths next to the
ports, their velocities and directions between the old slope and the front.  The graph with these
legs has the same map in every theory of a modular category.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.IsReadStraight`: what the chart says of a straightened leg.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_straightened_graph`: the graph with straightened legs.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DefectTQFT DefectTQFT.RT
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Germs

/-- The curve `γ`, framed by `ν` on the window `[0, w]` and carried by `φ`, is read by `χ` on `O`
as a path `N` that is `ε₀`-near the port `(η (level top), level top, 0)` with velocity `b` times
`(o η', o, 0)`, has the slope of the framing between `0` and `ρ₀`, and runs near the port along
the target `η`, framed by the front. -/
def IsReadStraight {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (φ χ : ℝ × ℝ × ℝ → X) (O : Set (ℝ × ℝ × ℝ)) (top : Bool) (η : ℝ → ℝ) (b ρ₀ ε₀ w : ℝ)
    (γ ν : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ N : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ N ∧
    (∀ u ∈ Icc 0 w, N u ∈ O ∧ φ (γ u) = χ (N u) ∧ (0 < u → 0 < toEnd top (N u).2.1) ∧
      ‖N u - (η (level top), level top, 0)‖ < ε₀ ∧
      ‖deriv N u - b • (outward top * deriv η (level top), outward top, 0)‖ < ε₀ ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ u) (deriv γ u) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (N u) (deriv N u) ∧
      ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, |r - θ * ρ₀| < ε₀ ∧ ∃ β > (0 : ℝ), ∃ κ : ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ u) (ν u) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          β • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (N u) (r, (0 : ℝ), (1 : ℝ)) :
              EuclideanSpace ℝ (Fin (2 + 1))) +
            κ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (N u) (deriv N u) :
              EuclideanSpace ℝ (Fin (2 + 1)))) ∧
    ∃ e > (0 : ℝ), e ≤ w ∧ ∃ k > (0 : ℝ), ∀ u ∈ Icc 0 e,
      (N u).1 = η (N u).2.1 ∧ (N u).2.2 = 0 ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ u) (ν u) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          k • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (N u) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (2 + 1)))

section Read

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface} {G : CobordismGraph B}
  {h : G.nhd.Nonempty} {χ : ℝ × ℝ × ℝ → B.carrier} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {O O' : Set (ℝ × ℝ × ℝ)} {top : Bool} {η : ℝ → ℝ} {b ρ₀ ε₀ w : ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ}

/-- **A straightened leg in the drawing is read straight by the chart.** -/
theorem IsStraightened.isReadStraight (hs : IsStraightened T O' top η b ρ₀ ε₀ w γ ν)
    (hw : 0 < w) (hγ : ContDiff ℝ ∞ γ) (hT : ContDiff ℝ ∞ T) (hO : IsOpen O') (hOO : O' ⊆ O)
    (hTO : ∀ x ∈ O', T x ∈ G.nhd ∧ G.chart h (T x) = χ x) :
    IsReadStraight (G.chart h) χ O top η b ρ₀ ε₀ w γ ν := by
  obtain ⟨N, hN, hwin, e, he, k, hk, hfr⟩ := hs
  let A : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun x =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) x
  have hread : ∀ u ∈ Icc 0 w, ∀ x, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (N u) x :
      EuclideanSpace ℝ (Fin (2 + 1))) = A (γ u) (fderiv ℝ T (N u) x) := fun u hu x => by
    rw [(hwin u hu).2.1]
    exact mfderiv_lift hT hO hTO (hwin u hu).1 x
  refine ⟨N, hN, fun u hu => ?_, min e w, lt_min he hw, min_le_right _ _, k, hk, fun u hu => ?_⟩
  · obtain ⟨hm, hγu, hbey, hn1, hn2, θ, hθ, r, hr, β, hβ, κ, hν⟩ := hwin u hu
    refine ⟨hOO hm, by rw [hγu, (hTO _ hm).2], hbey, hn1, hn2, ?_, θ, hθ, r, hr, β, hβ, κ, ?_⟩
    · have h1 : deriv γ u = fderiv ℝ T (N u) (deriv N u) :=
        (uniqueDiffOn_Icc hw u hu).eq_deriv _
          (hγ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
          (((hT.differentiable (by simp) (N u)).hasFDerivAt.comp_hasDerivAt u
            (hN.differentiable (by simp) u).hasDerivAt).hasDerivWithinAt.congr
            (fun x hx => (hwin x hx).2.1) hγu)
      rw [hread u hu]
      exact congrArg (A (γ u)) h1
    · refine (congrArg (A (γ u)) hν).trans ?_
      rw [map_add, map_smul, map_smul]
      exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (2 + 1)) => β • a + κ • b)
        (hread u hu _).symm (hread u hu _).symm
  · have hu' : u ∈ Icc 0 w := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
    obtain ⟨h1, h2, hν⟩ := hfr u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    refine ⟨h1, h2, ?_⟩
    refine ((congrArg (A (γ u)) hν).trans ((A (γ u)).map_smul k _)).trans ?_
    exact congrArg (fun a : EuclideanSpace ℝ (Fin (2 + 1)) => k • a) (hread u hu' _).symm

end Read

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The graph with straightened legs**: when the chart `χ` shows a coupon as the square in the
plane and its legs leave it tangent to the targets, the legs can be redrawn in windows as short as
wanted so that they are read straight near the ports, with the same coupons and the same map. -/
theorem exists_straightened_graph (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hDim : D ^ 2 = TensorCat.premodularDim k θ) {S S' : DecoratedSurface C}
    {B : BordismB S.surface S'.surface} (G : CobordismGraph B) (h : G.nhd.Nonempty) (n : ℤ)
    {c : Fin G.diagram.graph.coupons} {χ : ℝ × ℝ × ℝ → B.carrier} {O : Set (ℝ × ℝ × ℝ)}
    (hχ : IsSpaceChart B.orientation χ O) (hO : ∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O)
    (hpl : ∀ q ∈ unitSquare, G.chart h (G.diagram.plaque c q) = χ (q.1, q.2, 0))
    {η : Place G.diagram.graph c → ℝ → ℝ} (hη : ∀ p, ContDiff ℝ ∞ (η p))
    {b : Place G.diagram.graph c → ℝ} (hb : ∀ p, 0 < b p)
    (hport : ∀ p, η p (level p.1) ∈ Icc (0 : ℝ) 1 ∧
      G.chart h (G.diagram.strand (legAt p).1 (level (legAt p).2)) =
        χ (η p (level p.1), level p.1, 0))
    (htan : ∀ p, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legAt p).1 (level (legAt p).2))
        (deriv (fun u => G.diagram.strand (legAt p).1 (before (legAt p).2 u)) 0) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
      b p • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (η p (level p.1), level p.1, 0)
        (outward p.1 * deriv (η p) (level p.1), outward p.1, (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1)))) :
    ∃ ρ₀ : Place G.diagram.graph c → ℝ,
      (∀ p, ∃ β > (0 : ℝ), ∃ κ : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
          (G.diagram.strand (legAt p).1 (level (legAt p).2))
          (G.diagram.framing (legAt p).1 (level (legAt p).2)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
        β • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (η p (level p.1), level p.1, 0)
            (ρ₀ p, (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) +
          κ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (η p (level p.1), level p.1, 0)
            (outward p.1 * deriv (η p) (level p.1), outward p.1, (0 : ℝ)) :
              EuclideanSpace ℝ (Fin (2 + 1)))) ∧
      ∀ ε₀ > (0 : ℝ), ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ))
        (y : Place G.diagram.graph c → ℝ) (δ : ℝ)
        (P Q : Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ)
        (ψ : Place G.diagram.graph c → ℝ → ℝ) (w : Place G.diagram.graph c → ℝ)
        (hD : IsShown G.diagram c Φ y P ψ w) (hΦ : IsColumnMap Φ U) (hy : IsSpread y δ)
        (hP : IsProfile δ P) (hQ : IsProfile δ Q) (hN : Φ '' column ⊆ G.nhd),
        Z.map ⟨B, G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN),
            n⟩ = Z.map ⟨B, G, n⟩ ∧
        AgreesOff w (newStrand G.diagram Φ y Q ψ w) (newFraming G.diagram Φ y Q ψ w) ∧
        ∀ p, w p ∈ Ioo 0 ε₀ ∧ IsReadStraight (G.chart h) χ O p.1 (η p) (b p) (ρ₀ p) ε₀ (w p)
          (fun u => newStrand G.diagram Φ y Q ψ w (legAt p).1 (before (legAt p).2 u))
          (fun u => newFraming G.diagram Φ y Q ψ w (legAt p).1 (before (legAt p).2 u)) := by
  obtain ⟨T, O', hT, hOO, hTO, ρ₀, hρ₀, hcol⟩ :=
    exists_straight_legs G h hχ hO hpl hη hb hport htan
  refine ⟨ρ₀, fun p => ?_, fun ε₀ hε₀ => ?_⟩
  · obtain ⟨β, hβ, κ, hν⟩ := hρ₀ p
    have hpt : (η p (level p.1), level p.1, (0 : ℝ)) ∈ O' :=
      hT.square_mem (η p (level p.1), level p.1) ⟨(hport p).1, by cases p.1 <;> simp [level]⟩
    obtain ⟨a, haI, -, hfeet⟩ := exists_feet G.diagram c
    have hq : (a p, level p.1) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (haI p), by cases p.1 <;> simp [level]⟩
    have hn : G.diagram.strand (legAt p).1 (level (legAt p).2) ∈ G.nhd :=
      (hfeet p).1 ▸ G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
        G.diagram.plaque_mem_openCube c _ hq⟩
    have hz : G.diagram.strand (legAt p).1 (level (legAt p).2) =
        T (η p (level p.1), level p.1, 0) :=
      G.injOn_chart h hn (hTO _ hpt).1 ((hport p).2.trans (hTO _ hpt).2.symm)
    refine ⟨β, hβ, κ * b p, ?_⟩
    let A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legAt p).1 (level (legAt p).2))
    rw [hν, mul_smul, ← htan p, mfderiv_lift hT.smooth hT.isOpen hTO hpt, ← hz]
    show A _ = β • A _ + κ • A _
    rw [map_add, map_smul, map_smul]
    rfl
  · obtain ⟨Φ, U, y, δ, P, Q, ψ, w, hD, hΦ, hy, hP, hQ, hN, hw⟩ := hcol ε₀ hε₀
    refine ⟨Φ, U, y, δ, P, Q, ψ, w, hD, hΦ, hy, hP, hQ, hN,
      map_redraw_reshaped Z hθ hDim n hD hΦ hy hP hQ hN, hD.agreesOff hP hQ,
      fun p => ⟨⟨(hD.window p).1, (hw p).1⟩, ?_⟩⟩
    exact (hw p).2.isReadStraight (hD.window p).1
      (((hD.reshaped hΦ hy hP hQ).strand_contDiff (legAt p).1).comp
        ((contDiff_fromEnd (legAt p).2).comp contDiff_neg)) hT.smooth hT.isOpen hOO hTO

end Map

end FieldTheoryResults.Orbifold.Germs

end
