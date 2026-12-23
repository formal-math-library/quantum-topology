/-
The legs of a coupon of a graph in a bordism straightened in a chart around the coupon.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Replace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Straight
import Canon.DGGPR.Proofs.Local.RowMove

/-!
# Legs straightened at their ports in a chart of the bordism

A chart of the bordism around a coupon of a graph, in which the coupon is the square in the plane,
is read in the drawing by a map of space.  When the legs leave the coupon tangent to targets in
the plane, a column in the drawing shows them, and along another profile they run straight along
the targets near the ports, framed by the front.  By `Germs.map_redraw_reshaped` the graph with
these legs has the same map.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_lift`: a chart of the bordism read in the drawing.
* `FieldTheoryResults.Orbifold.Germs.mfderiv_lift`: the chain rule for this reading.
* `FieldTheoryResults.Orbifold.Germs.exists_straight_legs`: the column in the drawing.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Germs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface} {G : CobordismGraph B}
  {h : G.nhd.Nonempty} {χ : ℝ × ℝ × ℝ → B.carrier} {O : Set (ℝ × ℝ × ℝ)}

/-- **A chart of the bordism read in the drawing** near a compact set that it carries into the
chart of the graph. -/
theorem exists_lift (G : CobordismGraph B) (h : G.nhd.Nonempty)
    (hχ : IsSpaceChart B.orientation χ O) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hKχ : ∀ x ∈ K, ∃ q ∈ G.nhd ∩ openCube, G.chart h q = χ x) :
    ∃ (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (O' : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ T ∧ IsOpen O' ∧ K ⊆ O' ∧ O' ⊆ O ∧ InjOn T O' ∧
      ∀ x ∈ O', T x ∈ G.nhd ∩ openCube ∧ G.chart h (T x) = χ x ∧
        0 < det3 (fderiv ℝ T x (1, 0, 0)) (fderiv ℝ T x (0, 1, 0)) (fderiv ℝ T x (0, 0, 1)) := by
  set N := G.nhd ∩ openCube
  have hN : IsOpen N := G.isOpen_nhd.inter isOpen_openCube
  have hloc : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (G.chart h) z :=
    fun z hz => (isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart h)
      (G.preservesAt_chart h) hz.1).1
  have hinj : InjOn (G.chart h) N := (G.injOn_chart h).mono inter_subset_left
  set Ω := O ∩ χ ⁻¹' (G.chart h '' N)
  have hΩ : IsOpen Ω := hχ.contMDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hN hloc)
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Function.invFunOn (G.chart h) N ∘ χ
  have hfN : ∀ x ∈ Ω, f x ∈ N ∧ G.chart h (f x) = χ x := fun x hx =>
    ⟨Function.invFunOn_mem hx.2, Function.invFunOn_eq hx.2⟩
  have hfs : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x := fun x hx => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (Function.invFunOn (G.chart h) N) (G.chart h (f x)) :=
      Manifold.isLocalDiffeomorphAt_invFunOn hN hinj (hfN x hx).1 (hloc _ (hfN x hx).1)
    rw [(hfN x hx).2] at h1
    exact (h1.contMDiffAt.comp x
      (hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hx.1))).contDiffAt
  obtain ⟨ψ, hψ, -, hψ1, Cp, hCp, hCΩ, hψ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hK hΩ fun x hx => ⟨hKO hx, hKχ x hx⟩
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ψ x • f x with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact hψ.contDiffAt.smul (hfs x hx)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hCp.isClosed.isOpen_compl.mem_nhds fun hm => hx (hCΩ hm)] with y hy
      simp [hT, hψ0 y hy]
  obtain ⟨V, hV, hKV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hψ1
  have hTf : ∀ x ∈ Ω ∩ V, T x = f x := fun x hx => by simp [hT, hV1 x hx.2]
  refine ⟨T, Ω ∩ V, hTs, hΩ.inter hV, fun x hx => ⟨⟨hKO hx, hKχ x hx⟩, hKV hx⟩,
    fun x hx => hx.1.1, fun x hx y hy e => ?_, fun x hx => ?_⟩
  · rw [hTf x hx, hTf y hy] at e
    exact hχ.injOn hx.1.1 hy.1.1
      ((hfN x hx.1).2.symm.trans ((congrArg (G.chart h) e).trans (hfN y hy.1).2))
  · obtain ⟨hxN, hxe⟩ := hfN x hx.1
    rw [← hTf x hx] at hxN hxe
    refine ⟨hxN, hxe, det3_pos_of_preservesAt ((G.preservesAt_chart h _ hxN.1).of_comp_left
      ((hχ.preservesAt x hx.1.1).congr_of_eventuallyEq ?_)
      (G.mdifferentiableAt_chart h hxN.1) (hTs.differentiable (by simp) x).mdifferentiableAt)⟩
    filter_upwards [(hΩ.inter hV).mem_nhds hx] with y hy
    show χ y = G.chart h (T y)
    rw [hTf y hy, (hfN y hy.1).2]

/-- The chart at a read point is the composite of the chart of the graph and the reading. -/
theorem mfderiv_lift {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O' : Set (ℝ × ℝ × ℝ)} (hT : ContDiff ℝ ∞ T)
    (hO : IsOpen O') (hTO : ∀ x ∈ O', T x ∈ G.nhd ∧ G.chart h (T x) = χ x) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ O') (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ x w : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (T x) (fderiv ℝ T x w) := by
  have he : χ =ᶠ[𝓝 x] G.chart h ∘ T := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact (hTO y hy).2.symm
  rw [he.mfderiv_eq, mfderiv_comp x (G.mdifferentiableAt_chart h (hTO x hx).1)
    (hT.differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The differential of the chart of a graph is injective at the points of its domain. -/
theorem injective_mfderiv_chart (G : CobordismGraph B) (h : G.nhd.Nonempty) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ G.nhd) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) z) := by
  have hl := (isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart h)
    (G.preservesAt_chart h) hz).1
  rw [← hl.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective

/-- **The column in the drawing that straightens the legs of a coupon**, when the chart `χ` of
the bordism shows the coupon as the square in the plane and the legs leave it tangent to the
targets `η`. -/
theorem exists_straight_legs (G : CobordismGraph B) (h : G.nhd.Nonempty)
    {c : Fin G.diagram.graph.coupons} (hχ : IsSpaceChart B.orientation χ O)
    (hO : ∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O)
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
    ∃ (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (O' : Set (ℝ × ℝ × ℝ)),
      IsPrismChart G.diagram c T O' ∧ O' ⊆ O ∧
      (∀ x ∈ O', T x ∈ G.nhd ∧ G.chart h (T x) = χ x) ∧
      ∃ ρ₀ : Place G.diagram.graph c → ℝ,
        (∀ p, ∃ β > (0 : ℝ), ∃ κ : ℝ, G.diagram.framing (legAt p).1 (level (legAt p).2) =
          β • fderiv ℝ T (η p (level p.1), level p.1, 0) (ρ₀ p, 0, 1) +
            κ • deriv (fun u => G.diagram.strand (legAt p).1 (before (legAt p).2 u)) 0) ∧
        ∀ ε₀ > (0 : ℝ), ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ))
          (y : Place G.diagram.graph c → ℝ) (δ : ℝ)
          (P Q : Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ)
          (ψ : Place G.diagram.graph c → ℝ → ℝ) (w : Place G.diagram.graph c → ℝ),
          IsShown G.diagram c Φ y P ψ w ∧ IsColumnMap Φ U ∧ IsSpread y δ ∧ IsProfile δ P ∧
            IsProfile δ Q ∧ Φ '' column ⊆ G.nhd ∧ ∀ p, w p < ε₀ ∧
              IsStraightened T O' p.1 (η p) (b p) (ρ₀ p) ε₀ (w p)
                (fun u => newStrand G.diagram Φ y Q ψ w (legAt p).1 (before (legAt p).2 u))
                (fun u => newFraming G.diagram Φ y Q ψ w (legAt p).1 (before (legAt p).2 u)) := by
  have hsq : IsCompact ((fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hnhd : ∀ q ∈ unitSquare, G.diagram.plaque c q ∈ G.nhd ∩ openCube := fun q hq =>
    ⟨G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
      G.diagram.plaque_mem_openCube c q hq⟩, G.diagram.plaque_mem_openCube c q hq⟩
  obtain ⟨T, O', hTs, hO', hKO', hO'O, hTi, hTO⟩ := exists_lift G h hχ hsq
    (by rintro _ ⟨q, hq, rfl⟩; exact hO q hq)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hnhd q hq, hpl q hq⟩)
  have hTχ : ∀ x ∈ O', T x ∈ G.nhd ∧ G.chart h (T x) = χ x := fun x hx =>
    ⟨(hTO x hx).1.1, (hTO x hx).2.1⟩
  have hT : IsPrismChart G.diagram c T O' :=
    ⟨hTs, hO', fun q hq => hKO' ⟨q, hq, rfl⟩, hTi, fun x hx => (hTO x hx).2.2,
      fun x hx => (hTO x hx).1.2, fun q hq => G.injOn_chart h (hnhd q hq).1
        (hTO _ (hKO' ⟨q, hq, rfl⟩)).1.1 ((hpl q hq).trans (hTO _ (hKO' ⟨q, hq, rfl⟩)).2.1.symm)⟩
  have hlev : ∀ p : Place G.diagram.graph c, level p.1 ∈ Icc (0 : ℝ) 1 := fun p => by
    cases p.1 <;> simp [level]
  have hpt : ∀ p, (η p (level p.1), level p.1, (0 : ℝ)) ∈ O' := fun p =>
    hKO' ⟨(η p (level p.1), level p.1), ⟨(hport p).1, hlev p⟩, rfl⟩
  obtain ⟨a, haI, -, hfeet⟩ := exists_feet G.diagram c
  have hTport : ∀ p, G.diagram.strand (legAt p).1 (level (legAt p).2) =
      T (η p (level p.1), level p.1, 0) := fun p => G.injOn_chart h
    ((hfeet p).1 ▸ (hnhd _ ⟨Ioo_subset_Icc_self (haI p), hlev p⟩).1) (hTO _ (hpt p)).1.1
    ((hport p).2.trans (hTO _ (hpt p)).2.1.symm)
  obtain ⟨ρ₀, hρ₀, hcol⟩ := exists_straight_column hT hη hb
    (fun p => ⟨(hport p).1, hTport p⟩) fun p => by
      apply injective_mfderiv_chart G h (hTO _ (hpt p)).1.1
      have e := htan p
      rw [mfderiv_lift hTs hO' hTχ (hpt p), hTport p] at e
      exact e.trans
        ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) _).map_smul (b p) _).symm
  refine ⟨T, O', hT, hO'O, hTχ, ρ₀, hρ₀, fun ε₀ hε₀ => ?_⟩
  obtain ⟨Φ, U, y, δ, P, Q, ψ, w, h1, h2, h3, h4, h5, h6, h7⟩ := hcol ε₀ hε₀
  exact ⟨Φ, U, y, δ, P, Q, ψ, w, h1, h2, h3, h4, h5,
    h6.trans (by rintro _ ⟨x, hx, rfl⟩; exact (hTχ x hx).1), h7⟩

end FieldTheoryResults.Orbifold.Germs

end
