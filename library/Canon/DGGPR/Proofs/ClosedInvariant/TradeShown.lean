/-
A surgery trade seen in space: straight lines in the column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeBands
import Canon.DGGPR.Proofs.ClosedInvariant.TradeColumn
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLines
import Canon.DGGPR.Proofs.ClosedInvariant.TradePull
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A surgery trade seen in space

Let a map of an open set of space into the manifold of a trade be the coordinates of the column
near the ball of radius four.  A drawing in the open set of the graph of the trade has a normal
form, and a knot over the core framed by the longitude a homotopic framing, with which they are
straight lines in the column; so the graph with the knot shows there the identity of two strands.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.exists_bentDrawing`: the drawing.
* `DGGPR.Spanning.IsSurgeryTrade.exists_bentKnot`: the knot.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open RibbonSkein.OtherBridge (frame3 isPositiveFrame_frame3_euclidean_iff isPictureOf_embedded
  IsPictureOf)
open Canon (IsPositiveFrame SpatialFramedLink TangleEnd CouponColour)
open Canon.Skein (RibbonPicture columnBox)
open Canon.Skein.RibbonLevel (lineFraming)

noncomputable section

universe v u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The column between the heights `-2` and `2` is in the ball of radius three. -/
theorem columnBox_subset_closedBall :
    columnBox (-(1 + 1)) (1 + 1) ⊆ closedBall (0 : E3) 3 := by
  intro z hz
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_le.1 hz.1, abs_le.1 hz.2.1, hz.2.2.1, hz.2.2.2]

/-- The place of the right strand is inside the square of the column. -/
theorem strandPlace_pos_lt : 0 < strandPlace ∧ strandPlace < 1 := by
  refine ⟨div_pos (Real.sqrt_pos.2 (by norm_num)) two_pos, ?_⟩
  rw [strandPlace, div_lt_one two_pos, Real.sqrt_lt' two_pos]
  norm_num

/-- A weight that is one on the ball of radius three and lives in that of radius four. -/
theorem exists_columnWeight : ∃ c : E3 → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, c x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ closedBall (0 : E3) 3, c x = 1) ∧ ∀ x, 0 < c x → x ∈ ball (0 : E3) 4 := by
  let b : ContDiffBump (0 : E3) := ⟨3, 4, by norm_num, by norm_num⟩
  exact ⟨b, b.contDiff, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => b.one_of_mem_closedBall hx,
    fun x hx => b.support_eq.subset hx.ne'⟩

namespace IsSurgeryTrade

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
    χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0))
  {g : E3 → V.toBordismB.carrier} {O : Set E3}
  (hg : ∀ x ∈ O, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) g x ∧
    Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x))
  (hginj : InjOn g O)
  (hgerm : ∀ v ∈ ball (0 : E3) 4, v ∈ O ∧ g =ᶠ[𝓝 v] χ ∘ columnCoords)

include h hgerm

/-- The reading in the ball is the coordinates followed by the chart. -/
theorem mfderiv_reading {v : E3} (hv : v ∈ ball (0 : E3) 4) (a : E3) :
    (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g v a : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (columnCoords v)
        (fderiv ℝ columnCoords v a) := by
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) columnCoords v :=
    mdifferentiableAt_iff_differentiableAt.2 (contDiff_columnCoords.differentiable (by simp) v)
  have hχ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (columnCoords v) :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (h.columnCoords_mem v))).mdifferentiableAt
      (by simp)
  rw [(hgerm v hv).2.mfderiv_eq, mfderiv_comp v hχ hc, mfderiv_eq_fderiv]
  rfl

omit h in
include hginj in
/-- A point of the open set read on the coordinates of a point of the ball is that point. -/
theorem eq_of_reading_eq {x v : E3} (hx : x ∈ O) (hv : v ∈ ball (0 : E3) 4)
    (e : g x = χ (columnCoords v)) : x = v :=
  hginj hx (hgerm v hv).1 (e.trans (hgerm v hv).2.self_of_nhds.symm)

/-- Vectors read as those of a strand of the column are those of a vertical line with band towards
the left of its direction. -/
theorem vectors_of_reading_eq {v : E3} (hv : v ∈ ball (0 : E3) 4) {a b : E3} {s α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {c c' : C}
    (e : (⟨g v, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g v a, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g v b, c'⟩ :
        Σ y : V.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
      pushPoint χ (columnCoords v, (0, 0, α * s), (β, 0, w), c)) :
    (∃ r : ℝ, 0 < r ∧ a = (r * s) • EuclideanSpace.single 1 1) ∧
      (∃ b₂ > (0 : ℝ), ∃ b₁ : ℝ, b = !₂[0, b₁, b₂]) ∧ c' = c := by
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (columnCoords v)) := by
    obtain ⟨k, hk, -⟩ := h.preservesAt _ (h.columnCoords_mem v)
    exact fun u w e => k.injective (by rw [hk, hk]; exact e)
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
  rw [(hgerm v hv).2.self_of_nhds] at e
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₃
  obtain ⟨A, hA, B, hB, K, hK, hd⟩ := exists_fderiv_columnCoords v
  have ea : (fderiv ℝ columnCoords v a : ℝ × ℝ × ℝ) = ((0 : ℝ), (0 : ℝ), α * s) :=
    hi (((h.mfderiv_reading hgerm hv a).symm.trans e₂ :))
  have eb : (fderiv ℝ columnCoords v b : ℝ × ℝ × ℝ) = (β, (0 : ℝ), w) :=
    hi (((h.mfderiv_reading hgerm hv b).symm.trans e₃ :))
  rw [hd, Prod.mk.injEq, Prod.mk.injEq] at ea eb
  refine ⟨⟨α / K, div_pos hα hK, ?_⟩, ⟨β / A, div_pos hβ hA, w / K, ?_⟩, e₄⟩
  · ext i
    fin_cases i
    · simpa [hB.ne'] using ea.2.1
    · simp
      field_simp
      linear_combination ea.2.2
    · simpa [hA.ne'] using ea.1
  · ext i
    fin_cases i
    · simpa [hB.ne'] using eb.2.1
    · simp
      field_simp
      linear_combination eb.2.2
    · simp
      field_simp
      linear_combination eb.1

omit h hgerm in
/-- A vertical direction, a band to its left and a normal to the front are a positive frame. -/
theorem isPositiveFrame_vertical (v : E3) (d : Bool) {a b : E3} {r b₁ b₂ : ℝ} (hr : 0 < r)
    (hb : 0 < b₂) (ha : a = (r * outward d) • EuclideanSpace.single 1 1)
    (hb' : b = !₂[0, b₁, b₂]) :
    IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun v)
      (frame3 (x := v) a (lineFraming d) b) := by
  refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 ?_
  subst ha hb'
  cases d <;> simp [lineFraming, outward] <;> nlinarith [mul_pos hr hb]

include hleft hg hginj

/-- **The drawing of the graph with straight bands** in the column. -/
theorem exists_bentDrawing (P : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
    (hP : P.chart '' P.diagram.support ⊆ O)
    (hfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (g ∘ P.chart) P.diagram.figure = graph) :
    ∃ R : P.diagram.Realisation, ∀ q ∈ (RibbonPicture.ofGraph (R.embedded
        P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1).ribbons,
      q.framed.proj ∈ columnBox (-(1 + 1)) (1 + 1) →
        q.framed.proj = !₂[strandPlace, q.framed.proj 1, 0] ∧
        (q.framed.2 : E3) = lineFraming p.2 ∧
        (∃ r : ℝ, 0 < r ∧ (q.direction.2 : E3) =
          (r * outward p.2) • EuclideanSpace.single 1 1) ∧ q.colour = p.1 := by
  obtain ⟨c, hc, hc01, hc1, hcb⟩ := exists_columnWeight
  have key : ∀ z ∈ P.graph.strands, z.1 ∈ ball (0 : E3) 4 → z.1 = !₂[strandPlace, z.1 1, 0] ∧
      (∃ r : ℝ, 0 < r ∧ (z.2.1 : E3) = (r * outward p.2) • EuclideanSpace.single 1 1) ∧
      (∃ b₂ > (0 : ℝ), ∃ b₁ : ℝ, (z.2.2.1 : E3) = !₂[0, b₁, b₂]) ∧ z.2.2.2 = p.1 := by
    rintro ⟨x, a, b, c'⟩ hz hx
    have hm := (mem_strands_iff_of_image_eq hg hginj P hP hfig
      (fst_mem_of_mem_strands P hP hz) a b c').1 hz
    obtain ⟨hline, α, hα, β, hβ, w, e⟩ :=
      h.exists_of_mem_graph hleft hm ((hgerm x hx).2.self_of_nhds)
    exact ⟨hline, h.vectors_of_reading_eq hgerm hx hα hβ e.symm⟩
  obtain ⟨R₀⟩ := P.diagram.exists_realisation
  obtain ⟨R, hR⟩ := exists_realisation_bent P R₀ hc hc01 (lineFraming p.2) (fun z hz h0 => by
    obtain ⟨x, a, b, c'⟩ := z
    obtain ⟨-, ⟨r, hr, ha⟩, ⟨b₂, hb₂, b₁, hb⟩, -⟩ := key _ hz (hcb _ h0)
    exact isPositiveFrame_vertical x p.2 hr hb₂ ha hb) fun k hk q => by
    by_contra h0
    have hm := (mem_coupons_iff_of_image_eq hg hginj P hP hfig
      (apply_mem_of_mem_coupons P hP hk)).1 hk
    have hb := hcb (k.1 q) ((hc01 _).1.lt_of_ne' h0)
    have hp : χ (columnCoords (k.1 q)) = g (k.1 q) := (hgerm _ hb).2.self_of_nhds.symm
    exact h.rest_coupons _ (show ((g ∘ k.1, k.2) : (unitSquare → _) × Arrow C) ∈ rest.2 from
      h.graph_coupons_eq ▸ hm) q
      ⟨columnCoords (k.1 q), columnSlab_subset_column (columnCoords_mem_columnSlab _), hp⟩
  refine ⟨R, fun q hq hcol => ?_⟩
  have hb3 := columnBox_subset_closedBall hcol
  obtain ⟨z, hz, hp, hcq, ⟨r, hr, hdir⟩, -⟩ :=
    (isPictureOf_embedded P R P.isEmbeddingOn).exists_of_ribbon hq
  obtain ⟨hline, ⟨r', hr', hd⟩, -, hcz⟩ :=
    key z hz (closedBall_subset_ball (by norm_num) (hp ▸ hb3))
  refine ⟨hp ▸ hline, hR q hq (hc1 _ hb3), ⟨r' / r, div_pos hr' hr, ?_⟩, hcq.trans hcz⟩
  obtain ⟨w, hw⟩ : ∃ w : E3, w = q.direction.2 := ⟨_, rfl⟩
  have e : (r' * outward p.2) • EuclideanSpace.single 1 1 = r • w :=
    (hd.symm.trans hdir).trans (congrArg (fun y : E3 => r • y) hw.symm)
  refine hw.symm.trans ?_
  rw [← inv_smul_smul₀ hr.ne' w, ← e, smul_smul]
  congr 1
  ring

omit h hleft hginj hgerm in
/-- The differential of the reading takes the velocity of a knot over the core to that of the
core. -/
theorem mfderiv_core_deriv (K : SpatialFramedLink) (i : Fin K.numComponents)
    (hKO : ∀ u, K.curve i u ∈ O)
    (hpt : ∀ u, g (K.curve i u) = τ 0 (Canon.Link.tubeCover (u, 0)))
    (hτd : ∀ u : ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Canon.Link.tubeCover) (u, 0)) (u : ℝ) :
    (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (deriv (K.curve i) u) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Canon.Link.tubeCover) (u, 0)
        ((1 : ℝ), (0 : ℂ)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (K.curve i) u :=
    mdifferentiableAt_iff_differentiableAt.2 ((K.smooth i).differentiable (by simp) u)
  have hl : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℂ))
  have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t : ℝ => ((t, 0) : ℝ × ℂ)) u :=
    mdifferentiableAt_iff_differentiableAt.2 hl.differentiableAt
  have e : g ∘ K.curve i = (τ 0 ∘ Canon.Link.tubeCover) ∘ fun t : ℝ => ((t, 0) : ℝ × ℂ) :=
    funext hpt
  have h3 := mfderiv_comp u (hg _ (hKO u)).1 h1
  rw [e, mfderiv_comp u (hτd u) h2] at h3
  have hk : mfderiv 𝓘(ℝ) (𝓡 3) (K.curve i) u (1 : ℝ) = deriv (K.curve i) u := by
    rw [mfderiv_eq_fderiv]; rfl
  have hl' : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t : ℝ => ((t, 0) : ℝ × ℂ)) u (1 : ℝ) =
      ((1 : ℝ), (0 : ℂ)) := by
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun hl.hasFDerivAt.fderiv (1 : ℝ)).trans (by simp)
  exact (congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u)) hk.symm).trans
    ((DFunLike.congr_fun h3 (1 : ℝ)).symm.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      (τ 0 ∘ Canon.Link.tubeCover) (u, 0)) hl'))

/-- **The knot over the core** with a straight band in the column, homotopic to the longitude. -/
theorem exists_bentKnot (K : SpatialFramedLink) (i : Fin K.numComponents)
    (hKO : ∀ u, K.curve i u ∈ O)
    (hKτ : ∀ u, tangentMap (𝓡 3) (𝓡∂ (2 + 1)) g ⟨K.curve i u, K.framing i u⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Canon.Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hτd : ∀ u : ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Canon.Link.tubeCover) (u, 0)) :
    ∃ ν : ℝ → E3, Canon.IsFraming (K.curve i) ν ∧
      Canon.AreFramingsHomotopic (K.curve i) (K.framing i) ν ∧
      (∀ u, (⟨g (K.curve i u), mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (deriv (K.curve i) u),
          mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (K.framing i u), G⟩ :
          Σ y : V.toBordismB.carrier,
            TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈
          (coreFigure (τ 0) G).1) ∧
      (∀ u, IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun (K.curve i u))
        (frame3 (x := K.curve i u) (deriv (K.curve i) u) (ν u) (K.framing i u))) ∧
      (∀ u, K.curve i u ∈ columnBox (-(1 + 1)) (1 + 1) →
        K.curve i u = !₂[-strandPlace, K.curve i u 1, 0] ∧ ν u = lineFraming true ∧
        ∃ r : ℝ, 0 < r ∧ deriv (K.curve i) u = r • EuclideanSpace.single 1 1) ∧
      ∀ y : ℝ, |y| ≤ 1 + 1 → !₂[-strandPlace, y, 0] ∈ range (K.curve i) := by
  have hpt : ∀ u, g (K.curve i u) = τ 0 (Canon.Link.tubeCover (u, 0)) := fun u =>
    congrArg Bundle.TotalSpace.proj (hKτ u)
  have hfr : ∀ u, (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (K.framing i u) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ 0 ∘ Canon.Link.tubeCover) (u, 0)
        ((0 : ℝ), (1 : ℂ)) := fun u =>
    congrArg (fun z : TangentBundle (𝓡∂ (2 + 1)) V.toBordismB.carrier =>
      (z.2 : EuclideanSpace ℝ (Fin (2 + 1)))) (hKτ u)
  have hvel := mfderiv_core_deriv hg K i hKO hpt hτd
  have hmem : ∀ u, (⟨g (K.curve i u),
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (deriv (K.curve i) u),
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (K.framing i u), G⟩ :
      Σ y : V.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈
      (coreFigure (τ 0) G).1 := fun u => ⟨u, 1, one_pos, 1, one_pos, 0,
    figurePoint_ext (hpt u) ((hvel u).trans (one_smul ℝ _).symm)
      ((hfr u).trans (by rw [one_smul, zero_smul, add_zero])) G⟩
  have key : ∀ u, K.curve i u ∈ ball (0 : E3) 4 → K.curve i u = !₂[-strandPlace, K.curve i u 1, 0] ∧
      (∃ r : ℝ, 0 < r ∧ deriv (K.curve i) u = (r * outward true) • EuclideanSpace.single 1 1) ∧
      ∃ b₂ > (0 : ℝ), ∃ b₁ : ℝ, K.framing i u = !₂[0, b₁, b₂] := fun u hu => by
    obtain ⟨hline, α, hα, β, hβ, w, e⟩ :=
      h.exists_of_mem_core hleft (hmem u) ((hgerm _ hu).2.self_of_nhds)
    obtain ⟨h1, h2, -⟩ := h.vectors_of_reading_eq hgerm hu hα hβ e.symm
    exact ⟨hline, h1, h2⟩
  obtain ⟨c, hc, hc01, hc1, hcb⟩ := exists_columnWeight
  obtain ⟨ν, hν, hhom, hone, hframe⟩ := exists_framing_bent (K.smooth i) (K.periodic i)
    (K.deriv_ne_zero i) (K.isFraming i) hc hc01 (lineFraming true) fun u h0 => by
      obtain ⟨-, ⟨r, hr, hd⟩, b₂, hb₂, b₁, hb⟩ := key u (hcb _ h0)
      exact isPositiveFrame_vertical _ true hr hb₂ hd hb
  refine ⟨ν, hν, hhom, hmem, hframe, fun u hu => ?_, fun y hy => ?_⟩
  · have hu3 := columnBox_subset_closedBall hu
    obtain ⟨h1, ⟨r, hr, hd⟩, -⟩ := key u (closedBall_subset_ball (by norm_num) hu3)
    exact ⟨h1, hone u (hc1 _ hu3), r, hr, by simpa [outward] using hd⟩
  · have hcol : (!₂[-strandPlace, y, 0] : E3) ∈ columnBox (-(1 + 1)) (1 + 1) :=
      ⟨by simpa [abs_of_pos strandPlace_pos_lt.1] using strandPlace_pos_lt.2.le, by simp,
        by simpa using abs_le.1 hy⟩
    have hb := closedBall_subset_ball (by norm_num : (3 : ℝ) < 4)
      (columnBox_subset_closedBall hcol)
    obtain ⟨z, hz⟩ := h.core_place hleft y
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
      exact ⟨θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]; exact hθ⟩
    exact ⟨s, IsSurgeryTrade.eq_of_reading_eq hginj hgerm (hKO s) hb ((hpt s).trans hz)⟩

end IsSurgeryTrade

end DGGPR.Spanning

end
