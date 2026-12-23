/-
Lemmas only: the counts of the curves with boundary on the Lagrangian of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.CovectorField
import Canon.Lemmas.BareCurves.Degree.FlatDegree
import Canon.Lemmas.BareCurves.Disc.DiagonalCount
import Canon.Lemmas.BareCurves.Official.ClosedCount
import Canon.Lemmas.BareCurves.Official.Coefficients
import Canon.Lemmas.BareCurves.Official.Count
import Canon.Lemmas.BareCurves.Official.Frame
import Canon.Lemmas.BareCurves.Official.OpenCount
import Canon.Lemmas.BareCurves.Official.Proofs.ClosedFactor
import Canon.Lemmas.BareCurves.Official.Proofs.KnotValue
import Canon.Lemmas.BareCurves.Official.TotalCount
import Canon.Lemmas.BareCurves.Path.FlatSeries
import Canon.Lemmas.BareCurves.Path.KnotMaslov
import Canon.Lemmas.BareCurves.Path.StandardSeries
import Canon.Lemmas.BareCurves.Reverse.Basic

/-!
# The counts of the curves with boundary on the Lagrangian of a knot

The counts of the curves in the resolved conifold with boundary on the Lagrangian of a framed knot
are the coefficients of the coloured invariants of the knot.

## Main result

* `BareCurves.exists_isTotalCount`: the counts.
-/

open AlgebraicTopology ConifoldTransition KnotContact Manifold Set SkeinCount
open Homfly (Annulus.region Annulus.IsIdempotentClosure)
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open FurtherProofs.OoguriVafa (IsClosedCount IsOpenCurveCount IsTotalCount)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A framed knot can be run backwards. -/
theorem exists_backwards (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, L.toFun 0 t = K.toFun 0 (-t) ∧ L.framing 0 t = K.framing 0 (-t) := by
  refine ⟨{ K.toLink.reverse with
    framing i t := K.framing i (-t)
    contDiff_framing' i := (K.contDiff_framing' i).comp contDiff_neg
    periodic_framing' i t := ?_
    not_tangent' i t c h := ?_ }, fun t => ⟨rfl, rfl⟩⟩
  · change K.framing i (-(t + 2 * Real.pi)) = _
    rw [neg_add, ← sub_eq_add_neg, (K.periodic_framing' i).sub_eq]
  · refine K.not_tangent' i (-t) (-c) (h.trans ?_)
    have h1 : deriv (fun t => K.toFun i (-t)) t = -deriv (K.toFun i) (-t) := deriv_comp_neg ..
    exact (congrArg (c • ·) h1).trans (by rw [smul_neg, neg_smul])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The counts of the curves** with boundary on the Lagrangian of a framed knot.  For every
admissible almost complex structure the count of all curves is the product of the count `Y` of the
closed curves and the coefficients `P` of the coloured invariants of the knot, which are the count
of the curves without closed components if the closed curves stay off the Lagrangian. -/
theorem exists_isTotalCount (he : IsResolvedConifold η e σ)
    (hi : IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i))
    {W : YoungDiagram → CountSkein Annulus.region} {H : YoungDiagram → Scalars}
    (hW : ∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ))
    (hH : ∀ μ, IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ))
    {P : ℤ → ℤ → CountSkein Annulus.region} (hP : ∀ k m, P k m =
      ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ) :
    ∃ (p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)) (𝔰 : SpinStructureB _ p₀)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z : ℤ → ℤ → CountSkein Annulus.region) (Y : ℕ → Scalars),
      IsDegree e i d ∧ (∀ k m, (k, m) ∉ range d → Z k m = 0) ∧
      (∀ {J : EndoField E X} (hJ : IsConifoldStructure e σ J), ∃ B : Brane J i 𝔰,
        (∀ p, B.field p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
        (∀ A, IsTotalCount B σ hJ.toIsAlmostComplexStructure A (Z (d A).1 (d A).2)) ∧
        (∀ A (j : ℕ), d A = (0, 2 * (j : ℤ)) →
          IsClosedCount B σ hJ.toIsAlmostComplexStructure A (Y j)) ∧
        ((∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) →
          ∀ p, ∀ s ≤ 0, conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i)) →
            ∀ A, IsOpenCurveCount B σ hJ.toIsAlmostComplexStructure A (P (d A).1 (d A).2))) ∧
      ∀ k m, Z k m = ∑ᶠ j : ℕ, Y j • P k (m - 2 * j) := by
  classical
  obtain ⟨F, τ, e₁, J₁, ⟨hF, hF', hτ, hw⟩, ⟨he₁, hr₁, hJ₁, hei, Ω, hΩ⟩, hdeg, hseries⟩ :=
    exists_isTotalSeries he hi
  obtain ⟨b, g, N, N', R, h, hK, hN⟩ := exists_isFlatConormal hF hw he₁ hr₁ hei
  obtain ⟨φ, K₁, β, hβ, hφ, hφ', -⟩ := exists_parameter hK.toIsConormalFrame
  have hp : IsParameter K.toLink b φ K₁ β := ⟨hβ, hφ, fun t => (hφ' t).1, fun t => (hφ' t).2.1,
    fun t => (hφ' t).2.2.1, fun t => (hφ' t).2.2.2⟩
  obtain ⟨ξ, c, δ, hδ, hξ, hc, hξc, hξN⟩ := exists_covectorField_ne hK.toIsSpaceFrame
  have hdual : IsDualField K.toLink N N' ξ :=
    ⟨hξ, fun x => by simpa using hξc x 0 le_rfl, δ, hδ, hξN⟩
  obtain ⟨d, hd, hd'⟩ := hK.exists_isDegree hξ.continuous hc hξc hdual.inner_eq
  -- the spin structure
  obtain ⟨c', hc', htube⟩ := exists_isTubePath
  obtain ⟨s, δ', Jt, V, hJt⟩ := htube (A := 0) hK.toIsConormalFrame hp hK.norm_lt hK.height_pos
    one_pos (by have := hK.height_pos; rw [zero_mul]; positivity) hK.le_norm
  have hR : thickening Annulus.region ≤ thickening phaseRegion := fun p hp =>
    mem_thickening_phaseRegion.2 (.inr (Homfly.Annulus.mem_thickening_region.1 hp))
  obtain ⟨p₀, 𝔰, closes, closes', Ψ, h1, h2, h3, h4, h5⟩ :=
    exists_spinStructure hJt hK.toIsConormalFrame hp hR
  -- the brane
  have hJ₁' := hJ₁.isAlmostComplexStructure he₁ hr₁
  obtain ⟨B₁, hB₁, r₀, hr₀, hB⟩ := hK.exists_isFlatBrane hF hF' hei hJ₁ hJ₁'
    hτ hΩ 𝔰
  have hB' (r hr κ hκ R' hR') := (hB r hr κ hκ R' hR').imp fun _ => Exists.imp fun _ =>
    Exists.imp fun _ => And.imp_right (And.imp_right (Exists.imp fun _ => And.imp_right
      fun h a ha σ hσ => (h a ha σ hσ).imp_right And.left))
  obtain ⟨T, S, C, ⟨a₀, ha₀, hTSC⟩, hJ⟩ := hseries 𝔰 B₁
  -- the series by their degrees
  let byDegree (x : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →
      CompletedSkein Annulus.region) (k m : ℤ) : CompletedSkein Annulus.region :=
    if h : (k, m) ∈ range d then x h.choose else 0
  have hby (x A) : byDegree x (d A).1 (d A).2 = x A := by
    have h6 : ((d A).1, (d A).2) ∈ range d := mem_range_self A
    exact (dif_pos h6).trans (congrArg x (hd.injective h6.choose_spec))
  have hby0 (x) (k m : ℤ) (h : (k, m) ∉ range d) : byDegree x k m = 0 := dif_neg h
  obtain ⟨x, hx, -⟩ := hd.exists_zeroSection
  have hxj (A) (j : ℕ) (hA : d A = (0, 2 * (j : ℤ))) : A = j • x := hd.injective (by
    rw [hA, map_nsmul, hx, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_comm])
  have hT : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
      IsRestriction e₁ σ (fun x => coneForm + a • τ x) → ∀ A,
        IsBraneSeries B₁ σ hJ₁' A (byDegree T (d A).1 (d A).2) :=
    ⟨a₀, ha₀, fun a ha σ hσ A => by
      rw [hby]
      exact (hTSC a ha σ hσ _ A).1⟩
  -- the curves without closed components
  obtain ⟨L, hL⟩ := exists_backwards K
  have hL' : IsBackwards K.toLink N L := fun t => by
    obtain ⟨r, c, hr, h6⟩ := hN (-t)
    exact ⟨(hL t).1, r, c, hr, (hL t).2.trans h6⟩
  have hfin (k) := hK.finite_setOf_ne_zero hp hd hτ hei hr₀ hB' hT (hby0 T) k
  have hTP (k m) : byDegree T k m = CompletedSkein.of (P k m) := by
    rw [hP]
    exact eq_of_forall_finsum_eq (fun k => (hfin k).1) (fun k hk => (hfin k).2 hk)
      (fun k M W H hWH => hK.finsum_rootVar_smul hp hdual hd
        (fun u v A hA hv => hd' _ u.toFun v A hA hv) hτ hei hr₀ hB' hT (hby0 T) h1 h2 h3 h4 h5 hL'
          (fun μ => (hWH μ).1) (fun μ => isColouredInvariant_reverse hL (hWH μ).2) k)
      (fun μ => ⟨hW μ, hH μ⟩) k m
  have hP0 (k m) (hkm : (k, m) ∉ range d) : P k m = 0 := by
    refine eq_zero_of_forall_mem_orderSubgroup ?_ fun N => ?_
    · rw [hP]
      exact finsum_mem_induction (· ∈ ⨆ n, Homfly.Annulus.closureSpan 1 framingVar⁻¹ _ n)
        (zero_mem _) (fun _ _ => add_mem) fun μ _ => Submodule.smul_mem _ _
          (Submodule.mem_iSup_of_mem _ (hW μ).mem_closureSpan)
    · have h6 := (hTP k m).symm.trans (hby0 T k m hkm)
      exact (QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Subtype.val h6) N)
  -- all curves
  have hSP (k m) : byDegree S k m =
      CompletedSkein.of (∑ᶠ j : ℕ, C (j • x) • P k (m - 2 * j)) := by
    have h6 : (Function.support fun j : ℕ => C (j • x) • P k (m - 2 * j)).Finite :=
      ((finsum_framingVar_smul hW hH k (hP k)).1.preimage (f := fun j : ℕ => m - 2 * j)
        fun a _ b _ (hab : m - 2 * a = m - 2 * b) => by omega).subset
          fun j hj h0 => hj (by simp only [h0, smul_zero])
    refine (hK.eq_finsum hp hd hτ hei hr₀ hB (hJ := hJ₁') (C := fun j => C (j • x))
      ⟨a₀, ha₀, fun a ha σ hσ A => ?_⟩ (fun k m hkm => ⟨hby0 T k m hkm, hby0 S k m hkm⟩) k m).trans
        ((finsum_congr fun j => ?_).trans
          ((CompletedSkein.of (F := Annulus.region)).toAddMonoidHom.map_finsum h6).symm)
    · obtain ⟨h7, h8, h9⟩ := hTSC a ha σ hσ hJ₁' A
      rw [hby, hby]
      exact ⟨h7, h8, fun j hA => hxj A j hA ▸ h9⟩
    · rw [hTP]
      exact (map_smul CompletedSkein.of _ _).symm
  refine ⟨p₀, 𝔰, d, _, fun j => C (j • x), hdeg d hd, fun k m hkm => ?_, fun {J} hJ' => ?_,
    fun k m => rfl⟩
  · refine (finsum_congr fun j => ?_).trans finsum_zero
    rw [hP0, smul_zero]
    rintro ⟨A, hA⟩
    refine hkm ⟨A + j • x, ?_⟩
    rw [map_add, map_nsmul, hA, hx]
    ext <;> simp [mul_comm]
  obtain ⟨B, hBf, hZB, hgood⟩ := hJ hJ'
  have := he₁.isEmbedding.t2Space
  have hM := isMaslovZero_of_isKnotLagrangian he hi hJ'
  refine ⟨B, fun m => (hBf m).trans (hB₁ m), fun A => ?_, fun A j hA => ?_, fun hcl A => ?_⟩
  all_goals
    obtain ⟨D, hD, h6⟩ := hgood A
    obtain ⟨h7, h8, h9⟩ := hZB A
  · refine IsTotalSeries.isTotalCount hM ?_ hD h6
    rwa [← hSP, hby]
  · exact IsClosedSeries.isClosedCount hM (hxj A j hA ▸ h8) hD h6
  · rw [IsOpenCurveCount, ← hTP, hby]
    exact ((h9 hcl).isOpenCount hJ'.isTamed).isCount hM hD h6

end BareCurves
