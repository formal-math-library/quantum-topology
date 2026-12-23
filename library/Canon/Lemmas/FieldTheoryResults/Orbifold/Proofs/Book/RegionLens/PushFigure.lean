/-
The dual graph of the pushed book is that of the book off the lenses.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.ExtraFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensPushRegular

/-!
# The dual graph of the pushed book

A lifted tetrahedron is the old one in its middle and runs along the strand of a face at the
moved time.  So the pieces and crossings of the lifted tetrahedra are the part of the straight
picture in the pushed book, that is off the insides of the lenses.

## Main results

* `FieldTheoryResults.Orbifold.lensTime_image_Icc`: the moved times of a span.
* `FieldTheoryResults.Orbifold.IsLensFamily.compl_lenses`: the pushed book is what is off the lenses.
* `FieldTheoryResults.Orbifold.IsLensFamily.figureWithin_innerFigure`: the figure of the pushed book.
-/

open Set Function Filter Topology RibbonGraphB DGGPR CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord after)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
  (bookChart IsStraightening slope simplexPoint faceStretch axisFigure sense)
open DefectTQFT.TetraSystem (inward faceWeights)
open Canon.HandlebodyProfile (edge)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Within

variable {C : Type u} [Category.{v} C] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The part inside a set of a union of two figures. -/
theorem figureWithin_sup (F F' : BordismFigure C X) (U : Set X) :
    figureWithin (F ⊔ F') U = figureWithin F U ⊔ figureWithin F' U :=
  Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)

/-- The part inside a set of a union of figures. -/
theorem figureWithin_iSup {κ : Sort*} (F : κ → BordismFigure C X) (U : Set X) :
    figureWithin (⨆ k, F k) U = ⨆ k, figureWithin (F k) U := by
  refine Prod.ext ?_ ?_ <;> ext z <;>
    simp [figureWithin, Prod.fst_iSup, Prod.snd_iSup]

/-- An image with its values in a set is inside it. -/
theorem figureWithin_image_of_mem {φ : ℝ × ℝ × ℝ → X} {F : Figure C} {U : Set X}
    (h₁ : ∀ z ∈ F.1, φ z.1 ∈ U) (h₂ : ∀ w ∈ F.2, ∀ q, φ (w.1 q) ∈ U) :
    figureWithin (Figure.image (𝓡∂ (2 + 1)) φ F) U = Figure.image (𝓡∂ (2 + 1)) φ F := by
  refine Prod.ext (sep_eq_self_iff_mem_true.2 ?_) (sep_eq_self_iff_mem_true.2 ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact h₁ z hz
  · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ _ ⟨q, rfl⟩
    rw [hρ q]
    exact h₂ w₀ hw₀ _

/-- The part inside a set of a drawn stretch of the axis is the stretch of the times there. -/
theorem figureWithin_image_axisFigure (φ : ℝ × ℝ × ℝ → X) (I : Set ℝ) (σ : ℝ) (X' : C)
    (U : Set X) : figureWithin (Figure.image (𝓡∂ (2 + 1)) φ (axisFigure I σ X')) U =
      Figure.image (𝓡∂ (2 + 1)) φ (axisFigure {t ∈ I | φ (0, 0, t) ∈ U} σ X') := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by
    simp [figureWithin, Figure.image, Cell.axisFigure_snd])
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := Cell.mem_axisFigure.1 hy
    exact ⟨_, Cell.mem_axisFigure.2 ⟨s, ⟨hs, hz⟩, a, ha, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := Cell.mem_axisFigure.1 hy
    exact ⟨⟨_, Cell.mem_axisFigure.2 ⟨s, hs.1, a, ha, b, hb, e, rfl⟩, rfl⟩, hs.2⟩

/-- A crossing depends only on the value and the derivative at its point. -/
theorem image_crossFigure_of_mfderiv_eq {φ ψ : ℝ × ℝ × ℝ → X} (h₀ : φ 0 = ψ 0)
    (h : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 : ℝ × ℝ × ℝ →L[ℝ] _) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ 0) (col : C) :
    Figure.image (𝓡∂ (2 + 1)) φ (DualModel.crossFigure col) =
      Figure.image (𝓡∂ (2 + 1)) ψ (DualModel.crossFigure col) := by
  refine Prod.ext (image_congr fun z hz => ?_) (by simp [Figure.image, DualModel.crossFigure])
  obtain ⟨a, -, b, -, c, rfl⟩ := hz
  exact figurePoint_ext h₀ (DFunLike.congr_fun h _) (DFunLike.congr_fun h _) _

/-- Two maps that agree on a side of a plane near a point have one derivative there. -/
theorem mfderiv_eq_of_halfSpace {f g : ℝ × ℝ × ℝ → X} {σ : ℝ} (hσ : σ ≠ 0)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f 0)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g 0)
    (h : f =ᶠ[𝓝[{z | 0 ≤ σ * z.2.2}] 0] g) :
    f 0 = g 0 ∧ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f 0 : ℝ × ℝ × ℝ →L[ℝ] _) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g 0 := by
  have h0 : f 0 = g 0 := h.self_of_nhdsWithin (by simp)
  have hlin : IsLinearMap ℝ fun z : ℝ × ℝ × ℝ => σ * z.2.2 :=
    ⟨fun x y => by simp [mul_add], fun r x => by simp; ring⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) {z : ℝ × ℝ × ℝ | 0 ≤ σ * z.2.2} 0 := by
    refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_convex
      (convex_halfSpace_ge hlin 0) ⟨(0, 0, σ), mem_interior.2 ⟨{z | 0 < σ * z.2.2},
        fun z (hz : 0 < σ * z.2.2) => hz.le, isOpen_lt continuous_const (by fun_prop),
        mul_self_pos.2 hσ⟩⟩ (subset_closure (by simp)))
  refine ⟨h0, ?_⟩
  have := h.mfderivWithin_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓡∂ (2 + 1)) h0
  rw [mfderivWithin_eq_mfderiv hu hf, mfderivWithin_eq_mfderiv hu hg] at this
  exact this

/-- **A crossing on a side**: a map that is on a side of the face a strand at a changed time has
there the crossing of the strand at that time. -/
theorem image_crossFigure_of_side {f Λ : ℝ × ℝ × ℝ → X} {θ : ℝ × ℝ × ℝ → ℝ} {σ ε : ℝ}
    (hσ : σ * σ = 1) (hε : |ε| = 1) (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f 0)
    (hΛ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Λ (0, 0, θ 0))
    (hθ : DifferentiableAt ℝ θ 0) (h : 0 < ε * fderiv ℝ θ 0 (0, 0, 1))
    (he : ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      f (z.1, z.2.1, σ * z.2.2) = Λ (z.1, z.2.1, θ z)) (col : C) :
    Figure.image (𝓡∂ (2 + 1)) f (DualModel.crossFigure col) =
      Figure.image (𝓡∂ (2 + 1)) Λ (axisFigure {θ 0} (σ * ε) col) := by
  let Q : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (σ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hQ : ∀ z : ℝ × ℝ × ℝ, Q z = (z.1, z.2.1, σ * z.2.2) := fun z => by simp [Q]
  have hQ0 : Q 0 = 0 := map_zero Q
  set ϑ := fun z => θ (Q z)
  have hϑ : HasFDerivAt ϑ ((fderiv ℝ θ 0).comp Q) 0 :=
    (show HasFDerivAt θ (fderiv ℝ θ 0) (Q 0) from hQ0.symm ▸ hθ.hasFDerivAt).comp 0 Q.hasFDerivAt
  set R := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, ϑ z)
  have hR : DifferentiableAt ℝ R 0 :=
    differentiableAt_fst.prodMk ((differentiableAt_fst.comp (0 : ℝ × ℝ × ℝ)
      differentiableAt_snd).prodMk hϑ.differentiableAt)
  have hΛ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Λ (R 0) := by
    simpa [R, ϑ, hQ0] using hΛ
  have hq : Tendsto Q (𝓝[{z | 0 ≤ σ * z.2.2}] 0) (𝓝[{z | 0 ≤ z.2.2}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Q.continuous.tendsto' _ _ hQ0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => by
        show 0 ≤ (Q z).2.2
        rw [hQ]
        exact hz⟩
  have heq : f =ᶠ[𝓝[{z | 0 ≤ σ * z.2.2}] 0] Λ ∘ R := by
    filter_upwards [hq.eventually he] with z hz
    simpa [R, ϑ, hQ, ← mul_assoc, hσ] using hz
  obtain ⟨e₀, e₁⟩ := mfderiv_eq_of_halfSpace (left_ne_zero_of_mul (a := σ) (hσ ▸ one_ne_zero))
    hf (hΛ'.comp 0 hR.mdifferentiableAt) heq
  rw [image_crossFigure_of_mfderiv_eq e₀ e₁,
    show DualModel.crossFigure col = axisFigure {(0 : ℝ)} 1 col from
      Prod.ext (Set.ext fun z => by
        simp [DualModel.crossFigure, Cell.mem_axisFigure, ← Prod.zero_eq_mk]) rfl,
    Cell.image_retime_axisFigure (θ := ϑ) (Λ := Λ) (ε := σ * ε) (by
        rw [abs_mul, hε, mul_one]
        rcases mul_self_eq_one_iff.1 hσ with h' | h' <;> simp [h']) 1 col
      (fun s _ => EventuallyEq.rfl)
      (fun s hs => by
        rw [mem_singleton_iff.1 hs]
        simpa [R, ← Prod.zero_eq_mk] using hΛ')
      (fun s hs => by
        rw [mem_singleton_iff.1 hs]
        simpa [← Prod.zero_eq_mk] using hϑ.differentiableAt) ?_]
  · simp [image_singleton, ϑ, ← Prod.zero_eq_mk]
  · intro s hs
    rw [mem_singleton_iff.1 hs, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, hϑ.fderiv]
    have e₃ : Q ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = σ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp [Q]
    rw [ContinuousLinearMap.comp_apply, e₃, map_smul, smul_eq_mul, mul_mul_mul_comm, hσ, one_mul]
    exact h

end Within

section Time

variable {Y : Type} [TopologicalSpace Y] {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ}
  (H : IsLensProfile ρ χ h) {μ : Y → Y} {c : ℝ} (hzero : ∀ s, c ≤ s → χ s = 0)

include H hzero in
/-- **The moved times of a span** with bounds at the seam or off the margins are its times in
the pushed interval. -/
theorem lensTime_image_Icc (p : Y) {lo hi : ℝ} (hlo : lo = 0 ∨ lo ∈ Icc c (1 - c))
    (hhi : hi = 1 ∨ hi ∈ Icc c (1 - c)) (hI : Icc lo hi ⊆ Icc (0 : ℝ) 1) :
    lensTime ρ χ μ p '' Icc lo hi = Icc lo hi ∩ lensTime ρ χ μ p '' Icc 0 1 := by
  have hm := strictMono_lensTime H (μ := μ) p
  have hself : ∀ u ∈ Icc c (1 - c), lensTime ρ χ μ p u = u := fun u hu =>
    lensTime_eq_self p (hzero u hu.1) (hzero _ (by linarith [hu.2]))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨lensTime_mem_between H hzero p hs hlo hhi, s, hI hs, rfl⟩
  · rintro _ ⟨ht, s, hs, rfl⟩
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩
    · rcases hlo with rfl | hlo
      · exact hs.1
      · exact hm.le_iff_le.1 ((hself lo hlo).le.trans ht.1)
    · rcases hhi with rfl | hhi
      · exact hs.2
      · exact hm.le_iff_le.1 (ht.2.trans (hself hi hhi).ge)

variable {M : Type} [TopologicalSpace M] {f : C(Y × Icc (0 : ℝ) 1, M)} {U : Set Y}
  (hμ : Continuous μ) (hf : IsBookMap U μ f)

include hf in
/-- A point of the book off the binding is in the pushed book at the moved times alone. -/
theorem book_mem_range_lensMap_iff {p : Y} (hp : p ∈ U) (t : Icc (0 : ℝ) 1) :
    f (p, t) ∈ range (lensMap H f hμ) ↔ (t : ℝ) ∈ lensTime ρ χ μ p '' Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p', s⟩, e⟩
    rw [lensMap_apply] at e
    rcases (hf.eq_iff p hp p' t _).1 e.symm with ⟨rfl, e'⟩ | ⟨ht, hu, e'⟩ | ⟨ht, hu, e'⟩
    · exact ⟨s, s.2, (congrArg Subtype.val e').symm⟩
    · have h₁ := (strictMono_lensTime H (μ := μ) p').monotone s.2.1
      rw [lensTime_zero H, show lensTime ρ χ μ p' s = 0 from hu] at h₁
      refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
      rw [lensTime_one H, e', le_antisymm h₁ (H.height_mem p').1, sub_zero, ht]
    · have h₁ := (strictMono_lensTime H (μ := μ) p').monotone s.2.2
      rw [lensTime_one H, show lensTime ρ χ μ p' s = 1 from hu, e'] at h₁
      refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      rw [lensTime_zero H, ht]
      linarith [(H.height_mem p).1]
  · rintro ⟨s, hs, e⟩
    exact ⟨(p, ⟨s, hs⟩), (lensMap_apply H f hμ p ⟨s, hs⟩).trans
      (congrArg (fun u => f (p, u)) (Subtype.ext e))⟩

end Time

namespace IsLensFamily

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  (hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))

include hΦ in
/-- **The pushed book is what is off the insides of the lenses.** -/
theorem compl_lenses :
    (⋃ j, Φ j '' {y | y.1 ∈ openRounded (g j)})ᶜ = range (lensMap H P.bookMap hμ) := by
  refine Set.ext fun m => ⟨fun hm => ?_, fun hm hm' => ?_⟩
  · rcases (hΦ.range_union H hμ).ge (mem_univ m) with hm' | hm'
    · exact hm'
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hm'
      exact (hΦ.mem_range_lensMap_iff H hμ y).2 fun hy =>
        hm (mem_iUnion.2 ⟨j, y, hy, rfl⟩)
  · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hm'
    exact (hΦ.mem_range_lensMap_iff H hμ y).1 hm hy

variable {c : ℝ} (hc : 0 < c)
  (hcF : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {e : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S e τ r)
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap e ℓ)

include hΦ hc hcF hzero hT hℓ in
/-- **Along a ray a lifted tetrahedron is the strand of its face at the pushed time.** -/
theorem eventually_lift_lane (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Icc 0 (r x)) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s),
      (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
        bookChart P.quot (bookWord w) (bookSchedule w).time
          (Cell.laneMap (centres (bookWord w) ∘ (bookSchedule w).time)
            (Cell.faceCorners (bookFlips w)[x.1.1] x.2)
            (z.1, z.2.1, pushTime (heightLayering hh) ρ χ τ x z)) := by
  have hmem := Cell.faceLevel_mem_span (bookSchedule w) (Stages.isCovering_bookFlips w)
    (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
    (Stages.bookFlips_closing w) hh hT.level_mem
  have hsmall : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), |z.1| < 1 / 6 ∧ |z.2.1| < 1 / 6 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  have hw : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), ∀ q : stdSimplex ℝ (Fin 3),
      (q : Fin 3 → ℝ) = faceWeights z.1 z.2.1 → ∀ m, 0 < q m :=
    eventually_faceWeights (Filter.eventually_all.2 fun m => ((continuous_apply m).comp
      continuous_subtype_val).continuousAt.eventually (lt_mem_nhds (Layering.barycenter_pos m))) s
  filter_upwards [hΦ.eventually_lift_face H hc hcF hzero hT hℓ x hs,
    time_mem_between H hcF hzero hT (faceTri (heightLayering hh) x stdSimplex.barycenter) x hs,
    mem_nhdsWithin_of_mem_nhds hsmall, mem_nhdsWithin_of_mem_nhds hw] with z hz hb ⟨hu, hv⟩ hq
  exact (hz ⟨_, TetraSystem.faceWeights_mem hu hv⟩ rfl).trans
    (Cell.bookMap_face P (bookSchedule w) (Stages.isCovering_bookFlips w)
      (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
      (Stages.bookFlips_closing w) hh (monodromy_bookWord w) (fun _ _ => rfl) hmem x.1 x.2
      ⟨_, TetraSystem.faceWeights_mem hu hv⟩ rfl (hq _ rfl) hb)

variable (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ε : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
  (hr : ∀ x, r x < ε x.1)
  {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}

include hΦ H hcF hzero hT hχ hκh hB hS in
/-- Along a ray the pushed time is smooth and runs as the time does. -/
theorem deriv_pushTime (x : Fin (bookFlips w).length × Fin 4) {s : ℝ} (hs : s ∈ Icc 0 (r x)) :
    DifferentiableAt ℝ (pushTime (heightLayering hh) ρ χ τ x) (0, 0, s) ∧
      0 < sense (bookFlips w)[x.1.1] x.2 *
        fderiv ℝ (pushTime (heightLayering hh) ρ χ τ x) (0, 0, s) (0, 0, 1) := by
  have hc2 : c ≤ 1 / 2 := by
    obtain ⟨hW, -, -⟩ := window_mem hcF x
    linarith [hW.1.trans hW.2]
  have hD := P.isDrawn_system_map (he := by rw [hB, image_empty]) hB hS hh hT
  have h₁ := ((contDiff_lensTime (ρ := ρ)
    (μ := fun p : page n => pageMonodromy w ((bookSchedule w).isotopy (1, p))) hc2 hzero hχ
    (faceTri (heightLayering hh) x stdSimplex.barycenter)).differentiable (by simp)
      (τ x (0, 0, s))).hasDerivAt
  have h₂ := ((hT.contDiffAt_time x s hs).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h₃ : HasFDerivAt (pushTime (heightLayering hh) ρ χ τ x) _ ((0 : ℝ), (0 : ℝ), s) :=
    h₁.comp_hasFDerivAt ((0 : ℝ), (0 : ℝ), s) h₂
  refine ⟨h₃.differentiableAt, ?_⟩
  rw [h₃.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_pos (deriv_lensTime_pos H hc2 hzero hχ ((hΦ.height_le _).trans_lt hκh)
    ((hΦ.height_le _).trans_lt hκh) _) (hD.deriv_time x s hs)

include hc hcF hT hB hS in
/-- The times of a ray are those between two bounds at the seam or off the margins. -/
theorem image_time_eq_Icc (x : Fin (bookFlips w).length × Fin 4) :
    ∃ lo hi, (lo = 0 ∨ lo ∈ Icc c (1 - c)) ∧ (hi = 1 ∨ hi ∈ Icc c (1 - c)) ∧
      Icc lo hi ⊆ Icc (0 : ℝ) 1 ∧ (fun s => τ x (0, 0, s)) '' Icc 0 (r x) = Icc lo hi := by
  have hD := P.isDrawn_system_map (he := by rw [hB, image_empty]) hB hS hh hT
  obtain ⟨hW, hW', hI⟩ := window_mem hcF x
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 x.1.pos
  have hd := (hT.reach x).1.le
  have hL : (heightLayering hh).faceLevel x = 0 ∨ (heightLayering hh).faceLevel x = 1 ∨
      (heightLayering hh).faceLevel x ∈ Icc c (1 - c) := by
    cases hup : (heightLayering hh).isUpperFace x
    · exact (lowerFace_first_or_le _ hT.level_mem hup).imp (·.1) fun h => Or.inr (hI h)
    · exact (upperFace_last_or_le _ hT.level_mem hup).elim (fun h => Or.inr (Or.inl h.1))
        fun h => Or.inr (Or.inr (hI h))
  have hWd : τ x (0, 0, r x) ∈ Icc c (1 - c) := by
    have hp := Cell.piece_subset_openTetrahedron
      (Cell.ray_mem_piece x.2 ⟨(hT.reach x).1, (hT.reach x).2⟩)
    rw [TetraSystem.faceDiffeo_apply] at hp
    obtain ⟨ht, -⟩ := Cell.abs_windowTime_sub_le (l := bookFlips w) x.1
      ((hS x.1).bijOn.mapsTo (Cell.slot_mem_solid ((bookLayering w).order x.1)
        fun i => (hp i).le))
    replace ht : |((bookFlips w).length : ℝ) * τ x (0, 0, r x) - ((x.1 : ℕ) + 1 / 2)| ≤
        1 / 200 := by
      rw [hT.time_reach x]
      exact ht
    obtain ⟨hlo, hhi⟩ := abs_le.1 ht
    have hrate : (1 / 200 : ℝ) ≤ MoveBall.rate := by norm_num [MoveBall.rate]
    refine ⟨hW.1.trans ?_, le_trans ?_ hW'.2⟩
    · rw [div_le_iff₀ hF]
      linarith
    · rw [le_div_iff₀ hF]
      linarith
  have hz : τ x (0, 0, 0) = (heightLayering hh).faceLevel x := by
    simpa [← Prod.zero_eq_mk] using hD.time_zero x
  have hmono : MonotoneOn (fun s => sense (bookFlips w)[x.1.1] x.2 * τ x (0, 0, s))
      (Icc 0 (r x)) := (hD.strictMonoOn_time x).monotoneOn
  have hcont : ContinuousOn (fun s => τ x (0, 0, s)) (Icc 0 (r x)) := fun s hs =>
    ((hT.contDiffAt_time x s hs).self_of_nhds.continuousAt.comp
      (f := fun u : ℝ => ((0 : ℝ), (0 : ℝ), u)) (x := s) (by fun_prop)).continuousWithinAt
  have hsub : ∀ {A B : ℝ}, A ∈ Icc (0 : ℝ) 1 → B ∈ Icc (0 : ℝ) 1 → Icc A B ⊆ Icc (0 : ℝ) 1 :=
    fun hA hB => Icc_subset_Icc hA.1 hB.2
  have hl := (heightLayering hh).faceLevel_mem x
  have hW01 : τ x (0, 0, r x) ∈ Icc (0 : ℝ) 1 :=
    ⟨hc.le.trans hWd.1, hWd.2.trans (sub_le_self _ hc.le)⟩
  rcases Cell.sense_eq_or (bookFlips w)[x.1.1] x.2 with hσ | hσ
  · have hle : ∀ s ∈ Icc 0 (r x),
        τ x (0, 0, s) ∈ Icc ((heightLayering hh).faceLevel x) (τ x (0, 0, r x)) := fun s hs => by
      have h₁ := hmono (left_mem_Icc.2 hd) hs hs.1
      have h₂ := hmono hs (right_mem_Icc.2 hd) hs.2
      simp only [hσ, one_mul, hz] at h₁ h₂
      exact ⟨h₁, h₂⟩
    refine ⟨_, _, ?_, Or.inr hWd, hsub hl hW01, Subset.antisymm
      (image_subset_iff.2 hle) (hz ▸ intermediate_value_Icc hd hcont)⟩
    rcases hL with hL | hL | hL
    · exact Or.inl hL
    · have := (hle _ (right_mem_Icc.2 hd)).1
      exact Or.inr ⟨by linarith [hWd.1, hWd.2], by linarith [hWd.1, hWd.2]⟩
    · exact Or.inr hL
  · have hle : ∀ s ∈ Icc 0 (r x),
        τ x (0, 0, s) ∈ Icc (τ x (0, 0, r x)) ((heightLayering hh).faceLevel x) := fun s hs => by
      have h₁ := hmono (left_mem_Icc.2 hd) hs hs.1
      have h₂ := hmono hs (right_mem_Icc.2 hd) hs.2
      simp only [hσ, neg_mul, one_mul, hz, neg_le_neg_iff] at h₁ h₂
      exact ⟨h₂, h₁⟩
    refine ⟨_, _, Or.inr hWd, ?_, hsub hW01 hl, Subset.antisymm
      (image_subset_iff.2 hle) (hz ▸ intermediate_value_Icc' hd hcont)⟩
    rcases hL with hL | hL | hL
    · have := (hle _ (right_mem_Icc.2 hd)).2
      exact Or.inr ⟨by linarith [hWd.1, hWd.2], by linarith [hWd.1, hWd.2]⟩
    · exact Or.inl hL
    · exact Or.inr hL

include H hc hcF hzero hT hB hS in
/-- The pushed times of a ray are among its times. -/
theorem image_pushTime_subset (x : Fin (bookFlips w).length × Fin 4) :
    (fun s => pushTime (heightLayering hh) ρ χ τ x (0, 0, s)) '' Icc 0 (r x) ⊆
      (fun s => τ x (0, 0, s)) '' Icc 0 (r x) := by
  obtain ⟨lo, hi, hlo, hhi, -, hA⟩ := image_time_eq_Icc hc hcF hT hB hS x
  rintro _ ⟨s, hs, rfl⟩
  rw [hA]
  exact lensTime_mem_between H hzero _ (hA.le ⟨s, hs, rfl⟩) hlo hhi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (D : ((P.system hh hB).map e he).DualData C)

include H hc hcF hzero hT hS in
/-- **The strand of a face in the pushed book** is that at the pushed times. -/
theorem figureWithin_faceStretch (x : Fin (bookFlips w).length × Fin 4) :
    figureWithin (faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl _) x
        ((fun s => τ x (0, 0, s)) '' Icc 0 (r x))) (range (lensMap H P.bookMap hμ)) =
      faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl _) x
        ((fun s => pushTime (heightLayering hh) ρ χ τ x (0, 0, s)) '' Icc 0 (r x)) := by
  obtain ⟨lo, hi, hlo, hhi, hI, hA⟩ := image_time_eq_Icc hc hcF hT hB hS x
  set p := faceTri (heightLayering hh) x stdSimplex.barycenter
  have hp : p ∈ innerPage n := (heightLayering hh).tri_mem _
    ((heightLayering hh).stageOf_le x) _ _ Layering.barycenter_pos
  have hmem := Cell.faceLevel_mem_span (bookSchedule w) (Stages.isCovering_bookFlips w)
    (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
    (Stages.bookFlips_closing w) hh hT.level_mem
  have hbary : (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 = faceWeights 0 0 := funext
    fun i => by
      show (Fintype.card (Fin 3) : ℝ)⁻¹ = _
      fin_cases i <;> simp [faceWeights]
  have hval : ∀ t' ∈ Icc lo hi, bookChart P.quot (bookWord w) (bookSchedule w).time
      (Cell.laneMap (centres (bookWord w) ∘ (bookSchedule w).time)
        (Cell.faceCorners (bookFlips w)[x.1.1] x.2) (0, 0, t')) =
      P.bookMap (p, projIcc 0 1 zero_le_one t') := fun t' ht' => by
    rw [← hA] at ht'
    obtain ⟨s, hs, rfl⟩ := ht'
    exact (Cell.bookMap_face P (bookSchedule w) (Stages.isCovering_bookFlips w)
      (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
      (Stages.bookFlips_closing w) hh (monodromy_bookWord w) (fun _ _ => rfl) hmem x.1 x.2
      stdSimplex.barycenter hbary Layering.barycenter_pos
      ((hT.time_mem x s hs).self_of_nhdsWithin hs.1)).symm
  refine (figureWithin_image_axisFigure _ _ _ _ _).trans
    (congrArg (fun I => Figure.image (𝓡∂ (2 + 1)) _ (axisFigure I _ _)) ?_)
  rw [hA, show (fun s => pushTime (heightLayering hh) ρ χ τ x (0, 0, s)) '' Icc 0 (r x) =
    lensTime ρ χ (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) p ''
      ((fun s => τ x (0, 0, s)) '' Icc 0 (r x)) by rw [image_image]; rfl, hA,
    lensTime_image_Icc H hzero p hlo hhi hI]
  refine Set.ext fun t' => and_congr_right fun ht' => ?_
  refine (iff_of_eq (congrArg (· ∈ _) (hval t' ht'))).trans ?_
  rw [book_mem_range_lensMap_iff H hμ P.isBookMap_bookMap hp, projIcc_of_mem _ (hI ht')]

include hT hB hS in
/-- The strand of a face has a derivative at the times of the ray. -/
theorem mdifferentiableAt_chart_lane (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Icc 0 (r x)) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (bookChart P.quot (bookWord w) (bookSchedule w).time)
      (Cell.laneMap (centres (bookWord w) ∘ (bookSchedule w).time)
        (Cell.faceCorners (bookFlips w)[x.1.1] x.2) (0, 0, τ x (0, 0, s))) := by
  have hD := P.isDrawn_system_map (he := by rw [hB, image_empty]) hB hS hh hT
  obtain ⟨h₀, h₁, η, hη, he₀, he₁⟩ := Cell.time_ends (bookSchedule w)
  obtain ⟨p, i, hp, hspan, ht, hcor⟩ :=
    hD.exists_table hS (fun m => (bookSchedule w).valid m.isLt) x hs
  exact (Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) hη he₀ he₁
    (Stages.contDiff_staircase _ _) (hcor ▸ (Cell.isLocalDiffeomorphAt_bookChart_lane P
      (monodromy_bookWord w) (bookSchedule w) hp i ht hspan).1)).1.mdifferentiableAt (by simp)

include H hcF hzero hT hℓ hS in
/-- **In the middle a lifted tetrahedron is the old one.** -/
theorem image_lift_middlePiece (k : Fin (bookFlips w).length) :
    Figure.image (𝓡∂ (2 + 1)) (((P.system hh hB).map e he).chart k)
        (Cell.middlePiece (((P.system hh hB).map e he).positive k) (fun j => D.obj (k, j))
          (Arrow.mk (D.coupon k)) fun j => r (k, j)) =
      Figure.image (𝓡∂ (2 + 1)) (fun q => (ℓ k (simplexPoint q) : V.carrier))
        (Cell.middlePiece (((P.system hh hB).map e he).positive k) (fun j => D.obj (k, j))
          (Arrow.mk (D.coupon k)) fun j => r (k, j)) := by
  let 𝒯 := (P.system hh hB).map e he
  let φl : Fin (bookFlips w).length → ℝ × ℝ × ℝ → V.carrier :=
    fun k q => (ℓ k (simplexPoint q) : V.carrier)
  have hchart : ∀ x, 𝒯.chart k x =
      e (((heightLayering hh).system P.isBookMap_bookMap).chart k x) := fun x =>
    ((P.system hh hB).chart_map e he k x).trans (congrArg e
      (TetraSystem.chart_map ((heightLayering hh).system P.isBookMap_bookMap)
        (Homeomorph.refl _) _ k x))
  have hfix : ∀ q ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      (∀ j, ∀ s ∈ Ioc 0 (r (k, j)), q ≠ inward j 0 0 s) → 𝒯.chart k =ᶠ[𝓝 q] φl k :=
    fun q hq hne => by
      filter_upwards [eventually_lift_middle H hcF hzero hT hℓ hS k hq hne] with x hx
      exact (hchart x).trans hx.symm
  have hr' : ∀ j, 0 < r (k, j) ∧ r (k, j) ≤ 17 / 200 := fun j => hT.reach (k, j)
  have hdk : ∀ j, ∀ s ∈ Ioc 0 (r (k, j)), DualModel.leg j (1 - 20 / 17 * s) =
      inward j 0 0 s := fun j s hs =>
    (Cell.leg_eq_faceDiffeo j ⟨hs.1.le, hs.2.trans (hr' j).2⟩).trans
      (TetraSystem.faceDiffeo_apply _ _)
  refine Cell.image_congr_germ (fun z hz => ?_) fun w' hw => ?_
  · simp only [Cell.middlePiece, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion,
      curveFigureOn] at hz
    obtain ⟨j, t', ht, _, -, _, -, _, rfl⟩ := hz
    have ht1 : t' < 1 := by linarith [ht.2, (hr' j).1]
    refine hfix _ (Or.inr (mem_iUnion.2 ⟨j, t', ⟨ht.1, ht1⟩, rfl⟩)) fun j' s hs e' => ?_
    obtain ⟨rfl, rfl⟩ := DualModel.leg_injective ht.1
      (by linarith [hs.2, (hr' j').2]) (e'.trans (hdk j' s hs).symm)
    linarith [ht.2, hs.2]
  · obtain rfl : w' = _ := hw
    funext q
    have hq : ((q : ℝ × ℝ).1, if 𝒯.positive k then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2) ∈
        unitSquare := by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := q.2
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      split <;> constructor <;> simp only <;> linarith
    refine (hfix _ (Or.inl ⟨_, hq, rfl⟩) fun j' s hs e' => ?_).self_of_nhds
    exact DualModel.leg_ne_square (by linarith [hs.2, (hr' j').2]) hq
      ((hdk j' s hs).trans e'.symm)

include hΦ H hc hcF hzero hT hℓ hχ hκh hB hS in
/-- **A lifted piece is its middle with the strands at the pushed times.** -/
theorem image_lift_pieceFigure (k : Fin (bookFlips w).length) :
    Figure.image (𝓡∂ (2 + 1)) (fun q => (ℓ k (simplexPoint q) : V.carrier))
        (DualModel.pieceFigure (((P.system hh hB).map e he).positive k) (fun j => D.obj (k, j))
          (Arrow.mk (D.coupon k))) =
      Figure.image (𝓡∂ (2 + 1)) (fun q => (ℓ k (simplexPoint q) : V.carrier))
          (Cell.middlePiece (((P.system hh hB).map e he).positive k) (fun j => D.obj (k, j))
            (Arrow.mk (D.coupon k)) fun j => r (k, j)) ⊔
        ⨆ j, faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl _) (k, j)
          ((fun s => pushTime (heightLayering hh) ρ χ τ (k, j) (0, 0, s)) ''
            Ioc 0 (r (k, j))) := by
  have hcen : ContDiff ℝ ∞ (centres (bookWord w) ∘ (bookSchedule w).time) :=
    Cell.contDiff_centres_time (bookSchedule w)
  have hlane := fun x s (hs : s ∈ Icc 0 (r x)) => mdifferentiableAt_chart_lane hT hB hS x hs
  let θ := pushTime (heightLayering hh) ρ χ τ
  rw [Cell.pieceFigure_eq_sup _ _ _ fun j => hT.reach (k, j), DefectTQFT.image_sup]
  refine congrArg (_ ⊔ ·) (Cell.IsDrawn.image_legEnds
      (idx := Equiv.refl (Fin (bookFlips w).length)) (τ := τ) (d := r) (D := D) hcen hlane k
      (fun q => (ℓ k (simplexPoint q) : V.carrier)) (fun j => θ (k, j)) ?_ ?_
      (fun j s hs => deriv_pushTime hΦ H hcF hzero hT hχ hκh hB hS (k, j)
        (Ioc_subset_Icc_self hs))
      fun j => (image_mono Ioc_subset_Icc_self).trans
        (image_pushTime_subset H hc hcF hzero hT hB hS (k, j)))
  · intro j s hs
    exact (hΦ.isLocalDiffeomorphAt_lift H hc hcF hzero hT hℓ hχ hκh hB hS k
      (Cell.ray_mem_piece j ⟨hs.1, hs.2.trans (hT.reach (k, j)).2⟩)).1.mdifferentiableAt
        (by simp)
  · intro j s hs
    have hn : {z : ℝ × ℝ × ℝ | 0 ≤ z.2.2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ), s) :=
      mem_of_superset ((isOpen_lt continuous_const
        (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)).mem_nhds hs.1)
        fun z (hz : 0 < z.2.2) => hz.le
    have h₁ := hΦ.eventually_lift_lane H hμ hc hcF hzero hT hℓ (k, j)
      (Ioc_subset_Icc_self hs)
    rw [nhdsWithin_eq_nhds.2 hn] at h₁
    exact h₁

include hΦ H hc hcF hzero hT hℓ hχ hκh hB hS in
/-- **A crossing of the pushed book** is the point of the strand at the pushed time of the
face. -/
theorem image_lift_crossFigure (k : Fin (bookFlips w).length) (l : Fin 4)
    {sw : ℝ × ℝ × ℝ → V.carrier}
    (hsw₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) sw 0)
    (hsw : ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      sw (z.1, z.2.1, -outward (((P.system hh hB).map e he).outgoing (k, l)) * z.2.2) =
        (ℓ k (simplexPoint (inward l z.1 z.2.1 z.2.2)) : V.carrier)) :
    Figure.image (𝓡∂ (2 + 1)) sw (DualModel.crossFigure (D.obj (k, l))) =
      faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl _) (k, l)
        {pushTime (heightLayering hh) ρ χ τ (k, l) 0} := by
  have h0 : (0 : ℝ) ∈ Icc 0 (r (k, l)) := left_mem_Icc.2 (hT.reach (k, l)).1.le
  obtain ⟨hθd, hθp⟩ := deriv_pushTime hΦ H hcF hzero hT hχ hκh hB hS (k, l) h0
  have hlane := fun x s (hs : s ∈ Icc 0 (r x)) => mdifferentiableAt_chart_lane hT hB hS x hs
  have hΛ := Cell.IsDrawn.mdifferentiableAt_lane (𝒯 := (P.system hh hB).map e he)
    (idx := Equiv.refl (Fin (bookFlips w).length))
    (Cell.contDiff_centres_time (bookSchedule w)) hlane (k, l)
    (image_pushTime_subset H hc hcF hzero hT hB hS (k, l) ⟨0, h0, rfl⟩)
  refine image_crossFigure_of_side ?_ (Cell.abs_sense _ _) hsw₀ hΛ hθd hθp ?_ _
  · cases ((P.system hh hB).map e he).outgoing (k, l) <;> simp [outward]
  · filter_upwards [hsw, hΦ.eventually_lift_lane H hμ hc hcF hzero hT hℓ (k, l) h0] with z hz hz'
    exact hz.trans hz'

include hT hB hS in
/-- **The dual graph of the book** is made of the middles and the strands along the rays. -/
theorem innerFigure_eq_middles (hr : ∀ x, r x < ε x.1) :
    D.innerFigure =
      (⨆ k : Fin (bookFlips w).length, Figure.image (𝓡∂ (2 + 1))
        (((P.system hh hB).map e he).chart k)
        (Cell.middlePiece (((P.system hh hB).map e he).positive k) (fun j => D.obj (k, j))
          (Arrow.mk (D.coupon k)) fun j => r (k, j))) ⊔
      ⨆ x : Fin (bookFlips w).length × Fin 4,
        faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl _) x
          ((fun s => τ x (0, 0, s)) '' Icc 0 (r x)) := by
  let 𝒯 := (P.system hh hB).map e he
  let Ψ := bookChart P.quot (bookWord w) (bookSchedule w).time
  let cen := centres (bookWord w) ∘ (bookSchedule w).time
  let G' := faceStretch D Ψ cen (Equiv.refl (Fin (bookFlips w).length))
  have hD : Cell.IsDrawn 𝒯 Ψ cen (bookFlips w) S (Equiv.refl _) τ
      (heightLayering hh).faceLevel r := P.isDrawn_system_map hB hS hh hT
  have hcen : ContDiff ℝ ∞ cen := Cell.contDiff_centres_time (bookSchedule w)
  have hlane := fun x s (hs : s ∈ Icc 0 (r x)) => mdifferentiableAt_chart_lane hT hB hS x hs
  have hreg := P.isRegular_system_map (he := he) hB hS hh hT
  have hwindow : ∀ (m : Fin (bookFlips w).length) (s : ℝ),
      |((bookFlips w).length : ℝ) * s - ((m : ℕ) + 1 / 2)| ≤ 1 / 10 →
        cen s = cen (((m : ℕ) + 1 / 2) / (bookFlips w).length) := fun m s hs => by
    simp only [cen]
    rw [Cell.centres_time_middle]
    exact Cell.centres_time_of_window _ m hs
  have hpiece := fun k => (hD.image_pieceFigure hcen hlane (D := D) hreg k (hS k)
    (fun j => hr (k, j)) (by
      simp only [cen]
      rw [Cell.centres_time_middle]
      exact (bookSchedule w).coeff_smul_position k) (hwindow k) (fun p hp => by
      obtain ⟨h₀, h₁, η, hη, he₀, he₁⟩ := Cell.time_ends (bookSchedule w)
      exact (Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) hη he₀ he₁
        (Stages.contDiff_staircase _ _) (Cell.spider_mem_straightDomain (bookSchedule w)
          (Cell.quot_one P (monodromy_bookWord w)) hS k
          (Cell.piece_subset_openTetrahedron hp))).1.mdifferentiableAt (by simp))).1
  refine (congrArg₂ (· ⊔ ·) (iSup_congr fun k => (hpiece k).trans
    (congrArg (· ⊔ _) (hD.image_middlePiece k).symm)) rfl).trans ?_
  rw [iSup_sup_eq, sup_assoc]
  congr 1
  have hsplit : ∀ x, (fun s => τ x (0, 0, s)) '' Icc 0 (r x) =
      (fun s => τ x (0, 0, s)) '' Ioc 0 (r x) ∪ {(heightLayering hh).faceLevel x} :=
    fun x => by
      rw [← Icc_union_Ioc_eq_Icc (le_refl (0 : ℝ)) (hT.reach x).1.le, image_union, Icc_self,
        image_singleton, union_comm]
      simp [← Prod.zero_eq_mk, hD.time_zero x]
  refine Eq.trans (congrArg₂ (· ⊔ ·)
    (iSup_prod (f := fun x => G' x ((fun s => τ x (0, 0, s)) '' Ioc 0 (r x)))).symm ?_)
    (iSup_sup_eq.symm.trans (iSup_congr fun x =>
      ((congrArg (G' x) (hsplit x)).trans (Cell.faceStretch_union (D := D) x _ _)).symm))
  refine le_antisymm (iSup₂_le fun x y => iSup_le fun hxy => ?_) (iSup_le fun x => ?_)
  · rw [(hD.image_crossFigure hcen hlane hxy.1 hxy.2).1]
    exact le_iSup (fun x => G' x {(heightLayering hh).faceLevel x}) x
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
      (Option.some_ne_none _ : 𝒯.mate x ≠ none)
    cases ho : 𝒯.outgoing x
    · have hy' : 𝒯.outgoing y = true := by simpa [ho] using 𝒯.outgoing_mate hy
      obtain ⟨h₁, h₂⟩ := hD.image_crossFigure hcen hlane (D := D) (𝒯.mate_symm _ _ hy) hy'
      exact le_iSup₂_of_le y x
        (le_iSup_of_le ⟨𝒯.mate_symm _ _ hy, hy'⟩ (h₂.trans h₁.symm).le)
    · exact le_iSup₂_of_le x y
        (le_iSup_of_le ⟨hy, ho⟩ (hD.image_crossFigure hcen hlane hy ho).1.ge)

include hΦ H hc hcF hzero hT hℓ hχ hκh hS in
/-- **The pieces and crossings of the pushed book make the dual graph of the book off the
lenses.** -/
theorem figureWithin_innerFigure (hr : ∀ x, r x < ε x.1)
    {sw : Fin (bookFlips w).length → Fin 4 → ℝ × ℝ × ℝ → V.carrier}
    (hsw₀ : ∀ k l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (sw k l) 0)
    (hsw : ∀ k l, ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      sw k l (z.1, z.2.1,
          -outward (((P.system hh hB).map e he).outgoing (k, l)) * z.2.2) =
        (ℓ k (simplexPoint (inward l z.1 z.2.1 z.2.2)) : V.carrier)) :
    figureWithin D.innerFigure (⋃ j, Φ j '' {y | y.1 ∈ openRounded (g j)})ᶜ =
      (⨆ k, Figure.image (𝓡∂ (2 + 1)) (fun p => (ℓ k (simplexPoint p) : V.carrier))
        (DualModel.pieceFigure (((P.system hh hB).map e he).positive k)
          (fun l => D.obj (k, l)) (Arrow.mk (D.coupon k)))) ⊔
      ⨆ (k) (l), Figure.image (𝓡∂ (2 + 1)) (sw k l)
        (DualModel.crossFigure (D.obj (k, l))) := by
  simp only [hΦ.image_lift_pieceFigure H hμ hc hcF hzero hT hℓ hχ hκh hB hS D,
    fun k l => hΦ.image_lift_crossFigure H hμ hc hcF hzero hT hℓ hχ hκh hB hS D k l (hsw₀ k l)
      (hsw k l)]
  rw [hΦ.compl_lenses H hμ, innerFigure_eq_middles hT hB hS D hr, figureWithin_sup,
    figureWithin_iSup, figureWithin_iSup, iSup_sup_eq, sup_assoc]
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun k => ?_) ?_
  · rw [image_lift_middlePiece H hμ hcF hzero hT hℓ hB hS D k]
    exact figureWithin_image_of_mem (fun z _ => (ℓ k _).2) fun w' _ q => (ℓ k _).2
  · let G' := faceStretch D (bookChart P.quot (bookWord w) (bookSchedule w).time)
      (centres (bookWord w) ∘ (bookSchedule w).time) (Equiv.refl (Fin (bookFlips w).length))
    let θ := fun x (s : ℝ) => pushTime (heightLayering hh) ρ χ τ x (0, 0, s)
    refine ((iSup_congr fun x => ?_).trans iSup_sup_eq).trans (congrArg₂ (· ⊔ ·)
      (iSup_prod (f := fun x => G' x (θ x '' Ioc 0 (r x))))
      (iSup_prod (f := fun x => G' x {θ x 0})))
    rw [figureWithin_faceStretch H hμ hc hcF hzero hT hB hS D x]
    refine (congrArg (G' x) ?_).trans (Cell.faceStretch_union (D := D) x _ _)
    rw [union_comm, ← image_singleton (f := θ x), ← image_union, ← Icc_self,
      Icc_union_Ioc_eq_Icc le_rfl (hT.reach x).1.le]

end IsLensFamily

end FieldTheoryResults.Orbifold

end
