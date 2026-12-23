/-
Paths leaving a piece across a surface embedded in its boundary.
-/
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.Manifold3.Heegaard
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A surface embedded in the boundary of a piece

The defining function of the piece is zero along the surface, so its differential kills the tangent
plane, and a path with velocity `v`, `df v > 0`, leaves the piece transversally to the surface.

## Main results

* `FiniteTypeFoundations.IsBoundaryOrientedEmbedding.range_subset_surface`: with the boundary of
  the first piece of a Heegaard splitting the surface lies in the Heegaard surface;
* `FiniteTypeFoundations.IsBoundaryOrientedEmbedding.exists_outwardPath`: the path.
-/

open Filter Topology Module Set
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation I S} {oM : Manifold.Orientation (𝓡 3) M}
  {H₁ H₂ : Set M} {e : S → M}

/-- A surface in the boundary of the first piece of a Heegaard splitting lies in the Heegaard
surface. -/
theorem IsBoundaryOrientedEmbedding.range_subset_surface [T2Space M] {g : ℕ}
    (he : IsBoundaryOrientedEmbedding o oM H₁ e)
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) : range e ⊆ H₁ ∩ H₂ := by
  refine he.2.2.1.trans fun y hy => ⟨hH.isClosed_fst.frontier_subset hy, ?_⟩
  rw [frontier_eq_closure_inter_closure] at hy
  exact hH.isClosed_snd.closure_subset_iff.2
    (fun z hz => (eq_univ_iff_forall.1 hH.union_eq_univ z).resolve_left hz) hy.2

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a point where `H₁` is the side `f ≤ 0` the frontier of `H₁` lies in `f = 0`. -/
theorem eventually_eq_zero_of_mem_frontier {f : M → ℝ} {p : M}
    (hf : ∀ᶠ y in 𝓝 p, ContinuousAt f y) (hloc : ∀ᶠ y in 𝓝 p, y ∈ H₁ ↔ f y ≤ 0) :
    ∀ᶠ y in 𝓝 p, y ∈ frontier H₁ → f y = 0 := by
  filter_upwards [hf, hloc.eventually_nhds] with y hy hy' hfr
  rcases lt_trichotomy (f y) 0 with h | h | h
  · exact absurd (mem_interior_iff_mem_nhds.2 (by
      filter_upwards [hy.eventually_lt_const h, hy'] with z h1 h2
      exact h2.2 h1.le)) hfr.2
  · exact h
  · obtain ⟨z, ⟨h1, h2⟩, hz⟩ := mem_closure_iff_nhds.1 hfr.1 _
      ((hy.eventually_const_lt h).and hy')
    exact absurd (h2.1 hz) (not_le.2 h1)

omit [IsManifold I ∞ S] in
/-- The differential of a defining function of `H₁` kills the tangent plane of the surface. -/
theorem mfderiv_definingFunction_eq_zero (he : ContMDiff I (𝓡 3) ∞ e)
    (hfr : range e ⊆ frontier H₁) {f : M → ℝ} {x : S}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f (e x))
    (hloc : ∀ᶠ y in 𝓝 (e x), y ∈ H₁ ↔ f y ≤ 0) (w : TangentSpace I x) :
    mfderiv (𝓡 3) 𝓘(ℝ) f (e x) (mfderiv I (𝓡 3) e x w) = 0 := by
  have hc : ∀ᶠ y in 𝓝 (e x), ContinuousAt f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun _ h => h.continuousAt
  have hzero : f ∘ e =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    ((he.continuous.tendsto x).eventually (eventually_eq_zero_of_mem_frontier hc hloc)).mono
      fun z hz => hz (hfr ⟨z, rfl⟩)
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((he x).mdifferentiableAt (by simp))
  rw [hzero.mfderiv_eq, mfderiv_const] at h
  exact (DFunLike.congr_fun h w).symm

/-- Through each point of `M` some path has a given velocity. -/
theorem exists_path_velocity (p : M) (v : TangentSpace (𝓡 3) p) :
    ∃ γ : ℝ → M, γ 0 = p ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
      mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ) = v := by
  let φ := extChartAt (𝓡 3) p
  have hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ p :=
    mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hD : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm (φ p) :=
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target p)).mdifferentiableAt
      (by simp)
  have hDA : ∀ u, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm (φ p)
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ p u) = u := by
    intro u
    have h := mfderiv_comp p hD hA
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := φ.symm ∘ φ) (f := id)
      (eventually_of_mem (extChartAt_source_mem_nhds p) fun z hz => φ.left_inv hz),
      mfderiv_id] at h
    exact (DFunLike.congr_fun h u).symm
  let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ p v
  let l : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => φ p + t • w
  have hl0 : l 0 = φ p := by simp [l]
  have hl : HasDerivAt l w 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ p)
  have hld : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) l 0 :=
    hl.differentiableAt.mdifferentiableAt
  refine ⟨φ.symm ∘ l, by simp [hl0, φ], (hl0 ▸ hD).comp 0 hld, ?_⟩
  rw [mfderiv_comp 0 (hl0 ▸ hD) hld, mfderiv_eq_fderiv]
  refine (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm (l 0)) hl.deriv).trans ?_
  rw [hl0]
  exact hDA v

/-- **The outward path**: at the image of an interior point some path with velocity outside the
tangent plane is outside `H₁` after time `0` and inside before, and this velocity orients the
surface. -/
theorem IsBoundaryOrientedEmbedding.exists_outwardPath
    (he : IsBoundaryOrientedEmbedding o oM H₁ e) {x : S} (hx : x ∉ I.boundary S) :
    ∃ h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)),
      ∃ γ : ℝ → M, γ 0 = e x ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∉ H₁) ∧ (∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ interior H₁) ∧
        let v : TangentSpace (𝓡 3) (e x) := mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)
        (∀ w, mfderiv I (𝓡 3) e x w ≠ v) ∧
          ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
            (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
              (TangentSpace (𝓡 3) (e x))),
            c (Fin.cast h 0) = v →
              (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡 3) e x (b i)) →
                (b.orientation = o.toFun x ↔ c.orientation = oM.toFun (e x)) := by
  obtain ⟨hes, -, hfr, -, h, hp⟩ := he
  obtain ⟨f, v, hf, hf0, hloc, hv, hor⟩ := hp x hx
  obtain ⟨γ, hγ0, hγ, hγv⟩ := exists_path_velocity (e x) v
  refine ⟨h, γ, hγ0, hγ, ?_⟩
  have hd : HasDerivAt (f ∘ γ) (mfderiv (𝓡 3) 𝓘(ℝ) f (e x) v) 0 := by
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f (γ 0) := hγ0 ▸ hf.mdifferentiableAt (by simp)
    have e1 := mfderiv_comp 0 hg hγ
    rw [mfderiv_eq_fderiv, hγ0] at e1
    have e2 := ((hg.comp 0 hγ).differentiableAt).hasDerivAt
    rw [deriv, e1] at e2
    exact hγv ▸ e2
  have ht : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (e x)) := hγ0 ▸ hγ.continuousAt.tendsto
  have hc : ∀ᶠ y in 𝓝 (e x), ContinuousAt f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun _ h => h.continuousAt
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (f ∘ γ) 0 t :=
    hs.eventually (lt_mem_nhds (show (0 : ℝ) < _ from hv))
  refine ⟨?_, ?_, fun w hw => ?_, fun b c hc' => hor b c (hc'.trans hγv)⟩
  · filter_upwards [hsl.filter_mono (nhdsWithin_mono 0 fun t (h : 0 < t) => h.ne'),
      (ht.mono_left nhdsWithin_le_nhds).eventually hloc, self_mem_nhdsWithin] with t h1 h2 h3 h4
    rw [slope_def_field, show (f ∘ γ) 0 = 0 by simp [hγ0, hf0], sub_zero, sub_zero] at h1
    exact ((div_pos_iff_of_pos_right h3).1 h1).not_ge (h2.1 h4)
  · filter_upwards [hsl.filter_mono (nhdsWithin_mono 0 fun t (h : t < 0) => h.ne),
      (ht.mono_left nhdsWithin_le_nhds).eventually (hloc.eventually_nhds.and hc),
      self_mem_nhdsWithin] with t h1 h2 h3
    rw [slope_def_field, show (f ∘ γ) 0 = 0 by simp [hγ0, hf0], sub_zero, sub_zero] at h1
    refine mem_interior_iff_mem_nhds.2 ?_
    have hneg : f (γ t) < 0 := by
      rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h h3.not_gt
      · exact h
    filter_upwards [h2.1, h2.2.eventually_lt_const hneg] with z hz hz'
    exact hz.2 hz'.le
  · have h0 := mfderiv_definingFunction_eq_zero hes hfr hf hloc w
    rw [hγv] at hw
    rw [hw] at h0
    exact (ne_of_gt hv) h0

end FiniteTypeFoundations

end
