/-
The framing of a glued graph at the seam.
-/
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The framing of a glued graph at the seam

The figure of a gluing is prescribed off the seam only.  Near a seam point it is, on the side of
the first piece, the vertical ribbon over the marked point, framed by minus the vector of the
point pushed along the collar.  By continuity the drawn normal of the glued graph at the seam
point is the same pushed vector, up to a positive factor and a multiple of the velocity.

## Main results

* `CGP.DecoratedCobordism.exists_segment_reading`: the segment through a seam point, read in the
  drawing of the gluing.
* `CGP.DecoratedCobordism.eventually_exists_drawn_at_segment`: the drawing near the seam.
* `CGP.DecoratedCobordism.exists_framing_at_seam`.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 Set Filter Manifold
open RibbonGraphB (cross3)

noncomputable section

namespace CGP

/-- A vector with vanishing product with a vector that is not zero is a multiple of it. -/
theorem exists_smul_eq_of_cross3_eq_zero {T V : ℝ × ℝ × ℝ} (hV : V ≠ 0) (h : cross3 T V = 0) :
    ∃ k : ℝ, T = k • V := by
  obtain ⟨a, b, c⟩ := T
  obtain ⟨x, y, z⟩ := V
  simp only [cross3, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hx : x ≠ 0
  · refine ⟨a / x, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
  rw [not_not] at hx
  by_cases hy : y ≠ 0
  · refine ⟨b / y, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
  rw [not_not] at hy
  have hz : z ≠ 0 := fun hz => hV (by simp [hx, hy, hz])
  refine ⟨c / z, ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

/-- The vector product with a multiple of itself vanishes. -/
theorem cross3_smul_self (k : ℝ) (V : ℝ × ℝ × ℝ) : cross3 (k • V) V = 0 := by
  simp only [cross3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk_eq_zero]
  exact ⟨by ring, by ring, by ring⟩

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}
  {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}

/-- The segment through a seam point over a marked point, read in the drawing: the points, the
velocities, and minus the vector of the point pushed along the bicollar. -/
theorem exists_segment_reading
    (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂)
    (p : MarkedPoint r S'.surface) (h : X.graph.nhd.Nonempty) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ X.graph.nhd)
    (hqx : X.graph.chart h q = bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, p.pt)) :
    ∃ G V W : ℝ → ℝ × ℝ × ℝ, G 0 = q ∧ ContinuousAt G 0 ∧ ContinuousAt V 0 ∧
      ContinuousAt W 0 ∧ LinearIndependent ℝ ![V 0, W 0] ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), G τ ∈ X.graph.nhd ∧
        X.graph.chart h (G τ) = bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (τ, p.pt) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h) (G τ) (W τ) : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (τ, y)) p.pt (-p.vec) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h) (G τ) (V τ) : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
            (fun t => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (t, p.pt)) τ 1 ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (t, p.pt)) τ := by
  set φ := X.graph.chart h
  set β := bicollar M₁.toBordismB M₂.toBordismB j₁ j₂
  obtain ⟨Φ, hΦs, hΦ⟩ := hg.isLocalDiffeomorphAt_bicollar p.pt
  have hφat : ∀ z ∈ X.graph.nhd, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz =>
    (X.graph.contMDiffOn_chart h).contMDiffAt (X.graph.isOpen_nhd.mem_nhds hz)
  obtain ⟨Θ, hΘs, hΘ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    BoundarylessManifold.isInteriorPoint
    (mem_of_superset (X.graph.isOpen_nhd.mem_nhds hq) hφat)
    (X.graph.bijective_mfderiv_chart h hq)
  -- the bicollar read in the drawing
  set e := extChartAt (𝓡 2) p.pt
  have he : e.symm (e p.pt) = p.pt := e.left_inv (mem_extChartAt_source p.pt)
  set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun z => Θ.symm (β (z.1, e.symm z.2))
  have hΘq : β (0, p.pt) = Θ q := hqx.symm.trans (hΘ hΘs)
  have hβ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β (0, p.pt) :=
    (hg.isLocalDiffeomorphAt_bicollar p.pt).contMDiffAt
  have hesm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e.symm (e p.pt) :=
    (contMDiffOn_extChartAt_symm p.pt).contMDiffAt (extChartAt_target_mem_nhds p.pt)
  have hpair : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, e.symm z.2)) (0, e p.pt) :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      (ContMDiffAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (0, e p.pt)
        (g := e.symm) (f := Prod.snd) hesm contDiff_snd.contMDiff.contMDiffAt)
  have hgs : ContDiffAt ℝ ∞ g (0, e p.pt) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    refine ContMDiffAt.comp_of_eq (Θ.symm.contMDiffOn.contMDiffAt
      (Θ.open_target.mem_nhds (Θ.map_source hΘs))) ?_ (by rw [he]; exact hΘq)
    exact hβ.comp_of_eq hpair (by rw [he])
  have hg0 : g (0, e p.pt) = q := by
    show Θ.symm (β (0, e.symm (e p.pt))) = q
    rw [he, hΘq]
    exact Θ.left_inv hΘs
  -- the horizontal vector and the velocity of the segment, read in the drawing
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e p.pt) w =
        (-p.vec : EuclideanSpace ℝ (Fin 2)) := by
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2)
      (mem_extChartAt_target p.pt)
    rw [show mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (range (𝓡 2)) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm by
        rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]] at hinv
    exact hinv.surjective _
  have hread : ∀ᶠ τ in 𝓝 (0 : ℝ), g (τ, e p.pt) ∈ X.graph.nhd ∧
      φ (g (τ, e p.pt)) = β (τ, p.pt) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (g (τ, e p.pt))
          (fderiv ℝ g (τ, e p.pt) (0, w)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (τ, y)) p.pt (-p.vec) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (g (τ, e p.pt))
          (fderiv ℝ g (τ, e p.pt) (1, 0)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => β (t, p.pt)) τ 1 ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => β (t, p.pt)) τ := by
    have hline : Tendsto (fun τ : ℝ => ((τ, e p.pt) : ℝ × EuclideanSpace ℝ (Fin 2))) (𝓝 0)
        (𝓝 (0, e p.pt)) := (continuous_id.prodMk continuous_const).tendsto _
    have hpc : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, e.symm z.2))
        (0, e p.pt) := hpair.continuousAt
    have htgt : ∀ᶠ z in 𝓝 ((0 : ℝ), e p.pt), β (z.1, e.symm z.2) ∈ Θ.target :=
      (hβ.continuousAt.comp_of_eq hpc (by rw [he])).preimage_mem_nhds
        (Θ.open_target.mem_nhds (show β (0, e.symm (e p.pt)) ∈ Θ.target by
          rw [he, hΘq]; exact Θ.map_source hΘs))
    have hbase : ∀ᶠ z in 𝓝 ((0 : ℝ), e p.pt), g z ∈ X.graph.nhd ∧
        φ (g z) = β (z.1, e.symm z.2) := by
      filter_upwards [htgt, (hgs.continuousAt.preimage_mem_nhds
        (hg0.symm ▸ inter_mem (X.graph.isOpen_nhd.mem_nhds hq) (Θ.open_source.mem_nhds hΘs)))]
        with z hz hz'
      exact ⟨hz'.1, (hΘ hz'.2).trans (Θ.right_inv hz)⟩
    have hsmooth : ∀ᶠ z in 𝓝 ((0 : ℝ), e p.pt), ContDiffAt ℝ 1 g z ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β (z.1, e.symm z.2) := by
      have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), e p.pt), ContDiffAt ℝ 1 g z :=
        (hgs.of_le (by simp)).eventually (by simp)
      filter_upwards [h1, hpc.preimage_mem_nhds (show Φ.source ∈ 𝓝 ((0 : ℝ), e.symm (e p.pt)) by
        rw [he]; exact Φ.open_source.mem_nhds hΦs)] with z hz hz'
      exact ⟨hz, (Φ.contMDiffOn.congr fun y hy => hΦ hy).contMDiffAt
        (Φ.open_source.mem_nhds hz')⟩
    filter_upwards [hline.eventually hbase, hline.eventually hbase.eventually_nhds,
      hline.eventually hsmooth] with τ hτ hτn hτs
    obtain ⟨hgd, hβd⟩ := hτs
    rw [he] at hβd hτ
    have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) g
        (τ, e p.pt) := (hgd.differentiableAt (by simp)).mdifferentiableAt
    have hφm := (hφat _ hτ.1).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hee : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e p.pt) :=
      hesm.mdifferentiableAt (by simp)
    refine ⟨hτ.1, hτ.2, ?_, ?_, (hβd.comp_of_eq (f := fun t : ℝ => (t, p.pt))
      (contMDiffAt_id.prodMk contMDiffAt_const) rfl).mdifferentiableAt (by simp)⟩
    · have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => (τ, z))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (e p.pt) :=
        hasFDerivAt_prodMk_right τ (e p.pt)
      have hy : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (τ, y)) p.pt :=
        (hβd.comp_of_eq (contMDiffAt_const.prodMk contMDiffAt_id) rfl).mdifferentiableAt
          (by simp)
      have hev : (φ ∘ g ∘ fun z : EuclideanSpace ℝ (Fin 2) => (τ, z)) =ᶠ[𝓝 (e p.pt)]
          ((fun y => β (τ, y)) ∘ e.symm) := by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto (e p.pt)).eventually hτn]
          with z hz
        exact hz.2
      have e1 := hev.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓡∂ (2 + 1))
      rw [mfderiv_comp (e p.pt) hφm (hgm.comp _ hι.differentiableAt.mdifferentiableAt),
        mfderiv_comp (e p.pt) hgm hι.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        mfderiv_eq_fderiv, hι.fderiv,
        mfderiv_comp_of_eq (g := fun y => β (τ, y)) hy hee he] at e1
      refine (DFunLike.congr_fun e1 w).trans ?_
      show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (τ, y)) (e.symm (e p.pt))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e p.pt) w) = _
      rw [hw, he]
    · have hι : HasDerivAt (fun t : ℝ => (t, e p.pt))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (e p.pt))
      have hev : (φ ∘ g ∘ fun t : ℝ => (t, e p.pt)) =ᶠ[𝓝 τ] fun t => β (t, p.pt) := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto τ).eventually hτn]
          with t ht
        exact ht.2.trans (by rw [he]; rfl)
      have e1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
      rw [mfderiv_comp τ hφm (hgm.comp τ hι.differentiableAt.mdifferentiableAt),
        mfderiv_comp τ hgm hι.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        mfderiv_eq_fderiv, hι.hasFDerivAt.fderiv] at e1
      refine Eq.trans ?_ (DFunLike.congr_fun e1 (1 : ℝ))
      show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (g (τ, e p.pt))
        (fderiv ℝ g (τ, e p.pt)
          (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) 1))
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hinjg : Function.Injective (fderiv ℝ g (0, e p.pt)) := by
    have hev : (φ ∘ g) =ᶠ[𝓝 ((0 : ℝ), e p.pt)]
        β ∘ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, e.symm z.2) := by
      have hc : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => β (z.1, e.symm z.2))
          (0, e p.pt) := hβ.continuousAt.comp_of_eq hpair.continuousAt (by rw [he])
      filter_upwards [hc.preimage_mem_nhds (Θ.open_target.mem_nhds
          (show β (0, e.symm (e p.pt)) ∈ Θ.target by rw [he, hΘq]; exact Θ.map_source hΘs)),
        hgs.continuousAt.preimage_mem_nhds (hg0.symm ▸ Θ.open_source.mem_nhds hΘs)] with z hz hz'
      exact (hΘ hz').trans (Θ.right_inv hz)
    have hbij : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, p.pt)) :=
      ((hg.isLocalDiffeomorphAt_bicollar p.pt).mfderivToContinuousLinearEquiv (by simp)).injective
    have hei : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e p.pt)) := by
      have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2)
        (mem_extChartAt_target p.pt)
      rw [show mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (range (𝓡 2)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm by
          rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]] at hinv
      exact hinv.injective
    have e1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp _ (by rw [hg0]; exact (hφat q hq).mdifferentiableAt (by simp))
      (hgs.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_comp_of_eq ((hg.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
        (hpair.mdifferentiableAt (by simp)) (by rw [he]), mfderiv_eq_fderiv] at e1
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e2 : (0 : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, e.symm (e p.pt))
          (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
            (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, e.symm z.2)) (0, e p.pt) v) := by
      refine Eq.trans ?_ (DFunLike.congr_fun e1 v)
      show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (g (0, e p.pt))
        (fderiv ℝ g (0, e p.pt) v)
      rw [hv]
      exact (map_zero _).symm
    have e3 := (injective_iff_map_eq_zero _).1 (he.symm ▸ hbij) _ e2.symm
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)
        (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (0, e p.pt) :=
      differentiableAt_fst.mdifferentiableAt
    have hs' : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (0, e p.pt) :=
      differentiableAt_snd.mdifferentiableAt
    have hee : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e p.pt) :=
      hesm.mdifferentiableAt (by simp)
    have e4 := (DFunLike.congr_fun (mfderiv_prodMk hf (hee.comp_of_eq _ hs' rfl)) v).symm.trans e3
    obtain ⟨h1, h2⟩ := Prod.mk.inj e4
    have h1' : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)
        (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (0, e p.pt) v = 0 := h1
    have h2' : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 2)
        (e.symm ∘ (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → _)) (0, e p.pt) v = 0 := h2
    rw [mfderiv_eq_fderiv, fderiv_fst] at h1'
    have h2'' := hei (((DFunLike.congr_fun
      (mfderiv_comp ((0 : ℝ), e p.pt) hee hs') v).symm.trans h2').trans (map_zero _).symm)
    rw [mfderiv_eq_fderiv, fderiv_snd] at h2''
    exact Prod.ext h1' h2''
  have hw0 : w ≠ 0 := fun h0 => p.vec_ne_zero (neg_eq_zero.1 (by rw [← hw, h0]; exact map_zero _))
  have hline : ContinuousAt (fun τ : ℝ => ((τ, e p.pt) : ℝ × EuclideanSpace ℝ (Fin 2))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hdg : ∀ v, ContinuousAt (fun τ : ℝ => fderiv ℝ g (τ, e p.pt) v) 0 := fun v =>
    ((hgs.continuousAt_fderiv (by simp)).comp_of_eq hline rfl).clm_apply continuousAt_const
  refine ⟨fun τ => g (τ, e p.pt), fun τ => fderiv ℝ g (τ, e p.pt) (1, 0),
    fun τ => fderiv ℝ g (τ, e p.pt) (0, w), hg0, hgs.continuousAt.comp_of_eq hline rfl,
    hdg _, hdg _, LinearIndependent.pair_iff.2 fun x y hxy => ?_, hread⟩
  rw [← map_smul, ← map_smul, ← map_add] at hxy
  have := hinjg (hxy.trans (map_zero _).symm)
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_zero, add_zero, zero_add,
    smul_eq_mul, mul_one, mul_zero, smul_eq_zero] at this
  exact ⟨this.1, this.2.resolve_right hw0⟩

/-- Close to the seam, a point of the segment over a marked point of the middle surface is a
point of the drawing of the gluing, with velocity along the segment and framed by minus the vector
of the point. -/
theorem eventually_exists_drawn_at_segment
    (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂)
    (hfig : (M₁.graph.figure.map j₁).1 ⊆ X.graph.figure.1) {p : MarkedPoint r S'.surface}
    (hp : p ∈ S'.marks) (h : X.graph.nhd.Nonempty) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ z V W : ℝ × ℝ × ℝ, z ∈ X.graph.nhd →
      X.graph.chart h z = bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (-u, p.pt) →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h) z W : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (-u, y)) p.pt (-p.vec) →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h) z V : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (t, p.pt)) (-u) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (t, p.pt)) (-u) →
      ∃ x : Fin X.graph.diagram.graph.ribbons × ℝ, x.2 ∈ Icc (0 : ℝ) 1 ∧
        X.graph.diagram.strand x.1 x.2 = z ∧
        (∃ k : ℝ, deriv (X.graph.diagram.strand x.1) x.2 = k • V) ∧
        ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, W = b • X.graph.diagram.framing x.1 x.2 +
          c • deriv (X.graph.diagram.strand x.1) x.2 := by
  classical
  let D := X.graph.diagram
  set φ := X.graph.chart h
  set β := bicollar M₁.toBordismB M₂.toBordismB j₁ j₂
  have hinjφ : ∀ z ∈ X.graph.nhd,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z) := fun z hz =>
    (X.graph.bijective_mfderiv_chart h hz).injective
  have hpush : ∀ z ∈ M₁.graph.figure.1, (⟨j₁ z.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : X.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
      X.graph.figure.1 := fun z hz => hfig ⟨z, hz, rfl⟩
  obtain ⟨ε, hεfig, hεpos⟩ : ∃ ε : ℝ,
      {z ∈ M₁.graph.figure.1 |
          z.1 ∈ M₁.toBordismB.outCollar '' {q | halfLineCoord q.1 < ε}} =
        (verticalFigure (X := M₁.toBordismB.carrier) S'
          (fun t x => M₁.toBordismB.outCollar (halfLineMk (ε * (1 - t)), x))).1 ∧ 0 < ε := by
    obtain ⟨ε, hε, hε'⟩ := (M₁.graph.exists_outCollar_part.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε.2.1, hε'⟩
  filter_upwards [Ioo_mem_nhdsGT hεpos] with u hu
  intro z V W hun huφ huw huv hsd
  set t : ℝ := 1 - u / ε with ht
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := (div_lt_one hεpos).2 hu.2
      simp only [t]; linarith
    · have := div_pos hu.1 hεpos
      simp only [t]; linarith
  have hut : ε * (1 - t) = u := by simp only [t]; field_simp; ring
  set σp : ℝ := if p.positive then 1 else -1
  set c₁ := fun s x => M₁.toBordismB.outCollar (halfLineMk (ε * (1 - s)), x)
  set v : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => c₁ s p.pt) t 1
  have hmem : (⟨c₁ t p.pt, (1 * σp) • v,
      (1 : ℝ) • (show EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (c₁ t) p.pt (-p.vec)) + (0 : ℝ) • v, p.colour⟩ :
      Σ x : M₁.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈ M₁.graph.figure.1 :=
    (hεfig.ge ⟨p, hp, t, htI, 1, one_pos, 1, one_pos, 0, rfl⟩).1
  have hX : _ ∈ X.graph.figure.1 := hpush _ hmem
  -- the point of the drawing of the gluing
  obtain ⟨h', z₀, ⟨⟨ρ', s', hs', a', ha', b', hb', c', rfl⟩, hcube⟩, heq⟩ : ∃ h',
      ∃ z₀ ∈ ({z ∈ X.graph.diagram.figure.1 | z.1 ∈ RibbonGraphB.openCube}),
        (⟨X.graph.chart h' z₀.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h') z₀.1 z₀.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h') z₀.1 z₀.2.2.1,
          z₀.2.2.2⟩ : Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
            TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) = _ := by
    rw [CobordismGraph.figure, Prod.fst_iSup, Set.iSup_eq_iUnion] at hX
    obtain ⟨h', z₀, hz₀, e0⟩ := mem_iUnion.1 hX
    exact ⟨h', z₀, hz₀, e0⟩
  have hjc : ∀ y, j₁ (c₁ t y) = β (-u, y) := fun y => by
    simp only [c₁, hut, β, bicollar, neg_nonpos.2 hu.1.le, if_true, neg_neg]
  have hpt : φ (D.strand ρ' s') = φ (z) :=
    ((congrArg Sigma.fst heq).trans (hjc p.pt)).trans huφ.symm
  have hN' : D.strand ρ' s' ∈ X.graph.nhd :=
    X.graph.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ', s', hs', rfl⟩), hcube⟩
  have hz : D.strand ρ' s' = z := X.graph.injOn_chart h hN' hun hpt
  have hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (c₁ t p.pt) :=
    (hg.isLocalDiffeomorphAt_left _
      (M₁.graph.fst_mem_of_mem_figure hmem).2.2).mdifferentiableAt (by simp)
  have hc₁ : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (c₁ t) p.pt :=
    (M₁.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
  have e₂ : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (c₁ t p.pt)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (c₁ t) p.pt (-p.vec)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (-u, y)) p.pt (-p.vec) := by
    have e := mfderiv_comp p.pt hj hc₁
    rw [show j₁ ∘ c₁ t = fun y => β (-u, y) from funext hjc] at e
    exact (DFunLike.congr_fun e (-p.vec)).symm
  have hseg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => c₁ s p.pt) t :=
    ((contMDiffAt_collar_segment M₁.toBordismB.isLocalDiffeomorph_outCollar (hut.symm ▸ hu.1 :
      (0 : ℝ) < ε * (1 - t)) p.pt).mdifferentiableAt (by simp)).comp t (f := fun s => ε * (1 - s))
        (show DifferentiableAt ℝ (fun s : ℝ => ε * (1 - s)) t by fun_prop).mdifferentiableAt
  obtain ⟨k, hk⟩ : ∃ k : ℝ, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (c₁ t p.pt) v : EuclideanSpace ℝ (Fin (2 + 1))) =
      k • (show EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => β (s, p.pt)) (-u) 1) := by
    refine ⟨ε, ?_⟩
    have hd : HasDerivAt (fun s : ℝ => -(ε * (1 - s))) ε t :=
      ((((hasDerivAt_id t).const_sub 1).const_mul ε).neg).congr_deriv (by simp)
    have hev : (j₁ ∘ fun s => c₁ s p.pt) =ᶠ[𝓝 t]
        (fun s => β (s, p.pt)) ∘ fun s => -(ε * (1 - s)) := by
      filter_upwards [isOpen_Iio.mem_nhds htI.2] with s hs
      simp only [Function.comp_apply, c₁, β, bicollar, neg_neg,
        if_pos (neg_nonpos.2 (mul_nonneg hεpos.le (sub_nonneg.2 (le_of_lt (mem_Iio.1 hs)))))]
    have hut' : -(ε * (1 - t)) = -u := congrArg Neg.neg hut
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (j₁ ∘ fun s => c₁ s p.pt) t =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          ((fun s => β (s, p.pt)) ∘ fun s => -(ε * (1 - s))) t := hev.mfderiv_eq
    rw [mfderiv_comp t hj hseg,
      mfderiv_comp t (hut'.symm ▸ hsd) hd.differentiableAt.mdifferentiableAt, hut'] at e
    refine (DFunLike.congr_fun e (1 : ℝ)).trans ?_
    have hd1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -(ε * (1 - s))) t 1 : ℝ) = ε • (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      exact (ContinuousLinearMap.toSpanSingleton_apply ℝ ε (1 : ℝ)).trans (by simp)
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => β (s, p.pt)) (-u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -(ε * (1 - s))) t 1) = _
    exact (congrArg _ hd1).trans (map_smul _ _ _)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (D.strand ρ' s')
  set Lj : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (c₁ t p.pt)
  have h1 : L ((a' * RibbonGraphB.outward (D.graph.dir ρ')) • deriv (D.strand ρ') s') =
      Lj ((1 * σp) • v) :=
    congrArg (fun z : Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r =>
        (z.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) heq
  have h2 : L (b' • D.framing ρ' s' + c' • deriv (D.strand ρ') s') =
      Lj ((1 : ℝ) • (show EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (c₁ t) p.pt (-p.vec)) + (0 : ℝ) • v) :=
    congrArg (fun z : Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r =>
        (z.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) heq
  have hL : Function.Injective L := hinjφ _ hN'
  rw [← hz] at huw huv
  obtain ⟨V', hV', hk'⟩ : ∃ V' : EuclideanSpace ℝ (Fin (2 + 1)), L V = V' ∧ Lj v = k • V' :=
    ⟨_, huv, hk⟩
  refine ⟨(ρ', s'), hs', hz, ?_, b', hb', c', ?_⟩
  · have ha0 : a' * RibbonGraphB.outward (D.graph.dir ρ') ≠ 0 :=
      mul_ne_zero ha'.ne' (by cases D.graph.dir ρ' <;> simp [RibbonGraphB.outward])
    refine ⟨(a' * RibbonGraphB.outward (D.graph.dir ρ'))⁻¹ * (1 * σp * k), hL ?_⟩
    show L (deriv (D.strand ρ') s') = _
    rw [map_smul, mul_smul, hV']
    rw [map_smul, map_smul, hk', smul_smul (1 * σp)] at h1
    rw [← h1, inv_smul_smul₀ ha0]
  · refine hL ((show L _ = _ from huw).trans (e₂.symm.trans ?_))
    refine Eq.trans ?_ h2.symm
    rw [one_smul, zero_smul, add_zero]
    rfl

/-- **The drawn normal at a seam point.**  Where the drawing of a gluing passes the seam point
over a marked point, minus the vector of the point, pushed along the bicollar and read in the
drawing, is a positive multiple of the framing plus a multiple of the velocity. -/
theorem exists_framing_at_seam
    (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂)
    (hfig : (M₁.graph.figure.map j₁).1 ⊆ X.graph.figure.1) {p : MarkedPoint r S'.surface}
    (hp : p ∈ S'.marks) (h : X.graph.nhd.Nonempty) {q : ℝ × ℝ × ℝ} (hq : q ∈ X.graph.nhd)
    (hqx : X.graph.chart h q = bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, p.pt))
    {B : ℝ × ℝ × ℝ}
    (hB : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart h) q B :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y)) p.pt (-p.vec))
    {ρ : Fin X.graph.diagram.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hρs : X.graph.diagram.strand ρ s = q) :
    ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ,
      B = b • X.graph.diagram.framing ρ s + c • deriv (X.graph.diagram.strand ρ) s := by
  classical
  let D := X.graph.diagram
  set φ := X.graph.chart h
  set β := bicollar M₁.toBordismB M₂.toBordismB j₁ j₂
  obtain ⟨Φ, hΦs, hΦ⟩ := hg.isLocalDiffeomorphAt_bicollar p.pt
  have hφq : ContinuousAt φ q :=
    (X.graph.contMDiffOn_chart h).continuousOn.continuousAt (X.graph.isOpen_nhd.mem_nhds hq)
  obtain ⟨G, V, W, hG0, hG, hV, hW, hVW, hread⟩ := exists_segment_reading hg p h hq hqx
  obtain ⟨-, -, hr0, -⟩ := hread.self_of_nhds
  have hB0 : B = W 0 := by
    refine (X.graph.bijective_mfderiv_chart h hq).injective (hB.trans ?_)
    rw [hG0] at hr0
    exact hr0.symm
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hpick : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ x : Fin D.graph.ribbons × ℝ, x.2 ∈ Icc (0 : ℝ) 1 ∧
      D.strand x.1 x.2 = G (-u) ∧ (∃ k : ℝ, deriv (D.strand x.1) x.2 = k • V (-u)) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ,
        W (-u) = b • D.framing x.1 x.2 + c • deriv (D.strand x.1) x.2 :=
    ((eventually_exists_drawn_at_segment hg hfig hp h).and (hneg.eventually hread)).mono
      fun u hu => hu.1 _ _ _ hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
  -- a limit of these points
  have : Nonempty (Fin D.graph.ribbons × ℝ) := ⟨(ρ, 0)⟩
  choose! pick hpickI hpick' hpickT hpickB using fun u (hu : ∃ x : Fin D.graph.ribbons × ℝ,
      x.2 ∈ Icc (0 : ℝ) 1 ∧ D.strand x.1 x.2 = G (-u) ∧
      (∃ k : ℝ, deriv (D.strand x.1) x.2 = k • V (-u)) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, W (-u) =
        b • D.framing x.1 x.2 + c • deriv (D.strand x.1) x.2) => hu
  obtain ⟨x₀, hx₀, hclus⟩ := ((isCompact_univ (X := Fin D.graph.ribbons)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_clusterPt
      (f := Filter.map pick (𝓝[>] (0 : ℝ))) (le_principal_iff.2 (Filter.mem_map.2 (hpick.mono fun u hu =>
        ⟨mem_univ _, hpickI u hu⟩)))
  set l : Filter (Fin D.graph.ribbons × ℝ) := 𝓝 x₀ ⊓ Filter.map pick (𝓝[>] (0 : ℝ))
  have hlbot : l.NeBot := hclus
  -- the parameter of the segment at the points of the drawing
  let τ : Fin D.graph.ribbons × ℝ → ℝ := fun x => (Φ.symm (φ (D.strand x.1 x.2))).1
  have hgood : ∀ᶠ x in l, x.2 ∈ Icc (0 : ℝ) 1 ∧ D.strand x.1 x.2 = G (τ x) ∧
      τ x < 0 ∧ (∃ k : ℝ, deriv (D.strand x.1) x.2 = k • V (τ x)) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, W (τ x) =
        b • D.framing x.1 x.2 + c • deriv (D.strand x.1) x.2 := by
    refine Filter.Eventually.filter_mono inf_le_right ?_
    have hsrc : ∀ᶠ τ' in 𝓝 (0 : ℝ), (τ', p.pt) ∈ Φ.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hΦs)
    rw [eventually_map]
    filter_upwards [hpick, hneg.eventually hread, hneg.eventually hsrc, self_mem_nhdsWithin]
      with u hu hur hus hu0
    have hτ : τ (pick u) = -u := by
      show (Φ.symm (φ (D.strand _ _))).1 = _
      rw [hpick' u hu, show φ (G (-u)) = β (-u, p.pt) from hur.2.1, show β (-u, p.pt) = Φ (-u, p.pt) from hΦ hus]
      exact congrArg Prod.fst (Φ.left_inv hus)
    rw [hτ]
    exact ⟨hpickI u hu, hpick' u hu, neg_lt_zero.2 hu0, hpickT u hu, hpickB u hu⟩
  have hcstrand : ∀ x : Fin D.graph.ribbons × ℝ,
      ContinuousAt (fun x : Fin D.graph.ribbons × ℝ => D.strand x.1 x.2) x := fun x =>
    (continuous_prod_of_discrete_left.2 fun ρ => (D.strand_contDiff ρ).continuous).continuousAt
  have hx₀q : D.strand x₀.1 x₀.2 = q := by
    refine tendsto_nhds_unique (((hcstrand x₀).tendsto).mono_left (inf_le_left : l ≤ 𝓝 x₀)) ?_
    refine (Tendsto.mono_left ?_ (inf_le_right : l ≤ _))
    rw [tendsto_map'_iff]
    have := hG.tendsto.comp hneg
    rw [hG0] at this
    exact this.congr' (hpick.mono fun u hu => (hpick' u hu).symm)
  have hτ0 : τ x₀ = 0 := by
    show (Φ.symm (φ (D.strand x₀.1 x₀.2))).1 = 0
    rw [hx₀q, show φ q = Φ (0, p.pt) from hqx.trans (hΦ hΦs)]
    exact congrArg Prod.fst (Φ.left_inv hΦs)
  have hτc : ContinuousAt τ x₀ := by
    refine continuous_fst.continuousAt.comp (ContinuousAt.comp_of_eq ?_
      (hφq.comp_of_eq (hcstrand x₀) hx₀q) rfl)
    show ContinuousAt Φ.symm (φ (D.strand x₀.1 x₀.2))
    rw [hx₀q, show φ q = Φ (0, p.pt) from hqx.trans (hΦ hΦs)]
    exact Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds (Φ.map_source hΦs))
  have hVc : ContinuousAt (fun x => V (τ x)) x₀ := hV.comp_of_eq hτc hτ0
  have hWc : ContinuousAt (fun x => W (τ x)) x₀ := hW.comp_of_eq hτc hτ0
  have hTc : ContinuousAt (fun x : Fin D.graph.ribbons × ℝ => deriv (D.strand x.1) x.2) x₀ :=
    (continuous_prod_of_discrete_left.2 fun ρ =>
      (D.strand_contDiff ρ).continuous_deriv (by simp)).continuousAt
  have hNc : ContinuousAt (fun x : Fin D.graph.ribbons × ℝ => D.framing x.1 x.2) x₀ :=
    (continuous_prod_of_discrete_left.2 fun ρ => (D.framing_contDiff ρ).continuous).continuousAt
  have hV0 : V 0 ≠ 0 := hVW.ne_zero 0
  -- the velocity at the point is along the segment
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℝ,
      deriv (D.strand x₀.1) x₀.2 = k • V 0 := by
    refine exists_smul_eq_of_cross3_eq_zero hV0 ?_
    have hc : ContinuousAt (fun x : Fin D.graph.ribbons × ℝ =>
        cross3 (deriv (D.strand x.1) x.2) (V (τ x))) x₀ := by
      obtain ⟨hT1, hT2, hT3⟩ := (⟨continuous_fst.continuousAt.comp hTc,
        continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hTc),
        continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp hTc)⟩ :
        ContinuousAt _ x₀ ∧ ContinuousAt _ x₀ ∧ ContinuousAt _ x₀)
      obtain ⟨hV1, hV2, hV3⟩ := (⟨continuous_fst.continuousAt.comp hVc,
        continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hVc),
        continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp hVc)⟩ :
        ContinuousAt _ x₀ ∧ ContinuousAt _ x₀ ∧ ContinuousAt _ x₀)
      exact ((hT2.mul hV3).sub (hT3.mul hV2)).prodMk
        (((hT3.mul hV1).sub (hT1.mul hV3)).prodMk ((hT1.mul hV2).sub (hT2.mul hV1)))
    have hlim := hc.tendsto.mono_left (inf_le_left : l ≤ 𝓝 x₀)
    rw [hτ0] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hgood] with x hx
    obtain ⟨-, -, -, ⟨k, hk⟩, -⟩ := hx
    rw [hk]
    exact (cross3_smul_self _ _).symm
  have hB₀ : LinearIndependent ℝ ![deriv (D.strand x₀.1) x₀.2,
      W (τ x₀)] := by
    rw [hτ0, ← hB0]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [hk₀, smul_smul] at hxy
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hVW _ _ (hB0 ▸ hxy)
    refine ⟨(mul_eq_zero.1 h1).resolve_right fun hk => ?_, h2⟩
    exact (D.framing_independent x₀.1 x₀.2 hx₀.2).ne_zero 0 (by simp [hk₀, hk])
  obtain ⟨b, hb, c, hbc⟩ := exists_sameDirection_of_eventually (l := l) inf_le_left hTc hNc
    hWc (D.framing_independent x₀.1 x₀.2 hx₀.2) hB₀
    (hgood.mono fun x hx => hx.2.2.2.2)
  rw [hτ0, ← hB0] at hbc
  -- the point of the drawing has one parameter, up to the period
  obtain ⟨hρ, hss⟩ := D.strand_injective ρ x₀.1 s x₀.2 hs hx₀.2 (hρs.trans hx₀q.symm)
  subst hρ
  refine ⟨b, hb, c, ?_⟩
  rcases hss with rfl | ⟨hann, hdiff⟩
  · exact hbc
  · obtain ⟨hper, hperf⟩ := D.annular_periodic x₀.1 hann
    have hperd : Function.Periodic (deriv (D.strand x₀.1)) 1 := fun y => by
      rw [← deriv_comp_add_const (f := D.strand x₀.1) (a := (1 : ℝ))]
      exact congrFun (congrArg deriv (funext hper)) y
    rcases (abs_eq zero_le_one).1 hdiff with h1 | h1
    · rw [show s = x₀.2 + 1 by linarith, hperf, hperd]
      exact hbc
    · rw [show x₀.2 = s + 1 by linarith, hperf, hperd] at hbc
      exact hbc

end DecoratedCobordism

end CGP

end
