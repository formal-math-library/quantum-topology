/-
The slab of a pushed world sheet in a bordism.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Manifold
import Canon.DefectTQFT.Proofs.FRS.Filling.Adapted
import Canon.Lemmas.FieldTheoryResults.RTDefect.EmbeddedPieces
import Canon.Lemmas.FieldTheoryResults.RTDefect.RimPush

/-!
# Slabs of pushed sheets

A world sheet bicollared in a bordism is pushed by a small depth along the lines of its rims.  The
connecting manifold of a double then sits inside the bordism, off both of its ends, as an embedded
region whose bicollar continues the lines of the rims.

## Main definitions

* `FieldTheoryResults.RTDefect.slabMap`, `FieldTheoryResults.RTDefect.slabCollar`: the slab and its bicollar.

## Main results

* `FieldTheoryResults.RTDefect.exists_sheetSlab`: the slab is an embedded region for some connecting
  manifold whose collar follows the push.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology Manifold BordismB DGGPR
  DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- If the derivative of a composite is surjective, so is that of the second map. -/
theorem surjective_mfderiv_of_comp {E E' E'' H H' H'' M M' M'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace M''] [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''} {x : M} {y : M'}
    (h : f x = y) (hg : MDifferentiableAt I' I'' g y) (hf : MDifferentiableAt I I' f x)
    (hs : Surjective (mfderiv I I'' (g ∘ f) x)) : Surjective (mfderiv I' I'' g y) := by
  subst h
  rw [mfderiv_comp x hg hf] at hs
  exact Surjective.of_comp hs

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)
  {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  (band : X.carrier × ℝ → V.carrier) {ι : Type} [Finite ι]
  (r : ι → EuclideanHalfSpace 1 × Circle → X.carrier) (c ε ρ : ℝ)

/-- The connecting manifold read by `e`, pushed by `ε` and placed by the band. -/
def slabMap {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    (e : W.carrier → X.carrier × ℝ) (w : W.carrier) : V.carrier :=
  band (rimShift c ε r 0 (e w).1, (e w).2)

/-- The bicollar of the pushed double, running back along the rims. -/
def slabCollar (p : ℝ × D.surface.surface.carrier) : V.carrier :=
  band (rimShift c ε r (-(ρ * p.1)) (D.incl p.2).1, (1 + p.1) * (D.incl p.2).2)

variable {band r c ε}

omit [RightRigidCategory C] [Finite ι] in
/-- The push by zero is the identity. -/
theorem rimPush_zero (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × Circle) => r p.1 p.2)
    (x : X.carrier) : rimPush c r (halfLineMk 0) x = x := by
  have h0 : (fun u => u + halfLineCoord (halfLineMk 0) * rimProfile c u) = id := by
    funext u
    rw [halfLineCoord_mk_of_nonneg le_rfl, zero_mul, add_zero, id]
  rw [rimPush, h0]
  by_cases h : ∃ p : ι × (EuclideanHalfSpace 1 × Circle), r p.1 p.2 = x
  · obtain ⟨⟨a, q⟩, rfl⟩ := h
    rw [rimMap_apply hinj, id, halfLineMk_coord]
  · rw [rimMap, dif_neg h]

omit [RightRigidCategory C] in
/-- **The slab of a pushed sheet** is an embedded region: at any small speed some connecting
manifold of the double has the pushed points as collar lines near the double, and the slab has
the bicollar along the rims. -/
theorem exists_sheetSlab
    (hband : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ band)
    (hbo : (X.orientation.prod realLine).Preserves V.orientation band) (hbi : Injective band)
    (hc : 0 < c) (hr : ∀ a, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (r a))
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × Circle) => r p.1 p.2)
    (hcover : (𝓡∂ 2).boundary X.carrier ⊆ ⋃ a, r a '' {q | halfLineCoord q.1 = 0})
    (hε : 0 < ε) (hKi : Injective (rimShift c ε r 0))
    (hKb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε r 0) x))
    (hKint : ∀ x, (𝓡∂ 2).IsInteriorPoint (rimShift c ε r 0 x))
    (hKo : ∀ (o : Manifold.Orientation (𝓡∂ 2) X.carrier) x,
      o.PreservesAt o (rimShift c ε r 0) x) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ) (ρ δ : ℝ),
      D.IsConnectingManifold W e ∧ 0 < ρ ∧ δ ≤ 1 / 2 ∧ ρ * δ < ε / 2 ∧
      (∀ σ ∈ Icc 0 δ, ∀ y, e (W.outCollar (halfLineMk σ, y)) =
        (rimPush c r (halfLineMk (ρ * σ)) (D.incl y).1, (1 - σ) * (D.incl y).2)) ∧
      IsEmbeddedRegion V W (slabMap D band r c ε e) (slabCollar D band r c ε ρ) δ := by
  have hh := D.isBoundaryDefining
  set Ψ : EuclideanHalfSpace 1 × X.carrier → X.carrier := fun w => rimPush c r w.1 w.2
  have hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ := contMDiff_rimPush hr hinj hc
  obtain ⟨ρ, hρ, hgerm⟩ := exists_regionCollarGerm_of_push hh.contMDiff hh.nonneg
    hh.eq_zero_iff D.contMDiff_incl D.incl_level hΨ (rimPush_zero hinj) fun x hx => by
      obtain ⟨a, ⟨u, z⟩, hq, rfl⟩ := mem_iUnion.1 (hcover hx)
      obtain rfl : u = halfLineMk 0 := halfLine_ext (by
        rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hq)
      exact halfLineRate_rimPush_pos hc hr hinj hh.contMDiff hh.nonneg hh.eq_zero_iff
        hh.mfderiv_ne_zero a z
  let g : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ := fun p =>
    (Ψ (halfLineMap (fun t => ρ * t) p.1, (D.incl p.2).1),
      (1 - halfLineCoord p.1) * (D.incl p.2).2)
  obtain ⟨hg, hg0, hgrate⟩ := hgerm ρ (right_mem_Ioc.2 hρ) g fun _ => rfl
  obtain ⟨col, δ₀, hδ₀, hcol, hcinj, hcbij, hc0, hcpos, hcrate, hnear⟩ :=
    exists_regionCollar_of_germ hh.contMDiff D.injective_incl D.injective_mfderiv_incl
      D.incl_level hg hg0 hgrate
  obtain ⟨W, e, he, hei, heo, her, heend, heout⟩ :=
    D.isDoubling.exists_connectingManifold_of_collar hcol hcinj hcbij hc0 hcpos hcrate
  have hD : D.IsConnectingManifold W e := ⟨he, hei, heo, her, heend⟩
  have hform : ∀ p : EuclideanHalfSpace 1 × D.surface.surface.carrier, halfLineCoord p.1 ≤ δ₀ →
      e (W.outCollar p) = (rimPush c r (halfLineMk (ρ * halfLineCoord p.1)) (D.incl p.2).1,
        (1 - halfLineCoord p.1) * (D.incl p.2).2) := fun p hp => by
    refine (heout p).trans ((hnear p hp).trans ?_)
    show (Ψ (halfLineMap (fun t => ρ * t) p.1, _), _) = _
    rw [show halfLineMap (fun t => ρ * t) p.1 = halfLineMk (ρ * halfLineCoord p.1) from rfl]
  set KK : X.carrier × ℝ → X.carrier × ℝ := Prod.map (rimShift c ε r 0) id
  have hK : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rimShift c ε r 0) := fun x =>
    (contMDiffAt_rimShift hr hinj (ε := ε) hc hε (w := (0, x))
      (show -(ε / 2) < 0 by linarith)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hKK : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ KK :=
    hK.prodMap contMDiff_id
  have hKKb : ∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) KK p) := fun p => by
    rw [mfderiv_prodMap (hK.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact (hKb p.1).prodMap bijective_id
  set j : W.carrier → V.carrier := slabMap D band r c ε e
  have hjc : j = band ∘ KK ∘ e := rfl
  have hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j := hband.contMDiff.comp (hKK.comp he)
  have hji : Injective j := hbi.comp ((hKi.prodMap injective_id).comp hei)
  have hjint : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint (j w) := fun w => by
    refine ((hband _).isInteriorPoint_iff (by simp)).1 ?_
    show (rimShift c ε r 0 (e w).1, (e w).2) ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).interior (X.carrier × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hKint _, BoundarylessManifold.isInteriorPoint⟩
  have hjb : ∀ w, Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) := fun w => by
    rw [hjc, mfderiv_comp w (hband.contMDiff.mdifferentiableAt (by simp))
      ((hKK.comp he).mdifferentiableAt (by simp)), mfderiv_comp w
      (hKK.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    exact ((hband _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ((hKKb _).comp (hD.bijective_mfderiv w))
  have hloc : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w ∧
        W.orientation.PreservesAt V.orientation j w := by
    refine fun w hw => ⟨isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Eventually.of_forall fun y => hj y) (hjb w), ?_⟩
    · refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb => ?_
      have hb' : w ∈ (𝓡∂ (2 + 1)).boundary W.carrier := hb
      rw [W.boundary_eq] at hb'
      rcases hb' with ⟨p, -, -⟩ | h
      · exact isEmptyElim p.2
      · exact hw h
    · exact Orientation.PreservesAt.comp (hbo _) (Orientation.PreservesAt.comp
        (Orientation.PreservesAt.prodMap (hKo _ _) (Orientation.preservesAt_id _ _)
          (hK.mdifferentiableAt (by simp)) mdifferentiableAt_id) (heo w)
        (hKK.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))
        (hband.contMDiff.mdifferentiableAt (by simp)) ((hKK.comp he).mdifferentiableAt (by simp))
  have hout : ∀ p : EuclideanHalfSpace 1 × D.surface.surface.carrier, halfLineCoord p.1 < δ₀ →
      j (W.outCollar p) = slabCollar D band r c ε ρ (-(p.1.1 0), p.2) := fun p hp => by
    have h0 : 0 ≤ ρ * halfLineCoord p.1 := mul_nonneg hρ.le (halfLineCoord_nonneg _)
    show band (rimShift c ε r 0 (e (W.outCollar p)).1, (e (W.outCollar p)).2) = _
    rw [hform p hp.le]
    simp only [rimShift_rimPush hc hinj, halfLineCoord_mk_of_nonneg h0, slabCollar,
      mul_neg, neg_neg, ← sub_eq_add_neg]
    rfl
  have hβs : ∀ q : ℝ × D.surface.surface.carrier, ρ * q.1 < ε / 2 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (slabCollar D band r c ε ρ) q := by
    intro q hq
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × D.surface.surface.carrier => rimShift c ε r (-(ρ * p.1)) (D.incl p.2).1) q :=
      (contMDiffAt_rimShift hr hinj hc hε (w := (-(ρ * q.1), (D.incl q.2).1))
        (by show -(ε / 2) < -(ρ * q.1); linarith)).comp q
        (ContMDiffAt.prodMk (contMDiffAt_const.mul contMDiffAt_fst).neg
          ((contMDiff_fst.comp D.contMDiff_incl).comp contMDiff_snd).contMDiffAt)
    exact hband.contMDiff.contMDiffAt.comp q (h1.prodMk
      ((contMDiffAt_const.add contMDiffAt_fst).mul
        ((contMDiff_snd.comp D.contMDiff_incl).comp contMDiff_snd).contMDiffAt))
  have hβ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (slabCollar D band r c ε ρ) (0, y) := fun y => by
    set φ : EuclideanHalfSpace 1 × D.surface.surface.carrier → ℝ × D.surface.surface.carrier :=
      fun p => (-(halfLineCoord p.1), p.2)
    have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ φ :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).neg.prodMk contMDiff_snd
    have hz : φ (halfLineMk 0, y) = (0, y) := by simp [φ]
    have hev : (slabCollar D band r c ε ρ ∘ φ) =ᶠ[𝓝 (halfLineMk 0, y)] j ∘ W.outCollar := by
      filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (show halfLineCoord ((halfLineMk 0, y) :
          EuclideanHalfSpace 1 × D.surface.surface.carrier).1 < δ₀ by
            rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hδ₀))] with p hp
      exact (hout p hp).symm
    have hs := hβs (0, y) (by simpa using half_pos hε)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ ?_ ?_
    · show ((0 : ℝ), y) ∈ (𝓘(ℝ, ℝ).prod (𝓡 2)).interior (ℝ × D.surface.surface.carrier)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, BoundarylessManifold.isInteriorPoint⟩
    · filter_upwards [((continuous_const.mul continuous_fst).continuousAt
        (x := ((0 : ℝ), y))).preimage_mem_nhds (isOpen_Iio.mem_nhds
          (show ρ * (0 : ℝ) < ε / 2 by simpa using half_pos hε))] with q hq
      exact hβs q hq
    · have hcomp : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1))
          (slabCollar D band r c ε ρ ∘ φ) (halfLineMk 0, y)) := by
        rw [hev.mfderiv_eq, mfderiv_comp _ (hj.mdifferentiableAt (by simp))
          ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))]
        exact (hjb _).comp
          ((W.isLocalDiffeomorph_outCollar _).mfderivToContinuousLinearEquiv (by simp)).bijective
      let L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (slabCollar D band r c ε ρ) (0, y)
      have hsur : Surjective L := surjective_mfderiv_of_comp hz (hs.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp)) hcomp.2
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
        (by simp [Module.finrank_prod])).2 hsur, hsur⟩
  obtain ⟨δ₁, hreg⟩ := exists_isEmbeddedRegion_of_germ hj hji hloc hβ ⟨δ₀, hδ₀, hout⟩
    fun y ⟨w, hw⟩ => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hjint w)
      (hw ▸ (show V.outEnd y ∈ (𝓡∂ (2 + 1)).boundary V.carrier by
        rw [V.boundary_eq]
        exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  set δ : ℝ := min (min δ₀ δ₁) (min (1 / 2) (ε / (4 * ρ)))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hreg.delta_pos) (lt_min one_half_pos (by positivity))
  refine ⟨W, e, ρ, δ, hD, hρ, (min_le_right _ _).trans (min_le_left _ _), ?_,
    fun σ hσ y => ?_, hreg.mono hδ ((min_le_left _ _).trans (min_le_right _ _))⟩
  · calc ρ * δ ≤ ρ * (ε / (4 * ρ)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hρ.le
      _ = ε / 4 := by field_simp
      _ < ε / 2 := by linarith
  · have hσ' : halfLineCoord (halfLineMk σ) = σ := halfLineCoord_mk_of_nonneg hσ.1
    have := hform (halfLineMk σ, y) (by
      rw [hσ']; exact hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [hσ'] at this

end FieldTheoryResults.RTDefect

end
