/-
The traces of the sheets of a wall model in the collars.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.CircleExp

/-!
# The middles of the sheets of a wall model

In a thin collar of both ends the middle of a sheet consists of the products of its circles with
the depth.  Near a middle, the lower half of a band lies off the front side of the walls it
models.

## Main definitions and results

* `FieldTheoryResults.RTDefect.sheetMiddle M a`: the middle of a sheet.
* `FieldTheoryResults.RTDefect.exists_trace`: the middles in thin collars.
* `FieldTheoryResults.RTDefect.eventually_lower_notMem_front`: the lower half of a band near a middle.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}

/-- The annuli of the circles of two surfaces, in their disjoint union. -/
def endsAnnulus (P : CircleModel θ S) (P' : CircleModel θ S') :
    Fin P.count ⊕ Fin P'.count → Circle × ℝ → (S.surface.sum S'.surface).carrier :=
  Sum.elim (fun i q => Sum.inl (P.annulus i q)) fun i q => Sum.inr (P'.annulus i q)

variable {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  (M : WallModel k P P' V)

/-- The middle of a sheet. -/
def sheetMiddle (a : Fin M.count) : Set V.carrier :=
  range fun x => M.band a (x, 0)

/-- A bicollar of a sheet is an open embedding. -/
theorem isOpenEmbedding_band (a : Fin M.count) : IsOpenEmbedding (M.band a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (M.isLocalDiffeomorph_band a).contMDiff.continuous
    (fun p q h => eq_of_heq (Sigma.mk.inj (M.injective_band (a₁ := ⟨a, p⟩) (a₂ := ⟨a, q⟩) h)).2)
    (M.isLocalDiffeomorph_band a).isOpenMap

/-- The middle of a sheet is closed. -/
theorem isClosed_sheetMiddle (a : Fin M.count) : IsClosed (sheetMiddle M a) :=
  (isCompact_range ((isOpenEmbedding_band M a).continuous.comp (Continuous.prodMk_left 0))).isClosed

/-- The middle of a sheet is connected. -/
theorem isConnected_sheetMiddle (a : Fin M.count) : IsConnected (sheetMiddle M a) := by
  have := M.connectedSpace a
  exact isConnected_range ((isOpenEmbedding_band M a).continuous.comp (Continuous.prodMk_left 0))

/-- Two middles are disjoint. -/
theorem eq_of_mem_sheetMiddle (a a' : Fin M.count) (y : V.carrier) (h : y ∈ sheetMiddle M a)
    (h' : y ∈ sheetMiddle M a') : a = a' := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨x', hx⟩ := h'
  exact (congrArg Sigma.fst (M.injective_band (a₁ := ⟨a', (x', 0)⟩) (a₂ := ⟨a, (x, 0)⟩) hx)).symm

/-- Two bands through one point of the middles agree along the whole segment. -/
theorem band_eq_of_middle_eq {a a' : Fin M.count} {x : (M.sheet a).carrier}
    {x' : (M.sheet a').carrier} (h : M.band a (x, 0) = M.band a' (x', 0)) (r : ℝ) :
    M.band a (x, r) = M.band a' (x', r) :=
  congrArg (fun q : Σ a, (M.sheet a).carrier × ℝ => M.band q.1 (q.2.1, r))
    (M.injective_band (a₁ := ⟨a, (x, 0)⟩) (a₂ := ⟨a', (x', 0)⟩) h)

/-- A point of a band is in the boundary exactly over the boundary of its sheet. -/
theorem band_mem_boundary_iff (a : Fin M.count) (x : (M.sheet a).carrier) (r : ℝ) :
    M.band a (x, r) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      x ∈ (𝓡∂ 2).boundary (M.sheet a).carrier := by
  refine ((M.isLocalDiffeomorph_band a (x, r)).isBoundaryPoint_iff (by simp)).symm.trans ?_
  change (x, r) ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).boundary ((M.sheet a).carrier × ℝ) ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- **Traces of the middles.**  For small depths the bands at the circles are the annuli times the
depth, and a point of a middle lies over a circle of its sheet. -/
theorem exists_trace :
    ∃ η > (0 : ℝ), (∀ b u, Manifold.halfLineCoord u ≤ η → ∀ z r,
        M.band (M.owner b) (M.rim b (u, z), r) =
          V.doubleCollar (u, endsAnnulus P P' b (z, r))) ∧
      ∀ a p, Manifold.halfLineCoord p.1 ≤ η → V.doubleCollar p ∈ sheetMiddle M a →
        ∃ b z, M.owner b = a ∧ p.2 = endsAnnulus P P' b (z, 0) := by
  obtain ⟨δ, hδ, hprod⟩ := M.exists_product
  have hprod' : ∀ b u, Manifold.halfLineCoord u < δ → ∀ z r,
      M.band (M.owner b) (M.rim b (u, z), r) =
        V.doubleCollar (u, endsAnnulus P P' b (z, r)) := fun b u hu z r =>
    b.casesOn (fun i => (hprod u hu z r).1 i) fun i => (hprod u hu z r).2 i
  -- the part of the middles near the circles, and the rest
  let R : Set V.carrier := ⋃ b, (fun q => M.band (M.owner b) (M.rim b q.1, q.2)) ''
    ({q : EuclideanHalfSpace 1 × Circle | Manifold.halfLineCoord q.1 < δ} ×ˢ univ)
  have hR : IsOpen R := isOpen_iUnion fun b => ((isOpenEmbedding_band M _).isOpenMap.comp
    ((M.isLocalDiffeomorph_rim b).isOpenMap.prodMap IsOpenMap.id)) _
      (((Manifold.continuous_halfLineCoord.comp continuous_fst).isOpen_preimage _ isOpen_Iio).prod
        isOpen_univ)
  let K : Set V.carrier := (⋃ a, sheetMiddle M a) \ R
  have hK : IsClosed K :=
    (isClosed_iUnion_of_finite (isClosed_sheetMiddle M)).sdiff hR
  have hKd : ∀ y ∈ K, y ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
    rintro y ⟨hy, hyR⟩ hb
    obtain ⟨a, x, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨b, z, hbz⟩ := M.boundary_eq a x ((band_mem_boundary_iff M a x 0).1 hb)
    refine hyR (mem_iUnion.2 ⟨b, ((Manifold.halfLineMk 0, z), 0), ⟨?_, mem_univ _⟩, ?_⟩)
    · simpa using hδ
    · exact congrArg (fun q : Σ a, (M.sheet a).carrier => M.band q.1 (q.2, 0)) hbz
  obtain ⟨ε, hε, hav⟩ := exists_collar_avoid V (L := S.surface.sum S'.surface)
    V.isOpenEmbedding_doubleCollar.continuous
    (fun y => (V.doubleCollar_mem_boundary_iff _).2 (by simp)) hK hKd
  refine ⟨min ε δ / 2, by positivity,
    fun b u hu => hprod' b u (hu.trans_lt (by linarith [min_le_right ε δ, lt_min hε hδ])),
    fun a p hp hmem => ?_⟩
  have hpε : Manifold.halfLineCoord p.1 < ε := by linarith [min_le_left ε δ, lt_min hε hδ]
  have hpR : V.doubleCollar p ∈ R := by_contra fun h =>
    hav p hpε ⟨mem_iUnion.2 ⟨a, hmem⟩, h⟩
  obtain ⟨b, ⟨⟨u, z⟩, r⟩, ⟨hu, -⟩, hq⟩ := mem_iUnion.1 hpR
  obtain ⟨x, hx⟩ := hmem
  have hsig := M.injective_band (a₁ := ⟨M.owner b, (M.rim b (u, z), r)⟩) (a₂ := ⟨a, (x, 0)⟩)
    (hq.trans hx.symm)
  obtain rfl : r = 0 := congrArg (fun q : Σ a, (M.sheet a).carrier × ℝ => q.2.2) hsig
  refine ⟨b, z, congrArg Sigma.fst hsig, ?_⟩
  simp only [hprod' b u hu z 0] at hq
  exact (congrArg Prod.snd (V.isOpenEmbedding_doubleCollar.injective hq)).symm

variable {W : WallPattern θ V.carrier} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₒ : WallPattern θ S'.surface.carrier} {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ}

/-- Near a tame point of a middle, the lower half of the band comes from off the front side. -/
theorem eventually_lower_notMem_front (F : WallFilling k W a b) {U : Set V.carrier}
    (hW : W.IsTameOn 3 U) (i : Fin F.model.count) (w : (F.model.sheet i).carrier)
    (hw : F.motion.last.symm (F.model.band i (w, 0)) ∈ U) :
    ∀ᶠ p in 𝓝 (w, (0 : ℝ)), p.2 < 0 → F.motion.last.symm (F.model.band i p) ∉ W.front := by
  set n : (F.model.sheet i).carrier × ℝ → V.carrier := fun p =>
    F.motion.last.symm (F.model.band i p) with hn
  have hnc : Continuous n :=
    F.motion.last.symm.continuous.comp (isOpenEmbedding_band F.model i).continuous
  have hsupp : ∀ v r, n (v, r) ∈ W.support ↔ r = 0 := fun v r => by
    constructor
    · intro h
      have h' : F.model.band i (v, r) ∈ F.motion.last '' W.support :=
        ⟨_, h, F.motion.last.apply_symm_apply _⟩
      rw [F.image_support] at h'
      obtain ⟨j, x, hx⟩ := mem_iUnion.1 h'
      exact (congrArg (fun q : Σ a, (F.model.sheet a).carrier × ℝ => q.2.2)
        (F.model.injective_band (a₁ := ⟨j, (x, 0)⟩) (a₂ := ⟨i, (v, r)⟩) hx)).symm
    · rintro rfl
      have h : F.model.band i (v, 0) ∈ F.motion.last '' W.support :=
        F.image_support ▸ mem_iUnion.2 ⟨i, mem_range_self v⟩
      obtain ⟨y, hy, hye⟩ := h
      rwa [show n (v, 0) = y from F.motion.last.symm_apply_eq.2 hye.symm]
  obtain ⟨φ, hφ, hφe⟩ := hW.exists_chart (n (w, 0)) ⟨(hsupp w 0).2 rfl, hw⟩
  obtain ⟨O, hO, B, hB, hOB⟩ :=
    mem_nhds_prod_iff.1 (hnc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ))
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  filter_upwards [prod_mem_nhds hO (Metric.ball_mem_nhds (0 : ℝ) hε)] with p hp hneg hfront
  obtain ⟨v, r⟩ := p
  have hr : r ∈ Ioo (-ε) 0 := ⟨neg_lt_of_abs_lt (by simpa [Real.dist_eq] using hp.2), hneg⟩
  have hsrc : ∀ t ∈ Ioo (-ε) 0, n (v, t) ∈ φ.source := fun t ht =>
    hOB ⟨hp.1, hεB (by simpa [Real.dist_eq, abs_of_neg ht.2] using by linarith [ht.1])⟩
  have hne : ∀ t ∈ Ioo (-ε) 0, φ (n (v, t)) 0 ≠ 0 := fun t ht h =>
    ht.2.ne ((hsupp v t).1 ((hφe _ (hsrc t ht)).1.2 h))
  have hpos : 0 < φ (n (v, r)) 0 :=
    (lt_or_gt_of_ne (hne r hr)).resolve_left fun h => (hφe _ (hsrc r hr)).2.2 h hfront
  obtain ⟨s, hs, hsf⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (neg_neg_of_pos hε))
    (F.front i v).2).exists
  have hsle : φ (n (v, s)) 0 ≤ 0 := not_lt.1 fun h => hsf ((hφe _ (hsrc s hs)).2.1 h)
  have hco : ContinuousOn (fun t => φ (n (v, t)) 0) (Ioo (-ε) 0) := fun t ht =>
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.comp'
      (ContinuousAt.comp' (g := φ) (f := fun t => n (v, t)) (φ.continuousAt (hsrc t ht))
        (hnc.comp (Continuous.prodMk_right v)).continuousAt)).continuousWithinAt
  obtain ⟨t, ht, h0⟩ := isPreconnected_Ioo.intermediate_value hs hr hco ⟨hsle, hpos.le⟩
  exact hne t ht h0

end FieldTheoryResults.RTDefect

end
