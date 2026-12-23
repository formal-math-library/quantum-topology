/-
Two graphs that follow one graph of this library.
-/
import Canon.Bridge.Proofs.CGP.State.CoresExtend
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphSum

/-!
# Graphs that follow one graph

Two graphs of the other part of the library that follow one graph of this library and have the same free ends,
with positively proportional bands there, are carried onto each other by the identity.  The image
of a graph that follows one graph follows every graph whose figure contains the image of the
figure.  Maps of readings preserve orientations and compare the classes.

## Main results

* `CGP.CobordismGraph.IsFollowedBy.isCarriedBy`.
* `CGP.CobordismGraph.IsStrandFollowedBy.isCarriedBy_of_coupons`, `.map`.
* `CGP.CobordismGraph.IsFollowedBy.disjointSum`.
* `CGP.freeEndsLie_map`: free ends under a diffeomorphism of cobordisms.
* `CGP.DecoratedCobordism.IsPlainReading.exists_complementMap`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Function QuantumGroup UnrolledSl2

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- A square of a figure is given by its coupon. -/
theorem exists_of_mem_figure_snd {w : (RibbonGraphB.unitSquare → W.carrier) ×
    CategoryTheory.Arrow (WeightModuleB r)} (hw : w ∈ T.figure.2) :
    ∃ h c, w = (T.chart h ∘ RibbonGraphB.unitSquare.domRestrict (T.diagram.plaque c),
      CategoryTheory.Arrow.mk (T.diagram.colouring.coupon c)) := by
  have hfig2 : T.figure.2 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ RibbonGraphB.openCube}, T.diagram.figure.2)).2 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ RibbonGraphB.openCube}, T.diagram.figure.2)).2 = _
    rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
  rw [hfig2, mem_iUnion] at hw
  obtain ⟨h, w₀, ⟨c, rfl⟩, rfl⟩ := hw
  exact ⟨h, c, rfl⟩

/-- Squares of a figure that meet are one square. -/
theorem figure_snd_eq {w w' : (RibbonGraphB.unitSquare → W.carrier) ×
    CategoryTheory.Arrow (WeightModuleB r)} (hw : w ∈ T.figure.2) (hw' : w' ∈ T.figure.2)
    {p p' : RibbonGraphB.unitSquare} (e : w.1 p = w'.1 p') : w = w' := by
  obtain ⟨h, c, rfl⟩ := T.exists_of_mem_figure_snd hw
  obtain ⟨h', c', rfl⟩ := T.exists_of_mem_figure_snd hw'
  have hm : ∀ c (p : RibbonGraphB.unitSquare), T.diagram.plaque c p ∈ T.nhd := fun c p =>
    T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ p.2⟩),
      T.diagram.plaque_mem_openCube c p.1 p.2⟩
  have e' : T.diagram.plaque c p = T.diagram.plaque c' p' :=
    T.injOn_chart h (hm c p) (hm c' p') e
  obtain ⟨rfl, -⟩ := T.diagram.plaque_injective c c' _ _ p.2 p'.2 e'
  rfl

attribute [local instance] Bridge.weightRibbon

variable [r.AtLeastTwo]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]
  {G G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}
  {J : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y}

omit [NeZero r] in
/-- Free ends of `G` are free ends of `G'`, at the same points and with bands positively
proportional. -/
def FreeEndsLie (G G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y) : Prop :=
  ∀ i b k, G.endpoint (i, b) = Sum.inr k → ∃ j b' k', G'.endpoint (j, b') = Sum.inr k' ∧
    (G'.edge j ((b' : ℕ) : ℝ)).proj = (G.edge i ((b : ℕ) : ℝ)).proj ∧
    ∃ a : ℝ, 0 < a ∧ ((G'.edge j ((b' : ℕ) : ℝ)).2 :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • ((G.edge i ((b : ℕ) : ℝ)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))

namespace IsStrandFollowedBy

variable {T} (hG : T.IsStrandFollowedBy G J) (hG' : T.IsStrandFollowedBy G' J)

include hG hG' in
/-- The cores of the one graph lie on those of the other. -/
private theorem coresLie [T2Space Y] (hf : FreeEndsLie G G') (hf' : FreeEndsLie G' G) :
    G.CoresLie G' := by
  let F : Set Y := {y | ∃ i b k, G.endpoint (i, b) = Sum.inr k ∧
    (G.edge i ((b : ℕ) : ℝ)).proj = y}
  have hF : F.Finite := (finite_range fun p : Fin G.numEdges × Fin 2 =>
    (G.edge p.1 ((p.2 : ℕ) : ℝ)).proj).subset fun y ⟨i, b, _, _, e⟩ => ⟨(i, b), e⟩
  refine Canon.EmbeddedRibbonGraph.coresLie_of_off_finite (fun e t ht => ?_) hF ?_
    fun e t ht hoff => ?_
  · rcases hG.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ | ⟨z, hz, w, a, -, hc, -⟩
    · obtain ⟨j, b', k', -, hp, -⟩ := hf i b k hk
      exact .inl (mem_iUnion.2 ⟨Sum.inr j, _, Canon.arcEnd_mem_Icc b', hp⟩)
    · obtain ⟨e', t', ht', hc'⟩ := hG'.strand_surj z hz
      exact .inl (mem_iUnion.2 ⟨e', t', ht', hc'.trans hc.symm⟩)
  · rintro _ ⟨i, b, k, hk, rfl⟩ c
    obtain ⟨j, b', k', hk', hp, -⟩ := hf i b k hk
    rw [← hp]
    exact G'.end_notMem_coupon j b' k' hk' c
  rcases hG.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ |
    ⟨⟨x, T₀, ν, κ⟩, hz, w, a, ha, hc, hcol, hv, -⟩
  · exact absurd ⟨i, b, k, hk, rfl⟩ hoff
  obtain ⟨e', t', ht', hc'⟩ := hG'.strand_surj _ hz
  rcases hG'.strand e' t' ht' with ⟨j, b', k', rfl, rfl, hk'⟩ |
    ⟨⟨x', T₁, ν₁, κ₁⟩, hz', w', a', ha', hc₁, hcol', hv', -⟩
  · obtain ⟨i, b, k, hk, hp, -⟩ := hf' j b' k' hk'
    exact absurd ⟨i, b, k, hk, hp.trans (hc'.trans hc.symm)⟩ hoff
  obtain rfl : x' = x := J.injective (hc₁.symm.trans hc')
  obtain ⟨hκ, α, -, -, hα, -, hT, -⟩ := T.figure_fst_eq hz hz' rfl
  refine ⟨e', t', ht', hc'.trans hc.symm, (hcol'.trans (congrArg _ hκ)).trans hcol.symm,
    a / (a' * α), by positivity, ?_⟩
  rw [hv, hv']
  simp only at hT
  subst hT
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J x'
  have key : ∀ v, a • D v = (a / (a' * α)) • a' • D (α • v) := fun v => by
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  exact key _

include hG hG' in
/-- **Graphs whose strands follow one graph and whose squares correspond are carried onto each
other by the identity.** -/
theorem isCarriedBy_of_coupons [T2Space Y] (hf : FreeEndsLie G G') (hf' : FreeEndsLie G' G)
    (eC : Fin G.numCoupons ≃ Fin G'.numCoupons) (σ : Fin G.numCoupons → ℝ × ℝ → ℝ × ℝ)
    (hσ : ∀ c, IsBaseChange (σ c))
    (hσe : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q = G'.coupon (eC c) (σ c q))
    (hbox : ∀ c, (G'.label (eC c)).bottom = (G.label c).bottom →
      (G'.label (eC c)).top = (G.label c).top → G'.label (eC c) = G.label c) :
    Canon.EmbeddedRibbonGraph.IsCarriedBy id G G' := by
  refine isCarriedBy_id_of_segments (coresLie hG hG' hf hf') (coresLie hG' hG hf' hf)
    eC σ hσ hσe hbox (fun e t e' t' ht ht' hc u hu => ?_) fun i b k hk j b' hp => ?_
  · have hend : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
        (G.edge i ((b : ℕ) : ℝ)).proj = G.curve e t →
        LinearIndependent ℝ
          ![(G'.velocity e' t' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
            (1 - u) •
                (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from (G.band e t).2) +
              u • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
                (G'.band e' t').2)] := by
      intro i b k hk hp
      obtain ⟨j, b', k', -, hp', l, hl, hl'⟩ := hf i b k hk
      have h₁ := G.band_eq_of_curve_eq (e := e) (e' := Sum.inr i) ht (Canon.arcEnd_mem_Icc b)
        hp.symm
      have h₂ := G'.band_eq_of_curve_eq (e := e') (e' := Sum.inr j) ht' (Canon.arcEnd_mem_Icc b')
        (hc.trans (hp.symm.trans hp'.symm))
      have hl₁ : ((G'.band e' t').2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          l • ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
        rw [h₂, h₁]
        exact hl'
      have key : ∀ B B' V : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1), B' = l • B →
          LinearIndependent ℝ ![V, B'] → LinearIndependent ℝ ![V, (1 - u) • B + u • B'] := by
        intro B B' V e hi
        refine LinearIndependent.pair_iff.2 fun x y h => ?_
        have hpos : 0 < (1 - u) * l⁻¹ + u := by
          rcases hu.2.lt_or_eq with h1 | h1
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (inv_pos.2 hl)) hu.1
          · simp [h1]
        rw [show B = l⁻¹ • B' by rw [e, inv_smul_smul₀ hl.ne'], smul_smul, ← add_smul,
          smul_smul] at h
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hi _ _ h
        exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hpos.ne'⟩
      exact key _ _ _ hl₁ (G'.linearIndependent_band e' ht')
    rcases hG.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ |
      ⟨⟨x, T₀, ν, κ⟩, hz, v, a, ha, hc₀, -, -, hb, hB⟩
    · exact hend i b k hk rfl
    rcases hG'.strand e' t' ht' with ⟨j, b', k', rfl, rfl, hk'⟩ |
      ⟨⟨x', T₁, ν₁, κ₁⟩, hz', v', a', ha', hc₁, -, hv', hb', hB'⟩
    · obtain ⟨i, b, k, hk, hp, -⟩ := hf' j b' k' hk'
      exact hend i b k hk (hp.trans hc)
    obtain rfl : x' = x := J.injective (hc₁.symm.trans (hc.trans hc₀))
    obtain ⟨-, α, β, γ, hα, hβ, hT, hν⟩ := T.figure_fst_eq hz hz' rfl
    simp only at hT hν
    subst hT hν
    have hi := T.linearIndependent_of_mem_figure hz'
    have hs := (hB.change hα hβ γ).linearIndependent_segment hB' hi hu
    rw [hv', hb, hb']
    let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J x'
    have hD : Injective D := (J.mfderivToContinuousLinearEquiv (by simp) x').injective
    refine LinearIndependent.pair_iff.2 fun p q h => ?_
    change p • a' • D _ + q • ((1 - u) • D v + u • D v') = 0 at h
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_add,
      smul_smul p] at h
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hs _ _ (hD (h.trans (map_zero D).symm))
    exact ⟨(mul_eq_zero.1 h1).resolve_right ha'.ne', h2⟩
  · obtain ⟨j', b'', k', -, hp', l, hl, hl'⟩ := hf i b k hk
    have h := G'.band_eq_of_curve_eq (e := Sum.inr j) (e' := Sum.inr j')
      (Canon.arcEnd_mem_Icc b') (Canon.arcEnd_mem_Icc b'') (hp.trans hp'.symm)
    refine ⟨l, hl, Eq.trans ?_ hl'⟩
    exact congrArg (fun p : TangentBundle (Canon.collarModel 2) Y =>
      (p.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) h

end IsStrandFollowedBy

namespace IsFollowedBy

variable {T} (hG : T.IsFollowedBy G J) (hG' : T.IsFollowedBy G' J)

include hG hG' in
/-- **Two graphs following one graph are carried onto each other by the identity.** -/
theorem isCarriedBy [T2Space Y] (hf : FreeEndsLie G G') (hf' : FreeEndsLie G' G) :
    Canon.EmbeddedRibbonGraph.IsCarriedBy id G G' := by
  classical
  choose w hwT hwρ hwl using hG.coupon
  choose w' hwT' hwρ' hwl' using hG'.coupon
  have hsq : RibbonGraphB.unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have himg : ∀ {H : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}
      {c : Fin H.numCoupons} {v : RibbonGraphB.unitSquare → W.carrier},
      (∃ ρ, IsLevelChange ρ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ hq : ρ q ∈ RibbonGraphB.unitSquare,
        H.coupon c q = J (v ⟨ρ q, hq⟩)) → H.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range v := by
    rintro H c v ⟨ρ, hρ, he⟩
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, (he q hq (hsq.superset (hρ.bijOn.mapsTo hq))).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      obtain ⟨q, hq, e⟩ := hρ.bijOn.surjOn (hsq.subset p.2)
      exact ⟨q, hq, (he q hq (hsq.superset (hρ.bijOn.mapsTo hq))).trans
        (congrArg (fun p' => J (v p')) (Subtype.ext e))⟩
  -- the squares that meet in the manifold are one
  have huniq : ∀ {v v'}, v ∈ T.figure.2 → v' ∈ T.figure.2 →
      J '' range v.1 = J '' range v'.1 → v = v' := by
    intro v v' hv hv' e
    obtain ⟨p, hp⟩ : ∃ p, v'.1 p = v.1 ⟨0, hsq.superset (left_mem_Icc.2 zero_le_one)⟩ :=
      mem_range.1 ((Set.ext_iff.1 (J.injective.image_injective e) _).1 (mem_range_self _))
    exact T.figure_snd_eq hv hv' hp.symm
  have hinj : ∀ {H : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}
      {c c' : Fin H.numCoupons},
      H.coupon c '' Icc (0 : ℝ × ℝ) 1 = H.coupon c' '' Icc (0 : ℝ × ℝ) 1 → c = c' := by
    intro H c c' e
    obtain ⟨q, hq, e'⟩ : H.coupon c 0 ∈ H.coupon c' '' Icc (0 : ℝ × ℝ) 1 :=
      e ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
    exact (congrArg Prod.fst (H.injOn_coupon (x₁ := (c', q)) (x₂ := (c, 0)) hq
      (left_mem_Icc.2 zero_le_one) e')).symm
  have hw : ∀ c, ∃ c', w' c' = w c := fun c => by
    obtain ⟨c', hc'⟩ := hG'.coupon_surj _ (hwT c)
    exact ⟨c', huniq (hwT' c') (hwT c) ((himg (hwρ' c')).symm.trans hc')⟩
  choose f hwf using hw
  have hbij : Bijective f := by
    refine ⟨fun c c' e => hinj ((himg (hwρ c)).trans ?_), fun c' => ?_⟩
    · rw [himg (hwρ c'), ← hwf, ← hwf, e]
    · obtain ⟨c, hc⟩ := hG.coupon_surj _ (hwT' c')
      refine ⟨c, hinj ?_⟩
      rw [himg (hwρ' (f c)), hwf, ← himg (hwρ c), hc, ← himg (hwρ' c')]
  have hσ : ∀ c, ∃ σ, IsLevelChange σ ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q = G'.coupon (f c) (σ q) := fun c => by
    have h' := hwρ' (f c)
    rw [hwf] at h'
    obtain ⟨ρ, hρ, he⟩ := hwρ c
    obtain ⟨ρ', hρ', he'⟩ := h'
    obtain ⟨σ, hσ, hσe⟩ := hρ.exists_comp_inverse hρ'
    refine ⟨σ, hσ, fun q hq => ?_⟩
    rw [he q hq (hsq.superset (hρ.bijOn.mapsTo hq)), he' (σ q) (hσ.bijOn.mapsTo hq)
      (hsq.superset (hρ'.bijOn.mapsTo (hσ.bijOn.mapsTo hq)))]
    exact congrArg (fun p => J ((w c).1 p)) (Subtype.ext (hσe q hq).symm)
  choose σ hσ hσe using hσ
  refine hG.toIsStrandFollowedBy.isCarriedBy_of_coupons hG'.toIsStrandFollowedBy hf hf'
    (Equiv.ofBijective f hbij) σ (fun c => (hσ c).isBaseChange) hσe fun c hb ht => ?_
  obtain ⟨s, t, hX, hY, hl⟩ := hwl c
  have hl' := hwl' (f c)
  rw [hwf] at hl'
  obtain ⟨s', t', hX', hY', hl'⟩ := hl'
  have hobj : Injective (Prod.map (Bridge.toOtherModule r).obj (id : Bool → Bool)) :=
    Injective.prodMap (Bridge.moduleEquiv r).injective injective_id
  rw [Equiv.ofBijective_apply, hl', hl] at hb ht ⊢
  exact (Bridge.transfer r).boxLabel_eq (List.map_injective_iff.2 hobj hb)
    (List.map_injective_iff.2 hobj ht) rfl

end IsFollowedBy

section Sum

variable {S₁ S₁' S₂ S₂' : DecoratedSurface r} {W₁ : BordismB S₁.surface S₁'.surface}
  {W₂ : BordismB S₂.surface S₂'.surface} {T₁ : CobordismGraph (S := S₁) (S' := S₁') W₁}
  {T₂ : CobordismGraph (S := S₂) (S' := S₂') W₂}
  {Y₁ : Type} [TopologicalSpace Y₁]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y₁]
  [IsManifold (Canon.collarModel 2) ∞ Y₁]
  {Y₂ : Type} [TopologicalSpace Y₂]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y₂]
  [IsManifold (Canon.collarModel 2) ∞ Y₂]
  {G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y₁}
  {G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y₂}
  {J₁ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y₁}
  {J₂ : W₂.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y₂}

variable {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y']
  [IsManifold (Canon.collarModel 2) ∞ Y']
  {H : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y'}
  {K : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}

/-- A strand that is the image of a strand over a map of bordisms follows the image of the
figure. -/
private theorem strand_of_image {g : Y' → Y} {i : W₁.carrier → W.carrier}
    {J' : W₁.carrier → Y'} (hg : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2) g)
    (hJ' : MDifferentiable (𝓡∂ (2 + 1)) (Canon.collarModel 2) J')
    (hi : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i)
    (ho : W₁.orientation.Preserves W.orientation i) (hgi : ∀ x, g (J' x) = J (i x))
    (hf : (T₁.figure.map i).1 ⊆ T.figure.1) {e₁ : H.Strand} {e : K.Strand} {t : ℝ}
    (hs : ∃ z ∈ T₁.figure.1, ∃ (w : EuclideanSpace ℝ (Fin (2 + 1))) (a : ℝ), 0 < a ∧
      H.curve e₁ t = J' z.1 ∧ H.strandColour e₁ = Bridge.toOtherObj z.2.2.2 ∧
      (H.velocity e₁ t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J' z.1 z.2.1) ∧
      ((H.band e₁ t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J' z.1 w ∧
      BandAt W₁.orientation z.1 (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) w
        (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1))
    (hb : K.band e t = tangentMap (Canon.collarModel 2) (Canon.collarModel 2) g (H.band e₁ t))
    (hv : (K.velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (Canon.collarModel 2) (Canon.collarModel 2) g (H.curve e₁ t) (H.velocity e₁ t))
    (hcol : K.strandColour e = H.strandColour e₁) :
    ∃ z ∈ T.figure.1, ∃ (w : EuclideanSpace ℝ (Fin (2 + 1))) (a : ℝ), 0 < a ∧
      K.curve e t = J z.1 ∧ K.strandColour e = Bridge.toOtherObj z.2.2.2 ∧
      (K.velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J z.1 z.2.1) ∧
      ((K.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J z.1 w ∧
      BandAt W.orientation z.1 (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) w
        (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1) := by
  obtain ⟨⟨x, T₀, ν, κ⟩, hz, w, a, ha, hc, hcl, hv', hb', hB⟩ := hs
  have hd : ∀ v : EuclideanSpace ℝ (Fin (2 + 1)),
      (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) g (J' x)
          (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J' x v) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J (i x)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i x v) := fun v => by
    have e : mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) (g ∘ J') x =
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) (J ∘ i) x := by
      rw [show g ∘ J' = J ∘ i from funext hgi]
    rw [mfderiv_comp x (hg _) (hJ' x), mfderiv_comp x (J.mdifferentiable (by simp) _) (hi x)] at e
    exact DFunLike.congr_fun e v
  simp only at hc hv' hb'
  refine ⟨_, hf ⟨_, hz, rfl⟩, _, a, ha, ?_, hcol.trans hcl, ?_, ?_, hB.image (hi x) (ho x)⟩
  · exact ((congrArg Bundle.TotalSpace.proj hb).trans (congrArg g hc)).trans (hgi x)
  · rw [hv, hc, hv']
    exact (map_smul _ _ _).trans (congrArg (a • ·) (hd _))
  · rw [hb]
    show (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) g (H.band e₁ t).proj
      (H.band e₁ t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
    rw [hb', show (H.band e₁ t).proj = J' x from hc]
    exact hd w

/-- **The union of two followed graphs follows the union of their figures.** -/
theorem IsFollowedBy.disjointSum (h₁ : T₁.IsFollowedBy G₁ J₁) (h₂ : T₂.IsFollowedBy G₂ J₂)
    {i₁ : W₁.carrier → W.carrier} {i₂ : W₂.carrier → W.carrier}
    (hi₁ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₁)
    (hi₂ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₂)
    (ho₁ : W₁.orientation.Preserves W.orientation i₁)
    (ho₂ : W₂.orientation.Preserves W.orientation i₂)
    (hf₁ : T.figure.1 = (T₁.figure.map i₁).1 ∪ (T₂.figure.map i₂).1)
    (hf₂ : T.figure.2 = (T₁.figure.map i₁).2 ∪ (T₂.figure.map i₂).2)
    (Φ : (Y₁ ⊕ Y₂) ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Y)
    (hΦ₁ : ∀ x, Φ (Sum.inl (J₁ x)) = J (i₁ x)) (hΦ₂ : ∀ x, Φ (Sum.inr (J₂ x)) = J (i₂ x))
    (himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ p)) :
    T.IsFollowedBy ((G₁.disjointSum G₂).map Φ.contMDiff Φ.injective himm) J := by
  have hΦd := Φ.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hl : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2) (Φ ∘ Sum.inl) :=
    fun x => (hΦd _).comp x ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) x)
  have hr : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2) (Φ ∘ Sum.inr) :=
    fun x => (hΦd _).comp x ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) x)
  have hdl : ∀ y v, (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) (Φ ∘ Sum.inl) y v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ (Sum.inl y)
        (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) (@Sum.inl Y₁ Y₂) y v) := fun y v =>
    DFunLike.congr_fun (mfderiv_comp y (hΦd _)
      ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) y)) v
  have hdr : ∀ y v, (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) (Φ ∘ Sum.inr) y v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ (Sum.inr y)
        (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) (@Sum.inr Y₁ Y₂) y v) := fun y v =>
    DFunLike.congr_fun (mfderiv_comp y (hΦd _)
      ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) y)) v
  refine ⟨⟨fun e t ht => ?_, fun z hz => ?_⟩, fun c => ?_, fun w hw => ?_⟩
  · have hband := (G₁.disjointSum G₂).band_map Φ.contMDiff Φ.injective himm e t
    rcases G₁.strand_cases G₂ e with ⟨e₁, he, hb, hd, hcol⟩ | ⟨e₁, he, hb, hd, hcol⟩
    · rcases h₁.strand e₁ t (hd.subset ht) with ⟨i, b, k, rfl, rfl, hk⟩ | hs
      · refine Or.inl ⟨finSumFinEquiv (Sum.inl i), b, finSumFinEquiv (Sum.inl k), ?_, rfl, ?_⟩
        · refine (G₁.strandEquiv G₂).injective (he.trans ?_)
          exact (congrArg (fun j => Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
            (finSumFinEquiv.symm_apply_apply (Sum.inl i))).symm
        · refine (Canon.EmbeddedRibbonGraph.unionPorts G₁.mapInl G₂.mapInr).injective
            (((Canon.EmbeddedRibbonGraph.unionPorts G₁.mapInl G₂.mapInr).apply_symm_apply _).trans
              ?_)
          exact (congrArg (fun j => Equiv.sumCongr G₁.endpoint G₂.mapInr.endpoint
              (Equiv.sumProdDistrib _ _ _ (j, b)))
            (finSumFinEquiv.symm_apply_apply (Sum.inl i))).trans ((congrArg Sum.inl hk).trans
              (congrArg (fun j => Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
                (finSumFinEquiv.symm_apply_apply (Sum.inl k))).symm)
      · refine Or.inr (T.strand_of_image hl (J₁.mdifferentiable (by simp)) hi₁ ho₁ hΦ₁
          (fun z hz => hf₁.superset (Or.inl hz)) hs (hband.trans ?_) ?_ hcol)
        · rw [hb, show G₁.mapInl.band e₁ t = tangentMap (Canon.collarModel 2)
            (Canon.collarModel 2) (@Sum.inl Y₁ Y₂) (G₁.band e₁ t) from G₁.band_map _ _ _ e₁ t]
          exact (tangentMap_comp_at _ (hΦd _)
            ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _)).symm
        · refine ((G₁.disjointSum G₂).velocity_map _ _ _ e ht).trans ?_
          rw [G₁.curve_of_band G₂ hb, G₁.velocity_of_band G₂ hb hd (hd.subset ht)]
          exact (hdl _ _).symm
    · rcases h₂.strand e₁ t (hd.subset ht) with ⟨i, b, k, rfl, rfl, hk⟩ | hs
      · refine Or.inl ⟨finSumFinEquiv (Sum.inr i), b, finSumFinEquiv (Sum.inr k), ?_, rfl, ?_⟩
        · refine (G₁.strandEquiv G₂).injective (he.trans ?_)
          exact (congrArg (fun j => Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
            (finSumFinEquiv.symm_apply_apply (Sum.inr i))).symm
        · refine (Canon.EmbeddedRibbonGraph.unionPorts G₁.mapInl G₂.mapInr).injective
            (((Canon.EmbeddedRibbonGraph.unionPorts G₁.mapInl G₂.mapInr).apply_symm_apply _).trans
              ?_)
          exact (congrArg (fun j => Equiv.sumCongr G₁.mapInl.endpoint G₂.endpoint
              (Equiv.sumProdDistrib _ _ _ (j, b)))
            (finSumFinEquiv.symm_apply_apply (Sum.inr i))).trans ((congrArg Sum.inr hk).trans
              (congrArg (fun j => Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
                (finSumFinEquiv.symm_apply_apply (Sum.inr k))).symm)
      · refine Or.inr (T.strand_of_image hr (J₂.mdifferentiable (by simp)) hi₂ ho₂ hΦ₂
          (fun z hz => hf₁.superset (Or.inr hz)) hs (hband.trans ?_) ?_ hcol)
        · rw [hb, show G₂.mapInr.band e₁ t = tangentMap (Canon.collarModel 2)
            (Canon.collarModel 2) (@Sum.inr Y₁ Y₂) (G₂.band e₁ t) from G₂.band_map _ _ _ e₁ t]
          exact (tangentMap_comp_at _ (hΦd _)
            ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)).symm
        · refine ((G₁.disjointSum G₂).velocity_map _ _ _ e ht).trans ?_
          rw [G₁.curve_of_band_inr G₂ hb, G₁.velocity_of_band_inr G₂ hb hd (hd.subset ht)]
          exact (hdr _ _).symm
  · rw [hf₁] at hz
    rcases hz with ⟨⟨x, T₀, ν, κ⟩, hz, rfl⟩ | ⟨⟨x, T₀, ν, κ⟩, hz, rfl⟩
    · obtain ⟨e₁, t, ht, hc⟩ := h₁.strand_surj _ hz
      obtain ⟨e, hb, hd, -⟩ := G₁.exists_strand_inl G₂ e₁
      refine ⟨e, t, hd.superset ht, ?_⟩
      rw [Canon.EmbeddedRibbonGraph.curve_map, G₁.curve_of_band G₂ hb]
      exact (congrArg (fun y => Φ (Sum.inl y)) hc).trans (hΦ₁ x)
    · obtain ⟨e₁, t, ht, hc⟩ := h₂.strand_surj _ hz
      obtain ⟨e, hb, hd, -⟩ := G₁.exists_strand_inr G₂ e₁
      refine ⟨e, t, hd.superset ht, ?_⟩
      rw [Canon.EmbeddedRibbonGraph.curve_map, G₁.curve_of_band_inr G₂ hb]
      exact (congrArg (fun y => Φ (Sum.inr y)) hc).trans (hΦ₂ x)
  · obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    rcases c with c | c
    · obtain ⟨w, hw, ⟨ρ, hρ, he⟩, s, t, hX, hY, hlab⟩ := h₁.coupon c
      refine ⟨_, hf₂.superset (Or.inl ⟨w, hw, rfl⟩), ⟨ρ, hρ, fun q hq hρq => ?_⟩, s, t, hX, hY,
        ?_⟩
      · show Φ (Sum.elim G₁.mapInl.coupon G₂.mapInr.coupon
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl c))) q) = _
        rw [Equiv.symm_apply_apply]
        exact (congrArg (fun y => Φ (Sum.inl y)) (he q hq hρq)).trans (hΦ₁ _)
      · show Sum.elim G₁.mapInl.label G₂.mapInr.label
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl c))) = _
        rw [Equiv.symm_apply_apply]
        exact hlab
    · obtain ⟨w, hw, ⟨ρ, hρ, he⟩, s, t, hX, hY, hlab⟩ := h₂.coupon c
      refine ⟨_, hf₂.superset (Or.inr ⟨w, hw, rfl⟩), ⟨ρ, hρ, fun q hq hρq => ?_⟩, s, t, hX, hY,
        ?_⟩
      · show Φ (Sum.elim G₁.mapInl.coupon G₂.mapInr.coupon
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c))) q) = _
        rw [Equiv.symm_apply_apply]
        exact (congrArg (fun y => Φ (Sum.inr y)) (he q hq hρq)).trans (hΦ₂ _)
      · show Sum.elim G₁.mapInl.label G₂.mapInr.label
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c))) = _
        rw [Equiv.symm_apply_apply]
        exact hlab
  · rw [hf₂] at hw
    rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨c, hc⟩ := h₁.coupon_surj w hw
      refine ⟨finSumFinEquiv (Sum.inl c), ?_⟩
      show (fun q => Φ (Sum.elim G₁.mapInl.coupon G₂.mapInr.coupon
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl c))) q)) '' _ = _
      rw [Equiv.symm_apply_apply, range_comp i₁, ← image_comp J i₁,
        show (J ∘ i₁ : W₁.carrier → Y) = (fun y => Φ (Sum.inl y)) ∘ J₁ from
          funext fun x => (hΦ₁ x).symm, image_comp _ J₁, ← hc, image_image]
      rfl
    · obtain ⟨c, hc⟩ := h₂.coupon_surj w hw
      refine ⟨finSumFinEquiv (Sum.inr c), ?_⟩
      show (fun q => Φ (Sum.elim G₁.mapInl.coupon G₂.mapInr.coupon
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c))) q)) '' _ = _
      rw [Equiv.symm_apply_apply, range_comp i₂, ← image_comp J i₂,
        show (J ∘ i₂ : W₂.carrier → Y) = (fun y => Φ (Sum.inr y)) ∘ J₂ from
          funext fun x => (hΦ₂ x).symm, image_comp _ J₂, ← hc, image_image]
      rfl

/-- **The image of a strand follower** under a diffeomorphism over one of the bordisms that
takes the ribbons of the figure onto those of another. -/
theorem IsStrandFollowedBy.map {J' : W₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Y'}
    (hH : T₁.IsStrandFollowedBy H J')
    {ψ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
    (ho : W₁.orientation.Preserves W.orientation ψ) (hf : (T₁.figure.map ψ).1 = T.figure.1)
    (φ : Y' ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Y) (hφ : ∀ x, φ (J' x) = J (ψ x))
    (himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ p)) :
    T.IsStrandFollowedBy (H.map φ.contMDiff φ.injective himm) J where
  strand e t ht := by
    have ht' : t ∈ H.domain e := by rcases e with i | i <;> exact ht
    rcases hH.strand e t ht' with h | hs
    · exact Or.inl h
    refine Or.inr (T.strand_of_image (φ.mdifferentiable (by simp)) (J'.mdifferentiable (by simp))
      (ψ.mdifferentiable (by simp)) ho hφ hf.subset hs
      (H.band_map φ.contMDiff φ.injective himm e t)
      (H.velocity_map φ.contMDiff φ.injective himm e ht') ?_)
    rcases e with i | i <;> rfl
  strand_surj z hz := by
    obtain ⟨z₁, hz₁, rfl⟩ := hf.superset hz
    obtain ⟨e, t, ht, hc⟩ := hH.strand_surj z₁ hz₁
    refine ⟨e, t, ?_, ?_⟩
    · rcases e with i | i <;> exact ht
    · exact (H.curve_map φ.contMDiff φ.injective himm e t).trans
        ((congrArg φ hc).trans (hφ _))

end Sum

end CobordismGraph

variable [r.AtLeastTwo]

attribute [local instance] Bridge.weightRibbon

section Ends

variable {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]
  {G G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}

omit [NeZero r] in
/-- Graphs whose free ends are numbered by one set, at the same points and with bands positively
proportional to one family of vectors, have free ends lying on each other. -/
private theorem freeEndsLie_of_equiv {ι : Type} (V : ι → TangentBundle (Canon.collarModel 2) Y)
    (e : Fin G.numEnds ≃ ι) (e' : Fin G'.numEnds ≃ ι)
    (h : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (G.edge i ((b : ℕ) : ℝ)).proj = (V (e k)).proj ∧ ∃ a : ℝ, 0 < a ∧
        ((G.edge i ((b : ℕ) : ℝ)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • ((V (e k)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
    (h' : ∀ i b k, G'.endpoint (i, b) = Sum.inr k →
      (G'.edge i ((b : ℕ) : ℝ)).proj = (V (e' k)).proj ∧ ∃ a : ℝ, 0 < a ∧
        ((G'.edge i ((b : ℕ) : ℝ)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • ((V (e' k)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) :
    CobordismGraph.FreeEndsLie G G' := by
  intro i b k hk
  obtain ⟨hp, a, ha, hv⟩ := h i b k hk
  obtain ⟨⟨j, b'⟩, hk'⟩ := G'.endpoint.surjective (Sum.inr (e'.symm (e k)))
  obtain ⟨hp', a', ha', hv'⟩ := h' j b' _ hk'
  rw [e'.apply_symm_apply] at hp' hv'
  refine ⟨j, b', _, hk', hp'.trans hp.symm, a' / a, div_pos ha' ha, ?_⟩
  have key : ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
      a' • v = (a' / a) • a • v := fun v => by rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  exact hv'.trans ((key _).trans (congrArg ((a' / a) • ·) hv).symm)

omit [NeZero r] in
/-- Cobordisms between the same surfaces whose boundaries correspond under a diffeomorphism have
free ends lying on each other. -/
theorem freeEndsLie_map {A B : Canon.DecoratedSurface r} (D K : Canon.DecoratedCobordism A B)
    (Φ : D.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ K.Carrier)
    (hin : ∀ x, Φ (D.bordism.inFace x) = K.bordism.inFace x)
    (hout : ∀ y, Φ (D.bordism.outFace y) = K.bordism.outFace y)
    (himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ p)) :
    CobordismGraph.FreeEndsLie (D.graph.map Φ.contMDiff Φ.injective himm) K.graph ∧
      CobordismGraph.FreeEndsLie K.graph (D.graph.map Φ.contMDiff Φ.injective himm) := by
  let V : Fin A.numPoints ⊕ Fin B.numPoints → TangentBundle (Canon.collarModel 2) K.Carrier :=
    Sum.elim
      (fun p => ⟨K.bordism.inFace (A.point p).proj,
        Canon.differential (𝓡 2) (Canon.collarModel 2) K.bordism.inFace (A.point p).proj
          ((if A.sign p then (1 : ℝ) else -1) • (A.point p).2)⟩)
      fun q => ⟨K.bordism.outFace (B.point q).proj,
        Canon.differential (𝓡 2) (Canon.collarModel 2) K.bordism.outFace (B.point q).proj
          ((if B.sign q then (1 : ℝ) else -1) • (B.point q).2)⟩
  have hK : ∀ i b k, K.graph.endpoint (i, b) = Sum.inr k →
      (K.graph.edge i ((b : ℕ) : ℝ)).proj = (V (K.endEquiv k)).proj ∧ ∃ a : ℝ, 0 < a ∧
        ((K.graph.edge i ((b : ℕ) : ℝ)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • ((V (K.endEquiv k)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
    intro i b k hk
    have h := K.isMarkedEnd i b k hk
    rcases he : K.endEquiv k with p | p <;> rw [he] at h <;>
      exact ⟨h.1.2.1, h.1.2.2.2⟩
  have hD : ∀ i b k, (D.graph.map Φ.contMDiff Φ.injective himm).endpoint (i, b) = Sum.inr k →
      ((D.graph.map Φ.contMDiff Φ.injective himm).edge i ((b : ℕ) : ℝ)).proj =
          (V (D.endEquiv k)).proj ∧ ∃ a : ℝ, 0 < a ∧
        (((D.graph.map Φ.contMDiff Φ.injective himm).edge i ((b : ℕ) : ℝ)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • ((V (D.endEquiv k)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
    intro i b k hk
    have h := D.isMarkedEnd i b k hk
    have key : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
        {f : X → D.Carrier} {g : X → K.Carrier}, MDifferentiable (𝓡 2) (Canon.collarModel 2) f →
        (∀ x, Φ (f x) = g x) → ∀ {p : TangentBundle (𝓡 2) X} {s : Bool} {c},
        Canon.IsMarkedEnd D.graph f p s c i b →
        ((D.graph.map Φ.contMDiff Φ.injective himm).edge i ((b : ℕ) : ℝ)).proj = g p.proj ∧
          ∃ a : ℝ, 0 < a ∧ (((D.graph.map Φ.contMDiff Φ.injective himm).edge i ((b : ℕ) : ℝ)).2 :
              EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            a • (Canon.differential (𝓡 2) (Canon.collarModel 2) g p.proj
              ((if s then (1 : ℝ) else -1) • p.2) :
              EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
      intro X _ _ f g hf hfg p s c h
      obtain ⟨-, hp, -, a, ha, hv⟩ := h
      refine ⟨(congrArg Φ hp).trans (hfg _), a, ha, ?_⟩
      have hc := mfderiv_comp p.proj (Φ.mdifferentiable (by simp) _) (hf p.proj)
      rw [show Φ ∘ f = g from funext hfg] at hc
      show mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ
        (D.graph.edge i ((b : ℕ) : ℝ)).proj (D.graph.edge i ((b : ℕ) : ℝ)).2 = _
      rw [hv, hp]
      exact (map_smul _ _ _).trans (congrArg (a • ·) (DFunLike.congr_fun hc _).symm)
    rcases he : D.endEquiv k with p | p <;> rw [he] at h
    · exact key (D.bordism.contMDiff_inFace.mdifferentiable (by simp)) hin h.1
    · exact key (D.bordism.contMDiff_outFace.mdifferentiable (by simp)) hout h.1
  exact ⟨freeEndsLie_of_equiv V D.endEquiv K.endEquiv hD hK,
    freeEndsLie_of_equiv V K.endEquiv D.endEquiv hK hD⟩

end Ends

namespace DecoratedCobordism

variable {M : DecoratedCobordism S S'}
  {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

/-- The class of a reading is minus that of the cobordism along the inverse of the reading. -/
theorem IsPlainReading.exists_complementMap (h : M.IsPlainReading W J) :
    ∃ (j : C(W.Complement, ↥(M.graph.support)ᶜ))
      (hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints),
      (∀ p, J (j p).1 = p.1) ∧
        W.omega = -Canon.RelativeCohomologyOne.map j hj
          (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            M.cohomologyClass) := by
  have hpts : ∀ p : W.Complement, J.symm p.1 ∉ M.graph.support := fun p hp =>
    p.2 (h.image.superset ⟨_, hp, J.apply_symm_apply p.1⟩)
  let j : C(W.Complement, ↥(M.graph.support)ᶜ) :=
    ⟨fun p => ⟨J.symm p.1, hpts p⟩,
      (J.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h0 : ∀ (z : M.toBordismB.carrier) (p : W.Complement), J z = p.1 → (j p).1 = z :=
    fun z p e => (congrArg J.symm e.symm).trans (J.symm_apply_apply z)
  have hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx,
        ((h0 _ p ((h.inFace x).trans e)).trans (toOtherDiffeomorph_symm_inFace _ x)).symm⟩
    · exact Or.inr ⟨y, hy,
        ((h0 _ p ((h.outFace y).trans e)).trans (toOtherDiffeomorph_symm_outFace _ y)).symm⟩
  exact ⟨j, hj, fun p => J.apply_symm_apply p.1, h.omega j hj fun p => J.apply_symm_apply p.1⟩

variable {T T' : DecoratedSurface r} {N : DecoratedCobordism T T'}
  {V : Canon.DecoratedCobordism T.toOther T'.toOther}
  {K : N.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ V.Carrier}

/-- A map over an orientation-preserving map of read bordisms preserves the orientations. -/
theorem IsPlainReading.isOrientationPreserving_of_comp_eq (hM : M.IsPlainReading W J)
    (hN : N.IsPlainReading V K) {f : M.toBordismB.carrier → N.toBordismB.carrier}
    (hf : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f)
    (ho : M.toBordismB.orientation.Preserves N.toBordismB.orientation f)
    {g : W.Carrier → V.Carrier} (hg : ∀ x, g (J x) = K (f x)) :
    Canon.IsOrientationPreserving W.bordism.orientation V.bordism.orientation g := by
  let JM := M.toBordismB.toOtherDiffeomorph.symm.trans J
  let KN := N.toBordismB.toOtherDiffeomorph.symm.trans K
  have hh : Canon.IsOrientationPreserving M.toBordismB.toOther.orientation
      N.toBordismB.toOther.orientation
      (N.toBordismB.toOtherPoint ∘ f ∘ M.toBordismB.toOtherPoint.symm) := fun x => by
    obtain ⟨w, rfl⟩ := M.toBordismB.toOtherPoint.surjective x
    exact BordismB.IsGluing.preservesOrientationAt_toOtherPoint (hf w) (ho w)
  have hhd : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2)
      (N.toBordismB.toOtherDiffeomorph ∘ f ∘ M.toBordismB.toOtherDiffeomorph.symm) :=
    (N.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp)).comp
      (hf.comp (M.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp)))
  have e : g = KN ∘ (N.toBordismB.toOtherDiffeomorph ∘ f ∘
      M.toBordismB.toOtherDiffeomorph.symm) ∘ JM.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := J.surjective y
    simp [JM, KN, hg]
  rw [e]
  exact hN.preserves.comp (hh.comp hM.preserves.symm_diffeomorph hhd
    (JM.symm.mdifferentiable (by simp))) (KN.mdifferentiable (by simp))
      (hhd.comp (JM.symm.mdifferentiable (by simp)))

end DecoratedCobordism

end CGP

end
