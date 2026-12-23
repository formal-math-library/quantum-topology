/-
Systems of tetrahedra made products with the collars at their free faces.
-/
import Canon.Bordism.Ends
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.HalfSpacePush
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# Products with the collars

A system whose free faces are smooth in the ends near their barycentres is carried by an isotopy
that keeps the boundary to one that is, near these barycentres, a product with the collars.

## Main definitions

* `DefectTQFT.collarChart`: a collar read in a chart of its surface.

## Main results

* `DefectTQFT.TetraSystem.exists_collar_product`.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace DefectTQFT

/-- A collar read with the coordinate `g` on the surface, the depth last. -/
def collarChart {F X : Type} (c : EuclideanHalfSpace 1 × F → X) (g : ℝ × ℝ → F)
    (p : ℝ × ℝ × ℝ) : X :=
  c (Manifold.halfLineMk p.2.2, g (p.1, p.2.1))

section Chart

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {c : EuclideanHalfSpace 1 × F → X} {g : ℝ × ℝ → F}

omit [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A collar read in a chart of the surface is an open embedding of a piece of the half space. -/
theorem exists_isOpenEmbedding_collarChart (hc : IsOpenEmbedding c)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) :
    ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧ (0 : ℝ × ℝ × ℝ) ∈ N ∧
      IsOpenEmbedding fun p : {p : (ℝ × ℝ × ℝ) // p ∈ N ∧ 0 ≤ p.2.2} => collarChart c g p := by
  obtain ⟨Φ, h0, hΦ⟩ := hg
  refine ⟨{p | (p.1, p.2.1) ∈ Φ.source}, Φ.open_source.preimage (by fun_prop), h0, ?_⟩
  let e : {p : (ℝ × ℝ × ℝ) // (p.1, p.2.1) ∈ Φ.source ∧ 0 ≤ p.2.2} ≃ₜ
      EuclideanHalfSpace 1 × Φ.source :=
    { toFun := fun p => (Manifold.halfLineMk p.1.2.2, ⟨(p.1.1, p.1.2.1), p.2.1⟩)
      invFun := fun q => ⟨(q.2.1.1, q.2.1.2, Manifold.halfLineCoord q.1),
        q.2.2, Manifold.halfLineCoord_nonneg q.1⟩
      left_inv := fun p => Subtype.ext <| Prod.ext rfl <| Prod.ext rfl <|
        Manifold.halfLineCoord_mk_of_nonneg p.2.2
      right_inv := fun q => Prod.ext (Manifold.halfLineMk_coord q.1) rfl
      continuous_toFun := (Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk
        (Continuous.subtype_mk (by fun_prop) _)
      continuous_invFun := Continuous.subtype_mk ((continuous_subtype_val.comp
        continuous_snd).fst.prodMk ((continuous_subtype_val.comp continuous_snd).snd.prodMk
          (Manifold.continuous_halfLineCoord.comp continuous_fst))) _ }
  have := (hc.comp (IsOpenEmbedding.id.prodMap
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict)).comp e.isOpenEmbedding
  refine (congrArg IsOpenEmbedding (funext fun p => ?_)).mp this
  show c (Manifold.halfLineMk _, Φ _) = collarChart c g p
  rw [collarChart, hΦ p.2.1]

/-- A collar read in a chart of the surface is a local diffeomorphism at positive depth. -/
theorem isLocalDiffeomorphAt_collarChart
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {p : ℝ × ℝ × ℝ}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (p.1, p.2.1)) (hp : 0 < p.2.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (collarChart c g) p := by
  let σ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × (ℝ × ℝ) :=
    { toFun := fun q => (q.2.2, (q.1, q.2.1))
      invFun := fun q => (q.2.1, q.2.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := ((contDiff_snd.comp contDiff_snd).contMDiff).prodMk
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space
        ((contDiff_snd.contMDiff.comp contMDiff_snd).prodMk_space contMDiff_fst) }
  have hσ := σ.isLocalDiffeomorph p
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) p.2.2 :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _
  have h := IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp (g := Prod.map id g) _ _ hσ (hid.prodMap hg))
    (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (a := (0 : ℝ))
      (p := Prod.map id g (σ p)) (show -(0 : ℝ) < p.2.2 by simpa))) (hc _)
  refine (congrArg (IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ · p) (funext fun q => ?_)).mp h
  show c (Manifold.halfLineMk (0 + q.2.2), g (q.1, q.2.1)) = collarChart c g q
  rw [zero_add]
  rfl

end Chart

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}

namespace TetraSystem

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- One more free face is made a product with a collar, keeping a neighbourhood of finitely many
other points. -/
theorem exists_collar_step {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {c : EuclideanHalfSpace 1 × F → V.carrier} (hc : IsOpenEmbedding c)
    (hcB : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ q.1.1 0 = 0) {g : ℝ × ℝ → F}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) {a : Fin T.card × Fin 4}
    (ha : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      T.chart a.1 (inward a.2 z.1 z.2 0) = c (Manifold.halfLineMk 0, g z))
    {h : V.carrier ≃ₜ V.carrier} (hB : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x)
    {S : Set V.carrier} (hS : S.Finite) (hSa : h (T.faceMap a 0) ∉ S) :
    ∃ f : V.carrier ≃ₜ V.carrier, Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) f ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = y) ∧
      ∀ᶠ w in 𝓝[{w : (ℝ × ℝ × ℝ) | 0 ≤ w.2.2}] 0, f (h (T.faceMap a w)) = collarChart c g w := by
  classical
  obtain ⟨N, hN, hN0, hj⟩ := exists_isOpenEmbedding_collarChart hc hg
  obtain ⟨U₀, hU₀, hU₀o, hU₀0⟩ := _root_.eventually_nhds_iff.1 ha
  set U : Set (ℝ × ℝ × ℝ) := ball 0 (1 / 12) ∩ (fun p : (ℝ × ℝ × ℝ) => (p.1, p.2.1)) ⁻¹' U₀ with hU
  have hagree : ∀ p ∈ U, p.2.2 = 0 → h (T.faceMap a p) = collarChart c g p := fun p hp h0 => by
    have hb : c (Manifold.halfLineMk 0, g (p.1, p.2.1)) ∈ (𝓡∂ (2 + 1)).boundary V.carrier :=
      (hcB _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    rw [faceMap, faceDiffeo_apply, collarChart, h0, hU₀ (p.1, p.2.1) hp.2, hB _ hb]
  have h0U : (0 : ℝ × ℝ × ℝ) ∈ U := ⟨mem_ball_self (by norm_num), hU₀0⟩
  set x : V.carrier := collarChart c g 0 with hx
  have hx' : h (T.faceMap a 0) = x := hagree 0 h0U rfl
  have hrange : range (fun p : {p : (ℝ × ℝ × ℝ) // p ∈ N ∧ 0 ≤ p.2.2} => collarChart c g p) ∈ 𝓝 x :=
    hj.isOpen_range.mem_nhds ⟨⟨0, hN0, le_rfl⟩, rfl⟩
  obtain ⟨O, hO, hOc, hOs⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hrange (hS.isClosed.isOpen_compl.mem_nhds (hx' ▸ hSa)))
  obtain ⟨f, hf, hev⟩ := exists_isotopic_straightening hN hN0 hj
    (isOpen_ball.inter (hU₀o.preimage (by fun_prop))) h0U
    (h.continuous.comp_continuousOn ((T.continuousOn_faceMap a).mono fun p hp => ⟨hp.1.1, hp.2⟩))
    (fun p hp q hq e => T.injOn_faceMap a ⟨hp.1.1, hp.2⟩ ⟨hq.1.1, hq.2⟩ (h.injective e))
    hagree hO
  refine ⟨f, hf.mono fun y hy => ?_, fun y hy => ?_, hev⟩
  · by_cases hyO : y ∈ O
    · obtain ⟨p, rfl⟩ := (hOs hyO).1
      refine Or.inr ⟨p, ⟨p.2.1, ?_⟩, rfl⟩
      have := (hcB _).1 hy
      rwa [show (Manifold.halfLineMk p.1.2.2).1 0 = p.1.2.2 from
        Manifold.halfLineCoord_mk_of_nonneg p.2.2] at this
    · exact Or.inl hyO
  · obtain ⟨K, -, hK⟩ := hf.exists_homotopy
    filter_upwards [hOc.isOpen_compl.mem_nhds fun hyO => (hOs hyO).2 hy] with z hz
    exact (K.apply_one z).symm.trans (hK 1 z (Or.inl hz))

/-- **Products at the free faces.**  If every free face is smooth in an end near its barycentre,
an isotopy that keeps the boundary makes the system a product with the collars near them. -/
theorem exists_collar_product (hfree : ∀ a, T.mate a = none →
    (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
    ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z)) :
    ∃ h : V.carrier ≃ₜ V.carrier,
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧
      ∀ a, T.mate a = none → ∃ δ > 0,
        (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
            h (T.chart a.1 (inward a.2 u v s)) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
        ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
            h (T.chart a.1 (inward a.2 u v s)) = V.outCollar (Manifold.halfLineMk s, g (u, v)) := by
  classical
  let IsProd (h : V.carrier ≃ₜ V.carrier) (a : Fin T.card × Fin 4) : Prop :=
    (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ᶠ w in 𝓝[{w : (ℝ × ℝ × ℝ) | 0 ≤ w.2.2}] 0, h (T.faceMap a w) = collarChart V.inCollar g w) ∨
    ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ᶠ w in 𝓝[{w : (ℝ × ℝ × ℝ) | 0 ≤ w.2.2}] 0, h (T.faceMap a w) = collarChart V.outCollar g w
  suffices key : ∀ s : Finset (Fin T.card × Fin 4), (∀ a ∈ s, T.mate a = none) →
      ∃ h : V.carrier ≃ₜ V.carrier,
        Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧ ∀ a ∈ s, IsProd h a by
    obtain ⟨h, hh, hp⟩ := key (Finset.univ.filter fun a => T.mate a = none)
      fun a ha => (Finset.mem_filter.1 ha).2
    refine ⟨h, hh, fun a ha => ?_⟩
    have key' : ∀ {F : Type} (c : EuclideanHalfSpace 1 × F → V.carrier) (g : ℝ × ℝ → F),
        (∀ᶠ w in 𝓝[{w : (ℝ × ℝ × ℝ) | 0 ≤ w.2.2}] 0, h (T.faceMap a w) = collarChart c g w) →
        ∃ δ > 0, ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          h (T.chart a.1 (inward a.2 u v s)) = c (Manifold.halfLineMk s, g (u, v)) := by
      intro F c g hev
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨δ, hδ, fun u v s hu hv h0 hs => ?_⟩
      have hw : ((u, v, s) : (ℝ × ℝ × ℝ)) ∈ ball 0 δ := by
        simp [Prod.norm_def, abs_of_nonneg h0, hu, hv, hs]
      have he : h (T.faceMap a (u, v, s)) = collarChart c g (u, v, s) := hsub ⟨hw, h0⟩
      rwa [faceMap, faceDiffeo_apply, collarChart] at he
    rcases hp a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) with ⟨g, hg, hev⟩ | ⟨g, hg, hev⟩
    · obtain ⟨δ, hδ, hd⟩ := key' _ g hev
      exact ⟨δ, hδ, Or.inl ⟨g, hg, hd⟩⟩
    · obtain ⟨δ, hδ, hd⟩ := key' _ g hev
      exact ⟨δ, hδ, Or.inr ⟨g, hg, hd⟩⟩
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨_, Canon.isIsotopicToIdRel_refl _, by simp⟩
  | insert a s has ih =>
    intro hs
    obtain ⟨h, hh, hp⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hB : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x := fun x hx => by
      obtain ⟨K, -, hK⟩ := hh.exists_homotopy
      exact (K.apply_one x).symm.trans (hK 1 x hx)
    have ha := hs a (Finset.mem_insert_self a s)
    set S : Set V.carrier := (fun b => h (T.faceMap b 0)) '' (s : Set (Fin T.card × Fin 4))
    have hSa : h (T.faceMap a 0) ∉ S := by
      rintro ⟨b, hb, he⟩
      rcases T.eq_of_faceMap_eq (mem_ball_self (by norm_num)) le_rfl
        (mem_ball_self (by norm_num)) le_rfl (h.injective he) with ⟨e₁, e₂⟩ | ⟨e, -⟩
      · have := congrArg (fun p => DualModel.bary p b.2) e₂
        rw [bary_faceDiffeo_self] at this
        exact has (Prod.ext e₁.symm
          (eq_of_bary_faceDiffeo_eq_zero (mem_ball_self (by norm_num))
            (this.symm.trans (by simp))).1.symm ▸ hb)
      · simp [hs b (Finset.mem_insert_of_mem hb)] at e
    suffices key : ∃ f : V.carrier ≃ₜ V.carrier,
        Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) f ∧
          (∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = y) ∧ IsProd (h.trans f) a by
      obtain ⟨f, hf, hfS, hfa⟩ := key
      refine ⟨h.trans f, hh.trans hf, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hfa
      have ht : Tendsto (fun w => h (T.faceMap b w)) (𝓝[{w : (ℝ × ℝ × ℝ) | 0 ≤ w.2.2}] 0)
          (𝓝 (h (T.faceMap b 0))) := by
        refine h.continuous.continuousAt.tendsto.comp ?_
        have hb := T.continuousOn_faceMap b 0
          ⟨mem_ball_self (by norm_num), (le_refl 0 : (0 : ℝ) ≤ 0)⟩
        exact continuousWithinAt_inter (ball_mem_nhds 0 (by norm_num)) |>.1
          (inter_comm (ball (0 : ℝ × ℝ × ℝ) (1 / 12)) _ ▸ hb)
      have hfix := ht.eventually (hfS _ ⟨b, hb, rfl⟩)
      rcases hp b hb with ⟨g, hg, hev⟩ | ⟨g, hg, hev⟩
      · exact Or.inl ⟨g, hg, by filter_upwards [hfix, hev] with w h₁ h₂; exact h₁.trans h₂⟩
      · exact Or.inr ⟨g, hg, by filter_upwards [hfix, hev] with w h₁ h₂; exact h₁.trans h₂⟩
    rcases hfree a ha with ⟨g, hg, hev⟩ | ⟨g, hg, hev⟩
    · obtain ⟨f, hf, hfS, hfa⟩ := exists_collar_step V.isOpenEmbedding_inCollar
        (fun q => ⟨fun hq => by
            rcases V.boundary_eq ▸ hq with ⟨r, hr, e⟩ | ⟨r, -, e⟩
            · exact V.injective_inCollar e ▸ hr
            · exact absurd e.symm (V.inCollar_ne_outCollar q r),
          fun hq => V.boundary_eq ▸ Or.inl ⟨q, hq, rfl⟩⟩)
        hg hev hB (s.finite_toSet.image _) hSa
      exact ⟨f, hf, hfS, Or.inl ⟨g, hg, hfa⟩⟩
    · obtain ⟨f, hf, hfS, hfa⟩ := exists_collar_step V.isOpenEmbedding_outCollar
        (fun q => ⟨fun hq => by
            rcases V.boundary_eq ▸ hq with ⟨r, -, e⟩ | ⟨r, hr, e⟩
            · exact absurd e (V.inCollar_ne_outCollar r q)
            · exact V.injective_outCollar e ▸ hr,
          fun hq => V.boundary_eq ▸ Or.inr ⟨q, hq, rfl⟩⟩)
        hg hev hB (s.finite_toSet.image _) hSa
      exact ⟨f, hf, hfS, Or.inr ⟨g, hg, hfa⟩⟩

end TetraSystem

end DefectTQFT
