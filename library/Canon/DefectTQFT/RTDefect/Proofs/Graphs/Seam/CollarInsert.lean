/-
A graph of the cylinder inserted in the collar of a bordism.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# A graph of the cylinder in a collar

A graph in the cylinder over the incoming surface, followed by a graph in a bordism, is the graph
which shows the first squeezed below a small depth of the incoming collar and the second beyond
it.

## Main definitions

* `FieldTheoryResults.RTDefect.collarInsert`: the cylinder squeezed into the collar.

## Main results

* `FieldTheoryResults.RTDefect.exists_collarInsert`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open RibbonGraphB (outward)
open CGP (cylinderPoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The cylinder squeezed into the incoming collar by a profile. -/
def collarInsert {S T : ClosedOrientedManifold 2} (W : BordismB S T) (φ : ℝ → ℝ)
    (w : (BordismB.cylinder S).carrier) : W.carrier :=
  W.inCollar (halfLineMk (φ (BordismB.cylinderDiffeomorph S w).1),
    (BordismB.cylinderDiffeomorph S w).2)

/-- The insertion fills the collar up to the last depth. -/
theorem range_collarInsert {S T : ClosedOrientedManifold 2} (W : BordismB S T) {φ : ℝ → ℝ}
    {η : ℝ} (hc : Continuous φ) (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = η) :
    range (collarInsert W φ) = W.inCollar '' {q | halfLineCoord q.1 ≤ η} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨_, ?_, rfl⟩
    obtain ⟨hz0, hz1⟩ := (BordismB.cylinderDiffeomorph S z).1.2
    show halfLineCoord (halfLineMk _) ≤ η
    rw [halfLineCoord_mk_of_nonneg (h0.ge.trans (hm.monotone hz0)), ← h1]
    exact hm.monotone hz1
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show halfLineCoord q.1 ∈ Icc (φ 0) (φ 1) by
        rw [h0, h1]; exact ⟨halfLineCoord_nonneg _, hq⟩)
    refine ⟨(BordismB.cylinderDiffeomorph S).symm (⟨t, ht⟩, q.2), ?_⟩
    simp [collarInsert, e, halfLineMk_coord]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (Q : CircleModel θ S)
  {T : DecoratedSurface C} {W : BordismB S.surface T.surface}

/-- **A graph of the cylinder before a graph of a bordism** is one graph of the bordism: the first
squeezed below a depth, the second beyond. -/
theorem exists_collarInsert (G : CobordismGraph (S := Q.marked true) (S' := T) W)
    (B : CobordismGraph (S := Q.marked false) (S' := Q.marked true)
      (BordismB.cylinder S.surface)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (φ : ℝ → ℝ), 0 < η ∧ η < δ ∧ ContDiff ℝ ∞ φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = η ∧
      (∀ t, 0 < deriv φ t) ∧ (∃ ε > η, G.IsStraightBelow W.inCollar false (Q.marked true).marks ε) ∧
      (∀ z ∈ B.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (collarInsert W φ) z.1) ∧
      ∃ T₂ : CobordismGraph (S := Q.marked false) (S' := T) W,
        {z ∈ T₂.figure.1 | z.1 ∉ (fun y => W.inCollar (halfLineMk η, y)) ''
            (MarkedPoint.pt '' (Q.marked true).marks)} =
          (B.figure.map (collarInsert W φ)).1 ∪
            {z ∈ G.figure.1 | z.1 ∉ W.inCollar '' {q | halfLineCoord q.1 ≤ η}} ∧
        T₂.figure.2 = (B.figure.map (collarInsert W φ)).2 ∪ G.figure.2 ∧
        (fun y => W.inCollar (halfLineMk η, y)) '' (MarkedPoint.pt '' (Q.marked true).marks) ⊆
          T₂.support ∧
        ∀ (n : ℤ) (M : DecoratedCobordism (Q.marked false) T),
          DecoratedCobordism.IsGluing
              (⟨BordismB.cylinder S.surface, B, 0⟩ :
                DecoratedCobordism (Q.marked false) (Q.marked true))
              (⟨W, G, n⟩ : DecoratedCobordism (Q.marked true) T) M →
            M.IsDiffeomorphic (⟨W, T₂, n⟩ : DecoratedCobordism (Q.marked false) T) := by
  have hc := W.isLocalDiffeomorph_inCollar
  have hinj := W.injective_inCollar
  set c := W.inCollar
  obtain ⟨ε, hε, hS₀⟩ := G.exists_isStraightBelow_inCollar
  set ε₁ := min ε δ
  have hε₁ : 0 < ε₁ := lt_min hε hδ
  obtain ⟨Φ, hm, hdpos, h0, h3, hR⟩ := CGP.exists_stretch hε₁
  have hz : Φ 0 = 0 := h0 0 (by linarith)
  have hms : StrictMono Φ.symm := fun x y h => hm.lt_iff_lt.1 (by simpa using h)
  set ψ := collarTwistOfDiffeomorph hc hinj Φ hm hz hR
  have hψ : CGP.IsBordismEquiv W W ψ := by
    refine ⟨W.orientation.preserves_collarTwistOfDiffeomorph hc hinj Φ hm hz hR,
      ⟨ε₁ / 4, by linarith, fun p hp => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩
    · exact collarTwist_apply_of_eq hinj (h0 _ (le_of_lt hp))
    · exact collarTwist_of_notMem_range
        (fun h => Set.disjoint_right.1 W.disjoint_range ⟨p, rfl⟩ h) _
  have hψc : ∀ u, 0 ≤ u → ∀ x, ψ (c (halfLineMk u, x)) = c (halfLineMk (Φ u), x) := fun u hu x => by
    show collarTwist c Φ _ = _
    rw [collarTwist_apply hinj, halfLineMap_mk _ hu]
  have hS := hS₀.map hε hc hinj ψ hψ hm (fun t => ⟨deriv Φ t, hdpos t,
    (Φ.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt⟩) hz hψc
  have hlong : 3 < Φ ε :=
    (h3 _ le_rfl).trans_lt (hm ((half_lt_self hε₁).trans_le (min_le_left _ _)))
  set Gψ := G.map ψ hψ
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨s, hsm, hs0, hsR⟩ := exists_diffeomorph_shift_eq_id (zero_lt_one (α := ℝ))
  have hj := BordismB.isGluing_cylinder_left W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ s hsm hs0
    fun t ht => hsR t (by linarith)
  set jC := c ∘ fun w => (halfLineMk (β (BordismB.cylinderDiffeomorph S.surface w).1),
    (BordismB.cylinderDiffeomorph S.surface w).2)
  set jW := collarTwist c s
  have hsd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt s d t := fun t => by
    have hd : HasDerivAt s (deriv s t) t :=
      (s.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt
    have hd' : HasDerivAt s.symm (deriv s.symm (s t)) (s t) :=
      (s.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    refine ⟨_, (hsm.monotone.deriv_nonneg).lt_of_ne fun h0 => ?_, hd⟩
    have h1 := (hd'.comp t hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => (s.symm_apply_apply u).symm : (id : ℝ → ℝ) =ᶠ[𝓝 t] _)
    rw [← h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = collarLine c false (β t, x) := fun t ht x => by
    simp [jC, collarLine, CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht, outward]
  obtain ⟨-, hfig, hsq⟩ := hS.absorb hlong hc hinj (s := s) (γ := β) hsm hsd
    (by rw [hs0 0 zero_le_one, zero_add]) (fun t ht => hsR t (by linarith))
    (fun t _ => ⟨_, hβ.deriv_pos t, (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    (fun t ht => by simpa [outward] using ⟨hβ.nonneg ht.1, hβ.le_one ht.2⟩)
    (by
      rw [image_Ioo_of_hasDerivAt hβ.strictMono (fun t => ⟨_, hβ.deriv_pos t,
        (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩) zero_le_one, hβ.apply_zero,
        hβ.apply_one]
      simp [outward, Set.Ioo])
    (jC := jC) hjC
    (fun t ht x => (hj.isLocalDiffeomorphAt_left _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact DecoratedCobordism.cylinderPoint_ne ht (Or.inr rfl) x y
        ((CGP.cylinder_outEnd_eq S.surface y).symm.trans hy.symm)).mdifferentiableAt (by simp))
    (fun u hu x => (hj.isLocalDiffeomorphAt_right _ fun ⟨q, hq, e⟩ => by
      rw [hinj e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp))
    hj.range_union {z | CGP.cylinderProj S.surface z ∈
      MarkedPoint.pt '' (Q.marked true).marks} (fun _ => Iff.rfl)
  -- beyond the squeezed cylinder the long straight graph is its own image
  have hins₁ : collarInsert W β = jC := rfl
  have hrC : range jC = c '' {q | halfLineCoord q.1 ≤ 1} :=
    hins₁ ▸ range_collarInsert W hβ.contDiff.continuous hβ.strictMono hβ.apply_zero hβ.apply_one
  have hjW : (Gψ.figure.map jW).1 = {z ∈ Gψ.figure.1 | z.1 ∉ range jC} := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hn : jW z.1 ∉ range jC := fun ⟨w, e⟩ => by
        obtain ⟨y, -, hy⟩ := (hj.eq_iff w z.1).1 e
        exact (Gψ.fst_mem_of_mem_figure hz).2.1 ⟨_, halfLineCoord_mk_of_nonneg le_rfl, hy.symm⟩
      refine ⟨(hfig.ge (Or.inr ⟨z, hz, rfl⟩)).1, hn⟩
    · have h1 : z.1 ∉ range fun x => c (halfLineMk 1, x) := fun ⟨x, e⟩ =>
        hz.2 (hrC ▸ ⟨_, (halfLineCoord_mk_of_nonneg zero_le_one).le, e⟩)
      refine (hfig.le ⟨hz.1, h1⟩).resolve_left ?_
      rintro ⟨z₀, -, rfl⟩
      exact hz.2 (mem_range_self _)
  -- the glued graph, pulled back
  obtain ⟨A⟩ := Gluing.exists_seams hj B Gψ
  set T₁ := A.graph hj
  have hT₁s : T₁.support = jC '' B.support ∪ jW '' Gψ.support := A.support_graph hj
  have hT₁f : {z ∈ T₁.figure.1 | z.1 ∉ range (jC ∘ (BordismB.cylinder S.surface).outEnd)} =
      (B.figure.map jC).1 ∪ (Gψ.figure.map jW).1 := A.figure_graph_fst hj
  have hψs : CGP.IsBordismEquiv W W ψ.symm := hψ.symm
  set T₂ := T₁.map ψ.symm hψs
  set η := Φ.symm 1 with hη
  set φ := fun t => Φ.symm (β t)
  have hφ0 : φ 0 = 0 := by
    show Φ.symm (β 0) = 0
    rw [hβ.apply_zero]
    exact hm.injective (by rw [Φ.apply_symm_apply, hz])
  have hφ1 : φ 1 = η := by show Φ.symm (β 1) = η; rw [hβ.apply_one]
  have hη0 : 0 < η := by
    rw [← hφ1, ← hφ0]
    exact (hms.comp hβ.strictMono) one_pos
  have hηε : η < ε₁ := hm.lt_iff_lt.1 (by
    rw [hη, Φ.apply_symm_apply]
    linarith [h3 _ le_rfl, hm (half_lt_self hε₁)])
  have hins : ∀ w, ψ (collarInsert W φ w) = jC w := fun w => by
    refine (hψc _ (hφ0.ge.trans ((hms.comp hβ.strictMono).monotone
      (BordismB.cylinderDiffeomorph S.surface w).1.2.1)) _).trans ?_
    simp [jC]
  have hins' : collarInsert W φ = ψ.symm ∘ jC := funext fun w => by
    rw [Function.comp_apply, ← hins, Diffeomorph.symm_apply_apply]
  have hr : range (collarInsert W φ) = c '' {q | halfLineCoord q.1 ≤ η} :=
    range_collarInsert W (Φ.symm.contMDiff.continuous.comp hβ.contDiff.continuous)
      (hms.comp hβ.strictMono) hφ0 hφ1
  have hBd : ∀ z ∈ B.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jC z.1 := fun z hz =>
    (hj.isLocalDiffeomorphAt_left _ (B.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)
  have hBψ : (B.figure.map jC).map ψ.symm = B.figure.map (collarInsert W φ) := by
    rw [BordismFigure.map_map_of_mem _ _ _ hBd fun z _ => ψ.symm.mdifferentiable (by simp) _,
      hins']
  have hGψ : Gψ.figure.map ψ.symm = G.figure := by
    rw [G.figure_map ψ hψ, BordismFigure.map_map_of_mem _ _ _
      (fun z _ => ψ.mdifferentiable (by simp) _) fun z _ => ψ.symm.mdifferentiable (by simp) _,
      show (ψ.symm ∘ ψ) = id from funext fun x => ψ.symm_apply_apply x, BordismFigure.map_id_eq]
  have hseam : ∀ y, ψ (c (halfLineMk η, y)) = jC ((BordismB.cylinder S.surface).outEnd y) :=
    fun y => by
      rw [hψc _ hη0.le, hη, Φ.apply_symm_apply, CGP.cylinder_outEnd_eq,
        hjC 1 ⟨zero_le_one, le_rfl⟩, hβ.apply_one]
      simp [collarLine, outward]
  have hφd : ∀ t, 0 < deriv φ t := fun t => by
    have hd : HasDerivAt Φ.symm (deriv Φ.symm (β t)) (β t) :=
      (Φ.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    have hd' : HasDerivAt Φ (deriv Φ (Φ.symm (β t))) (Φ.symm (β t)) :=
      (Φ.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    have h1 := (hd'.comp (β t) hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => (Φ.apply_symm_apply u).symm : (id : ℝ → ℝ) =ᶠ[𝓝 _] _)
    have h2 : 0 < deriv Φ.symm (β t) := (pos_iff_pos_of_mul_pos
      ((hasDerivAt_id (β t)).unique h1 ▸ one_pos)).1 (hdpos _)
    rw [show deriv φ t = _ from
      (hd.comp t (hβ.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos h2 (hβ.deriv_pos t)
  refine ⟨η, φ, hη0, hηε.trans_le (min_le_right _ _),
    Φ.symm.contMDiff.contDiff.comp hβ.contDiff, hms.comp hβ.strictMono, hφ0, hφ1, hφd,
    ⟨ε, hηε.trans_le (min_le_left _ _), hS₀⟩, fun z hz => ?_, T₂, ?_, ?_, ?_, fun n M hM => ?_⟩
  · rw [hins']
    exact (ψ.symm.mdifferentiable (by simp) _).comp _ (hBd z hz)
  · have hmem : ∀ z ∈ T₁.figure.1,
        z.1 ∈ (jC ∘ (BordismB.cylinder S.surface).outEnd) ''
            (MarkedPoint.pt '' (Q.marked true).marks) ↔
          z.1 ∈ range (jC ∘ (BordismB.cylinder S.surface).outEnd) := fun z hz =>
      ⟨fun h => image_subset_range _ _ h, fun h => DecoratedCobordism.fst_mem_of_mem_range_seam
        (M₁ := (⟨BordismB.cylinder S.surface, B, 0⟩ :
          DecoratedCobordism (Q.marked false) (Q.marked true)))
        (M₂ := (⟨W, Gψ, 0⟩ : DecoratedCobordism (Q.marked true) T)) hj T₁ hT₁s hz h⟩
    have hF : ∀ x, ψ.symm x ∈ (fun y => c (halfLineMk η, y)) ''
          (MarkedPoint.pt '' (Q.marked true).marks) ↔
        x ∈ (jC ∘ (BordismB.cylinder S.surface).outEnd) ''
          (MarkedPoint.pt '' (Q.marked true).marks) := fun x => by
      refine exists_congr fun y => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
      · rw [Function.comp_apply, ← hseam, ← ψ.apply_symm_apply x, ← e]
      · rw [← e, Function.comp_apply, ← hseam, ψ.symm_apply_apply]
    rw [← hBψ, show T₂.figure = T₁.figure.map ψ.symm from T₁.figure_map _ _]
    rw [← hGψ]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hn⟩
      rcases hT₁f.le ⟨hz₀, fun h => hn ((hF _).2 ((hmem z₀ hz₀).2 h))⟩ with h | h
      · exact Or.inl ⟨z₀, h, rfl⟩
      · rw [hjW] at h
        refine Or.inr ⟨⟨z₀, h.1, rfl⟩, fun hq => h.2 ?_⟩
        obtain ⟨w, hw⟩ := hr.symm ▸ hq
        exact ⟨w, by rw [← hins, hw]; exact ψ.apply_symm_apply _⟩
    · rintro (⟨z₀, hz₀, rfl⟩ | ⟨⟨z₀, hz₀, rfl⟩, hn⟩)
      · obtain ⟨h1, h2⟩ := hT₁f.ge (Or.inl hz₀)
        exact ⟨⟨z₀, h1, rfl⟩, fun h => h2 ((hmem z₀ h1).1 ((hF _).1 h))⟩
      · have h3 : z₀.1 ∉ range jC := fun ⟨w, e⟩ =>
          hn (hr ▸ ⟨w, (congrFun hins' w).trans (congrArg ψ.symm e)⟩)
        obtain ⟨h1, h2⟩ := hT₁f.ge (Or.inr (hjW.ge ⟨hz₀, h3⟩))
        exact ⟨⟨z₀, h1, rfl⟩, fun h => h2 ((hmem z₀ h1).1 ((hF _).1 h))⟩
  · rw [← hBψ, ← hGψ, show T₂.figure = T₁.figure.map ψ.symm from T₁.figure_map _ _]
    show _ '' T₁.figure.2 = _ '' _ ∪ _ '' _
    rw [show T₁.figure.2 = (B.figure.map jC).2 ∪ (Gψ.figure.map jW).2 from A.figure_graph_snd hj,
      show (Gψ.figure.map jW).2 = Gψ.figure.2 from hsq.symm, image_union]
  · rintro _ ⟨y, hy, rfl⟩
    rw [show T₂.support = ψ.symm '' T₁.support from T₁.support_map _ _, hT₁s]
    exact ⟨jC ((BordismB.cylinder S.surface).outEnd y),
      Or.inl ⟨_, (B.outEnd_mem_support_iff y).2 hy, rfl⟩, by rw [← hseam, ψ.symm_apply_apply]⟩
  · obtain ⟨b, hb, hL⟩ := (Q.marked true).isLagrangian
    have hcm : CGP.IsCylinderMap (BordismB.cylinder S.surface)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (BordismB.cylinderDiffeomorph S.surface) :=
      CGP.isCylinderMap_cylinder S.surface
    have hX : DecoratedCobordism.IsGluing
        (⟨BordismB.cylinder S.surface, B, 0⟩ :
          DecoratedCobordism (Q.marked false) (Q.marked true))
        (⟨W, Gψ, n⟩ : DecoratedCobordism (Q.marked true) T)
        (⟨W, T₁, n⟩ : DecoratedCobordism (Q.marked false) T) := by
      refine ⟨jC, jW, hj, hT₁s, hT₁f, A.figure_graph_snd hj, b, hb, ?_⟩
      have hpush : (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian :=
        map_comap_map_inEnd_cylinder _ _
      show n = 0 + n -
        b.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian S.lagrangian) _ _
      rw [hpush]
      exact ((congrArg (0 + n - ·)
        (LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic b hL.1 _)).trans (by simp)).symm
    exact (hM.isDiffeomorphic_congr
      ((⟨BordismB.cylinder S.surface, B, 0⟩ :
        DecoratedCobordism (Q.marked false) (Q.marked true)).isDiffeomorphic_refl)
      ((⟨W, G, n⟩ : DecoratedCobordism (Q.marked true) T).isDiffeomorphic_map ψ hψ) hX).trans
      ((⟨W, T₁, n⟩ : DecoratedCobordism (Q.marked false) T).isDiffeomorphic_map ψ.symm hψs)

end FieldTheoryResults.RTDefect

end
