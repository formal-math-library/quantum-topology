import Canon.Geometry.Diffeology.PlotTopology
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Convenient.GeneratedBy

open Topology Manifold ContDiff Set TopologicalSpace

namespace TopologicalSpace.PlotTopologySanity

theorem isOpen_plotTopology_iff {X : Type*} {ι : Type*} {J : ι → Type*}
    [∀ i, TopologicalSpace (J i)] (p : ∀ i, J i → X) (U : Set X) :
    IsOpen[plotTopology p] U ↔ ∀ i, IsOpen (p i ⁻¹' U) :=
  isOpen_iSup_iff

theorem continuous_plot_plotTopology {X : Type*} {ι : Type*} {J : ι → Type*}
    [∀ i, TopologicalSpace (J i)] (p : ∀ i, J i → X) (i : ι) :
    Continuous[inferInstance, plotTopology p] (p i) :=
  continuous_def.2 fun U hU => (isOpen_plotTopology_iff p U).1 hU i

theorem isOpen_plotTopology_of_continuous_plots {X : Type*} {ι : Type*} {J : ι → Type*}
    [∀ i, TopologicalSpace (J i)] (p : ∀ i, J i → X) (t : TopologicalSpace X)
    (ht : ∀ i, Continuous[inferInstance, t] (p i)) (U : Set X) (hU : IsOpen[t] U) :
    IsOpen[plotTopology p] U :=
  (isOpen_plotTopology_iff p U).2 fun i => continuous_def.1 (ht i) U hU

theorem plotTopology_le_iff_continuous_plots {X : Type*} {ι : Type*} {J : ι → Type*}
    [∀ i, TopologicalSpace (J i)] (p : ∀ i, J i → X) (t : TopologicalSpace X) :
    plotTopology p ≤ t ↔ ∀ i, Continuous[inferInstance, t] (p i) :=
  ⟨fun h i => continuous_def.2 fun U hU =>
      (isOpen_plotTopology_iff p U).1 (TopologicalSpace.le_def.1 h U hU) i,
    fun h => TopologicalSpace.le_def.2 fun U hU =>
      isOpen_plotTopology_of_continuous_plots p t h U hU⟩

theorem plotTopology_id_eq (X : Type) [t : TopologicalSpace X] :
    plotTopology (fun (_ : Unit) (x : X) => x) = t :=
  TopologicalSpace.ext_iff.2 fun U =>
    (isOpen_plotTopology_iff (fun (_ : Unit) (x : X) => x) U).trans
      ⟨fun h => h (), fun h _ => h⟩

theorem plotTopology_const_real_eq_bot :
    plotTopology (fun (x : ℝ) (_ : ℝ) => x) = ⊥ :=
  le_bot_iff.mp <| TopologicalSpace.le_def.2 fun U _ =>
    (isOpen_plotTopology_iff (fun (x : ℝ) (_ : ℝ) => x) U).2 fun x => by
      by_cases hx : x ∈ U
      · have : (fun _ : ℝ => x) ⁻¹' U = univ := by ext; simp [hx]
        rw [this]; exact isOpen_univ
      · have : (fun _ : ℝ => x) ⁻¹' U = ∅ := by ext; simp [hx]
        rw [this]; exact isOpen_empty

theorem plotTopology_points_eq_bot (X : Type) : plotTopology (fun (x : X) (_ : Unit) => x) = ⊥ :=
  le_bot_iff.mp <| TopologicalSpace.le_def.2 fun _ _ =>
    isOpen_iSup_iff.2 fun _ => isOpen_coinduced.2 (isOpen_discrete _)

theorem plotTopology_empty_eq_bot (X : Type) :
    plotTopology (J := fun _ : Empty => Unit) (fun i => i.elim : Empty → Unit → X) = ⊥ :=
  le_bot_iff.mp <| TopologicalSpace.le_def.2 fun _ _ =>
    isOpen_iSup_iff.2 fun i => i.elim

theorem plotTopology_plots_eq_dTopology (X : Type) [DiffeologicalSpace X] :
    plotTopology (fun i : (Σ n, {p : EuclideanSpace ℝ (Fin n) → X // Diffeology.IsPlot p}) =>
      i.2.1) = Diffeology.dTopology := by
  refine le_antisymm (TopologicalSpace.le_def.2 fun U hU => ?_)
    (TopologicalSpace.le_def.2 fun U hU => ?_)
  · exact isOpen_iSup_iff.2 fun i =>
      isOpen_coinduced.2 (Diffeology.isOpen_iff_preimages_plots.1 hU _ _ i.2.2)
  · exact Diffeology.isOpen_iff_preimages_plots.2 fun n p hp =>
      isOpen_coinduced.1 (isOpen_iSup_iff.1 hU ⟨n, p, hp⟩)

theorem canonicalPlotTopology_le (Y : Type) [t : TopologicalSpace Y] :
    canonicalPlotTopology Y ≤ t :=
  TopologicalSpace.le_def.2 fun U hU =>
    (isOpen_plotTopology_iff (fun i : ManifoldPlot Y => ⇑i.toContinuousMap) U).2 fun i =>
      hU.preimage i.toContinuousMap.continuous

theorem canonicalPlotTopology_euclideanSpace (n : ℕ) :
    canonicalPlotTopology (EuclideanSpace ℝ (Fin n)) =
      (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin n))) :=
  le_antisymm (canonicalPlotTopology_le _) <| TopologicalSpace.le_def.2 fun U hU =>
    (isOpen_plotTopology_iff (fun i : ManifoldPlot (EuclideanSpace ℝ (Fin n)) =>
      ⇑i.toContinuousMap) U).1 hU ⟨n, EuclideanSpace ℝ (Fin n), ContinuousMap.id _⟩

theorem canonicalPlotTopology_eq_generatedBy (Y : Type) [TopologicalSpace Y] :
    canonicalPlotTopology Y = generatedBy (fun n : ℕ => Fin n → ℝ) (Y := Y) := by
  refine le_antisymm (TopologicalSpace.le_def.2 fun U hU => ?_)
    (TopologicalSpace.le_def.2 fun U hU => ?_)
  · refine isOpen_iSup_iff.2 fun q => isOpen_coinduced.2 <|
      isOpen_iff_forall_mem_open.2 fun x hx => ?_
    let c := chartAt (EuclideanSpace ℝ (Fin q.dim)) x
    obtain ⟨r, hr, hrt⟩ :=
      Metric.isOpen_iff.1 c.open_target (c x) (c.map_source (mem_chart_source _ x))
    let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin q.dim))
        (EuclideanSpace ℝ (Fin q.dim)) :=
      OpenPartialHomeomorph.univBall (c x) r
    have hφt : ∀ w, φ w ∈ c.target := fun w => hrt <| by
      rw [← OpenPartialHomeomorph.univBall_target (c x) hr]
      exact φ.map_source (by simp [φ])
    let e := EuclideanSpace.equiv (Fin q.dim) ℝ
    let g : C(Fin q.dim → ℝ, Y) := ⟨fun v => q.toContinuousMap (c.symm (φ (e.symm v))),
      q.toContinuousMap.continuous.comp <| c.continuousOn_symm.comp_continuous
        ((OpenPartialHomeomorph.continuous_univBall _ _).comp e.symm.continuous) fun _ => hφt _⟩
    have hg : IsOpen (g ⁻¹' U) :=
      isOpen_coinduced.1 (isOpen_iSup_iff.1 (isOpen_iSup_iff.1 hU q.dim) g)
    let W := (fun w => q.toContinuousMap (c.symm (φ w))) ⁻¹' U
    have hW : IsOpen W := by
      have : W = e ⁻¹' (g ⁻¹' U) := by
        ext w
        simp only [W, g, mem_preimage, ContinuousMap.coe_mk,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [this]
      exact hg.preimage e.continuous
    refine ⟨c.source ∩ c ⁻¹' (φ '' W), ?_,
      c.isOpen_inter_preimage (φ.isOpen_image_of_subset_source hW (by simp [φ])), ?_⟩
    · rintro y ⟨hy, w, hw, hwy⟩
      show q.toContinuousMap y ∈ U
      rw [← c.left_inv hy, ← hwy]
      exact hw
    · refine ⟨mem_chart_source _ x, 0, ?_, by simp [φ]⟩
      show q.toContinuousMap (c.symm (φ 0)) ∈ U
      rw [show φ 0 = c x by simp [φ], c.left_inv (mem_chart_source _ x)]
      exact hx
  · refine isOpen_iSup_iff.2 fun n => isOpen_iSup_iff.2 fun f => isOpen_coinduced.2 ?_
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have h := isOpen_coinduced.1 (isOpen_iSup_iff.1 hU
      ⟨n, EuclideanSpace ℝ (Fin n), f.comp ⟨e, e.continuous⟩⟩)
    have h2 : IsOpen (e.symm ⁻¹' ((f ∘ e) ⁻¹' U)) := e.symm.continuous.isOpen_preimage _ h
    convert h2 using 1
    ext v
    simp

theorem continuous_manifoldPlot {Y : Type*} [TopologicalSpace Y] (q : ManifoldPlot Y) :
    Continuous[inferInstance, canonicalPlotTopology Y] q.toContinuousMap :=
  continuous_def.2 fun _ hU => isOpen_coinduced.1 (isOpen_iSup_iff.1 hU q)

noncomputable def normPlot : ManifoldPlot ℝ where
  dim := 2
  Dom := EuclideanSpace ℝ (Fin 2)
  toContinuousMap := ⟨fun x => ‖x‖, continuous_norm⟩

theorem continuous_normPlot :
    Continuous[inferInstance, canonicalPlotTopology ℝ] normPlot.toContinuousMap :=
  continuous_manifoldPlot normPlot

def continuousPlots (X : Type) [TopologicalSpace X] : QuasiTopologicalSpace.{0, 0} X :=
   { plots := fun _ _ _ _ => {p | Continuous p}
     const_mem := fun _ _ _ _ _ => continuous_const
     comp_mem := fun {_ _} _ _ _ _ _ _ {_} hp {_} hf => hp.comp hf
     mem_iff_of_isClosed := fun {J} _ _ _ J₁ J₂ _ h₂ hd hu p => by
       refine ⟨fun hp => ⟨hp.comp continuous_subtype_val, hp.comp continuous_subtype_val⟩,
         fun ⟨hp₁, hp₂⟩ => continuous_iff_continuousAt.2 fun x => ?_⟩
       rcases (hu ▸ mem_univ x : x ∈ J₁ ∪ J₂) with hx | hx
       · have h₁' : J₁ ∈ 𝓝 x := Filter.mem_of_superset
           (h₂.isOpen_compl.mem_nhds (Set.disjoint_left.1 hd hx))
           fun y hy => (hu ▸ mem_univ y : y ∈ J₁ ∪ J₂).resolve_right hy
         exact (show ContinuousOn p J₁ from
           continuousOn_iff_continuous_domRestrict.2 hp₁).continuousAt h₁'
       · have h₂' : J₂ ∈ 𝓝 x := Filter.mem_of_superset
           (‹IsClosed J₁›.isOpen_compl.mem_nhds (Set.disjoint_right.1 hd hx))
           fun y hy => (hu ▸ mem_univ y : y ∈ J₁ ∪ J₂).resolve_left hy
         exact (show ContinuousOn p J₂ from
           continuousOn_iff_continuous_domRestrict.2 hp₂).continuousAt h₂'
     mem_iff_of_surjective := fun {_ _} _ _ _ _ _ _ {_} hf hs _ =>
       ⟨fun hp => hp.comp hf, fun hp => (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.2 hp⟩ }

theorem mem_continuousPlots_iff (X : Type) [TopologicalSpace X] (J : Type) [TopologicalSpace J]
    [CompactSpace J] [T2Space J] (p : J → X) : p ∈ (continuousPlots X).plots J ↔ Continuous p :=
  Iff.rfl

def continuousPlotsReal : QuasiTopologicalSpace.{0, 0} ℝ := continuousPlots ℝ

theorem val_mem_continuousPlotsReal :
    (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∈ continuousPlotsReal.plots (Icc (0 : ℝ) 1) :=
  continuous_subtype_val

theorem exists_quasiTopologicalSpace_continuous (X : Type) [TopologicalSpace X] :
    ∃ Q : QuasiTopologicalSpace.{0, 0} X, ∀ (J : Type) [TopologicalSpace J] [CompactSpace J]
      [T2Space J] (p : J → X), p ∈ Q.plots J ↔ Continuous p :=
  ⟨continuousPlots X, fun _ _ _ _ _ => Iff.rfl⟩

theorem not_exists_quasiTopologicalSpace_const :
    ¬ ∃ Q : QuasiTopologicalSpace.{0, 0} Bool, ∀ (J : Type) [TopologicalSpace J] [CompactSpace J]
      [T2Space J] (p : J → Bool), p ∈ Q.plots J ↔ ∃ b, p = fun _ => b := by
  rintro ⟨Q, hQ⟩
  have key := Q.mem_iff_of_isClosed ({false} : Set Bool) {true} (isClosed_discrete _)
    (isClosed_discrete _) (by simp) (by ext b; cases b <;> simp) id
  obtain ⟨b, hb⟩ := (hQ Bool id).1 (key.2 ⟨(hQ _ _).2 ⟨false, funext fun x => x.2⟩,
    (hQ _ _).2 ⟨true, funext fun x => x.2⟩⟩)
  have := congrFun hb (!b)
  cases b <;> simp at this

theorem exists_surjective_plot_comp_not_plot :
    ∃ (f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (p : Icc (0 : ℝ) 1 → ℝ), Function.Surjective f ∧
      p ∈ continuousPlotsReal.plots (Icc (0 : ℝ) 1) ∧
        p ∘ f ∉ continuousPlotsReal.plots (Icc (0 : ℝ) 1) := by
  let a : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  refine ⟨Equiv.swap a b, Subtype.val, (Equiv.swap a b).surjective, continuous_subtype_val,
    fun hc => ?_⟩
  have hc' : Continuous ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Equiv.swap a b) := hc
  have ho : IsOpen (((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Equiv.swap a b) ⁻¹' Ioi (1 / 4 : ℝ)) :=
    isOpen_Ioi.preimage hc'
  have ha : a ∈ ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Equiv.swap a b) ⁻¹' Ioi (1 / 4 : ℝ) := by
    show (1 / 4 : ℝ) < ((Equiv.swap a b a : Icc (0 : ℝ) 1) : ℝ)
    rw [Equiv.swap_apply_left]
    show (1 / 4 : ℝ) < 1 / 2
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho a ha
  have hpos : (0 : ℝ) < min (ε / 2) (1 / 8) := lt_min (by positivity) (by norm_num)
  have hle : min (ε / 2) (1 / 8 : ℝ) ≤ 1 / 8 := min_le_right _ _
  let x : Icc (0 : ℝ) 1 := ⟨min (ε / 2) (1 / 8), hpos.le, hle.trans (by norm_num)⟩
  have hx : x ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |min (ε / 2) (1 / 8) - 0| < ε
    rw [sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hxa : x ≠ a := fun e => by
    have h0 : min (ε / 2) (1 / 8 : ℝ) = 0 := congrArg Subtype.val e
    linarith
  have hxb : x ≠ b := fun e => by
    have h0 : min (ε / 2) (1 / 8 : ℝ) = 1 / 2 := congrArg Subtype.val e
    linarith
  have hlt : (1 / 4 : ℝ) < ((Equiv.swap a b x : Icc (0 : ℝ) 1) : ℝ) := hball hx
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hlt
  have hlt' : (1 / 4 : ℝ) < min (ε / 2) (1 / 8) := hlt
  linarith

noncomputable def translation (c : ℝ) : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := by rw [contMDiff_iff_contDiff]; exact contDiff_id.add contDiff_const
  contMDiff_invFun := by rw [contMDiff_iff_contDiff]; exact contDiff_id.add contDiff_const

noncomputable def translationEmb (c : ℝ) : OpenSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ where
  toFun := translation c
  isOpenEmbedding := (translation c).toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph := (translation c).isLocalDiffeomorph

noncomputable def shiftEmb : OpenSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ := translationEmb 1

theorem shiftEmb_apply (x : ℝ) : shiftEmb.toFun x = x + 1 := rfl

theorem isPlot_translationEmb_normSq :
    Diffeology.IsPlot (fun t : EuclideanSpace ℝ (Fin 1) => translationEmb (‖t‖ ^ 2)) :=
  show ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => q.2 + ‖q.1‖ ^ 2) from
    contMDiff_snd.add ((contDiff_norm_sq ℝ).contMDiff.comp contMDiff_fst)

theorem not_isPlot_translationEmb_norm :
    ¬ Diffeology.IsPlot (fun t : EuclideanSpace ℝ (Fin 1) => translationEmb ‖t‖) := by
  intro h
  have h' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => q.2 + ‖q.1‖) := h
  have h'' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) => 0 + ‖t‖) :=
    h'.comp (contMDiff_id.prodMk
      (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)))
  simp only [zero_add] at h''
  exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 1))
    ((contMDiff_iff_contDiff.1 h'').differentiable (by simp) 0)

theorem unit_mem_top : () ∈ (⊤ : Closeds Unit) := by
  show () ∈ ((⊤ : Closeds Unit) : Set Unit); rw [Closeds.coe_top]; trivial

theorem unit_not_mem_bot : () ∉ (⊥ : Closeds Unit) := by
  show () ∉ ((⊥ : Closeds Unit) : Set Unit); rw [Closeds.coe_bot]; exact id

theorem isOpen_singleton_bot_closeds_unit :
    IsOpen[Closeds.plotTopology Unit] {(⊥ : Closeds Unit)} := by
  refine (isOpen_plotTopology_iff (fun p : {p : ℝ → Closeds Unit // Closeds.IsPlot p} => p.1)
    _).2 fun ⟨p, hp⟩ => ?_
  have : p ⁻¹' {⊥} = (fun r : ℝ => (r, ())) ⁻¹' {q : ℝ × Unit | q.2 ∈ p q.1}ᶜ := by
    ext r
    show p r = ⊥ ↔ () ∉ p r
    refine ⟨fun h => by rw [h]; exact unit_not_mem_bot, fun h => SetLike.ext fun y => ?_⟩
    cases y
    exact ⟨fun h' => (h h').elim, fun h' => (unit_not_mem_bot h').elim⟩
  rw [this]
  exact hp.isOpen_compl.preimage (continuous_id.prodMk continuous_const)

theorem not_isOpen_singleton_top_closeds_unit :
    ¬ IsOpen[Closeds.plotTopology Unit] {(⊤ : Closeds Unit)} := by
  intro h
  let p : ℝ → Closeds Unit := fun r => if 0 ≤ r then ⊤ else ⊥
  have hmem : ∀ r, () ∈ p r ↔ 0 ≤ r := fun r => by
    by_cases hr : 0 ≤ r
    · simp only [p, if_pos hr, hr, iff_true]; exact unit_mem_top
    · simp only [p, if_neg hr, hr, iff_false]; exact unit_not_mem_bot
  have hp : Closeds.IsPlot p := by
    have : {q : ℝ × Unit | q.2 ∈ p q.1} = {q | 0 ≤ q.1} := by
      ext ⟨r, y⟩; cases y; exact hmem r
    rw [Closeds.IsPlot, this]
    exact isClosed_le continuous_const continuous_fst
  have h1 := (isOpen_plotTopology_iff
    (fun p : {p : ℝ → Closeds Unit // Closeds.IsPlot p} => p.1) _).1 h ⟨p, hp⟩
  have hpre : p ⁻¹' {⊤} = Ici 0 := by
    ext r
    simp only [mem_preimage, mem_singleton_iff, mem_Ici]
    refine ⟨fun h' => (hmem r).1 (h' ▸ unit_mem_top), fun h' => ?_⟩
    simp only [p, if_pos h']
  rw [hpre] at h1
  rcases isClopen_iff.1 ⟨isClosed_Ici, h1⟩ with h2 | h2
  · have : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
    rw [h2] at this
    exact this
  · have : (-1 : ℝ) ∈ Ici (0 : ℝ) := h2 ▸ mem_univ _
    norm_num at this

end TopologicalSpace.PlotTopologySanity

namespace DiffeologyPlotTopologySanity

lemma isPlot_ite {Y : Type*} [TopologicalSpace Y] {C D : Closeds Y} (hCD : C ≤ D) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS : IsClosed S) :
    Closeds.IsPlot (fun r => if r ∈ S then D else C) := by
  have hgraph : {q : ℝ × Y | q.2 ∈ (if q.1 ∈ S then D else C)} =
      S ×ˢ (D : Set Y) ∪ univ ×ˢ (C : Set Y) := by
    ext ⟨r, y⟩
    by_cases hr : r ∈ S
    · simpa [hr] using fun h => hCD h
    · simp [hr]
  rw [Closeds.IsPlot, hgraph]
  exact (hS.prod D.isClosed).union (isClosed_univ.prod C.isClosed)

lemma injective_of_deriv_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (hd : ∀ x, deriv f x ≠ 0) :
    Function.Injective f := by
  have key : ∀ a b : ℝ, a < b → f a ≠ f b := by
    intro a b hab heq
    have ne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
    obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn ne hf.continuousOn
    obtain ⟨C, hC, hCmax⟩ := isCompact_Icc.exists_isMaxOn ne hf.continuousOn
    have hmin : ∀ x ∈ Icc a b, f a ≤ f x := by
      intro x hx
      by_cases hca : c = a
      · exact hca ▸ hcmin hx
      by_cases hcb : c = b
      · exact heq ▸ hcb ▸ hcmin hx
      · exact absurd (hcmin.isLocalMin (Icc_mem_nhds (lt_of_le_of_ne hc.1 (Ne.symm hca))
          (lt_of_le_of_ne hc.2 hcb))).deriv_eq_zero (hd c)
    have hmax : ∀ x ∈ Icc a b, f x ≤ f a := by
      intro x hx
      by_cases hCa : C = a
      · exact hCa ▸ hCmax hx
      by_cases hCb : C = b
      · exact heq ▸ hCb ▸ hCmax hx
      · exact absurd (hCmax.isLocalMax (Icc_mem_nhds (lt_of_le_of_ne hC.1 (Ne.symm hCa))
          (lt_of_le_of_ne hC.2 hCb))).deriv_eq_zero (hd C)
    have ham : a < (a + b) / 2 := by linarith
    have hmb : (a + b) / 2 < b := by linarith
    have hloc : IsLocalMin f ((a + b) / 2) :=
      Filter.mem_of_superset (Icc_mem_nhds ham hmb) fun x hx =>
        (hmax _ ⟨ham.le, hmb.le⟩).trans (hmin x hx)
    exact hd _ hloc.deriv_eq_zero
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key a b h)
  · exact h
  · exact absurd hab.symm (key b a h)

lemma isOpenMap_of_continuous_injective {f : ℝ → ℝ} (hf : Continuous f)
    (hinj : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  rw [Real.ball_eq_Ioo] at hball
  have h1 : x - ε < x := by linarith
  have h2 : x < x + ε := by linarith
  rcases hf.strictMono_of_inj hinj with hmono | hanti
  · exact Filter.mem_of_superset (Ioo_mem_nhds (hmono h1) (hmono h2))
      ((intermediate_value_Ioo (h1.trans h2).le hf.continuousOn).trans (image_mono hball))
  · exact Filter.mem_of_superset (Ioo_mem_nhds (hanti h2) (hanti h1))
      ((intermediate_value_Ioo' (h1.trans h2).le hf.continuousOn).trans (image_mono hball))

theorem closeds_isPlot_ite_iff_isClosed {Y : Type*} [TopologicalSpace Y] {C D : Closeds Y}
    (hCD : C < D) (S : Set ℝ) [DecidablePred (· ∈ S)] :
    Closeds.IsPlot (fun r => if r ∈ S then D else C) ↔ IsClosed S := by
  refine ⟨fun h => ?_, isPlot_ite hCD.le⟩
  obtain ⟨y, hyD, hyC⟩ := SetLike.exists_of_lt hCD
  have hS : S = (fun r : ℝ => (r, y)) ⁻¹' {q : ℝ × Y | q.2 ∈ (if q.1 ∈ S then D else C)} := by
    ext r
    by_cases hr : r ∈ S <;> simp [hr, hyD, hyC]
  rw [hS]
  exact IsClosed.preimage (Continuous.prodMk_left y) h

theorem closeds_isPlot_ite_unit_iff_isClosed (S : Set ℝ) [DecidablePred (· ∈ S)] :
    Closeds.IsPlot (fun r => if r ∈ S then (⊤ : Closeds Unit) else ⊥) ↔ IsClosed S :=
  closeds_isPlot_ite_iff_isClosed
    (SetLike.lt_iff_le_and_exists.2 ⟨bot_le, (),
      TopologicalSpace.PlotTopologySanity.unit_mem_top,
      TopologicalSpace.PlotTopologySanity.unit_not_mem_bot⟩) S

theorem closeds_isPlot_of_upperHemicontinuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (p : ℝ → Closeds Y) (hp : UpperHemicontinuous (fun r => (p r : Set Y))) :
    Closeds.IsPlot p := by
  rw [Closeds.IsPlot, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨r₀, y₀⟩ hq
  have hdis : Disjoint (𝓝ˢ (p r₀ : Set Y)) (𝓝 y₀) :=
    RegularSpace.regular (p r₀).isClosed hq
  obtain ⟨W, hW, V, hV, hWV⟩ := Filter.disjoint_iff.1 hdis
  filter_upwards [prod_mem_nhds (hp r₀ W hW) hV] with q hq'
  exact fun hmem => Set.disjoint_left.1 hWV (subset_of_mem_nhdsSet hq'.1 hmem) hq'.2

theorem exists_openSmoothEmbedding_toFun_eq_iff (f : ℝ → ℝ) :
    (∃ e : OpenSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ, e.toFun = f) ↔
      ContDiff ℝ ∞ f ∧ ∀ x, deriv f x ≠ 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    have hf : ContDiff ℝ ∞ e.toFun := contMDiff_iff_contDiff.1 e.isLocalDiffeomorph.contMDiff
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨Φ, hxΦ, heq⟩ := e.isLocalDiffeomorph x
    have hfx : e.toFun x ∈ Φ.target := heq hxΦ ▸ Φ.map_source hxΦ
    have hg : DifferentiableAt ℝ Φ.invFun (e.toFun x) :=
      ((contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun).contDiffAt
        (Φ.open_target.mem_nhds hfx)).differentiableAt (by simp)
    have hcomp : Φ.invFun ∘ e.toFun =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => by
        rw [Function.comp_apply, heq hy]
        exact Φ.left_inv hy
    have h1 : HasDerivAt (Φ.invFun ∘ e.toFun) (deriv Φ.invFun (e.toFun x) * deriv e.toFun x) x :=
      hg.hasDerivAt.comp x (hf.differentiable (by simp) x).hasDerivAt
    have h2 : HasDerivAt (Φ.invFun ∘ e.toFun) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq hcomp
    have h3 := h1.unique h2
    rw [hx, mul_zero] at h3
    exact zero_ne_one h3
  · rintro ⟨hf, hd⟩
    have hinj := injective_of_deriv_ne_zero hf.continuous hd
    have hemb : IsOpenEmbedding f := .of_continuous_injective_isOpenMap hf.continuous hinj
      (isOpenMap_of_continuous_injective hf.continuous hinj)
    let φ := hemb.toOpenPartialHomeomorph f
    have hφ : ⇑φ = f := hemb.toOpenPartialHomeomorph_apply f
    have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := fun a ha =>
      (φ.contDiffAt_symm_deriv (hd (φ.symm a)) ha
        (hφ ▸ (hf.differentiable (by simp) _).hasDerivAt) (hφ ▸ hf.contDiffAt)).contDiffWithinAt
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
      { toPartialEquiv := φ.toPartialEquiv
        open_source := φ.open_source
        open_target := φ.open_target
        contMDiffOn_toFun := hf.contMDiff.contMDiffOn
        contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 hsymm }
    exact ⟨⟨f, hemb, fun x => ⟨Φ, by simp [Φ, φ], fun y _ => rfl⟩⟩, rfl⟩

end DiffeologyPlotTopologySanity
