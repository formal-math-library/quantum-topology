import Canon.Lemmas.ComplementaryLemmas.Scanning.Chart
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Scanning a smooth family of submanifolds gives a smooth family

A submanifold `W` of `ℝᵖ × ℝᵐ` and sides `εᵢ(x) ≥ 0` give for each `x` the part of `W` in the window
around `x`, stretched to `ℝᵖ × ℝᵐ`, and the empty submanifold when a side is zero. This file shows
that this submanifold varies smoothly with `x`, and with `W` and `ε`, as soon as all sides are
positive wherever something of `W` is seen.

## Main results

* `ComplementaryLemmas.Scanning.exists_scanningPlot`: scanning a smooth family gives a smooth family.
* `ComplementaryLemmas.Scanning.continuous_scanningStructured`: the scanning map is continuous.
-/

noncomputable section

namespace ComplementaryLemmas.Scanning

open Function Set Topology Manifold
open scoped ContDiff Manifold

variable {d p m : ℕ}

/-- The scanning charts with positive sides are smooth with smooth inverses. -/
theorem scanChart_mem_groupoid (z ε : Fin p → ℝ) (hε : ∀ i, 0 < ε i) :
    scanChartPartialHomeomorph (m := m) z ε hε ∈ contDiffGroupoid ∞ (𝓡 (p + m)) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨?_, ?_⟩ <;> simp only [contDiffPregroupoid, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, preimage_id_eq, inter_univ, Function.comp_id,
    Function.id_comp]
  · exact (contDiff_scanChart.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffOn
  · intro y hy
    have h : IsInWindow z ε y := fun i => by
      have h1 := abs_lt.2 (hy i)
      rwa [abs_div, abs_of_pos (hε i), div_lt_iff₀ (hε i)] at h1
    exact ((contDiffAt_scanInv (q := (z, ε, y)) h).comp y
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt).contDiffWithinAt

variable {X : Type*} [TopologicalSpace X] [MulAction (GL (Fin (p + m)) ℝ) X]
  [ContinuousSMul (GL (Fin (p + m)) ℝ) X] {ξ : EquivariantGrassmannMap d (p + m) X}

/-- For positive sides, scanning pulls back along the scanning chart. -/
theorem scanningStructured_of_pos
    (W : EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin) {ε : ScanningFunction p} {x : Fin p → ℝ}
    (h : ∀ i, 0 < ε.toFun i x) :
    scanningStructured W ε x = structuredPreimage (scanChartPartialHomeomorph x _ h) rfl
      (scanChart_mem_groupoid _ _ h) W :=
  dif_pos h

/-- The points seen by scanning. -/
theorem mem_scanningStructured
    (W : EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin) (ε : ScanningFunction p) (x : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin (p + m))) :
    y ∈ (scanningStructured W ε x).1.1 ↔
      (∀ i, 0 < ε.toFun i x) ∧ scanChart x (fun i => ε.toFun i x) y ∈ W.1.1 := by
  by_cases h : ∀ i, 0 < ε.toFun i x
  · rw [scanningStructured_of_pos W h]
    exact (and_iff_right h).symm
  · rw [scanningStructured, dif_neg h]
    exact iff_of_false (notMem_empty y) fun h' => h h'.1

/-- The structure of the scanned submanifold at a point. -/
theorem scanningStructured_apply
    (W : EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin) {ε : ScanningFunction p} {x : Fin p → ℝ}
    (h : ∀ i, 0 < ε.toFun i x) {y : EuclideanSpace ℝ (Fin (p + m))}
    (hy : y ∈ (scanningStructured W ε x).1.1)
    (hy' : scanChart x (fun i => ε.toFun i x) y ∈ W.1.1) :
    (scanningStructured W ε x).2.toContinuousMap ⟨y, hy⟩ =
      preimageAssociatedMap (scanChartPartialHomeomorph x _ h) rfl (scanChart_mem_groupoid _ _ h) y
        (W.2.toContinuousMap ⟨_, hy'⟩) := by
  have key : ∀ (S : EquivariantStructuredSubmanifolds (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) ξ finrank_euclideanSpace_fin)
      (e : scanningStructured W ε x = S),
      (scanningStructured W ε x).2.toContinuousMap ⟨y, hy⟩ =
        S.2.toContinuousMap ⟨y, e ▸ hy⟩ := by
    rintro _ rfl
    rfl
  exact key _ (scanningStructured_of_pos W h)

/-- The map of frames along a diffeomorphism, in the trivialisation of the frame bundle. -/
theorem preimageFrameMap_eq {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))
    (y : EuclideanSpace ℝ (Fin N)) (q : (euclideanFrameBundle N).E) :
    preimageFrameMap Φ hs hΦ (y, q) = (euclideanFrameChart N).symm
      (y, preimageFrameGL Φ hs hΦ y * (euclideanFrameChart N q).2) := by
  refine ((euclideanFrameChart N).symm_apply_apply
    ⟨y, q.2.trans (preimageFrameEquiv Φ hs hΦ y)⟩).symm.trans
      (congrArg (euclideanFrameChart N).symm (Prod.ext rfl ?_))
  change Bundle.FrameBundle.toGL N
      ((q.2.trans (preimageFrameEquiv Φ hs hΦ y)).trans (euclideanModelEquiv N)) =
    Bundle.FrameBundle.toGL N ((euclideanModelEquiv N).symm.trans
      ((preimageFrameEquiv Φ hs hΦ y).trans (euclideanModelEquiv N))) *
        Bundle.FrameBundle.toGL N (q.2.trans (euclideanModelEquiv N))
  rw [← map_mul, LinearEquiv.mul_eq_trans]
  congr 1
  refine LinearEquiv.ext fun v => ?_
  exact congrArg (fun x => euclideanModelEquiv N (preimageFrameEquiv Φ hs hΦ y x))
    ((euclideanModelEquiv N).symm_apply_apply _).symm

/-- The member of a structured family at a parameter. -/
def member (P : StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m))
    (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin)) (u : P.toEmbeddedPlot.Dom) :
    EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin :=
  ⟨P.toEmbeddedPlot.toFun u, P.toFun u⟩

/-- Scanning a smooth family of structured submanifolds with smoothly varying sides gives a smooth
family over the product of the parameters with `ℝᵖ`, if all sides are positive wherever something
of the submanifold is seen. -/
theorem exists_scanningPlot (P : StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin))
    (scan : P.toEmbeddedPlot.Dom → ScanningFunction p)
    (hs : ∀ i, ContMDiff ((𝓡 P.toEmbeddedPlot.dim).prod 𝓘(ℝ, Fin p → ℝ)) 𝓘(ℝ) ∞
      fun q : P.toEmbeddedPlot.Dom × (Fin p → ℝ) => (scan q.1).toFun i q.2)
    (hwin : ∀ u z y, scanChart z (fun i => (scan u).toFun i z) y ∈ (P.toEmbeddedPlot.toFun u).1 →
      ∀ i, 0 < (scan u).toFun i z) :
    ∃ (Q : StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m))
        (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin))
      (Ψ : P.toEmbeddedPlot.Dom × (Fin p → ℝ) ≃ₜ Q.toEmbeddedPlot.Dom),
        ∀ q, member Q (Ψ q) = scanningStructured (member P q.1) (scan q.1) q.2 := by
  obtain ⟨B, _, _, _, ⟨Ψ⟩⟩ := exists_diffeomorph_euclideanSpace
    ((𝓡 P.toEmbeddedPlot.dim).prod 𝓘(ℝ, Fin p → ℝ)) (n := P.toEmbeddedPlot.dim + p) (by
      rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Module.finrank_fin_fun])
    ∞ (P.toEmbeddedPlot.Dom × (Fin p → ℝ))
  let z : B → Fin p → ℝ := fun b => (Ψ.symm b).2
  let ε : B → Fin p → ℝ := fun b i => (scan (Ψ.symm b).1).toFun i (Ψ.symm b).2
  have hz : ContMDiff (𝓡 (P.toEmbeddedPlot.dim + p)) 𝓘(ℝ, Fin p → ℝ) ∞ z :=
    contMDiff_snd.comp Ψ.symm.contMDiff
  have hε : ContMDiff (𝓡 (P.toEmbeddedPlot.dim + p)) 𝓘(ℝ, Fin p → ℝ) ∞ ε :=
    contMDiff_pi_space.2 fun i => (hs i).comp Ψ.symm.contMDiff
  let V : B → EquivariantStructuredSubmanifolds (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m))) ξ
      finrank_euclideanSpace_fin :=
    fun b => scanningStructured (member P (Ψ.symm b).1) (scan (Ψ.symm b).1) (Ψ.symm b).2
  let W : Set (B × EuclideanSpace ℝ (Fin (p + m))) :=
    {q | q.2 ∈ (P.toEmbeddedPlot.toFun (Ψ.symm q.1).1).1}
  have hW : IsSubmanifoldFamily (𝓡 (p + m)) (P.toEmbeddedPlot.dim + p) d W :=
    isSubmanifoldFamily_prod (by rw [Module.finrank_fin_fun]) Ψ P.toEmbeddedPlot.isPlot
  let Φ := totalChart (m := m) hz.continuous hε.continuous
  let Z : Set (B × EuclideanSpace ℝ (Fin (p + m))) := {q | q.2 ∈ (V q.1).1.1}
  have hZΦ : Z = Φ.source ∩ Φ ⁻¹' W := Set.ext fun q => mem_scanningStructured _ _ _ _
  have hZ' : Z = (fun q : B × EuclideanSpace ℝ (Fin (p + m)) =>
      (q.1, scanChart (z q.1) (ε q.1) q.2)) ⁻¹' W := by
    ext q
    exact (mem_scanningStructured _ _ _ _).trans (and_iff_right_of_imp (hwin _ _ q.2))
  have hcl : IsClosed Z := hZ' ▸ hW.1.preimage (contMDiff_totalChart hz hε).continuous
  have hplot : IsSubmanifoldFamily (𝓡 (p + m)) (P.toEmbeddedPlot.dim + p) d Z := by
    rw [hZΦ] at hcl ⊢
    exact isSubmanifoldFamily_preimage hW Φ (contMDiff_totalChart hz hε).contMDiffOn
      (contMDiffOn_totalChart_symm hz hε) (fun _ _ => rfl) hcl
  have hcont : Continuous fun q : Z => (V q.1.1).2.toContinuousMap ⟨q.1.2, q.2⟩ := by
    obtain ⟨θ, hθ⟩ := P.family
    have hpos : ∀ q : Z, ∀ i, 0 < ε q.1.1 i := fun q =>
      ((mem_scanningStructured _ _ _ _).1 q.2).1
    have hmem : ∀ q : Z, scanChart (z q.1.1) (ε q.1.1) q.1.2 ∈
        (P.toEmbeddedPlot.toFun (Ψ.symm q.1.1).1).1 := fun q =>
      ((mem_scanningStructured _ _ _ _).1 q.2).2
    have : LocallyCompactSpace B :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (P.toEmbeddedPlot.dim + p))) B
    have : LocallyCompactSpace Z := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
    let G : Z × (euclideanFrameBundle (p + m)).Associated X →
        (euclideanFrameBundle (p + m)).Associated X := fun r =>
      preimageAssociatedMap (scanChartPartialHomeomorph (z r.1.1.1) (ε r.1.1.1) (hpos r.1)) rfl
        (scanChart_mem_groupoid _ _ (hpos r.1)) r.1.1.2 r.2
    have hG : Continuous G := by
      refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
      have hGL := (continuous_scanGL fun q => scanChart_mem_groupoid (m := m) _ _ q.2).comp
        ((((hz.continuous.comp continuous_fst).prodMk ((hε.continuous.comp continuous_fst).prodMk
          continuous_snd)).comp continuous_subtype_val).subtype_mk hpos)
      have hC := (euclideanFrameChart (p + m)).continuous
      have hC' := (euclideanFrameChart (p + m)).symm.continuous
      refine continuous_quot_mk.comp ((Continuous.congr (hC'.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((hGL.comp continuous_fst).mul (continuous_snd.comp (hC.comp continuous_snd.fst)))))
            fun r => ?_).prodMk continuous_snd.snd)
      exact (preimageFrameMap_eq _ rfl _ _ _).symm
    have hθ' : Continuous fun q : Z => θ.toContinuousMap
        ⟨((Ψ.symm q.1.1).1, scanChart (z q.1.1) (ε q.1.1) q.1.2), hmem q⟩ :=
      θ.toContinuousMap.continuous.comp
        (((continuous_fst.comp (Ψ.symm.continuous.comp continuous_fst)).prodMk
          (contMDiff_totalChart hz hε).continuous.snd).comp continuous_subtype_val |>.subtype_mk _)
    refine (hG.comp (continuous_id.prodMk hθ')).congr fun q => ?_
    refine (congrArg (fun a => G (q, a)) (hθ _)).trans ?_
    exact (scanningStructured_apply _ (hpos q) q.2 (hmem q)).symm
  exact ⟨⟨{ dim := _, Dom := B, toFun := fun b => (V b).1, isPlot := hplot }, fun b => (V b).2,
    ⟨⟨_, hcont⟩, fun q => (V q.1.1).2.lift ⟨q.1.2, q.2⟩⟩, fun _ => rfl⟩, Ψ.toHomeomorph, fun q =>
      show V (Ψ q) = _ by simp only [V, Ψ.symm_apply_apply]⟩

/-- The members of a structured family depend continuously on the parameter. -/
theorem continuous_member (P : StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m))
    (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin)) : Continuous (member P) :=
  continuous_iSup_rng (i := P) continuous_coinduced_rng

/-- The scanned submanifold depends continuously on the parameter of a smooth family and on the
centre of the window together. -/
theorem continuous_scanningStructured_member (P : StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) finrank_euclideanSpace_fin))
    (scan : P.toEmbeddedPlot.Dom → ScanningFunction p)
    (hs : ∀ i, ContMDiff ((𝓡 P.toEmbeddedPlot.dim).prod 𝓘(ℝ, Fin p → ℝ)) 𝓘(ℝ) ∞
      fun q : P.toEmbeddedPlot.Dom × (Fin p → ℝ) => (scan q.1).toFun i q.2)
    (hwin : ∀ u z y, scanChart z (fun i => (scan u).toFun i z) y ∈ (P.toEmbeddedPlot.toFun u).1 →
      ∀ i, 0 < (scan u).toFun i z) :
    Continuous fun q : P.toEmbeddedPlot.Dom × (Fin p → ℝ) =>
      scanningStructured (member P q.1) (scan q.1) q.2 := by
  obtain ⟨Q, Ψ, h⟩ := exists_scanningPlot P scan hs hwin
  exact ((continuous_member Q).comp Ψ.continuous).congr h

/-- A single submanifold is a smooth family over a point. -/
theorem isSubmanifoldFamily_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : embeddedSubmanifolds 𝓘(ℝ, E) E d) :
    IsSubmanifoldFamily 𝓘(ℝ, E) 0 d {q : EuclideanSpace ℝ (Fin 0) × E | q.2 ∈ W.1} := by
  obtain ⟨W, hcl, -, cs, hm, hemb⟩ := W
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨S, _, _, _, ⟨χ⟩⟩ := exists_diffeomorph_euclideanSpace (𝓡 d) (n := 0 + d)
    (by rw [finrank_euclideanSpace_fin, zero_add]) ∞ W
  let f : S → EuclideanSpace ℝ (Fin 0) × E := fun s => (0, (χ.symm s).1)
  have hv : ContMDiff (𝓡 (0 + d)) 𝓘(ℝ, E) ∞ fun s => (χ.symm s).1 :=
    hemb.contMDiff.comp χ.symm.contMDiff
  have hf : ContMDiff (𝓡 (0 + d)) ((𝓡 0).prod 𝓘(ℝ, E)) ∞ f := contMDiff_const.prodMk hv
  have hrange : range f = {q : EuclideanSpace ℝ (Fin 0) × E | q.2 ∈ W} := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩
      exact (χ.symm s).2
    · exact fun h => ⟨χ ⟨q.2, h⟩, Prod.ext (Subsingleton.elim _ _) (by simp [f])⟩
  rw [← hrange]
  refine isSubmanifoldFamily_range ?_ (hrange ▸ hcl.preimage continuous_snd) hf (fun s => ?_)
    fun s v => ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  · exact IsEmbedding.of_comp hf.continuous continuous_snd
      (IsEmbedding.subtypeVal.comp χ.symm.toHomeomorph.isEmbedding)
  · refine injective_mfderiv_of_comp (g := Prod.snd) (h := Subtype.val ∘ χ.symm)
      (contMDiff_snd.mdifferentiableAt (n := ∞) hn) (hf.mdifferentiableAt hn) rfl ?_
    rw [mfderiv_comp s (hemb.contMDiff.mdifferentiableAt hn)
      (χ.symm.contMDiff.mdifferentiableAt hn)]
    exact (hemb.isImmersion.injective_mfderiv hn _).comp
      (χ.symm.mfderivToContinuousLinearEquiv hn s).injective

/-- A single structured submanifold, as a smooth family over a point. -/
def constantPlot (W : EquivariantStructuredSubmanifolds (𝓡 (p + m))
    (M := EuclideanSpace ℝ (Fin (p + m))) ξ finrank_euclideanSpace_fin) :
    StructuredPlot (𝓡 (p + m)) (ξ.induced (𝓡 (p + m)) (M := EuclideanSpace ℝ (Fin (p + m)))
      finrank_euclideanSpace_fin) where
  toEmbeddedPlot :=
    { dim := 0
      Dom := EuclideanSpace ℝ (Fin 0)
      toFun := fun _ => W.1
      isPlot := isSubmanifoldFamily_const W.1 }
  toFun _ := W.2
  family := ⟨⟨⟨fun q => W.2.toContinuousMap ⟨q.1.2, q.2⟩, W.2.toContinuousMap.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩, fun q => W.2.lift ⟨q.1.2, q.2⟩⟩,
      fun _ => rfl⟩

/-- Scanning a fixed submanifold with fixed sides is continuous in the centre of the window. -/
theorem continuous_scanningStructured (W : EquivariantStructuredSubmanifolds (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) ξ finrank_euclideanSpace_fin) (ε : ScanningFunction p)
    (hwin : ∀ z y, scanChart z (fun i => ε.toFun i z) y ∈ W.1.1 → ∀ i, 0 < ε.toFun i z) :
    Continuous (scanningStructured W ε) := by
  have h := continuous_scanningStructured_member (constantPlot W) (fun _ => ε)
    (fun i => (ε.contDiff i).contMDiff.comp contMDiff_snd) fun _ => hwin
  exact h.comp (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0))).prodMk continuous_id)

/-- A function on the product of a space with the plot topology and a locally compact space is
continuous if it is so along plots that reach every point. -/
theorem continuous_of_plots {S ι Y Z : Type*} {J : ι → Type*} [∀ i, TopologicalSpace (J i)]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [TopologicalSpace Z] (P : ∀ i, J i → S)
    (hP : ∀ s, ∃ i u, P i u = s) {f : S × Y → Z}
    (hf : ∀ i, Continuous fun q : J i × Y => f (P i q.1, q.2)) :
    (let _ := TopologicalSpace.plotTopology P; Continuous f) := by
  intro _
  have hs : ∀ s, Continuous fun y => f (s, y) := fun s => by
    obtain ⟨i, u, rfl⟩ := hP s
    exact (hf i).comp (continuous_const.prodMk continuous_id)
  let F : S → C(Y, Z) := fun s => ⟨fun y => f (s, y), hs s⟩
  have hF : Continuous F := continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    (ContinuousMap.curry ⟨_, hf i⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

/-- The scanning map is continuous in the submanifold, its scanning function and the centre of the
window together, if all sides are positive wherever something of the submanifold is seen. -/
theorem continuous_scanningMap
    (hwin : ∀ (q : AugmentedSubmanifolds p m ξ) (z : Fin p → ℝ) (y),
      scanChart z (fun i => q.1.2.toFun i z) y ∈ q.1.1.1.1.1 → ∀ i, 0 < q.1.2.toFun i z) :
    Continuous fun r : AugmentedSubmanifolds p m ξ × (Fin p → ℝ) => r.1.scanningMap r.2 := by
  refine continuous_of_plots (fun P : AugmentedSubmanifolds.Plot ξ => fun u =>
    (⟨(⟨⟨P.toCubePlot.toStructuredPlot.toEmbeddedPlot.toFun u,
      P.toCubePlot.toStructuredPlot.toFun u⟩, P.toCubePlot.mem_box u⟩, P.scan u),
      P.compatible u⟩ : AugmentedSubmanifolds p m ξ)) (fun q => ?_) fun P => ?_
  · exact ⟨{ toCubePlot := ⟨constantPlot q.1.1.1, fun _ => q.1.1.2⟩
             scan := fun _ => q.1.2
             smooth := fun i => (q.1.2.contDiff i).contMDiff.comp contMDiff_snd
             compatible := fun _ => q.2 }, (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩
  · exact continuous_scanningStructured_member P.toCubePlot.toStructuredPlot P.scan P.smooth
      fun u => hwin ⟨(⟨⟨P.toCubePlot.toStructuredPlot.toEmbeddedPlot.toFun u,
        P.toCubePlot.toStructuredPlot.toFun u⟩, P.toCubePlot.mem_box u⟩, P.scan u), P.compatible u⟩

/-- Scanning functions vanish outside the open cube. -/
theorem toFun_eq_zero_of_notMem (ε : ScanningFunction p) (i : Fin p) {x : Fin p → ℝ}
    (hx : x ∉ univ.pi fun _ => Ioo (0 : ℝ) 1) : ε.toFun i x = 0 := by
  have hcl : IsClosed {x | ε.toFun i x = 0} :=
    isClosed_eq (ε.contDiff i).continuous continuous_const
  have hsub : (Icc (0 : Fin p → ℝ) 1)ᶜ ⊆ {x | ε.toFun i x = 0} := fun x hx =>
    ε.eq_zero_of_notMem i x hx
  refine hcl.closure_subset_iff.2 hsub ?_
  rw [closure_compl, mem_compl_iff, ← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [interior_Icc]
  exact hx

/-- Scanning sees nothing from a point where a side is zero. -/
theorem scanningStructured_eq_empty (W : EquivariantStructuredSubmanifolds (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) ξ finrank_euclideanSpace_fin) {ε : ScanningFunction p}
    {x : Fin p → ℝ} {i : Fin p} (hi : ε.toFun i x = 0) :
    scanningStructured W ε x = ξ.emptyStructured :=
  dif_neg fun h => (h i).ne' hi

open scoped unitInterval

/-- The scanning map on the cube, jointly continuous. -/
theorem continuous_scanningMap_cube
    (hwin : ∀ (q : AugmentedSubmanifolds p m ξ) (z : Fin p → ℝ) (y),
      scanChart z (fun i => q.1.2.toFun i z) y ∈ q.1.1.1.1.1 → ∀ i, 0 < q.1.2.toFun i z) :
    Continuous fun r : AugmentedSubmanifolds p m ξ × (Fin p → I) =>
      r.1.scanningMap fun i => (r.2 i : ℝ) :=
  (continuous_scanningMap hwin).comp (continuous_fst.prodMk (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))

/-- Scanning sees nothing from the boundary of the cube. -/
theorem scanningMap_boundary (q : AugmentedSubmanifolds p m ξ) {y : Fin p → I}
    (hy : y ∈ Cube.boundary (Fin p)) : q.scanningMap (fun i => (y i : ℝ)) = ξ.emptyStructured := by
  obtain ⟨j, hj⟩ := hy
  refine scanningStructured_eq_empty _ (i := j) (toFun_eq_zero_of_notMem _ j fun h => ?_)
  have h' := h j (mem_univ j)
  rcases hj with hj | hj <;> simp [hj] at h'

/-- The scanning map as a continuous map to the `p`-fold loops in the space of submanifolds, based
at the empty one. -/
def scanningLoop
    (hwin : ∀ (q : AugmentedSubmanifolds p m ξ) (z : Fin p → ℝ) (y),
      scanChart z (fun i => q.1.2.toFun i z) y ∈ q.1.1.1.1.1 → ∀ i, 0 < q.1.2.toFun i z) :
    C(AugmentedSubmanifolds p m ξ, GenLoop (Fin p) (EquivariantStructuredSubmanifolds (𝓡 (p + m))
      (M := EuclideanSpace ℝ (Fin (p + m))) ξ finrank_euclideanSpace_fin) ξ.emptyStructured) where
  toFun q := ⟨ContinuousMap.curry ⟨_, continuous_scanningMap_cube hwin⟩ q,
    fun _ hy => scanningMap_boundary q hy⟩
  continuous_toFun := (ContinuousMap.curry
    ⟨_, continuous_scanningMap_cube hwin⟩).continuous.subtype_mk _

end ComplementaryLemmas.Scanning
