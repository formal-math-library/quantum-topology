/-
The smoothing of differentiable free faces as the last map of smoothing tracks.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndSmoothing
import Canon.Lemmas.Bordism.Boundary

/-!
# Smoothing tracks from the isotopy of the ends

The isotopy that makes differentiable free faces smooth keeps each end, and on an end it follows
near each marked point the line from the given germ to the smooth one.  Run in the middle third
of the time it is there a smoothing track, and its end is the last map of these tracks.

## Main results

* `DefectTQFT.IsEndIsotopy.exists_family`: the isotopy on one end.
* `DefectTQFT.TetraSystem.exists_smoothing_tracks`: differentiable free faces become smooth by a
  homeomorphism that is the last map of smoothing tracks on the ends.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open BordismB DGGPR

noncomputable section

universe u

namespace DefectTQFT

theorem isLocalDiffeomorphAt_of_le {E H M E' H' M' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} (h : IsLocalDiffeomorphAt J J' ∞ f x) : IsLocalDiffeomorphAt J J' 1 f x := by
  obtain ⟨Φ, hx, he⟩ := h
  exact ⟨{ Φ with
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }, hx, he⟩

/-- **The isotopy on one end.**  An isotopy that keeps the boundary keeps each end. -/
theorem IsEndIsotopy.exists_family {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
    {G : I × V.carrier ≃ₜ I × V.carrier} (hG : IsEndIsotopy V G) {A A' : ClosedOrientedManifold 2}
    (E : C(A.carrier, V.carrier)) (E' : C(A'.carrier, V.carrier)) (hE : Injective E)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = range E ∪ range E')
    (hd : Disjoint (range E) (range E')) :
    ∃ q : I → A.carrier → A.carrier, (Continuous fun z : I × A.carrier => q z.1 z.2) ∧
      (∀ τ, Bijective (q τ)) ∧ (∀ y, q 0 y = y) ∧ ∀ τ y, G (τ, E y) = (τ, E (q τ y)) := by
  have hEc : IsClosedEmbedding E := E.continuous.isClosedEmbedding hE
  have stay : ∀ {F F' : ClosedOrientedManifold 2} (e : C(F.carrier, V.carrier))
      (e' : C(F'.carrier, V.carrier)), (𝓡∂ (2 + 1)).boundary V.carrier = range e ∪ range e' →
      Disjoint (range e) (range e') → ∀ τ y, (G (τ, e y)).2 ∈ range e := by
    intro F F' e e' hB hd τ y
    have hc : IsPreconnected ((fun ς : I => (G (ς, e y)).2) '' univ) :=
      isPreconnected_univ.image _ (continuous_snd.comp (G.continuous.comp
        (Continuous.prodMk_left _))).continuousOn
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc (range e) (range e')
      (isCompact_range e.continuous).isClosed (isCompact_range e'.continuous).isClosed
      (by
        rintro _ ⟨ς, -, rfl⟩
        exact hB ▸ (hG.mem_boundary_iff (ς, e y)).2 (hB ▸ Or.inl ⟨y, rfl⟩))
      (by rw [hd.inter_eq, inter_empty]) with h | h
    · exact h ⟨τ, trivial, rfl⟩
    · exact absurd (h ⟨0, trivial, congrArg Prod.snd (hG.apply_zero _)⟩)
        (disjoint_left.1 hd ⟨y, rfl⟩)
  choose q hq using fun τ => stay E E' hB hd τ
  have hGq : ∀ τ y, G (τ, E y) = (τ, E (q τ y)) := fun τ y =>
    Prod.ext (hG.fst_apply _) (hq τ y).symm
  refine ⟨q, ?_, fun τ => ⟨fun y z h => ?_, fun y => ?_⟩, fun y => ?_, hGq⟩
  · rw [hEc.isInducing.continuous_iff]
    exact (continuous_snd.comp (G.continuous.comp
      (continuous_fst.prodMk (E.continuous.comp continuous_snd)))).congr
        fun z => congrArg Prod.snd (hGq z.1 z.2)
  · refine hE (congrArg Prod.snd (G.injective (a₁ := (τ, E y)) (a₂ := (τ, E z)) ?_))
    rw [hGq, hGq, h]
  · set x := (G.symm (τ, E y)).2 with hx
    have hGx : G (τ, x) = (τ, E y) := by
      have h1 : (G.symm (τ, E y)).1 = τ := by
        rw [← hG.fst_apply (G.symm (τ, E y)), G.apply_symm_apply]
      rw [show (τ, x) = G.symm (τ, E y) from Prod.ext h1.symm rfl, G.apply_symm_apply]
    have hxB : x ∈ range E ∪ range E' := hB ▸ (hG.mem_boundary_iff (τ, x)).1
      (by rw [hGx]; exact hB ▸ Or.inl ⟨y, rfl⟩)
    rcases hxB with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨z, hE (congrArg Prod.snd ((hGq τ z).symm.trans (by rw [hz, hGx])))⟩
    · refine absurd (stay E' E (hB.trans (union_comm _ _)) hd.symm τ z) ?_
      rw [hz, hGx]
      exact disjoint_left.1 hd ⟨y, rfl⟩
  · exact hE (congrArg Prod.snd ((hGq 0 y).symm.trans (hG.apply_zero _)))

variable {C : Type u} {S S' : DecoratedSurface C}

/-- Along lines between tangent germs a family of maps is once differentiable with such inverses,
jointly in the time, and keeps all tangent vectors at the point. -/
theorem isLocalDiffeomorphAt_shear_of_germ {F : ClosedOrientedManifold 2}
    {Q : ℝ → F.carrier → F.carrier} {g : ℝ × ℝ → F.carrier} {φ : ℝ × ℝ → ℝ × ℝ} {s : ℝ → ℝ}
    (hs : ContDiff ℝ 1 s) (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) (h0 : φ 0 = 0)
    (hφ : ContDiffAt ℝ 1 φ 0) (hd : HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0)
    (hev : ∀ᶠ z in 𝓝 0, ∀ t, Q t (g (φ z)) = g (φ z + s t • (z - φ z))) (t : ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
        (fun z : ℝ × F.carrier => (z.1, Q z.1 z.2)) (t, g 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) (Q t) (g 0) v : EuclideanSpace ℝ (Fin 2)) = v := by
  have hg1 := isLocalDiffeomorphAt_of_le hg
  have hφd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 φ 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
      BoundarylessManifold.isInteriorPoint
      ((hφ.eventually (by simp)).mono fun z hz => hz.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact bijective_id
  have hgφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 (g ∘ φ) 0 :=
    IsLocalDiffeomorphAt.comp _ _ hφd (h0.symm ▸ hg1)
  have hpair : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod (𝓡 2)) 1
      (Prod.map id (g ∘ φ)) (t, (0 : ℝ × ℝ)) :=
    ((Diffeomorph.refl 𝓘(ℝ) ℝ 1).isLocalDiffeomorph t).prodMap hgφ
  -- the line between the germs
  have hline : HasFDerivAt (fun z : ℝ × ℝ × ℝ => φ z.2 + s z.1 • (z.2 - φ z.2))
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (t, 0) := by
    have h₁ : HasFDerivAt (fun z : ℝ × ℝ × ℝ => φ z.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        (t, 0) :=
      HasFDerivAt.comp (g := φ) (f := fun z : ℝ × ℝ × ℝ => z.2) (t, (0 : ℝ × ℝ)) hd
        hasFDerivAt_snd
    have h₂ := ((hs.differentiable one_ne_zero t).hasFDerivAt.comp (t, (0 : ℝ × ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ × ℝ))))).smul (hasFDerivAt_snd.sub h₁)
    have h₃ := h₁.add h₂
    refine HasFDerivAt.congr_fderiv h₃ ?_
    ext <;> simp [h0]
  let K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, φ z.2 + s z.1 • (z.2 - φ z.2))
  have hKd : HasFDerivAt K (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (t, 0) := by
    refine (hasFDerivAt_fst.prodMk hline).congr_fderiv ?_
    ext <;> simp
  have hK : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1 K
      (t, (0 : ℝ × ℝ)) := by
    have hK' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 K (t, (0 : ℝ × ℝ)) := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
        BoundarylessManifold.isInteriorPoint ?_ ?_
      · have : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (t, 0), ContDiffAt ℝ 1 φ z.2 :=
          continuousAt_snd.eventually (hφ.eventually (by simp))
        filter_upwards [this] with z hz
        have h₁ : ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => φ w.2) z := hz.comp z contDiffAt_snd
        exact (contDiffAt_fst.prodMk (h₁.add
          (((hs.contDiffAt).comp z contDiffAt_fst).smul (contDiffAt_snd.sub h₁)))).contMDiffAt
      · rw [mfderiv_eq_fderiv, hKd.fderiv]
        exact bijective_id
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ)] at hK'
    exact hK'
  have hK0 : K (t, 0) = (t, 0) := by simp [K, h0]
  have hgK : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod (𝓡 2)) 1
      (Prod.map id g ∘ K) (t, (0 : ℝ × ℝ)) :=
    IsLocalDiffeomorphAt.comp _ _ hK
      (hK0.symm ▸ ((Diffeomorph.refl 𝓘(ℝ) ℝ 1).isLocalDiffeomorph t).prodMap hg1)
  have hshear := hpair.of_comp_right (h := fun z : ℝ × F.carrier => (z.1, Q z.1 z.2))
    (hgK.congr_of_eventuallyEq (by
      filter_upwards [continuousAt_snd.eventually hev] with z hz
      exact Prod.ext rfl (hz z.1)))
  rw [Prod.map_apply, id, comp_apply, h0] at hshear
  refine ⟨hshear, fun v => ?_⟩
  have hQ : MDifferentiableAt (𝓡 2) (𝓡 2) (Q t) (g 0) :=
    (mdifferentiableAt_snd.comp (g 0) ((hshear.mdifferentiableAt (by simp)).comp (g 0)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) :)
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0
  have hL : Surjective L := (hg.mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨u, rfl⟩ := hL v
  have hl : HasFDerivAt (fun z : ℝ × ℝ => φ z + s t • (z - φ z))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    have h₃ := hd.add (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)).sub hd).const_smul (s t))
    refine HasFDerivAt.congr_fderiv h₃ ?_
    ext <;> simp
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (φ 0) :=
    h0.symm ▸ hg.mdifferentiableAt (by simp)
  have e₁ := mfderiv_comp_apply (0 : ℝ × ℝ) (g := g) hgd
    hd.differentiableAt.mdifferentiableAt u
  rw [mfderiv_eq_fderiv, hd.fderiv, h0] at e₁
  have e₂ := mfderiv_comp_apply (0 : ℝ × ℝ) (g := Q t) (f := g ∘ φ)
    (by rw [comp_apply, h0]; exact hQ) (hgd.comp _ hd.differentiableAt.mdifferentiableAt) u
  have e₃ : (Q t ∘ (g ∘ φ)) =ᶠ[𝓝 (0 : ℝ × ℝ)] g ∘ fun z => φ z + s t • (z - φ z) :=
    hev.mono fun z hz => hz t
  have e₄ := mfderiv_comp_apply (0 : ℝ × ℝ) (g := g) (f := fun z => φ z + s t • (z - φ z))
    (by rw [h0, sub_self, smul_zero, add_zero]; exact hg.mdifferentiableAt (by simp))
    hl.differentiableAt.mdifferentiableAt u
  rw [mfderiv_eq_fderiv, hl.fderiv] at e₄
  have e₅ : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Q t ∘ (g ∘ φ)) 0 u : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (g ∘ fun z => φ z + s t • (z - φ z)) 0 u :=
    DFunLike.congr_fun e₃.mfderiv_eq u
  have at₁ : ∀ x, x = g 0 → (mfderiv (𝓡 2) (𝓡 2) (Q t) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡 2) (Q t) (g 0) := by rintro x rfl; rfl
  have at₂ : ∀ x : ℝ × ℝ, x = 0 →
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g x : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L := by
    rintro x rfl; rfl
  refine Eq.trans ?_ ((e₂.symm.trans (e₅.trans e₄)).trans
    (DFunLike.congr_fun (at₂ _ (by simp [h0])) u))
  exact (congrArg₂ (fun (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) w => A w)
    (at₁ _ (congrArg g h0)) e₁).symm

/-- A germ followed by the isotopy on an end gives the conditions of a track at its point. -/
theorem isSmoothingTrack_of_family {Q : I → S.surface.carrier → S.surface.carrier}
    (hc : Continuous fun z : I × S.surface.carrier => Q z.1 z.2) (hb : ∀ τ, Bijective (Q τ))
    (h0 : ∀ y, Q 0 y = y)
    (hgerm : ∀ p ∈ S.marks, ∃ (g : ℝ × ℝ → S.surface.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧ φ 0 = 0 ∧ g 0 = p.pt ∧
      ContDiffAt ℝ 1 φ 0 ∧ HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ τ : I, Q τ (g (φ z)) = g (φ z + (τ : ℝ) • (z - φ z))) :
    ∃ q, IsSmoothingTrack S q ∧ q 1 = Q 1 := by
  let ς : ℝ → I := fun t =>
    ⟨Real.smoothTransition (3 * t - 1), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩
  have hς : Continuous ς :=
    (Real.smoothTransition.continuous.comp (by fun_prop : Continuous fun t : ℝ => 3 * t - 1)
      ).subtype_mk _
  have hς0 : ∀ t, t ≤ 1 / 3 → ς t = 0 := fun t ht =>
    Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hς1 : ∀ t, 2 / 3 ≤ t → ς t = 1 := fun t ht =>
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  have key : ∀ p ∈ S.marks, ∀ t,
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
          (fun z : ℝ × S.surface.carrier => (z.1, Q (ς z.1) z.2)) (t, p.pt) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2),
          (mfderiv (𝓡 2) (𝓡 2) (Q (ς t)) p.pt v : EuclideanSpace ℝ (Fin 2)) = v := by
    intro p hp t
    obtain ⟨g, φ, hg, hφ0, hgp, hφ1, hφ, he⟩ := hgerm p hp
    rw [← hgp]
    exact isLocalDiffeomorphAt_shear_of_germ (Q := fun t => Q (ς t)) (s := fun t => (ς t : ℝ))
      (Real.smoothTransition.contDiff.comp (by fun_prop)) hg hφ0 hφ1 hφ
      (he.mono fun z hz t => hz (ς t)) t
  refine ⟨fun t => Q (ς t), ⟨hc.comp ((hς.comp continuous_fst).prodMk continuous_snd),
    fun t => hb _, fun t ht y => ?_, fun t ht => ?_, fun p hp t => ?_,
    fun p hp t => (key p hp t).2, fun p hp t => (key p hp t).1⟩,
    congrArg Q (hς1 1 (by norm_num))⟩
  · show Q (ς t) y = y
    rw [hς0 t ht, h0]
  · show Q (ς t) = Q (ς 1)
    rw [hς1 t ht, hς1 1 (by norm_num)]
  · obtain ⟨g, φ, -, hφ0, hgp, -, -, he⟩ := hgerm p hp
    have := he.self_of_nhds (ς t)
    simpa [hφ0, hgp] using this

namespace TetraSystem

variable {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **Differentiable free faces made smooth by smoothing tracks.**  When every marked point is at
a free face, a homeomorphism that is on the ends the last map of smoothing tracks makes the free
faces smooth, keeps the framed ends of the free legs and keeps every oriented system oriented. -/
theorem exists_smoothing_tracks (hT : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g₀ : ℝ × ℝ → S.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g₀ z))
    (hbottom : ∀ p ∈ S.marks, ∃ a, T.mate a = none ∧ T.legPoint a 1 = V.inEnd p.pt)
    (htop : ∀ p ∈ S'.marks, ∃ a, T.mate a = none ∧ T.legPoint a 1 = V.outEnd p.pt) :
    ∃ (e : V.carrier ≃ₜ V.carrier)
      (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
      (q : ℝ → S.surface.carrier → S.surface.carrier)
      (q' : ℝ → S'.surface.carrier → S'.surface.carrier),
      IsSmoothingTrack S q ∧ IsSmoothingTrack S' q' ∧
      (∀ y, e (V.inEnd y) = V.inEnd (q 1 y)) ∧ (∀ y, e (V.outEnd y) = V.outEnd (q' 1 y)) ∧
      (∀ T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier),
        T'.IsOriented V.orientation → (T'.map e hB).IsOriented V.orientation) ∧
      (∀ a, T.mate a = none → (T.map e hB).legFrame a 1 = T.legFrame a 1) ∧
      ∀ a, T.mate a = none →
        (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
        ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0, (T.map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z) := by
  obtain ⟨G, e, hB, hG, h1, -, hleg, hgerm, hsm⟩ := exists_smooth_free_faces hT hfree
  obtain ⟨h, h1', -, K, hK⟩ := hG.exists_end
  obtain rfl : e = h := Homeomorph.ext fun x => congrArg Prod.snd ((h1 x).symm.trans (h1' x))
  have hi : Injective V.inEnd := fun x y h => congrArg Prod.snd (V.injective_inCollar h)
  have ho : Injective V.outEnd := fun x y h => congrArg Prod.snd (V.injective_outCollar h)
  have hd : Disjoint (range V.inEnd) (range V.outEnd) :=
    V.disjoint_range.mono (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩)
  have hBd : (𝓡∂ (2 + 1)).boundary V.carrier = range V.inEnd ∪ range V.outEnd := by
    rw [V.boundary_eq]
    refine congrArg₂ (· ∪ ·) ?_ ?_ <;>
    · ext x
      constructor
      · rintro ⟨⟨u, y⟩, hu, rfl⟩
        obtain rfl : u = Manifold.halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨Qi, hci, hbi, h0i, hQi⟩ := hG.exists_family V.inEnd V.outEnd hi hBd hd
  obtain ⟨Qo, hco, hbo, h0o, hQo⟩ :=
    hG.exists_family V.outEnd V.inEnd ho (hBd.trans (union_comm _ _)) hd.symm
  have hleg1 : ∀ a, T.legPoint a 1 = T.chart a.1 (inward a.2 0 0 0) := fun a => by
    rw [legPoint, inward_zero_zero, sub_zero, one_smul]
  obtain ⟨q, hq, hq1⟩ := isSmoothingTrack_of_family hci hbi h0i fun p hp => by
    obtain ⟨a, ha, hpa⟩ := hbottom p hp
    rw [hleg1] at hpa
    rcases hgerm a ha with ⟨g, φ, hg, h0, ⟨hφ1, hφ⟩, he⟩ | ⟨g, φ, -, -, -, he⟩
    · refine ⟨g, φ, hg, h0, hi ?_, hφ1, hφ.hasFDerivAt, ?_⟩
      · have := he.self_of_nhds.1
        simp only [Prod.fst_zero, Prod.snd_zero, h0] at this
        exact this.symm.trans hpa
      · filter_upwards [he] with z hz τ
        have h₂ := hz.2 τ
        rw [hz.1, hQi] at h₂
        exact hi (congrArg Prod.snd h₂)
    · exact absurd ((he.self_of_nhds.1.symm.trans (by simpa using hpa)) :
        V.outEnd (g (φ 0)) = V.inEnd p.pt) fun h => disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, h⟩
  obtain ⟨q', hq', hq1'⟩ := isSmoothingTrack_of_family hco hbo h0o fun p hp => by
    obtain ⟨a, ha, hpa⟩ := htop p hp
    rw [hleg1] at hpa
    rcases hgerm a ha with ⟨g, φ, -, -, -, he⟩ | ⟨g, φ, hg, h0, ⟨hφ1, hφ⟩, he⟩
    · exact absurd ((he.self_of_nhds.1.symm.trans (by simpa using hpa)) :
        V.inEnd (g (φ 0)) = V.outEnd p.pt) fun h => disjoint_left.1 hd ⟨_, h⟩ ⟨_, rfl⟩
    · refine ⟨g, φ, hg, h0, ho ?_, hφ1, hφ.hasFDerivAt, ?_⟩
      · have := he.self_of_nhds.1
        simp only [Prod.fst_zero, Prod.snd_zero, h0] at this
        exact this.symm.trans hpa
      · filter_upwards [he] with z hz τ
        have h₂ := hz.2 τ
        rw [hz.1, hQo] at h₂
        exact ho (congrArg Prod.snd h₂)
  exact ⟨e, hB, q, q', hq, hq',
    fun y => by rw [hq1]; exact congrArg Prod.snd ((h1 _).symm.trans (hQi 1 y)),
    fun y => by rw [hq1']; exact congrArg Prod.snd ((h1 _).symm.trans (hQo 1 y)),
    fun T' hT' => hT'.map_of_homotopy _ hB K hK, hleg, hsm⟩

end TetraSystem

end DefectTQFT

end
