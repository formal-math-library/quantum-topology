/-
A curve of a surface lies on a closed surface which it does not separate.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Checks.TwistOrder.Collar
import Canon.Lemmas.Checks.TwistOrder.Region
import Canon.Lemmas.Checks.TwistOrder.Sides
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Skein.Algebra
import Canon.Surface.ClosedOriented

/-!
# Closing up a surface round a curve

Let `C` be a curve in a compact connected part `K` of an oriented surface `F`, and let `K` leave out
a point near `C` on each side.  A region round `K` without these two points has a double.  Its
component through `K` is a closed surface `D` which `C` does not separate, and the thickened surface
`D × ℝ` embeds in `F × ℝ` by a map which keeps the points over `K` above each other.

## Main results

* `Checks.TwistOrder.exists_closedOriented_bicollar`: the closed surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Checks.TwistOrder

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SigmaCompactSpace F]

/-- **A closed surface through a curve.** -/
theorem exists_closedOriented_bicollar (o : Manifold.Orientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : Continuous e) (heo : IsOpenMap e) {C K : Set F} (hC : IsClosed C) (hC0 : C.Nonempty)
    (hCe : ∀ q, e q ∈ C ↔ q.2 = 0) (hCs : C ⊆ range e) (hK : IsCompact K) (hKc : IsPreconnected K)
    (heK : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → e q ∈ K) {q₁ q₂ : ℝ × ℝ} (h₁ : 0 < q₁.2)
    (h₂ : q₂.2 < 0) (hK₁ : e q₁ ∉ K) (hK₂ : e q₂ ∉ K) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) D)
      (_ : IsManifold (𝓡 2) ∞ D) (_ : T2Space D) (g : ℕ) (Sg : Surface.ClosedOriented D g)
      (W : Set F) (ι : F → D) (Ψ : D × ℝ → F × ℝ),
      IsOpen W ∧ K ⊆ W ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ ι W ∧
      (∀ p ∈ W, o.PreservesAt Sg.orientation ι p) ∧ IsPreconnected (ι '' C)ᶜ ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ ∧ Injective Ψ ∧
      (Skein.thickenedOrientation Sg.orientation).Preserves (Skein.thickenedOrientation o) Ψ ∧
      ∀ p ∈ W, ∀ s, Ψ (ι p, s) = (p, Real.exp s) := by
  classical
  obtain ⟨f, h, hfc, hf1, hfV⟩ := exists_regularZero (n := 2) hK
    (V := {e q₁, e q₂}ᶜ) (toFinite _).isClosed.isOpen_compl fun p hp hpe => by
      rcases hpe with rfl | rfl
      exacts [hK₁ hp, hK₂ hp]
  have hf₁ : f (e q₁) < 0 := hfV _ fun h => h (.inl rfl)
  have hf₂ : f (e q₂) < 0 := hfV _ fun h => h (.inr rfl)
  have hfcont : Continuous f := h.contMDiff.continuous
  obtain ⟨Ψ₀, hΨl, hΨi, hΨv⟩ := exists_bicollar h
    (hfc.of_isClosed_subset (isClosed_eq hfcont continuous_const) fun p hp => hp.out.ge)
    (K := {p | f p = 1}) (isClosed_eq hfcont continuous_const) fun p hp => by
      rw [hp.out]
      exact one_ne_zero
  -- the lift to the upper sheet
  have hCK : C ⊆ K := fun p hp => by
    obtain ⟨q, rfl⟩ := hCs hp
    exact heK q (by rw [(hCe q).1 hp]; norm_num)
  have hKW : K ⊆ interior {p | f p = 1} := subset_interior_iff_mem_nhdsSet.2 hf1
  obtain ⟨c₀, hc₀⟩ := hC0
  have hWf : ∀ p ∈ interior {p | f p = 1}, f p = 1 := fun p hp =>
    (interior_subset hp : p ∈ {p | f p = 1})
  let y₀ : h.Double := h.point c₀ 1 (by rw [hWf c₀ (hKW (hCK hc₀)), one_pow])
  let L : F → h.Double := fun p =>
    if hp : f p = 1 then h.point p 1 (by rw [hp, one_pow]) else y₀
  have hL : ∀ p, f p = 1 → h.proj (L p) = p ∧ h.height (L p) = 1 := fun p hp => by
    simp only [L, dif_pos hp]
    exact ⟨rfl, rfl⟩
  have hLs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ L (interior {p | f p = 1}) :=
    h.contMDiffOn_iff_comp.2 ⟨contMDiffOn_id.congr fun p hp => (hL p (hWf p hp)).1,
      contMDiffOn_const.congr fun p hp => (hL p (hWf p hp)).2⟩
  have hLc₀ : L c₀ = y₀ := by simp only [L, dif_pos (hWf c₀ (hKW (hCK hc₀))), y₀]
  -- the component of the double
  have : LocallyConnectedSpace h.Double :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) h.Double
  have : CompactSpace h.Double := h.compactSpace hfc
  let D₀ : TopologicalSpace.Opens h.Double := ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have : CompactSpace D₀ := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : PreconnectedSpace D₀ := Subtype.preconnectedSpace isPreconnected_connectedComponent
  obtain ⟨R, hR, -, -⟩ := h.exists_orientation o
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent R y₀
  let W : Set F := interior {p | f p = 1} ∩ L ⁻¹' D₀
  let ι : F → D₀ := fun p => if hp : L p ∈ D₀ then ⟨L p, hp⟩ else ⟨y₀, mem_connectedComponent⟩
  have hι : ∀ p ∈ W, (ι p : h.Double) = L p := fun p hp => by
    have hp' : L p ∈ D₀ := hp.2
    simp only [ι, dif_pos hp']
  have hW : IsOpen W := hLs.continuousOn.isOpen_inter_preimage isOpen_interior D₀.2
  have hKW' : K ⊆ W := fun p hp => ⟨hKW hp,
    (hKc.image L (hLs.continuousOn.mono hKW)).subset_connectedComponent
      ⟨c₀, hCK hc₀, hLc₀⟩ ⟨p, hp, rfl⟩⟩
  let Ψ : D₀ × ℝ → F × ℝ := Ψ₀ ∘ Prod.map Subtype.val id
  have hιs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ι W := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff D₀ ι W p).1
      ((hLs.mono inter_subset_left p hp).congr hι (hι p hp))
  have hΨs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ :=
    hΨl.contMDiff.comp (contMDiff_subtype_val.prodMap contMDiff_id)
  refine ⟨D₀, inferInstance, inferInstance, inferInstance, inferInstance, g,
    ⟨R.restrictOpens D₀, hg⟩, W, ι, Ψ, hW, hKW', hιs, fun p hp => ?_, ?_, hΨs,
    hΨi.comp (Subtype.val_injective.prodMap injective_id), ?_, fun p hp s => ?_⟩
  · have hy : 0 < h.height (ι p) := by
      rw [hι p hp, (hL p (hWf p hp.1)).2]
      exact one_pos
    have hval : (R.restrictOpens D₀).PreservesAt o (h.proj ∘ Subtype.val) (ι p) :=
      (hR _ hy).comp (R.restrictOpens_preserves D₀ (ι p))
        (h.contMDiff_proj.mdifferentiable (by simp) _)
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
    refine hval.of_comp_left ((o.preservesAt_id p).congr_of_eventuallyEq ?_)
      ((h.contMDiff_proj.comp contMDiff_subtype_val).mdifferentiable (by simp) _)
      ((hιs.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))
    filter_upwards [hW.mem_nhds hp] with q hq
    rw [comp_apply, comp_apply, hι q hq, (hL q (hWf q hq.1)).1, id]
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_connectedComponent_diff h he heo hC hCe hCs
      (fun q hq => hWf _ (hKW (heK q hq))) h₁ h₂ hf₁ hf₂ (y₀ := y₀) ⟨hc₀, rfl⟩ using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2, fun hzC => hz ⟨h.proj z, hzC.1, Subtype.ext ?_⟩⟩
      rw [hι _ (hKW' (hCK hzC.1))]
      obtain ⟨e₁, e₂⟩ := hL (h.proj z) (hWf _ (hKW (hCK hzC.1)))
      exact h.ext_double e₁ (e₂.trans hzC.2.symm)
    · rintro ⟨hy, hyC⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rintro ⟨c, hc, hcy⟩
      have hcy' : L c = y := (hι c (hKW' (hCK hc))).symm.trans (congrArg Subtype.val hcy)
      obtain ⟨e₁, e₂⟩ := hL c (hWf _ (hKW (hCK hc)))
      exact hyC (hcy' ▸ ⟨e₁.symm ▸ hc, e₂⟩)
  · have hπ : ContMDiff (𝓡 2) (𝓡 2) ∞ (h.proj ∘ (Subtype.val : D₀ → h.Double)) :=
      h.contMDiff_proj.comp contMDiff_subtype_val
    have h0 : (Skein.thickenedOrientation (R.restrictOpens D₀)).PreservesAt
        (Skein.thickenedOrientation o) Ψ (⟨y₀, mem_connectedComponent⟩, 0) := by
      have h1 : (R.restrictOpens D₀).PreservesAt o (h.proj ∘ Subtype.val)
          ⟨y₀, mem_connectedComponent⟩ :=
        (hR y₀ one_pos).comp (R.restrictOpens_preserves D₀ _)
          (h.contMDiff_proj.mdifferentiable (by simp) _)
          (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
      have h2 := Manifold.Orientation.PreservesAt.prodMap
        (p := ((⟨y₀, mem_connectedComponent⟩ : D₀), (0 : ℝ))) h1
        (Manifold3.realLine.preservesAt_id 0) (hπ.mdifferentiable (by simp) _) mdifferentiableAt_id
      have h3 := (Skein.thickenedOrientation_preserves_prodMap_id o Real.differentiable_exp
        (fun t => by rw [Real.deriv_exp]; exact Real.exp_pos t) _).comp h2
        ((contMDiff_id.prodMap Real.contDiff_exp.contMDiff).mdifferentiable (n := ∞) (by simp) _)
        ((hπ.prodMap contMDiff_id).mdifferentiable (by simp) _)
      refine h3.congr_of_eventuallyEq ?_
      have hU : IsOpen {q : D₀ × ℝ | 0 < h.height q.1 ∧ h.proj q.1 ∈ interior {p | f p = 1}} :=
        (isOpen_lt continuous_const (h.contMDiff_height.continuous.comp
          (continuous_subtype_val.comp continuous_fst))).inter
          (isOpen_interior.preimage (hπ.continuous.comp continuous_fst))
      filter_upwards [hU.mem_nhds ⟨one_pos, hKW (hCK hc₀)⟩] with q hq
      have hq1 : h.height q.1 = 1 := by
        have := h.height_sq q.1
        rw [hWf _ hq.2] at this
        exact (sq_eq_one_iff.1 this).resolve_right fun h => by linarith [hq.1]
      show _ = Ψ₀ (q.1, q.2)
      rw [hΨv _ _ (hWf _ hq.2), hq1, mul_one]
      rfl
    exact fun q => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => IsLocalDiffeomorphAt.comp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)
        (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_subtype_val D₀ x.1)
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.2)) (hΨl _))
      (mem_univ _) (mem_univ q)
  · have hp' := hL p (hWf p hp.1)
    show Ψ₀ (ι p, s) = _
    rw [hι p hp, hΨv _ _ (by rw [hp'.1]; exact hWf p hp.1), hp'.1, hp'.2, mul_one]

end Checks.TwistOrder

end
