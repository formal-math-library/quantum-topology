import Canon.Bridge.Proofs.CGP.Graph.Transition
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried

/-!
# Two embeddings of diagrams with one image

Let a map of space take the diagram `D'` onto the diagram `D` and commute with two embeddings of
their neighbourhoods into a manifold.  The identity then carries the embedded graph of `D'` onto
that of `D`, whatever reparametrisations of the squares and side vectors are chosen: the pushed
side vectors and the given ones are joined through side vectors.

## Main results

* `RibbonGraphB.Diagram.IsMoved.isCarriedBy`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram.IsMoved

open Canon (CouponLabel TangleEnd EmbeddedRibbonGraph)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D' : Diagram A' B'} {D : Diagram A B}
  {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
  {e : Fin D'.graph.coupons ≃ Fin D.graph.coupons}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ ψ' : ℝ × ℝ × ℝ → M} {U U' : Set (ℝ × ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Where the two embeddings commute with the map, so do their differentials. -/
theorem mfderiv_eq (h : IsMoved D' D θ V e) (hψ : IsEmbeddingOn I ψ U)
    (hVU : MapsTo θ V U) (hcomm : EqOn (ψ ∘ θ) ψ' V) {p : ℝ × ℝ × ℝ} (hp : p ∈ V)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' p v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (θ p) (fderiv ℝ θ p v) := by
  have hev : ψ' =ᶠ[𝓝 p] ψ ∘ θ :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun x hx => (hcomm hx).symm
  rw [hev.mfderiv_eq]
  exact mfderiv_comp_apply_of_eq rfl
    ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds (hVU hp))).mdifferentiableAt (by simp))
    (h.differentiableAt hp) v

variable {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
  {Λ' : D'.graph.Labelling κ Coupon} {Λ : D.graph.Labelling κ Coupon}

omit [FiniteDimensional ℝ E] in
/-- **The identity carries the embedded graph of `D'` onto that of `D`.** -/
theorem isCarriedBy [T2Space M] (h : IsMoved D' D θ V e) (R' : D'.Realisation) (R : D.Realisation)
    (hψ' : IsEmbeddingOn I ψ' U') (hU' : D'.support ⊆ U') (hfree' : ∀ b, ¬ D'.graph.IsFree b)
    (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (hfree : ∀ b, ¬ D.graph.IsFree b)
    (hVU : MapsTo θ V U) (hcomm : EqOn (ψ ∘ θ) ψ' V)
    (hcol : ∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s →
      D.strand r s = θ (D'.strand r' s') → Λ.col r = Λ'.col r')
    (hlab : ∀ c, Λ.lab (e c) = Λ'.lab c) :
    EmbeddedRibbonGraph.IsCarriedBy id (R'.embedded Λ' hψ' hU' hfree').1
      (R.embedded Λ hψ hU hfree).1 := by
  set T := (R'.embedded Λ' hψ' hU' hfree').1
  set T' := (R.embedded Λ hψ hU hfree).1
  -- ribbons and parameters of strands
  let r' := R'.strandRibbon Λ' hψ' hU' hfree'
  let r := R.strandRibbon Λ hψ hU hfree
  let σ' := fun (a : T.Strand) => dirParam (D'.graph.dir (r' a))
  let σ := fun (a : T'.Strand) => dirParam (D.graph.dir (r a))
  have hV : ∀ a : T.Strand, ∀ t ∈ T.domain a, D'.strand (r' a) (σ' a t) ∈ V := fun a t ht =>
    h.support_subset (D'.strand_mem_support_or _ (R'.isParam_embedded Λ' hψ' hU' hfree' ht))
  have hcurve : ∀ a : T.Strand, ∀ t ∈ T.domain a,
      T.curve a t = ψ (θ (D'.strand (r' a) (σ' a t))) := fun a t ht =>
    (R'.curve_embedded Λ' hψ' hU' hfree' a t).trans (hcomm (hV a t ht)).symm
  have hvel : ∀ a : T.Strand, ∀ t ∈ T.domain a, (T.velocity a t : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (θ (D'.strand (r' a) (σ' a t)))
        (fderiv ℝ θ (D'.strand (r' a) (σ' a t)) (D'.dirVel (r' a) (σ' a t))) := fun a t ht =>
    (R'.velocity_embedded Λ' hψ' hU' hfree' ht).trans (h.mfderiv_eq hψ hVU hcomm (hV a t ht) _)
  have hmem : ∀ a : T'.Strand, ∀ t ∈ T'.domain a, D.strand (r a) (σ a t) ∈ U := fun a t ht =>
    hU (D.strand_mem_support_or _ (R.isParam_embedded Λ hψ hU hfree ht))
  -- a common point of two strands
  have hpoint : ∀ a t a' t', t ∈ T.domain a → t' ∈ T'.domain a' →
      T'.curve a' t' = T.curve a t →
        D.strand (r a') (σ a' t') = θ (D'.strand (r' a) (σ' a t)) := by
    intro a t a' t' ht ht' hc
    refine hψ.injOn (hmem a' t' ht') (hVU (hV a t ht)) ?_
    rw [← hcurve a t ht, ← hc]
    exact (R.curve_embedded Λ hψ hU hfree a' t').symm
  have hvel' : ∀ a t a' t', t ∈ T.domain a → t' ∈ T'.domain a' →
      T'.curve a' t' = T.curve a t → ∃ k : ℝ, 0 < k ∧
        (T.velocity a t : E) = k • T'.velocity a' t' := by
    intro a t a' t' ht ht' hc
    have hp := hpoint a t a' t' ht ht' hc
    obtain ⟨-, k, hk, hv⟩ := h.det3_pushed_side R' (R'.isParam_embedded Λ' hψ' hU' hfree' ht)
      (R.isParam_embedded Λ hψ hU hfree ht') hp
    refine ⟨k, hk, (hvel a t ht).trans ?_⟩
    rw [hv, R.velocity_embedded Λ hψ hU hfree ht', ← hp]
    exact map_smul _ _ _
  have hlie : EmbeddedRibbonGraph.CoresLie T T' := by
    intro a t ht
    obtain ⟨r₁, s₁, hs₁, he, -⟩ :=
      h.exists_param_image (R'.isParam_embedded Λ' hψ' hU' hfree' ht)
    obtain ⟨a', t', ht', hr, ht''⟩ := R.exists_strand_embedded Λ hψ hU hfree r₁ hs₁
    have hc : T'.curve a' t' = T.curve a t := by
      rw [hcurve a t ht, ← he]
      refine (R.curve_embedded Λ hψ hU hfree a' t').trans ?_
      rw [hr, ht'']
    refine ⟨a', t', ht', hc, ?_, hvel' a t a' t' ht ht' hc⟩
    rw [R.strandColour_embedded Λ hψ hU hfree, R'.strandColour_embedded Λ' hψ' hU' hfree']
    exact hcol _ _ _ _ (R'.isParam_embedded Λ' hψ' hU' hfree' ht)
      (R.isParam_embedded Λ hψ hU hfree ht') (hpoint a t a' t' ht ht' hc)
  have hlie' : EmbeddedRibbonGraph.CoresLie T' T := by
    intro a' t' ht'
    obtain ⟨s₀, hs₀, hs₀e⟩ := D.exists_param (R.isParam_embedded Λ hψ hU hfree ht')
    obtain ⟨r₁, s₁, hs₁, he⟩ := h.strand_surj (r a') s₀ hs₀
    rw [hs₀e _ fun hr => (D.annular_periodic _ hr).1] at he
    obtain ⟨a, t, ht, hr, ht''⟩ := R'.exists_strand_embedded Λ' hψ' hU' hfree' r₁ hs₁
    have hc : T'.curve a' t' = T.curve a t := by
      rw [hcurve a t ht]
      refine (R.curve_embedded Λ hψ hU hfree a' t').trans ?_
      rw [← he]
      show ψ (θ (D'.strand r₁ s₁)) = ψ (θ (D'.strand (r' a) (σ' a t)))
      rw [show r' a = r₁ from hr, show σ' a t = s₁ by
        show dirParam (D'.graph.dir (r' a)) t = s₁
        rw [show r' a = r₁ from hr]; exact ht'']
    obtain ⟨k, hk, hv⟩ := hvel' a t a' t' ht ht' hc
    refine ⟨a, t, ht, hc.symm, ?_, k⁻¹, inv_pos.2 hk, ?_⟩
    · rw [R.strandColour_embedded Λ hψ hU hfree, R'.strandColour_embedded Λ' hψ' hU' hfree']
      exact (hcol _ _ _ _ (R'.isParam_embedded Λ' hψ' hU' hfree' ht)
        (R.isParam_embedded Λ hψ hU hfree ht') (hpoint a t a' t' ht ht' hc)).symm
    · rw [hv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  -- the parameters
  obtain ⟨eL, eE, φ, χ, -, -, hφ, hχ, hχm, hφb, hχb⟩ :=
    EmbeddedRibbonGraph.exists_strandParameters hlie hlie' hlie'.loop_ne_edge_zero
      hlie.loop_ne_edge_zero
  let π : T.Strand → T'.Strand := Sum.map eL eE
  let g : T.Strand → ℝ → ℝ := Sum.elim φ χ
  have hg : ∀ a, ∀ t ∈ T.domain a, g a t ∈ T'.domain (π a) ∧
      T'.curve (π a) (g a t) = T.curve a t := by
    rintro (i | i) t ht
    exacts [⟨mem_univ _, hφb i t⟩, ⟨hχm i ht, hχb i t ht⟩]
  have hgs : ∀ a, ContDiffOn ℝ ∞ (g a) (T.domain a) := by
    rintro (i | i)
    exacts [(hφ i).1.contDiffOn, (hχ i).1]
  -- the fields
  let w : T.Strand → ℝ × ℝ → ℝ × ℝ × ℝ := fun a q =>
    (1 - q.1) • fderiv ℝ θ (D'.strand (r' a) (σ' a q.2)) (R'.side (r' a) (σ' a q.2)) +
      q.1 • R.side (r (π a)) (σ (π a) (g a q.2))
  let F : T.Strand → ℝ × ℝ → TangentBundle I M := fun a q =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ ⟨θ (D'.strand (r' a) (σ' a q.2)), w a q⟩
  refine EmbeddedRibbonGraph.IsCarriedBy.of_cores contMDiff_id injective_id
    (fun x => by rw [mfderiv_id]; exact fun a b hab => hab) (fun a t ht => ?_) (fun a' t' ht' => ?_)
    e hlab (fun c => ?_) F (fun a => ?_) (fun a u hu t ht => ?_) (fun a t ht => ?_)
    (fun a t ht a' t' ht' hc => ?_) (fun i u hu b hb => ?_) (fun i u t => ?_)
  · obtain ⟨a', t', ht', hc, hcl, k, hk, hv⟩ := hlie a t ht
    refine ⟨a', t', ht', hc, hcl, k, hk, ?_⟩
    rw [Canon.differential, mfderiv_id]
    exact hv
  · obtain ⟨a, t, ht, hc, -⟩ := hlie' a' t' ht'
    exact ⟨a, t, ht, hc⟩
  · obtain ⟨ρ, hρ, hbij, hK, hcor, hleg⟩ := h.exists_reparam R' R c
    refine ⟨ρ, hρ, (Icc_prod_eq (0 : ℝ × ℝ) 1).symm ▸ hbij, ?_, fun q hq => ?_⟩
    · rintro x (hx | ⟨p, rfl⟩)
      · simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> refine hcor _ _ ?_ ?_ <;> simp
      · have e0 := Realisation.portPoint_eq Λ' c p
        have e1 := (hleg (Realisation.portEquiv Λ' ⟨c, p⟩) (by rcases p with p | p <;> rfl)).1
        exact ((congrArg ρ e0).trans e1).trans e0.symm
    · rw [Icc_prod_eq] at hq
      show R'.coupon hψ' hU' c q = R.coupon hψ hU (e c) (ρ q)
      rw [R'.coupon_eq hψ' hU' c hq, R.coupon_eq hψ hU _ (hbij.mapsTo hq), ← hK q hq]
      exact (hcomm (h.plaque_mem c ((bijOn_shear (R'.isSquareShear.contDiff c)
        (R'.isSquareShear.side c) (R'.isSquareShear.pos c)).mapsTo hq))).symm
  · have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => D'.strand (r' a) (σ' a q.2))
        (Icc (0 : ℝ) 1 ×ˢ T.domain a) :=
      (((D'.strand_contDiff _).comp (contDiff_dirParam _)).comp contDiff_snd).contDiffOn
    have hmaps : MapsTo (fun q : ℝ × ℝ => D'.strand (r' a) (σ' a q.2)) (Icc (0 : ℝ) 1 ×ˢ T.domain a) V :=
      fun q hq => hV a q.2 hq.2
    have h1 : ContDiffOn ℝ ∞ (fun q => θ (D'.strand (r' a) (σ' a q.2))) (Icc (0 : ℝ) 1 ×ˢ T.domain a) :=
      h.contDiffOn.comp h0 hmaps
    have h2 : ContDiffOn ℝ ∞ (w a) (Icc (0 : ℝ) 1 ×ˢ T.domain a) := by
      have hd := ((h.contDiffOn.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).comp h0 hmaps)
      exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul
        (hd.clm_apply (((R'.side_contDiff _).comp (contDiff_dirParam _)).comp
          contDiff_snd).contDiffOn)).add
        (contDiff_fst.contDiffOn.smul (((R.side_contDiff _).comp
          (contDiff_dirParam _)).comp_contDiffOn ((hgs a).comp contDiff_snd.contDiffOn
            fun q hq => hq.2)))
    have h3 := h1.contMDiffOn.prodMk h2.contMDiffOn
    rw [chartedSpaceSelf_prod] at h3
    exact (EmbeddedRibbonGraph.contMDiffOn_tangentMap hψ.isOpen hψ.smooth).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h3)
      fun q hq => hVU (hV a q.2 hq.2)
  · refine ⟨(hcurve a t ht).symm, ?_⟩
    obtain ⟨ht', hc⟩ := hg a t ht
    have hp := hpoint a t _ _ ht ht' hc
    obtain ⟨hpos, k, hk, hv⟩ := h.det3_pushed_side R' (R'.isParam_embedded Λ' hψ' hU' hfree' ht)
      (R.isParam_embedded Λ hψ hU hfree ht') hp
    obtain ⟨s₀, hs₀, hs₀e⟩ := D.exists_param (R.isParam_embedded Λ hψ hU hfree ht')
    have hside := R.side_pos (r (π a)) s₀ hs₀
    rw [hs₀e _ fun hr => D.periodic_dirVel hr, hs₀e _ fun hr => R.side_periodic _ hr,
      hs₀e _ fun hr => (D.annular_periodic _ hr).2] at hside
    have hw := linearIndependent_of_det3_pos (det3_convex_middle hpos hside hu)
    rw [Canon.differential, mfderiv_id]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have hinj := (injective_iff_map_eq_zero _).1 (hψ.immersed _ (hVU (hV a t ht)))
      ((x * k) • D.dirVel (r (π a)) (σ (π a) (g a t)) + y • w a (u, t)) (by
        refine (map_add _ _ _).trans ?_
        rw [mul_smul, ← hv]
        refine Eq.trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _)) ?_
        rw [← hvel a t ht]
        exact hxy)
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hw _ _ hinj
    exact ⟨(mul_eq_zero.1 h1).resolve_right hk.ne', h2⟩
  · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ (w a (0, t)) : E) = _
    rw [Canon.differential, mfderiv_id]
    refine Eq.trans ?_ (h.mfderiv_eq hψ hVU hcomm (hV a t ht) _).symm |>.trans
      (congrArg (fun z : TangentBundle I M => (z.2 : E)) (R'.band_embedded Λ' hψ' hU' hfree' a t)).symm
    simp [w]
    rfl
  · obtain ⟨ht₀, hc₀⟩ := hg a t ht
    rw [← T'.band_eq_of_curve_eq ht₀ ht' (hc₀.trans hc.symm)]
    refine Eq.trans ?_ (congrArg (fun z : TangentBundle I M => (z.2 : E))
      (R.band_embedded Λ hψ hU hfree (π a) (g a t))).symm
    show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (θ (D'.strand (r' a) (σ' a t))) (w a (1, t)) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand (r (π a)) (σ (π a) (g a t))) _
    rw [hpoint a t _ _ ht ht₀ hc₀]
    simp [w]
    rfl
  · obtain ⟨bf, rfl⟩ : ∃ bf : Fin 2, ((bf : ℕ) : ℝ) = b := by
      rcases hb with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    have ht : ((bf : ℕ) : ℝ) ∈ T.domain (Sum.inr i) := by
      show _ ∈ Icc (0 : ℝ) 1
      fin_cases bf <;> simp
    obtain ⟨ht', hc⟩ := hg _ _ ht
    have hp := hpoint _ _ _ _ ht ht' hc
    obtain ⟨⟨c, p⟩, hx⟩ : ∃ x, T.endpoint (i, bf) = Sum.inl x := by
      rcases hk : T.endpoint (i, bf) with x | x
      exacts [⟨x, rfl⟩, x.elim0]
    have hl := Realisation.legEnd_of_endpointEquiv Λ' hfree' hx
    set ℓ' := Realisation.portEquiv Λ' ⟨c, p⟩
    have he1 : r' (Sum.inr i) = (D'.graph.legEnd ℓ').1 := (congrArg Prod.fst hl).symm
    have he2 : σ' (Sum.inr i) ((bf : ℕ) : ℝ) = level (D'.graph.legEnd ℓ').2 :=
      (dirParam_end _ bf).trans (congrArg level (congrArg Prod.snd hl).symm)
    rw [he1, he2] at hp
    obtain ⟨k, hk, hs⟩ := h.exists_smul_side R' R ℓ' (R.isParam_embedded Λ hψ hU hfree ht') hp
    refine ⟨(1 - u) + u * k, ?_, ?_⟩
    · rcases hu.1.eq_or_lt with rfl | hu0
      · simp
      · have := mul_pos hu0 hk
        linarith [hu.2]
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ (w (Sum.inr i) (u, ((bf : ℕ) : ℝ))) : E) =
        _ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ (w (Sum.inr i) (0, ((bf : ℕ) : ℝ))) : E)
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      simp only [w, he1, he2, sub_zero, one_smul, zero_smul, add_zero]
      rw [show R.side (r (π (Sum.inr i))) (σ (π (Sum.inr i)) (g (Sum.inr i) ((bf : ℕ) : ℝ))) = _
        from hs]
      exact (congrArg (_ + ·) (smul_smul u k _)).trans (add_smul (1 - u) (u * k) _).symm
  · have hper : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Periodic f 1 → ∀ d, Periodic (f ∘ dirParam d) 1 := by
      intro f hf d x
      cases d
      · simp only [comp, dirParam, Bool.false_eq_true, if_false]
        rw [show (1 : ℝ) - (x + 1) = 1 - x - 1 by ring, hf.sub_eq]
      · simp only [comp, dirParam, if_true, hf x]
    have hr' := (Realisation.loopIndex D' i).2
    have hr := (Realisation.loopIndex D (eL i)).2
    have h1 := hper (D'.annular_periodic _ hr').1 (D'.graph.dir (Realisation.loopIndex D' i).1) t
    have h2 := hper (R'.side_periodic _ hr') (D'.graph.dir (Realisation.loopIndex D' i).1) t
    have h3 := hper (R.side_periodic _ hr) (D.graph.dir (Realisation.loopIndex D (eL i)).1) (φ i t)
    simp only [comp] at h1 h2 h3
    have e1 : D'.strand (r' (Sum.inl i)) (σ' (Sum.inl i) (t + 1)) =
        D'.strand (r' (Sum.inl i)) (σ' (Sum.inl i) t) := h1
    have e2 : w (Sum.inl i) (u, t + 1) = w (Sum.inl i) (u, t) := by
      show (1 - u) • fderiv ℝ θ (D'.strand (r' (Sum.inl i)) (σ' (Sum.inl i) (t + 1)))
          (R'.side (r' (Sum.inl i)) (σ' (Sum.inl i) (t + 1))) +
        u • R.side (r (π (Sum.inl i))) (σ (π (Sum.inl i)) (φ i (t + 1))) = _
      rw [(hφ i).2.1 t, e1, show R'.side (r' (Sum.inl i)) (σ' (Sum.inl i) (t + 1)) = _ from h2,
        show R.side (r (π (Sum.inl i))) (σ (π (Sum.inl i)) (φ i t + 1)) = _ from h3]
      rfl
    exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
      (Bundle.TotalSpace.ext (congrArg θ e1) (heq_of_eq e2))

end RibbonGraphB.Diagram.IsMoved

end
