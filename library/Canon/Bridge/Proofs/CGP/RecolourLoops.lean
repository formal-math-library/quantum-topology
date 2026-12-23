import Canon.Bridge.Proofs.CGP.Graph.Isotopy
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Bridge.Proofs.CGP.PresentationCarried
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried

/-!
# A recoloured diagram is the rest with loops

Let annuli of a diagram, directed as their parametrisation, get new colours.  The graph in space
of the recoloured diagram is carried by the identity onto the graph of the other ribbons with the
framed link of these annuli added as loops of the new colours: along the annuli the side vectors
are joined to the framing vectors by a straight homotopy.

## Main results

* `RibbonGraphB.Diagram.Realisation.isCarriedBy_withLoops`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.Diagram.Realisation

/-- Velocity, and a point between side vector and framing, are independent. -/
theorem linearIndependent_side_framing {T L ν : ℝ × ℝ × ℝ} (h : 0 < det3 T L ν) (u : ℝ) :
    LinearIndependent ℝ ![T, (1 - u) • L + u • ν] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  obtain ⟨h1, h2, h3⟩ := Prod.ext_iff.1 hab |>.imp id Prod.ext_iff.1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2 h3
  have ha : a * det3 T L ν = 0 := by
    have e : a * det3 T L ν =
        det3 (a • T + b • ((1 - u) • L + u • ν)) L ν := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hab]
    simp [det3]
  have hb1 : b * (1 - u) * det3 T L ν = 0 := by
    have e : b * (1 - u) * det3 T L ν =
        det3 T (a • T + b • ((1 - u) • L + u • ν)) ν := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hab]
    simp [det3]
  have hb2 : b * u * det3 T L ν = 0 := by
    have e : b * u * det3 T L ν = det3 T L (a • T + b • ((1 - u) • L + u • ν)) := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hab]
    simp [det3]
  have hb : b * det3 T L ν = 0 := by linear_combination hb1 + hb2
  exact ⟨(mul_eq_zero.1 ha).resolve_right h.ne', (mul_eq_zero.1 hb).resolve_right h.ne'⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {n : ℕ} {κ : Fin n → Fin D.graph.ribbons}
  {α : Type*} {Coupon : List (Canon.TangleEnd α) → List (Canon.TangleEnd α) → Type*}
  {Lab : ∀ {Γ : RibbonGraphB}, Γ.Colouring C → Γ.Labelling α Coupon} {F : C → α}

/-- The ribbons over the numbers are annuli. -/
theorem annular_of_mem_image (hann : ∀ i, D.graph.annular (κ i) = true) :
    ∀ ρ ∈ Finset.univ.image κ, D.graph.annular ρ = true := fun ρ hρ => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
  exact hann i

set_option maxHeartbeats 800000 in
/-- **The graph of the recoloured diagram is that of the rest with the annuli as loops**, for any
labels that depend only on the colours and directions of the legs and on the arrows. -/
theorem isCarriedBy_withLoops
    (hcol : ∀ {Γ : RibbonGraphB} (K : Γ.Colouring C) (r), (Lab K).col r = F (K.ribbon r))
    (hlab : ∀ {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C) (K' : Γ'.Colouring C) (c c'),
      (∀ top, (Γ.legs c top).map (fun b => (K.ribbon b.1, Γ.upward b !top)) =
        (Γ'.legs c' top).map fun b => (K'.ribbon b.1, Γ'.upward b !top)) →
      Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c') → (Lab K).lab c = (Lab K').lab c')
    (R : D.Realisation) (hκ : Function.Injective κ)
    (hann : ∀ i, D.graph.annular (κ i) = true) (hdir : ∀ i, D.graph.dir (κ i) = true)
    (V : Fin n → C)
    (hd : Disjoint ((D.annuliLink hκ hann).toFramedLink.toRibbonGraph (Coupon := Coupon)
        fun i => F (V i)).1.image
      ((R.withoutAnnuli (annular_of_mem_image hann)).embedded
        (Lab (D.withoutAnnuli (annular_of_mem_image hann)).colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _)
        (D.withoutAnnuli (annular_of_mem_image hann)).not_isFree_empty).1.image) :
    Canon.EmbeddedRibbonGraph.IsCarriedBy id
      ((R.recolourAnnuli hann V).embedded (Lab (D.recolourAnnuli hann V).colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) (D.recolourAnnuli hann V).not_isFree_empty).1
      (((D.annuliLink hκ hann).toFramedLink.toRibbonGraph (Coupon := Coupon)
        fun i => F (V i)).1.union
        ((R.withoutAnnuli (annular_of_mem_image hann)).embedded
          (Lab (D.withoutAnnuli (annular_of_mem_image hann)).colouring)
          isEmbeddingOn_ofCoords3 (subset_univ _)
          (D.withoutAnnuli (annular_of_mem_image hann)).not_isFree_empty).1 hd) := by
  set hX := annular_of_mem_image hann
  set D' := D.recolourAnnuli hann V
  set D₀ := D.withoutAnnuli hX
  -- the ribbons of the recoloured diagram: annuli over the link and kept ribbons
  have hmem : ∀ i, κ i ∈ Finset.univ.image κ := fun i =>
    Finset.mem_image_of_mem κ (Finset.mem_univ i)
  let f : Fin n ⊕ {j : Fin D₀.graph.ribbons // D₀.graph.annular j = true} →
      {ρ : Fin D'.graph.ribbons // D'.graph.annular ρ = true} :=
    Sum.elim (fun i => ⟨κ i, hann i⟩) fun j => ⟨(D.graph.keptRibbon (Finset.univ.image κ) j.1).1, j.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ρ => ?_⟩
    · rintro (i | i) (j | j) h <;> have h' := congrArg Subtype.val h
      · exact congrArg Sum.inl (hκ h')
      · exact ((D.graph.keptRibbon (Finset.univ.image κ) j.1).2 ((h' : κ i = _) ▸ hmem i)).elim
      · exact ((D.graph.keptRibbon (Finset.univ.image κ) i.1).2 ((h' : _ = κ j).symm ▸ hmem j)).elim
      · exact congrArg Sum.inr
          (Subtype.ext ((D.graph.keptRibbon (Finset.univ.image κ)).injective (Subtype.ext h')))
    · by_cases h : ρ.1 ∈ Finset.univ.image κ
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact ⟨Sum.inl i, Subtype.ext hi⟩
      · refine ⟨Sum.inr ⟨(D.graph.keptRibbon (Finset.univ.image κ)).symm ⟨ρ.1, h⟩, ?_⟩, Subtype.ext ?_⟩
        · show D.graph.annular ((D.graph.keptRibbon (Finset.univ.image κ)) _).1 = true
          rw [Equiv.apply_symm_apply]
          exact ρ.2
        · show ((D.graph.keptRibbon (Finset.univ.image κ)) _).1 = ρ.1
          rw [Equiv.apply_symm_apply]
  let g : {j : Fin D₀.graph.ribbons // D₀.graph.annular j = false} →
      {ρ : Fin D'.graph.ribbons // D'.graph.annular ρ = false} :=
    fun j => ⟨(D.graph.keptRibbon (Finset.univ.image κ) j.1).1, j.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => Subtype.ext ((D.graph.keptRibbon (Finset.univ.image κ)).injective
      (Subtype.ext (congrArg Subtype.val h :))), fun ρ => ?_⟩
    have h : ρ.1 ∉ Finset.univ.image κ := fun hm => by
      exact Bool.noConfusion (ρ.2.symm.trans (hX _ hm))
    refine ⟨⟨(D.graph.keptRibbon (Finset.univ.image κ)).symm ⟨ρ.1, h⟩, ?_⟩, Subtype.ext ?_⟩
    · show D.graph.annular ((D.graph.keptRibbon (Finset.univ.image κ)) _).1 = false
      rw [Equiv.apply_symm_apply]
      exact ρ.2
    · show ((D.graph.keptRibbon (Finset.univ.image κ)) _).1 = ρ.1
      rw [Equiv.apply_symm_apply]
  set T := ((R.recolourAnnuli hann V).embedded (Lab D'.colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) D'.not_isFree_empty).1
  set T' := (((D.annuliLink hκ hann).toFramedLink.toRibbonGraph (Coupon := Coupon)
        fun i => F (V i)).1.union
        ((R.withoutAnnuli hX).embedded (Lab D₀.colouring)
          isEmbeddingOn_ofCoords3 (subset_univ _) D₀.not_isFree_empty).1 hd) with hT'
  let eL : Fin T.numLoops ≃ Fin T'.numLoops := (finSumFinEquiv.symm.trans (((Equiv.refl (Fin n)).sumCongr (loopIndex D₀)).trans
    ((Equiv.ofBijective f hf).trans (loopIndex D').symm))).symm
  let eE : Fin T.numEdges ≃ Fin T'.numEdges := ((finCongr (zero_add _)).trans ((edgeIndex D₀).trans
    ((Equiv.ofBijective g hg).trans (edgeIndex D').symm))).symm
  have hn : ∀ {m : ℕ} (j : Fin m),
      finSumFinEquiv.symm ((finCongr (zero_add m)).symm j) = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  have hL : ∀ x, loopIndex D' (eL.symm x) =
      f (Sum.map id (loopIndex D₀) (finSumFinEquiv.symm x)) := fun x =>
    (loopIndex D').apply_symm_apply _
  have hE : ∀ j, edgeIndex D' (eE.symm ((finCongr (zero_add _)).symm j)) =
      g (edgeIndex D₀ j) := fun j => by
    refine ((edgeIndex D').apply_symm_apply _).trans ?_
    exact congrArg (fun i => g (edgeIndex D₀ i)) ((finCongr (zero_add _)).apply_symm_apply j)
  refine ⟨eL, eE, (finCongr (zero_add _)).symm, ?_, ?_, fun c => ?_, fun c => ⟨id, contDiff_id,
    bijOn_id _, fun _ _ => rfl, fun q hq => ?_⟩, ?_, ?_⟩
  · refine eL.symm.surjective.forall.2 fun x => ?_
    refine (congrArg _ (eL.apply_symm_apply x)).trans ?_
    show _ = (Lab D'.colouring).col (loopIndex D' (eL.symm x)).1
    rw [hcol, hL]
    obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x <;> erw [Equiv.symm_apply_apply]
    · refine (Fin.append_left _ _ x).trans ?_
      show F (V x) = F (D.annuliColours κ V (κ x))
      rw [D.annuliColours_apply hκ V x]
    · refine (Fin.append_right _ _ x).trans ((hcol _ _).trans ?_)
      exact congrArg F (D.annuliColours_of_ne V fun i hi =>
        (D.graph.keptRibbon (Finset.univ.image κ) (loopIndex D₀ x).1).2
          (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)).symm
  · refine eE.symm.surjective.forall.2 fun x => ?_
    refine (congrArg _ (eE.apply_symm_apply x)).trans ?_
    obtain ⟨j, rfl⟩ := (finCongr (zero_add _)).symm.surjective x
    show _ = (Lab D'.colouring).col (edgeIndex D' (eE.symm ((finCongr (zero_add _)).symm j))).1
    rw [hcol, hE]
    refine (congrArg (Sum.elim _ _) (hn j)).trans ((hcol _ _).trans ?_)
    exact congrArg F (D.annuliColours_of_ne V fun i hi =>
      (D.graph.keptRibbon (Finset.univ.image κ) (edgeIndex D₀ j).1).2
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)).symm
  · show Sum.elim _ _ (finSumFinEquiv.symm ((finCongr (zero_add _)).symm c)) = _
    rw [hn]
    refine hlab _ _ _ _ (fun top => ?_)
      ((arrowMk_eqToHom_comp _ _ _).trans (arrowMk_eqToHom_comp _ _ _).symm)
    show (keptLegs hX c top).map _ = (D.graph.legs c top).map _
    rw [← map_keptLegs hX c top]
    refine Eq.trans ?_ List.map_map.symm
    refine List.map_congr_left fun b _ => Prod.ext ?_ rfl
    exact (D.annuliColours_of_ne V fun i hi => (D.graph.keptRibbon (Finset.univ.image κ) b.1).2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)).symm
  · rw [Icc_prod_eq] at hq
    show id ((R.recolourAnnuli hann V).coupon isEmbeddingOn_ofCoords3 (subset_univ _) c q) =
      (Sum.elim _ _ (finSumFinEquiv.symm ((finCongr (zero_add _)).symm c)) :
        ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q
    rw [hn]
    show _ = (R.withoutAnnuli hX).coupon isEmbeddingOn_ofCoords3 (subset_univ _) c q
    exact (coupon_eq _ _ _ _ hq).trans (coupon_eq (R.withoutAnnuli hX) _ _ _ hq).symm
  · intro i
    obtain ⟨x, rfl⟩ := eL.symm.surjective i
    rw [eL.apply_symm_apply x]
    have hloop : T.loop (eL.symm x) =
        R.band (𝓡 3) Skein.ofCoords3
          (f (Sum.map id (loopIndex D₀) (finSumFinEquiv.symm x))).1 := by
      show (R.recolourAnnuli hann V).band (𝓡 3) Skein.ofCoords3
        (loopIndex D' (eL.symm x)).1 = _
      rw [hL]
      rfl
    obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective x
    · erw [Equiv.symm_apply_apply] at hloop
      change _ = R.band (𝓡 3) Skein.ofCoords3 (κ y) at hloop
      have hband : T'.loop (finSumFinEquiv (Sum.inl y)) = fun t =>
          (⟨Skein.ofCoords3 (D.strand (κ y) t), Skein.ofCoords3 (D.framing (κ y) t)⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
        Fin.append_left (D.annuliLink hκ hann).toFramedLink.band _ y
      have hR : ∀ t, R.band (𝓡 3) Skein.ofCoords3 (κ y) t =
          ⟨Skein.ofCoords3 (D.strand (κ y) t), Skein.ofCoords3 (R.side (κ y) t)⟩ := fun t => by
        show tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 _ = _
        rw [hdir y]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 _ _ = _
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      let F : ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun p =>
        ⟨Skein.ofCoords3 (D.strand (κ y) p.2),
          Skein.ofCoords3 ((1 - p.1) • R.side (κ y) p.2 + p.1 • D.framing (κ y) p.2)⟩
      have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ F := by
        have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun p : ℝ × ℝ =>
              (Skein.ofCoords3 (D.strand (κ y) p.2),
                Skein.ofCoords3 ((1 - p.1) • R.side (κ y) p.2 + p.1 • D.framing (κ y) p.2)) :=
          (Skein.ofCoords3.contDiff.comp ((D.strand_contDiff _).comp contDiff_snd)).contMDiff.prodMk
            (Skein.ofCoords3.contDiff.comp (((contDiff_const.sub contDiff_fst).smul
              ((R.side_contDiff _).comp contDiff_snd)).add (contDiff_fst.smul
                ((D.framing_contDiff _).comp contDiff_snd)))).contMDiff
        rw [chartedSpaceSelf_prod] at h2
        exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)).comp h2
      have hper : ∀ t, D.strand (κ y) (t + 1) = D.strand (κ y) t ∧
          D.framing (κ y) (t + 1) = D.framing (κ y) t ∧
          R.side (κ y) (t + 1) = R.side (κ y) t := fun t =>
        ⟨(D.annular_periodic _ (hann y)).1 t, (D.annular_periodic _ (hann y)).2 t,
          R.side_periodic _ (hann y) t⟩
      refine ⟨Canon.CircleReparam.id, F, ⟨fun t _ => ?_, hF.contMDiffOn,
        fun u _ t _ => ⟨?_, ?_⟩, fun t _ => ⟨?_, ?_⟩, fun u _ t h => h.elim⟩, fun u t => ?_⟩
      · show (T.loop (eL.symm _) t).proj = _
        rw [congrFun hloop t, hR]
        show _ = (T'.loop (finSumFinEquiv (Sum.inl y)) t).proj
        rw [hband]
      · show _ = (T'.loop (finSumFinEquiv (Sum.inl y)) t).proj
        rw [hband]
      · show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
          ![mfderivWithin 𝓘(ℝ) (𝓡 3) (fun v => (T'.loop (finSumFinEquiv (Sum.inl y)) v).proj)
            univ t (1 : ℝ), _]
        rw [mfderivWithin_univ, hband, mfderiv_eq_fderiv]
        show LinearIndependent ℝ ![fderiv ℝ (fun v => Skein.ofCoords3 (D.strand (κ y) v)) t 1, _]
        rw [fderiv_apply_one_eq_deriv, D.deriv_ofCoords3_strand]
        have hfr : ∀ {X : Type} (φ : ℝ → X), Function.Periodic φ 1 → φ (Int.fract t) = φ t :=
          fun φ hφ => by
            rw [Int.fract]; simpa using (hφ.int_mul ⌊t⌋).sub_eq (x := t)
        have hpos := R.side_pos (κ y) (Int.fract t)
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        rw [dirVel, hdir y, hfr _ (D.annulus_deriv_periodic (hann y)),
          hfr _ (R.side_periodic _ (hann y)), hfr _ (D.annular_periodic _ (hann y)).2] at hpos
        have hind := linearIndependent_side_framing (by simpa [outward] using hpos) u
        refine LinearIndependent.pair_iff.2 fun a b hab =>
          LinearIndependent.pair_iff.1 hind a b (injective_ofCoords3 ?_)
        rw [map_add, map_smul, map_smul, map_zero]
        exact hab
      · rw [Canon.differential, mfderiv_id]
        show _ = (T.loop (eL.symm _) t).2
        rw [congrFun hloop t, hR]
        show Skein.ofCoords3 _ = Skein.ofCoords3 _
        simp
      · show _ = (T'.loop (finSumFinEquiv (Sum.inl y)) t).2
        rw [hband]
        show Skein.ofCoords3 _ = Skein.ofCoords3 _
        simp
      · refine Bundle.TotalSpace.ext (congrArg Skein.ofCoords3 (hper t).1) (heq_of_eq ?_)
        show Skein.ofCoords3 _ = Skein.ofCoords3 _
        rw [(hper t).2.1, (hper t).2.2]
    · erw [Equiv.symm_apply_apply] at hloop
      have hband : T'.loop (finSumFinEquiv (Sum.inr y)) =
          R.band (𝓡 3) Skein.ofCoords3 (D.graph.keptRibbon (Finset.univ.image κ) (loopIndex D₀ y).1).1 :=
        Fin.append_right (D.annuliLink hκ hann).toFramedLink.band _ y
      refine ⟨Canon.CircleReparam.id, fun p => T'.loop (finSumFinEquiv (Sum.inr y)) p.2,
        ⟨fun t _ => ?_, ((T'.isFramedLinkBand.smooth _).comp
          (contMDiff_iff_contDiff.2 contDiff_snd)).contMDiffOn, fun u _ t _ => ⟨rfl, ?_⟩,
          fun t _ => ⟨?_, rfl⟩, fun u _ t h => h.elim⟩,
        fun u t => T'.isFramedLinkBand.periodic _ t⟩
      · show (T.loop (eL.symm _) t).proj = _
        rw [congrFun hloop t]
        show _ = (T'.loop (finSumFinEquiv (Sum.inr y)) t).proj
        rw [hband]
        rfl
      · show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
          ![mfderivWithin 𝓘(ℝ) (𝓡 3) (fun v => (T'.loop (finSumFinEquiv (Sum.inr y)) v).proj)
            univ t (1 : ℝ), _]
        rw [mfderivWithin_univ]
        exact T'.isFramedLinkBand.independent _ t
      · rw [Canon.differential, mfderiv_id]
        show (T'.loop (finSumFinEquiv (Sum.inr y)) t).2 =
          (T.loop (eL.symm _) t).2
        rw [congrFun hloop t, hband]
        rfl
  · intro i
    obtain ⟨x, rfl⟩ := eE.symm.surjective i
    rw [eE.apply_symm_apply x]
    obtain ⟨j, rfl⟩ := (finCongr (zero_add _)).symm.surjective x
    set a := eE.symm ((finCongr (zero_add _)).symm j) with ha
    have hband : T'.edge ((finCongr (zero_add _)).symm j) =
        R.band (𝓡 3) Skein.ofCoords3 (D.graph.keptRibbon (Finset.univ.image κ) (edgeIndex D₀ j).1).1 := by
      show Sum.elim _ _ (finSumFinEquiv.symm ((finCongr (zero_add _)).symm j)) = _
      rw [hn]
      rfl
    have hedge : T.edge a = R.band (𝓡 3) Skein.ofCoords3
        (D.graph.keptRibbon (Finset.univ.image κ) (edgeIndex D₀ j).1).1 := by
      show (R.recolourAnnuli hann V).band (𝓡 3) Skein.ofCoords3
        (edgeIndex D' (eE.symm ((finCongr (zero_add _)).symm j))).1 = _
      rw [hE]
      rfl
    refine ⟨Canon.IntervalReparam.id, fun p => T'.edge ((finCongr (zero_add _)).symm j) p.2,
      fun t _ => ?_, (T'.smooth_edge _).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn
        fun p hp => hp.2, fun u _ t ht => ⟨rfl, T'.independent_edge _ t ht⟩,
      fun t _ => ⟨?_, rfl⟩, fun u _ t _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩
    · show (T.edge a t).proj = (T'.edge ((finCongr (zero_add _)).symm j) t).proj
      rw [hband, hedge]
    · rw [Canon.differential, mfderiv_id]
      show (T'.edge ((finCongr (zero_add _)).symm j) t).2 = (T.edge a t).2
      rw [hband, hedge]

end RibbonGraphB.Diagram.Realisation

end
