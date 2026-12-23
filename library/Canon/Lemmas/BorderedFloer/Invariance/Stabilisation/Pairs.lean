/-
Generic pairs of agreeing structures.
-/
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Lift

/-!
# Agreeing pairs of structures

The pairs of smooth paths with values in closed sets that satisfy a relation closed under
pointwise limits form a Baire space.  So do the agreeing pairs of structures split over a set and
its image.  Every structure on one side of such a pair lies on a continuous section through it,
so the preimages of dense sets of structures are dense among the pairs.  Hence two dense `G_δ`
sets of structures contain an agreeing pair.

## Main results

* `FloerAnalysis.PathSpace.baireSpace_pairs`: the Baire property of pairs.
* `BorderedFloer.exists_agree_of_dense`: the agreeing pair.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.PathSpace

/-- A space that maps inducingly onto a closed subset of a completely metrisable space is a Baire
space. -/
theorem baireSpace_of_isInducing_closed {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace Y] (Φ : Q → Y)
    (hΦ : Topology.IsInducing Φ) (hclosed : IsClosed (range Φ)) : BaireSpace Q := by
  have := hclosed.isCompletelyPseudoMetrizableSpace
  have hind : Topology.IsInducing (rangeFactorization Φ) := hΦ.codRestrict mem_range_self
  have hopen : IsOpenMap (rangeFactorization Φ) := hind.isOpenMap
    (by rw [rangeFactorization_surjective.range_eq]; exact isOpen_univ)
  refine ⟨fun f ho hd => ?_⟩
  have hd' : ∀ n, Dense (rangeFactorization Φ '' f n) := fun n =>
    rangeFactorization_surjective.denseRange.dense_image hind.continuous (hd n)
  refine ((dense_iInter_of_isOpen (fun n => hopen _ (ho n)) hd').preimage hopen).mono
    fun J hJ => mem_iInter.2 fun n => ?_
  obtain ⟨J', hJ', he⟩ := mem_iInter.1 hJ n
  exact ((hind.inseparable_iff).1 (Inseparable.of_eq he)).mem_open_iff (ho n) |>.1 hJ'

/-- The same for two countable families of spaces of continuous functions. -/
theorem baireSpace_of_isInducing_pi_prod {Q ι κ : Type*} [TopologicalSpace Q] [Countable ι]
    [Countable κ] {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)]
    {B' : κ → Type*} [∀ i, TopologicalSpace (B' i)] [∀ i, CompactSpace (B' i)] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, CompleteSpace (G i)] {G' : κ → Type*}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, CompleteSpace (G' i)]
    (Φ : Q → (∀ i, C(B i, G i)) × ∀ i, C(B' i, G' i)) (hΦ : Topology.IsInducing Φ)
    (hlim : ∀ (F : ℕ → Q) (g : (∀ i, C(B i, G i)) × ∀ i, C(B' i, G' i)),
      Tendsto (fun n => Φ (F n)) atTop (𝓝 g) → ∃ J, Φ J = g) : BaireSpace Q :=
  baireSpace_of_isInducing_closed Φ hΦ <| isClosed_of_closure_subset fun g hg => by
    obtain ⟨u, hu, hug⟩ := mem_closure_iff_seq_limit.1 hg
    choose F hF using hu
    exact hlim F g (hug.congr fun n => (hF n).symm)

/-- **Pairs of smooth paths** with values in closed sets, in a relation closed under pointwise
limits, form a Baire space. -/
theorem baireSpace_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X] [TopologicalSpace X'] [ChartedSpace E X']
    [IsManifold 𝓘(ℝ, E) ∞ X'] [CompactSpace X'] {A : ℝ → X → Set (E →L[ℝ] E)}
    {A' : ℝ → X' → Set (E →L[ℝ] E)} {Q : Set (Family E X)} {Q' : Set (Family E X')}
    (hQ : Q = smoothPaths E A) (hQ' : Q' = smoothPaths E A')
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (A s x))
    (hA' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (A' s x))
    {R : Family E X → Family E X' → Prop}
    (hR : ∀ (F : ℕ → Family E X) (F' : ℕ → Family E X') (J : Family E X) (J' : Family E X'),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
        Tendsto (fun n => (F n s x : E →L[ℝ] E)) atTop (𝓝 (J s x : E →L[ℝ] E))) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
        Tendsto (fun n => (F' n s x : E →L[ℝ] E)) atTop (𝓝 (J' s x : E →L[ℝ] E))) →
      (∀ n, R (F n) (F' n)) → R J J') :
    BaireSpace {p : Q × Q' // R p.1 p.2} := by
  subst hQ hQ'
  obtain ⟨t, r, hr, hcov⟩ := exists_finite_cover (E := E) (X := X)
  obtain ⟨t', r', hr', hcov'⟩ := exists_finite_cover (E := E) (X := X')
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ∀ i : ↥(t : Set X) × ℕ, CompactSpace
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _) :=
    fun i => isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have : ∀ i : ↥(t' : Set X') × ℕ, CompactSpace
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X') i.1) (r' i.1) : Set _) :=
    fun i => isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  let Φ := fun (J : smoothPaths E A) (i : ↥(t : Set X) × ℕ) =>
    (⟨_, continuousOn_iff_continuous_domRestrict.1
      (continuousOn_coeffDeriv J (hr i.1 i.1.2) i.2)⟩ :
      C(Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1),
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E)))
  let Φ' := fun (J : smoothPaths E A') (i : ↥(t' : Set X') × ℕ) =>
    (⟨_, continuousOn_iff_continuous_domRestrict.1
      (continuousOn_coeffDeriv J (hr' i.1 i.1.2) i.2)⟩ :
      C(Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X') i.1) (r' i.1),
        ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E)))
  have hI : Topology.IsInducing Φ := isInducing_coeffDeriv (t := (t : Set X)) hr hcov
  have hI' : Topology.IsInducing Φ' := isInducing_coeffDeriv (t := (t' : Set X')) hr' hcov'
  refine baireSpace_of_isInducing_pi_prod
    (B := fun i : ↥(t : Set X) × ℕ =>
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _))
    (B' := fun i : ↥(t' : Set X') × ℕ =>
      (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X') i.1) (r' i.1) : Set _))
    (G := fun i : ↥(t : Set X) × ℕ =>
      ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))
    (G' := fun i : ↥(t' : Set X') × ℕ =>
      ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))
    (fun p : {p : smoothPaths E A × smoothPaths E A' // R p.1 p.2} => (Φ p.1.1, Φ' p.1.2))
    ((hI.prodMap hI').comp Topology.IsInducing.subtypeVal) fun F g hg => ?_
  have hG : Tendsto (fun n => Φ (F n).1.1) atTop (𝓝 g.1) := (continuous_fst.tendsto g).comp hg
  have hG' : Tendsto (fun n => Φ' (F n).1.2) atTop (𝓝 g.2) := (continuous_snd.tendsto g).comp hg
  obtain ⟨J, hJs, hJ, hJp⟩ := exists_limit_of_cauchy hcov (F := fun n => (F n).1.1.1)
    (fun n => (F n).1.1.2.1) fun x hx j u hu => by
      have h1 := ((tendsto_pi_iff_tendstoUniformly (B := fun i : ↥(t : Set X) × ℕ =>
        (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _))
        (G := fun i : ↥(t : Set X) × ℕ =>
          ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))).1 hG
            (⟨x, hx⟩, j)).tendstoUniformlyOn
        (s := univ) |>.uniformCauchySeqOn u hu
      exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
  obtain ⟨J', hJs', hJ', hJp'⟩ := exists_limit_of_cauchy hcov' (F := fun n => (F n).1.2.1)
    (fun n => (F n).1.2.2.1) fun x hx j u hu => by
      have h1 := ((tendsto_pi_iff_tendstoUniformly (B := fun i : ↥(t' : Set X') × ℕ =>
        (Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X') i.1) (r' i.1) : Set _))
        (G := fun i : ↥(t' : Set X') × ℕ =>
          ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))).1 hG'
            (⟨x, hx⟩, j)).tendstoUniformlyOn
        (s := univ) |>.uniformCauchySeqOn u hu
      exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
  let K : smoothPaths E A := ⟨J, hJs, fun s hs x => (hA s hs x).mem_of_tendsto (hJp s hs x)
    (Eventually.of_forall fun n => (F n).1.1.2.2 s hs x)⟩
  let K' : smoothPaths E A' := ⟨J', hJs', fun s hs x => (hA' s hs x).mem_of_tendsto (hJp' s hs x)
    (Eventually.of_forall fun n => (F n).1.2.2.2 s hs x)⟩
  exact ⟨⟨(K, K'), hR _ _ _ _ hJp hJp' fun n => (F n).2⟩, Prod.ext
    (tendsto_nhds_unique ((hI.continuous.tendsto K).comp (tendsto_subtype_rng.2 hJ)) hG)
    (tendsto_nhds_unique ((hI'.continuous.tendsto K').comp (tendsto_subtype_rng.2 hJ')) hG')⟩

end FloerAnalysis.PathSpace

namespace BorderedFloer

open FloerAnalysis FloerAnalysis.Scaling

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {f : OpenPartialHomeomorph H.Surface H'.Surface} {V : Set H.Surface} {C : Set H.Surface}

/-- Agreement read backwards. -/
theorem SplitMap.agree_symm (hf : SplitMap f V) (hCs : C ⊆ f.source) {J : H.StructureFamily}
    {J' : H'.StructureFamily} (h : StructuresAgreeOn f C J J') :
    StructuresAgreeOn (H := H') (H' := H) f.symm (f '' C) J' J := by
  rintro s hs _ ⟨a, ha, rfl⟩ w
  show derivAt f.symm (f a) (modelMap (J' s (f a)) w) =
    modelMap (J s (f.symm (f a))) (derivAt f.symm (f a) w)
  have has := hCs ha
  have hw : derivAt f a (derivAt f.symm (f a) w) = w := by
    have := ContinuousLinearMap.ext_iff.1 (hf.derivAt_mul_symm (f.map_source has)) w
    rwa [f.left_inv has] at this
  rw [f.left_inv has]
  conv_lhs => rw [← hw]
  rw [← show derivAt f a (modelMap (J s a) (derivAt f.symm (f a) w)) =
    modelMap (J' s (f a)) (derivAt f a (derivAt f.symm (f a) w)) from h s hs a ha _]
  exact ContinuousLinearMap.ext_iff.1 (hf.derivAt_symm_mul has) _

/-- An agreeing structure has the pushed values. -/
theorem SplitMap.push_eq_of_agree (hf : SplitMap f V) (hCs : C ⊆ f.source)
    {J : H.StructureFamily} {J' : H'.StructureFamily} (h : StructuresAgreeOn f C J J') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {b : H'.Surface} (hb : b ∈ f '' C) :
    modelMap (pushAlong f J s b) = modelMap (J' s b) := by
  obtain ⟨a, ha, rfl⟩ := hb
  have has := hCs ha
  have hD := hf.derivAt_mul_symm (f.map_source has)
  rw [f.left_inv has] at hD
  refine ContinuousLinearMap.ext fun w => ?_
  show (derivAt f (f.symm (f a)) * modelMap (J s (f.symm (f a))) * derivAt f.symm (f a)) w = _
  rw [f.left_inv has]
  refine (h s hs a ha (derivAt f.symm (f a) w)).trans ?_
  exact congrArg (modelMap (J' s (f a))) (ContinuousLinearMap.ext_iff.1 hD w)

/-- Through every agreeing pair runs a continuous family of agreeing pairs over the structures of
the first diagram. -/
theorem exists_section (hf : SplitMap f V) (hC : IsCompact C) (hCs : C ⊆ f.source)
    {V' : Set H'.Surface} (hV : V' = f '' V) (J₀ : H.structuresSplitOver V)
    (J₀' : H'.structuresSplitOver V') (h : StructuresAgreeOn f C J₀.1 J₀'.1) :
    ∃ σ : H.structuresSplitOver V → H'.structuresSplitOver V',
      Continuous σ ∧ σ J₀ = J₀' ∧ ∀ J, StructuresAgreeOn f C J.1 (σ J).1 := by
  subst hV
  obtain ⟨ρ, hρ⟩ := exists_isCutoff hC hCs
  have hA := hf.isTargetStructure_push J₀.2
  refine ⟨_, continuous_liftStructure hf hρ J₀'.2 hA, Subtype.ext ?_, fun J =>
    structuresAgreeOn_lift hf hρ hA J.2 hCs fun s hs b hb => hf.push_eq_of_agree hCs h hs hb⟩
  funext s b
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · refine (liftStructure_of_mem _ _ _ _ _ hs).trans ?_
    by_cases hb : b ∈ tsupport ρ
    · exact transferStructure_self (isPositiveStructure_of_mem J₀'.2 hs b)
        (hA.positive s hs b (hρ.support hb))
    · rw [image_eq_zero_of_notMem_tsupport hb]
      exact transferStructure_zero (isPositiveStructure_of_mem J₀'.2 hs b)
  · exact if_neg hs

/-- The preimage of a dense set of structures of the first diagram is dense among the pairs. -/
theorem dense_preimage_fst (hf : SplitMap f V) (hC : IsCompact C) (hCs : C ⊆ f.source)
    {V' : Set H'.Surface} (hV : V' = f '' V) {G : Set (H.structuresSplitOver V)} (hG : Dense G) :
    Dense ((fun p : {p : H.structuresSplitOver V × H'.structuresSplitOver V' //
      StructuresAgreeOn f C p.1.1 p.2.1} => p.1.1) ⁻¹' G) := by
  refine dense_iff_inter_open.2 fun U hU ⟨p, hp⟩ => ?_
  obtain ⟨σ, hσ, hσ0, hσa⟩ := exists_section hf hC hCs hV p.1.1 p.1.2 p.2
  have hι : Continuous fun J => (⟨(J, σ J), hσa J⟩ : {p : H.structuresSplitOver V ×
      H'.structuresSplitOver V' // StructuresAgreeOn f C p.1.1 p.2.1}) :=
    (continuous_id.prodMk hσ).subtype_mk hσa
  obtain ⟨J, hJU, hJG⟩ := hG.inter_open_nonempty _ (hU.preimage hι) ⟨p.1.1, by
    simpa [hσ0] using hp⟩
  exact ⟨_, hJU, hJG⟩

/-- **Generic agreeing pairs.**  Two dense `G_δ` sets of structures contain an agreeing pair. -/
theorem exists_agree_of_dense (hf : SplitMap f V) (hC : IsCompact C) (hCs : C ⊆ f.source)
    {G : Set (H.structuresSplitOver V)} (hG : IsGδ G) (hGd : Dense G)
    {G' : Set (H'.structuresSplitOver (f '' V))} (hG' : IsGδ G') (hGd' : Dense G') :
    ∃ J ∈ G, ∃ J' ∈ G', StructuresAgreeOn f C J.1 J'.1 := by
  set P := {p : H.structuresSplitOver V × H'.structuresSplitOver (f '' V) //
    StructuresAgreeOn f C p.1.1 p.2.1}
  have hcl : ∀ L : ℂ, Continuous fun T : ℂ →L[ℝ] ℂ => T L := fun L =>
    (ContinuousLinearMap.apply ℝ ℂ L).continuous
  have : BaireSpace P := PathSpace.baireSpace_pairs
    (R := fun J J' => StructuresAgreeOn f C J J')
    (structuresSplitOver_eq_smoothPaths H V) (structuresSplitOver_eq_smoothPaths H' (f '' V))
    (fun s _ a => isClosed_splitStructureValues H V s a)
    (fun s _ a => isClosed_splitStructureValues H' (f '' V) s a)
    fun F F' J J' hJ hJ' hn s hs a ha v => by
      have h1 : Tendsto (fun n => derivAt f a (modelMap (F n s a) v)) atTop
          (𝓝 (derivAt f a (modelMap (J s a) v))) :=
        ((derivAt f a).continuous.tendsto _).comp (((hcl v).tendsto _).comp (hJ s hs a))
      have h2 : Tendsto (fun n => modelMap (F' n s (f a)) (derivAt f a v)) atTop
          (𝓝 (modelMap (J' s (f a)) (derivAt f a v))) :=
        ((hcl _).tendsto _).comp (hJ' s hs (f a))
      exact tendsto_nhds_unique (X := ℂ) h1 (h2.congr fun n => (hn n s hs a ha v).symm)
  have : Nonempty P := by
    obtain ⟨J⟩ := nonempty_structuresSplitOver H V
    obtain ⟨B⟩ := nonempty_structuresSplitOver H' (f '' V)
    obtain ⟨ρ, hρ⟩ := exists_isCutoff hC hCs
    have hA := isTargetStructure_of_mem B.2
    exact ⟨⟨(J, ⟨_, liftStructure_mem hf hρ B.2 hA J.2⟩),
      structuresAgreeOn_lift hf hρ hA J.2 hCs fun _ _ _ _ => rfl⟩⟩
  have hd₁ : Dense ((fun p : P => p.1.1) ⁻¹' G) := dense_preimage_fst hf hC hCs rfl hGd
  have hd₂ : Dense ((fun p : P => p.1.2) ⁻¹' G') := by
    have hV : V = f.symm '' (f '' V) := (f.symm_image_image_of_subset_source hf.subset).symm
    have hsymm : ∀ (J : H.StructureFamily) (J' : H'.StructureFamily),
        StructuresAgreeOn f C J J' ↔
          StructuresAgreeOn (H := H') (H' := H) f.symm (f '' C) J' J := by
      refine fun J J' => ⟨hf.agree_symm hCs, fun h => ?_⟩
      have h' := hf.symm.agree_symm (C := f '' C) (image_subset_iff.2 fun a ha =>
        f.map_source (hCs ha)) h
      rwa [show f.symm '' (f '' C) = C from
        f.toPartialEquiv.symm_image_image_of_subset_source hCs] at h'
    let Φ : P ≃ₜ {p : H'.structuresSplitOver (f '' V) × H.structuresSplitOver V //
        StructuresAgreeOn (H := H') (H' := H) f.symm (f '' C) p.1.1 p.2.1} :=
      (Homeomorph.prodComm _ _).subtype fun p => hsymm p.1.1 p.2.1
    exact (dense_preimage_fst hf.symm (hC.image_of_continuousOn (f.continuousOn.mono hCs))
      (image_subset_iff.2 fun a ha => f.map_source (hCs ha)) hV hGd').preimage Φ.isOpenMap
  obtain ⟨p, hp, hp'⟩ := ((hd₁.inter_of_Gδ (hG.preimage (by fun_prop))
    (hG'.preimage (by fun_prop)) hd₂)).nonempty
  exact ⟨_, hp, _, hp', p.2⟩

end BorderedFloer
