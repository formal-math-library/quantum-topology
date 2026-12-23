import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedDefect
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedFieldBlend
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedSmoothing
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingTime
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongFst

/-!
# Embeddings which make a banded family smooth along some of its parameters

Let a banded family over `V₁ × V₂` be smooth along `V₁` over an open set of `V₂`.  Its defect
along a field which is smooth along `V₁` there is smoothed by an operator in the parameter, and the
zeros at a time which is zero near a closed set and one outside the open set are the images of an
embedding of the family: it stays near the closed set and is smooth along `V₁` everywhere.

## Main results

* `isSmoothAlongFst_atTime`: the zeros of a segment at such a time.
* `StrataCoords.IsBanded.exists_embedding_smoothAlongFst`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities.StrataSmoothing

variable {E V₁ V₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- The zeros of a segment at a time depending on the second parameter, one outside a closed set
over which the map is smooth along the fibres and the first parameter, form a family smooth along
the first parameter. -/
theorem isSmoothAlongFst_atTime {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {Bx : Set (T × (V₁ × V₂))} {A : Excision.ParamOperator Bx} {τ : E →L[ℝ] T}
    {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
    (hQ : Product.IsSpectralRetraction O Q) {n : ℕ} {g : E × (V₁ × V₂) → E}
    {W S N M : Set (E × (V₁ × V₂))} {H : Set (V₁ × V₂)}
    {R : Set ((E × (V₁ × V₂)) × (E →L[ℝ] E))}
    (hseg : IsSegmentSmoothing n A τ O Q g W S H R N) {θ : V₂ → I} (hθ : Continuous θ)
    {F : Set V₂} (hF : IsClosed F) (hθF : ∀ s ∉ F, θ s = 1) (hM : IsOpen M)
    (hgM : IsSmoothAlongFibres (fun q : (E × V₁) × V₂ ↦ g (q.1.1, (q.1.2, q.2))) (overSnd M))
    (hnear : ∀ z ∈ segmentZeros A τ Q g N, z.2.1.2 ∈ F → (z.1, z.2.1) ∈ M) :
    IsSmoothAlongFst n {q : E × (V₁ × V₂) | (q.1, (q.2, θ q.2.2)) ∈ segmentZeros A τ Q g N} := by
  let at' : E × (V₁ × V₂) → E × ((V₁ × V₂) × I) := fun q ↦ (q.1, (q.2, θ q.2.2))
  let f : E × (V₁ × V₂) → E := fun q ↦ A.segment τ g (at' q)
  have hFc : IsOpen ((fun q : E × (V₁ × V₂) ↦ q.2.2) ⁻¹' Fᶜ) :=
    hF.isOpen_compl.preimage continuous_snd.snd
  let N' : Set (E × (V₁ × V₂)) := N ∩ ((fun q ↦ q.2.2) ⁻¹' Fᶜ ∪ M)
  have hN' : IsOpen N' := hseg.isOpen.inter (hFc.union hM)
  have hf : IsSmoothAlongFibres f N' := (hseg.smooth.pullback (g := fun v ↦ (v, θ v.2))
    (continuous_id.prodMk (hθ.comp continuous_snd))).mono fun q hq ↦ hq.1
  let M' : Set (E × (V₁ × V₂)) := N' ∩ fibreJet f ⁻¹' regularJets n O Q
  have hM' : IsOpen M' := (continuousOn_fibreJet hN' hf).isOpen_inter_preimage hN'
    (isOpen_regularJets hQ.isOpen hQ.contDiffOn hQ.isIdempotentElem)
  have hset : {q : E × (V₁ × V₂) | at' q ∈ segmentZeros A τ Q g N} =
      {q ∈ M' | eqMap Q (fibreJet f q) = 0} := by
    refine Set.ext fun q ↦ ⟨fun hq ↦ ⟨⟨⟨hq.1, ?_⟩, hseg.regular _ hq⟩, hq.2⟩,
      fun hq ↦ ⟨hq.1.1.1, hq.2⟩⟩
    by_cases h : q.2.2 ∈ F
    · exact Or.inr (hnear _ hq h)
    · exact Or.inl h
  show IsSmoothAlongFst n {q : E × (V₁ × V₂) | at' q ∈ segmentZeros A τ Q g N}
  rw [hset]
  refine isSmoothAlongFst_eqMap hQ.isOpen hQ.contDiffOn hQ.isIdempotentElem hM'
    (hf.mono inter_subset_left) ?_ fun q hq ↦ hq.2
  -- smoothness along the fibres and the first parameter
  let π : (E × V₁) × V₂ → E × (V₁ × V₂) := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hπ : ContDiff ℝ ∞ π := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hA : IsSmoothAlongFibres (fun q ↦ A.apply τ g (π q)) (overSnd N) :=
    isSmoothAlongFibres_of_contDiffOn (isOpen_overSnd hseg.isOpen)
      (hseg.contDiffOn.comp hπ.contDiffOn fun q hq ↦ hq)
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  by_cases hs : q.2 ∈ F
  · have hqM : π q ∈ M := hq.1.2.resolve_left fun h ↦ h hs
    have hU : IsOpen (overSnd (N ∩ M)) := isOpen_overSnd (hseg.isOpen.inter hM)
    have hg' := hgM.mono (fun x hx ↦ hx.2 : overSnd (N ∩ M) ⊆ overSnd M)
    have hA' := hA.mono (fun x hx ↦ hx.1 : overSnd (N ∩ M) ⊆ overSnd N)
    have ht : IsSmoothAlongFibres (fun x : (E × V₁) × V₂ ↦ (θ x.2 : ℝ)) (overSnd (N ∩ M)) :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : (E × V₁) × ℝ ↦ x.2) contDiff_snd
        (continuous_subtype_val.comp hθ) _
    exact ⟨_, hU, ⟨hq.1.1, hqM⟩, (hg'.add (isSmoothAlongFibres_smul hU ht
      (hA'.add (hg'.comp_left (-ContinuousLinearMap.id ℝ E))))).congr hU fun x _ ↦ by
        simp [f, at', π, Excision.ParamOperator.segment, sub_eq_add_neg]⟩
  · have hU : IsOpen (overSnd (N ∩ (fun q ↦ q.2.2) ⁻¹' Fᶜ)) :=
      isOpen_overSnd (hseg.isOpen.inter hFc)
    exact ⟨_, hU, ⟨hq.1.1, hs⟩,
      (hA.mono fun x hx ↦ hx.1).congr hU fun x hx ↦ by
        simp [f, at', π, Excision.ParamOperator.segment, hθF x.2 hx.2]⟩

namespace StrataCoords

variable [FiniteDimensional ℝ V₂] {k : ℕ} {B : StrataCoords E k} {d : Fin (k + 1) → ℕ}
  {S : Fin (k + 1) → Set (E × (V₁ × V₂))} {D : Set (V₁ × V₂)} {ε : V₁ × V₂ → ℝ} {U H : Set V₂}

/-- **Embeddings smooth along the first parameter.** A banded family over `V₁ × V₂` with a banded
field over an open set `U` of `V₂` along which all defects are smooth along `V₁` has an embedding
into its own coordinates which is the identity near a closed set in `U` and whose images are
smooth along `V₁`. -/
theorem IsBanded.exists_embedding_smoothAlongFst (hS : B.IsBanded d S D ε) (hU : IsOpen U)
    (hH : IsClosed H) (hHU : H ⊆ U) {w₀ : V₁ × V₂ → ℝ}
    (hw₀ : ContinuousOn w₀ (D ∩ Prod.snd ⁻¹' U))
    (hw₀0 : ∀ s ∈ D ∩ Prod.snd ⁻¹' U, 0 < w₀ s)
    {C₀ : Fin (k + 1) → E × (V₁ × V₂) → E →L[ℝ] E} {W₀ : Fin (k + 1) → Set (E × (V₁ × V₂))}
    (hC₀ : B.IsBandedField ∅ (fun j ↦ S j ∩ Prod.snd ⁻¹' (D ∩ Prod.snd ⁻¹' U))
      (fun q ↦ w₀ q.2) C₀ W₀)
    (hdef : ∀ (O : Set V₂), IsOpen O → O ⊆ U → ∀ j C g W',
      IsFieldDefect ∅ (S j) C g W' → (∀ q ∈ S j, q.2.2 ∈ O → C q = C₀ j q) →
        ∃ M, IsOpen M ∧ (∀ q ∈ S j, q.2.2 ∈ O → q ∈ M) ∧
          IsSmoothAlongFibres (fun q : (E × V₁) × V₂ ↦ g (q.1.1, (q.1.2, q.2))) (overSnd M)) :
    ∃ (w : V₁ × V₂ → ℝ) (G : Fin (k + 1) → E × (V₁ × V₂) → E),
      B.IsBandedEmbedding B S D w G ∧ (∀ s ∈ D, w s ≤ ε s) ∧
      (∃ O, IsOpen O ∧ H ⊆ O ∧ ∀ j, ∀ q ∈ S j, q.2.2 ∈ O → G j q = q.1) ∧
      ∀ j, IsSmoothAlongFst (d j) (embImage G S j) := by
  have := FiniteDimensional.proper ℝ (V₁ × V₂)
  obtain ⟨O₂, hO₂, hHO₂, hO₂U⟩ := normal_exists_closure_subset hH hU hHU
  obtain ⟨O₁, hO₁, hHO₁, hO₁O₂⟩ := normal_exists_closure_subset hH hO₂ hHO₂
  obtain ⟨O₀, hO₀, hHO₀, hO₀O₁⟩ := normal_exists_closure_subset hH hO₁ hHO₁
  obtain ⟨θ₀, hθ0, hθ1, hθI⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hO₁.isClosed_compl (disjoint_compl_right_iff_subset.2 hO₀O₁)
  let θ : V₂ → I := fun s ↦ ⟨θ₀ s, hθI s⟩
  have hθ : Continuous θ := θ₀.continuous.subtype_mk _
  have hθone : ∀ s ∉ closure O₁, θ s = 1 := fun s hs ↦
    Subtype.ext (hθ1 fun h ↦ hs (subset_closure h))
  obtain ⟨w, C, W, hw, hw0, hwε, hC, hCeq⟩ := hS.exists_bandedField_extend continuous_snd hU
    isClosed_closure hO₂U hw₀ hw₀0 hC₀
  -- the defect, in half the width
  have hSw : B.IsBanded d S D w := hS.mono_width hw hw0 hwε
  obtain ⟨g, W', hg, hgC⟩ := exists_bandedDefect B hSw.toIsBandedStrata (Γ := ∅)
    (fun _ h ↦ h.elim) hSw.isWidthOn (fun _ _ ↦ le_rfl) hC
  let w' : V₁ × V₂ → ℝ := fun s ↦ w s / 2
  have hg' : B.IsBandedDefect ∅ S (fun q ↦ w' q.2) g W' := hg
  have hw'0 : ∀ s ∈ D, 0 < w' s := fun s hs ↦ half_pos (hw0 s hs)
  have hw'ε : ∀ s ∈ D, w' s ≤ ε s := fun s hs ↦
    (half_le_self (hw0 s hs).le).trans (hwε s hs)
  choose M hM hSM hgM using fun j ↦ hdef O₂ hO₂ (subset_closure.trans hO₂U) j (C j) (g j) (W' j)
    (hgC j) fun q hq h ↦ hCeq j q hq (subset_closure h)
  choose R hR hSR hRinj using fun j ↦ exists_isOpen_injOn_tangent (hg.isOpen j)
    (hg.controlled j).smooth (hg.subset j) (hg.ker_eq j)
  -- the smoothing
  let τ : E →L[ℝ] Fin 0 → ℝ := 0
  let Bx : Set ((Fin 0 → ℝ) × (V₁ × V₂)) := univ ×ˢ D
  have hpre : (fun q : E × (V₁ × V₂) ↦ (τ q.1, q.2)) ⁻¹' Bx = Prod.snd ⁻¹' D := by
    ext q
    simp [τ, Bx]
  obtain ⟨A, O, Q, N, hQ, hseg, hZ, hZc, hnear⟩ := hg'.exists_smoothing (B := B) (Bx := Bx)
    (τ := τ) (ε := fun q ↦ ε q.2) (isOpen_univ.prod hS.isOpen_dom)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (hpre ▸ hS.toIsBandedStrata)
    (fun j K hK hKc ↦ by
      convert hS.compact j (Prod.snd '' K) (fun s ⟨x, hx, hxs⟩ ↦ hxs ▸ (hK hx).2)
        (hKc.image continuous_snd) using 1
      refine Set.ext fun q ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, rfl⟩, ?_⟩
      rintro ⟨x, hx, hxq⟩
      show (τ q.1, q.2) ∈ K
      rwa [show ((τ q.1, q.2) : (Fin 0 → ℝ) × (V₁ × V₂)) = x from
        Prod.ext (Subsingleton.elim _ _) hxq.symm])
    (hpre ▸ ((hw.div_const 2).comp continuousOn_snd fun _ hq ↦ hq))
    (fun q hq ↦ hw'0 _ hq.2) (fun q hq ↦ hw'ε _ hq.2) isClosed_empty (fun _ h ↦ h.elim)
    (G₀ := fun j ↦ {x | x.1.2.2 ∉ closure O₁ ∨ (x.2, x.1.2) ∈ M j})
    (fun j ↦ (isClosed_closure.isOpen_compl.preimage continuous_fst.snd.snd).union
      ((hM j).preimage (continuous_snd.prodMk continuous_fst.snd)))
    (fun j p hp ↦ or_iff_not_imp_left.2 fun h ↦ hSM j p hp (hO₁O₂ (not_not.1 h)))
    hR hSR
  let Z := fun j ↦ segmentZeros A τ Q (g j) (N j)
  have hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W' j := fun j z hz ↦ (hseg j).subset_dom hz.1
  have hfoot : ∀ j, IsFootFamily (d j) (S j) (g j) (W' j) (Z j) := fun j ↦
    { submanifold_base := hS.submanifold j
      isOpen := hg.isOpen j
      subset := hg.subset j
      smooth := (hg.controlled j).smooth
      eq_zero := hg.eq_zero j
      foot_mem := hg.foot_mem j
      submanifold := hZ.submanifold j
      compact_over := fun x v hxv ↦ isCompact_over_foot (hg.controlled j).smooth (hmem j)
        (hZc j (({0} : Set (Fin 0 → ℝ)) ×ˢ ({v} ×ˢ (univ : Set I)))
          (fun y hy ↦ ⟨trivial, by
            rw [mem_singleton_iff.1 hy.2.1]
            exact hS.dom j _ hxv⟩)
          (isCompact_singleton.prod (isCompact_singleton.prod isCompact_univ)))
        inter_subset_left fun z hz hzv _ ↦ ⟨hz, rfl, hzv, mem_univ _⟩
      mem := hmem j
      mem_zero_iff := (hseg j).smoothing.mem_zero_iff
      injOn := fun z hz ↦ by
        have hP := (hseg j).smoothing.isIdempotentElem z hz
        rw [← (hseg j).smoothing.range_eq z hz]
        exact (hRinj j _ _ ((hseg j).smoothing.mem z hz).2 hP).2 }
  obtain ⟨G, hG, hGid, hGim⟩ := hg'.exists_embedding_atTime hS (hw.div_const 2) hw'0 hw'ε hZ hfoot
    (θ := fun v : V₁ × V₂ ↦ θ v.2) (hθ.comp continuous_snd)
  refine ⟨_, G, hG, fun s hs ↦ (div_le_self (hw'0 s hs).le (by norm_num)).trans (hw'ε s hs),
    ⟨O₀, hO₀, hHO₀, fun j q hq h ↦ hGid j q hq (Subtype.ext (hθ0 (subset_closure h)))⟩,
    fun j ↦ ?_⟩
  rw [hGim j]
  exact isSmoothAlongFst_atTime hQ (hseg j) hθ isClosed_closure hθone (hM j) (hgM j)
    fun z hz hzF ↦ (hnear j z hz).resolve_left fun h ↦ h hzF

end StrataCoords

end CobordismSingularities.StrataSmoothing
