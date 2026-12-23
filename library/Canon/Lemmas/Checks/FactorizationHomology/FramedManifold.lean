/-
Framed manifolds in the sense of Mathlib are framed manifolds.
-/
import Canon.FactorizationHomology.FramedManifold
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Checks.Manifold.WhitneyEmbedding

/-!
# Every framed manifold embeds

A framed `n`-manifold is presented in the library as a framed submanifold of some `ℝ^r × ℝ^n`.
By Whitney's theorem nothing is lost: a σ-compact Hausdorff smooth `n`-manifold with a
trivialisation of its tangent bundle has a closed embedding that carries it, with its framing, to
a framed manifold of the library.
-/

open Set Filter Topology Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Checks

section Image

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tangent spaces of the image of an embedding are the images of the differentials. -/
theorem tangentSpace_range [BoundarylessManifold I M] {e : M → E} (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x)) (x : M) :
    tangentSpace (range e) (e x) = (mfderiv I 𝓘(ℝ, E) e x).toLinearMap.range := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨v, rfl⟩
    refine mem_tangentSpace_iff.2 fun c F ⟨hF, _, U, hU, hxU, hM⟩ => ?_
    have h0 : F ∘ e =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy
      exact (hM.subset ⟨mem_range_self y, hy⟩).1
    have h1 := h0.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Fin c → ℝ))
    rw [mfderiv_const, mfderiv_comp x (hF.contMDiff.mdifferentiable (by simp) _)
      (he.mdifferentiable (by simp) x), mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 v
  · exact (LinearMap.finrank_range_of_inj (hd x)).trans (finrank_tangentSpace
      (isSubmanifold_range_of_isClosedEmbedding he hemb hd) (mem_range_self x)).symm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {φ : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] W}

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E] in
/-- A closed embedding carries the frames of a framed manifold to a family of frames that is
itself a closed embedding. -/
theorem isClosedEmbedding_frame {e : M → E} (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x))
    (hφ : IsHomeomorph fun p : TangentBundle I M => ((p.1, φ p.1 p.2) : M × W)) :
    IsClosedEmbedding fun q : M × W =>
      ((e q.1, mfderiv I 𝓘(ℝ, E) e q.1 ((φ q.1).symm q.2)) : E × E) := by
  have hF : Continuous fun q : M × W =>
      ((e q.1, mfderiv I 𝓘(ℝ, E) e q.1 ((φ q.1).symm q.2)) : E × E) := by
    refine hφ.isQuotientMap.continuous_iff.2 ?_
    refine ((he.continuous.comp (FiberBundle.continuous_proj E₀ (TangentSpace I))).prodMk
      ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ, E)).continuous.comp
        (he.continuous_tangentMap (by simp)))).congr fun p => ?_
    exact Prod.ext rfl (congrArg (mfderiv I 𝓘(ℝ, E) e p.1) ((φ p.1).symm_apply_apply p.2).symm)
  refine .of_continuous_injective_isClosedMap hF ?_ (IsProperMap.isClosedMap
    (isProperMap_iff_isCompact_preimage.2 ⟨hF, fun C hC => ?_⟩))
  · rintro ⟨x, w⟩ ⟨x', w'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl := hemb.injective h1
    exact Prod.ext rfl ((φ x).symm.injective (hd x h2))
  · -- over a compact set the frames are bounded below
    have hK := hemb.isCompact_preimage (hC.image continuous_fst)
    obtain ⟨c, hc, hcF⟩ := (hK.prod (isCompact_sphere (0 : W) 1)).exists_forall_le'
      (continuous_snd.comp hF).norm.continuousOn (a := 0) fun q hq => norm_pos_iff.2 fun h0 => by
        have h1 : q.2 = 0 := (φ q.1).symm.map_eq_zero_iff.1
          ((injective_iff_map_eq_zero _).1 (hd q.1) _ h0)
        simpa [h1] using hq.2
    obtain ⟨R, hR⟩ := (hC.image continuous_snd).isBounded.exists_norm_le
    refine (hK.prod (isCompact_closedBall (0 : W) (R / c))).of_isClosed_subset
      (hC.isClosed.preimage hF) fun q hq => ⟨⟨_, hq, rfl⟩, ?_⟩
    have h1 := hR _ ⟨_, hq, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    rcases eq_or_ne q.2 0 with h0 | h0
    · rw [h0, norm_zero, zero_mul]
      exact (norm_nonneg _).trans h1
    · let v : M → W → E := fun x w => mfderiv I 𝓘(ℝ, E) e x ((φ x).symm w)
      have h2 : c ≤ ‖v q.1 (‖q.2‖⁻¹ • q.2)‖ :=
        hcF (q.1, ‖q.2‖⁻¹ • q.2) ⟨⟨_, hq, rfl⟩, by simp [norm_smul, h0]⟩
      have h3 : v q.1 (‖q.2‖⁻¹ • q.2) = ‖q.2‖⁻¹ • v q.1 q.2 := by
        simp only [v, map_smul]
        rfl
      rw [h3, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 h0),
        mul_comm] at h2
      exact h2.trans h1

/-- A closed embedding carries a framing of a manifold to a framing of its image. -/
theorem exists_framing_range [BoundarylessManifold I M] {e : M → E} (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : IsClosedEmbedding e) (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x))
    (hφ : IsHomeomorph fun p : TangentBundle I M => ((p.1, φ p.1 p.2) : M × W)) :
    ∃ ψ : ∀ y : range e, tangentSpace (range e) (y : E) ≃ₗ[ℝ] W,
      IsHomeomorph (fun p : {p : range e × E // p.2 ∈ tangentSpace (range e) (p.1 : E)} =>
        ((p.1.1, ψ p.1.1 ⟨p.1.2, p.2⟩) : range e × W)) ∧
      ∀ x (w : W), ((ψ ⟨e x, mem_range_self x⟩).symm w : E) =
        mfderiv I 𝓘(ℝ, E) e x ((φ x).symm w) := by
  let h : M ≃ₜ range e := hemb.isEmbedding.toHomeomorph
  let D : M → E₀ →ₗ[ℝ] E := fun x => (mfderiv I 𝓘(ℝ, E) e x).toLinearMap
  have hT : ∀ y : range e, tangentSpace (range e) (y : E) = (D (h.symm y)).range := fun y => by
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.symm_apply_apply]
    exact tangentSpace_range he hemb hd x
  let ψ : ∀ y : range e, tangentSpace (range e) (y : E) ≃ₗ[ℝ] W := fun y =>
    (LinearEquiv.ofEq _ _ (hT y)).trans
      ((LinearEquiv.ofInjective (D (h.symm y)) (hd (h.symm y))).symm.trans (φ (h.symm y)))
  have hψ : ∀ y w, ((ψ y).symm w : E) = D (h.symm y) ((φ (h.symm y)).symm w) := fun y w => rfl
  have hF := isClosedEmbedding_frame he hemb hd hφ
  refine ⟨ψ, isHomeomorph_iff_exists_inverse.2 ⟨?_, fun q => ⟨(q.1, (ψ q.1).symm q.2),
    ((ψ q.1).symm q.2).2⟩, fun p => ?_, fun q => ?_, ?_⟩, fun x w => ?_⟩
  · have h1 : Continuous fun p : {p : range e × E // p.2 ∈ tangentSpace (range e) (p.1 : E)} =>
        ((h.symm p.1.1, ψ p.1.1 ⟨p.1.2, p.2⟩) : M × W) := by
      refine hF.isInducing.continuous_iff.2 (((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).congr fun p => Prod.ext ?_ ?_)
      · exact congrArg Subtype.val (h.apply_symm_apply p.1.1).symm
      · exact (congrArg Subtype.val ((ψ p.1.1).symm_apply_apply ⟨p.1.2, p.2⟩)).symm
    exact (continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp h1)
  · exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((ψ p.1.1).symm_apply_apply _)))
  · exact Prod.ext rfl ((ψ q.1).apply_symm_apply q.2)
  · exact (continuous_fst.prodMk (continuous_snd.comp (hF.continuous.comp
      ((h.symm.continuous.comp continuous_fst).prodMk continuous_snd)))).subtype_mk _
  · exact congrArg (fun z => D z ((φ z).symm w)) (h.symm_apply_apply x)

end Image

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Every σ-compact Hausdorff smooth `n`-manifold with a trivialisation `φ` of its tangent bundle is
a framed manifold: some closed embedding in an `ℝ^r × ℝ^n` carries it, with its framing, to one. -/
theorem exists_framedManifold (φ : ∀ x : M, TangentSpace (𝓡 n) x ≃ₗ[ℝ] (Fin n → ℝ))
    (hφ : IsHomeomorph fun p : TangentBundle (𝓡 n) M => ((p.1, φ p.1 p.2) : M × (Fin n → ℝ))) :
    ∃ (r : ℕ) (e : M → (Fin r → ℝ) × (Fin n → ℝ)) (N : FramedManifold n),
      ContMDiff (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ e ∧ IsClosedEmbedding e ∧
        N.graph = {g | ∃ (x : M) (v : TangentSpace (𝓡 n) x), g = (toInf r n (e x),
          toInf r n (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) e x v), φ x v)} := by
  obtain ⟨r, e₀, he₀, hemb₀, hd₀⟩ :=
    Checks.WhitneyEmbedding.exists_embedding_euclidean_of_sigmaCompact (𝓡 n) M
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.inl ℝ _ _).comp (EuclideanSpace.equiv (Fin r) ℝ : _ →L[ℝ] (Fin r → ℝ))
  have hL : Injective L := fun x y h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  have he : ContMDiff (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (L ∘ e₀) :=
    L.contDiff.contMDiff.comp he₀
  have hemb : IsClosedEmbedding (L ∘ e₀) :=
    (L.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).comp hemb₀
  have hL₀ := (injective_iff_map_eq_zero L).1 hL
  have hd : ∀ x, Injective (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (L ∘ e₀) x) := fun x =>
    (Checks.WhitneyEmbedding.injOn_comp_and_injective_mfderiv L he₀ hemb₀.injective.injOn
      (fun x _ => hd₀ x) (fun x y h => hL₀ _ h) fun x w h => hL₀ _ h).2 x (mem_univ x)
  obtain ⟨ψ, hψ, hψφ⟩ := exists_framing_range he hemb hd hφ
  refine ⟨r, L ∘ e₀, ⟨_, r, range (L ∘ e₀), ψ, ?_, hψ, rfl⟩, he, hemb, ?_⟩
  · simpa using isSubmanifold_range_of_isClosedEmbedding he hemb hd
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, x, rfl⟩, u, rfl⟩
      have h := (hψφ x (ψ _ u)).symm.trans (congrArg Subtype.val ((ψ _).symm_apply_apply u))
      exact ⟨x, (φ x).symm (ψ _ u), by rw [h, (φ x).apply_symm_apply]⟩
    · rintro _ ⟨x, v, rfl⟩
      have h := hψφ x (φ x v)
      rw [(φ x).symm_apply_apply] at h
      exact ⟨⟨_, x, rfl⟩, (ψ _).symm (φ x v), by rw [h, (ψ _).apply_symm_apply]⟩

end FactorizationHomology.Checks
