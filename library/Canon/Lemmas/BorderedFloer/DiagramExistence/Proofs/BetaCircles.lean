/-
The upper circles brought into general position on the middle surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.DiagramCurves
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopBall
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition

/-!
# The β-circles

The circles that run into the saddles above the middle level are moved on the middle surface, by
an isotopy fixing the closed landed disc, to circles transverse to given circles and to the arcs.
They still leave the punctured surface connected, and they miss the chart at the centre.

## Main results

* `BorderedFloer.IsMiddleSurface.exists_betaCircles`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier} [IsEmpty N.carrier] [ChartedSpace ℂ (middleLevel W f c)]
  [RiemannSurface (middleLevel W f c)] {E : OpenPartialHomeomorph (middleLevel W f c) ℂ}
  {n : ℕ} {e : Fin n → Sutured.SlabPoint → W.carrier} {b : Fin n → Circle → W.carrier}

/-- **The β-circles**: the upper circles after an isotopy of the middle level which fixes the
landed disc, transverse to given circles and to the arcs. -/
theorem IsMiddleSurface.exists_betaCircles (S : IsMiddleSurface W f v δ c Θ ψ E)
    (F : IsMiddleFlow W f v δ low high top c v' Θ) (h : IsLanded W f v δ low high c Θ ψ)
    (hs : IsUpperSlabs W f high c Θ e b) {m : ℕ} (A : Fin m → Circle → middleLevel W f c)
    (hA : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i)) :
    ∃ (B : Fin n → Circle → middleLevel W f c)
      (G : unitInterval → {q | f q = c} ≃ₜ {q | f q = c}),
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j) ∧
        Disjoint (range (B j)) E.source) ∧
      (Pairwise fun j j' => Disjoint (range (B j)) (range (B j'))) ∧
      (∀ i j s t, A i s = B j t →
        (conj (HeegaardFloer.velocity (A i) s) * HeegaardFloer.velocity (B j) t).im ≠ 0) ∧
      (∀ p j s t, h.arcCurve F p s = B j t →
        (conj (HeegaardFloer.velocity (h.arcCurve F p) s) *
          HeegaardFloer.velocity (B j) t).im ≠ 0) ∧
      IsConnected ({E.symm 0} ∪ ⋃ j, range (B j))ᶜ ∧
      Continuous (fun x : unitInterval × {q | f q = c} => G x.1 x.2) ∧ (∀ x, G 0 x = x) ∧
      (∀ t (x : {q | f q = c}),
        (x : W.carrier) ∈ column W f δ c Θ c '' fingerSet ψ (closedBall 0 (5 / 8)) →
          G t x = x) ∧
      ∀ j, (Subtype.val '' range (B j) : Set W.carrier) =
        Subtype.val '' (G 1 '' (Subtype.val ⁻¹' range (b j))) := by
  have := F.compactSpace_middleLevel
  have hmem : ∀ {q}, q ∈ ⋃ j, range (b j) → q ∈ middleLevel W f c := fun {q} hq =>
    have hfq : f q = c := (hs.iUnion_range_circle.subset hq).1
    ⟨F.middle_mem_interior hfq, hfq⟩
  choose B₀ hB₀ hB₀s using fun j => S.exists_lift_circle (hs.contMDiff_circle j)
    (hs.injective_circle j) (hs.injective_mfderiv_circle j)
    fun s => hmem (mem_iUnion.2 ⟨j, mem_range_self s⟩)
  have hdis : Pairwise fun i j => Disjoint (range (B₀ i)) (range (B₀ j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨s, hs'⟩ ⟨t, ht⟩ => by
      have h1 : b i s ∈ middleRim e i := hs.range_circle i ▸ mem_range_self s
      have h2 : b j t ∈ middleRim e j := hs.range_circle j ▸ mem_range_self t
      rw [show b j t = b i s by rw [← hB₀ i s, ← hB₀ j t, hs', ht]] at h2
      exact disjoint_left.1 (hs.slabsInBody.disjoint hij) (image_subset_range _ _ h1)
        (image_subset_range _ _ h2)
  set D := levelDisc W f δ c Θ ψ '' closedBall 0 (31 / 32)
  have hD : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn fun u hu =>
    (h.isPositiveFrame_levelDisc F
      (closedBall_subset_ball (by norm_num) hu)).1.continuousAt.continuousWithinAt).isClosed
  set K : Set (middleLevel W f c) := Subtype.val ⁻¹' D
  have hhigh : ∀ {j} {z : middleLevel W f c}, z ∈ range (B₀ j) → (z : W.carrier) ∉ D := by
    rintro j _ ⟨s, rfl⟩ ⟨u, hu, he⟩
    obtain ⟨-, p, hp, hph, hlim⟩ := hs.iUnion_range_circle.subset
      (mem_iUnion.2 ⟨j, mem_range_self (f := b j) s⟩)
    rw [← hB₀ j s, ← he] at hlim
    refine h.disc_high (conj ((11 / 16 : ℝ) • u)) ?_ p hp hph hlim
    rw [Complex.norm_conj, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hu]
  have hsource : E.source ⊆ K := fun z hz =>
    image_mono ball_subset_closedBall (S.mem_source_iff.1 hz)
  have h0 : E.symm 0 ∈ E.source := E.map_target (S.target ▸ mem_ball_self one_pos)
  have hfinger : column W f δ c Θ c '' fingerSet ψ (closedBall 0 (5 / 8)) ⊆ D := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(16 / 11 : ℝ) • conj z, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Complex.norm_conj, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hz]
    · rw [levelDisc, smul_smul, show (11 / 16 : ℝ) * (16 / 11) = 1 by norm_num, one_smul,
        landedPoint, Complex.conj_conj]
  obtain ⟨B, T, hB, hBdis, hBK, -, htr, hT, hT0, hTfix, hT1⟩ :=
    FloerAnalysis.MOV.exists_transverse_translate hB₀s hdis (hD.preimage continuous_subtype_val)
      (fun j => disjoint_left.2 fun z hz hzK => hhigh hz hzK)
      (b := Sum.elim A (h.arcCurve F)) (by
        rintro (i | p)
        · exact hA i
        · exact S.contMDiff_arcCurve F h p)
  set κ : middleLevel W f c ≃ₜ {q | f q = c} :=
    Homeomorph.setCongr (Set.ext fun q => ⟨And.right, fun hq => ⟨F.middle_mem_interior hq, hq⟩⟩)
  have hswap : ∀ {x y : ℂ}, (conj x * y).im ≠ 0 → (conj y * x).im ≠ 0 := fun {x y} hxy => by
    rw [← neg_ne_zero, ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
    exact hxy
  refine ⟨B, fun t => κ.symm.trans ((T t).trans κ),
    fun j => ⟨hB j, (hBK j).mono_right hsource⟩, hBdis,
    fun i j s t he => hswap (htr j (.inl i) t s he.symm),
    fun p j s t he => hswap (htr j (.inr p) t s he.symm), ?_,
    κ.continuous.comp (hT.comp (continuous_fst.prodMk (κ.symm.continuous.comp continuous_snd))),
    fun x => by simp [hT0], fun t x hx => ?_, fun j => ?_⟩
  · -- the isotopy carries the complement of the upper circles onto that of the new ones
    set U : Set (middleLevel W f c) := ({E.symm 0} ∪ ⋃ j, range (B₀ j))ᶜ
    have himage : ({E.symm 0} ∪ ⋃ j, range (B j))ᶜ = T 1 '' U := by
      rw [image_compl_eq (T 1).bijective, image_union, image_singleton,
        hTfix 1 _ (hsource h0), image_iUnion]
      simp only [hT1]
    have hval : Subtype.val '' U = {q | f q = c ∧ ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p →
        f p = high → ¬Tendsto (fun t => Θ t q) atTop (𝓝 p)} \
          {((E.symm 0 : middleLevel W f c) : W.carrier)} := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [U, mem_compl_iff, mem_union, not_or] at hz
        refine ⟨⟨z.2.2, fun p hp hph hlim => hz.2 ?_⟩, fun he => hz.1 (Subtype.ext he)⟩
        obtain ⟨j, s, hjs⟩ := mem_iUnion.1 (hs.iUnion_range_circle.superset
          (show (z : W.carrier) ∈ {q | f q = c ∧ _} from ⟨z.2.2, p, hp, hph, hlim⟩))
        exact mem_iUnion.2 ⟨j, s, Subtype.ext ((hB₀ j s).trans hjs)⟩
      · rintro ⟨⟨hq, hnot⟩, hne⟩
        refine ⟨⟨q, F.middle_mem_interior hq, hq⟩, ?_, rfl⟩
        simp only [U, mem_compl_iff, mem_union, not_or]
        refine ⟨fun he => hne (congrArg Subtype.val he :), fun hmem' => ?_⟩
        obtain ⟨j, s, hjs⟩ := mem_iUnion.1 hmem'
        obtain ⟨-, p, hp, hph, hlim⟩ := hs.iUnion_range_circle.subset
          (mem_iUnion.2 ⟨j, mem_range_self (f := b j) s⟩)
        rw [← hB₀ j s, hjs] at hlim
        exact hnot p hp hph hlim
    have hU : IsPreconnected U := Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
      (hval ▸ F.isPreconnected_middle_sdiff (finite_singleton _))
    have hhalf : (1 / 2 : ℂ) ∈ E.target := by
      rw [S.target]
      norm_num
    rw [himage]
    refine ⟨Nonempty.image _ ⟨E.symm (1 / 2), ?_⟩, hU.image _ (T 1).continuous.continuousOn⟩
    simp only [U, mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists]
    refine ⟨fun he => ?_, fun j hj => hhigh hj (hsource (E.map_target hhalf))⟩
    have := E.symm.injOn hhalf (show (0 : ℂ) ∈ E.target from S.target ▸ mem_ball_self one_pos) he
    norm_num at this
  · exact congrArg κ (hTfix t (κ.symm x) (hfinger hx)) |>.trans (κ.apply_symm_apply x)
  · rw [← hT1 j]
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨κ (B₀ j s), ⟨s, (hB₀ j s).symm⟩, rfl⟩,
        congrArg (fun z => (κ (T 1 z) : W.carrier)) (κ.symm_apply_apply (B₀ j s))⟩
    · rintro ⟨_, ⟨x, ⟨s, hs'⟩, rfl⟩, rfl⟩
      refine ⟨T 1 (B₀ j s), ⟨_, ⟨s, rfl⟩, rfl⟩, ?_⟩
      have he : κ.symm x = B₀ j s := Subtype.ext ((hB₀ j s).trans hs').symm
      exact (congrArg (fun z => (T 1 z : W.carrier)) he).symm

end BorderedFloer
