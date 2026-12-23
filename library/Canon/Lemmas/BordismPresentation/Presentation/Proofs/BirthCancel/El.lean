/-
The value of surgery at a cancelling pair.
-/
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.MorseScale
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Defs
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.DiscCircle
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.AboveValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartLevels
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Rules
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabExists

/-!
# The value at a cancelling pair

In the band of a cancelling pair the function without critical points shows that the band is in
the class of a diffeomorphism, and the function with the pair cuts it at the middle level into
two slabs.  The pieces of the two slabs have the indices of the points, and, for index one, the
discs of the pair give their circles in the middle surface, which cross once.  So the product of
their values is the value of the band.

## Main results

* `BordismPresentation.Surgery.exists_lift_circle`: the circle of a disc in a part.
* `BordismPresentation.IsPart.diffeoClasses_of_isCancellingPair`: the band of the pair.
* `BordismPresentation.Surgery.el_comp_el_eq_map_of_isCancellingPair`: the values.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

variable {M₀ N₀ A B C : ClosedOrientedManifold 2} {W : BordismB M₀ N₀} {a b c η : ℝ} {k : ℕ}
  {G G' : W.carrier → ℝ} {p q : W.carrier} {V : BordismB A B} {j : V.carrier → W.carrier}

/-- The band of a cancelling pair is in the class of a diffeomorphism: it is a part of the
function without critical values there. -/
theorem IsPart.diffeoClasses_of_isCancellingPair (hV : IsPart W G' (c - η) (c + η) V j)
    (hG : IsMorseFunctionOn W G a b)
    (hpair : IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k) :
    Generation.diffeoClasses 2 (Hom.mk V : A ⟶ B) := by
  have heq : ∀ x, G x ∉ Ioo (c - η) (c + η) ∨ G' x ∉ Ioo (c - η) (c + η) → G' x = G x :=
    fun x hx => (hpair.eventuallyEq x hx).eq_of_nhds
  have hmem : ∀ x, G' x ∈ Ioo (c - η) (c + η) ↔ G x ∈ Ioo (c - η) (c + η) := fun x => by
    by_cases h : G x ∈ Ioo (c - η) (c + η) ∧ G' x ∈ Ioo (c - η) (c + η)
    · exact iff_of_true h.2 h.1
    · rw [heq x (not_and_or.1 h)]
  have hicc : G ⁻¹' Icc (c - η) (c + η) = G' ⁻¹' Icc (c - η) (c + η) := by
    ext x
    show G x ∈ Icc (c - η) (c + η) ↔ G' x ∈ Icc (c - η) (c + η)
    by_cases h : G x ∈ Ioo (c - η) (c + η)
    · exact iff_of_true (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self ((hmem x).2 h))
    · rw [heq x (Or.inl h)]
  have hV' : IsPart W G (c - η) (c + η) V j := hV.congr hicc (fun x hx => (hmem x).1 hx)
    fun x hx => (hpair.eventuallyEq x (Or.inr fun h => by
      rcases hx with hx | hx <;> linarith [h.1, h.2])).symm
  obtain ⟨hm, hcrit⟩ := hV'.isMorseFunctionOn hG
  exact hm.diffeoClasses_mk fun v hv => hpair.regular _ (hV'.apply_mem_Icc v) (hcrit.le hv)

namespace Surgery

/-- **The circle of a disc in a part.**  An up disc of `g` whose punctured part lies above the
level of the centre and which lies in a part, its centre off the levels, has in the part an upper
circle of `g` as boundary. -/
theorem exists_lift_circle {F g : W.carrier → ℝ} {c₀ d₀ : ℝ} (hV : IsPart W F c₀ d₀ V j)
    (hF : Continuous F) {p₁ : V.carrier} (hp : F (j p₁) ∈ Ioo c₀ d₀)
    {σ : EuclideanSpace ℝ (Fin 2) → W.carrier} (hσ : IsUpDisc (𝓡∂ (2 + 1)) g (j p₁) σ)
    (hσc : ContinuousOn σ (closedBall 0 1))
    (hband : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F (σ v) ∈ Icc c₀ d₀)
    (habove : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 → g (j p₁) < g (σ v)) :
    ∃ s : C(Circle, V.carrier), IsUpperCircle (𝓡∂ (2 + 1)) (g ∘ j) p₁ s ∧
      ∀ u, j (s u) = σ (discBoundary u) := by
  have : Nonempty V.carrier := ⟨p₁⟩
  have hin : range j ∈ 𝓝 (j p₁) := by
    rw [hV.range_eq]
    exact mem_of_superset (hF.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp))
      (preimage_mono Ioo_subset_Icc_self)
  obtain ⟨δ, hδ, hδc, hjδ⟩ := hσ.exists_lift hV.contMDiff.continuous hV.injective rfl hσc
    (fun v hv => hV.range_eq.ge (hband v hv))
    ⟨invFun j, (hV.contMDiffOn_invFun.contMDiffAt hin).mdifferentiableAt (by simp),
      Eventually.of_forall fun y hy => invFun_eq hy⟩
  obtain ⟨s, hs, hup⟩ := hδ.exists_upperCircle hδc fun v hv hv0 => by
    simpa [hjδ v hv] using habove v hv hv0
  exact ⟨s, hup, fun u => (congrArg j (hs u)).trans (hjδ _ (discBoundary u).2)⟩

/-- The index of the piece of a slab of a part is the index of the function at the image. -/
theorem IsSlabPiece.index_eq {x : A ⟶ B} {P : Piece x} {p₁ : V.carrier} {c₀ d₀ : ℝ}
    (hG' : IsMorseFunctionOn W G' a b) (hV : IsPart W G' c₀ d₀ V j)
    (hP : IsSlabPiece V (G' ∘ j) p₁ P)
    (hc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' (j p₁)) :
    P.index = Manifold.morseIndexB (𝓡∂ (2 + 1)) G' (j p₁) := by
  obtain ⟨hm, hcrit⟩ := hV.isMorseFunctionOn hG'
  have hc₁ : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G' ∘ j) p₁ := hcrit.ge hc
  have hp₁ := hm.isInteriorPoint hc₁
  have h := hP.hasIndexAt.morseIndexB_eq hm.contMDiff hp₁ hc₁ (by
    rw [finrank_euclideanSpace_fin]
    have := P.index_le_three
    omega)
  rw [Manifold.morseIndex_comp_of_isLocalDiffeomorphAt (hV.isLocalDiffeomorphAt p₁ fun hb =>
      ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint p₁).1 hp₁ hb)
    hG'.contMDiff.contMDiffAt hc hp₁ (hG'.isInteriorPoint hc)] at h
  exact h.symm

/-- The value of two pieces at the two points of a cancelling pair. -/
theorem el_comp_el_eq_map_of_isCancellingPair {D : Type*} [Category D] (R : Rules D)
    (hG : IsMorseFunctionOn W G a b) (hG' : IsMorseFunctionOn W G' a b)
    (hpair : IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k)
    (hV : IsPart W G' (c - η) (c + η) V j) {V₁ : BordismB A C} {j₁ : V₁.carrier → V.carrier}
    (hV₁ : IsPart V (G' ∘ j) (c - η) c V₁ j₁) {V₂ : BordismB C B} {j₂ : V₂.carrier → V.carrier}
    (hV₂ : IsPart V (G' ∘ j) c (c + η) V₂ j₂)
    (hends : ∀ y, j₁ (V₁.outEnd y) = j₂ (V₂.inEnd y))
    {x : A ⟶ C} {y : C ⟶ B} (hmk : x ≫ y = Hom.mk V) {P : Piece x} {Q : Piece y}
    {p₁ : V₁.carrier} {q₂ : V₂.carrier}
    (hP : IsSlabPiece V₁ (G' ∘ j ∘ j₁) p₁ P) (hp : j (j₁ p₁) = p)
    (hQ : IsSlabPiece V₂ (G' ∘ j ∘ j₂) q₂ Q) (hq : j (j₂ q₂) = q) :
    ∃ hxy : Generation.diffeoClasses 2 (x ≫ y), R.el P ≫ R.el Q = R.map _ hxy := by
  have hη : 0 < η := by linarith [hpair.low.1, hpair.low.2]
  have h₁ : IsPart W G' (c - η) c V₁ (j ∘ j₁) := hV.comp hV₁ le_rfl (by linarith)
  have h₂ : IsPart W G' c (c + η) V₂ (j ∘ j₂) := hV.comp hV₂ (by linarith) le_rfl
  have hpc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' p := (hpair.critical_iff p
    ⟨hpair.low.1.le, by linarith [hpair.low.2]⟩).2 (Or.inl rfl)
  have hqc : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' q := (hpair.critical_iff q
    ⟨by linarith [hpair.high.1], hpair.high.2.le⟩).2 (Or.inr rfl)
  have hPi : P.index = k := by
    rw [hP.index_eq hG' h₁ (hp.symm ▸ hpc :), comp_apply, hp, hpair.index_low]
  have hQi : Q.index = k + 1 := by
    rw [hQ.index_eq hG' h₂ (hq.symm ▸ hqc :), comp_apply, hq, hpair.index_high]
  have hxy : Generation.diffeoClasses 2 (x ≫ y) := by
    rw [hmk]
    exact hV.diffeoClasses_of_isCancellingPair hG hpair
  refine ⟨hxy, R.cancel P Q hxy (hQi.trans (congrArg (· + 1) hPi).symm) fun γ hγ γ' hγ' => ?_⟩
  obtain rfl : k = 1 := by
    cases P <;> simp_all [Piece.outCircle, Piece.index]
  obtain ⟨σ, τ, hσ, hτ, hσ0, hτ0, hσpos, hτneg, hσi, hτi, hσv, hτv, hlevel, hcross⟩ :=
    hpair.discs rfl
  have hsplit : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ closedBall 0 1 →
      v ∈ ball 0 1 ∨ v ∈ sphere 0 1 := fun {v} hv =>
    (lt_or_eq_of_le (mem_closedBall.1 hv)).imp mem_ball.2 mem_sphere.2
  -- the discs are up discs of `G'` and of its opposite
  have hup : ∀ {g : W.carrier → ℝ} {δ : EuclideanSpace ℝ (Fin 2) → W.carrier} {r : W.carrier},
      ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ g → Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g r →
      ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ δ → δ 0 = r →
      (∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (g ∘ δ)) 0 v v) →
      IsUpDisc (𝓡∂ (2 + 1)) g r δ := fun hg hr hδ hδ0 hpos =>
    isUpDisc_of_fderiv_fderiv_pos hδ0 hr (Eventually.of_forall fun v => hδ.continuous.continuousAt)
      ((hδ 0).mdifferentiableAt (by simp))
      (((hg.comp hδ).contMDiffAt.contDiffAt).of_le (by decide)) hpos
  have hσup : IsUpDisc (𝓡∂ (2 + 1)) G' p σ := hup hG'.contMDiff hpc hσ hσ0 hσpos
  have hτup : IsUpDisc (𝓡∂ (2 + 1)) (fun z => -G' z) q τ :=
    hup hG'.contMDiff.neg (Manifold.isCriticalPoint_neg_iff.2 hqc) hτ hτ0 fun v hv => by
      rw [show ((fun z => -G' z) ∘ τ) = fun w => -(G' ∘ τ) w from rfl,
        show (fderiv ℝ fun w => -(G' ∘ τ) w) = fun w => -fderiv ℝ (G' ∘ τ) w from
          funext fun w => fderiv_fun_neg, fderiv_fun_neg]
      simpa using hτneg v hv
  have hσband : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      G' (σ v) ∈ Icc (c - η) c ∧ (v ≠ 0 → G' p < G' (σ v)) := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨hσ0.symm ▸ ⟨hpair.low.1.le, hpair.low.2.le⟩, fun h => absurd rfl h⟩
    rcases hsplit hv with hv | hv
    · exact ⟨⟨by linarith [(hσv v hv hv0).1, hpair.low.1], (hσv v hv hv0).2.le⟩,
        fun _ => (hσv v hv hv0).1⟩
    · exact ⟨(hlevel v hv).1.symm ▸ ⟨by linarith, le_rfl⟩,
        fun _ => (hlevel v hv).1.symm ▸ hpair.low.2⟩
  have hτband : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      G' (τ v) ∈ Icc c (c + η) ∧ (v ≠ 0 → -G' q < -G' (τ v)) := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨hτ0.symm ▸ ⟨hpair.high.1.le, hpair.high.2.le⟩, fun h => absurd rfl h⟩
    rcases hsplit hv with hv | hv
    · exact ⟨⟨(hτv v hv hv0).1.le, by linarith [(hτv v hv hv0).2, hpair.high.2]⟩,
        fun _ => neg_lt_neg (hτv v hv hv0).2⟩
    · exact ⟨(hlevel v hv).2.symm ▸ ⟨le_rfl, by linarith⟩,
        fun _ => (hlevel v hv).2.symm ▸ neg_lt_neg hpair.high.1⟩
  -- their circles in the middle surface
  obtain ⟨s, hs, hjs⟩ := exists_lift_circle (g := G') h₁ hG'.contMDiff.continuous
    (p₁ := p₁) (by rw [comp_apply, hp]; exact hpair.low) (by rw [comp_apply, hp]; exact hσup)
    hσ.continuous.continuousOn (fun v hv => (hσband v hv).1)
    fun v hv h0 => by simpa [hp] using (hσband v hv).2 h0
  obtain ⟨t, ht, hjt⟩ := exists_lift_circle (g := fun z => -G' z) h₂ hG'.contMDiff.continuous
    (p₁ := q₂) (by rw [comp_apply, hq]; exact hpair.high) (by rw [comp_apply, hq]; exact hτup)
    hτ.continuous.continuousOn (fun v hv => (hτband v hv).1)
    fun v hv h0 => by simpa [hq] using (hτband v hv).2 h0
  have hsphere : ∀ u : Circle, (discBoundary u : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1 :=
    fun u => mem_sphere_zero_iff_norm.2 (norm_discBoundary u)
  have hcirc : ∀ {δ : EuclideanSpace ℝ (Fin 2) → W.carrier}, Continuous δ →
      Continuous fun u => δ (discBoundary u) := fun hδ =>
    hδ.comp (continuous_subtype_val.comp continuous_discBoundary)
  obtain ⟨σ', hσ''⟩ := h₁.exists_outCircle ⟨_, hcirc hσ.continuous⟩ fun u =>
    (hlevel _ (hsphere u)).1
  obtain ⟨τ', hτ''⟩ := h₂.exists_inCircle ⟨_, hcirc hτ.continuous⟩ fun u =>
    (hlevel _ (hsphere u)).2
  have hσ' : V₁.outEnd.comp σ' = s := ContinuousMap.ext fun u =>
    h₁.injective ((DFunLike.congr_fun hσ'' u).trans (hjs u).symm)
  have hτ' : V₂.inEnd.comp τ' = t := ContinuousMap.ext fun u =>
    h₂.injective ((DFunLike.congr_fun hτ'' u).trans (hjt u).symm)
  -- the middle surface is the middle level
  let e₀ : C.carrier → {z // G' z = c} := fun z => ⟨j (j₁ (V₁.outEnd z)), h₁.apply_outEnd z⟩
  have he₀ : Continuous e₀ :=
    ((hV.contMDiff.continuous.comp hV₁.contMDiff.continuous).comp V₁.outEnd.continuous).subtype_mk _
  have hbij : Bijective e₀ := by
    refine ⟨fun z z' h => (isClosedEmbedding_outEnd V₁).injective
      (h₁.injective (congrArg Subtype.val h)), fun z => ?_⟩
    obtain ⟨w, hw⟩ : z.1 ∈ range (j ∘ j₁) := h₁.range_eq.ge
      (show G' z.1 ∈ Icc (c - η) c from z.2.symm ▸ ⟨by linarith, le_rfl⟩)
    obtain ⟨z', hz'⟩ := h₁.exists_outEnd_eq (by rw [hw]; exact z.2)
    exact ⟨z', Subtype.ext ((congrArg (j ∘ j₁) hz').trans hw)⟩
  let e : C.carrier ≃ₜ {z // G' z = c} :=
    he₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij)
  have hσe : ∀ u, (e (σ' u) : W.carrier) = σ (discBoundary u) := fun u =>
    (congrArg (j ∘ j₁) (DFunLike.congr_fun hσ' u)).trans (hjs u)
  have hτe : ∀ u, (e (τ' u) : W.carrier) = τ (discBoundary u) := fun u =>
    ((congrArg j (hends (τ' u))).trans (congrArg (j ∘ j₂) (DFunLike.congr_fun hτ' u))).trans (hjt u)
  have hrange : ∀ (δ : EuclideanSpace ℝ (Fin 2) → W.carrier) (δ' : C(Circle, C.carrier)),
      (∀ u, (e (δ' u) : W.carrier) = δ (discBoundary u)) →
      range δ' = e ⁻¹' (Subtype.val ⁻¹' (δ '' sphere 0 1)) := fun δ δ' h => by
    refine subset_antisymm (range_subset_iff.2 fun u => ⟨_, hsphere u, (h u).symm⟩) ?_
    rintro z ⟨v, hv, hvz⟩
    obtain ⟨u, rfl⟩ : ∃ u : Circle, (discBoundary u : EuclideanSpace ℝ (Fin 2)) = v :=
      ⟨⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ v).trans (mem_sphere_zero_iff_norm.1 hv))⟩,
        LinearIsometryEquiv.apply_symm_apply _ v⟩
    exact ⟨u, e.injective (Subtype.ext ((h u).trans hvz))⟩
  have hemb : ∀ (δ : EuclideanSpace ℝ (Fin 2) → W.carrier) (δ' : C(Circle, C.carrier)),
      InjOn δ (closedBall 0 1) → (∀ u, (e (δ' u) : W.carrier) = δ (discBoundary u)) →
      Topology.IsEmbedding δ' := fun δ δ' hi h =>
    (δ'.continuous.isClosedEmbedding fun u u' huu => Subtype.ext
      (Complex.orthonormalBasisOneI.repr.injective
        (hi (discBoundary u).2 (discBoundary u').2 (((h u).symm.trans
        (congrArg (fun z => (e z : W.carrier)) huu)).trans (h u'))))).isEmbedding
  obtain ⟨hm₁, hcrit₁⟩ := h₁.isMorseFunctionOn hG'
  obtain ⟨hm₂, hcrit₂⟩ := h₂.isMorseFunctionOn hG'
  have hC₁ : {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G' ∘ j ∘ j₁) v} = {p₁} := by
    refine hcrit₁.trans (Set.ext fun v => ⟨fun hv => h₁.injective ?_, ?_⟩)
    · obtain ⟨hl, hu⟩ := h₁.apply_mem_Icc v
      rcases (hpair.critical_iff _ ⟨hl, by linarith⟩).1 hv with e | e
      · exact e.trans hp.symm
      · exact absurd (e ▸ hu) hpair.high.1.not_ge
    · rintro rfl
      show Manifold.IsCriticalPoint _ G' (j (j₁ v))
      rw [hp]
      exact hpc
  have hC₂ : {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G' ∘ j ∘ j₂) v} = {q₂} := by
    refine hcrit₂.trans (Set.ext fun v => ⟨fun hv => h₂.injective ?_, ?_⟩)
    · obtain ⟨hl, hu⟩ := h₂.apply_mem_Icc v
      rcases (hpair.critical_iff _ ⟨by linarith, hu⟩).1 hv with e | e
      · exact absurd (e ▸ hl) hpair.low.2.not_ge
      · exact e.trans hq.symm
    · rintro rfl
      show Manifold.IsCriticalPoint _ G' (j (j₂ v))
      rw [hq]
      exact hqc
  have hi₁ := hP.hasIndexAt
  have hi₂ := hQ.hasIndexAt
  rw [hPi] at hi₁
  rw [hQi] at hi₂
  refine ⟨σ', τ', ?_, ?_, hemb σ σ' hσi hσe, hemb τ τ' hτi hτe, ?_⟩
  · exact sameCircle_of_isUpperCircle hm₁ hC₁ hi₁ (hP.outCircle γ hγ) (hσ' ▸ hs)
  · -- the incoming end is the outgoing end of the reversed bordism
    have key : (fun z => -(G' ∘ j ∘ j₂) z + (c + (c + η))) =
        fun z => c + (c + η) - (G' ∘ j ∘ j₂) z := funext fun z => by ring
    exact sameCircle_of_isUpperCircle (W := V₂.reverse) hm₂.reverse
      (criticalPoints_reverse hC₂ _) (hi₂.const_sub _)
      (key ▸ (hQ.inCircle γ' hγ').add_const (c + (c + η)))
      (key ▸ hτ'.symm ▸ ht.add_const (c + (c + η)))
  · rw [hrange σ σ' hσe, hrange τ τ' hτe, ← e.image_symm]
    exact (Surface.crossOnce_image_homeomorph e.symm).2 hcross

end Surgery

end BordismPresentation
