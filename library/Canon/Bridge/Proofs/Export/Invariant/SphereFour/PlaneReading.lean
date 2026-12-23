/-
Diffeomorphisms of a four-marked sphere fixing one marked point, read in a plane chart about it.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.HalfTurnWords
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Transport
import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PlaneSupported

/-!
# Reading mapping classes in a plane chart

A plane chart misses one marked point of a closed surface with four marked points. A marked
diffeomorphism fixing that point is read as one of the plane with three points, and this is an
isomorphism of mapping classes: an isotopy of the plane is followed on a large disc by an isotopy
with compact support, and what is left lies in a small disc about the missed point, where Smale's
theorem and a family of translations remove it with the point held.

## Main results

* `Export.SphereFour.exists_reads`: the reading of a diffeomorphism;
* `Export.SphereFour.exists_reads_turnDiffeo`: half turn words extend to the surface;
* `Export.SphereFour.mk_eq_mk_iff_of_reads`: classes upstairs and downstairs correspond.
-/

noncomputable section

open Set Function Filter Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff Topology

namespace Export.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : ManifoldOrientation (𝓡 2) M} {ψ : ℂ → M} {P : Finset M}

/-- A map `f` of the surface is read as the map `g` of the plane. -/
def Reads (ψ : ℂ → M) (f : markedDiffeomorphismGroup o (P : Set M))
    (g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)) : Prop :=
  ∀ z, ψ ((g : ℂ ≃ₜ ℂ) z) = (f : M ≃ₜ M) (ψ z)

omit [T2Space M] [CompactSpace M] in
/-- Readings compose. -/
theorem Reads.mul {f f' : markedDiffeomorphismGroup o (P : Set M)}
    {g g' : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (h : Reads ψ f g) (h' : Reads ψ f' g') : Reads ψ (f * f') (g * g') :=
  fun z => (h _).trans (congrArg _ (h' z))

omit [T2Space M] [CompactSpace M] in
/-- Readings invert. -/
theorem Reads.inv {f : markedDiffeomorphismGroup o (P : Set M)}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (h : Reads ψ f g) : Reads ψ f⁻¹ g⁻¹ := fun z => by
  refine ((f : M ≃ₜ M).symm_apply_eq.2 ?_).symm
  rw [← h]
  exact congrArg ψ ((g : ℂ ≃ₜ ℂ).apply_symm_apply z).symm

/-- A family of diffeomorphisms from the identity that holds the marked points ends at a
representative of the trivial class. -/
theorem exists_trivial_of_family (o : ManifoldOrientation (𝓡 2) M) {P : Set M}
    (Φ : ℝ → (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun z : ℝ × M => Φ z.1 z.2)
    (h0 : ∀ x, Φ 0 x = x) (hP : ∀ t, ∀ p ∈ P, Φ t p = p) :
    ∃ k : markedDiffeomorphismGroup o P,
      MappingClassGroup.mk o P k = 1 ∧ ∀ x, (k : M ≃ₜ M) x = Φ 1 x := by
  have h : IsSmoothlyIsotopicToId (𝓡 2) P (Φ 1) :=
    ⟨fun z => Φ z.1 z.2, fun z => (Φ z.1).symm z.2, hΦ, contMDiff_symm_family Φ hΦ,
      fun t => (Φ t).symm_apply_apply, fun t => (Φ t).apply_symm_apply, hP, h0, fun _ => rfl⟩
  refine ⟨⟨(Φ 1).toHomeomorph, ⟨(Φ 1).contMDiff, (Φ 1).symm.contMDiff⟩,
    h.isOrientationPreserving o, ?_⟩, MappingClassGroup.mk_eq_one_iff.2 h, fun _ => rfl⟩
  exact (image_congr fun p hp => hP 1 p hp).trans (image_id P)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A plane chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_chart (hψ : IsPlaneChart ψ P) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ := fun z =>
  isLocalDiffeomorphAt_of_injOn isOpen_univ hψ.contMDiff.contMDiffOn
    hψ.isOpenEmbedding.injective.injOn (fun q _ => hψ.bijective_mfderiv q) (mem_univ z)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A point of the plane goes to a marked point exactly when it is one of the three. -/
theorem chart_mem_iff (hψ : IsPlaneChart ψ P) {z : ℂ} : ψ z ∈ (P : Set M) ↔ z ∈ points := by
  obtain ⟨q, hq, hP⟩ := hψ.exists_infinity
  rw [hP]
  refine ⟨?_, fun h => mem_insert_of_mem _ ⟨z, h, rfl⟩⟩
  rintro (h | ⟨y, hy, h⟩)
  · have : ψ z ∈ range ψ := mem_range_self z
    rw [hq, h] at this
    exact absurd rfl this
  · exact hψ.isOpenEmbedding.injective h ▸ hy

/-- Every word in the half turns is the reading of a diffeomorphism of the surface fixing the
missed point. -/
theorem exists_reads_turnDiffeo (hψ : IsPlaneChart ψ P) {p : M} (hp : range ψ = {p}ᶜ)
    (u : FreeGroup Bool) :
    ∃ f : markedDiffeomorphismGroup o (P : Set M),
      (f : M ≃ₜ M) p = p ∧ Reads ψ f (turnDiffeo u) := by
  have hinj := hψ.isOpenEmbedding.injective
  have hof : ∀ b, ∃ f : markedDiffeomorphismGroup o (P : Set M),
      (f : M ≃ₜ M) p = p ∧ Reads ψ f (turnDiffeo (.of b)) := by
    intro b
    set c := twistCentre b
    have hfix : ∀ t : ℝ, ∀ z ∉ Metric.closedBall (c : ℂ) 1, turnPath c (t / 2) z = z := fun t z hz =>
      turnPath_of_one_le (by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
        exact hz.le) _
    have hhalf : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 / 2, q.2) :=
      (contDiff_fst.div_const 2).prodMk contDiff_snd
    have hs := (contDiff_turnPath c).comp hhalf
    have hs' := (contDiff_turnPath_symm c).comp hhalf
    simp only [Function.comp_def] at hs hs'
    have hiso := isIsotopicToIdIn_extendById (e := ψ) (I := 𝓡 2)
      (C := Metric.closedBall (c : ℂ) 1) (U := univ) (φ := fun t z => turnPath c (t / 2) z)
      (ψ := fun t z => (turnPath c (t / 2)).symm z) (isLocalDiffeomorph_chart hψ)
      ((isCompact_closedBall _ _).image hψ.contMDiff.continuous) hs hs'
      (fun t z => Homeomorph.symm_apply_apply _ _) (fun t z => Homeomorph.apply_symm_apply _ _)
      (fun z => by simp [turnPath_zero]) (fun t a b h => by rw [hinj h])
      (fun t a b h => by rw [hinj h]) hfix (subset_univ _)
    obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hiso
    obtain ⟨k, -, hk⟩ := exists_trivial_of_family o (P := (∅ : Set M)) Φ hΦ h0
      (fun _ _ h => h.elim)
    have hkψ : ∀ z, (k : M ≃ₜ M) (ψ z) = ψ ((turn b : ℂ ≃ₜ ℂ) z) := fun z => by
      rw [hk, h1]
      exact extendById_apply_of_compatible (φ := fun t z => turnPath c (t / 2) z)
        (fun _ a b h => by rw [hinj h]) 1 z
    have hkp : (k : M ≃ₜ M) p = p := by
      rw [hk, h1]
      exact extendById_of_notMem_range (φ := fun t z => turnPath c (t / 2) z)
        (by rw [hp]; exact fun h => h rfl) 1
    refine ⟨⟨k, k.2.1, k.2.2.1, ?_⟩, hkp, fun z => ?_⟩
    · obtain ⟨q, hr, hP⟩ := hψ.exists_infinity
      have hqp : q = p := by
        by_contra hne
        have : q ∈ range ψ := by rw [hp]; exact hne
        rw [hr] at this
        exact this rfl
      subst hqp
      rw [hP, image_insert_eq, hkp, image_image]
      simp only [hkψ]
      rw [← image_image ψ, show (turn b : ℂ ≃ₜ ℂ) '' (points : Set ℂ) = points from (turn b).2.2.2]
    · rw [turnDiffeo, FreeGroup.lift_apply_of]
      exact (hkψ z).symm
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨1, rfl, by rw [map_one]; exact fun z => rfl⟩
  | of b => exact hof b
  | inv_of b _ =>
    obtain ⟨f, hf, hr⟩ := hof b
    exact ⟨f⁻¹, ((f : M ≃ₜ M).symm_apply_eq).2 hf.symm, by rw [map_inv]; exact hr.inv⟩
  | mul x y hx hy =>
    obtain ⟨f, hf, hr⟩ := hx
    obtain ⟨f', hf', hr'⟩ := hy
    exact ⟨f * f', (congrArg _ hf').trans hf, by rw [map_mul]; exact hr.mul hr'⟩

/-- A diffeomorphism of the surface fixing the missed point has a reading. -/
theorem exists_reads (hψ : IsPlaneChart ψ P)
    (hor : IsOrientationPreserving Canon.Manifold.planeOrientation o ψ) {p : M}
    (hp : range ψ = {p}ᶜ) (f : markedDiffeomorphismGroup o (P : Set M))
    (hf : (f : M ≃ₜ M) p = p) :
    ∃ g, Reads ψ f g := by
  have hmem : ∀ z ∈ points, ∃ a ∈ points, ψ a = (f : M ≃ₜ M) (ψ z) := fun z hz => by
    have hP : (f : M ≃ₜ M) (ψ z) ∈ (P : Set M) :=
      f.2.2.2.subset ⟨_, (chart_mem_iff hψ).2 hz, rfl⟩
    have hne : (f : M ≃ₜ M) (ψ z) ∈ range ψ := by
      rw [hp]
      intro h
      have h' : ψ z = p := (f : M ≃ₜ M).injective (h.trans hf.symm)
      have hz' : ψ z ∈ range ψ := mem_range_self z
      rw [hp, h'] at hz'
      exact hz' rfl
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (chart_mem_iff hψ).1 (ha ▸ hP), ha⟩
  obtain ⟨a, ha, hfa⟩ := hmem 1 (by simp [points])
  obtain ⟨b, hb, hfb⟩ := hmem (-1) (by simp [points])
  have hab : a ≠ b := by
    rintro rfl
    have := hψ.isOpenEmbedding.injective ((f : M ≃ₜ M).injective (hfa.symm.trans hfb))
    norm_num at this
  obtain ⟨v, hva, hvb⟩ := exists_turnDiffeo_apply ha hb hab
  obtain ⟨k, hk, hkv⟩ := exists_reads_turnDiffeo (o := o) hψ hp v
  have h1 : ((k * f : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) (ψ 1) = ψ 1 := by
    show (k : M ≃ₜ M) ((f : M ≃ₜ M) (ψ 1)) = _
    rw [← hfa, ← hkv, hva]
  have hm : ((k * f : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) (ψ (-1)) = ψ (-1) := by
    show (k : M ≃ₜ M) ((f : M ≃ₜ M) (ψ (-1))) = _
    rw [← hfb, ← hkv, hvb]
  have hq : ((k * f : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) p = p := by
    show (k : M ≃ₜ M) ((f : M ≃ₜ M) p) = p
    rw [hf, hk]
  set F := k * f with hF
  have hall : ∀ x ∈ P, (F : M ≃ₜ M) x = x := by
    intro x hx
    obtain ⟨q, hr, hP⟩ := hψ.exists_infinity
    have hqp : q = p := by
      by_contra hne
      have : q ∈ range ψ := by rw [hp]; exact hne
      rw [hr] at this
      exact this rfl
    subst hqp
    have hxP : x ∈ insert q (ψ '' (points : Set ℂ)) := hP ▸ Finset.mem_coe.2 hx
    rcases hxP with rfl | ⟨z, hz, rfl⟩
    · exact hq
    simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hm
    · have h0 := F.2.2.2.subset ⟨_, Finset.mem_coe.2 hx, rfl⟩
      have h0' : (F : M ≃ₜ M) (ψ 0) ∈ insert q (ψ '' (points : Set ℂ)) :=
        Eq.mp (congrArg ((F : M ≃ₜ M) (ψ 0) ∈ ·) hP) h0
      rcases h0' with h0 | ⟨y, hy, h0⟩
      · exact absurd ((F : M ≃ₜ M).injective (h0.trans hq.symm)) fun h => by
          have := mem_range_self (f := ψ) (0 : ℂ)
          rw [hp, h] at this
          exact this rfl
      · simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · have := hψ.isOpenEmbedding.injective ((F : M ≃ₜ M).injective (hm.trans h0))
          norm_num at this
        · exact h0.symm
        · have := hψ.isOpenEmbedding.injective ((F : M ≃ₜ M).injective (h1.trans h0))
          norm_num at this
    · exact h1
  refine ⟨(turnDiffeo v)⁻¹ * hψ.readMarked hor F hall, ?_⟩
  have h := hkv.inv.mul (show Reads ψ F (hψ.readMarked hor F hall) from hψ.apply_read _ hall)
  have he : k⁻¹ * F = f := inv_mul_cancel_left k f
  rwa [he] at h

omit [T2Space M] [CompactSpace M] in
/-- An isotopy upstairs holding the marked points is read as one downstairs. -/
theorem mk_eq_one_of_reads (hψ : IsPlaneChart ψ P) {f : markedDiffeomorphismGroup o (P : Set M)}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hr : Reads ψ f g) (h : MappingClassGroup.mk o _ f = 1) :
    MappingClassGroup.mk _ _ g = 1 := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := MappingClassGroup.mk_eq_one_iff.1 h
  obtain ⟨p, hp, hPeq⟩ := hψ.exists_infinity
  have hpP : p ∈ (P : Set M) := hPeq ▸ mem_insert _ _
  have hFp : ∀ t, F (t, p) = p := fun t => hP t p hpP
  have hGp : ∀ t, G (t, p) = p := fun t => by conv_lhs => rw [← hFp t, hGF]
  have hmaps : ∀ (X Y : ℝ × M → M), (∀ t x, Y (t, X (t, x)) = x) → (∀ t, Y (t, p) = p) →
      ∀ q : ℝ × ℂ, X (q.1, ψ q.2) ∈ range ψ := by
    intro X Y hYX hY q
    rw [hp]
    intro he
    have h' := hYX q.1 (ψ q.2)
    rw [show X (q.1, ψ q.2) = p from he, hY] at h'
    have := mem_range_self (f := ψ) q.2
    rw [hp, ← h'] at this
    exact this rfl
  have hinv : ∀ z, invFun ψ (ψ z) = z := leftInverse_invFun hψ.isOpenEmbedding.injective
  have hsm : ∀ (X : ℝ × M → M), ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ X →
      (∀ q : ℝ × ℂ, X (q.1, ψ q.2) ∈ range ψ) →
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℂ => invFun ψ (X (q.1, ψ q.2)) := fun X hX hm q =>
    (hψ.contMDiffAt_invFun (hm q)).comp q
      ((hX.comp (contMDiff_fst.prodMk (hψ.contMDiff.comp contMDiff_snd))) q)
  refine MappingClassGroup.mk_eq_one_iff.2 ⟨fun q => invFun ψ (F (q.1, ψ q.2)),
    fun q => invFun ψ (G (q.1, ψ q.2)), hsm F hF (hmaps F G hGF hGp),
    hsm G hG (hmaps G F hFG hFp), fun t x => ?_, fun t x => ?_, fun t z hz => ?_, fun x => ?_,
    fun x => ?_⟩
  · show invFun ψ (G (t, ψ (invFun ψ (F (t, ψ x))))) = x
    rw [invFun_eq (hmaps F G hGF hGp (t, x)), hGF, hinv]
  · show invFun ψ (F (t, ψ (invFun ψ (G (t, ψ x))))) = x
    rw [invFun_eq (hmaps G F hFG hFp (t, x)), hFG, hinv]
  · show invFun ψ (F (t, ψ z)) = z
    rw [hP t _ ((chart_mem_iff hψ).2 hz), hinv]
  · show invFun ψ (F (0, ψ x)) = x
    rw [h0, hinv]
  · show invFun ψ (F (1, ψ x)) = _
    rw [h1, ← hr x, hinv]

/-- An isotopy of the plane holding the three points is followed on a disc by an isotopy of the
surface holding the marked points. -/
theorem exists_trivial_eqOn_disc (hψ : IsPlaneChart ψ P) {F G : ℝ × ℂ → ℂ}
    (hF : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ F)
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ G) (hGF : ∀ t x, G (t, F (t, x)) = x)
    (hFG : ∀ t x, F (t, G (t, x)) = x) (hP : ∀ t, ∀ z ∈ (points : Set ℂ), F (t, z) = z)
    (R : ℝ) :
    ∃ k : markedDiffeomorphismGroup o (P : Set M), MappingClassGroup.mk o _ k = 1 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, (k : M ≃ₜ M) (ψ (F (0, z))) = ψ (F (1, z)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hF hG
  have hinj := hψ.isOpenEmbedding.injective
  refine isPreconnected_Icc.induction₂ (fun a b => ∃ k : markedDiffeomorphismGroup o (P : Set M),
      MappingClassGroup.mk o _ k = 1 ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, (k : M ≃ₜ M) (ψ (F (a, z))) = ψ (F (b, z)))
    (fun a _ => ?_)
    (fun a b c _ _ _ ⟨k, hk, hab⟩ ⟨k', hk', hbc⟩ => ⟨k' * k, by rw [map_mul, hk, hk', one_mul],
      fun z hz => (congrArg _ (hab z hz)).trans (hbc z hz)⟩)
    (fun a b _ _ ⟨k, hk, hab⟩ => ⟨k⁻¹, by rw [map_inv, hk, inv_one],
      fun z hz => (k : M ≃ₜ M).symm_apply_eq.2 (hab z hz).symm⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  -- a cut-off one where the disc is at time `a`
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : ℂ) R).image
    (hF.continuous.comp (continuous_const.prodMk continuous_id : Continuous fun z => (a, z)))
    ).isBounded.subset_closedBall (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨max L 1, max L 1 + 1, by positivity, by linarith⟩
  set Y : ℝ × ℂ → ℂ := fun q => χ q.2 • (F (q.1, G (a, q.2)) - q.2) with hY
  have hYs : ContDiff ℝ ∞ Y :=
    (χ.contDiff.comp contDiff_snd).smul
      ((hF.comp (contDiff_fst.prodMk (hG.comp (contDiff_const.prodMk contDiff_snd)))).sub
        contDiff_snd)
  have hYb : ∀ b, ContDiff ℝ ∞ fun y => Y (b, y) := fun b =>
    hYs.comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ b y, fderiv ℝ (fun y => Y (b, y)) y =
      (fderiv ℝ Y (b, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := fun b y =>
    ((hYs.differentiable (by simp) (b, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) b y)).fderiv
  have hcont : Continuous fun q : ℝ × ℂ =>
      (fderiv ℝ Y q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
    (hYs.continuous_fderiv (by simp)).clm_comp continuous_const
  have ha0 : ∀ y, fderiv ℝ (fun y => Y (a, y)) y = 0 := fun y => by
    rw [show (fun y => Y (a, y)) = fun _ => (0 : ℂ) from funext fun y => by simp [hY, hFG]]
    simp
  have hev : ∀ᶠ b in 𝓝 a, ∀ y ∈ Metric.closedBall (0 : ℂ) χ.rOut,
      ‖fderiv ℝ (fun y => Y (b, y)) y‖ < 1 / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have : ContinuousAt (fun q : ℝ × ℂ => ‖(fderiv ℝ Y q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)‖)
        (a, y) := hcont.norm.continuousAt
    filter_upwards [this.eventually_lt continuousAt_const (show _ < (1 / 2 : ℝ) by
      rw [← hder, ha0, norm_zero]; norm_num)] with q hq
    rwa [hder]
  refine eventually_nhdsWithin_of_eventually_nhds (hev.mono fun b hb => ?_)
  have hout : ∀ y ∉ Metric.closedBall (0 : ℂ) χ.rOut, Y (b, y) = 0 := fun y hy => by
    simp [hY, χ.zero_of_le_dist (x := y) (le_of_lt (not_le.1 hy))]
  have hsmall : ∀ y, ‖fderiv ℝ (fun y => Y (b, y)) y‖₊ ≤ 1 / 2 := fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hy : y ∈ Metric.closedBall (0 : ℂ) χ.rOut
    · simpa using (hb y hy).le
    · rw [(hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq
        (eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy) hout) |>.fderiv]
      simp
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := exists_isotopy_of_small (hYb b) hsmall
  have hC : ∀ t, ∀ q ∉ Metric.closedBall (0 : ℂ) χ.rOut, T t q = q :=
    fun t q hq => hfix t q (hout q hq)
  have hC' : ∀ t, ∀ q ∉ Metric.closedBall (0 : ℂ) χ.rOut, U t q = q := fun t q hq => by
    conv_lhs => rw [← hC t q hq, hUT]
  have hcT : ∀ (t : ℝ) (x y : ℂ), ψ x = ψ y → ψ (T t x) = ψ (T t y) :=
    fun t x y h => by rw [hinj h]
  have hcU : ∀ (t : ℝ) (x y : ℂ), ψ x = ψ y → ψ (U t x) = ψ (U t y) :=
    fun t x y h => by rw [hinj h]
  have hK := (isCompact_closedBall (0 : ℂ) χ.rOut).image hψ.contMDiff.continuous
  have hTs := contMDiff_extendById_of_compatible (isLocalDiffeomorph_chart hψ) hK hT hcT hC
  have hUs := contMDiff_extendById_of_compatible (isLocalDiffeomorph_chart hψ) hK hU hcU hC'
  have hslice : ∀ {S : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × M => extendById ψ (S q.1) q.2) → ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞
        (extendById ψ (S t)) := fun h t => h.comp (contMDiff_const.prodMk contMDiff_id)
  have hinvext : ∀ {α β : ℝ → ℂ → ℂ}, (∀ t q, α t (β t q) = q) → ∀ t x,
      extendById ψ (α t) (extendById ψ (β t) x) = x := by
    intro α β h t x
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply_of_compatible (fun t x y h => by rw [hinj h]),
        extendById_apply_of_compatible (fun t x y h => by rw [hinj h]), h]
    · rw [extendById_of_notMem_range hx, extendById_of_notMem_range hx]
  let Φ : ℝ → (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) := fun t =>
    { toFun := extendById ψ (T t)
      invFun := extendById ψ (U t)
      left_inv := hinvext hUT t
      right_inv := hinvext hTU t
      contMDiff_toFun := hslice hTs t
      contMDiff_invFun := hslice hUs t }
  obtain ⟨k, hk1, hk⟩ := exists_trivial_of_family o Φ hTs (fun x => by
      show extendById ψ (T 0) x = x
      by_cases hx : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hx
        rw [extendById_apply_of_compatible hcT, hT0]
      · exact extendById_of_notMem_range hx 0) (P := (P : Set M)) fun t x hx => by
      show extendById ψ (T t) x = x
      by_cases hr : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hr
        rw [extendById_apply_of_compatible hcT, hfix t q]
        have hq := (chart_mem_iff hψ).1 hx
        have hGq : G (a, q) = q := by conv_lhs => rw [← hP a q hq, hGF]
        simp [hY, hGq, hP b q hq]
      · exact extendById_of_notMem_range hr t
  refine ⟨k, hk1, fun z hz => ?_⟩
  rw [hk]
  show extendById ψ (T 1) (ψ (F (a, z))) = _
  have hχ : χ (F (a, z)) = 1 := by
    refine χ.one_of_mem_closedBall ?_
    exact Metric.closedBall_subset_closedBall (le_max_left L 1) (hL ⟨z, hz, rfl⟩)
  rw [extendById_apply_of_compatible hcT, hT1]
  simp [hY, hGF, hχ]

/-- A bounded track in the plane is carried to the origin by a smooth family of compactly supported
diffeomorphisms, each the identity when the track is at the origin. -/
theorem exists_translation_family {a : ℝ → EuclideanSpace ℝ (Fin 2)} (has : ContDiff ℝ ∞ a) {B : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ B) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (T U : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), IsCompact C ∧
      (ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => T z.1 z.2) ∧
      (ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => U z.1 z.2) ∧
      (∀ t q, U t (T t q) = q) ∧ (∀ t q, T t (U t q) = q) ∧ (∀ t, ∀ q ∉ C, T t q = q) ∧
      (∀ t, ∀ q ∉ C, U t q = q) ∧ (∀ t, T t (a t) = 0) ∧ ∀ t, a t = 0 → ∀ q, T t q = q := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  set L : ℝ := 2 * (|B| + 1) * (|D| + 1) with hLdef
  have hL : 0 < L := by positivity
  set T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t q => q + χ (L⁻¹ • q) • -a t with hTdef
  have hχs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => χ (L⁻¹ • z.2) := by
    have h := (χ.contDiff (n := ⊤)).comp
      ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 2))).const_smul L⁻¹)
    exact h
  have has' : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => -a z.1 := by
    have h := (has.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)))).neg
    exact h
  have hTs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => T z.1 z.2 := by
    have h := contDiff_snd.add (hχs.smul has')
    exact h
  have hTC : ∀ t, ∀ q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * L), T t q = q := by
    intro t q hq
    rw [mem_closedBall_zero_iff, not_le] at hq
    have : χ (L⁻¹ • q) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, le_inv_mul_iff₀ hL]
      linarith)
    simp [hTdef, this]
  have hsup : ∀ t, Bijective (T t) ∧ ∀ q, Injective (fderiv ℝ (T t) q) := by
    intro t
    have hX : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => χ (L⁻¹ • q) • -a t := by
      have h := ((χ.contDiff (n := ⊤)).comp
        ((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).const_smul L⁻¹)).smul
          (contDiff_const (c := -a t))
      exact h
    have hsmall : ∀ q, ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => χ (L⁻¹ • q) • -a t) q‖₊ ≤
        1 / 2 := fun q => by
      have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => χ (L⁻¹ • q) • -a t)
          ((((fderiv ℝ χ (L⁻¹ • q)).comp
            (L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))).smulRight (-a t)) q :=
        (((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp q
          ((hasFDerivAt_id q).const_smul L⁻¹)).smul_const _
      rw [← NNReal.coe_le_coe, coe_nnnorm, hd.fderiv,
        ContinuousLinearMap.norm_smulRight_apply, norm_neg]
      calc ‖(fderiv ℝ χ (L⁻¹ • q)).comp
            (L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ * ‖a t‖
          ≤ ((|D| + 1) * L⁻¹) * (|B| + 1) := by
            gcongr
            · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
                ((hD _).trans (by linarith [le_abs_self D])) ?_ (norm_nonneg _) (by positivity))
              rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le]
              exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
            · linarith [hB t, le_abs_self B]
        _ = ((1 / 2 : NNReal) : ℝ) := by rw [hLdef]; push_cast; field_simp
    obtain ⟨T', U', -, -, hUT, hTU, -, hT1, -⟩ := exists_isotopy_of_small hX hsmall
    have he' : T t = T' 1 := funext fun q => (hT1 q).symm
    refine ⟨he' ▸ ⟨LeftInverse.injective (hUT 1), RightInverse.surjective (hTU 1)⟩, ?_⟩
    obtain ⟨g, Cg, -, hg, -, -, hg1, -, hgd⟩ := isSupportedDiffeotopic_add hX hsmall
      (HasCompactSupport.intro (isCompact_closedBall _ (2 * L)) fun q hq =>
        by simpa [hTdef] using hTC t q hq)
    intro q
    have hq := hgd 1 q
    rw [hg1] at hq
    exact hq
  obtain ⟨U, hUs, hUT, hTU⟩ := exists_inverse_family hTs (fun t => (hsup t).1)
    (fun t => (hsup t).2)
  have hUC : ∀ t, ∀ q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * L), U t q = q :=
    fun t q hq => by conv_lhs => rw [← hTC t q hq, hUT]
  refine ⟨_, T, U, isCompact_closedBall 0 (2 * L), hTs, hUs, hUT, hTU, hTC, hUC, fun t => ?_,
    fun t ht q => by simp [hTdef, ht]⟩
  have : χ (L⁻¹ • a t) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hL.le,
      inv_mul_le_iff₀ hL]
    show ‖a t‖ ≤ L * 1
    nlinarith [hB t, le_abs_self B, abs_nonneg D, abs_nonneg B])
  simp [hTdef, this]

/-- A diffeomorphism supported in a small disc about a marked point and fixing it is a
representative of the trivial class, when the disc has no other marked point. -/
theorem mk_eq_one_of_supported (f : markedDiffeomorphismGroup o (P : Set M))
    {e : EuclideanSpace ℝ (Fin 2) → M} (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e)
    (hemb : Topology.IsOpenEmbedding e) {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (hf : ∀ x ∉ e '' C, (f : M ≃ₜ M) x = x) (hf0 : (f : M ≃ₜ M) (e 0) = e 0)
    (hP : range e ∩ (P : Set M) ⊆ {e 0}) :
    MappingClassGroup.mk o _ f = 1 := by
  have hinj := hemb.injective
  let f' : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
    { toEquiv := (f : M ≃ₜ M).toEquiv
      contMDiff_toFun := f.2.1.1
      contMDiff_invFun := f.2.1.2 }
  obtain ⟨Φ, hΦ, -, h0, h1, K, hK, hKe, hfix⟩ :=
    isIsotopicToIdIn_of_supported_plane he hinj hC f' hf
  -- the track of the centre
  set a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => invFun e (Φ t (e 0)) with ha
  have hrange : ∀ t, Φ t (e 0) ∈ range e := fun t => by
    by_contra hn
    have h' := hfix t _ fun hk => hn (hKe hk)
    exact hn ⟨0, ((Φ t).injective h').symm⟩
  have hea : ∀ t, e (a t) = Φ t (e 0) := fun t => invFun_eq (hrange t)
  have hcurve : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun t => Φ t (e 0) :=
    hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have has : ContDiff ℝ ∞ a := by
    refine contMDiff_iff_contDiff.1 fun t => ?_
    have hev : invFun e =ᶠ[𝓝 (e (a t))] (he (a t)).localInverse := by
      filter_upwards [((he (a t)).localInverse.open_source).mem_nhds
        (he (a t)).localInverse_mem_source] with y hy
      conv_lhs => rw [← (he (a t)).localInverse_right_inv hy]
      exact leftInverse_invFun hinj _
    have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFun e) (Φ t (e 0)) := by
      rw [← hea t]
      exact (he (a t)).localInverse_contMDiffAt.congr_of_eventuallyEq hev
    exact hs.comp t (hcurve t)
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, ‖a t‖ ≤ B := by
    have hKc : IsCompact (e ⁻¹' K) := hemb.isInducing.isCompact_preimage' hK hKe
    obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨max B 0, fun t => ?_⟩
    by_cases hk : e 0 ∈ K
    · have hmem : Φ t (e 0) ∈ K := by
        by_contra hn
        have h'' : Φ t (e 0) = e 0 := (Φ t).injective (hfix t _ hn)
        exact hn (by rw [h'']; exact hk)
      exact le_max_of_le_left (mem_closedBall_zero_iff.1 (hB (show e (a t) ∈ K by rwa [hea])))
    · have : a t = 0 := hinj (by rw [hea, hfix t _ hk])
      simp [this]
  obtain ⟨C', T, U, hC', hTs, hUs, hUT, hTU, hTC, hUC, hTa, hT0⟩ :=
    exists_translation_family has hB
  have hcompat : ∀ (S : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)), e x = e y → e (S t x) = e (S t y) :=
    fun S t x y h => by rw [hinj h]
  have hcC := hC'.image he.contMDiff.continuous
  have hTe := contMDiff_extendById_of_compatible he hcC hTs (hcompat T) hTC
  have hUe := contMDiff_extendById_of_compatible he hcC hUs (hcompat U) hUC
  have hinvext : ∀ {α β : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      (∀ t q, α t (β t q) = q) → ∀ t x,
        extendById e (α t) (extendById e (β t) x) = x := by
    intro α β h t x
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply_of_compatible (hcompat β), extendById_apply_of_compatible (hcompat α),
        h]
    · rw [extendById_of_notMem_range hx, extendById_of_notMem_range hx]
  let Ψ : ℝ → (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) := fun t => (Φ t).trans
    { toFun := extendById e (T t)
      invFun := extendById e (U t)
      left_inv := hinvext hUT t
      right_inv := hinvext hTU t
      contMDiff_toFun := hTe.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hUe.comp (contMDiff_const.prodMk contMDiff_id) }
  have hid : ∀ t, a t = 0 → ∀ x, extendById e (T t) x = x := fun t hat x => by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply_of_compatible (hcompat T)]
      rw [hT0 t hat]
    · exact extendById_of_notMem_range hx t
  have ha0 : a 0 = 0 := hinj (by rw [hea, h0])
  have ha1 : a 1 = 0 := hinj (by rw [hea, h1]; exact hf0)
  obtain ⟨k, hk1, hk⟩ := exists_trivial_of_family o Ψ (hTe.comp (contMDiff_fst.prodMk hΦ))
    (fun x => by
      show extendById e (T 0) (Φ 0 x) = x
      rw [h0, hid 0 ha0])
    (P := (P : Set M)) fun t x hx => by
      show extendById e (T t) (Φ t x) = x
      by_cases hr : x ∈ range e
      · obtain rfl : x = e 0 := hP ⟨hr, hx⟩
        rw [← hea, extendById_apply_of_compatible (hcompat T), hTa]
      · rw [hfix t x fun h => hr (hKe h), extendById_of_notMem_range hr]
  rw [← hk1]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  rw [hk]
  show (f : M ≃ₜ M) x = extendById e (T 1) (Φ 1 x)
  rw [hid 1 ha1, h1]
  rfl

/-- A diffeomorphism read as the trivial class of the plane has the trivial class. -/
theorem mk_eq_one_of_reads_one (hψ : IsPlaneChart ψ P) {p : M} (hp : range ψ = {p}ᶜ)
    {f : markedDiffeomorphismGroup o (P : Set M)} (hfp : (f : M ≃ₜ M) p = p)
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hr : Reads ψ f g) (h : MappingClassGroup.mk _ _ g = 1) :
    MappingClassGroup.mk o _ f = 1 := by
  have hU : IsOpen (ψ '' Metric.closedBall (0 : ℂ) 2)ᶜ :=
    ((isCompact_closedBall (0 : ℂ) 2).image hψ.contMDiff.continuous).isClosed.isOpen_compl
  have hpU : p ∈ (ψ '' Metric.closedBall (0 : ℂ) 2)ᶜ := fun ⟨z, _, hz⟩ => by
    have := mem_range_self (f := ψ) z
    rw [hp, hz] at this
    exact this rfl
  obtain ⟨e, he, hemb, heU, he0⟩ :=
    exists_modelSpace_embedding_subset (E := EuclideanSpace ℝ (Fin 2)) hU hpU
  set C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hB : IsOpen (e '' Metric.ball 0 1) := hemb.isOpenMap _ Metric.isOpen_ball
  have hpB : p ∈ e '' Metric.ball 0 1 := ⟨0, Metric.mem_ball_self one_pos, he0⟩
  have hK : IsCompact (ψ ⁻¹' (e '' Metric.ball 0 1)ᶜ) :=
    hψ.isOpenEmbedding.isInducing.isCompact_preimage' hB.isClosed_compl.isCompact (by
      rw [hp]
      exact fun x hx hxp => hx (mem_singleton_iff.1 hxp ▸ hpB))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := MappingClassGroup.mk_eq_one_iff.1 h
  obtain ⟨k, hk1, hk⟩ := exists_trivial_eqOn_disc (o := o) hψ hF hG hGF hFG hP R
  have hkey : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (k : M ≃ₜ M) (ψ z) = (f : M ≃ₜ M) (ψ z) :=
    fun z hz => by rw [← hr z, ← h1, ← hk z hz, h0]
  have hpP : p ∈ (P : Set M) := by
    obtain ⟨q, hq, hPq⟩ := hψ.exists_infinity
    rw [show p = q from by
      by_contra hne
      have : p ∈ range ψ := by rw [hq]; exact hne
      rw [hp] at this
      exact this rfl, hPq]
    exact mem_insert _ _
  have hkp : (k : M ≃ₜ M) p = p := by
    obtain ⟨F', G', -, -, -, -, hP', -, h1'⟩ := MappingClassGroup.mk_eq_one_iff.1 hk1
    rw [← h1', hP' 1 p hpP]
  have hsupp : MappingClassGroup.mk o _ (k⁻¹ * f) = 1 := by
    refine mk_eq_one_of_supported (k⁻¹ * f) he hemb (C := C) (isCompact_closedBall _ _)
      (fun x hx => ?_) ?_ ?_
    · have hxB : x ∉ e '' Metric.ball 0 1 := fun h' =>
        hx (image_mono Metric.ball_subset_closedBall h')
      obtain ⟨z, rfl⟩ : x ∈ range ψ := by
        rw [hp]
        exact fun h' => hxB (mem_singleton_iff.1 h' ▸ hpB)
      exact (k : M ≃ₜ M).symm_apply_eq.2 (hkey z (hR hxB)).symm
    · rw [he0]
      exact (k : M ≃ₜ M).symm_apply_eq.2 (hfp.trans hkp.symm)
    · rintro x ⟨hx, hxP⟩
      obtain ⟨q, hq, hPq⟩ := hψ.exists_infinity
      rw [hPq] at hxP
      rcases hxP with rfl | ⟨z, hz, rfl⟩
      · rw [mem_singleton_iff, he0]
        by_contra hne
        have : x ∈ range ψ := by rw [hp]; exact hne
        rw [hq] at this
        exact this rfl
      · refine absurd ⟨z, ?_, rfl⟩ (heU hx)
        simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> simp
  rw [map_mul, map_inv, hk1, inv_one, one_mul] at hsupp
  exact hsupp

/-- Two diffeomorphisms fixing the missed point have one class exactly when their readings do. -/
theorem mk_eq_mk_iff_of_reads (hψ : IsPlaneChart ψ P) {p : M} (hp : range ψ = {p}ᶜ)
    {f f' : markedDiffeomorphismGroup o (P : Set M)} (hf : (f : M ≃ₜ M) p = p)
    (hf' : (f' : M ≃ₜ M) p = p)
    {g g' : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hr : Reads ψ f g) (hr' : Reads ψ f' g') :
    MappingClassGroup.mk o _ f = MappingClassGroup.mk o _ f' ↔
      MappingClassGroup.mk _ _ g = MappingClassGroup.mk _ _ g' := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← inv_mul_eq_one (a := MappingClassGroup.mk _ _ g),
    ← map_inv, ← map_mul]
  exact ⟨mk_eq_one_of_reads hψ (hr.inv.mul hr'), mk_eq_one_of_reads_one hψ hp
    ((f : M ≃ₜ M).symm_apply_eq.2 (hf'.trans hf.symm)) (hr.inv.mul hr')⟩

end Export.SphereFour

end
