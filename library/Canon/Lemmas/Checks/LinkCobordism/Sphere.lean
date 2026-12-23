/-
Surfaces between links in the product of the three-sphere with an interval come from link cobordisms
in Euclidean space.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Checks.SphereCobordism.ProperSurface
import Canon.Lemmas.Knot.Cobordism.EmbeddedRibbon
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Skein.SphereRotation

/-!
# Link cobordisms in the product of the three-sphere with an interval

A cobordism of the literature between two links of the three-sphere is an oriented surface properly
embedded in `S³ × [0, 1]`.  It misses the line over some point of the sphere, so a rotation of the
sphere takes it to `ℝ³ × [0, 1]`.  There an isotopy which keeps the heights and fixes the boundary
moves it to the surface of a link cobordism of the library.  The heights being the same, a ribbon
concordance becomes a ribbon concordance.

## Main definition

* `Checks.LinkCobordism.Represents`: a link cobordism of `ℝ³` represents a surface of `S³ × [0, 1]`.

## Main results

* `Checks.LinkCobordism.exists_represents`
* `Checks.LinkCobordism.exists_represents_isRibbonConcordance`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot Knot.OrientedSurface Checks.SphereCobordism

noncomputable section

namespace Checks.LinkCobordism

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space of the three-sphere. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {n₀ n₁ : ℕ}

section Prolongation

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {l₀ : Link 𝓘(ℝ, E3) E3 n₀}
  {l₁ : Link 𝓘(ℝ, E3) E3 n₁} {g : F → E3 × ℝ} {C : Set (E3 × ℝ)}
  {c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)}

/-- A surface prolonged by cylinders is the surface of a link cobordism, whose forms are positive on
the positive pairs of tangent vectors taken in the opposite order. -/
theorem exists_linkCobordism_of_isProlongation [CompactSpace F] (hg : Continuous g)
    (h : IsProlongation (fun v => (collarCoframe v).swap) l₀ l₁ o g C c) :
    ∃ S : LinkCobordism l₀ l₁, S.surface = range g ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
      IsPositive o x u v ↔ 0 < wedge (S.coframe (g x)) (tangentMap g x v) (tangentMap g x u) := by
  have hw : ∀ (ab : ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)) (u v : E3 × ℝ),
      wedge ab.swap v u = wedge ab u v := fun ab u v => by
    simp only [wedge, Prod.fst_swap, Prod.snd_swap]
    ring
  refine ⟨⟨C, fun z => (c z).swap, fun p hp => ?_, h.inter_eq ▸ isCompact_range hg, ?_, ?_⟩,
    h.inter_eq, fun x u v => ?_⟩
  · obtain ⟨V, φ, hφ, q, hq, hqp⟩ := h.exists_chart p hp
    refine ⟨_, _, hφ.comp_swap fun r hr => ?_, q.swap, by simpa using hq, by simpa using hqp⟩
    have h1 := hφ.wedge_pos hr
    rw [← hw, wedge_swap] at h1
    linarith
  · obtain ⟨ε, hε, hb⟩ := h.bottom
    exact ⟨ε, hε, fun t ht => ⟨(hb t ht).1, fun i s => by rw [(hb t ht).2, Prod.swap_swap]⟩⟩
  · obtain ⟨ε, hε, hb⟩ := h.top
    exact ⟨ε, hε, fun t ht => ⟨(hb t ht).1, fun i s => by rw [(hb t ht).2, Prod.swap_swap]⟩⟩
  · rw [h.isPositive_iff, hw]

end Prolongation

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [CompactSpace F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {L₀ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₀} {L₁ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₁}
  {f : F → Metric.sphere (0 : E4) 1 × unitInterval}

/-- A surface in the product of the three-sphere with an interval misses the line over some point
of the sphere. -/
theorem exists_forall_fst_ne (hf : ContMDiff (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) ∞ f) :
    ∃ p : Metric.sphere (0 : E4) 1, ∀ x, (f x).1 ≠ p := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) F
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E4) 1
      fun q : ℝ × F => q.1 • ((f q.2).1 : E4) :=
    contMDiff_fst.smul (((contMDiff_coe_sphere (n := 3)).comp
      (contMDiff_fst.comp (hf.of_le (by simp)))).comp contMDiff_snd)
  have hd := Manifold.dense_compl_image_of_contMDiffOn isOpen_univ hs.contMDiffOn (by simp)
  obtain ⟨z, hz, hz0⟩ := hd.exists_mem_open isOpen_compl_singleton
    (⟨EuclideanSpace.single 0 1, by simp⟩ : ({(0 : E4)}ᶜ : Set E4).Nonempty)
  refine ⟨⟨‖z‖⁻¹ • z, ?_⟩, fun x hx => hz ⟨(‖z‖, x), mem_univ _, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  · show ‖z‖ • ((f x).1 : E4) = z
    rw [hx, smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]

/-- The link cobordism `S` of `ℝ³` **represents** the oriented surface `f` of `S³ × [0, 1]` between
the links `L₀` and `L₁`: the end of a path `R` of rotations of the sphere carries the two links to
those of `S` and the surface to a surface of `ℝ³ × [0, 1]`, which moves by an isotopy `H`, keeping
the heights and fixing the boundary, to the surface of `S`.  In the convention of the library its
orientation is the opposite one. -/
def Represents {l₀ : Link (𝓡 3) E3 n₀} {l₁ : Link (𝓡 3) E3 n₁} (S : LinkCobordism l₀ l₁)
    (L₀ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₀) (L₁ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₁)
    (o : Manifold.Orientation (𝓡∂ 2) F) (f : F → Metric.sphere (0 : E4) 1 × unitInterval) : Prop :=
  ∃ (R : ℝ → E4 ≃ₗᵢ[ℝ] E4) (H : ℝ → F → E3 × ℝ),
    R 0 = LinearIsometryEquiv.refl ℝ E4 ∧ (ContDiff ℝ ∞ fun q : ℝ × E4 => R q.1 q.2) ∧
    L₀.rotate (R 1) = l₀.toSphere ∧ L₁.rotate (R 1) = l₁.toSphere ∧
    (∀ x, (stereoInv (H 0 x).1 : E4) = R 1 (f x).1) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E3 × ℝ) ∞ (fun q : ℝ × F => H q.1 q.2) ∧
    (∀ r, Function.Injective (H r) ∧ ∀ x, Function.Injective (tangentMap (H r) x)) ∧
    (∀ r x, (H r x).2 = (f x).2) ∧ (∀ r x, (𝓡∂ 2).IsBoundaryPoint x → H r x = H 0 x) ∧
    S.surface = range (H 1) ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x), IsPositive o x u v ↔
      0 < wedge (S.coframe (H 1 x)) (tangentMap (H 1) x v) (tangentMap (H 1) x u)

/-- **Every surface of the literature is represented by a link cobordism.** -/
theorem exists_represents (hf : IsCobordism L₀ L₁ o f) :
    ∃ (l₀ : Link (𝓡 3) E3 n₀) (l₁ : Link (𝓡 3) E3 n₁) (S : LinkCobordism l₀ l₁),
      Represents S L₀ L₁ o f := by
  -- a rotation taking a missed point to the pole
  obtain ⟨p, hp⟩ := exists_forall_fst_ne hf.contMDiff
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole p
  have hpole : ∀ x : Metric.sphere (0 : E4) 1, x ≠ p → Manifold.sphereEquiv (R 1) x ≠ spherePole :=
    fun x hx h => hx (Subtype.ext ((R 1).injective ((congrArg Subtype.val h).trans hR1.symm)))
  have hισ : ∀ x : Metric.sphere (0 : E4) 1, x ≠ spherePole → stereoInv (stereoProj x) = x :=
    fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  -- the two links
  have hlink : ∀ {n : ℕ} (L : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n), (∀ i s, L i s ≠ p) →
      ∃ l : Link (𝓡 3) E3 n, L.rotate (R 1) = l.toSphere := by
    intro n L hL
    have hσinj : InjOn (fun y : Metric.sphere (0 : E4) 1 => stereoProj y) {spherePole}ᶜ :=
      fun x hx y hy hxy => by
        rw [← hισ x hx, ← hισ y hy]
        exact congrArg stereoInv hxy
    obtain ⟨l, -, hl⟩ := Link.exists_isSmoothFamily_comp contMDiffOn_stereoProj_coe hσinj
      (Link.injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
        contMDiffOn_stereoProj_coe hισ)
      (Link.isSmoothFamily_const (L.rotate (R 1))) fun _ i s => hpole _ (hL i s)
    refine ⟨l 0, ?_⟩
    ext i s
    rw [Link.toSphere_apply, hl, hισ (L.rotate (R 1) i s) (hpole _ (hL i s))]
  have hmiss : ∀ {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n} {a : ℝ},
      IsEnd o (incl ∘ f) L.coeSphere a → ∀ i s, L i s ≠ p := by
    intro n L a hL i s h
    obtain ⟨x, hx⟩ := (hL.1 (L i s)).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
    exact hp x ((Subtype.ext (congrArg Prod.fst hx)).trans h)
  obtain ⟨l₀, hl₀⟩ := hlink L₀ (hmiss hf.bottom)
  obtain ⟨l₁, hl₁⟩ := hlink L₁ (hmiss hf.top)
  -- the inclusion of `ℝ³ × [0, 1]`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E3 × ℝ → E4 × ℝ, Φ = fun z => ((R 1).symm (stereoInv z.1), z.2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : E4 × ℝ → E3 × ℝ, Q = fun z => (stereoProj (R 1 z.1), z.2) := ⟨_, rfl⟩
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [hΦ]
    exact (((R 1).symm.toContinuousLinearEquiv.contDiff.comp contDiff_coe_stereoInv).comp
      contDiff_fst).prodMk contDiff_snd
  have hQΦ : ∀ z, Q (Φ z) = z := fun z => by simp [hQ, hΦ, stereoProj_stereoInv]
  have hQs : ∀ z, DifferentiableAt ℝ Q (Φ z) := fun z => by
    have h1 : IsOpen {y : E4 | y 3 ≠ 1} :=
      isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const
    have h2 : R 1 (Φ z).1 ∈ {y : E4 | y 3 ≠ 1} := by
      rw [hΦ]
      simpa using stereoInv_apply_three_ne_one z.1
    have h3 := ((contDiffOn_stereoProj.contDiffAt (h1.mem_nhds h2)).comp (Φ z)
      ((R 1).toContinuousLinearEquiv.contDiff.comp contDiff_fst).contDiffAt).prodMk contDiffAt_snd
    rw [hQ]
    exact h3.differentiableAt (by simp)
  have hΦ' : Differentiable ℝ Φ := hΦs.differentiable (by simp)
  have hΦd : ∀ z, Function.Injective (fderiv ℝ Φ z) := fun z => by
    have h1 := (hQs z).hasFDerivAt.comp z (hΦ' z).hasFDerivAt
    have h2 := (h1.congr_of_eventuallyEq (.of_forall fun w => (hQΦ w).symm)).unique
      (hasFDerivAt_id z)
    exact Function.LeftInverse.injective (g := fderiv ℝ Q (Φ z)) fun v => DFunLike.congr_fun h2 v
  have hΦl : ∀ {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n} {l : Link (𝓡 3) E3 n},
      L.rotate (R 1) = l.toSphere → ∀ i s t, Φ (l i s, t) = (L.coeSphere i s, t) := by
    intro n L l h i s t
    have h1 : (stereoInv (l i s) : E4) = R 1 (L i s) :=
      congrArg (fun L' : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n => (L' i s : E4)) h.symm
    rw [hΦ]
    simp only [h1]
    exact Prod.ext ((R 1).symm_apply_apply _) rfl
  -- the surface in `ℝ³ × [0, 1]`
  obtain ⟨g, hg⟩ : ∃ g : F → E3 × ℝ, g = fun x => (stereoProj (R 1 (f x).1), ((f x).2 : ℝ)) :=
    ⟨_, rfl⟩
  have hgp : ∀ x, (stereoInv (g x).1 : E4) = R 1 (f x).1 := fun x => by
    rw [hg]
    exact congrArg Subtype.val (hισ _ (hpole _ (hp x)))
  have hg2 : ∀ x, (g x).2 = (f x).2 := fun x => by rw [hg]
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ g := by
    rw [hg]
    exact (contMDiffOn_stereoProj_coe.comp_contMDiff
      (((Manifold.contMDiff_sphereEquiv (R 1)).of_le le_top).comp
        (contMDiff_fst.comp hf.contMDiff)) fun x => hpole _ (hp x)).prodMk_space
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hf.contMDiff))
  have hΦg : Φ ∘ g = incl ∘ f := funext fun x => by
    rw [Function.comp_apply, hΦ]
    simp only [hgp, hg2]
    exact Prod.ext ((R 1).symm_apply_apply _) rfl
  have hend : ∀ {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n} {l : Link (𝓡 3) E3 n} {a : ℝ},
      L.rotate (R 1) = l.toSphere → IsEnd o (incl ∘ f) L.coeSphere a → IsEnd o g l a :=
    fun hl h => IsEnd.of_comp (hΦg ▸ h) hΦ' (Function.LeftInverse.injective hQΦ) hΦd
      (fun z => by rw [hΦ]) (hΦl hl) (hgs.mdifferentiable (by simp))
  have hgi : Function.Injective g :=
    .of_comp (f := Φ) (hΦg ▸ injective_incl.comp hf.injective)
  have hgd : ∀ x, Function.Injective (tangentMap g x) := fun x u v huv => by
    have h1 := hf.injective_tangentMap x
    rw [← hΦg] at h1
    refine h1 ?_
    rw [tangentMap_comp (hΦ' _) (hgs.mdifferentiable (by simp) x),
      tangentMap_comp (hΦ' _) (hgs.mdifferentiable (by simp) x), huv]
  obtain ⟨H, hH, hHi, hH0, hHh, -, hHb, C, c, hC⟩ := exists_isotopy_isProlongation
    (e := fun v => (collarCoframe v).swap) (fun v hv => by
      have h1 := wedge_collarCoframe_pos hv
      simp only [wedge, Prod.fst_swap, Prod.snd_swap] at h1 ⊢
      linarith) hgs hgi hgd (fun x => hg2 x ▸ (f x).2.2)
    (fun x => by rw [hg2]; exact hf.isBoundaryPoint_iff x)
    (fun x hx => by simp only [hg2]; exact hf.not_isCriticalPoint hx)
    (hend hl₀ hf.bottom) (hend hl₁ hf.top)
  obtain ⟨S, hS, hSo⟩ := exists_linkCobordism_of_isProlongation
    (hH.comp (contMDiff_const.prodMk contMDiff_id)).continuous hC
  exact ⟨l₀, l₁, S, R, H, hR0, hRs, hl₀, hl₁, fun x => by rw [hH0, hgp], hH, hHi,
    fun r x => by rw [hHh, hg2], fun r x hx => by rw [hHb r x hx, hH0], hS, hSo⟩

/-- **Ribbon concordances of the literature are represented by ribbon concordances.**  Let every
component of the surface be an annulus with a point at height `0` and a point at height `1`, and let
the height be a Morse function on the surface whose critical points have the index `0` or `1`. -/
theorem exists_represents_isRibbonConcordance (hf : IsCobordism L₀ L₁ o f)
    (ha : ∀ x : F, Nonempty (connectedComponent x ≃ₜ Circle × unitInterval) ∧
      (∃ y ∈ connectedComponent x, (f y).2 = 0) ∧ ∃ y ∈ connectedComponent x, (f y).2 = 1)
    (hm : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => ((f y).2 : ℝ)) x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) (fun y => ((f y).2 : ℝ)) x ∧
        Manifold.morseIndexB (𝓡∂ 2) (fun y => ((f y).2 : ℝ)) x ≤ 1) :
    ∃ (l₀ : Link (𝓡 3) E3 n₀) (l₁ : Link (𝓡 3) E3 n₁) (S : LinkCobordism l₀ l₁),
      Represents S L₀ L₁ o f ∧ S.IsRibbonConcordance := by
  obtain ⟨l₀, l₁, S, h⟩ := exists_represents hf
  have h' := h
  obtain ⟨-, H, -, -, -, -, -, hH, hHi, hHh, -, hS, -⟩ := h'
  have hHs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ (H 1) := hH.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨l₀, l₁, S, h, (S.isConcordance_iff_of_surface_eq
    (hHs.continuous.isClosedEmbedding (hHi 1).1).isEmbedding hS).2 fun x => ?_,
    S.hasRibbonHeight_of_surface_eq hHs (hHi 1).2 hS fun x => by simpa only [hHh] using hm x⟩
  simpa only [hHh, Icc.coe_eq_zero, Icc.coe_eq_one] using ha x

end Checks.LinkCobordism
