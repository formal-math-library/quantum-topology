/-
Shears of the thickened surface along the levels of an equation of the boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.CollarExtension
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Canon.Lemmas.Manifold.CollarConj

/-!
# Seams of two collars

Near the boundary the projection of one collar differs from that of another by diffeomorphisms of
the boundary, one for each level of a regular equation `h`.  Cut off, they give an isotopy of
`X × ℝ` which keeps `h` and the height, fixes the level set `t² = h` and turns, on the slice,
the one projection into the other near the boundary.

Route: the point `(s, m, t)` of a collar map with height `s` goes to `(s, μ σ₁ (μ σ₂)⁻¹ m, t)`
with the times `σ₁` and `σ₂` equal where `t² = s`.

## Main results

* `DefectTQFT.FRS.IsCollar.exists_heightCollarMap`: collar maps whose height is `h`.
* `DefectTQFT.FRS.IsCollar.exists_seamFamily`: the isotopy.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- A self-map of the cylinder over the bottom of a collar which fixes the bottom and has
injective differential at one of its points is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_bottom (c : BoundaryCollar X)
    {g : EuclideanHalfSpace 1 × c.base.carrier → EuclideanHalfSpace 1 × c.base.carrier}
    (hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g)
    (hg0 : ∀ n, g (halfLineMk 0, n) = (halfLineMk 0, n)) (m : c.base.carrier)
    (hinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) g (halfLineMk 0, m))) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g (halfLineMk 0, m) := by
  refine isLocalDiffeomorphAt_of_comp_left c.injective (c.isLocalDiffeomorph _)
    (isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv
      (c.isLocalDiffeomorph.contMDiff.comp hg) m ?_
      (Eventually.of_forall fun n => c.mem_boundary_iff.2 ⟨n, ?_⟩))
  · rw [mfderiv_comp _ (c.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    exact ((c.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_of_injective hinj)
  · rw [Function.comp_apply, hg0]
    rfl

/-- **A collar map whose height is a given regular equation of the boundary**, near the
boundary, and whose lines are there those of a given collar. -/
theorem IsCollar.exists_heightCollarMap [T2Space X] [CompactSpace X] {d : X → ℝ} {π : X → X}
    (hd : IsCollar d π) {h : X → ℝ} (hh : IsBoundaryDefining h) (c : BoundaryCollar X) :
    ∃ (C : EuclideanHalfSpace 1 × c.base.carrier → X) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C ∧ Injective C ∧
      (∀ m, C (halfLineMk 0, m) = c.point 0 m) ∧
      ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < ε →
        h (C p) = halfLineCoord p.1 ∧ π (C p) = c.point 0 p.2 := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨C, hC, hCi, -, hCe, -⟩ := hd.exists_collarMap c (K := ∅) isClosed_empty (by simp)
  have hC0 : ∀ m, C (halfLineMk 0, m) = c.point 0 m := fun m => by
    obtain ⟨e1, e2⟩ := hCe (halfLineMk 0, m) (by rw [hzero]; exact zero_le_one)
    rw [← e2, hd.2.2.1 _ ((hd.1.eq_zero_iff _).1 (e1.trans hzero))]
  obtain ⟨r, hr, hrpos, hrh⟩ := HalfSpace.exists_contMDiff_pos_eq_mul hd.1.contMDiff hd.1.nonneg
    hd.1.eq_zero_iff hd.1.mfderiv_ne_zero hh.contMDiff hh.nonneg hh.eq_zero_iff hh.mfderiv_ne_zero
  -- the height in the collar map
  set ρ : EuclideanHalfSpace 1 × c.base.carrier → ℝ := fun p => r (C p) with hρdef
  have hρ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ ρ := hr.comp hC.contMDiff
  have hco : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  set Ψ : EuclideanHalfSpace 1 × c.base.carrier → EuclideanHalfSpace 1 × c.base.carrier :=
    fun p => (halfLineMk (ρ p * halfLineCoord p.1), p.2) with hΨdef
  have hnn : ∀ p, 0 ≤ ρ p * halfLineCoord p.1 := fun p =>
    mul_nonneg (hrpos _).le (halfLineCoord_nonneg _)
  have hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ Ψ :=
    (contMDiff_halfLineMk_comp (hρ.mul hco) hnn).prodMk contMDiff_snd
  have hΨ0 : ∀ m, Ψ (halfLineMk 0, m) = (halfLineMk 0, m) := fun m => by
    simp only [hΨdef, hzero, mul_zero]
  have hΨd : ∀ m, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ Ψ
      (halfLineMk 0, m) := fun m => by
    refine isLocalDiffeomorphAt_bottom c hΨ hΨ0 m ?_
    set p₀ : EuclideanHalfSpace 1 × c.base.carrier := (halfLineMk 0, m)
    set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ p₀
    set P : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ _) with hPdef
    have hP : ∀ q, HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ)
        (fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1) q P := fun q =>
      (hasMFDerivAt_halfLineCoord q.1).comp q (hasMFDerivAt_fst q)
    have h1 := (hP (Ψ p₀)).comp p₀ (hΨ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hρ.mdifferentiableAt (by simp) (x := p₀)).hasMFDerivAt.mul (hP p₀)
    have hfun : ((fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1) ∘ Ψ) =
        ρ * fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1 :=
      funext fun p => halfLineCoord_mk_of_nonneg (hnn p)
    rw [hfun] at h1
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h3 := congrArg
      (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v)
      (h1.mfderiv.symm.trans h2.mfderiv)
    have hv2 : v.2 = 0 := by
      have := mfderiv_apply_snd_of_snd_eq (hΨ.mdifferentiableAt (by simp) (x := p₀))
        (fun _ => rfl) v
      rw [← this]
      exact congrArg Prod.snd hv
    have h4 : ρ p₀ * v.1 0 = 0 := by
      let Dρ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ρ p₀
      have h3' : P (D v) = ρ p₀ * P v + halfLineCoord p₀.1 * Dρ v := h3
      have hP0 : halfLineCoord p₀.1 = 0 := hzero
      rw [show D v = 0 from hv, map_zero, hP0, zero_mul, add_zero] at h3'
      exact h3'.symm
    refine Prod.ext ?_ hv2
    ext i
    rw [Subsingleton.elim i 0]
    exact (mul_eq_zero.1 h4).resolve_left (hrpos _).ne'
  -- the new collar map
  set V := {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ Ψ p}
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd⟩ :=
    exists_height_interpolation hVo hΨd (fun q hq => hq) hΨ0
  have hA0 : ∀ m, A (halfLineMk 0, m) = 0 := fun m => by
    rw [hAnear _ (show halfLineCoord (halfLineMk 0) < εA by rw [hzero]; exact hεA), hΨ0, hzero]
  set e := fun q : EuclideanHalfSpace 1 × c.base.carrier => (halfLineMk (A q), q.2) with hedef
  have hebij : Bijective e := bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd
  have heq : ∀ q : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord q.1 < εA → e q = Ψ q := by
    intro q hq
    refine Prod.ext ?_ rfl
    show halfLineMk (A q) = _
    rw [hAnear q hq, halfLineMk_coord]
  have heloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ e := fun q => by
    by_cases hq : 0 < halfLineCoord q.1
    · exact isLocalDiffeomorphAt_prodMk_halfLineMk hAsm hAnn hAd hq
    · have hq0 : q = (halfLineMk 0, q.2) := Prod.ext (halfLine_ext (by
        rw [hzero]; linarith [halfLineCoord_nonneg q.1])) rfl
      rw [hq0]
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hΨd q.2) ?_
      filter_upwards [(isOpen_lt hco.continuous continuous_const).mem_nhds
        (show halfLineCoord (halfLineMk 0) < εA by rw [hzero]; exact hεA)] with q' hq'
      exact (heq q' hq').symm
  set E := heloc.diffeomorphOfBijective hebij
  have hE : ∀ q, E q = e q := fun _ => rfl
  have he0 : ∀ m, E.symm (halfLineMk 0, m) = (halfLineMk 0, m) := fun m => by
    conv_lhs => rw [show ((halfLineMk 0, m) : EuclideanHalfSpace 1 × c.base.carrier) =
      E (halfLineMk 0, m) by rw [hE, hedef]; simp [hA0]]
    exact E.symm_apply_apply _
  obtain ⟨ε, hε, hεO⟩ := exists_forall_halfLineCoord_lt_mem
    ((isOpen_lt hco.continuous (continuous_const (y := min εA 1))).preimage E.symm.continuous)
    fun m => by
      show halfLineCoord (E.symm (halfLineMk 0, m)).1 < min εA 1
      rw [he0, hzero]
      exact lt_min hεA one_pos
  refine ⟨C ∘ E.symm, ε, hε, fun p =>
    IsLocalDiffeomorphAt.comp _ _ (E.symm.isLocalDiffeomorph p) (hC _),
    hCi.comp E.symm.injective, fun m => by rw [Function.comp_apply, he0, hC0], fun p hp => ?_⟩
  set q := E.symm p
  have hq : halfLineCoord q.1 < min εA 1 := hεO p hp
  have hpq : e q = p := E.apply_symm_apply p
  obtain ⟨hd1, hπ1⟩ := hCe q (hq.le.trans (min_le_right _ _))
  refine ⟨?_, hπ1.trans (by rw [← hpq])⟩
  show h (C q) = _
  rw [hrh, hd1, ← hpq, heq q (hq.trans_le (min_le_left _ _))]
  exact (halfLineCoord_mk_of_nonneg (hnn q)).symm

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- A family of self-maps of a collar moves the surface smoothly in the parameters and the
point. -/
theorem contMDiff_collarConj_family [T2Space X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [CompactSpace M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : EuclideanHalfSpace 1 × M → X} (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C)
    (hinj : Injective C) {Θ : F → EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M}
    (hΘ : ContMDiff (𝓘(ℝ, F).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun z : F × (EuclideanHalfSpace 1 × M) => Θ z.1 z.2) {R : ℝ}
    (hR : ∀ f q, R ≤ halfLineCoord q.1 → Θ f q = q) :
    ContMDiff (𝓘(ℝ, F).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun z : F × X => collarConj C (Θ z.1) z.2 := by
  rintro ⟨f, w⟩
  by_cases hw : w ∈ range C
  · obtain ⟨q, rfl⟩ := hw
    have hq := hC q
    have h1 : ContMDiffAt (𝓘(ℝ, F).prod (𝓡∂ 2)) (𝓘(ℝ, F).prod ((𝓡∂ 1).prod (𝓡 1))) ∞
        (fun z : F × X => (z.1, hq.localInverse z.2)) (f, C q) :=
      contMDiffAt_fst.prodMk (hq.localInverse_contMDiffAt.comp (f, C q) contMDiffAt_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, F).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun z : F × X => C (Θ z.1 (hq.localInverse z.2))) (f, C q) :=
      hC.contMDiff.contMDiffAt.comp _ (hΘ.contMDiffAt.comp _ h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source)] with z hz
    conv_lhs => rw [← hq.localInverse_right_inv hz]
    exact collarConj_apply hinj _ _
  · have hw' : w ∉ C '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_image_halfLineCoord_le hC.contMDiff.continuous R).isOpen_compl.mem_nhds hw')]
      with z hz
    exact collarConj_of_notMem_image hinj (hR z.1) hz

/-- **The moves along the boundary**: in the levels near the boundary the projection of a collar
is a diffeomorphism of the bottom of a collar map. -/
theorem IsCollar.exists_boundaryMoves [T2Space X] {d : X → ℝ} {π : X → X} (hd : IsCollar d π)
    (c : BoundaryCollar X) [Nonempty c.base.carrier]
    {C : EuclideanHalfSpace 1 × c.base.carrier → X}
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C)
    (hC0 : ∀ m, C (halfLineMk 0, m) = c.point 0 m) {δ : ℝ} (hδ : 0 < δ)
    (hδd : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < δ → d (C p) < 1) :
    ∃ (δ₂ : ℝ) (g G : EuclideanHalfSpace 1 × c.base.carrier →
        EuclideanHalfSpace 1 × c.base.carrier), 0 < δ₂ ∧ δ₂ ≤ δ ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g ∧
      (∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < δ₂ →
        ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ G p) ∧
      (∀ p, (g p).1 = p.1) ∧ (∀ m, g (halfLineMk 0, m) = (halfLineMk 0, m)) ∧
      (∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < δ₂ →
        g (G p) = p ∧ G (g p) = p) ∧
      ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < δ₂ / 4 →
        π (C p) = c.point 0 (g p).2 := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hπbd : ∀ x, d x ≤ 1 → π x ∈ (𝓡∂ 2).boundary X := fun x hx => (hd.2.2.2.2.mapsTo hx).1
  -- the maps of the boundary
  set sq := shrunkCollar C δ with hsqdef
  have hsq : ∀ p, ∃ q, halfLineCoord q.1 < δ ∧ C q = sq p := fun p =>
    shrunkCollar_mem_image C hδ p
  set g : EuclideanHalfSpace 1 × c.base.carrier → EuclideanHalfSpace 1 × c.base.carrier :=
    fun p => (p.1, (invFun c.map (π (sq p))).2) with hgdef
  have hgπ : ∀ p, c.point 0 (g p).2 = π (sq p) := fun p => by
    obtain ⟨q, hq, he⟩ := hsq p
    have hd1 : d (C q) < 1 := hδd q hq
    obtain ⟨m, hm⟩ := c.mem_boundary_iff.1 (hπbd (sq p) (he ▸ hd1.le))
    show c.map (halfLineMk 0, (invFun c.map (π (sq p))).2) = _
    rw [← hm, show c.point 0 m = c.map (halfLineMk 0, m) from rfl, leftInverse_invFun c.injective]
  have hgs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g := fun p => by
    obtain ⟨q, hq, he⟩ := hsq p
    have hd1 : d (sq p) ≤ 1 := he ▸ (hδd q hq).le
    have hl := c.isLocalDiffeomorph (halfLineMk 0, (g p).2)
    have hlx : c.map (halfLineMk 0, (g p).2) = π (sq p) := hgπ p
    have h1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun p' => hl.localInverse (π (sq p'))) p :=
      (hlx ▸ hl.localInverse_contMDiffAt).comp p ((hd.2.1 _ hd1).comp p
        ((isLocalDiffeomorph_shrunkCollar hC hδ).contMDiff p))
    refine contMDiffAt_fst.prodMk ((contMDiffAt_snd.comp p h1).congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ p' in 𝓝 p, π (sq p') ∈ hl.localInverse.source := by
      refine ContinuousAt.preimage_mem_nhds (f := fun p' => π (sq p')) ?_
        (hl.localInverse.open_source.mem_nhds ?_)
      · exact (hd.2.1 _ hd1).continuousAt.comp
          ((isLocalDiffeomorph_shrunkCollar hC hδ).contMDiff p).continuousAt
      · rw [← hlx]
        exact hl.localInverse_mem_source
    filter_upwards [hev] with p' hp'
    show (invFun c.map (π (sq p'))).2 = (hl.localInverse (π (sq p'))).2
    conv_lhs => rw [← hl.localInverse_right_inv hp']
    rw [leftInverse_invFun c.injective]
  have hg0 : ∀ m, g (halfLineMk 0, m) = (halfLineMk 0, m) := fun m => by
    have hs0 : sq (halfLineMk 0, m) = c.point 0 m := by
      rw [hsqdef, shrunkCollar_of_lt hδ
        (show halfLineCoord (halfLineMk 0) < δ / 4 by rw [hzero]; linarith), hC0]
    refine Prod.ext rfl ?_
    show (invFun c.map (π (sq (halfLineMk 0, m)))).2 = m
    rw [hs0, hd.2.2.1 _ (c.mem_boundary_iff.2 ⟨m, rfl⟩)]
    exact congrArg Prod.snd (leftInverse_invFun c.injective (halfLineMk 0, m))
  have hgloc : ∀ m, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g
      (halfLineMk 0, m) := fun m => by
    refine isLocalDiffeomorphAt_bottom c hgs hg0 m
      ((injective_mfderiv_iff_of_fst_eq (hgs.mdifferentiableAt (by simp)) fun _ => rfl).2 ?_)
    rw [show (fun y => (g ((halfLineMk 0, m).1, y)).2) = id from
      funext fun n => congrArg Prod.snd (hg0 n), mfderiv_id]
    exact injective_id
  -- injective near the bottom
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0 })
  set S₀ : Set (EuclideanHalfSpace 1 × c.base.carrier) :=
    ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ univ with hS₀
  have hS₀g : ∀ p ∈ S₀, g p = p := fun p hp => by
    rw [show p = (halfLineMk 0, p.2) from Prod.ext hp.1 rfl, hg0]
  obtain ⟨T₀, hT₀, hT₀inj⟩ := (show InjOn g S₀ from fun p hp q hq hpq => by
      rwa [hS₀g p hp, hS₀g q hq] at hpq).exists_mem_nhdsSet
    (isCompact_singleton.prod isCompact_univ) (fun p _ => hgs.continuous.continuousAt)
    fun p hp => by
      rw [show p = (halfLineMk 0, p.2) from Prod.ext hp.1 rfl]
      obtain ⟨Φ, hxΦ, hΦ⟩ := hgloc p.2
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun y hy z hz hyz =>
        Φ.toPartialEquiv.injOn hy hz ((hΦ hy).symm.trans (hyz.trans (hΦ hz)))⟩
  set T := interior T₀ ∩
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g p}
  have hTo : IsOpen T := isOpen_interior.inter (isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, hΦ⟩)
  have hTinj : InjOn g T := hT₀inj.mono fun p hp => interior_subset hp.1
  have hT0 : ∀ m, ((halfLineMk 0, m) : EuclideanHalfSpace 1 × c.base.carrier) ∈ T := fun m =>
    ⟨subset_interior_iff_mem_nhdsSet.2 hT₀ ⟨rfl, mem_univ m⟩, hgloc m⟩
  have himgo : IsOpen (g '' T) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hx.2
    rw [hΦ hxΦ]
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hTo.inter Φ.open_source) inter_subset_right).mem_nhds
        (mem_image_of_mem _ ⟨hx, hxΦ⟩)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := exists_forall_halfLineCoord_lt_mem (hTo.inter himgo) fun m =>
    ⟨hT0 m, _, hT0 m, hg0 m⟩
  set δ₂ := min δ₁ δ with hδ₂def
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ hδ
  set G := invFunOn g T with hGdef
  have hGs : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 < δ₂ →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ G p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := (hδ₁T p (hp.trans_le (min_le_left _ _))).2
    exact (isLocalDiffeomorphAt_invFunOn hTo hTinj hq hq.2).contMDiffAt
  refine ⟨δ₂, g, G, hδ₂, min_le_right _ _, hgs, hGs, fun _ => rfl, hg0, fun p hp =>
    ⟨invFunOn_eq (hδ₁T p (hp.trans_le (min_le_left _ _))).2,
      hTinj.leftInvOn_invFunOn (hδ₁T p (hp.trans_le (min_le_left _ _))).1⟩, fun p hp => ?_⟩
  have h1 := hgπ p
  rw [hsqdef, shrunkCollar_of_lt hδ (show halfLineCoord p.1 < δ / 4 by
    linarith [min_le_right δ₁ δ])] at h1
  exact h1.symm

/-- **Seams**: an isotopy of `X × ℝ` which keeps the equation `h` and the height, fixes the
level set `t² = h`, keeps the slice and its normal, fixes the boundary of the slice and what is
over a closed set of interior points, and at time `1` turns near the boundary the projection of
the second collar into that of the first. -/
theorem IsCollar.exists_seamFamily [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {d d₀ : X → ℝ} {π π₀ : X → X}
    (hd : IsCollar d π) (hd₀ : IsCollar d₀ π₀) {h : X → ℝ} (hh : IsBoundaryDefining h)
    {K : Set X} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X) :
    ∃ (Φ : ℝ → (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ))
      (B : ℝ → X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ X),
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × (X × ℝ) => Φ z.1 z.2) ∧
      Φ 0 = Diffeomorph.refl _ _ ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × X => B z.1 z.2) ∧
      B 0 = Diffeomorph.refl _ _ ∞ ∧ (∀ v x, Φ v (x, 0) = (B v x, 0)) ∧
      (∀ v x, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (x, 0)
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)) ∧
      (∀ v, ∀ x ∈ (𝓡∂ 2).boundary X, B v x = x) ∧
      (∀ v (p : X × ℝ), p.1 ∈ K → Φ v p = p) ∧
      (∀ v p, (Φ v p).2 = p.2 ∧ h (Φ v p).1 = h p.1) ∧
      (∀ v (p : X × ℝ), p.2 ^ 2 = h p.1 → Φ v p = p) ∧
      ∀ x ∈ (𝓡∂ 2).boundary X, (fun y => π₀ (B 1 y)) =ᶠ[𝓝 x] π := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding o (isClosed_empty (X := X)) (empty_subset _)
  rcases isEmpty_or_nonempty c.base.carrier with hM | hM
  · have hb : ∀ x, x ∉ (𝓡∂ 2).boundary X := fun x hx =>
      isEmptyElim (c.mem_boundary_iff.1 hx).choose
    exact ⟨fun _ => Diffeomorph.refl _ _ ∞, fun _ => Diffeomorph.refl _ _ ∞, contMDiff_snd, rfl,
      contMDiff_snd, rfl, fun _ _ => rfl, fun _ _ => by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl,
      fun x hx => absurd hx (hb x)⟩
  obtain ⟨C, ε, hε, hC, hCi, hC0, hCe⟩ := hd₀.exists_heightCollarMap hh c
  have hco : Continuous fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hK0 : ∀ m, C (halfLineMk 0, m) ∉ K := fun m hm => by
    rw [hC0] at hm
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := X)).le_bot
      ⟨hKi hm, c.mem_boundary_iff.2 ⟨m, rfl⟩⟩
  obtain ⟨δ₀, hδ₀, hδ₀O⟩ := exists_forall_halfLineCoord_lt_mem
    (O := C ⁻¹' ({x | d x < 1} ∩ Kᶜ))
    (((isOpen_lt hd.1.contMDiff.continuous continuous_const).inter hK.isOpen_compl).preimage
      hC.contMDiff.continuous) fun m => ⟨by
        show d (C (halfLineMk 0, m)) < 1
        rw [hC0, (hd.1.eq_zero_iff _).2 (c.mem_boundary_iff.2 ⟨m, rfl⟩)]
        exact one_pos, hK0 m⟩
  set δ := min δ₀ ε with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hε
  obtain ⟨δ₂, g, G, hδ₂, hδ₂δ, hgs, hGs, hg1, hg0, hgG, hgπ⟩ :=
    hd.exists_boundaryMoves c hC hC0 hδ fun p hp => (hδ₀O p (hp.trans_le (min_le_left _ _))).1
  -- the moves along the boundary and their composites
  set μ : ℝ → c.base.carrier → c.base.carrier := fun σ m => (g (halfLineMk σ, m)).2 with hμdef
  set ν : ℝ → c.base.carrier → c.base.carrier := fun σ m => (G (halfLineMk σ, m)).2 with hνdef
  have hmk : ∀ {σ}, σ < δ₂ → halfLineCoord (halfLineMk σ) < δ₂ := fun {σ} hσ => by
    rw [halfLineCoord_mk]
    exact max_lt hσ hδ₂
  have hμν : ∀ σ, σ < δ₂ → ∀ m, μ σ (ν σ m) = m ∧ ν σ (μ σ m) = m := fun σ hσ m => by
    constructor
    · obtain ⟨h1, -⟩ := hgG (halfLineMk σ, m) (hmk hσ)
      have h2 : (G (halfLineMk σ, m)).1 = halfLineMk σ :=
        (hg1 _).symm.trans (congrArg Prod.fst h1)
      show (g (halfLineMk σ, (G (halfLineMk σ, m)).2)).2 = m
      rw [show ((halfLineMk σ, (G (halfLineMk σ, m)).2) : EuclideanHalfSpace 1 × c.base.carrier) =
        G (halfLineMk σ, m) from Prod.ext h2.symm rfl, h1]
    · show (G (halfLineMk σ, (g (halfLineMk σ, m)).2)).2 = m
      rw [show ((halfLineMk σ, (g (halfLineMk σ, m)).2) : EuclideanHalfSpace 1 × c.base.carrier) =
        g (halfLineMk σ, m) from Prod.ext (hg1 (halfLineMk σ, m)).symm rfl,
        (hgG _ (hmk hσ)).2]
  have hν0 : ∀ m, ν 0 m = m := fun m => by
    have := (hμν 0 hδ₂ m).2
    rwa [show μ 0 m = m from congrArg Prod.snd (hg0 m)] at this
  -- the times
  have hab : δ₂ / 8 < δ₂ / 4 := by linarith
  set τ : ℝ → ℝ → ℝ → ℝ := fun v s w =>
    Real.smoothTransition v * (1 - SmoothReparam.step (δ₂ / 8) (δ₂ / 4) s) *
      SmoothReparam.shrink δ₂ w with hτdef
  have hτnn : ∀ v s w, 0 ≤ w → 0 ≤ τ v s w := fun v s w hw =>
    mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg v)
      (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))) (SmoothReparam.shrink_nonneg hδ₂ hw)
  have hτlt : ∀ v s w, 0 ≤ w → τ v s w < δ₂ := fun v s w hw => by
    refine lt_of_le_of_lt (mul_le_of_le_one_left (SmoothReparam.shrink_nonneg hδ₂ hw) ?_)
      (SmoothReparam.shrink_lt hδ₂ w)
    exact mul_le_one₀ (Real.smoothTransition.le_one v)
      (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
      (sub_le_self _ (SmoothReparam.step_nonneg _ _ _))
  have hτ00 : ∀ v s, τ v s 0 = 0 := fun v s => by
    simp only [hτdef, SmoothReparam.shrink_zero hδ₂, mul_zero]
  have hτfar : ∀ v s w, δ₂ / 4 ≤ s → τ v s w = 0 := fun v s w hs => by
    simp only [hτdef, SmoothReparam.step_of_ge hab hs, sub_self, mul_zero, zero_mul]
  let Θ : Bool → ℝ × ℝ → EuclideanHalfSpace 1 × c.base.carrier →
      EuclideanHalfSpace 1 × c.base.carrier := fun b f q =>
    (q.1, μ (τ f.1 (halfLineCoord q.1) (if b then halfLineCoord q.1 else f.2 ^ 2))
      (ν (τ f.1 (halfLineCoord q.1) (if b then f.2 ^ 2 else halfLineCoord q.1)) q.2))
  have hΘsm : ∀ b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) => Θ b z.1 z.2 := by
    intro b
    have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
        fun z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) => halfLineCoord z.2.1 :=
      contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)
    have hw : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
        fun z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) => z.1.2 ^ 2 :=
      ((contDiff_snd.pow 2).contMDiff).comp contMDiff_fst
    have hτs : ∀ {w : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) → ℝ},
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞ w →
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
          fun z => τ z.1.1 (halfLineCoord z.2.1) (w z) := fun {w} hw =>
      ((Real.smoothTransition.contDiff.contMDiff.comp
        (contDiff_fst.contMDiff.comp contMDiff_fst)).mul
          ((contDiff_const.sub (SmoothReparam.contDiff_step _ _)).contMDiff.comp hs)).mul
        ((SmoothReparam.contDiff_shrink δ₂).contMDiff.comp hw)
    have hnnw : ∀ (b : Bool) (z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier)),
        0 ≤ (if b then halfLineCoord z.2.1 else z.1.2 ^ 2) := fun b z => by
      split_ifs
      exacts [halfLineCoord_nonneg _, sq_nonneg _]
    have key : ∀ b' : Bool, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
        fun z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) =>
          τ z.1.1 (halfLineCoord z.2.1) (if b' then halfLineCoord z.2.1 else z.1.2 ^ 2) := fun b' => by
      cases b'
      · simpa using hτs hw
      · simpa using hτs hs
    intro z
    have hin : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) (𝓡 1) ∞
        (fun z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier) =>
          ν (τ z.1.1 (halfLineCoord z.2.1) (if b then z.1.2 ^ 2 else halfLineCoord z.2.1)) z.2.2)
        z := by
      have hk := key (!b)
      have hn : ∀ z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier),
          (if (!b) then halfLineCoord z.2.1 else z.1.2 ^ 2) =
            (if b then z.1.2 ^ 2 else halfLineCoord z.2.1) := fun z => by cases b <;> rfl
      simp only [hn] at hk
      have hnn' : ∀ z : (ℝ × ℝ) × (EuclideanHalfSpace 1 × c.base.carrier),
          0 ≤ (if b then z.1.2 ^ 2 else halfLineCoord z.2.1) := fun z => hn z ▸ hnnw _ z
      exact contMDiffAt_snd.comp z ((hGs _ (hmk (hτlt _ _ _ (hnn' z)))).comp z
        (((contMDiff_halfLineMk_comp hk fun z => hτnn _ _ _ (hnn' z)) z).prodMk
          ((contMDiff_snd.comp contMDiff_snd) z)))
    exact (contMDiffAt_fst.comp z contMDiffAt_snd).prodMk (contMDiffAt_snd.comp z
      ((hgs _).comp z (((contMDiff_halfLineMk_comp (key b) fun z => hτnn _ _ _ (hnnw b z)) z).prodMk
        hin)))
  have hΘfar : ∀ b f (q : EuclideanHalfSpace 1 × c.base.carrier),
      δ₂ / 4 ≤ halfLineCoord q.1 → Θ b f q = q := fun b f q hq => by
    refine Prod.ext rfl ?_
    simp only [Θ, hτfar _ _ _ hq, hν0]
    exact (congrArg Prod.snd (hg0 q.2) :)
  have hΘinv : ∀ b f q, Θ (!b) f (Θ b f q) = q := fun b f q => by
    refine Prod.ext rfl ?_
    cases b
    · simp only [Θ, Bool.not_false, Bool.false_eq_true, if_false, if_true]
      rw [(hμν _ (hτlt _ _ _ (sq_nonneg _)) _).2,
        (hμν _ (hτlt _ _ _ (halfLineCoord_nonneg _)) _).1]
    · simp only [Θ, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      rw [(hμν _ (hτlt _ _ _ (halfLineCoord_nonneg _)) _).2,
        (hμν _ (hτlt _ _ _ (sq_nonneg _)) _).1]
  -- the moves of the surface
  have hLsm : ∀ b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun z : (ℝ × ℝ) × X => collarConj C (Θ b z.1) z.2 := fun b =>
    contMDiff_collarConj_family hC hCi (hΘsm b) fun f q hq => hΘfar b f q hq
  have hLinv : ∀ b f x, collarConj C (Θ (!b) f) (collarConj C (Θ b f) x) = x := fun b f x => by
    rw [collarConj_collarConj hCi]
    exact collarConj_of_forall_eq hCi (hΘinv b f) x
  have hin : ∀ b, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × (X × ℝ) => (collarConj C (Θ b (z.1, z.2.2)) z.2.1, z.2.2) := fun b =>
    ((hLsm b).comp ((contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  let Φ : ℝ → (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ) := fun v =>
    { toFun := fun p => (collarConj C (Θ true (v, p.2)) p.1, p.2)
      invFun := fun p => (collarConj C (Θ false (v, p.2)) p.1, p.2)
      left_inv := fun p => Prod.ext (hLinv true (v, p.2) p.1) rfl
      right_inv := fun p => Prod.ext (hLinv false (v, p.2) p.1) rfl
      contMDiff_toFun := (hin true).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hin false).comp (contMDiff_const.prodMk contMDiff_id) }
  have hBsm : ∀ b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun z : ℝ × X => collarConj C (Θ b (z.1, 0)) z.2 := fun b =>
    (hLsm b).comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)
  let B : ℝ → X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ X := fun v =>
    { toFun := collarConj C (Θ true (v, 0))
      invFun := collarConj C (Θ false (v, 0))
      left_inv := hLinv true (v, 0)
      right_inv := hLinv false (v, 0)
      contMDiff_toFun := (hBsm true).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hBsm false).comp (contMDiff_const.prodMk contMDiff_id) }
  have hoff : ∀ b f x, x ∉ C '' {q | halfLineCoord q.1 ≤ δ₂ / 4} →
      collarConj C (Θ b f) x = x := fun b f x hx =>
    collarConj_of_notMem_image hCi (hΘfar b f) hx
  have hKoff : ∀ x ∈ K, x ∉ C '' {q | halfLineCoord q.1 ≤ δ₂ / 4} := by
    rintro _ hx ⟨q, hq, rfl⟩
    have : halfLineCoord q.1 < δ₀ := by
      linarith [show halfLineCoord q.1 ≤ δ₂ / 4 from hq, hδ₂δ, min_le_left δ₀ ε]
    exact (hδ₀O q this).2 hx
  have hCh : ∀ q : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord q.1 ≤ δ₂ / 4 →
      h (C q) = halfLineCoord q.1 := fun q hq => (hCe q (by
    linarith [hδ₂δ, min_le_right δ₀ ε])).1
  have hθ0 : ∀ b t q, Θ b (0, t) q = q := fun b t q => by
    refine Prod.ext rfl ?_
    simp only [Θ, hτdef, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, hν0]
    exact (congrArg Prod.snd (hg0 q.2) :)
  refine ⟨Φ, B, hin true, Diffeomorph.ext fun p => ?_, hBsm true, Diffeomorph.ext fun x => ?_,
    fun v x => rfl, fun v x => ?_, fun v x hx => ?_, fun v p hp => ?_, fun v p => ⟨rfl, ?_⟩,
    fun v p hp => ?_, fun x hx => ?_⟩
  · exact Prod.ext (collarConj_of_forall_eq hCi (hθ0 true p.2) p.1) rfl
  · exact collarConj_of_forall_eq hCi (hθ0 true 0) x
  · -- even in the height
    set f : ℝ → X := fun t => collarConj C (Θ true (v, t)) x with hf
    have hfs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f :=
      (hLsm true).comp ((contMDiff_const.prodMk_space contMDiff_id).prodMk contMDiff_const)
    have heven : f ∘ (fun t : ℝ => -t) = f := funext fun t => by
      simp only [hf, Function.comp_apply, Θ, neg_sq]
    have hf0 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (1 : ℝ) = 0 := by
      have hgen : ∀ g : ℝ → X, MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 2) g →
          g ∘ (fun t : ℝ => -t) = g → mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g 0 (1 : ℝ) = 0 := fun g hg he => by
        have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0
            (-ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (0 : ℝ)).neg).hasMFDerivAt
        have h1 := ((hg (-(0 : ℝ))).hasMFDerivAt.comp (0 : ℝ) hneg).mfderiv
        rw [he, neg_zero] at h1
        have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
            -(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g 0 (1 : ℝ)) := by
          refine (congrArg (fun L => L (1 : ℝ)) h1).trans ?_
          exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g 0) (1 : ℝ)
        have key : ∀ a : EuclideanSpace ℝ (Fin 2), a = -a → a = 0 := fun a ha => by
          have h3 : (2 : ℝ) • a = 0 := by
            rw [two_smul]
            nth_rewrite 2 [ha]
            exact add_neg_cancel a
          exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
        exact key _ h2
      exact hgen f (hfs.mdifferentiable (by simp)) heven
    have hi : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (x, t)) 0
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) x (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have h1 := (((Φ v).mdifferentiable (by simp) (x, 0)).hasMFDerivAt.comp (0 : ℝ) hi).mfderiv
    have h2 := ((hfs.mdifferentiableAt (by simp) (x := (0 : ℝ))).hasMFDerivAt.prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))).mfderiv
    have e : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (x, 0)
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
      congrArg (fun L => L (1 : ℝ)) (h1.symm.trans h2)
    rw [e, hf0]
    rfl
  · obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
    show collarConj C (Θ true (v, 0)) _ = _
    rw [← hC0, collarConj_apply hCi]
    congr 1
    refine Prod.ext rfl ?_
    simp only [Θ, hzero, hτ00, zero_pow (by norm_num : 2 ≠ 0), if_true, hν0]
    exact congrArg Prod.snd (hg0 m)
  · exact Prod.ext (hoff _ _ _ (hKoff _ hp)) rfl
  · show h (collarConj C (Θ true (v, p.2)) p.1) = h p.1
    by_cases hp : p.1 ∈ C '' {q | halfLineCoord q.1 ≤ δ₂ / 4}
    · obtain ⟨q, hq, hqp⟩ := hp
      rw [← hqp, collarConj_apply hCi, hCh q hq, hCh (Θ true (v, p.2) q) hq]
    · rw [hoff _ _ _ hp]
  · refine Prod.ext ?_ rfl
    show collarConj C (Θ true (v, p.2)) p.1 = p.1
    by_cases hp1 : p.1 ∈ C '' {q | halfLineCoord q.1 ≤ δ₂ / 4}
    · obtain ⟨q, hq, hqp⟩ := hp1
      rw [← hqp] at hp ⊢
      rw [hCh q hq] at hp
      refine collarConj_apply_of_eq hCi (Prod.ext rfl ?_)
      simp only [Θ, if_true, hp]
      exact (hμν _ (hτlt _ _ _ (halfLineCoord_nonneg _)) _).1
    · exact hoff _ _ _ hp1
  · -- the projections agree near the boundary
    obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
    obtain ⟨Φ₀, hmΦ, hΦ₀⟩ := hC (halfLineMk 0, m)
    have hopen : C '' {q | halfLineCoord q.1 < δ₂ / 8} ∈ 𝓝 (c.point 0 m) := by
      rw [← hC0]
      exact (hC.isLocalHomeomorph.isOpenMap _ (isOpen_lt hco continuous_const)).mem_nhds
        (mem_image_of_mem C (show halfLineCoord (halfLineMk 0) < δ₂ / 8 by
          rw [hzero]; linarith))
    filter_upwards [hopen] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    have hq8 : halfLineCoord q.1 ≤ δ₂ / 8 := le_of_lt hq
    show π₀ (collarConj C (Θ true (1, 0)) (C q)) = π (C q)
    rw [collarConj_apply hCi, (hCe (Θ true (1, 0) q) (show halfLineCoord q.1 < ε by
      linarith [hδ₂δ, min_le_right δ₀ ε, halfLineCoord_nonneg q.1])).2]
    have hσ : τ 1 (halfLineCoord q.1) (halfLineCoord q.1) = halfLineCoord q.1 := by
      simp only [hτdef, Real.smoothTransition.one_of_one_le le_rfl,
        SmoothReparam.step_of_le hab hq8, sub_zero, one_mul,
        SmoothReparam.shrink_of_le hδ₂ (show halfLineCoord q.1 ≤ δ₂ / 4 by linarith)]
    simp only [Θ, if_true, zero_pow (by norm_num : 2 ≠ 0), hτ00, hν0, hσ, hμdef, halfLineMk_coord]
    exact (hgπ q (by linarith [show halfLineCoord q.1 < δ₂ / 8 from hq])).symm

end DefectTQFT.FRS

end
