/-
Two collared manifolds glued along a piece whose rim may have corners.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimLinks

/-!
# Gluing along a piece with a patched rim

Two compact oriented manifolds `A`, `B` with collars of their boundaries `PA`, `PB` are glued
along a piece `F` of the boundaries.  Given a closed manifold `P` made of the two free parts and a
patch of the rim seen from the two sides, the glued space is a bounding manifold of `P`: its
collar is the collar of a side over the free parts and the glued collar of the rim over the patch.

## Main results

* `BordismPresentation.Signature.eventually_sideMap_eq`: near a free point the collar of the rim
  is the collar of the side.
* `BordismPresentation.Signature.exists_bounding_of_rimPatch`: the gluing.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]
  {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B]
  {oF : Manifold.Orientation J F} {oP : Manifold.Orientation J P}
  {oPA : Manifold.Orientation J PA} {oPB : Manifold.Orientation J PB}
  {ιA : F → PA} {ιB : F → PB} {β : PA → P} {γ : PB → P}
  {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))} {χ : ℝ × Z → P}
  {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
  {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB} {q : ℝ × Z → F}
  {cA : EuclideanHalfSpace 1 × PA → A} {cB : EuclideanHalfSpace 1 × PB → B}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ F] [IsManifold J ∞ PA] [ChartedSpace H' P]
  [IsManifold J ∞ P] [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A] in
/-- Near a point of the patch on the free side, a local inverse `lam` of the free map on the free
part gives the collar of the side. -/
theorem eventually_sideMap_eq (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hinj : InjOn β (offInner J ιA)) {p : ℝ × Z} (hp : p.1 < 0)
    (hpD : (halfLineMk 0, p) ∈ D) {lam : P → PA} {v : P}
    (hlam : ∀ᶠ v' in 𝓝 v, β (lam v') = v' ∧ lam v' ∉ range ιA) :
    ∀ᶠ z in 𝓝 (((halfLineMk 0 : EuclideanHalfSpace 1), v), p),
      χ z.2 = z.1.2 → sideMap cA ΞA (z.1.1, z.2) = cA (z.1.1, lam z.1.2) := by
  have h1 : Tendsto (fun z : (EuclideanHalfSpace 1 × P) × (ℝ × Z) => (z.1.1, z.2))
      (𝓝 ((halfLineMk 0, v), p)) (𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), p)) :=
    (Continuous.tendsto (by fun_prop) _)
  have h2 : Tendsto (fun z : (EuclideanHalfSpace 1 × P) × (ℝ × Z) => z.1.2)
      (𝓝 ((halfLineMk 0, v), p)) (𝓝 v) :=
    (Continuous.tendsto (by fun_prop) _)
  filter_upwards [h1.eventually (eventually_sideMap_free (c := cA) hA (z := p.2) hp hpD),
    h2.eventually hlam] with z hz hl he
  rw [hz.1]
  congr 2
  exact hinj (fun ⟨y, _, hy⟩ => hz.2.2 ⟨y, hy⟩) (fun ⟨y, _, hy⟩ => hl.2 ⟨y, hy⟩)
    (hz.2.1.trans (he.trans hl.1.symm))

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ F] [TopologicalSpace Z]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B] [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- A map which over the points `χ '' S` is the collar of the rim and over the other points is
the collar of a side. -/
theorem exists_rimCollar {S : Set (ℝ × Z)}
    (hfree : IsFreeSides oPA oPB oP ιA ιB β γ)
    (hrim : ∀ y ∈ J.boundary F, ∃ p ∈ S, χ p = β (ιA y)) :
    ∃ G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB),
      ∀ T v, ((∃ p ∈ S, χ p = v) → ∃ p ∈ S, χ p = v ∧
          G (T, v) = rimMap cA cB ιA ιB ΞA ΞB (T, p)) ∧
        ((¬∃ p ∈ S, χ p = v) →
          (∀ d ∈ offInner J ιA, β d = v → G (T, v) = GluedSpace.inl _ _ (cA (T, d))) ∧
            ∀ e ∈ offInner J ιB, γ e = v → G (T, v) = GluedSpace.inr _ _ (cB (T, e))) := by
  have hex : ∀ x : EuclideanHalfSpace 1 × P, ∃ a : Seam (pieceSide cA ιA) (pieceSide cB ιB),
      ((∃ p ∈ S, χ p = x.2) → ∃ p ∈ S, χ p = x.2 ∧
          a = rimMap cA cB ιA ιB ΞA ΞB (x.1, p)) ∧
        ((¬∃ p ∈ S, χ p = x.2) →
          (∀ d ∈ offInner J ιA, β d = x.2 → a = GluedSpace.inl _ _ (cA (x.1, d))) ∧
            ∀ e ∈ offInner J ιB, γ e = x.2 → a = GluedSpace.inr _ _ (cB (x.1, e))) := by
    rintro ⟨T, v⟩
    by_cases h : ∃ p ∈ S, χ p = v
    · obtain ⟨p, hp, hpv⟩ := h
      exact ⟨_, fun _ => ⟨p, hp, hpv, rfl⟩, fun hn => absurd ⟨p, hp, hpv⟩ hn⟩
    have hmeet : ∀ d ∈ offInner J ιA, ∀ e ∈ offInner J ιB, β d = v → γ e ≠ v := by
      intro d hd e he hdv hev
      obtain ⟨y, hy, rfl, -⟩ := hfree.meet d hd e he (hdv.trans hev.symm)
      obtain ⟨p, hp, hpv⟩ := hrim y hy
      exact h ⟨p, hp, hpv.trans hdv⟩
    rcases hfree.cover v with ⟨d, hd, hdv⟩ | ⟨e, he, hev⟩
    · exact ⟨GluedSpace.inl _ _ (cA (T, d)), fun h' => absurd h' h, fun _ =>
        ⟨fun d' hd' hv' => by rw [hfree.injOn_left hd' hd (hv'.trans hdv.symm)],
          fun e' he' hv' => absurd hv' (hmeet d hd e' he' hdv)⟩⟩
    · exact ⟨GluedSpace.inr _ _ (cB (T, e)), fun h' => absurd h' h, fun _ =>
        ⟨fun d' hd' hv' => absurd hev (hmeet d' hd' e he hv'),
          fun e' he' hv' => by rw [hfree.injOn_right he' he (hv'.trans hev.symm)]⟩⟩
  choose G hG using hex
  exact ⟨G, fun T v => hG (T, v)⟩

omit [IsManifold J ∞ P] in
/-- A map which near a point is smooth on the smooth pieces is a local embedding there. -/
theorem exists_openPartialHomeomorph_of_link [CompactSpace F] [T2Space A] [T2Space B]
    {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B}
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂)
    {G : EuclideanHalfSpace 1 × P → Seam c₁ c₂} {x : EuclideanHalfSpace 1 × P}
    {φ : EuclideanHalfSpace 1 × P → smoothPieces h₁ h₂}
    (hφ : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ x)
    (hG : ∀ᶠ z in 𝓝 x, G z = smoothPart h₁ h₂ (φ z)) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P) (Seam c₁ c₂),
      x ∈ e.source ∧ ∀ z ∈ e.source, e z = G z := by
  obtain ⟨Φ, hx, hΦ⟩ := hφ
  obtain ⟨e₂, he₂, he₂'⟩ := isLocalHomeomorph_smoothPart h₁ h₂ (φ x)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hG
  refine ⟨(Φ.toOpenPartialHomeomorph.trans e₂).restrOpen U hUo,
    ⟨⟨hx, show Φ x ∈ e₂.source by rw [← hΦ hx]; exact he₂⟩, hxU⟩, fun z hz => ?_⟩
  show e₂ (Φ z) = G z
  rw [hU z hz.2, congrFun he₂' (φ z), hΦ hz.1.1]

/-- **Gluing along a piece with a patched rim.**  The glued space is a bounding manifold of `P`
with collar which at time zero is the collar of `A` through `β` and that of `B` through `γ`. -/
theorem exists_bounding_of_rimPatch [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
    [CompactSpace F] [CompactSpace P] [T2Space P] [BoundarylessManifold J P]
    (hfree : IsFreeSides oPA oPB oP ιA ιB β γ)
    (hιA : Continuous ιA) (hιAi : Injective ιA)
    (hιA' : ∀ y, y ∉ J.boundary F → IsLocalDiffeomorphAt J J ∞ ιA y ∧ oF.PreservesAt oPA ιA y)
    (hιB : Continuous ιB) (hιBi : Injective ιB)
    (hιB' : ∀ y, y ∉ J.boundary F →
      IsLocalDiffeomorphAt J J ∞ ιB y ∧ oF.PreservesAt (-oPB) ιB y)
    {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A}
    (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA) (hiA : Injective cA)
    (hoA : (halfLine.prod oPA).Reverses oA cA)
    (hbA : ((𝓡∂ 1).prod J).boundary A = cA '' {p | p.1.1 0 = 0})
    {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B}
    (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cB) (hiB : Injective cB)
    (hoB : (halfLine.prod oPB).Reverses oB cB)
    (hbB : ((𝓡∂ 1).prod J).boundary B = cB '' {p | p.1.1 0 = 0})
    (hχ : ∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod K) J ∞ χ ((0 : ℝ), z))
    (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q)
    (hover : ∀ z z', q (0, z) = q (0, z') → IsRimOverlap χ ΞA ΞB z z')
    {Z₀ : Set Z} (hZ₀ : IsCompact Z₀)
    (hcov : ∀ y ∈ J.boundary F, ∃ z ∈ interior Z₀, q (0, z) = y) :
    ∃ (W : BordismB.Bounding J P oP) (i : A → W.carrier) (i' : B → W.carrier),
      BordismB.IsPieceGluing ((𝓡∂ 1).prod J) J (fun p => cA (p.1, ιA p.2))
        (fun p => cB (p.1, ιB p.2)) oA oB W.orientation i i' ∧
      (∀ d ∈ offInner J ιA, W.collar (halfLineMk 0, β d) = i (cA (halfLineMk 0, d))) ∧
      ∀ e ∈ offInner J ιB, W.collar (halfLineMk 0, γ e) = i' (cB (halfLineMk 0, e)) := by
  have : T2Space PA := .of_injective_continuous (f := fun d => cA (halfLineMk 0, d))
    (fun a b h => congrArg Prod.snd (hiA h))
    (hcA.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have : T2Space PB := .of_injective_continuous (f := fun d => cB (halfLineMk 0, d))
    (fun a b h => congrArg Prod.snd (hiB h))
    (hcB.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have hRA : IsClosed (range ιA) := (isCompact_range hιA).isClosed
  have hRB : IsClosed (range ιB) := (isCompact_range hιB).isClosed
  have h₁ : IsPieceCollar oF (-oA) (pieceSide cA ιA) :=
    isPieceCollar_pieceSide hcA hiA hoA hιA hιAi hιA'
  have h₂ : IsPieceCollar oF oB (pieceSide cB ιB) := by
    have ho : (halfLine.prod (-oPB)).Reverses (-oB) cB := fun p => by
      rw [Orientation.prod_neg]
      exact Orientation.PreservesAt.neg_neg (hoB p)
    have h := isPieceCollar_pieceSide hcB hiB ho hιB hιBi hιB'
    rwa [Orientation.neg_neg] at h
  obtain ⟨r₁, hr₁, hrad⟩ := exists_radius_rimMap (cA := cA) (cB := cB) hA hB
    (fun z => (hχ z).contMDiffAt.continuousAt) (fun z => (hχ z).exists_injOn) hιAi
    hfree.injOn_left hover hZ₀
  obtain ⟨r, hr, hrr, hχc⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧
      ∀ s ∈ Icc (-r) r, ∀ z ∈ Z₀, ContinuousAt χ (s, z) := by
    have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ Z₀, ContinuousAt χ (s, z) :=
      hZ₀.eventually_forall_of_forall_eventually fun z _ => by
        obtain ⟨Φ, hx, hΦ⟩ := hχ z
        filter_upwards [Φ.open_source.mem_nhds hx] with p hp
        exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp, hΦ⟩).continuousAt
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min r₁ (ε / 2), lt_min hr₁ (half_pos hε), min_le_left _ _, fun s hs => hε' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_right r₁ (ε / 2)]
  set S : Set (ℝ × Z) := Icc (-r) r ×ˢ Z₀
  have hSc : IsCompact S := isCompact_Icc.prod hZ₀
  have hsub : S ⊆ Icc (-r₁) r₁ ×ˢ Z₀ :=
    prod_mono (Icc_subset_Icc (neg_le_neg hrr) hrr) Subset.rfl
  have hdom : ∀ p ∈ S, ∀ τ : EuclideanHalfSpace 1, halfLineCoord τ < r →
      (p.1 ≤ 0 → (τ, p) ∈ sideDomain D) ∧ (0 ≤ p.1 → flipRim (τ, p) ∈ sideDomain D) :=
    fun p hp τ hτ => ⟨(hrad τ (hτ.trans_le hrr) p (hsub hp)).1,
      (hrad τ (hτ.trans_le hrr) p (hsub hp)).2.1⟩
  have h0 : halfLineCoord (halfLineMk 0) < r := by rwa [halfLineCoord_mk_of_nonneg le_rfl]
  have hnegD : ∀ p ∈ S, p.1 ≤ 0 → ((halfLineMk 0, p) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈ D :=
    fun p hp hs => unfoldChart_of_eq_zero (q := (halfLineMk 0, p)) hs
      (halfLineCoord_mk_of_nonneg le_rfl) ▸ ((hdom p hp _ h0).1 hs).2
  have hposD : ∀ p ∈ S, 0 ≤ p.1 →
      ((halfLineMk 0, (-p.1, p.2)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈ D :=
    fun p hp hs => unfoldChart_of_eq_zero (q := (halfLineMk 0, (-p.1, p.2))) (neg_nonpos.2 hs)
      (halfLineCoord_mk_of_nonneg le_rfl) ▸ ((hdom p hp _ h0).2 hs).2
  have hoffA : ∀ {d}, d ∉ range ιA → d ∈ offInner J ιA := fun hd ⟨y, _, hy⟩ => hd ⟨y, hy⟩
  have hoffB : ∀ {e}, e ∉ range ιB → e ∈ offInner J ιB := fun he ⟨y, _, hy⟩ => he ⟨y, hy⟩
  have hedgeA : ∀ y ∈ J.boundary F, ιA y ∈ offInner J ιA := fun y hy ⟨y', hy', he⟩ =>
    hy' (hιAi he ▸ hy)
  have hedgeB : ∀ y ∈ J.boundary F, ιB y ∈ offInner J ιB := fun y hy ⟨y', hy', he⟩ =>
    hy' (hιBi he ▸ hy)
  have hrimS : ∀ z ∈ interior Z₀, S ∈ 𝓝 ((0 : ℝ), z) := fun z hz =>
    prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.2 hr) hr) (mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨G, hG⟩ := exists_rimCollar (cA := cA) (cB := cB) (S := S) (ΞA := ΞA) (ΞB := ΞB) hfree
    fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hcov y hy
      exact ⟨((0 : ℝ), z), mem_of_mem_nhds (hrimS z hz), (hA.rim z).2.symm⟩
  have hGrim : ∀ T, halfLineCoord T < r → ∀ p ∈ S,
      G (T, χ p) = rimMap cA cB ιA ιB ΞA ΞB (T, p) := fun T hT p hp => by
    obtain ⟨p', hp', he, hGe⟩ := (hG T (χ p)).1 ⟨p, hp, rfl⟩
    rw [hGe]
    exact (hrad T (hT.trans_le hrr) p' (hsub hp')).2.2 p (hsub hp) he
  have hfreeA : ∀ d, d ∉ range ιA → ∃ lam : P → PA,
      lam (β d) = d ∧ ∀ᶠ x in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), β d),
        (IsLocalDiffeomorphAt J J ∞ lam x.2 ∧ oP.PreservesAt oPA lam x.2 ∧
            lam x.2 ∉ range ιA) ∧
          G x = GluedSpace.inl _ _ (cA (x.1, lam x.2)) := by
    intro d hd
    obtain ⟨hl, ho⟩ := hfree.free_left d hd
    have hlv : hl.localInverse (β d) = d := hl.localInverse_left_inv hl.localInverse_mem_target
    have hli : ∀ᶠ v' in 𝓝 (β d), (IsLocalDiffeomorphAt J J ∞ hl.localInverse v' ∧
        oP.PreservesAt oPA hl.localInverse v' ∧ hl.localInverse v' ∉ range ιA) ∧
        β (hl.localInverse v') = v' := by
      have h1 : ∀ᶠ v' in 𝓝 (β d), IsLocalDiffeomorphAt J J ∞ hl.localInverse v' := by
        filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source] with v hv
        exact hl.localInverse.isLocalDiffeomorphAt _ _ _ hv
      have h2 := (preservesAt_localInverse hl ho).eventually
        (hl.localInverse_isLocalDiffeomorphAt.contMDiffAt.of_le (by simp))
      have h3 := hl.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually
        (hRA.isOpen_compl.mem_nhds (by rw [hlv]; exact hd))
      filter_upwards [h1, h2, h3, hl.localInverse_eventuallyEq_right] with v a b c e
      exact ⟨⟨a, b, c⟩, e⟩
    refine ⟨hl.localInverse, hlv, ?_⟩
    have hk : ∀ p ∈ S, ∀ᶠ z in 𝓝 (((halfLineMk 0 : EuclideanHalfSpace 1), β d), p),
        χ z.2 = z.1.2 → rimMap cA cB ιA ιB ΞA ΞB (z.1.1, z.2) =
          GluedSpace.inl _ _ (cA (z.1.1, hl.localInverse z.1.2)) := by
      intro p hp
      by_cases he : χ p = β d
      · rcases lt_trichotomy p.1 0 with hs | hs | hs
        · filter_upwards [eventually_sideMap_eq (cA := cA) hA hfree.injOn_left hs
              (hnegD p hp hs.le) (hli.mono fun v h => ⟨h.2, h.1.2.2⟩),
            ((continuous_fst.comp continuous_snd).tendsto
              (((halfLineMk 0 : EuclideanHalfSpace 1), β d), p)).eventually
                (eventually_lt_nhds hs)] with z hz hz' h
          rw [rimMap_of_nonpos (r := (z.1.1, z.2)) (le_of_lt hz'), hz h]
        · exfalso
          have hp0 : p = ((0 : ℝ), p.2) := Prod.ext hs rfl
          rw [hp0, ← (hA.rim p.2).2] at he
          exact hd ⟨_, hfree.injOn_left (hedgeA _ (hA.rim p.2).1) (hoffA hd) he⟩
        · exfalso
          have h := hB.free _ (hposD p hp hs.le) (halfLineCoord_mk_of_nonneg le_rfl)
            (neg_lt_zero.2 hs)
          simp only [neg_neg] at h
          have hne : (ΞB (halfLineMk 0, (-p.1, p.2))).2 ∉ range ιB := fun hh =>
            (neg_lt_zero.2 hs).not_ge ((hB.mem_range_iff _ (hposD p hp hs.le)
              (halfLineCoord_mk_of_nonneg le_rfl)).1 hh)
          obtain ⟨y, -, hy, -⟩ := hfree.meet d (hoffA hd) _ (hoffB hne)
            (he.symm.trans h.1.symm)
          exact hd ⟨y, hy⟩
      · obtain ⟨U, U', hU, hU', hm, hm', hdj⟩ := t2_separation he
        have h1 : Tendsto (fun z : (EuclideanHalfSpace 1 × P) × (ℝ × Z) => χ z.2)
            (𝓝 ((halfLineMk 0, β d), p)) (𝓝 (χ p)) :=
          (hχc p.1 hp.1 p.2 hp.2).tendsto.comp (continuous_snd.tendsto _)
        filter_upwards [h1.eventually (hU.mem_nhds hm),
          ((continuous_snd.comp continuous_fst).tendsto
            (((halfLineMk 0 : EuclideanHalfSpace 1), β d), p)).eventually (hU'.mem_nhds hm')]
          with z hz hz' h
        exact absurd h (hdj.ne_of_mem hz hz')
    filter_upwards [hSc.eventually_forall_of_forall_eventually
        (P := fun x p => χ p = x.2 → rimMap cA cB ιA ιB ΞA ΞB (x.1, p) =
          GluedSpace.inl _ _ (cA (x.1, hl.localInverse x.2))) hk,
      (continuous_snd.tendsto ((halfLineMk 0 : EuclideanHalfSpace 1), β d)).eventually hli]
      with x hx hx'
    refine ⟨hx'.1, ?_⟩
    by_cases h : ∃ p ∈ S, χ p = x.2
    · obtain ⟨p, hp, hpe, hGe⟩ := (hG x.1 x.2).1 h
      exact hGe.trans (hx p hp hpe)
    · exact ((hG x.1 x.2).2 h).1 _ (hoffA hx'.1.2.2) hx'.2
  have hfreeB : ∀ e, e ∉ range ιB → ∃ lam : P → PB,
      lam (γ e) = e ∧ ∀ᶠ x in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), γ e),
        (IsLocalDiffeomorphAt J J ∞ lam x.2 ∧ oP.PreservesAt oPB lam x.2 ∧
            lam x.2 ∉ range ιB) ∧
          G x = GluedSpace.inr _ _ (cB (x.1, lam x.2)) := by
    intro e he
    obtain ⟨hl, ho⟩ := hfree.free_right e he
    have hlv : hl.localInverse (γ e) = e := hl.localInverse_left_inv hl.localInverse_mem_target
    have hli : ∀ᶠ v' in 𝓝 (γ e), (IsLocalDiffeomorphAt J J ∞ hl.localInverse v' ∧
        oP.PreservesAt oPB hl.localInverse v' ∧ hl.localInverse v' ∉ range ιB) ∧
        γ (hl.localInverse v') = v' := by
      have h1 : ∀ᶠ v' in 𝓝 (γ e), IsLocalDiffeomorphAt J J ∞ hl.localInverse v' := by
        filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source] with v hv
        exact hl.localInverse.isLocalDiffeomorphAt _ _ _ hv
      have h2 := (preservesAt_localInverse hl ho).eventually
        (hl.localInverse_isLocalDiffeomorphAt.contMDiffAt.of_le (by simp))
      have h3 := hl.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually
        (hRB.isOpen_compl.mem_nhds (by rw [hlv]; exact he))
      filter_upwards [h1, h2, h3, hl.localInverse_eventuallyEq_right] with v a b c d
      exact ⟨⟨a, b, c⟩, d⟩
    refine ⟨hl.localInverse, hlv, ?_⟩
    have hk : ∀ p ∈ S, ∀ᶠ z in 𝓝 (((halfLineMk 0 : EuclideanHalfSpace 1), γ e), p),
        χ z.2 = z.1.2 → rimMap cA cB ιA ιB ΞA ΞB (z.1.1, z.2) =
          GluedSpace.inr _ _ (cB (z.1.1, hl.localInverse z.1.2)) := by
      intro p hp
      by_cases hpe : χ p = γ e
      · rcases lt_trichotomy p.1 0 with hs | hs | hs
        · exfalso
          have h := hA.free _ (hnegD p hp hs.le) (halfLineCoord_mk_of_nonneg le_rfl) hs
          have hne : (ΞA (halfLineMk 0, p)).2 ∉ range ιA := fun hh =>
            hs.not_ge ((hA.mem_range_iff _ (hnegD p hp hs.le)
              (halfLineCoord_mk_of_nonneg le_rfl)).1 hh)
          obtain ⟨y, -, -, hy⟩ := hfree.meet _ (hoffA hne) e (hoffB he) (h.1.trans hpe)
          exact he ⟨y, hy⟩
        · exfalso
          have hp0 : p = ((0 : ℝ), p.2) := Prod.ext hs rfl
          rw [hp0, ← (hA.rim p.2).2, hfree.rim _ (hA.rim p.2).1] at hpe
          exact he ⟨_, hfree.injOn_right (hedgeB _ (hA.rim p.2).1) (hoffB he) hpe⟩
        · have hc : Continuous fun z : (EuclideanHalfSpace 1 × P) × (ℝ × Z) =>
              ((z.1, (-z.2.1, z.2.2)) : (EuclideanHalfSpace 1 × P) × (ℝ × Z)) := by fun_prop
          filter_upwards [(hc.tendsto ((halfLineMk 0, γ e), p)).eventually
              (eventually_sideMap_eq (cA := cB) (χ := fun u => χ (-u.1, u.2)) hB
                hfree.injOn_right (p := (-p.1, p.2)) (neg_lt_zero.2 hs) (hposD p hp hs.le)
                (hli.mono fun v h => ⟨h.2, h.1.2.2⟩)),
            ((continuous_fst.comp continuous_snd).tendsto
              (((halfLineMk 0 : EuclideanHalfSpace 1), γ e), p)).eventually
                (eventually_gt_nhds hs)] with z hz hz' h
          rw [rimMap, if_neg (not_le.2 (show 0 < ((z.1.1, z.2) :
            EuclideanHalfSpace 1 × (ℝ × Z)).2.1 from hz'))]
          exact congrArg _ (hz (by simpa using h))
      · obtain ⟨U, U', hU, hU', hm, hm', hdj⟩ := t2_separation hpe
        have h1 : Tendsto (fun z : (EuclideanHalfSpace 1 × P) × (ℝ × Z) => χ z.2)
            (𝓝 ((halfLineMk 0, γ e), p)) (𝓝 (χ p)) :=
          (hχc p.1 hp.1 p.2 hp.2).tendsto.comp (continuous_snd.tendsto _)
        filter_upwards [h1.eventually (hU.mem_nhds hm),
          ((continuous_snd.comp continuous_fst).tendsto
            (((halfLineMk 0 : EuclideanHalfSpace 1), γ e), p)).eventually (hU'.mem_nhds hm')]
          with z hz hz' h
        exact absurd h (hdj.ne_of_mem hz hz')
    filter_upwards [hSc.eventually_forall_of_forall_eventually
        (P := fun x p => χ p = x.2 → rimMap cA cB ιA ιB ΞA ΞB (x.1, p) =
          GluedSpace.inr _ _ (cB (x.1, hl.localInverse x.2))) hk,
      (continuous_snd.tendsto ((halfLineMk 0 : EuclideanHalfSpace 1), γ e)).eventually hli]
      with x hx hx'
    refine ⟨hx'.1, ?_⟩
    by_cases h : ∃ p ∈ S, χ p = x.2
    · obtain ⟨p, hp, hpe, hGe⟩ := (hG x.1 x.2).1 h
      exact hGe.trans (hx p hp hpe)
    · exact ((hG x.1 x.2).2 h).2 _ (hoffB hx'.1.2.2) hx'.2
  have hrimw : ∀ z ∈ interior Z₀,
      ∀ᶠ x in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), χ ((0 : ℝ), z)),
        halfLineCoord x.1 < r ∧
          (IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ (hχ z).localInverse x.2 ∧
            χ ((hχ z).localInverse x.2) = x.2) ∧
          (hχ z).localInverse x.2 ∈ S ∧
          G x = rimMap cA cB ιA ιB ΞA ΞB (x.1, (hχ z).localInverse x.2) := by
    intro z hz
    have hv : (hχ z).localInverse (χ ((0 : ℝ), z)) = ((0 : ℝ), z) :=
      (hχ z).localInverse_left_inv (hχ z).localInverse_mem_target
    have h1 : ∀ᶠ x in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), χ ((0 : ℝ), z)),
        halfLineCoord x.1 < r :=
      ((continuous_halfLineCoord.comp continuous_fst).tendsto _).eventually
        (eventually_lt_nhds (show halfLineCoord (halfLineMk 0) < r from h0))
    have h2 := (hχ z).localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually
      (show S ∈ 𝓝 ((hχ z).localInverse (χ ((0 : ℝ), z))) by rw [hv]; exact hrimS z hz)
    have h3 := (hχ z).localInverse_open_source.mem_nhds (hχ z).localInverse_mem_source
    filter_upwards [h1, (continuous_snd.tendsto
      ((halfLineMk 0 : EuclideanHalfSpace 1), χ ((0 : ℝ), z))).eventually
        (Filter.Eventually.and h2 h3)]
      with x hx ⟨hxS, hxs⟩
    have he : χ ((hχ z).localInverse x.2) = x.2 := (hχ z).localInverse_right_inv hxs
    refine ⟨hx, ⟨(hχ z).localInverse.isLocalDiffeomorphAt _ _ _ hxs, he⟩, hxS, ?_⟩
    have h := hGrim x.1 hx _ hxS
    rwa [he] at h
  have hcases : ∀ v, (∃ d, d ∉ range ιA ∧ β d = v) ∨ (∃ e, e ∉ range ιB ∧ γ e = v) ∨
      ∃ z ∈ interior Z₀, χ ((0 : ℝ), z) = v := by
    have hbd : ∀ y ∈ J.boundary F, ∃ z ∈ interior Z₀, χ ((0 : ℝ), z) = β (ιA y) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hcov y hy
      exact ⟨z, hz, (hA.rim z).2.symm⟩
    intro v
    rcases hfree.cover v with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
    · by_cases h : d ∈ range ιA
      · obtain ⟨y, rfl⟩ := h
        exact Or.inr (Or.inr (hbd y (by_contra fun hy => hd ⟨y, hy, rfl⟩)))
      · exact Or.inl ⟨d, h, rfl⟩
    · by_cases h : e ∈ range ιB
      · obtain ⟨y, rfl⟩ := h
        have hy : y ∈ J.boundary F := by_contra fun hy => he ⟨y, hy, rfl⟩
        rw [← hfree.rim y hy]
        exact Or.inr (Or.inr (hbd y hy))
      · exact Or.inr (Or.inl ⟨e, h, rfl⟩)
  have hbotA : ∀ d ∈ offInner J ιA,
      G (halfLineMk 0, β d) = GluedSpace.inl _ _ (cA (halfLineMk 0, d)) := by
    intro d hd
    by_cases h : d ∈ range ιA
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨z, hz, rfl⟩ := hcov y (by_contra fun hy => hd ⟨y, hy, rfl⟩)
      have hp := mem_of_mem_nhds (hrimS z hz)
      rw [(hA.rim z).2, hGrim _ h0 _ hp,
        rimMap_of_nonpos (r := (halfLineMk 0, ((0 : ℝ), z))) le_rfl,
        sideMap_seam hA ((hdom _ hp _ h0).1 le_rfl) rfl, halfLineCoord_mk_of_nonneg le_rfl]
    · obtain ⟨lam, hlam, hev⟩ := hfreeA d h
      rw [hev.self_of_nhds.2, hlam]
  have hbotB : ∀ e ∈ offInner J ιB,
      G (halfLineMk 0, γ e) = GluedSpace.inr _ _ (cB (halfLineMk 0, e)) := by
    intro e he
    by_cases h : e ∈ range ιB
    · obtain ⟨y, rfl⟩ := h
      have hy : y ∈ J.boundary F := by_contra fun hy => he ⟨y, hy, rfl⟩
      rw [← hfree.rim y hy, hbotA _ (hedgeA y hy)]
      exact GluedSpace.inl_seam (a := pieceEnd (pieceSide cA ιA))
        (b := pieceEnd (pieceSide cB ιB)) y
    · obtain ⟨lam, hlam, hev⟩ := hfreeB e h
      rw [hev.self_of_nhds.2, hlam]
  have hlocal : ∀ v, (∀ᶠ x in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), v),
      G x ∈ range (smoothPart h₁ h₂) → ∃ φ : _ → smoothPieces h₁ h₂,
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ x ∧
        (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ x ∧
        ∀ᶠ z in 𝓝 x, G z = smoothPart h₁ h₂ (φ z)) ∧
      ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P)
          (Seam (pieceSide cA ιA) (pieceSide cB ιB)),
        (halfLineMk 0, v) ∈ e.source ∧ ∀ x ∈ e.source, e x = G x := by
    intro v
    rcases hcases v with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨lam, -, hev⟩ := hfreeA d hd
      have hl := hev.eventually_nhds.mono fun x hx =>
        exists_link_free_left hcA hiA hoA h₁ h₂ hx.self_of_nhds.1.1 hx.self_of_nhds.1.2.1
          hx.self_of_nhds.1.2.2 x.1 (G := G) (hx.mono fun _ h => h.2)
      obtain ⟨φ, hφ, -, hφG⟩ := hl.self_of_nhds
      exact ⟨hl.mono fun x hx _ => hx, exists_openPartialHomeomorph_of_link h₁ h₂ hφ hφG⟩
    · obtain ⟨lam, -, hev⟩ := hfreeB e he
      have hl := hev.eventually_nhds.mono fun x hx =>
        exists_link_free_right hcB hiB hoB h₁ h₂ hx.self_of_nhds.1.1 hx.self_of_nhds.1.2.1
          hx.self_of_nhds.1.2.2 x.1 (G := G) (hx.mono fun _ h => h.2)
      obtain ⟨φ, hφ, -, hφG⟩ := hl.self_of_nhds
      exact ⟨hl.mono fun x hx _ => hx, exists_openPartialHomeomorph_of_link h₁ h₂ hφ hφG⟩
    · refine ⟨(hrimw z hz).eventually_nhds.mono fun x hx hxr => ?_, ?_⟩
      · obtain ⟨hT, ⟨-, -⟩, hS, hGx⟩ := hx.self_of_nhds
        by_cases hne : 0 < halfLineCoord x.1 ∨ ((hχ z).localInverse x.2).1 ≠ 0
        · have hsl : ∀ᶠ v' in 𝓝 x.2, _ :=
            ((continuous_const.prodMk continuous_id).tendsto x.2 :
              Tendsto (fun v' : P => ((x.1, v') : EuclideanHalfSpace 1 × P)) (𝓝 x.2)
                (𝓝 x)).eventually hx
          exact exists_link_rimMap hcA hiA hoA hcB hiB hoB h₁ h₂ hfree hA hB
            (hsl.mono fun v' h => h.2.1) (δ := r) (hsl.mono fun v' h τ hτ => hdom _ h.2.2.1 τ hτ)
            hT hne (hx.mono fun _ h => h.2.2.2)
        · push Not at hne
          obtain ⟨hT0, hs0⟩ := hne
          have hT0' : halfLineCoord x.1 = 0 := le_antisymm hT0 (halfLineCoord_nonneg _)
          have hm := (hdom _ hS x.1 hT).1 hs0.le
          refine absurd hxr ?_
          rw [hGx, rimMap_of_nonpos (r := (x.1, (hχ z).localInverse x.2)) hs0.le,
            sideMap_seam hA hm hs0, hT0']
          exact pieceEnd_notMem_range_smoothPart h₁ h₂ (hA.rim _).1
      · obtain ⟨e₁, he₁, he₁'⟩ := exists_openPartialHomeomorph_rimMap hA hB hcA hiA hcB hiB
          hιAi hιBi z
        obtain ⟨U, hU, hUo, hUx⟩ := eventually_nhds_iff.1 (hrimw z hz)
        refine ⟨(((OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod
          (hχ z).localInverse.toOpenPartialHomeomorph).trans e₁).restrOpen U hUo,
          ⟨⟨⟨mem_univ _, (hχ z).localInverse_mem_source⟩, ?_⟩, hUx⟩, fun x hx => ?_⟩
        · show ((halfLineMk 0, (hχ z).localInverse (χ ((0 : ℝ), z))) :
            EuclideanHalfSpace 1 × (ℝ × Z)) ∈ e₁.source
          rw [(hχ z).localInverse_left_inv (hχ z).localInverse_mem_target]
          exact he₁
        · show e₁ (x.1, (hχ z).localInverse x.2) = G x
          rw [(hU x hx.2).2.2.2]
          exact he₁' _ hx.1.2
  have ha := h₁.isClosedEmbedding_pieceEnd
  have hb := h₂.isClosedEmbedding_pieceEnd
  have : T2Space (Seam (pieceSide cA ιA) (pieceSide cB ιB)) := GluedSpace.t2Space ha hb
  have hinj0 : Injective fun v => G (halfLineMk 0, v) := by
    have hAB : ∀ d ∈ offInner J ιA, ∀ e ∈ offInner J ιB,
        G (halfLineMk 0, β d) = G (halfLineMk 0, γ e) → β d = γ e := by
      intro d hd e he h
      rw [hbotA d hd, hbotB e he] at h
      obtain ⟨y, hyA, hyB⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
      obtain rfl : d = ιA y := congrArg Prod.snd (hiA hyA)
      obtain rfl : e = ιB y := congrArg Prod.snd (hiB hyB)
      exact hfree.rim y (by_contra fun hy => hd ⟨y, hy, rfl⟩)
    intro v v' h
    rcases hfree.cover v with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩ <;>
      rcases hfree.cover v' with ⟨d', hd', rfl⟩ | ⟨e', he', rfl⟩
    · simp only [hbotA d hd, hbotA d' hd'] at h
      exact congrArg β (congrArg Prod.snd
        (hiA (GluedSpace.inl_injective ha.injective hb.injective h)))
    · exact hAB d hd e' he' h
    · exact (hAB d' hd' e he h.symm).symm
    · simp only [hbotB e he, hbotB e' he'] at h
      exact congrArg γ (congrArg Prod.snd
        (hiB (GluedSpace.inr_injective ha.injective hb.injective h)))
  obtain ⟨δ₁, hδ₁, hinj, hloc⟩ :=
    exists_height_isOpenEmbedding (G := G) (fun v => (hlocal v).2) hinj0
  obtain ⟨δ₂, hδ₂, hlink⟩ := exists_height_of_eventually fun v => (hlocal v).1
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hopen : IsOpenEmbedding (shrunkCollar G δ) :=
    isOpenEmbedding_shrunkCollar hδ
      (hinj.mono fun z (hz : halfLineCoord z.1 < δ) => hz.trans_le (min_le_left _ _))
      fun z hz => hloc z (hz.trans_le (min_le_left _ _))
  have hσd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap (SmoothReparam.shrink δ)) (id : P → P)) :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (SmoothReparam.shrink_zero hδ)
  have hσo : (halfLine.prod oP).Preserves (halfLine.prod oP)
      (Prod.map (halfLineMap (SmoothReparam.shrink δ)) (id : P → P)) :=
    Orientation.preserves_prodMap_halfLineMap oP (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (div_pos hδ four_pos)
      fun t ht => SmoothReparam.shrink_of_le hδ ht
  have hzero : ∀ v, shrunkCollar G δ (halfLineMk 0, v) = G (halfLineMk 0, v) := fun v =>
    shrunkCollar_of_lt hδ (by
      show halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]; linarith)
  have hlink' : ∀ x, shrunkCollar G δ x ∈ range (smoothPart h₁ h₂) →
      ∃ φ : _ → smoothPieces h₁ h₂,
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ x ∧
        (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ x ∧
        ∀ᶠ z in 𝓝 x, shrunkCollar G δ z = smoothPart h₁ h₂ (φ z) := by
    intro x hx
    set σ := Prod.map (halfLineMap (SmoothReparam.shrink δ)) (id : P → P)
    obtain ⟨φ, hφ, hφo, hφG⟩ := hlink (σ x)
      ((halfLineCoord_halfLineMap_shrink_lt hδ x.1).trans_le (min_le_right _ _)) hx
    refine ⟨φ ∘ σ, IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) _ (hσd x) hφ,
      Orientation.PreservesAt.comp (f := σ) (g := φ) hφo ?_ (hφ.mdifferentiableAt (by simp))
        ((hσd x).mdifferentiableAt (by simp)), ?_⟩
    · exact (hσo x).neg_neg
    · exact (hσd.contMDiff.continuous.tendsto x).eventually hφG
  have hz0 : ∀ p : EuclideanHalfSpace 1 × PA, p.1.1 0 = 0 → p = (halfLineMk 0, p.2) := fun p hp =>
    Prod.ext (halfLine_ext (hp.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
  have hz0' : ∀ p : EuclideanHalfSpace 1 × PB, p.1.1 0 = 0 → p = (halfLineMk 0, p.2) := fun p hp =>
    Prod.ext (halfLine_ext (hp.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
  obtain ⟨W, eW, hW, hWG⟩ := exists_bounding_of_completion h₁ h₂ hopen hlink'
    (fun y hy => ⟨(halfLineMk 0, β (ιA y)), (hzero _).trans (hbotA _ (hedgeA y hy))⟩)
    (fun a ha' hna => by
      rw [hbA] at ha'
      obtain ⟨p, hp, rfl⟩ := ha'
      rw [hz0 p hp] at hna ⊢
      have hd : p.2 ∉ range ιA := fun ⟨y, hy⟩ => hna ⟨y, by simp [pieceEnd, pieceSide, hy]⟩
      exact ⟨(halfLineMk 0, β p.2), halfLineCoord_mk_of_nonneg le_rfl,
        (hzero _).trans (hbotA _ (hoffA hd))⟩)
    (fun b hb' hnb => by
      rw [hbB] at hb'
      obtain ⟨p, hp, rfl⟩ := hb'
      rw [hz0' p hp] at hnb ⊢
      have he : p.2 ∉ range ιB := fun ⟨y, hy⟩ => hnb ⟨y, by simp [pieceEnd, pieceSide, hy]⟩
      exact ⟨(halfLineMk 0, γ p.2), halfLineCoord_mk_of_nonneg le_rfl,
        (hzero _).trans (hbotB _ (hoffB he))⟩)
  refine ⟨W, _, _, hW, fun d hd => ?_, fun e he => ?_⟩
  · rw [hWG, hzero, hbotA d hd]
    rfl
  · rw [hWG, hzero, hbotB e he]
    rfl

end BordismPresentation.Signature

end
