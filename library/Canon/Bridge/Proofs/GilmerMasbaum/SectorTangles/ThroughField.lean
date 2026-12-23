/-
One field through the cylinder glued between a filling and a test.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BlackboardFlat
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PositivePieces
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughPieces

/-!
# One field through the cylinder

A bordism, the cylinder over a surface with banded points and a third bordism are glued, and
links of the outer two end in products at the strands of cables.  Then one smooth field of the
glued manifold is a field along the bands of both links and the strips across both seams, is
vertical in coordinates round the points where these read the strips of the points flatly, and is
outside the surfaces of these strips there and along the lines of the strands to the seams.  So
it is a field along all bands of flat pictures carried into the cylinder.

## Main results

* `GilmerMasbaum.exists_throughField`.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology
open BordismB Manifold

namespace GilmerMasbaum

open Canon.Skein (IsPositiveEmbedding vertical)
open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (pieceVel pieceWidth IsFieldAlong flatPt)
open _root_.Skein (IsRelLinkParam productEnd seamStrip endGerm)
open _root_.Skein.KRel (coreDom)

/-- The vertical field of positive coordinates is smooth over their image. -/
theorem exists_verticalField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Canon.ManifoldOrientation I M} {ι : Type*} {Φ : ι → Space → M}
    (hΦ : ∀ i, IsPositiveEmbedding o (Φ i))
    (hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) :
    ∃ Z : M → E,
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle I M)) (⋃ i, range (Φ i)) ∧
        ∀ i z, Z (Φ i z) = mfderiv (𝓡 3) I (Φ i) z vertical := by
  classical
  let Z : M → E := fun x => if hx : ∃ iz : ι × Space, Φ iz.1 iz.2 = x then
    mfderiv (𝓡 3) I (Φ hx.choose.1) hx.choose.2 vertical else 0
  have hZ : ∀ i z, Z (Φ i z) = mfderiv (𝓡 3) I (Φ i) z vertical := by
    intro i z
    have hex : ∃ iz : ι × Space, Φ iz.1 iz.2 = Φ i z := ⟨(i, z), rfl⟩
    refine (dif_pos hex).trans ?_
    have hi : hex.choose.1 = i := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (mem_range_self hex.choose.2) ⟨z, hex.choose_spec.symm⟩
    generalize hq : hex.choose = q at hi ⊢
    obtain ⟨i', z'⟩ := q
    obtain rfl : i' = i := hi
    have e : Φ i' z' = Φ i' z := by simpa [hq] using hex.choose_spec
    rw [(hΦ i').1.injective e]
  refine ⟨Z, fun x hx => ?_, hZ⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨z, rfl⟩ := hi
  have hv : ContMDiffAt I (𝓡 3).tangent ∞
      (fun y : M => (⟨invFun (Φ i) y, vertical⟩ : TangentBundle (𝓡 3) Space)) (Φ i z) :=
    (Bundle.contMDiffAt_totalSpace
      (f := fun y : M => (⟨invFun (Φ i) y, vertical⟩ : TangentBundle (𝓡 3) Space))).2
      ⟨Canon.Skein.BoxAlgebra.contMDiffAt_invFun (hΦ i) z,
        (contMDiffAt_const (c := (vertical : Space))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp)⟩
  refine (((hΦ i).2.1.contMDiff_tangentMap le_rfl _).comp _ hv).congr_of_eventuallyEq ?_
    |>.contMDiffWithinAt
  filter_upwards [(hΦ i).1.isOpen_range.mem_nhds (mem_range_self z)] with y ⟨w, hw⟩
  subst hw
  simp only [comp_apply, tangentMap]
  rw [leftInverse_invFun (hΦ i).1.injective w, hZ]

/-- The derivatives of a piece in a surface through a line of a strand. -/
theorem pieceVel_pieceWidth_strand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Γ : ℝ × ℝ → M} {n : ℕ} (r : Fin n) {v : ℝ}
    (hΓ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I Γ (strandPlace n r 0, v)) :
    ∃ k : ℝ, 0 < k ∧
      pieceVel I (fun q => Γ (strandPlace n r (-q.2), q.1)) v =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (strandPlace n r 0, v) ((0 : ℝ), (1 : ℝ)) : E) ∧
      pieceWidth I (fun q => Γ (strandPlace n r (-q.2), q.1)) v =
        -k • (mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (strandPlace n r 0, v) ((1 : ℝ), (0 : ℝ)) : E) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
  obtain ⟨k, hk, hlin⟩ : ∃ k : ℝ, 0 < k ∧ ∀ t, strandPlace n r t = strandPlace n r 0 + k * t :=
    ⟨3 / (4 * n), by positivity, fun t => by
      simp only [strandPlace, _root_.Skein.cableStrand]
      field_simp
      ring⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, L =
      ((-k) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) := ⟨_, rfl⟩
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((strandPlace n r (-q.2), q.1) : ℝ × ℝ)) L (v, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => strandPlace n r 0 + (-k) * q.2)
        ((-k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, 0) :=
      (hasFDerivAt_snd.const_mul (-k)).const_add _
    refine hL ▸ (h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).prodMk
      hasFDerivAt_fst
    show strandPlace n r (-q.2) = _
    rw [hlin]
    ring
  have hΓ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I Γ
      ((fun q : ℝ × ℝ => ((strandPlace n r (-q.2), q.1) : ℝ × ℝ)) (v, 0)) := by
    simpa using hΓ
  have key : ∀ u : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Γ (strandPlace n r (-q.2), q.1)) (v, 0) u : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (strandPlace n r 0, v) (L u) := fun u => by
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (Γ ∘ fun q : ℝ × ℝ => ((strandPlace n r (-q.2), q.1) : ℝ × ℝ)) (v, 0) u : E) = _
    rw [(hΓ'.hasMFDerivAt.comp ((v, 0) : ℝ × ℝ) hA.hasMFDerivAt).mfderiv,
      show ((strandPlace n r 0, v) : ℝ × ℝ) = (fun q : ℝ × ℝ =>
        ((strandPlace n r (-q.2), q.1) : ℝ × ℝ)) (v, 0) by simp]
    rfl
  refine ⟨k, hk, (key (1, 0)).trans ?_, (key (0, 1)).trans ?_⟩
  · rw [show L (1, 0) = ((0, 1) : ℝ × ℝ) by simp [hL]]
  · rw [show L (0, 1) = (-k) • ((1, 0) : ℝ × ℝ) by simp [hL]]
    exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (strandPlace n r 0, v)) (-k) _

variable {S : ExtendedSurface} (P : WRT.BandedPoints S) {M R : ClosedOrientedManifold 2}
  {W₁ : BordismB M S.surface} {W₃ : BordismB S.surface R} {WZ : BordismB M S.surface}
  {j₁ : W₁.carrier → WZ.carrier} {j₂ : (BordismB.cylinder S.surface).carrier → WZ.carrier}
  {X : BordismB M R} {g₁ : WZ.carrier → X.carrier} {g₂ : W₃.carrier → X.carrier}

set_option maxHeartbeats 1000000 in
/-- **The field through the cylinder.** -/
theorem exists_throughField (h : IsGluing W₁ (BordismB.cylinder S.surface) WZ j₁ j₂)
    (h' : IsGluing WZ W₃ X g₁ g₂) {θ : Fin P.count → ℝ → ℝ} {κ δ : ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) (hκ : 0 < κ) (hδ : 0 < δ) (c c' : Fin P.count → ℕ)
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}
    (hp₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₁.outCollar (halfLineMk 0, (P.recolour c').cable i t)) b₁ a₁)
    (hprod₁ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, (P.recolour c').cable i t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (s, t) =
        productEnd W₁.outCollar ((P.recolour c').cable i) κ (s, t))
    {n₃ m₃ : ℕ} {b₃ : Fin n₃ → ℝ × ℝ → W₃.carrier} {a₃ : Fin m₃ → ℝ × ℝ → W₃.carrier}
    (hp₃ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₃.inCollar (halfLineMk 0, (P.recolour c).cable i (-t))) b₃ a₃)
    (hprod₃ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₃ j) e (0, t) = W₃.inCollar (halfLineMk 0, (P.recolour c).cable i (-t))) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₃ j) e (s, t) =
        productEnd W₃.inCollar (fun t => (P.recolour c).cable i (-t)) κ (s, t))
    {φ : Fin P.count → Space → (BordismB.cylinder S.surface).carrier}
    (hφ : ∀ i, IsPositiveEmbedding (I := Canon.collarModel 2)
      (BordismB.cylinder S.surface).toOther.orientation
      ((BordismB.cylinder S.surface).toOtherDiffeomorph ∘ φ i))
    (hφd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ i p))
    (hflat : ∀ i, ∀ p ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      φ i (flatPt p) = pictureChart P (θ i) i p) :
    ∃ W : X.carrier → Space,
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
        (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ (2 + 1)) X.carrier)) ∧
      (∀ i, ∀ p ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
        W (g₁ (j₂ (φ i (flatPt p)))) =
          mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p) vertical) ∧
      (∀ y, ∀ σ ∈ interior (coreDom y),
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => g₁ (j₁ (Sum.elim b₁ a₁ y q))) σ W) ∧
      (∀ y, ∀ σ ∈ interior (coreDom y),
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => g₂ (Sum.elim b₃ a₃ y q)) σ W) ∧
      (∀ l, IsFieldAlong (𝓡∂ (2 + 1)) (fun q => g₁ (seamStrip
        (bicollar W₁ (BordismB.cylinder S.surface) j₁ j₂) ((P.recolour c').cable l) κ q)) 0 W) ∧
      (∀ l, IsFieldAlong (𝓡∂ (2 + 1))
        (seamStrip (bicollar WZ W₃ g₁ g₂) ((P.recolour c).cable l) κ) 0 W) ∧
      ∀ i, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) →
        (p.2 ∈ Icc (-(43 / 2) : ℝ) (43 / 2) ∨
          p.2 ∈ Ioo (21 : ℝ) 24 ∧ (∃ r, p.1 = strandPlace (c' i) r 0) ∨
          p.2 ∈ Ioo (-24 : ℝ) (-21) ∧ ∃ r, p.1 = strandPlace (c i) r 0) →
        LinearIndependent ℝ (M := Space)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun q => g₁ (j₂ (pictureChart P (θ i) i q))) p
              ((1 : ℝ), (0 : ℝ)),
            mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun q => g₁ (j₂ (pictureChart P (θ i) i q))) p
              ((0 : ℝ), (1 : ℝ)),
            W (g₁ (j₂ (pictureChart P (θ i) i p)))] := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) X.carrier
  obtain ⟨hAC, hAB, hBC⟩ := middle_not_mem h h'
  obtain ⟨δc, hδc, hδc4, hcol⟩ := exists_pictureChart_collar (P := P) hθ
  obtain ⟨ε, hε, hout⟩ := h.exists_outCollar
  obtain ⟨d, hd, hd4, hdδ, hdc, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ δ ∧ d ≤ δc ∧
      κ * d < ε := by
    refine ⟨min (min δ δc) (ε / (2 * κ)), by positivity, ?_, ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans hδc4
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · calc κ * min (min δ δc) (ε / (2 * κ)) ≤ κ * (ε / (2 * κ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  have hd1 : d ≤ 1 := hd4.trans (by norm_num)
  have hpr₁ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, (P.recolour c').cable i t)) →
      ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (s, t) =
        productEnd W₁.outCollar ((P.recolour c').cable i) κ (s, t) := fun j e i hi s hs =>
    hprod₁ j e i hi s ⟨hs.1, hs.2.trans hdδ⟩
  have hpr₃ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a₃ j) e (0, t) = W₃.inCollar (halfLineMk 0, (P.recolour c).cable i (-t))) →
      ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₃ j) e (s, t) =
        productEnd W₃.inCollar (fun t => (P.recolour c).cable i (-t)) κ (s, t) :=
    fun j e i hi s hs => hprod₃ j e i hi s ⟨hs.1, hs.2.trans hdδ⟩
  have hηi : ∀ (c : Fin P.count → ℕ) i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      (P.recolour c).cable i t = (P.recolour c).cable i' t' → i = i' ∧ t = t' :=
    fun c i i' t ht t' ht' => WRT.BandedPoints.cable_eq_cable ht ht'
  -- the strips of the points in the glued manifold
  let Γ : Fin P.count → ℝ × ℝ → X.carrier := fun i q => g₁ (j₂ (pictureChart P (θ i) i q))
  have hg₁₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (g₁ ∘ j₂) :=
    h'.contMDiff_left.comp h.contMDiff_right
  have hg₁₂i : ∀ w, Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (g₁ ∘ j₂) w) := fun w =>
    injective_mfderiv_comp ((h'.contMDiff_left _).mdifferentiableAt (by simp))
      ((h.contMDiff_right _).mdifferentiableAt (by simp)) (h'.injective_mfderiv_left _)
      (h.injective_mfderiv_right _)
  have hΓ : ∀ i {p : ℝ × ℝ}, p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) → p.2 ∈ Ioo (-24 : ℝ) 24 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Γ i) p ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) p) := fun i p h1 h2 => by
    obtain ⟨hs, hi, -⟩ := pictureChart_immersed (P := P) (hθ i) i h1 h2
    exact ⟨(hg₁₂ _).comp _ hs, injective_mfderiv_comp (g := g₁ ∘ j₂)
      (f := pictureChart P (θ i) i) ((hg₁₂ _).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)) (hg₁₂i _) hi⟩
  have hplace : ∀ {n : ℕ} (r : Fin n), strandPlace n r 0 ∈ Ioo (3 / 2 : ℝ) (9 / 2) :=
    fun {n} r => by
    have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
    have hr : (r : ℝ) + 1 ≤ n := by exact_mod_cast r.isLt
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    simp only [strandPlace, _root_.Skein.cableStrand, _root_.Skein.cableCentre, zero_div, add_zero]
    constructor
    · have : (0 : ℝ) < (2 * (r : ℝ) + 1) / n := by positivity
      linarith
    · have : (2 * (r : ℝ) + 1) / n < 2 := by rw [div_lt_iff₀ hn]; linarith
      linarith
  -- the pieces
  let lines : (Σ i, Fin (c' i) ⊕ Fin (c i)) → ℝ × ℝ → X.carrier := fun x q => Sum.elim
    (fun r => Γ x.1 (strandPlace (c' x.1) r (-q.2), q.1))
    (fun r => Γ x.1 (strandPlace (c x.1) r (-q.2), q.1)) x.2
  let S₁ : Fin (P.recolour c').strandCount → ℝ × ℝ → X.carrier := fun l q =>
    g₁ (seamStrip (bicollar W₁ (BordismB.cylinder S.surface) j₁ j₂) ((P.recolour c').cable l) κ q)
  let S₂ : Fin (P.recolour c).strandCount → ℝ × ℝ → X.carrier := fun l =>
    seamStrip (bicollar WZ W₃ g₁ g₂) ((P.recolour c).cable l) κ
  let r₀ : ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₃ ⊕ Fin m₃)) ⊕
      ((Fin (P.recolour c').strandCount ⊕ Fin (P.recolour c).strandCount) ⊕
        Σ i, Fin (c' i) ⊕ Fin (c i)) → ℝ × ℝ → X.carrier :=
    Sum.elim (Sum.elim (fun y q => g₁ (j₁ (Sum.elim b₁ a₁ y q)))
      fun y q => g₂ (Sum.elim b₃ a₃ y q)) (Sum.elim (Sum.elim S₁ S₂) lines)
  let D : ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₃ ⊕ Fin m₃)) ⊕
      ((Fin (P.recolour c').strandCount ⊕ Fin (P.recolour c).strandCount) ⊕
        Σ i, Fin (c' i) ⊕ Fin (c i)) → Set ℝ :=
    Sum.elim (Sum.elim (fun y => interior (coreDom y)) fun y => interior (coreDom y))
      (Sum.elim (fun _ => {0}) fun x =>
        Sum.elim (fun _ => Ioo (21 : ℝ) 24) (fun _ => Ioo (-24 : ℝ) (-21)) x.2)
  let K : ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₃ ⊕ Fin m₃)) ⊕
      ((Fin (P.recolour c').strandCount ⊕ Fin (P.recolour c).strandCount) ⊕
        Σ i, Fin (c' i) ⊕ Fin (c i)) → Set ℝ :=
    Sum.elim
      (Sum.elim (Sum.elim (fun _ => Icc 0 1) fun _ => Icc (d / 4) (1 - d / 4))
        (Sum.elim (fun _ => Icc 0 1) fun _ => Icc (d / 4) (1 - d / 4)))
      (Sum.elim (fun _ => Icc (-(d / 2)) (d / 2)) fun x =>
        Sum.elim (fun _ => Icc (85 / 4 : ℝ) (24 - d / 4))
          (fun _ => Icc (-24 + d / 4) (-(85 / 4))) x.2)
  have himm : ∀ {f : ℝ × ℝ → X.carrier} {s : ℝ},
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f (s, 0)) →
      LinearIndependent ℝ
        ![pieceVel (E := Space) (𝓡∂ (2 + 1)) f s, pieceWidth (E := Space) (𝓡∂ (2 + 1)) f s] :=
    fun {f s} hf => (_root_.Skein.OtherBridge.injective_mfderiv_iff_linearIndependent
      (I := 𝓡∂ (2 + 1)) (M := X.carrier) (fun _ : Fin 1 => f) 0 s).1 hf
  have hline : ∀ {i : Fin P.count} {n : ℕ} (r : Fin n) {v : ℝ}, v ∈ Ioo (-24 : ℝ) 24 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          (fun q : ℝ × ℝ => Γ i (strandPlace n r (-q.2), q.1)) (v, 0) ∧
        LinearIndependent ℝ ![pieceVel (E := Space) (𝓡∂ (2 + 1))
            (fun q : ℝ × ℝ => Γ i (strandPlace n r (-q.2), q.1)) v,
          pieceWidth (E := Space) (𝓡∂ (2 + 1))
            (fun q : ℝ × ℝ => Γ i (strandPlace n r (-q.2), q.1)) v] := by
    intro i n r v hv
    obtain ⟨hs, hi⟩ := hΓ i (p := (strandPlace n r 0, v)) (hplace r) hv
    refine ⟨hs.comp_of_eq ((show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((strandPlace n r (-q.2), q.1) : ℝ × ℝ) by
        unfold strandPlace _root_.Skein.cableStrand; fun_prop).contMDiff.contMDiffAt)
      (by simp), ?_⟩
    obtain ⟨k, hk, e1, e2⟩ := pieceVel_pieceWidth_strand r (hs.mdifferentiableAt (by simp))
    rw [e1, e2]
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] Space, L =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) (strandPlace n r 0, v) := ⟨_, rfl⟩
    have hLi : Injective L := hL ▸ hi
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have hst' : s • L (0, 1) + t • (-k • L (1, 0)) = 0 := by
      subst hL
      exact hst
    have he : L (-(t * k), s) = L 0 := by
      rw [map_zero, show ((-(t * k), s) : ℝ × ℝ) = s • ((0, 1) : ℝ × ℝ) + t • -k • ((1, 0) : ℝ × ℝ)
        by simp, map_add, map_smul, map_smul, map_smul]
      exact hst'
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hLi he)
    exact ⟨e4, (mul_eq_zero.1 (neg_eq_zero.1 e3)).resolve_right hk.ne'⟩
  have hr₀ : ∀ y, ∀ σ ∈ D y, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (r₀ y) (σ, 0) ∧
      LinearIndependent ℝ ![pieceVel (E := Space) (𝓡∂ (2 + 1)) (r₀ y) σ,
        pieceWidth (E := Space) (𝓡∂ (2 + 1)) (r₀ y) σ] := by
    rintro ((y | y) | (l | l) | ⟨i, r | r⟩) σ hσ
    · obtain ⟨hs, hli, -⟩ := hp₁.piece_smooth y hσ
      have hf := h'.contMDiff_left.comp h.contMDiff_left
      exact ⟨(hf _).comp _ hs, himm (injective_mfderiv_comp (g := g₁ ∘ j₁)
        (f := Sum.elim b₁ a₁ y) ((hf _).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
        (injective_mfderiv_comp (g := g₁) (f := j₁)
          ((h'.contMDiff_left _).mdifferentiableAt (by simp))
          ((h.contMDiff_left _).mdifferentiableAt (by simp)) (h'.injective_mfderiv_left _)
          (h.injective_mfderiv_left _))
        ((_root_.Skein.OtherBridge.injective_mfderiv_iff_linearIndependent (I := 𝓡∂ (2 + 1))
          (M := W₁.carrier) (fun _ : Fin 1 => Sum.elim b₁ a₁ y) 0 σ).2 hli))⟩
    · obtain ⟨hs, hli, -⟩ := hp₃.piece_smooth y hσ
      exact ⟨(h'.contMDiff_right _).comp _ hs,
        himm (injective_mfderiv_comp (g := g₂) (f := Sum.elim b₃ a₃ y)
          ((h'.contMDiff_right _).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)) (h'.injective_mfderiv_right _)
          ((_root_.Skein.OtherBridge.injective_mfderiv_iff_linearIndependent (I := 𝓡∂ (2 + 1))
            (M := W₃.carrier) (fun _ : Fin 1 => Sum.elim b₃ a₃ y) 0 σ).2 hli))⟩
    · obtain rfl : σ = 0 := hσ
      obtain ⟨hs, hi⟩ := seamStrip_immersed h ((P.recolour c').contMDiffOn_cable l)
        ((P.recolour c').mfderivWithin_cable_ne_zero l) hκ
      exact ⟨(h'.contMDiff_left _).comp _ hs,
        himm (injective_mfderiv_comp (g := g₁) (f := seamStrip
          (bicollar W₁ (BordismB.cylinder S.surface) j₁ j₂) ((P.recolour c').cable l) κ)
          ((h'.contMDiff_left _).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)) (h'.injective_mfderiv_left _) hi)⟩
    · obtain rfl : σ = 0 := hσ
      obtain ⟨hs, hi⟩ := seamStrip_immersed h' ((P.recolour c).contMDiffOn_cable l)
        ((P.recolour c).mfderivWithin_cable_ne_zero l) hκ
      exact ⟨hs, himm hi⟩
    · exact hline r ⟨(show (-24 : ℝ) < 21 by norm_num).trans hσ.1, hσ.2⟩
    · exact hline r ⟨hσ.1, hσ.2.trans (by norm_num)⟩
  -- the pieces are apart
  have hmid : ∀ (x : Σ i, Fin (c' i) ⊕ Fin (c i)), ∀ σ ∈ D (.inr (.inr x)),
      ∃ w, (𝓡∂ (2 + 1)).IsInteriorPoint w ∧ lines x (σ, 0) = g₁ (j₂ w) := by
    rintro ⟨i, r | r⟩ σ hσ
    · exact ⟨_, (pictureChart_immersed (P := P) (hθ i) i (p := (strandPlace (c' i) r 0, σ))
        (hplace r) ⟨(show (-24 : ℝ) < 21 by norm_num).trans hσ.1, hσ.2⟩).2.2,
        by simp [lines, Γ]⟩
    · exact ⟨_, (pictureChart_immersed (P := P) (hθ i) i (p := (strandPlace (c i) r 0, σ))
        (hplace r) ⟨hσ.1, hσ.2.trans (by norm_num)⟩).2.2, by simp [lines, Γ]⟩
  have hseam₁ : ∀ l, ∃ u w, ¬(𝓡∂ (2 + 1)).IsInteriorPoint u ∧
      ¬(𝓡∂ (2 + 1)).IsInteriorPoint w ∧ S₁ l (0, 0) = g₁ (j₁ u) ∧ S₁ l (0, 0) = g₁ (j₂ w) := by
    intro l
    have e : S₁ l (0, 0) = g₁ (j₁ (W₁.outCollar (halfLineMk 0, (P.recolour c').cable l 0))) := by
      simp [S₁, seamStrip, IsGluing.bicollar_of_nonpos le_rfl]
    obtain ⟨hw, hu⟩ := hAB _ _ (show g₁ (j₁ (W₁.outCollar (halfLineMk 0,
      (P.recolour c').cable l 0))) = g₁ (j₂ ((BordismB.cylinder S.surface).inCollar (halfLineMk 0,
      (P.recolour c').cable l 0))) from congrArg g₁ (h.seam _))
    exact ⟨_, _, hu, hw, e, e.trans (congrArg g₁ (h.seam _))⟩
  have hseam₂ : ∀ l, ∃ w v, ¬(𝓡∂ (2 + 1)).IsInteriorPoint w ∧
      ¬(𝓡∂ (2 + 1)).IsInteriorPoint v ∧ S₂ l (0, 0) = g₁ (j₂ w) ∧ S₂ l (0, 0) = g₂ v := by
    intro l
    have e : S₂ l (0, 0) = g₂ (W₃.inCollar (halfLineMk 0, (P.recolour c).cable l 0)) := by
      simp [S₂, seamStrip, h'.bicollar_of_nonneg le_rfl]
    have e' : g₁ (j₂ ((BordismB.cylinder S.surface).outCollar (halfLineMk 0,
        (P.recolour c).cable l 0))) = g₂ (W₃.inCollar (halfLineMk 0,
          (P.recolour c).cable l 0)) := by
      rw [h.outCollar_zero]
      exact h'.seam _
    obtain ⟨hw, hv⟩ := hBC _ _ e'
    exact ⟨_, _, hw, hv, e.trans e'.symm, e⟩
  have huniq : ∀ y y', ∀ σ ∈ D y, ∀ σ' ∈ D y', r₀ y (σ, 0) = r₀ y' (σ', 0) → ∃ v w : ℝ,
      0 < v * w ∧ r₀ y =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)]
        fun p => r₀ y' (σ' + v * (p.1 - σ), w * p.2) := by
    intro y y' σ hσ σ' hσ' he
    have hself : ∀ z, z = r₀ y → σ = σ' → (z =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)]
        fun p => r₀ y (σ' + 1 * (p.1 - σ), 1 * p.2)) := fun z hz h => by
      subst hz; subst h
      exact Eventually.of_forall fun p => by simp
    rcases y with (y | y) | (l | l) | x <;> rcases y' with (y' | y') | (l' | l') | x'
    · obtain ⟨-, hev⟩ := hp₁.piece_unique hσ hσ' (h.injective_left (h'.injective_left he))
      exact ⟨1, 1, by norm_num, hev.fun_comp (g₁ ∘ j₁)⟩
    · exact absurd he (hAC _ _)
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨u, w, hu, -, e, -⟩ := hseam₁ l'
      exact absurd (h.injective_left (h'.injective_left (he.trans e)) ▸
        (hp₁.piece_smooth y hσ).2.2) hu
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨_, v, -, -, -, e⟩ := hseam₂ l'
      exact absurd (he.trans e) (hAC _ _)
    · obtain ⟨w, hw, e⟩ := hmid x' σ' hσ'
      exact absurd hw (hAB w _ (he.trans e)).1
    · exact absurd he.symm (hAC _ _)
    · obtain ⟨-, hev⟩ := hp₃.piece_unique hσ hσ' (h'.injective_right he)
      exact ⟨1, 1, by norm_num, hev.fun_comp g₂⟩
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨u, _, -, -, e, -⟩ := hseam₁ l'
      exact absurd (he.trans e).symm (hAC _ _)
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨_, v, -, hv, -, e⟩ := hseam₂ l'
      exact absurd (h'.injective_right (he.trans e) ▸ (hp₃.piece_smooth y hσ).2.2) hv
    · obtain ⟨w, hw, e⟩ := hmid x' σ' hσ'
      exact absurd hw (hBC w _ (e.symm.trans he.symm)).1
    · obtain rfl : σ = 0 := hσ
      obtain ⟨u, w, hu, -, e, -⟩ := hseam₁ l
      exact absurd (h.injective_left (h'.injective_left (he.symm.trans e)) ▸
        (hp₁.piece_smooth y' hσ').2.2) hu
    · obtain rfl : σ = 0 := hσ
      obtain ⟨u, _, -, -, e, -⟩ := hseam₁ l
      exact absurd (e.symm.trans he) (hAC _ _)
    · obtain rfl : σ = 0 := hσ
      obtain rfl : σ' = 0 := hσ'
      obtain ⟨rfl, -⟩ := h.seamStrip_inj (hηi c') hκ.ne' (h'.injective_left he)
      exact ⟨1, 1, by norm_num, hself _ rfl rfl⟩
    · obtain rfl : σ = 0 := hσ
      obtain rfl : σ' = 0 := hσ'
      obtain ⟨u, _, -, -, e, -⟩ := hseam₁ l
      obtain ⟨_, v, -, -, -, e'⟩ := hseam₂ l'
      exact absurd (e.symm.trans (he.trans e')) (hAC _ _)
    · obtain rfl : σ = 0 := hσ
      obtain ⟨_, w₀, -, hw₀, -, e⟩ := hseam₁ l
      obtain ⟨w, hw, e'⟩ := hmid x' σ' hσ'
      exact absurd (h.injective_right (h'.injective_left (e.symm.trans (he.trans e'))) ▸ hw) hw₀
    · obtain rfl : σ = 0 := hσ
      obtain ⟨_, v, -, -, -, e⟩ := hseam₂ l
      exact absurd (he.symm.trans e) (hAC _ _)
    · obtain rfl : σ = 0 := hσ
      obtain ⟨_, v, -, hv, -, e⟩ := hseam₂ l
      exact absurd (h'.injective_right (he.symm.trans e) ▸ (hp₃.piece_smooth y' hσ').2.2) hv
    · obtain rfl : σ = 0 := hσ
      obtain rfl : σ' = 0 := hσ'
      obtain ⟨u, _, -, -, e, -⟩ := hseam₁ l'
      obtain ⟨_, v, -, -, -, e'⟩ := hseam₂ l
      exact absurd (e.symm.trans (he.symm.trans e')) (hAC _ _)
    · obtain rfl : σ = 0 := hσ
      obtain rfl : σ' = 0 := hσ'
      obtain ⟨rfl, -⟩ := h'.seamStrip_inj (hηi c) hκ.ne' he
      exact ⟨1, 1, by norm_num, hself _ rfl rfl⟩
    · obtain rfl : σ = 0 := hσ
      obtain ⟨w₀, _, hw₀, -, e, -⟩ := hseam₂ l
      obtain ⟨w, hw, e'⟩ := hmid x' σ' hσ'
      exact absurd (h.injective_right (h'.injective_left (e.symm.trans (he.trans e'))) ▸ hw) hw₀
    · obtain ⟨w, hw, e⟩ := hmid x σ hσ
      exact absurd hw (hAB w _ (he.symm.trans e)).1
    · obtain ⟨w, hw, e⟩ := hmid x σ hσ
      exact absurd hw (hBC w _ (e.symm.trans he)).1
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨_, w₀, -, hw₀, -, e'⟩ := hseam₁ l'
      obtain ⟨w, hw, e⟩ := hmid x σ hσ
      exact absurd (h.injective_right (h'.injective_left (e'.symm.trans (he.symm.trans e))) ▸ hw)
        hw₀
    · obtain rfl : σ' = 0 := hσ'
      obtain ⟨w₀, _, hw₀, -, e', -⟩ := hseam₂ l'
      obtain ⟨w, hw, e⟩ := hmid x σ hσ
      exact absurd (h.injective_right (h'.injective_left (e'.symm.trans (he.symm.trans e))) ▸ hw)
        hw₀
    · -- two lines
      obtain ⟨i, u⟩ := x
      obtain ⟨i', u'⟩ := x'
      have hp : ∀ {j : Fin P.count} (w : Fin (c' j) ⊕ Fin (c j)) {s : ℝ},
          s ∈ D (.inr (.inr ⟨j, w⟩)) →
            ((Sum.elim (fun r => strandPlace (c' j) r 0) (fun r => strandPlace (c j) r 0) w, s) :
              ℝ × ℝ) ∈ pictureWindow ∧ lines ⟨j, w⟩ (s, 0) = g₁ (j₂ (pictureChart P (θ j) j
              (Sum.elim (fun r => strandPlace (c' j) r 0) (fun r => strandPlace (c j) r 0) w,
                s))) := by
        rintro j (r | r) s hs
        · exact ⟨⟨Ioo_subset_Icc_self (hplace r), (show (-24 : ℝ) ≤ 21 by norm_num).trans hs.1.le,
            hs.2.le⟩, by simp [lines, Γ]⟩
        · exact ⟨⟨Ioo_subset_Icc_self (hplace r), hs.1.le, hs.2.le.trans (by norm_num)⟩,
            by simp [lines, Γ]⟩
      obtain ⟨m1, e1⟩ := hp u hσ
      obtain ⟨m2, e2⟩ := hp u' hσ'
      obtain ⟨rfl, e⟩ := pictureChart_injective (P := P) hθ m1 m2
        (h.injective_right (h'.injective_left (e1.symm.trans (he.trans e2))))
      obtain ⟨eu, rfl⟩ := Prod.ext_iff.1 e
      have hinj : ∀ {n : ℕ} {r r' : Fin n}, strandPlace n r 0 = strandPlace n r' 0 → r = r' := by
        intro n r r' e
        have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
        simp only [strandPlace, _root_.Skein.cableStrand, _root_.Skein.cableCentre] at e
        have e' : (r : ℝ) = r' := by field_simp at e; linarith
        exact Fin.ext (by exact_mod_cast e')
      rcases u with r | r <;> rcases u' with r' | r'
      · obtain rfl := hinj eu
        exact ⟨1, 1, by norm_num, hself _ rfl rfl⟩
      · exact absurd hσ'.2 (not_lt.2 ((show (-21 : ℝ) ≤ 21 by norm_num).trans hσ.1.le))
      · exact absurd hσ.2 (not_lt.2 ((show (-21 : ℝ) ≤ 21 by norm_num).trans hσ'.1.le))
      · obtain rfl := hinj eu
        exact ⟨1, 1, by norm_num, hself _ rfl rfl⟩
  -- near the seams the strips are lines
  obtain ⟨pl, hcable, hpl⟩ :
      ∃ pl : ∀ c : Fin P.count → ℕ, Fin (P.recolour c).strandCount → Σ i, Fin (c i),
        (∀ c l t, (P.recolour c).cable l t =
          P.interval (pl c l).1 ((strandPlace _ (pl c l).2 t - 3) / (3 / 2))) ∧
        ∀ c x, ∃ l, pl c l = x :=
    ⟨fun c l => finSigmaFinEquiv.symm l, fun c l t => by rw [strandPlace_arg]; rfl,
      fun c x => ⟨finSigmaFinEquiv x, finSigmaFinEquiv.symm_apply_apply x⟩⟩
  have hS₁ : ∀ l (q : ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) d → S₁ l q =
      lines ⟨(pl c' l).1, .inl (pl c' l).2⟩ (24 - q.1, -q.2) := by
    intro l q hq
    show g₁ (bicollar W₁ (BordismB.cylinder S.surface) j₁ j₂
      (κ * q.1, (P.recolour c').cable l q.2)) =
      g₁ (j₂ (pictureChart P (θ _) _ (strandPlace _ (pl c' l).2 (- -q.2), 24 - q.1)))
    rw [neg_neg, h.bicollar_of_nonneg (mul_nonneg hκ.le hq.1), hcable c' l q.2]
    exact congrArg (g₁ ∘ j₂) ((hcol _ _ _ ⟨hq.1, hq.2.trans hdc⟩).2).symm
  have hS₂ : ∀ l (q : ℝ × ℝ), q.1 ∈ Icc (-d) (0 : ℝ) → S₂ l q =
      lines ⟨(pl c l).1, .inr (pl c l).2⟩ (-24 - q.1, -q.2) := by
    intro l q hq
    show bicollar WZ W₃ g₁ g₂ (κ * q.1, (P.recolour c).cable l q.2) =
      g₁ (j₂ (pictureChart P (θ _) _ (strandPlace _ (pl c l).2 (- -q.2), -24 - q.1)))
    rw [neg_neg, IsGluing.bicollar_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ.le hq.2),
      hcable c l q.2, show (-24 : ℝ) - q.1 = -24 + -q.1 by ring,
      (hcol _ _ _ ⟨neg_nonneg.2 hq.2, by linarith [hq.1]⟩).1, mul_neg]
    refine congrArg g₁ (hout _ ?_).symm
    show halfLineCoord (halfLineMk (-(κ * q.1))) < ε
    rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hκ.le hq.2))]
    calc -(κ * q.1) = κ * -q.1 := by ring
      _ ≤ κ * d := mul_le_mul_of_nonneg_left (by linarith [hq.1]) hκ.le
      _ < ε := hdε
  have hfac : ∀ q, ∀ s ∈ K q, ∃ y σ, ∃ v w : ℝ, σ ∈ D y ∧ 0 < v * w ∧
      r₀ q =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun p => r₀ y (σ + v * (p.1 - s), w * p.2) := by
    intro q s hs
    have hid : s ∈ D q → ∃ y σ, ∃ v w : ℝ, σ ∈ D y ∧ 0 < v * w ∧
        r₀ q =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun p => r₀ y (σ + v * (p.1 - s), w * p.2) := fun hD =>
      ⟨q, s, 1, 1, hD, by norm_num, Eventually.of_forall fun p => by simp⟩
    rcases q with ((b | a) | (b | a)) | (l | l) | ⟨i, r | r⟩
    · exact hid (by simp [D, coreDom])
    · refine hid ?_
      simp only [D, coreDom, Sum.elim_inl, Sum.elim_inr, interior_Icc]
      exact ⟨lt_of_lt_of_le (by linarith) hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
    · exact hid (by simp [D, coreDom])
    · refine hid ?_
      simp only [D, coreDom, Sum.elim_inl, Sum.elim_inr, interior_Icc]
      exact ⟨lt_of_lt_of_le (by linarith) hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
    · obtain ⟨hs1, hs2⟩ : s ∈ Icc (-(d / 2)) (d / 2) := hs
      rcases lt_trichotomy s 0 with h0 | rfl | h0
      · obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := IsGluing.exists_piece_of_strip_neg (X := WZ)
          (j₁ := j₁) (W₂ := BordismB.cylinder S.surface) (j₂ := j₂) (hηi c') hp₁ hκ.le hd1 hpr₁ l
          (x := s) ⟨by linarith, h0⟩
        exact ⟨.inl (.inl y), σ, v, w, hσ, by linarith, hev.fun_comp g₁⟩
      · exact hid rfl
      · refine ⟨.inr (.inr ⟨(pl c' l).1, .inl (pl c' l).2⟩),
          24 - s, -1, -1, ⟨by linarith, by linarith⟩, by norm_num, ?_⟩
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (Icc_mem_nhds h0 (show s < d by linarith))] with p hp
        show S₁ l p = lines ⟨(pl c' l).1, .inl (pl c' l).2⟩ (24 - s + -1 * (p.1 - s), -1 * p.2)
        rw [hS₁ l p hp, show 24 - s + -1 * (p.1 - s) = 24 - p.1 by ring, neg_one_mul]
    · obtain ⟨hs1, hs2⟩ : s ∈ Icc (-(d / 2)) (d / 2) := hs
      rcases lt_trichotomy s 0 with h0 | rfl | h0
      · refine ⟨.inr (.inr ⟨(pl c l).1, .inr (pl c l).2⟩),
          -24 - s, -1, -1, ⟨by linarith, by linarith⟩, by norm_num, ?_⟩
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (show -d < s by linarith) h0)] with p hp
        show S₂ l p = lines ⟨(pl c l).1, .inr (pl c l).2⟩ (-24 - s + -1 * (p.1 - s), -1 * p.2)
        rw [hS₂ l p hp, show -24 - s + -1 * (p.1 - s) = -24 - p.1 by ring, neg_one_mul]
      · exact hid rfl
      · obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := IsGluing.exists_piece_of_strip_pos (hηi c) hp₃ hd1
          hpr₃ l (x := s) ⟨h0, by linarith⟩
        refine ⟨.inl (.inr y), σ, v, w, hσ, by linarith, ?_⟩
        filter_upwards [hev, continuous_fst.continuousAt.preimage_mem_nhds
          (Ici_mem_nhds h0)] with p hp hp0
        show S₂ l p = g₂ _
        rw [← hp]
        exact h'.bicollar_of_nonneg (mul_nonneg hκ.le hp0) _
    · exact hid ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
    · exact hid ⟨lt_of_lt_of_le (by linarith) hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
  have hK : ∀ q, IsCompact (K q) := by
    rintro (((_ | _) | (_ | _)) | (_ | _) | ⟨_, _ | _⟩) <;> exact isCompact_Icc
  -- the coordinates and their vertical field
  have hpos : ∀ i, IsPositiveEmbedding (I := 𝓡∂ (2 + 1)) X.orientation.toOther
      (g₁ ∘ j₂ ∘ φ i) := fun i => (isPositiveEmbedding_through h h' (hφ i) (hφI i)).1
  have hdisj : Pairwise fun i j => Disjoint (range (g₁ ∘ j₂ ∘ φ i)) (range (g₁ ∘ j₂ ∘ φ j)) :=
    fun i j hij => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => (hφd hij).notMem_of_mem_left
      (mem_range_self p) ⟨q, h.injective_right (h'.injective_left (hq.trans hp.symm))⟩
  obtain ⟨Z, hZ, hZv⟩ := exists_verticalField hpos hdisj
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × ℝ),
      B = Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ⋃ i, (fun p => g₁ (j₂ (φ i (flatPt p)))) '' B := ⟨_, rfl⟩
  have hK₀c : IsClosed K₀ := by
    rw [hK₀, hB]
    exact isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image
      ((hpos i).2.1.continuous.comp Canon.Skein.BoxAlgebra.continuous_flatPt)).isClosed
  have hK₀U : K₀ ⊆ ⋃ i, range (g₁ ∘ j₂ ∘ φ i) := by
    rw [hK₀]
    exact iUnion_mono fun i => image_subset_iff.2 fun p _ => mem_range_self _
  -- in the windows the strips are flat
  have hΓev : ∀ i {p : ℝ × ℝ}, p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) → p.2 ∈ Ioo (-22 : ℝ) 22 →
      Γ i =ᶠ[𝓝 p] (g₁ ∘ j₂ ∘ φ i) ∘ flatPt := fun i p h1 h2 => by
    filter_upwards [prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) (Icc_mem_nhds h2.1 h2.2)] with q hq
    exact congrArg (g₁ ∘ j₂) (hflat i q hq).symm
  have hflatd : ∀ p : ℝ × ℝ, HasFDerivAt flatPt
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) p := by
    intro p
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    ext k
    fin_cases k <;> simp [flatPt, Canon.Skein.Encircling.graphPt]
  have hΓd : ∀ i {p : ℝ × ℝ}, p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) → p.2 ∈ Ioo (-22 : ℝ) 22 →
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) p ((1 : ℝ), (0 : ℝ)) : Space) =
          mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p)
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) p ((0 : ℝ), (1 : ℝ)) : Space) =
          mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p)
            (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := fun i p h1 h2 => by
    rw [(hΓev i h1 h2).mfderiv_eq, ((((hpos i).2.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      p (hflatd p).hasMFDerivAt).mfderiv]
    constructor
    · refine congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p)) ?_
      show (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = _
      simp
    · refine congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p)) ?_
      show (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = _
      simp
  have hframe : ∀ i z, Canon.IsPositiveFrame (X.orientation.toOther.orient ((g₁ ∘ j₂ ∘ φ i) z))
      (Canon.frameTriple finrank_euclideanSpace_fin
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) z (EuclideanSpace.single (0 : Fin 3) 1))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) z (EuclideanSpace.single (1 : Fin 3) 1))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) z vertical)) := by
    intro i z
    obtain ⟨-, -, h3, hf⟩ := hpos i
    refine (iff_of_eq (congrArg _ (funext fun k => ?_))).1 (hf z)
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast h3.symm j = k := ⟨Fin.cast h3 k, by simp⟩
    fin_cases j <;> rfl
  have hZpos : ∀ y, ∀ σ ∈ D y, r₀ y (σ, 0) ∈ K₀ →
      Canon.IsPositiveFrame (X.orientation.toOther.orient (r₀ y (σ, 0)))
        (Canon.frameTriple finrank_euclideanSpace_fin (pieceVel (𝓡∂ (2 + 1)) (r₀ y) σ)
          (pieceWidth (𝓡∂ (2 + 1)) (r₀ y) σ) (Z (r₀ y (σ, 0)))) := by
    intro y σ hσ hy
    rw [hK₀] at hy
    obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hy
    rw [hB] at hp
    rcases y with (y | y) | (l | l) | ⟨i', u⟩
    · exact absurd (hφI i _) (hAB _ _ hpy.symm).1
    · exact absurd (hφI i _) (hBC _ _ hpy).1
    · obtain rfl : σ = 0 := hσ
      obtain ⟨_, w, -, hw, -, e⟩ := hseam₁ l
      exact absurd (h.injective_right (h'.injective_left (hpy.trans e)) ▸ hφI i _) hw
    · obtain rfl : σ = 0 := hσ
      obtain ⟨w, _, hw, -, e, -⟩ := hseam₂ l
      exact absurd (h.injective_right (h'.injective_left (hpy.trans e)) ▸ hφI i _) hw
    · have hp22 : p ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22 :=
        ⟨hp.1, (show (-22 : ℝ) ≤ -(43 / 2) by norm_num).trans hp.2.1,
          hp.2.2.trans (by norm_num)⟩
      have hpw : p ∈ pictureWindow :=
        ⟨hp.1, (show (-24 : ℝ) ≤ -22 by norm_num).trans hp22.2.1, hp22.2.2.trans (by norm_num)⟩
      have key : ∀ {n : ℕ} (r : Fin n) (hv : σ ∈ Ioo (-24 : ℝ) 24),
          r₀ (.inr (.inr ⟨i', u⟩)) = (fun q : ℝ × ℝ => Γ i' (strandPlace n r (-q.2), q.1)) →
          Canon.IsPositiveFrame
            (X.orientation.toOther.orient (r₀ (.inr (.inr ⟨i', u⟩)) (σ, 0)))
            (Canon.frameTriple finrank_euclideanSpace_fin
              (pieceVel (𝓡∂ (2 + 1)) (r₀ (.inr (.inr ⟨i', u⟩))) σ)
              (pieceWidth (𝓡∂ (2 + 1)) (r₀ (.inr (.inr ⟨i', u⟩))) σ)
              (Z (r₀ (.inr (.inr ⟨i', u⟩)) (σ, 0)))) := by
        intro n r hv hr
        rw [hr] at hpy ⊢
        have e1 : pictureChart P (θ i) i p = pictureChart P (θ i') i' (strandPlace n r 0, σ) := by
          rw [← hflat i p hp22]
          refine h.injective_right (h'.injective_left ?_)
          simpa [Γ] using hpy
        obtain ⟨rfl, rfl⟩ := pictureChart_injective (P := P) hθ hpw
          ⟨Ioo_subset_Icc_self (hplace r), Ioo_subset_Icc_self hv⟩ e1
        have hw2 : σ ∈ Ioo (-22 : ℝ) 22 :=
          ⟨lt_of_lt_of_le (by norm_num) hp.2.1, lt_of_le_of_lt hp.2.2 (by norm_num)⟩
        obtain ⟨k, hk, ev, ew⟩ := pieceVel_pieceWidth_strand r
          ((hΓ i (p := (strandPlace n r 0, σ)) (hplace r) hv).1.mdifferentiableAt (by simp))
        obtain ⟨d0, d1⟩ := hΓd i (p := (strandPlace n r 0, σ)) (hplace r) hw2
        have e2 : Γ i (strandPlace n r (-((σ, (0 : ℝ)) : ℝ × ℝ).2), ((σ, (0 : ℝ)) : ℝ × ℝ).1) =
            (g₁ ∘ j₂ ∘ φ i) (flatPt (strandPlace n r 0, σ)) := by
          simp only [neg_zero]
          exact (hΓev i (p := (strandPlace n r 0, σ)) (hplace r) hw2).self_of_nhds
        show Canon.IsPositiveFrame (X.orientation.toOther.orient
          (Γ i (strandPlace n r (-((σ, (0 : ℝ)) : ℝ × ℝ).2), ((σ, (0 : ℝ)) : ℝ × ℝ).1)))
          (Canon.frameTriple _ _ _
            (Z (Γ i (strandPlace n r (-((σ, (0 : ℝ)) : ℝ × ℝ).2), ((σ, (0 : ℝ)) : ℝ × ℝ).1))))
        rw [e2, hZv, ev, ew, d0, d1]
        have turn : ∀ {o : _root_.Orientation ℝ Space (Fin (finrank ℝ Space))} {a b e : Space},
            Canon.IsPositiveFrame o (Canon.frameTriple finrank_euclideanSpace_fin a b e) →
            Canon.IsPositiveFrame o
              (Canon.frameTriple finrank_euclideanSpace_fin b (-k • a) e) := by
          intro o a b e he
          simpa using isPositiveFrame_frameTriple_pair finrank_euclideanSpace_fin he (p := 0)
            (q := 1) (r := -k) (s := 0) (by linarith)
        exact turn (hframe i (flatPt (strandPlace n r 0, σ)))
      rcases u with r | r
      · exact key r ⟨(show (-24 : ℝ) < 21 by norm_num).trans hσ.1, hσ.2⟩ rfl
      · exact key r ⟨hσ.1, hσ.2.trans (by norm_num)⟩ rfl
  obtain ⟨W, hW, hWK, hWf⟩ := exists_fieldAlong_pieces (E := Space) finrank_euclideanSpace_fin
    X.orientation.toOther hr₀ huniq hK hfac hK₀c (isOpen_iUnion fun i => (hpos i).1.isOpen_range)
    hK₀U hZ hZpos
  have hWwin : ∀ i, ∀ p ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
      W (g₁ (j₂ (φ i (flatPt p)))) =
        mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (g₁ ∘ j₂ ∘ φ i) (flatPt p) vertical := fun i p hp =>
    (hWK _ (hK₀ ▸ mem_iUnion.2 ⟨i, p, hB ▸ hp, rfl⟩)).trans (hZv i (flatPt p))
  -- all inner parameters are reached
  have hperiod : ∀ {Y : Type} {f : ℝ × ℝ → Y}, (∀ s t, f (s + 1, t) = f (s, t)) → ∀ σ : ℝ,
      f (Int.fract σ, 0) = f (σ, 0) := fun {Y f} hf σ => by
    have := (show Periodic (fun s => f (s, 0)) 1 from fun s => hf s 0).int_mul ⌊σ⌋ (Int.fract σ)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  have h01 : ∀ σ : ℝ, Int.fract σ ∈ Icc (0 : ℝ) 1 := fun σ =>
    ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcov : ∀ y, ∀ σ ∈ D y, (∀ i r, y = .inr (.inr ⟨i, .inl r⟩) → 85 / 4 ≤ σ) →
      (∀ i r, y = .inr (.inr ⟨i, .inr r⟩) → σ ≤ -(85 / 4)) →
        ∃ q, ∃ s ∈ K q, r₀ q (s, 0) = r₀ y (σ, 0) := by
    rintro (((b | a) | (b | a)) | (l | l) | ⟨i, r | r⟩) σ hσ htop hbot
    · exact ⟨.inl (.inl (.inl b)), Int.fract σ, h01 σ,
        congrArg (g₁ ∘ j₁) (hperiod (hp₁.1.2.1 b) σ)⟩
    · obtain ⟨hσ0, hσ1⟩ : σ ∈ Ioo (0 : ℝ) 1 := by simpa [D, coreDom] using hσ
      rcases lt_trichotomy σ (d / 4) with hlt | heq | hgt
      · obtain ⟨l, hl⟩ := hp₁.exists_end_eq a false
        refine ⟨.inr (.inl (.inl l)), -σ, ⟨by linarith, by linarith⟩, ?_⟩
        show S₁ l (-σ, 0) = g₁ (j₁ (a₁ a (σ, 0)))
        have e := hpr₁ a false l hl σ ⟨hσ0.le, by linarith⟩ 0 hz
        rw [show a₁ a (σ, 0) = endGerm (a₁ a) false (σ, 0) by simp [endGerm], e]
        simp only [S₁, seamStrip, productEnd]
        rw [IsGluing.bicollar_of_nonpos (by nlinarith), mul_neg, neg_neg]
      · exact ⟨.inl (.inl (.inr a)), σ, ⟨heq.ge, by linarith⟩, rfl⟩
      · rcases le_or_gt σ (1 - d / 4) with hle | hgt'
        · exact ⟨.inl (.inl (.inr a)), σ, ⟨hgt.le, hle⟩, rfl⟩
        obtain ⟨l, hl⟩ := hp₁.exists_end_eq a true
        refine ⟨.inr (.inl (.inl l)), σ - 1, ⟨by linarith, by linarith⟩, ?_⟩
        show S₁ l (σ - 1, 0) = g₁ (j₁ (a₁ a (σ, 0)))
        have e := hpr₁ a true l hl (1 - σ) ⟨by linarith, by linarith⟩ 0 hz
        rw [show a₁ a (σ, 0) = endGerm (a₁ a) true (1 - σ, 0) by simp [endGerm], e]
        simp only [S₁, seamStrip, productEnd]
        rw [IsGluing.bicollar_of_nonpos (by nlinarith),
          show -(κ * (σ - 1)) = κ * (1 - σ) by ring]
    · exact ⟨.inl (.inr (.inl b)), Int.fract σ, h01 σ,
        congrArg g₂ (hperiod (hp₃.1.2.1 b) σ)⟩
    · obtain ⟨hσ0, hσ1⟩ : σ ∈ Ioo (0 : ℝ) 1 := by simpa [D, coreDom] using hσ
      rcases lt_trichotomy σ (d / 4) with hlt | heq | hgt
      · obtain ⟨l, hl⟩ := hp₃.exists_end_eq a false
        refine ⟨.inr (.inl (.inr l)), σ, ⟨by linarith, by linarith⟩, ?_⟩
        show S₂ l (σ, 0) = g₂ (a₃ a (σ, 0))
        have e := hpr₃ a false l hl σ ⟨hσ0.le, by linarith⟩ 0 hz
        rw [show a₃ a (σ, 0) = endGerm (a₃ a) false (σ, 0) by simp [endGerm], e]
        simp only [S₂, seamStrip, productEnd, neg_zero]
        exact h'.bicollar_of_nonneg (mul_nonneg hκ.le hσ0.le) _
      · exact ⟨.inl (.inr (.inr a)), σ, ⟨heq.ge, by linarith⟩, rfl⟩
      · rcases le_or_gt σ (1 - d / 4) with hle | hgt'
        · exact ⟨.inl (.inr (.inr a)), σ, ⟨hgt.le, hle⟩, rfl⟩
        obtain ⟨l, hl⟩ := hp₃.exists_end_eq a true
        refine ⟨.inr (.inl (.inr l)), 1 - σ, ⟨by linarith, by linarith⟩, ?_⟩
        show S₂ l (1 - σ, 0) = g₂ (a₃ a (σ, 0))
        have e := hpr₃ a true l hl (1 - σ) ⟨by linarith, by linarith⟩ 0 hz
        rw [show a₃ a (σ, 0) = endGerm (a₃ a) true (1 - σ, 0) by simp [endGerm], e]
        simp only [S₂, seamStrip, productEnd, neg_zero]
        exact h'.bicollar_of_nonneg (mul_nonneg hκ.le (by linarith)) _
    · obtain rfl : σ = 0 := hσ
      exact ⟨.inr (.inl (.inl l)), 0, ⟨by linarith, by linarith⟩, rfl⟩
    · obtain rfl : σ = 0 := hσ
      exact ⟨.inr (.inl (.inr l)), 0, ⟨by linarith, by linarith⟩, rfl⟩
    · rcases le_or_gt σ (24 - d / 4) with hle | hgt
      · exact ⟨.inr (.inr ⟨i, .inl r⟩), σ, ⟨htop i r rfl, hle⟩, rfl⟩
      · obtain ⟨l, hl⟩ := hpl c' ⟨i, r⟩
        obtain ⟨hσ1, hσ2⟩ : σ ∈ Ioo (21 : ℝ) 24 := hσ
        refine ⟨.inr (.inl (.inl l)), 24 - σ, ⟨by linarith, by linarith⟩, ?_⟩
        show S₁ l (24 - σ, 0) = lines ⟨i, .inl r⟩ (σ, 0)
        refine (hS₁ l (24 - σ, 0) ⟨by linarith, by linarith⟩).trans ?_
        simp only [sub_sub_cancel, neg_zero]
        exact congrArg (fun x : Σ i, Fin (c' i) => lines ⟨x.1, .inl x.2⟩ (σ, 0)) hl
    · rcases le_or_gt (-24 + d / 4) σ with hle | hgt
      · exact ⟨.inr (.inr ⟨i, .inr r⟩), σ, ⟨hle, hbot i r rfl⟩, rfl⟩
      · obtain ⟨l, hl⟩ := hpl c ⟨i, r⟩
        obtain ⟨hσ1, hσ2⟩ : σ ∈ Ioo (-24 : ℝ) (-21) := hσ
        refine ⟨.inr (.inl (.inr l)), -24 - σ, ⟨by linarith, by linarith⟩, ?_⟩
        show S₂ l (-24 - σ, 0) = lines ⟨i, .inr r⟩ (σ, 0)
        refine (hS₂ l (-24 - σ, 0) ⟨by linarith, by linarith⟩).trans ?_
        simp only [sub_sub_cancel, neg_zero]
        exact congrArg (fun x : Σ i, Fin (c i) => lines ⟨x.1, .inr x.2⟩ (σ, 0)) hl
  refine ⟨W, hW, hWwin, fun y σ hσ => ?_, fun y σ hσ => ?_, fun l => ?_, fun l => ?_,
    fun i p hp1 hp2 => ?_⟩
  · exact hWf (.inl (.inl y)) σ hσ (hcov _ σ hσ (fun _ _ h => by simp at h)
      fun _ _ h => by simp at h)
  · exact hWf (.inl (.inr y)) σ hσ (hcov _ σ hσ (fun _ _ h => by simp at h)
      fun _ _ h => by simp at h)
  · exact hWf (.inr (.inl (.inl l))) 0 rfl (hcov _ 0 rfl (fun _ _ h => by simp at h)
      fun _ _ h => by simp at h)
  · exact hWf (.inr (.inl (.inr l))) 0 rfl (hcov _ 0 rfl (fun _ _ h => by simp at h)
      fun _ _ h => by simp at h)
  -- off the surfaces of the strips
  have hwin : ∀ {p : ℝ × ℝ}, p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) →
      p.2 ∈ Icc (-(43 / 2) : ℝ) (43 / 2) → LinearIndependent ℝ (M := Space)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) p ((1 : ℝ), (0 : ℝ)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) p ((0 : ℝ), (1 : ℝ)), W (Γ i p)] := by
    intro p h1 h2
    have h22 : p.2 ∈ Ioo (-22 : ℝ) 22 :=
      ⟨lt_of_lt_of_le (by norm_num) h2.1, lt_of_le_of_lt h2.2 (by norm_num)⟩
    obtain ⟨d0, d1⟩ := hΓd i h1 h22
    rw [d0, d1, (hΓev i h1 h22).self_of_nhds,
      show W (((g₁ ∘ j₂ ∘ φ i) ∘ flatPt) p) = _ from hWwin i p ⟨Ioo_subset_Icc_self h1, h2⟩]
    exact _root_.Skein.OtherBridge.linearIndependent_of_isPositiveFrame _ (hframe i (flatPt p))
  have hlineW : ∀ {n : ℕ} (r : Fin n) {v : ℝ}, v ∈ Ioo (-24 : ℝ) 24 →
      IsFieldAlong (𝓡∂ (2 + 1)) (fun q : ℝ × ℝ => Γ i (strandPlace n r (-q.2), q.1)) v W →
      LinearIndependent ℝ (M := Space)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) (strandPlace n r 0, v) ((1 : ℝ), (0 : ℝ)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ i) (strandPlace n r 0, v) ((0 : ℝ), (1 : ℝ)),
          W (Γ i (strandPlace n r 0, v))] := by
    intro n r v hv hf
    obtain ⟨k, hk, ev, ew⟩ := pieceVel_pieceWidth_strand r
      ((hΓ i (p := (strandPlace n r 0, v)) (hplace r) hv).1.mdifferentiableAt (by simp))
    have hli := hf.independent
    rw [ev, ew, show Γ i (strandPlace n r (-((v, (0 : ℝ)) : ℝ × ℝ).2), ((v, (0 : ℝ)) : ℝ × ℝ).1) =
      Γ i (strandPlace n r 0, v) by simp] at hli
    have back : ∀ {x y e : Space}, LinearIndependent ℝ ![y, -k • x, e] →
        LinearIndependent ℝ ![x, y, e] := by
      intro x y e hxy
      rw [Fintype.linearIndependent_iff] at hxy ⊢
      intro a ha
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at ha
      have h0 := hxy ![a 1, -(a 0 / k), a 2] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← ha, smul_smul, show -(a 0 / k) * -k = a 0 by field_simp]
        abel)
      intro j
      fin_cases j
      exacts [by simpa [hk.ne'] using h0 1, by simpa using h0 0, by simpa using h0 2]
    exact back hli
  rcases hp2 with h2 | ⟨h2, r, hr⟩ | ⟨h2, r, hr⟩
  · exact hwin hp1 h2
  · rcases le_or_gt p.2 (43 / 2) with hle | hgt
    · exact hwin hp1 ⟨(show (-(43 / 2) : ℝ) ≤ 21 by norm_num).trans h2.1.le, hle⟩
    obtain ⟨u, v⟩ := p
    obtain rfl : u = strandPlace (c' i) r 0 := hr
    refine hlineW r ⟨(show (-24 : ℝ) < 21 by norm_num).trans h2.1, h2.2⟩ ?_
    refine hWf (.inr (.inr ⟨i, .inl r⟩)) v h2 (hcov _ v h2 (fun _ _ _ => ?_) fun i' r' h => ?_)
    · have : (43 / 2 : ℝ) < v := hgt
      linarith
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj (Sum.inr.inj h))
      exact absurd (eq_of_heq h) (by simp)
  · rcases le_or_gt (-(43 / 2)) p.2 with hle | hgt
    · exact hwin hp1 ⟨hle, h2.2.le.trans (by norm_num)⟩
    obtain ⟨u, v⟩ := p
    obtain rfl : u = strandPlace (c i) r 0 := hr
    refine hlineW r ⟨h2.1, h2.2.trans (by norm_num)⟩ ?_
    refine hWf (.inr (.inr ⟨i, .inr r⟩)) v h2 (hcov _ v h2 (fun i' r' h => ?_) fun _ _ _ => ?_)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj (Sum.inr.inj h))
      exact absurd (eq_of_heq h) (by simp)
    · have : v < (-(43 / 2) : ℝ) := hgt
      linarith

end GilmerMasbaum

end
