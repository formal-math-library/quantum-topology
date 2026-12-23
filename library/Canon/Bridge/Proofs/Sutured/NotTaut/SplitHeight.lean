/-
A balanced sutured manifold that is irreducible and not taut has a separated diagram.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.Sutured.NotTaut.Compressed
import Canon.Bridge.Proofs.Sutured.NotTaut.EmptyDiagram
import Canon.Bridge.Proofs.Sutured.NotTaut.Flip
import Canon.Bridge.Proofs.Sutured.NotTaut.Germ
import Canon.Bridge.Proofs.Sutured.NotTaut.Normalise
import Canon.Bridge.Proofs.Sutured.NotTaut.Reverse
import Canon.Bridge.Proofs.Sutured.NotTaut.SidedSmoothing
import Canon.Bridge.Proofs.Sutured.NotTaut.SphereLayer
import Canon.Bridge.Proofs.Sutured.NotTaut.Straighten
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# A split height of a sutured manifold that is not taut

Let `M` be balanced, irreducible and not taut.  Either a loop of a side is null in `M` and not in
the side, and compressing it gives a straight sided height, or a surface of smaller complexity is
homologous to `R`, and sided smoothing, straightening, normal boundary values and the sphere layer
give one.  In both cases every part of the level that holds all its boundary points has larger
Euler characteristic than `R₊`.  After the flip and with the germ of a boundary height this is a
split height, so there is a diagram with two separated families of circles.

## Main results

* `Sutured.NotTaut.exists_straightHeight`: the straight height.
* `Sutured.SuturedManifold.IsBalanced.exists_separatedDiagram_of_not_isTaut`: the diagram.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

namespace NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
  {T : (𝓡∂ 3).boundary M → ℝ} {G G' : M → ℝ} {u : (𝓡∂ 3).boundary M → ℝ}

omit [CompactSpace M] [T2Space M] in
/-- A height that agrees with a straight one near the boundary is straight. -/
theorem IsStraight.of_eventuallyEq [CompactSpace ((𝓡∂ 3).boundary M)] (hc : IsCollar c)
    (h : IsStraight c G u) (heq : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), G' q = G q) :
    IsStraight c G' u := by
  obtain ⟨δ, hδ, hu⟩ := h
  obtain ⟨O, hO, hbO, hOeq⟩ := mem_nhdsSet_iff_exists.1 heq
  obtain ⟨A, B, hA, -, h0, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) isCompact_univ
    (hO.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨r, y⟩ ⟨rfl : r = halfLineMk 0, -⟩
      exact hbO (by rw [hc.apply_zero]; exact y.2))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hA.preimage continuous_halfLineMk).mem_nhds (h0 rfl : halfLineMk 0 ∈ A))
  refine ⟨min δ ε, lt_min hδ hε, fun q hq => ?_⟩
  have hqA : q.1 ∈ A := by
    rw [← halfLineMk_coord q.1]
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]
    exact hq.trans_le (min_le_right _ _)
  exact (hOeq (hAB (a := q) ⟨hqA, hB (mem_univ q.2)⟩)).trans (hu q (hq.trans_le (min_le_left _ _)))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] in
/-- The rank condition computes the Euler characteristic. -/
theorem eulerChar_eq {X : Type} [TopologicalSpace X] {χ : ℤ} (h : Canon.HasEulerChar X χ) :
    AlgebraicTopology.eulerCharacteristic X = χ :=
  (AlgebraicTopology.eulerCharacteristic_eq_other X).trans h.eulerCharacteristic_eq

/-- A boundary point below zero is joined below zero to `R₋`. -/
theorem exists_mem_rMinus_of_neg (hT : IsCoordinate γ T) (htori : γ.tori = ∅)
    (hG : ∀ y : (𝓡∂ 3).boundary M, G y = Profile.rise (T y)) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hneg : G x < 0) :
    (connectedComponentIn {q | G q < 0} x ∩ γ.rMinus).Nonempty := by
  have hx' := hx
  rw [γ.boundary_eq, htori, union_empty] at hx'
  rcases hx' with (h | h) | h
  · rw [hG ⟨x, hx⟩, hT.rise_eq_one (y := ⟨x, hx⟩) h] at hneg
    norm_num at hneg
  · exact ⟨x, mem_connectedComponentIn hneg, h⟩
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    have hval : ∀ s ∈ Icc (-1 : ℝ) t, G (γ.collar i (z, s)) = Profile.rise s := fun s hs => by
      rw [show γ.collar i (z, s) = γ.collarToBoundary i (z, s) from rfl, hG, hT.apply_collar,
        Profile.saturate_of_abs_le
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)]
    refine ⟨γ.collar i (z, -1), ?_, (γ.mem_rMinus_iff i _).2 le_rfl⟩
    refine (isPreconnected_Icc.image _
      ((γ.collar i).contMDiff.continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (z, s))).continuousOn
      ).subset_connectedComponentIn ⟨t, right_mem_Icc.2 ht.1.le, rfl⟩ ?_
      ⟨-1, left_mem_Icc.2 ht.1.le, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hval t (right_mem_Icc.2 ht.1.le)] at hneg
    exact ((hval s hs).trans_le (Profile.monotone_rise hs.2)).trans_lt hneg

/-- A boundary point above zero is joined above zero to `R₊`. -/
theorem exists_mem_rPlus_of_pos (hT : IsCoordinate γ T) (htori : γ.tori = ∅)
    (hG : ∀ y : (𝓡∂ 3).boundary M, G y = Profile.rise (T y)) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hpos : 0 < G x) :
    (connectedComponentIn {q | 0 < G q} x ∩ γ.rPlus).Nonempty := by
  have hx' := hx
  rw [γ.boundary_eq, htori, union_empty] at hx'
  rcases hx' with (h | h) | h
  · exact ⟨x, mem_connectedComponentIn hpos, h⟩
  · rw [hG ⟨x, hx⟩, hT.rise_eq_neg_one (y := ⟨x, hx⟩) h] at hpos
    norm_num at hpos
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    have hval : ∀ s ∈ Icc t (1 : ℝ), G (γ.collar i (z, s)) = Profile.rise s := fun s hs => by
      rw [show γ.collar i (z, s) = γ.collarToBoundary i (z, s) from rfl, hG, hT.apply_collar,
        Profile.saturate_of_abs_le
          (abs_le.2 ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩)]
    refine ⟨γ.collar i (z, 1), ?_, (γ.mem_rPlus_iff i _).2 le_rfl⟩
    refine (isPreconnected_Icc.image _
      ((γ.collar i).contMDiff.continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (z, s))).continuousOn
      ).subset_connectedComponentIn ⟨t, left_mem_Icc.2 ht.2.le, rfl⟩ ?_
      ⟨1, right_mem_Icc.2 ht.2.le, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hval t (left_mem_Icc.2 ht.2.le)] at hpos
    exact hpos.trans_le ((Profile.monotone_rise hs.1).trans_eq (hval s hs).symm)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- If every part away from the boundary has Euler characteristic at most zero, every part that
holds all boundary zeros has at least that of the whole level. -/
theorem exists_le_hasEulerChar (hG : Continuous G) {χ : ℤ}
    (hχ : Canon.HasEulerChar (G ⁻¹' {0}) χ)
    (hclosed : ∀ U ⊆ G ⁻¹' {0}, IsClosed U → (∃ O, IsOpen O ∧ U = G ⁻¹' {0} ∩ O) →
      Disjoint U ((𝓡∂ 3).boundary M) → ∃ χ', Canon.HasEulerChar U χ' ∧ χ' ≤ 0)
    (hbound : ∀ U ⊆ G ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(G ⁻¹' {0})) →
      ∃ χ', Canon.HasEulerChar U χ')
    {U : Set M} (hU : U ⊆ G ⁻¹' {0})
    (hUc : IsClopen (Subtype.val ⁻¹' U : Set ↥(G ⁻¹' {0})))
    (hall : ∀ y : (𝓡∂ 3).boundary M, G y = 0 → (y : M) ∈ U) :
    ∃ χ', Canon.HasEulerChar U χ' ∧ χ ≤ χ' := by
  have hX := (isClosed_singleton (x := (0 : ℝ))).preimage hG
  have hVc : IsClopen (Subtype.val ⁻¹' (G ⁻¹' {0} \ U) : Set ↥(G ⁻¹' {0})) := by
    convert hUc.compl using 1
    exact Set.ext fun x => and_iff_right x.2
  obtain ⟨hVcl, hVo⟩ := exists_isOpen_of_isClopen hX sdiff_subset hVc
  obtain ⟨a, ha, ha0⟩ := hclosed _ sdiff_subset hVcl hVo (disjoint_left.2 fun y hy hyb =>
    hy.2 (hall ⟨y, hyb⟩ hy.1))
  obtain ⟨b, hb⟩ := hbound U hU hUc
  refine ⟨b, hb, ?_⟩
  let A : Bool → Set M := fun k => cond k U (G ⁻¹' {0} \ U)
  have h := hasEulerChar_iUnion_of_isClosed (A := A) (χ := fun k => cond k b a)
    (Bool.forall_bool.2 ⟨hVcl, (exists_isOpen_of_isClopen hX hU hUc).1⟩)
    (fun k l hkl => by
      cases k <;> cases l <;>
        first | exact absurd rfl hkl | exact disjoint_sdiff_left | exact disjoint_sdiff_right)
    (Bool.forall_bool.2 ⟨ha, hb⟩)
  rw [show (⋃ k, A k) = G ⁻¹' {0} from union_eq_iUnion.symm.trans (union_sdiff_cancel hU)] at h
  have := hχ.unique h
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  linarith

/-- **A straight height above `R₊`.**  If `M` is balanced, irreducible and not taut, some straight
sided height has larger Euler characteristic than `R₊` on every part of its level that holds all
boundary zeros. -/
theorem exists_straightHeight (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
    (hnt : ¬ γ.IsTaut) (hc : IsCollar c) (hT : IsCoordinate γ T) :
    ∃ G : M → ℝ, IsSidedHeight γ G ∧ IsStraight c G (fun y => Profile.rise (T y)) ∧
      ∀ U ⊆ G ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(G ⁻¹' {0})) →
        (∀ y : (𝓡∂ 3).boundary M, G y = 0 → (y : M) ∈ U) →
        ∃ χ, Canon.HasEulerChar U χ ∧ AlgebraicTopology.eulerCharacteristic γ.rPlus < χ := by
  classical
  have hpart : ∀ {G : M → ℝ}, IsSidedHeight γ G → ∀ U ⊆ G ⁻¹' {0},
      IsClopen (Subtype.val ⁻¹' U : Set ↥(G ⁻¹' {0})) → ∃ χ, Canon.HasEulerChar U χ :=
    fun {G} hG U hU hUc => by
      obtain ⟨n, hn⟩ := hG.toIsRegularHeight.exists_hasChiMinus o
      obtain ⟨hcl, hop⟩ := exists_isOpen_of_isClopen
        (isClosed_singleton.preimage hG.contMDiff.continuous) hU hUc
      exact (Manifold3.DoubleSum.EulerBound.of_hasChiMinus hn U hcl hop).imp fun _ h => h.1
  by_cases hplus : ∀ f : C(Circle, γ.rPlus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic
  case neg =>
    push Not at hplus
    obtain ⟨ℓ, hnull, hne⟩ := hplus
    obtain ⟨cp, -, hχ⟩ := γ.isSide_rPlus.exists_hasChiMinus hγ.2.2
      (J := Finset.univ.filter fun i => Nonempty (connectedComponentIn γ.rPlus
        (γ.collar i (1, 1)) ≃ₜ Metric.closedBall (0 : ℂ) 1)) fun i => by simp
    obtain ⟨G, hG, hGs, hGχ, hclosed⟩ := exists_compressed_height hγ hc hT ℓ hnull hne hχ
    refine ⟨G, hG, hGs, fun U hU hUc hall => ?_⟩
    obtain ⟨χ', hχ', hle⟩ :=
      exists_le_hasEulerChar hG.contMDiff.continuous hGχ hclosed (hpart hG) hU hUc hall
    exact ⟨χ', hχ', by rw [eulerChar_eq hχ]; linarith⟩
  by_cases hminus : ∀ f : C(Circle, γ.rMinus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic
  case neg =>
    push Not at hminus
    obtain ⟨ℓ, hnull, hne⟩ := hminus
    obtain ⟨cm, -, hχ⟩ := γ.isSide_rMinus.exists_hasChiMinus hγ.2.2
      (J := Finset.univ.filter fun i => Nonempty (connectedComponentIn γ.rMinus
        (γ.collar i (1, -1)) ≃ₜ Metric.closedBall (0 : ℂ) 1)) fun i => by simp
    obtain ⟨G, hG, hGs, hGχ, hclosed⟩ := exists_compressed_height_rMinus hγ hc hT ℓ hnull hne hχ
    refine ⟨G, hG, hGs, fun U hU hUc hall => ?_⟩
    obtain ⟨χ', hχ', hle⟩ :=
      exists_le_hasEulerChar hG.contMDiff.continuous hGχ hclosed (hpart hG) hU hUc hall
    exact ⟨χ', hχ', by rw [hγ.2.1, eulerChar_eq hχ]; linarith⟩
  obtain ⟨cp, cm, J, -, -, hR, hχp, hχm, -, -⟩ :=
    SuturedManifold.exists_sphere_annuli hplus hminus hγ
  obtain ⟨S, c', hS, hc', hlt⟩ : ∃ (S : Set M) (c' : ℕ),
      γ.IsHomologousToR S ∧ Surface.HasChiMinus S c' ∧ c' < cp + cm := by
    by_contra h
    push Not at h
    exact hnt ⟨hM, fun x hx => SuturedManifold.not_nonempty_homeomorph_sphere_surfaceR hγ.2.2 hx,
      SuturedManifold.isLoopIncompressible_surfaceR hplus hminus, cp + cm, hR, h⟩
  obtain ⟨G₀, n, hG₀, hn, h2n⟩ := NotTaut.exists_isSidedHeight_of_isHomologousToR γ hS hc'
  have hn₀ := Manifold3.DoubleSum.EulerBound.of_hasChiMinus hn
  obtain ⟨G₁, hG₁, hG₁s, hU₁⟩ := hc.exists_straighten hG₀.toIsRegularHeight
  have hG₁y := hG₁s.apply_boundary hc
  have hG₁side : IsSidedHeight γ G₁ :=
    ⟨hG₁, fun x hx => (hG₁y ⟨x, γ.isSide_rMinus.subset_boundary hx⟩).trans_lt
      (hG₀.neg_of_mem x hx),
    fun x hx => (hG₀.pos_of_mem x hx).trans_eq
      (hG₁y ⟨x, γ.isSide_rPlus.subset_boundary hx⟩).symm⟩
  have hn₁ : Manifold3.DoubleSum.EulerBound (G₁ ⁻¹' {0}) n := fun Z hZ ⟨W, hW, hZW⟩ => by
    obtain ⟨U', hU', hU'c, -, hχU⟩ := hU₁ Z (hZW ▸ inter_subset_left) ⟨hZ.preimage
      continuous_subtype_val, by
        convert hW.preimage continuous_subtype_val using 1
        rw [hZW]
        exact Set.ext fun x => and_iff_right x.2⟩
    obtain ⟨hcl, hop⟩ := exists_isOpen_of_isClopen
      (isClosed_singleton.preimage hG₀.contMDiff.continuous) hU' hU'c
    obtain ⟨χ, hχ, hle⟩ := hn₀ U' hcl hop
    exact ⟨χ, hχU χ hχ, hle⟩
  obtain ⟨G₂, hG₂, hG₂s, hn₂⟩ := hc.exists_normalised hγ hT hG₁side
    (by simpa only [hG₁y] using hG₁s) hn₁
  obtain ⟨G, cp', cm', d, hG, hGs, hR', hχp', hχm', hU⟩ :=
    exists_sphereLayer hγ hplus hminus hc hT hG₂ hG₂s hn₂
  have hRc : IsCompact γ.surfaceR := (γ.isClosed_rPlus.union γ.isClosed_rMinus).isCompact
  have hsum : cp + cm ≤ cp' + cm' :=
    (Manifold3.DoubleSum.EulerBound.of_hasChiMinus hR').le_of_hasChiMinus hRc hR
  have hbal := hγ.2.1
  rw [eulerChar_eq hχp', eulerChar_eq hχm'] at hbal
  refine ⟨G, hG, hGs, fun U hUs hUc hall => ?_⟩
  obtain ⟨χ, hχ, hle⟩ := hU U hUs hUc hall
  refine ⟨χ, hχ, ?_⟩
  rw [eulerChar_eq hχp']
  omega

end NotTaut

namespace SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

open NotTaut in
/-- **Not taut gives a separated diagram.**  A balanced irreducible sutured manifold that is not
taut has a diagram with some lower and some upper circles, together more than the circles of one
kind, that are disjoint. -/
theorem IsBalanced.exists_separatedDiagram_of_not_isTaut (hγ : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) (hnt : ¬ γ.IsTaut) :
    ∃ (D : BalancedDiagram γ) (Pl Pu : Finset (Fin D.size)), D.size < Pl.card + Pu.card ∧
      ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)) := by
  have htori := hγ.tori_eq_empty
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨f, w, c, T, δ, hδ, hcd, hco, hc0, hTs, hTc, hTp, hTm, hfc, hfs, hws,
    ⟨hfm, hfp, hfsut⟩, hfIcc, hfI, hwb, hreg, hincr⟩ := γ.exists_boundaryHeight_collar htori
  have hc : IsCollar c := ⟨hcd, hco, hc0⟩
  have hT : IsCoordinate γ T := ⟨hTs, hTc, hTp, hTm⟩
  obtain ⟨G, hG, hGs, hGU⟩ := exists_straightHeight hγ hM hnt hc hT
  have hGy := hGs.apply_boundary hc
  obtain ⟨G', hG', heq, ⟨O, hO, hzero⟩, hn, hp⟩ := NotTaut.exists_flip hG hγ.1
    (fun y hy h => exists_mem_rMinus_of_neg hT htori hGy hy h)
    (fun y hy h => exists_mem_rPlus_of_pos hT htori hGy hy h)
  obtain ⟨g, hgs, hgf, hgI, hgreg, hsides⟩ :=
    exists_germHeight hγ hδ hc hT hfs hfc hfI hG' (IsStraight.of_eventuallyEq hc hGs heq)
  obtain ⟨V, hV, hbV, hVf⟩ := mem_nhdsSet_iff_exists.1 hgf
  have hgb : ∀ q ∈ (𝓡∂ 3).boundary M, g q = f q := fun q hq => hVf (hbV hq)
  have hneg : {x | g x < 0} = {x | G' x < 0} := Set.ext fun q => (hsides q).1
  have hpos : {x | 0 < g x} = {x | 0 < G' x} := Set.ext fun q => (hsides q).2
  have hzero' : {q | g q = 0} = G' ⁻¹' {0} := Set.ext fun q => by
    show g q = 0 ↔ G' q = 0
    constructor <;> intro h <;> refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    exacts [((hsides q).2.2 h').ne' h, ((hsides q).1.2 h').ne h, ((hsides q).2.1 h').ne' h,
      ((hsides q).1.1 h').ne h]
  obtain ⟨χ, hχ, hlt⟩ := hGU (G' ⁻¹' {0}) (hzero.subset.trans inter_subset_left)
    ⟨(isClosed_singleton.preimage hG'.contMDiff.continuous).preimage continuous_subtype_val, by
      convert hO.preimage continuous_subtype_val using 1
      rw [hzero]
      exact Set.ext fun x => and_iff_right x.2⟩
    fun y hy => (heq.self_of_nhdsSet y y.2).trans hy
  refine hγ.exists_separatedDiagram_of_splitHeight (g := g) (w₀ := w)
    (U := c '' {p | halfLineCoord p.1 < δ} ∩ V)
    ((hco.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).inter hV)
    (fun q hq => ⟨⟨(halfLineMk 0, ⟨q, hq⟩), by simpa using hδ, hc0 ⟨q, hq⟩⟩, hbV hq⟩) hgs hws
    ⟨fun q hq => (hgb q (γ.isSide_rMinus.subset_boundary hq)).trans (hfm q hq),
      fun q hq => (hgb q (γ.isSide_rPlus.subset_boundary hq)).trans (hfp q hq),
      fun i z => (hgb _ (γ.collar_subset i (mem_range_self _))).trans (hfsut i z)⟩
    (fun q => ?_) hgI hwb (fun q hq => ?_) (fun q hq hqe => ?_) hgreg (fun z hz => ?_)
    (fun z hz => ?_) ?_
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · exact hgb q hq ▸ hfIcc q
    · exact Ioo_subset_Icc_self (hgI q (by rwa [← (𝓡∂ 3).compl_boundary]))
  · have h : g =ᶠ[𝓝 q] f := Filter.eventually_of_mem (hV.mem_nhds hq.2) hVf
    rw [h.mfderiv_eq]
    exact hreg q hq.1
  · have h : g =ᶠ[𝓝 q] f := Filter.eventually_of_mem (hV.mem_nhds hq.2) hVf
    rw [h.mfderiv_eq]
    exact hincr q hq.1 hqe
  · obtain ⟨b, hb, hbm⟩ := hn z ((hsides z).1.1 hz)
    exact ⟨b, hneg ▸ hb, (hgb b (γ.isSide_rMinus.subset_boundary hbm)).trans (hfm b hbm)⟩
  · obtain ⟨b, hb, hbp⟩ := hp z ((hsides z).2.1 hz)
    exact ⟨b, hpos ▸ hb, (hgb b (γ.isSide_rPlus.subset_boundary hbp)).trans (hfp b hbp)⟩
  · rw [hzero', eulerChar_eq hχ]
    exact hlt

end SuturedManifold

end Sutured
