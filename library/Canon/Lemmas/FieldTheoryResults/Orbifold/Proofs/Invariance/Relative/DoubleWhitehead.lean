/-
The relative Hauptvermutung on mixed doubles.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.ComparisonMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.RegularSubdivision
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.SideDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.SmoothDouble
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# A piecewise affine bijection of doubles relative to a compact part of one copy

The mixed double of two triangulations of a 3-manifold and the double of the second are of class
`C¹` in one smooth manifold.  By Whitehead's method they differ by a piecewise affine bijection
which is the relabelling on a given compact part of the open second copy, and homotopic relative to
that part to the homeomorphism which is the identity on the second copy and isotopic to the
identity on the other.

## Main results

* `FieldTheoryResults.Orbifold.MixedDouble.exists_doubleMap`: the bijection.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Geometry (SimplicialComplex)
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsC1Triangulation
  IsPiecewiseAffineBijOn)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold.MixedDouble

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}
  {D : BoundaryMatch T S B} (A : MixedDouble D)

/-- The exchange of the two copies, the identity on the seam. -/
theorem exists_swap [CompactSpace X] :
    ∃ F : A.Space ≃ₜ A.Space,
      (∀ x, F (A.fstPoint (T.toHomeomorph.symm x)) = A.sndPoint (S.toHomeomorph.symm x)) ∧
        ∀ x, F (A.sndPoint (S.toHomeomorph.symm x)) = A.fstPoint (T.toHomeomorph.symm x) := by
  classical
  set j₁ := A.fstPoint ∘ T.toHomeomorph.symm
  set j₂ := A.sndPoint ∘ S.toHomeomorph.symm
  obtain ⟨h₁, h₂, hc⟩ : IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧
    range j₁ ∪ range j₂ = univ := A.isGlued
  let F : A.Space → A.Space := fun p =>
    if h : p ∈ range j₁ then j₂ h.choose else
      if h' : p ∈ range j₂ then j₁ h'.choose else p
  have hF₁ : ∀ x, F (j₁ x) = j₂ x := fun x => by
    have h : j₁ x ∈ range j₁ := mem_range_self x
    simp only [F, dif_pos h]
    rw [h₁.injective h.choose_spec]
  have hF₂ : ∀ x, F (j₂ x) = j₁ x := fun x => by
    by_cases h : j₂ x ∈ range j₁
    · obtain ⟨y, hy⟩ := h
      obtain ⟨rfl, -⟩ := A.fst_eq_snd_iff.1 hy
      rw [← hy, hF₁, hy]
    · have h' : j₂ x ∈ range j₂ := mem_range_self x
      simp only [F, dif_neg h, dif_pos h']
      rw [h₂.injective h'.choose_spec]
  have hinv : Involutive F := fun p => by
    rcases (show p ∈ range j₁ ∪ range j₂ by rw [hc]; trivial) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hF₁, hF₂]
    · rw [hF₂, hF₁]
  have hcont : Continuous F := by
    have hon : ∀ {j k : X → A.Space}, IsClosedEmbedding j → Continuous k →
        (∀ x, F (j x) = k x) → ContinuousOn F (range j) := fun {j k} hj hk h => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hk.comp hj.isEmbedding.toHomeomorph.symm.continuous).congr fun p => ?_
      obtain ⟨x, rfl⟩ := hj.isEmbedding.toHomeomorph.surjective p
      simp only [comp_apply, Homeomorph.symm_apply_apply]
      exact (h x).symm
    rw [← continuousOn_univ, ← hc]
    exact (hon h₁ h₂.continuous hF₁).union_of_isClosed (hon h₂ h₁.continuous hF₂)
      h₁.isClosed_range h₂.isClosed_range
  exact ⟨⟨hinv.toPerm F, hcont, hcont⟩, hF₁, hF₂⟩

/-- The inverse of an isotopy relative to a subset is a homotopy relative to it. -/
theorem homotopicRel_symm_of_isIsotopicToIdRel {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    {φ : Y ≃ₜ Y} (h : Canon.IsIsotopicToIdRel Z φ) :
    (φ.symm : C(Y, Y)).HomotopicRel (ContinuousMap.id Y) Z := by
  obtain ⟨F, hF, hF0, hF1, hFZ⟩ := h
  refine ⟨{
    toFun := fun p => (F.symm (σ p.1, p.2)).2
    continuous_toFun := continuous_snd.comp (F.symm.continuous.comp (by fun_prop))
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_
    prop' := fun t y hy => ?_ }⟩
  · show (F.symm (σ 0, y)).2 = φ.symm y
    rw [unitInterval.symm_zero, F.symm_apply_eq.2
      (show (1, y) = F (1, φ.symm y) by rw [hF1, φ.apply_symm_apply])]
  · show (F.symm (σ 1, y)).2 = y
    rw [unitInterval.symm_one, F.symm_apply_eq.2 (hF0 y).symm]
  · show (F.symm (σ t, y)).2 = φ.symm y
    have hfix : φ y = y := congrArg Prod.snd ((hF1 y).symm.trans (hFZ 1 y hy))
    rw [F.symm_apply_eq.2 (hFZ _ y hy).symm, φ.symm_apply_eq.2 hfix.symm]

open Classical in
/-- **The double of the mixed double and the double of the second triangulation.**  A piecewise
affine bijection which is the relabelling on a given compact part of the open second copy and is
homotopic relative to it to a homeomorphism that is the identity on the second copy and isotopic
to it on the first. -/
theorem exists_doubleMap [Nonempty X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 X)ᶜ)
    (A' : MixedDouble D.diag) {P : Set A.Space} (hP : IsCompact P)
    (hPpos : ∀ p ∈ P, 0 < A.heightFun p.1) :
    ∃ (τ : (Fin A.card → ℝ) → Fin A'.card → ℝ) (ψ : X ≃ₜ X) (h : C(A.Space, A'.Space))
      (H : C(I × A.Space, A'.Space)),
      IsPiecewiseAffineBijOn τ A.complex.stdRealization A'.complex.stdRealization ∧
        (ψ : C(X, X)).HomotopicRel (ContinuousMap.id X) B ∧
        (∀ y, h (A.sndPoint y) = A'.sndPoint y) ∧
        (∀ x, h (A.fstPoint (T.toHomeomorph.symm x)) =
          A'.fstPoint (S.toHomeomorph.symm (ψ x))) ∧
        (∀ p ∈ P, τ p.1 = (h p).1) ∧ (∀ p, H (0, p) = h p) ∧
        (∀ p, (H (1, p) : Fin A'.card → ℝ) = τ p.1) ∧
        ∀ (t : I), ∀ p ∈ P, H (t, p) = h p := by
  have : CompactSpace T.complex.stdRealization := T.complex.compactSpace_realization
  have : CompactSpace X := T.toHomeomorph.compactSpace
  have : CompactSpace A.Space := A.complex.compactSpace_realization
  have : CompactSpace A'.Space := A'.complex.compactSpace_realization
  have : Nonempty A.Space :=
    ⟨A.sndPoint (S.toHomeomorph.symm (Classical.arbitrary X))⟩
  have : Nonempty A'.Space :=
    ⟨A'.sndPoint (S.toHomeomorph.symm (Classical.arbitrary X))⟩
  let f : (Fin A.card → ℝ) → A.Space := fun z =>
    if hz : z ∈ A.complex.stdRealization then ⟨z, hz⟩ else Classical.arbitrary _
  have hf : ∀ x : A.Space, f x = x := fun x => dif_pos x.2
  obtain ⟨cs, hcs, ⟨o⟩, hC1, g, hg, hgsign, hreg⟩ := A.exists_smoothStructure hX hB μ hf
  let := cs
  have hpos : ∀ p, 0 < g p ↔ 0 < A.heightFun p.1 := fun p => by
    rw [← sign_eq_one_iff, hgsign, sign_eq_one_iff]
  have hneg : ∀ p, g p < 0 ↔ A.heightFun p.1 < 0 := fun p => by
    rw [← sign_eq_neg_one_iff, hgsign, sign_eq_neg_one_iff]
  have hzero : ∀ p, g p = 0 ↔ A.heightFun p.1 = 0 := fun p => by
    rw [← sign_eq_zero_iff, hgsign, sign_eq_zero_iff]
  obtain ⟨F, hF₁, hF₂⟩ := A.exists_swap
  -- the diffeomorphism exchanging the copies
  obtain ⟨Θ, φ, hΘ0, hΘp, hφ, hΘF⟩ := Manifold3.exists_diffeomorph_side o hg hreg F
    (fun p => by
      rcases A.mem_range_or p with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [← T.toHomeomorph.symm_apply_apply y, hF₁, hpos, hneg]
        exact iff_of_false (A.heightFun_fstPoint _).1.not_gt
          (A.heightFun_sndPoint _).1.not_gt
      · rw [← S.toHomeomorph.symm_apply_apply y, hF₂, hpos, hneg]
        obtain ⟨h1, h2⟩ := A.heightFun_sndPoint (S.toHomeomorph.symm (S.toHomeomorph y))
        obtain ⟨h3, h4⟩ := A.heightFun_fstPoint (T.toHomeomorph.symm (S.toHomeomorph y))
        rw [S.toHomeomorph.apply_symm_apply] at h2
        rw [T.toHomeomorph.apply_symm_apply] at h4
        constructor
        · exact fun h => h3.lt_of_ne fun e => h.ne' (h2.2 (h4.1 e))
        · exact fun h => h1.lt_of_ne fun e => h.ne (h4.2 (h2.1 e.symm)))
    fun p hp => by
      rw [hzero] at hp
      obtain ⟨y, rfl⟩ : p ∈ range A.sndPoint := A.range_sndPoint ▸ hp.ge
      have hyB := (A.heightFun_sndPoint y).2.1 hp
      rw [← S.toHomeomorph.symm_apply_apply y, hF₂]
      exact A.fst_eq_snd_iff.2 ⟨rfl, hyB⟩
  have hrange : range (A.sndPoint ∘ S.toHomeomorph.symm) = {p | 0 ≤ g p} := by
    ext p
    rw [EquivLike.range_comp, A.range_sndPoint, mem_ofPred_eq, mem_ofPred_eq, ← not_lt, ← hneg,
      not_lt]
  let e : X ≃ₜ {p // 0 ≤ g p} :=
    A.isGlued.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have he : ∀ x, (e x).1 = A.sndPoint (S.toHomeomorph.symm x) := fun x => rfl
  let φX : X ≃ₜ X := e.trans (φ.trans e.symm)
  have hψ : (φX.symm : C(X, X)).HomotopicRel (ContinuousMap.id X) B := by
    obtain ⟨G⟩ := homotopicRel_symm_of_isIsotopicToIdRel hφ
    have heB : ∀ x ∈ B, g (e x).1 = 0 := fun x hx => by
      rw [hzero, he, (A.heightFun_sndPoint _).2, S.toHomeomorph.apply_symm_apply]
      exact hx
    refine ⟨{
      toFun := fun p => e.symm (G (p.1, e p.2))
      continuous_toFun := e.symm.continuous.comp
        (G.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_
      prop' := fun t x hx => ?_ }⟩
    · show e.symm (G (0, e x)) = φX.symm x
      rw [G.apply_zero]
      rfl
    · show e.symm (G (1, e x)) = x
      rw [G.apply_one]
      exact e.symm_apply_apply x
    · show e.symm (G (t, e x)) = φX.symm x
      rw [G.eq_fst t (show g (e x).1 = 0 from heB x hx)]
      rfl
  -- the double of the second triangulation in the same manifold
  obtain ⟨g', hC1', hsnd, hfst⟩ := A.exists_comparisonMap A' hf hC1 Θ
    (fun p hp => hΘ0 p ((hzero p).2 hp)) fun p => by rw [← hpos, ← hneg]; exact hΘp p
  have hKA : A.geometricComplex.space = A.complex.stdRealization := A.space_geometricComplex
  have hKA' : A'.geometricComplex.space = A'.complex.stdRealization := A'.space_geometricComplex
  obtain ⟨R, hR, hRc⟩ := hC1.exists_isC1Complex A.finite_faces_geometricComplex
  obtain ⟨R', hR', hRc'⟩ := hC1'.exists_isC1Complex A'.finite_faces_geometricComplex
  have hRs : R.space = A.complex.stdRealization := hR.space_eq.trans hKA
  have hRs' : R'.space = A'.complex.stdRealization := hR'.space_eq.trans hKA'
  let E : A'.Space ≃ₜ A.Space := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => g' z.1)
      ⟨fun a b e => Subtype.ext (hC1'.bijOn.injOn (hKA'.ge a.2) (hKA'.ge b.2) e),
        fun p => by
          obtain ⟨z, hz, rfl⟩ := hC1'.bijOn.surjOn (mem_univ p)
          exact ⟨⟨z, hKA'.le hz⟩, rfl⟩⟩)
    (continuousOn_iff_continuous_domRestrict.1 (hRc'.continuousOn.mono hRs'.ge))
  have hE : ∀ z, E z = g' z.1 := fun z => rfl
  -- Whitehead's method away from the compact part
  set 𝔄 := {χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ A.Space | χ.source ⊆ Pᶜ}
  set U := {p : A.Space | 0 < A.heightFun p.1}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (A.heightFun.continuous.comp continuous_subtype_val)
  have himg : f '' R.space = univ := eq_univ_of_forall fun p => ⟨p.1, hRs.ge p.2, hf p⟩
  have himg' : g' '' R'.space = univ := eq_univ_of_forall fun p => by
    obtain ⟨z, hz, rfl⟩ := hC1'.bijOn.surjOn (mem_univ p)
    exact ⟨z, hR'.space_eq.ge hz, rfl⟩
  have hinv : ∀ z : A'.Space, invFunOn g' R'.space (g' z.1) = z.1 := fun z =>
    hRc'.injOn.leftInvOn_invFunOn (hRs'.ge z.2)
  have hcompat : Canon.IsCompatibleOn R f R' g' U := by
    refine (Canon.isPiecewiseAffineOn_continuousAffineMap
      (relabelCLM A.snd A'.snd).toContinuousAffineMap _).congr fun z hz => ?_
    have hzU : 0 < A.heightFun z := by
      have := hz.2
      rwa [mem_preimage, show f z = ⟨z, hRs.le hz.1⟩ from hf ⟨z, hRs.le hz.1⟩] at this
    obtain ⟨y, hy⟩ : (⟨z, hRs.le hz.1⟩ : A.Space) ∈ range A.sndPoint :=
      A.range_sndPoint ▸ hzU.le
    rw [show z = (A.sndPoint y).1 from (congrArg Subtype.val hy).symm, hf, ← hsnd y, hinv, hsnd]
    exact (relabelCLM_extend A.snd A'.snd y.1).symm
  have hcover : ∀ p ∉ P, ∃ χ ∈ 𝔄, p ∈ χ.source := fun p hp =>
    ⟨(chartAt _ p).restr Pᶜ,
      ⟨restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3))
        (IsManifold.chart_mem_maximalAtlas p) hP.isClosed.isOpen_compl,
        by rw [OpenPartialHomeomorph.restr_source' _ _ hP.isClosed.isOpen_compl]
           exact inter_subset_right⟩,
      by rw [OpenPartialHomeomorph.restr_source' _ _ hP.isClosed.isOpen_compl]
         exact ⟨mem_chart_source _ p, hp⟩⟩
  obtain ⟨τ, τi, W, hτ, -, hτm, hτim, hτl, hτr, -, hWsub, hτW, H, hHc, -, hH01, hHW⟩ :=
    Canon.IsC1Complex.exists_piecewiseAffine_rel (𝔄 := 𝔄)
      (⟨fun χ hχ χ' hχ' =>
        (Manifold3.isC1Atlas_maximalAtlas (n := 3)).strict_change χ hχ.1 χ' hχ'.1⟩)
      (⟨hRc.finite, hRc.injOn, hRc.continuousOn, fun χ hχ => hRc.strict χ hχ.1⟩)
      (⟨hRc'.finite, hRc'.injOn, hRc'.continuousOn, fun χ hχ => hRc'.strict χ hχ.1⟩)
      himg himg' hU hcompat fun p hp => hPpos p <| by
        by_contra hn
        obtain ⟨χ, hχ, hpχ⟩ := hcover p hn
        exact hp.2 ⟨by simp, mem_iUnion₂.2 ⟨χ, hχ, hpχ⟩⟩
  have hPW : ∀ p ∈ P, p ∈ W := fun p hp => hWsub fun hn => by
    obtain ⟨χ, hχ, hpχ⟩ := mem_iUnion₂.1 hn.2
    exact hχ.2 hpχ hp
  let hmap : C(A.Space, A'.Space) := ⟨E.symm, E.symm.continuous⟩
  have hsnd' : ∀ y, hmap (A.sndPoint y) = A'.sndPoint y := fun y =>
    E.symm_apply_eq.2 (hsnd y).symm
  let Hc : C(I × A.Space, A'.Space) := ⟨fun p => E.symm (H (p.1, p.2.1)),
    E.symm.continuous.comp (hHc.comp_continuous (by fun_prop)
      fun p => ⟨mem_univ _, hRs.ge p.2.2⟩)⟩
  refine ⟨τ, φX.symm, hmap, Hc, ⟨hRs ▸ hτ, ?_⟩, hψ, hsnd', fun x => ?_, fun p hp => ?_,
    fun p => ?_, fun p => ?_, fun t p hp => ?_⟩
  · rw [← hRs, ← hRs']
    exact InvOn.bijOn ⟨hτl, hτr⟩ hτm hτim
  · refine E.symm_apply_eq.2 ?_
    rw [hE, hfst, ← he]
    show _ = Θ (e (φX.symm x)).1
    rw [hΘF, show φ (e (φX.symm x)) = e x by simp [φX], he, hF₂]
  · rw [hτW p.1 (hRs.ge p.2) (by rw [hf]; exact hPW p hp), hf]
    conv_lhs => rw [← E.apply_symm_apply p, hE, hinv]
    rfl
  · exact congrArg E.symm ((hH01 p.1 (hRs.ge p.2)).1.trans (hf p))
  · show (E.symm (H (1, p.1))).1 = τ p.1
    rw [(hH01 p.1 (hRs.ge p.2)).2]
    exact congrArg Subtype.val
      (E.symm_apply_eq.2 (hE ⟨τ p.1, hRs'.le (hτm (hRs.ge p.2))⟩).symm)
  · exact congrArg E.symm ((hHW t p.1 (hRs.ge p.2) (by rw [hf]; exact hPW p hp)).trans (hf p))

end FieldTheoryResults.Orbifold.MixedDouble
