/-
A bounding pair of genus one of this library as a bounding pair of bands of the other.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Bridge.Proofs.CGP.State.Johnson.PairHomology
import Canon.Bridge.Proofs.CGP.State.Johnson.PairSign
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.Surface.FirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.SubsurfaceInterior
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass

/-!
# Bounding pairs as pairs of bands

The annuli of Dehn twists about a bounding pair of genus one, narrowed and turned so that the
subsurface lies on the left of the first and on the right of the second, form a bounding pair of
bands: the cores are then homologous with the directions of the bands.  The bounding pair map is a
representative of the product of the first twist with the inverse of the second.

## Main results

* `Surface.exists_isBoundingPair`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Surface

open Canon (IsAnnularBand IsOrientationPreserving)
open Canon.Skein.Torus (planeManifoldOrientation)

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A positive band turned half round is a positive band with the same range and core. -/
private theorem band_neg {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hpos : IsOrientationPreserving planeManifoldOrientation S.orientation.toOther e) :
    IsAnnularBand (𝓡 2) (fun q => e (-q)) ∧
      IsOrientationPreserving planeManifoldOrientation S.orientation.toOther (fun q => e (-q)) ∧
      range (fun q => e (-q)) = range e ∧
      Canon.Band.core (fun q => e (-q)) = Canon.Band.core e := by
  have hflip : ∀ q : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => -x)
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q => (hasFDerivAt_id q).fun_neg
  refine ⟨⟨he.contMDiff.comp contDiff_neg.contMDiff, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩,
    he.isOrientationPreserving_comp _ hpos contDiff_neg fun q => ?_,
    (Equiv.neg (ℝ × ℝ)).surjective.range_comp e, ?_⟩
  · change e (-(x + 1), -s) = e (-x, -s)
    rw [← he.periodic (-(x + 1)) (-s), show -(x + 1) + 1 = -x by ring]
  · obtain ⟨h₂, m, hm⟩ := he.injective_mod _ _ h
    exact ⟨by simpa using h₂, -m, by simp at hm; push_cast; linarith⟩
  · rw [show (fun q : ℝ × ℝ => e (-q)) = e ∘ fun q => -q from rfl,
      mfderiv_comp q ((he.contMDiff.mdifferentiable (by simp)) _)
        (hflip q).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hflip q).fderiv]
    exact (he.bijective_mfderiv (-q)).comp
      ⟨fun a b h => neg_injective h, fun w => ⟨-w, neg_neg w⟩⟩
  · show 0 < LinearMap.det (fderiv ℝ (fun x : ℝ × ℝ => -x) q).toLinearMap
    rw [(hflip q).fderiv, Canon.det_of_apply_fst (a := -1) (by simp)]
    simp
  · ext y
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨-x, by simp⟩

/-- A closed region with dense interior which meets a band in its core alone on the frontier lies
on one side of it. -/
private theorem side {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) {R : Set S.carrier}
    (hR : IsClosed R) (hdense : R ⊆ closure (interior R))
    (hfr : ∀ q, e q ∈ frontier R ↔ q.2 = 0) :
    (∀ q, e q ∈ R ↔ 0 ≤ q.2) ∨ ∀ q, e q ∈ R ↔ q.2 ≤ 0 := by
  have hcore : ∀ q : ℝ × ℝ, q.2 = 0 → e q ∈ R := fun q hq => hR.frontier_subset ((hfr q).2 hq)
  have hhalf : ∀ H : Set (ℝ × ℝ), IsPreconnected H → (∀ q ∈ H, q.2 ≠ 0) →
      (∀ q ∈ H, e q ∈ R) ∨ ∀ q ∈ H, e q ∉ R := fun H hH h0 => by
    have := ((hH.image _ he.contMDiff.continuous.continuousOn).subset_or_subset isOpen_interior
      hR.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_)
    · exact this.imp (fun h q hq => interior_subset (h ⟨q, hq, rfl⟩)) fun h q hq => h ⟨q, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      by_cases hqR : e q ∈ R
      · exact Or.inl (by_contra fun hi => h0 q hq ((hfr q).1 ⟨subset_closure hqR, hi⟩))
      · exact Or.inr hqR
  have hup := hhalf {q | 0 < q.2}
    (((convex_Ioi (0 : ℝ)).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).isPreconnected)
    fun q (hq : 0 < q.2) => hq.ne'
  have hdown := hhalf {q | q.2 < 0}
    (((convex_Iio (0 : ℝ)).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).isPreconnected)
    fun q (hq : q.2 < 0) => hq.ne
  rcases hup with hu | hu <;> rcases hdown with hd | hd
  · refine absurd ?_ ((hfr (0, 0)).2 rfl).2
    refine interior_maximal (t := range e) ?_ he.isOpen_range (mem_range_self _)
    rintro _ ⟨q, rfl⟩
    rcases lt_trichotomy q.2 0 with h | h | h
    exacts [hd q h, hcore q h, hu q h]
  · refine Or.inl fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · by_contra hcon
      exact hd q (lt_of_not_ge hcon) hq
    · rcases eq_or_lt_of_le hq with h | h
      exacts [hcore q h.symm, hu q h]
  · refine Or.inr fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · by_contra hcon
      exact hu q (lt_of_not_ge hcon) hq
    · rcases eq_or_lt_of_le hq with h | h
      exacts [hcore q h, hd q h]
  · obtain ⟨_, hx, ⟨q, rfl⟩⟩ := mem_closure_iff.1 (hdense (hcore (0, 0) rfl)) _ he.isOpen_range
      (mem_range_self _) |>.imp fun _ h => And.intro h.2 h.1
    rcases lt_trichotomy q.2 0 with h | h | h
    exacts [absurd (interior_subset hx) (hd q h), absurd hx ((hfr q).2 h).2,
      absurd (interior_subset hx) (hu q h)]

/-- A set from which a finite set is removed keeps a connected complement. -/
private theorem isPreconnected_compl {A P : Set S.carrier} (hA : IsClosed A) (hP : P.Finite)
    (h : IsConnected (A ∪ P)ᶜ) : IsPreconnected Aᶜ := by
  refine h.isPreconnected.subset_closure (compl_subset_compl.2 subset_union_left) fun x hx => ?_
  refine mem_closure_iff.2 fun O hO hxO => ?_
  have hinf : (O ∩ Aᶜ).Infinite := by
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have ho : IsOpen (c '' (O ∩ Aᶜ ∩ c.source)) :=
      c.isOpen_image_of_subset_source ((hO.inter hA.isOpen_compl).inter c.open_source)
        inter_subset_right
    have : (𝓝[≠] c x).NeBot := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) _
    have hi : (c '' (O ∩ Aᶜ ∩ c.source)).Infinite := infinite_of_mem_nhds (c x)
      (ho.mem_nhds ⟨x, ⟨⟨hxO, hx⟩, mem_chart_source _ x⟩, rfl⟩)
    exact hi.of_image.mono inter_subset_left
  obtain ⟨y, ⟨hy, hyA⟩, hyP⟩ := (hinf.sdiff hP).nonempty
  exact ⟨y, hy, by simp at hyA ⊢; exact ⟨hyA, hyP⟩⟩

/-- **Bounding pairs as pairs of bands.**  Dehn twists about the curves of a bounding pair of
genus one have product `φa * φb⁻¹` the class of a bounding pair map of genus one of the other
part of the library, whose bands miss any finite set off the curves. -/
theorem exists_isBoundingPair [ConnectedSpace S.carrier] {P B a b : Set S.carrier}
    (hP : P.Finite) (hB : B.Finite) (h : IsGenusOneBoundingPair P a b)
    (hBab : Disjoint B (a ∪ b)) {φa φb : Mod S.orientation P}
    (ha : IsDehnTwist S.orientation P a φa) (hb : IsDehnTwist S.orientation P b φb) :
    ∃ (ea eb : ℝ × ℝ → S.carrier)
      (hab : Canon.IsBoundingPair S.orientation.toOther P 1 ea eb),
      Disjoint (range ea) B ∧ Disjoint (range eb) B ∧
      ∃ f : diffeoGroup S.orientation P,
        (∀ x, (f : S.carrier ≃ₜ S.carrier) x = (hab.map : S.carrier ≃ₜ S.carrier) x) ∧
        (QuotientGroup.mk f : Mod S.orientation P) = φa * φb⁻¹ := by
  obtain ⟨hsa, hsb, hdab, -, -, hca, hcb, hloops, R, hRc, hfr, hRt⟩ := h
  have hcpt : ∀ {c : Set S.carrier}, IsSimpleClosedCurve c → IsCompact c := fun {c} hc => by
    obtain ⟨γ, hγ, rfl⟩ := hc
    exact isCompact_range hγ.continuous
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hcpt hsa) (hcpt hsb) hdab
  have hBc := hB.isClosed
  obtain ⟨ea, hea, heap, hraU, hPa, hcorea, fa, hfa, hφa⟩ :=
    exists_band_of_isDehnTwist ha (hU.sdiff hBc)
      fun x hx => ⟨haU hx, fun hxB => disjoint_left.1 hBab hxB (Or.inl hx)⟩
  obtain ⟨eb, heb, hebp, hrbV, hPb, hcoreb, fb, hfb, hφb⟩ :=
    exists_band_of_isDehnTwist hb (hV.sdiff hBc)
      fun x hx => ⟨hbV hx, fun hxB => disjoint_left.1 hBab hxB (Or.inr hx)⟩
  have hdisj : Disjoint (range ea) (range eb) :=
    hUV.mono (fun x hx => (hraU hx).1) fun x hx => (hrbV hx).1
  have hmem : ∀ {e : ℝ × ℝ → S.carrier}, IsAnnularBand (𝓡 2) e → ∀ q : ℝ × ℝ,
      e q ∈ Canon.Band.core e ↔ q.2 = 0 := fun {e} he q =>
    ⟨fun ⟨t, ht⟩ => (he.injective_mod (t, 0) q ht).1.symm, fun hq => ⟨q.1, by rw [← hq]⟩⟩
  have hRm := hRt.isOrientableManifold_other
  have hdense : R ⊆ closure (interior R) := fun x hx => by
    refine mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨y, hyO, hy⟩ := (hRm.1.dense_manifoldInterior.inter_open_nonempty _
      (hO.preimage continuous_subtype_val) ⟨⟨x, hx⟩, hxO⟩)
    exact ⟨y, hyO, mem_interior_iff_mem_nhds.2
      (Canon.mem_nhds_of_mem_manifoldInterior (I := 𝓡 2) finrank_euclideanSpace_fin hy)⟩
  have hR : IsClosed R := hRc.isClosed
  -- the two bands, turned to the sides of the subsurface
  obtain ⟨ea', hea', heap', hra', hca', hRa, hta⟩ : ∃ e : ℝ × ℝ → S.carrier,
      IsAnnularBand (𝓡 2) e ∧
      IsOrientationPreserving planeManifoldOrientation S.orientation.toOther e ∧
      range e = range ea ∧ Canon.Band.core e = a ∧ (∀ q, e q ∈ R ↔ 0 ≤ q.2) ∧
      Canon.Band.twist e 1 = Canon.Band.twist ea 1 := by
    rcases side hea hR hdense fun q => by
        rw [hfr, ← hcorea, ← hcoreb]
        exact ⟨fun h => (hmem hea q).1 (h.resolve_right fun ⟨t, ht⟩ =>
          disjoint_left.1 hdisj (mem_range_self q) ⟨(t, 0), ht⟩),
          fun h => Or.inl ((hmem hea q).2 h)⟩ with h | h
    · exact ⟨ea, hea, heap, rfl, hcorea, h, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := band_neg hea heap
      exact ⟨_, h1, h2, h3, h4.trans hcorea, fun q => (h (-q)).trans (by simp),
        Canon.Band.twist_comp_neg hea h1 1⟩
  obtain ⟨eb', heb', hebp', hrb', hcb', hRb, htb⟩ : ∃ e : ℝ × ℝ → S.carrier,
      IsAnnularBand (𝓡 2) e ∧
      IsOrientationPreserving planeManifoldOrientation S.orientation.toOther e ∧
      range e = range eb ∧ Canon.Band.core e = b ∧ (∀ q, e q ∈ R ↔ q.2 ≤ 0) ∧
      Canon.Band.twist e 1 = Canon.Band.twist eb 1 := by
    rcases side heb hR hdense fun q => by
        rw [hfr, ← hcorea, ← hcoreb]
        exact ⟨fun h => (hmem heb q).1 (h.resolve_left fun ⟨t, ht⟩ =>
          disjoint_left.1 hdisj ⟨(t, 0), ht⟩ (mem_range_self q)),
          fun h => Or.inr ((hmem heb q).2 h)⟩ with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := band_neg heb hebp
      exact ⟨_, h1, h2, h3, h4.trans hcoreb, fun q => (h (-q)).trans (by simp),
        Canon.Band.twist_comp_neg heb h1 1⟩
    · exact ⟨eb, heb, hebp, rfl, hcoreb, h, rfl⟩
  have hdisj' : Disjoint (range ea') (range eb') := by rwa [hra', hrb']
  have hPa' : Disjoint (range ea') P := by rwa [hra']
  have hPb' : Disjoint (range eb') P := by rwa [hrb']
  have hna : IsPreconnected (Canon.Band.core ea')ᶜ :=
    hca'.symm ▸ isPreconnected_compl (hcpt hsa).isClosed hP hca
  have hnb : IsPreconnected (Canon.Band.core eb')ᶜ :=
    hcb'.symm ▸ isPreconnected_compl (hcpt hsb).isClosed hP hcb
  have hfr' : frontier R = Canon.Band.core ea' ∪ Canon.Band.core eb' := by rw [hfr, hca', hcb']
  have hhom := Canon.loopCycleClass_coreLoop_eq_or_eq_neg (S := S.toOther) hea' heb' hPa' hPb'
    (by rw [hca', hcb']; exact hloops)
  have hne := Canon.loopCycleClass_coreLoop_ne_neg (S := S.toOther) hea' heb' heap' hebp' hdisj'
    hPa' hPb' hna hnb hR hfr' hRa hRb
  -- the subsurface
  obtain ⟨h1, -, -, h4⟩ := band_neg heb' hebp'
  have hdom : Canon.BandDomain ![ea', fun q => eb' (-q)] R := by
    refine ⟨fun i => ?_, fun i q => ?_, fun x hx => ?_⟩
    · fin_cases i
      exacts [hea', h1]
    · fin_cases i
      exacts [hRa q, (hRb (-q)).trans (by simp)]
    · by_cases hxi : x ∈ interior R
      · exact Or.inl hxi
      · refine Or.inr ?_
        have hxf : x ∈ frontier R := ⟨subset_closure hx, hxi⟩
        rw [hfr', ← h4] at hxf
        rcases hxf with ⟨t, ht⟩ | ⟨t, ht⟩
        exacts [⟨0, t, ht⟩, ⟨1, t, ht⟩]
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hbd : Subtype.val '' Canon.manifoldBoundary 2 R =
      Canon.Band.core ea' ∪ Canon.Band.core eb' := by
    rw [hdom.image_manifoldBoundary, ← h4]
    ext x
    simp [Canon.Band.core, Fin.exists_fin_two]
  have htype : Canon.IsSurfaceOfType 1 2 R := by
    refine ⟨hRm, hRt.compactSpace, hRt.connectedSpace, ?_,
      fun x => hRt.nonempty_addEquiv_abelianization (m := 1) x⟩
    let D := Canon.manifoldBoundary 2 R
    have hD : ∀ z : D, ((z : R) : S.carrier) ∈ a ∪ b := fun z => by
      rw [← hca', ← hcb', ← hbd]
      exact ⟨z, z.2, rfl⟩
    classical
    let g : D → Fin 2 := fun z => if ((z : R) : S.carrier) ∈ a then 0 else 1
    have hg : Continuous g := by
      refine continuous_discrete_rng.2 fun i => ?_
      have hval : Continuous fun z : D => ((z : R) : S.carrier) := by fun_prop
      fin_cases i
      · have : g ⁻¹' {0} = (fun z : D => ((z : R) : S.carrier)) ⁻¹' bᶜ := by
          ext z
          rcases hD z with hz | hz
          · simp [g, hz, disjoint_left.1 hdab hz]
          · simp [g, hz, disjoint_right.1 hdab hz]
        exact this ▸ (hcpt hsb).isClosed.isOpen_compl.preimage hval
      · have : g ⁻¹' {1} = (fun z : D => ((z : R) : S.carrier)) ⁻¹' aᶜ := by
          ext z
          rcases hD z with hz | hz
          · simp [g, hz]
          · simp [g, disjoint_right.1 hdab hz]
        exact this ▸ (hcpt hsa).isClosed.isOpen_compl.preimage hval
    have hconn : ∀ {e : ℝ × ℝ → S.carrier}, IsAnnularBand (𝓡 2) e →
        Canon.Band.core e ⊆ Canon.Band.core ea' ∪ Canon.Band.core eb' →
        IsPreconnected ((fun z : D => ((z : R) : S.carrier)) ⁻¹' Canon.Band.core e) :=
      fun {e} he hsub => by
      refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isPreconnected_image.1 ?_
      change IsPreconnected ((fun z : D => ((z : R) : S.carrier)) '' _)
      rw [image_preimage_eq_inter_range, inter_eq_left.2]
      · exact isPreconnected_range (he.contMDiff.continuous.comp (by fun_prop))
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := hbd.ge (hsub hx)
        exact ⟨⟨z, hz⟩, rfl⟩
    refine ⟨Equiv.ofBijective hg.connectedComponentsLift ⟨?_, ?_⟩⟩
    · intro u v huv
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe u
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe v
      rw [hg.connectedComponentsLift_apply_coe, hg.connectedComponentsLift_apply_coe] at huv
      refine ConnectedComponents.coe_eq_coe'.2 ?_
      rcases hD y with hy | hy <;> rcases hD z with hz | hz
      · exact (hconn hea' subset_union_left).subset_connectedComponent (hca'.symm ▸ hz)
          (hca'.symm ▸ hy)
      · simp [g, hy, disjoint_right.1 hdab hz] at huv
      · simp [g, hz, disjoint_right.1 hdab hy] at huv
      · exact (hconn heb' subset_union_right).subset_connectedComponent (hcb'.symm ▸ hz)
          (hcb'.symm ▸ hy)
    · intro i
      fin_cases i
      · obtain ⟨z, hz, hzx⟩ := hbd.ge (Or.inl ⟨0, rfl⟩)
        refine ⟨ConnectedComponents.mk (⟨z, hz⟩ : D), ?_⟩
        rw [hg.connectedComponentsLift_apply_coe]
        exact if_pos (hca' ▸ ⟨0, hzx.symm⟩)
      · obtain ⟨z, hz, hzx⟩ := hbd.ge (Or.inr ⟨0, rfl⟩)
        refine ⟨ConnectedComponents.mk (⟨z, hz⟩ : D), ?_⟩
        rw [hg.connectedComponentsLift_apply_coe]
        exact if_neg fun hza => disjoint_left.1 hdab hza (hcb' ▸ ⟨0, hzx.symm⟩)
  have hab : Canon.IsBoundingPair S.orientation.toOther P 1 ea' eb' :=
    ⟨hea', heb', heap', hebp', hdisj', hPa', hPb', hna, hnb,
      hhom.resolve_right hne, R, htype, hbd, hRa, hRb⟩
  refine ⟨ea', eb', hab, ?_, ?_, fa * fb⁻¹, fun x => ?_, ?_⟩
  · exact disjoint_left.2 fun x hx hxB => (hraU (hra' ▸ hx)).2 hxB
  · exact disjoint_left.2 fun x hx hxB => (hrbV (hrb' ▸ hx)).2 hxB
  · change (fa : S.carrier ≃ₜ S.carrier) ((fb : S.carrier ≃ₜ S.carrier).symm x) =
      Canon.Band.twist ea' 1 (Canon.Band.twist eb' (-1) x)
    have hx : (fb : S.carrier ≃ₜ S.carrier).symm x = Canon.Band.twist eb' (-1) x := by
      rw [Homeomorph.symm_apply_eq, hfb, ← htb, ← Canon.Band.twist_add heb', add_neg_cancel,
        Canon.Band.twist_zero heb']
    rw [hfa, hta, hx]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hφa, hφb]

end Surface
