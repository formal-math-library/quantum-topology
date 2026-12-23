/-
The auxiliary quadruple of the surgery triangle is admissible.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLabels
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.SURG.TriangleShortPaths

/-!
# Admissibility of the auxiliary quadruple

All four families are inner, so a multi-periodic domain vanishes outside.  In a band two opposite
fibres meet the four graphs in opposite orders, which kills their coefficients when the domain is
nowhere negative there.  On the torus an octagon of the squeezed coordinates meets each of the
four lines in one segment, so the domain is there a combination of four half planes: two points
next to the outside and the period in the first coordinate leave two coefficients, whose negatives
are values next to the origin as well; they are also minus and plus the entries of the label.  So
these vanish too when the signs or the label are given, and with them the domain.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.aux_eq_zero_of_nonneg_off`: the vanishing.
* `FloerAnalysis.Surgery.TriangleFrame.auxQuadruple_isAdmissible`: admissibility.
-/

open Set Filter Topology Function Manifold Manifold3 FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

variable [RiemannSurface S] [Nonempty S] [CompactSpace S]
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)

/-- **Domains of the auxiliary quadruple without negative values off a small set vanish**: in each
band the set misses two opposite fibres where the graphs are apart, and it misses a square about
the origin of the torus unless the label of the domain is zero. -/
theorem aux_eq_zero_of_nonneg_off (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {O : Set S}
    (hOc : IsClosed O)
    (hOband : ∀ i, ∃ θ, Injective (fun c => auxGraphs ε c θ) ∧
      ∀ y, |y| < 1 → F.band i (θ, y) ∉ O ∧ F.band i (θ + π, y) ∉ O)
    {φ : S → ℤ} (hφ : (F.auxQuadruple hε hε' hε8 hr hS hc).IsMultiPeriodicDomain φ)
    (hOtorus : F.label ε φ = 0 ∨
      ∀ x : ℝ × ℝ, |x.1| < 1 / 10 → |x.2| < 1 / 10 → F.squeezedTorus ε x ∉ O)
    (hpos : ∀ x ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), x ∉ O → 0 ≤ φ x) :
    ∀ x ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), φ x = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : ConnectedSpace S := hS.connectedSpace
  set M := F.auxQuadruple hε hε' hε8 hr hS hc with hM
  have hrpos := F.radius_pos
  have hrl := F.radius_lt
  -- the cuts and the lift
  have hfam : ∀ a, ∃ B : CutFamily S (Fin (t + 1)), ∀ c,
      B.curve c = range (F.auxFamilies hε hε' a c) := fun a =>
    exists_cutFamily_of_circles (c := F.auxFamilies hε hε' a) (M.curve_isSmoothEmbedding a)
      (M.curve_disjoint a)
  choose C' hcurve using hfam
  have hu : ∀ a, (C' a).union = circleSet (F.auxFamilies hε hε' a) := fun a =>
    iUnion_congr (hcurve a)
  set D := ⋃ a, circleSet (F.auxFamilies hε hε' a) with hD
  have hall : (⋃ a, (C' a).union) = D := iUnion_congr hu
  have hother : ∀ a, otherCuts C' a = ⋃ b ∈ {b | b ≠ a}, circleSet (F.auxFamilies hε hε' b) :=
    fun a => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := by
    intro a a' hne x hx
    rw [hu, hu] at hx
    refine ⟨?_, fun b hb hb' hxb => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart a ⟨hx.1, mem_iUnion₂.2 ⟨a', hne.symm, hx.2⟩⟩
    · rw [hu] at hxb
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxb
      exact (M.no_triple_point a a' b hne hb'.symm hb.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, L, hL⟩ := exists_multiLift hX (b := range M.w) (φ := φ) fun a => by
    rw [hu, hother]
    exact hφ a
  -- constant on the regions
  have hsplit : univ \ (circleSet (F.auxFamilies hε hε' 0) ∪
      ⋃ b ∈ {b | b ≠ (0 : Fin 4)}, circleSet (F.auxFamilies hε hε' b)) = Dᶜ := by
    rw [← hu, ← hother, union_otherCuts (F := C') (0 : Fin 4), hall, compl_eq_univ_sdiff]
  have hconst : ∀ T : Set S, IsPreconnected T → T ⊆ Dᶜ → ∀ x ∈ T, ∀ y ∈ T, φ x = φ y := by
    intro T hT hTD x hx y hy
    refine ((hφ 0).1 x ?_ y ?_).symm
    · exact (hsplit ▸ hTD hx : x ∈ univ \ (circleSet (F.auxFamilies hε hε' 0) ∪ _))
    · exact hT.subset_connectedComponentIn hx (hTD.trans hsplit.ge) hy
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun a =>
    isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((M.curve_isSmoothEmbedding a c).contMDiff.continuous)).isClosed
  have hlocal : ∀ p ∉ D, ∀ᶠ x in 𝓝 p, φ x = φ p := fun p hp => by
    filter_upwards [hDc.isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hp)] with x hx
    exact hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      x hx p (mem_connectedComponentIn hp)
  have hDinner : D ⊆ F.inner :=
    iUnion_subset (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr)
  have hwz : φ F.base = 0 := (hφ 0).2.1 _ ⟨(0 : Fin 1), rfl⟩
  have hout : ∀ x ∉ F.inner, φ x = 0 := fun x hx =>
    (hconst _ F.outside_isPreconnected (compl_subset_compl.2 hDinner) x hx F.base
      F.base_outside).trans hwz
  -- the bands
  have hbands : IsBandSystem F.band := isBandSystem F.isBand F.band_disjoint
  have hb : ∀ c θ, |auxGraphs ε c θ| < 1 / 2 := abs_auxGraphs_lt hε (by linarith)
  have hbandN : ∀ (i : Fin t) a, N a i.castSucc = 0 := by
    intro i
    have hz : ∀ e : ℝ, |e| = 1 / 2 →
        ∀ᶠ x in 𝓝 (F.band i (0, e)), x ∉ ⋃ a, (C' a).union → φ x = 0 := fun e he => by
      have hn := F.band_notMem_inner i (p := (0, e)) he
      filter_upwards [hlocal _ fun hm => hn (hDinner hm)] with x hx _
      rw [hx, hout _ hn]
    obtain ⟨θ₀, hinj, hfib⟩ := hOband i
    refine HS.coeff_eq_zero_of_band hbands hL (l := i) (s := fun c : Fin 4 => (c, i.castSucc))
      (fun c c' e => congrArg Prod.fst e) (f := auxGraphs ε)
      (fun c => by fin_cases c <;> simp [auxGraphs] <;> fun_prop) (periodic_auxGraphs ε)
      (fun c θ => ⟨by linarith [(abs_lt.1 (hb c θ)).1], by linarith [(abs_lt.1 (hb c θ)).2]⟩)
      (fun c => (hcurve _ _).trans (F.range_auxFamilies_castSucc hε hε' c i)) (fun a c hac => ?_)
      (lo := (0, -(1 / 2))) (hi := (0, 1 / 2)) ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩
      (fun c => by linarith [(abs_lt.1 (hb c 0)).1]) (fun c => by linarith [(abs_lt.1 (hb c 0)).2])
      (hz _ (by norm_num)) (hz _ (by norm_num)) (θ₀ := θ₀) (θ₁ := θ₀ + π) hinj
      (fun c c' e => by rw [auxGraphs_add_pi, auxGraphs_add_pi]; linarith) (fun θ hθ y hy _ => ?_)
    · refine Or.inr (disjoint_left.2 ?_)
      rw [hcurve]
      rintro _ hm ⟨p, ⟨-, hp⟩, rfl⟩
      have hp1 : |p.2| < 1 := abs_lt.2 hp
      induction c using Fin.lastCases with
      | last =>
        obtain ⟨v, hv, he⟩ := F.range_auxFamilies_last_subset hε hε' hr a hm
        exact F.band_ne_torus i p hp1 v hv he.symm
      | cast j =>
        rw [F.range_auxFamilies_castSucc] at hm
        obtain ⟨θ, hθ⟩ := hm
        obtain rfl := F.band_disjoint j i _ p (by linarith [hb a θ]) hp1 hθ
        exact hac ⟨a, rfl⟩
    · have hnO : F.band i (θ, y) ∉ O := by
        rcases hθ with rfl | rfl
        exacts [(hfib y (abs_lt.2 hy)).1, (hfib y (abs_lt.2 hy)).2]
      filter_upwards [hOc.isOpen_compl.mem_nhds hnO] with x hxO hx
      exact hpos x (hall ▸ hx) hxO
  -- the octagon
  have hcont : ∀ x ∈ octagon, ContinuousAt (F.squeezedTorus ε) x := fun x hx =>
    (F.squeezedTorus_pos hε hε'
      (F.squeezePair_mem_cross_of_octagon hε hr hx)).1.contMDiffAt.continuousAt
  have hopen : ∀ U, IsOpen U → U ⊆ octagon → IsOpen (F.squeezedTorus ε '' U) := fun U hU hUA =>
    isOpen_image_of_isLocalDiffeomorphAt hU fun x hx =>
      (F.squeezedTorus_pos hε hε' (F.squeezePair_mem_cross_of_octagon hε hr (hUA hx))).1
  have hline : ∀ c, ∀ x ∈ octagon, F.squeezedTorus ε x ∈ (C' c).curve (Fin.last t) ↔
      auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c := fun c x hx => by
    rw [hcurve]
    exact (F.squeezedTorus_mem_last_iff hε hε' (by linarith) hr hx c).1
  have hinj' := F.injOn_octagon hε hε' hr
  have hpre : ∀ c, IsPreconnected
      ((C' c).curve (Fin.last t) ∩ F.squeezedTorus ε '' octagon) := by
    intro c
    have he : (C' c).curve (Fin.last t) ∩ F.squeezedTorus ε '' octagon = F.squeezedTorus ε ''
        (octagon ∩ {x | auxAlong c * x.1 + auxAcross c * x.2 = auxOffset c}) := by
      ext p
      constructor
      · rintro ⟨hp, x, hx, rfl⟩
        exact ⟨x, ⟨hx, (hline c x hx).1 hp⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨(hline c x hx).2 hx', x, hx, rfl⟩
    rw [he]
    refine (convex_octagon.inter (convex_hyperplane ?_ _)).isPreconnected.image _ fun x hx =>
      (hcont x hx.1).continuousWithinAt
    exact ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun k x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  obtain ⟨n, e, hn, hval⟩ := exists_sum_indicator_spec hL
    (hopen octagon isOpen_octagon subset_rfl)
    (convex_octagon.isPreconnected.image _ fun x hx => (hcont x hx).continuousWithinAt)
    (s := fun c : Fin 4 => (c, Fin.last t)) (fun c c' h => congrArg Prod.fst h)
    (g := fun c => (F.squeezedTorus ε ''
      {x ∈ octagon | auxAlong c * x.1 + auxAcross c * x.2 < auxOffset c}).indicator 1)
    (fun c => isSideIndicator_halfPlane isOpen_octagon hinj' hopen hcont
      (e := (auxAlong c, if c = 3 then 1 else 0))
      (by fin_cases c <;> simp [auxAlong, auxAcross]) (hline c))
    hpre fun a i hai => by
      induction i using Fin.lastCases with
      | last => exact absurd ⟨a, rfl⟩ hai
      | cast j => exact Or.inl (hbandN j a)
  have hoff : ∀ x ∈ octagon, (∀ c, auxAlong c * x.1 + auxAcross c * x.2 ≠ auxOffset c) →
      F.squeezedTorus ε x ∉ D := fun x hx hne hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact hne a ((F.squeezedTorus_mem_last_iff hε hε' (by linarith) hr hx a).2.1 ha)
  have hv : ∀ u v : ℝ, ((u, v) : ℝ × ℝ) ∈ octagon →
      (u - v ≠ 7 / 20 ∧ u ≠ 0 ∧ u + v ≠ 3 / 10 ∧ v ≠ 0) →
      F.squeezedTorus ε (u, v) ∉ D ∧ φ (F.squeezedTorus ε (u, v)) =
        e + (n 0 * (if u - v < 7 / 20 then 1 else 0) + n 1 * (if u < 0 then 1 else 0) +
          n 2 * (if u + v < 3 / 10 then 1 else 0) + n 3 * (if v < 0 then 1 else 0)) := by
    intro u v hx ⟨h0, h1, h2, h3⟩
    have hne : ∀ c, auxAlong c * (u, v).1 + auxAcross c * (u, v).2 ≠ auxOffset c := fun c => by
      fin_cases c <;> simp [auxAlong, auxAcross, auxOffset, ← sub_eq_add_neg, h0, h1, h2, h3]
    refine ⟨hoff _ hx hne, ?_⟩
    rw [hval _ (mem_image_of_mem _ hx) (fun c h => hne c ((hline c _ hx).1 h))
      (φ (F.squeezedTorus ε (u, v)) = ·)
      (by filter_upwards [hlocal _ (hoff _ hx hne)] with y hy _ using hy.symm)]
    have hind : ∀ c, (F.squeezedTorus ε ''
        {x ∈ octagon | auxAlong c * x.1 + auxAcross c * x.2 < auxOffset c}).indicator
          (1 : S → ℤ) (F.squeezedTorus ε (u, v)) =
        if auxAlong c * u + auxAcross c * v < auxOffset c then 1 else 0 := fun c => by
      split_ifs with hlt
      · exact indicator_of_mem (mem_image_of_mem _ (show ((u, v) : ℝ × ℝ) ∈
          {x ∈ octagon | auxAlong c * x.1 + auxAcross c * x.2 < auxOffset c} from ⟨hx, hlt⟩)) _
      · refine indicator_of_notMem ?_ _
        rintro ⟨y, ⟨hy, hy'⟩, he⟩
        exact hlt (by rwa [hinj' hy hx he] at hy')
    simp only [hind]
    simp [Fin.sum_univ_four, auxAlong, auxAcross, auxOffset, ← sub_eq_add_neg]
  -- two points next to the outside and the period
  obtain ⟨hzero, q3⟩ := F.auxHexagon_eq_zero hε hε' hε8 hr hconst hout
  have q1 := hzero (13 / 40) (1 / 100) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  rw [(hv _ _ (by norm_num [octagon]) (by norm_num)).2] at q1
  have q2 := hzero (1 / 100) (3 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  rw [show ((1 / 100 : ℝ), (3 / 5 : ℝ)) = ((1 / 100 : ℝ) + ((0 : ℤ) : ℝ),
    (-(2 / 5) : ℝ) + ((1 : ℤ) : ℝ)) by norm_num,
    F.squeezedTorus_periodic (ε := ε) ((1 / 100 : ℝ), (-(2 / 5) : ℝ)),
    (hv _ _ (by norm_num [octagon]) (by norm_num)).2] at q2
  rw [(hv _ _ (by norm_num [octagon]) (by norm_num)).2,
    (hv _ _ (by norm_num [octagon]) (by norm_num)).2] at q3
  -- the label is read off the two coefficients
  have hlabel : F.label ε φ = 0 → n 0 = 0 ∧ n 2 = 0 := fun hl => by
    obtain ⟨h₁, h₂⟩ := F.label_fst_snd (ε := ε) φ
    rw [hl] at h₁ h₂
    simp only [Prod.fst_zero, Prod.snd_zero, labelPoint, labelCoord_values] at h₁ h₂
    rw [(hv _ _ (by norm_num [octagon]) (by norm_num)).2,
      (hv _ _ (by norm_num [octagon]) (by norm_num)).2] at h₁ h₂
    norm_num at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  -- the signs next to the origin
  have hsign : ∀ u v : ℝ, |u| = 1 / 100 → |v| = 1 / 100 →
      (∀ x : ℝ × ℝ, |x.1| < 1 / 10 → |x.2| < 1 / 10 → F.squeezedTorus ε x ∉ O) →
      0 ≤ e + (n 0 * (if u - v < 7 / 20 then 1 else 0) + n 1 * (if u < 0 then 1 else 0) +
        n 2 * (if u + v < 3 / 10 then 1 else 0) + n 3 * (if v < 0 then 1 else 0)) := by
    intro u v hu hv' hsq
    obtain ⟨u0, u1⟩ := abs_le.1 hu.le
    obtain ⟨v0, v1⟩ := abs_le.1 hv'.le
    have hne : ∀ {a : ℝ}, |a| = 1 / 100 → a ≠ 0 := fun {a} ha h => by
      rw [h, abs_zero] at ha; norm_num at ha
    have hA' : ((u, v) : ℝ × ℝ) ∈ octagon :=
      ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
    obtain ⟨hD', heq⟩ := hv u v hA' ⟨by linarith, hne hu, by linarith, hne hv'⟩
    rw [← heq]
    exact hpos _ hD' (hsq _ (by simp only; linarith) (by simp only; linarith))
  norm_num at q1 q2 q3
  have hn02 : n 0 = 0 ∧ n 2 = 0 := hOtorus.elim hlabel fun hsq => by
    have p1 := hsign (1 / 100) (1 / 100) (by norm_num) (by norm_num) hsq
    have p2 := hsign (-(1 / 100)) (-(1 / 100)) (by norm_num) (by norm_num) hsq
    have p3 := hsign (-(1 / 100)) (1 / 100) (by norm_num) (by norm_num) hsq
    have p4 := hsign (1 / 100) (-(1 / 100)) (by norm_num) (by norm_num) hsq
    norm_num at p1 p2 p3 p4
    constructor <;> linarith
  have hn0 : ∀ c, n c = 0 := by
    intro c
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hn02.1, hn02.2]
  -- no jump at all
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_lift hL (C := ∅) fun a i hN => by
    induction i using Fin.lastCases with
    | last => exact absurd ((hn a).1 (hn0 a)) hN
    | cast j => exact absurd (hbandN j a) hN
  rw [compl_empty, continuousOn_univ] at hg
  intro x hx
  rw [← hge x (hall ▸ hx), PreconnectedSpace.constant inferInstance hg (x := x) (y := F.base),
    hge _ (hall ▸ fun hm => F.base_outside (hDinner hm)), hwz]

/-- **The auxiliary quadruple is admissible.** -/
theorem auxQuadruple_isAdmissible (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) :
    (F.auxQuadruple hε hε' hε8 hr hS hc).IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  have key : ∀ ψ : S → ℤ, (F.auxQuadruple hε hε' hε8 hr hS hc).IsMultiPeriodicDomain ψ →
      (∀ x ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), 0 ≤ ψ x) → ψ p = 0 := fun ψ hψ h =>
    F.aux_eq_zero_of_nonneg_off hS hε hε' hε8 hr hc isClosed_empty
      (fun _ => ⟨2 * π / 3, auxGraphs_injective hε,
        fun _ _ => ⟨notMem_empty _, notMem_empty _⟩⟩)
      hψ (Or.inr fun _ _ _ => notMem_empty _) (fun x hx _ => h x hx) p hp
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (key _ hφ.neg fun x hx => neg_nonneg.2 (hneg x hx)))
  · by_contra hneg
    push Not at hneg
    exact hne (key φ hφ hneg)

end TriangleFrame

end FloerAnalysis.Surgery

end
