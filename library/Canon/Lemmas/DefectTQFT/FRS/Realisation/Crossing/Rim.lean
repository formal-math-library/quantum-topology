/-
Two drawn networks at the rim of a common disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.CutSide
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Off
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Germ
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Crossings of a rim

Two networks drawn with a common disc along nets which agree near its rim have there the same
points, colours and directions: ribbons leave the discs of vertices and enter those of edges, and
the module ribbons run positively along the boundary.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_sameAt_rim`: the networks agree at the rim.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- Along positive pairs with one first vector the second vectors are no negative multiples. -/
theorem IsPositivePair.not_of_smul_neg {p : X.carrier} {n v v' : TangentSpace (𝓡∂ 2) p} {x : ℝ}
    (hx : x < 0) (hv : v = x • v') (h : IsPositivePair X.orientation p n v)
    (h' : IsPositivePair X.orientation p n v') : False := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation p
  rw [hσ] at h h'
  rw [hv] at h
  have hlin : area (tangentCoord n) (tangentCoord (x • v')) =
      x * area (tangentCoord n) (tangentCoord v') := by
    have : tangentCoord (x • v') = x • tangentCoord v' := rfl
    rw [this]
    simp only [area, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hlin] at h
  nlinarith

variable {D : Double X} {P : Model D}

namespace IsDrawnAlong

variable {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
  (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E) {x : X.carrier}
  (hx : x ∈ (disc q).rim)
include hK hq hx

theorem push_mem_reach_rest : P.push x ∈ P.reach P.zonesᶜ :=
  P.push_mem_reach_iff.2 (hK.notMem_zones hq hx)

/-- A point of the rim is no mark. -/
theorem notMem_markSet : x ∉ markSet X :=
  hK.notMem_markSet_of_off (hK.notMem_openPart_of_rim hq hx)

/-- A ribbon through a rim point passes it at an inner time. -/
theorem mem_Ioo_of_strand {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (K.strand r s).1 = P.push x) : s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨c₁, hc₁, hc⟩ := hK.exists_depth hq
  obtain ⟨c, hcl, hcu⟩ := exists_between hc₁.1
  have hend : ∀ e, (K.strand r (RibbonGraphB.level e)).1 ≠ P.push x := fun e h => by
    rcases hK.end_cases hq (hc c hcl.le hcu) (r, e) with h' | h' <;> rw [h] at h'
    · exact (mem_ball.1 (P.push_mem_openReach_iff.1 h').2).ne (mem_sphere.1 hx.2)
    · exact h' (P.push_mem_reach_iff.2 ((disc q).rim_subset_carrier hx))
  refine ⟨lt_of_le_of_ne hs.1 fun e => hend false ?_, lt_of_le_of_ne hs.2 fun e => hend true ?_⟩
  · rw [show RibbonGraphB.level false = 0 from rfl, e]; exact he
  · rw [show RibbonGraphB.level true = 1 from rfl, ← e]; exact he

/-- **Near a rim point on a ribbon the network is that ribbon.** -/
theorem eventually_mem_strand {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (K.strand r s).1 = P.push x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 (P.push x), (∀ c, y ∉ K.plaque c '' RibbonGraphB.unitSquare) ∧
      ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = y → ρ = r ∧ v ∈ Ioo (s - η) (s + η) := by
  have h1 : ∀ c, ∀ᶠ y in 𝓝 (P.push x), y ∉ K.plaque c '' RibbonGraphB.unitSquare := fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (K.plaque_contMDiffOn c).continuousOn).isClosed.isOpen_compl.mem_nhds
        (hK.push_notMem_plaque_of_off (hK.notMem_openPart_of_rim hq hx) c)
  exact (eventually_all.2 h1).and
    (hK.eventually_eq_strand (hK.notMem_openPart_of_rim hq hx) hs he hη)

/-- The ribbon through a rim point leaves the closed disc as near to it as wished. -/
theorem exists_notMem_reach {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (K.strand r s).1 = P.push x) {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ Ioo (s - η) (s + η) ∩ Icc 0 1, (K.strand r v).1 ∉ P.reach (disc q).carrier := by
  have hxG : x ∈ G :=
    ((hK.trace_near q hq x hx).self_of_nhds).1 (Or.inr (mem_iUnion.2 ⟨r, s, hs, he⟩))
  have hev : ∀ᶠ z in 𝓝 x, (P.push z ∈ K.trace ↔ z ∈ G) ∧
      (∀ c, P.push z ∉ K.plaque c '' RibbonGraphB.unitSquare) ∧
      ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = P.push z →
        ρ = r ∧ v ∈ Ioo (s - η) (s + η) :=
    (hK.trace_near q hq x hx).and
      (P.continuous_push.continuousAt.preimage_mem_nhds (hK.eventually_mem_strand hq hx hs he hη))
  obtain ⟨z, ⟨hzG, hzc⟩, hiff, hnc, hstr⟩ :=
    (((hK.cuts q hq).frequently_notMem_carrier ⟨hxG, hx⟩).and_eventually hev).exists
  rcases hiff.2 hzG with h | h
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact absurd hc (hnc c)
  · obtain ⟨ρ, v, hv, e⟩ := mem_iUnion.1 h
    obtain ⟨rfl, hv'⟩ := hstr ρ v hv e
    exact ⟨v, ⟨hv', hv⟩, fun h' => hzc (P.push_mem_reach_iff.1 (e ▸ h'))⟩

end IsDrawnAlong

variable {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- **Two drawn networks agree at the rim of a common disc**: in position, framing, direction and
colour. -/
theorem IsDrawnAlong.exists_sameAt_rim (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {q : X.carrier}
    (hside : (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E')) (hd : disc' q = disc q) {x : X.carrier}
    (hx : x ∈ (disc q).rim) (hGG' : ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') :
    ∃ U ∈ 𝓝 (P.push x), ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand r v).1 ∈ U →
      ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1,
        SameAt (K.strand r) (K.framing r) v (K'.strand ρ) (K'.framing ρ) w ∧
          K'.colouring.ribbon ρ = K.colouring.ribbon r := by
  have hq : q ∈ V ∪ E := hside.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have hq' : q ∈ V' ∪ E' := hside.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  have hx' : x ∈ (disc' q).rim := hd ▸ hx
  by_cases hthru : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 = P.push x
  swap
  · push Not at hthru
    refine ⟨(⋃ r, (fun v => (K.strand r v).1) '' Icc 0 1)ᶜ,
      (isClosed_iUnion_of_finite fun r => (isCompact_Icc.image_of_continuousOn
        (continuous_fst.comp_continuousOn
          (K.strand_contMDiffOn r).continuousOn)).isClosed).isOpen_compl.mem_nhds ?_, ?_⟩
    · intro h
      obtain ⟨r, v, hv, e⟩ := mem_iUnion.1 h
      exact hthru r v hv e
    · exact fun r v hv h => absurd (mem_iUnion.2 ⟨r, mem_image_of_mem _ hv⟩) h
  obtain ⟨r, s, hs, he⟩ := hthru
  have hsI := hK.mem_Ioo_of_strand hq hx hs he
  -- the points of the first are points of the second
  have hsub : ∀ᶠ y in 𝓝 (P.push x), ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = y →
      ∃ ρ' : Fin K'.graph.ribbons, ∃ w ∈ Icc (0 : ℝ) 1, K.strand ρ v = K'.strand ρ' w := by
    have hnear := (hK'.trace_near q hq' x hx').and hGG'
    obtain ⟨T, hT, hTo⟩ := eventually_nhds_iff.1 hnear
    obtain ⟨T', hT', rfl⟩ := P.isClosedEmbedding_push.isInducing.isOpen_iff.1 hTo.1
    have hc : ∀ c, ∀ᶠ y in 𝓝 (P.push x), y ∉ K'.plaque c '' RibbonGraphB.unitSquare := fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (K'.plaque_contMDiffOn c).continuousOn).isClosed.isOpen_compl.mem_nhds
          (hK'.push_notMem_plaque_of_off (hK'.notMem_openPart_of_rim hq' hx') c)
    filter_upwards [hT'.mem_nhds hTo.2, eventually_all.2 hc,
      hK.eventually_strand_subset (hK.notMem_openPart_of_rim hq hx),
      hK.eventually_mem_reach_of_off (hK.notMem_openPart_of_rim hq hx)]
      with y hyT hyc hyG hyr ρ v hv e
    obtain ⟨z, rfl, hzG⟩ := hyG ρ v hv e
    rcases (hT z hyT).1.2 ((hT z hyT).2.1 hzG) with h | h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact absurd hc (hyc c)
    · obtain ⟨ρ', w, hw, e'⟩ := mem_iUnion.1 h
      replace e' : (K'.strand ρ' w).1 = P.push z := e'
      exact ⟨ρ', w, hw, Prod.ext (e.trans e'.symm)
        ((hK.planar.slice ρ v hv (by rw [e]; exact hyr)).trans
          (hK'.planar.slice ρ' w hw (by rw [e']; exact hyr)).symm)⟩
  obtain ⟨r', u, hu, hp⟩ := hsub.self_of_nhds r s hs he
  have he' : (K'.strand r' u).1 = P.push x := (congrArg Prod.fst hp).symm.trans he
  have hcont : ContinuousAt (fun v => (K.strand r v).1) s :=
    (continuous_fst.comp_continuousOn (K.strand_contMDiffOn r).continuousOn).continuousAt
      (Icc_mem_nhds hsI.1 hsI.2)
  have hcover : ∀ᶠ v in 𝓝 s, ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1, K.strand r v = K'.strand ρ w := by
    filter_upwards [hcont.preimage_mem_nhds (he.symm ▸ hsub), Icc_mem_nhds hsI.1 hsI.2]
      with v hv hvI using hv r v hvI rfl
  obtain ⟨η, ψ, hη, hI, hψs, hψc, hψ, hdir⟩ :=
    Network.exists_germ hsI (hK'.mem_Ioo_of_strand hq' hx' hu he') hp hcover
  have hsη : s ∈ Ioo (s - η) (s + η) := ⟨by linarith, by linarith⟩
  have hrr := hK.push_mem_reach_rest hq hx
  -- colours and directions
  have hcases : K'.colouring.ribbon r' = K.colouring.ribbon r ∧
      StrictMonoOn ψ (Icc (s - η) (s + η)) := by
    rcases eq_or_lt_of_le (P.one_le_depth_push x) with h1 | h1
    · have hb := P.depth_push_eq_one_iff.1 h1.symm
      have hnr : x ∉ range X.bdryPt := fun h => hK.notMem_markSet hq hx (Or.inr h)
      have hpr := (P.push_boundary x hb).2
      obtain ⟨hm, hcol⟩ := hK.planar.line r s hs (by rw [he]; exact hrr) (by rw [he]; exact h1.symm)
      obtain ⟨hm', hcol'⟩ := hK'.planar.line r' u hu (by rw [he']; exact hrr)
        (by rw [he']; exact h1.symm)
      refine ⟨(hcol' ⟨x, hb, hnr⟩ (by rw [he']; exact hpr)).trans
        (hcol ⟨x, hb, hnr⟩ (by rw [he]; exact hpr)).symm, hdir.resolve_right fun ha => ?_⟩
      obtain ⟨a, ha0, hav⟩ := Network.exists_velocity_eq_neg_smul hI hψc ha hsη hψ
      rw [hψs] at hav
      obtain ⟨n, hn⟩ := P.exists_mfderiv_depth_neg (x := (K.strand r s).1)
        (by rw [he]; exact h1.symm.le)
      have hfst : (K'.strand r' u).1 = (K.strand r s).1 := congrArg Prod.fst hp.symm
      have h' := hK'.module_forward r' hm' u hu
      rw [hfst] at h'
      exact IsPositivePair.not_of_smul_neg ha0 (congrArg Prod.fst hav)
        (hK.module_forward r hm s hs n hn) (h' n hn)
    · refine ⟨(hK'.planar.inner r' u hu (by rw [he']; exact hrr) (by rw [he']; exact h1)).trans
        (hK.planar.inner r s hs (by rw [he]; exact hrr) (by rw [he]; exact h1)).symm,
        hdir.resolve_right fun ha => ?_⟩
      obtain ⟨v, ⟨hv, hvI⟩, hout⟩ := hK.exists_notMem_reach hq hx hs he hη
      have hv' := Ioo_subset_Icc_self hv
      have hsame : (K'.strand r' (ψ v)).1 = (K.strand r v).1 :=
        congrArg Prod.fst (hψ v hv').2.symm
      have hA : K.colouring.ribbon r = A :=
        hK.planar.inner r s hs (by rw [he]; exact hrr) (by rw [he]; exact h1)
      have hA' : K'.colouring.ribbon r' = A :=
        hK'.planar.inner r' u hu (by rw [he']; exact hrr) (by rw [he']; exact h1)
      have hmem : x ∈ (disc q).carrier \ P.zones :=
        ⟨(disc q).rim_subset_carrier hx, hK.notMem_zones hq hx⟩
      rcases hside with ⟨hqV, hqV'⟩ | ⟨hqE, hqE'⟩
      · rcases le_or_gt v s with h | h
        · exact hout (hK.starts q hqV r s hs hA (he ▸ mem_image_of_mem _ hmem)
            (by rw [he]; exact h1) v hvI h)
        · have := hK'.starts q hqV' r' u hu hA' (by rw [he', hd]; exact mem_image_of_mem _ hmem)
            (by rw [he']; exact h1) (ψ v) (Ioo_subset_Icc_self (hψ v hv').1)
            (hψs ▸ (ha (Ioo_subset_Icc_self hsη) hv' h).le)
          rw [hsame, hd] at this
          exact hout this
      · rcases le_or_gt s v with h | h
        · exact hout (Or.inl (hK.ends q hqE r s hs (he ▸ mem_image_of_mem _ hmem.1) v hvI h))
        · have := hK'.ends q hqE' r' u hu (by rw [he', hd]; exact mem_image_of_mem _ hmem.1)
            (ψ v) (Ioo_subset_Icc_self (hψ v hv').1)
            (hψs ▸ (ha hv' (Ioo_subset_Icc_self hsη) h).le)
          rw [hsame, hd] at this
          exact hout (Or.inl this)
  obtain ⟨hcol, hmono⟩ := hcases
  refine ⟨_, (hK.eventually_mem_strand hq hx hs he hη).and
    ((hK.eventually_mem_reach_of_off (hK.notMem_openPart_of_rim hq hx))), fun ρ v hv hy => ?_⟩
  obtain ⟨⟨-, hstr⟩, hyr⟩ := hy
  obtain ⟨rfl, hv'⟩ := hstr ρ v hv rfl
  obtain ⟨hw, hpos⟩ := hψ v (Ioo_subset_Icc_self hv')
  refine ⟨r', ψ v, Ioo_subset_Icc_self hw, ⟨hpos, ?_, ?_⟩, hcol⟩
  · rw [hK.planar.framing ρ v hv hyr, hK'.planar.framing r' (ψ v) (Ioo_subset_Icc_self hw)
      (by rw [← hpos]; exact hyr)]
  · exact Network.exists_velocity_eq_smul hI hψc hmono hv' hψ

end DefectTQFT.FRS

end
