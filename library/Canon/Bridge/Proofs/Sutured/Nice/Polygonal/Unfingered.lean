/-
A finger across the core of a band does not separate.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerModel
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SegmentChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides

/-!
# A finger across the core of a band does not separate

In a chart onto the plane a part of a surface is the plane less the lines `y = 0` and `y = 1`, the
second one being the core of a band whose two sides are in that part.  Taking the finger out of a
component leaves it connected: above the core the finger does not separate the half plane, and
below it the two half strips are joined along the band, round the rest of the core.

## Main results

* `Sutured.Nice.isPreconnected_diff_finger`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)
open scoped Manifold ContDiff

namespace Sutured.Nice

/-- A set of the plane given by conditions on the two coordinates is connected if they are. -/
theorem isPreconnected_coord_prod {A B : Set ℝ} (hA : IsPreconnected A) (hB : IsPreconnected B) :
    IsPreconnected {v : E2 | v 0 ∈ A ∧ v 1 ∈ B} := by
  have h : {v : E2 | v 0 ∈ A ∧ v 1 ∈ B} = (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (A ×ˢ B) := by
    ext v
    refine ⟨fun hv => ⟨(v 0, v 1), hv, by ext l; fin_cases l <;> rfl⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    simpa using hp
  rw [h]
  exact (hA.prod hB).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2] : E2)).continuousOn

/-- The points of the plane above a graph are connected. -/
theorem isPreconnected_above {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected {v : E2 | f (v 0) < v 1} := by
  have h : {v : E2 | f (v 0) < v 1} =
      (fun p : ℝ × ℝ => (!₂[p.1, f p.1 + p.2] : E2)) '' (univ ×ˢ Ioi 0) := by
    ext v
    refine ⟨fun hv => ⟨(v 0, v 1 - f (v 0)),
      ⟨trivial, mem_Ioi.2 (sub_pos.2 (hv : f (v 0) < v 1))⟩, ?_⟩, ?_⟩
    · ext l; fin_cases l <;> simp
    · rintro ⟨p, ⟨-, hp : 0 < p.2⟩, rfl⟩
      simpa using hp
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_Ioi).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ => (!₂[p.1, f p.1 + p.2] : E2)).continuousOn

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A connected piece of a periodic simple curve leaves the rest connected: two times off it have
an interval between them, up to the period, off it. -/
theorem exists_arc_off {g : ℝ → S} (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t)
    (hinj : ∀ x y, g x = g y → ∃ n : ℤ, x + n = y) {G : Set S} (hG : IsPreconnected G)
    (hGc : IsClosed G) (hGr : G ⊆ range g) {p q : ℝ} (hp : g p ∉ G) (hq : g q ∉ G) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ t ∈ Icc a b, g t ∉ G) ∧
      (g a = g p ∧ g b = g q ∨ g a = g q ∧ g b = g p) := by
  have hP : Function.Periodic g 1 := hper
  set T := Icc p (p + 1) ∩ g ⁻¹' G with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (hGc.preimage hg)
  have hend : ∀ t ∈ T, p < t ∧ t < p + 1 := fun t ht => by
    refine ⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩
    · rintro rfl; exact hp ht.2
    · rintro rfl
      have h := ht.2
      rw [mem_preimage, hper] at h
      exact hp h
  have hTi : InjOn g T := fun x hx y hy h => by
    obtain ⟨n, hn⟩ := hinj x y h
    obtain ⟨h1, h2⟩ := hend x hx
    obtain ⟨h3, h4⟩ := hend y hy
    have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at hlo hhi
    obtain rfl : n = 0 := by omega
    simpa using hn
  have hTim : g '' T = G := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ht.2) fun z hz => ?_
    obtain ⟨t, rfl⟩ := hGr hz
    obtain ⟨y, hy, hgy⟩ := hP.exists_mem_Ico one_pos t p
    exact ⟨y, ⟨Ico_subset_Icc_self hy, show g y ∈ G from hgy ▸ hz⟩, hgy.symm⟩
  have hTo : T.OrdConnected := by
    have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
    have hemb : IsClosedEmbedding (T.domRestrict g) :=
      (hg.comp continuous_subtype_val).isClosedEmbedding hTi.injective
    refine IsPreconnected.ordConnected ?_
    rw [isPreconnected_iff_preconnectedSpace]
    have : PreconnectedSpace (range (T.domRestrict g)) := by
      rw [← isPreconnected_iff_preconnectedSpace, range_domRestrict, hTim]
      exact hG
    exact hemb.isEmbedding.toHomeomorph.symm.surjective.denseRange.preconnectedSpace
      hemb.isEmbedding.toHomeomorph.symm.continuous
  obtain ⟨r, hr, hgr⟩ := hP.exists_mem_Ico one_pos q p
  have hrG : g r ∉ G := hgr ▸ hq
  have hrT : r ∉ T := fun h => hrG h.2
  by_cases hlow : ∃ t ∈ T, t < r
  · refine ⟨r, p + 1, hr.2.le, fun t ht htG => ?_, Or.inr ⟨hgr.symm, hper p⟩⟩
    obtain ⟨u, hu, hur⟩ := hlow
    exact hrT (hTo.out hu ⟨⟨hr.1.trans ht.1, ht.2⟩, htG⟩ ⟨hur.le, ht.1⟩)
  · refine ⟨p, r, hr.1, fun t ht htG => ?_, Or.inl ⟨rfl, hgr.symm⟩⟩
    push Not at hlow
    have htT : t ∈ T := ⟨⟨ht.1, ht.2.trans hr.2.le⟩, htG⟩
    exact hrT (le_antisymm (hlow t htT) ht.2 ▸ htT)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A finger across the core of a band leaves connected the part it is taken from. -/
theorem isPreconnected_diff_finger {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e)
    {O : Set S} (hO : IsOpen O) (hband : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ O)
    {χ : OpenPartialHomeomorph S E2} (htgt : χ.target = univ)
    (hcore : ∀ z ∈ χ.source, z ∈ (range fun t => e (t, (0 : ℝ))) ↔ χ z 1 = 1)
    (hO' : ∀ z ∈ χ.source, z ∈ O ↔ χ z 1 ≠ 0 ∧ χ z 1 ≠ 1) (a : S) :
    IsPreconnected (connectedComponentIn O a \ χ.symm ''
      {v | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ max 1 (fingerProfile (v 0))}) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  set C := connectedComponentIn O a
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCo : IsOpen C := hO.connectedComponentIn
  have hCO : C ⊆ O := connectedComponentIn_subset O a
  have hψ : Continuous χ.symm := by
    rw [← continuousOn_univ, ← htgt]
    exact χ.continuousOn_symm
  have hr : ∀ v, χ (χ.symm v) = v := fun v => χ.right_inv (htgt ▸ mem_univ v)
  have hsrc : ∀ v, χ.symm v ∈ χ.source := fun v => χ.map_target (htgt ▸ mem_univ v)
  have hψi : Injective χ.symm := fun v w h => by rw [← hr v, h, hr]
  have hψo : ∀ {A : Set E2}, IsOpen A → IsOpen (χ.symm '' A) := fun hA =>
    χ.isOpen_image_symm_of_subset_target hA (htgt ▸ subset_univ _)
  have hc1 : ∀ l : Fin 2, Continuous fun v : E2 => v l := fun l => by fun_prop
  have hmem : ∀ v, χ.symm v ∈ O ↔ v 1 ≠ 0 ∧ v 1 ≠ 1 := fun v => by rw [hO' _ (hsrc v), hr]
  -- a connected set off the lines is in the component or misses it
  have hpiece : ∀ {A : Set E2}, IsPreconnected A → (∀ v ∈ A, v 1 ≠ 0 ∧ v 1 ≠ 1) →
      (χ.symm '' A ∩ C).Nonempty → χ.symm '' A ⊆ C := by
    rintro A hA hAO ⟨z, hz, hzC⟩
    show _ ⊆ connectedComponentIn O a
    rw [connectedComponentIn_eq hzC]
    refine (hA.image _ hψ.continuousOn).subset_connectedComponentIn hz ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hmem v).2 (hAO v hv)
  set h : ℝ → ℝ := fun x => max 1 (fingerProfile x)
  have hh : Continuous h := continuous_const.max contDiff_fingerProfile.continuous
  have hcpt : ∀ {P : Set E2}, IsClosed P → (∀ v ∈ P, |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ 2) →
      IsClosed (χ.symm '' P) := by
    intro P hP hbd
    refine ((isCompact_of_isClosed_isBounded hP ?_).image hψ).isClosed
    refine (isBounded_closedBall (x := (0 : E2)) (r := 3)).subset fun v hv => ?_
    obtain ⟨h0, h1, h2⟩ := hbd v hv
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [abs_le.1 h0]
  have hh2 : ∀ x, h x ≤ 2 := fun x => max_le (by norm_num) (fingerProfile_le_two x)
  set up : Set E2 := {v | |v 0| ≤ 3 / 2 ∧ 1 ≤ v 1 ∧ v 1 ≤ h (v 0)}
  set low : Set E2 := {v | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1}
  have hK : {v : E2 | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ h (v 0)} = up ∪ low := by
    ext v
    refine ⟨fun ⟨h0, h1, h2⟩ => ?_, ?_⟩
    · rcases le_total (v 1) 1 with hle | hle
      exacts [Or.inr ⟨h0, h1, hle⟩, Or.inl ⟨h0, hle, h2⟩]
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      exacts [⟨h0, zero_le_one.trans h1, h2⟩, ⟨h0, h1, h2.trans (le_max_left _ _)⟩]
  have hupc : IsClosed (χ.symm '' up) := hcpt
    ((isClosed_le (hc1 0).abs continuous_const).inter ((isClosed_le continuous_const (hc1 1)).inter
      (isClosed_le (hc1 1) (hh.comp (hc1 0)))))
    fun v ⟨h0, h1, h2⟩ => ⟨h0, zero_le_one.trans h1, h2.trans (hh2 _)⟩
  have hlowc : IsClosed (χ.symm '' low) := hcpt
    ((isClosed_le (hc1 0).abs continuous_const).inter ((isClosed_le continuous_const (hc1 1)).inter
      (isClosed_le (hc1 1) continuous_const)))
    fun v ⟨h0, h1, h2⟩ => ⟨h0, h1, h2.trans one_le_two⟩
  show IsPreconnected (C \ χ.symm '' {v : E2 | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ h (v 0)})
  rw [hK, image_union, ← Set.sdiff_sdiff]
  -- above the core
  have hC₁ : IsPreconnected (C \ χ.symm '' up) := by
    set N : Set E2 := {v | v 0 ∈ (univ : Set ℝ) ∧ v 1 ∈ Ioi (1 : ℝ)}
    have hNO : ∀ v ∈ N, v 1 ≠ 0 ∧ v 1 ≠ 1 := fun v hv =>
      ⟨(zero_lt_one.trans hv.2).ne', (mem_Ioi.1 hv.2).ne'⟩
    have hKN : χ.symm '' up ∩ C ⊆ χ.symm '' N := by
      rintro _ ⟨⟨v, hv, rfl⟩, hvC⟩
      exact ⟨v, ⟨trivial, hv.2.1.lt_of_ne ((hmem v).1 (hCO hvC)).2.symm⟩, rfl⟩
    by_cases hN : (χ.symm '' N ∩ C).Nonempty
    · have hNC := hpiece (isPreconnected_coord_prod isPreconnected_univ isPreconnected_Ioi) hNO hN
      have hNo : IsOpen N := (isOpen_univ.preimage (hc1 0)).inter (isOpen_Ioi.preimage (hc1 1))
      refine Canon.isPreconnected_diff hC (hψo hNo) hupc hKN ?_
      rw [inter_eq_left.2 hNC, ← image_sdiff hψi]
      refine IsPreconnected.image ?_ _ hψ.continuousOn
      have : N \ up = {v : E2 | h (v 0) < v 1} := by
        ext v
        refine ⟨fun ⟨hv, hvu⟩ => ?_, fun hv => ?_⟩
        · by_contra hle
          have hle' : v 1 ≤ h (v 0) := not_lt.1 hle
          refine hvu ⟨?_, hv.2.le, hle'⟩
          by_contra habs
          have h1 : fingerProfile (v 0) < 1 := fingerProfile_lt_one_iff.2 (by
            nlinarith [sq_abs (v 0), not_le.1 habs])
          rw [show h (v 0) = 1 from max_eq_left h1.le] at hle'
          exact absurd hv.2 (not_lt.2 hle')
        · exact ⟨⟨trivial, mem_Ioi.2 ((le_max_left 1 _).trans_lt (hv : h (v 0) < v 1))⟩,
            fun hu => absurd hv (not_lt.2 hu.2.2)⟩
      rw [this]
      exact isPreconnected_above hh
    · rwa [sdiff_eq_left.2 (disjoint_left.2 fun z hzC hzu => hN ⟨z, hKN ⟨hzu, hzC⟩, hzC⟩)]
  -- below it
  set N : Set E2 := {v | v 0 ∈ (univ : Set ℝ) ∧ v 1 ∈ Ioo (0 : ℝ) 1} with hNdef
  have hNO : ∀ v ∈ N, v 1 ≠ 0 ∧ v 1 ≠ 1 := fun v hv => ⟨hv.2.1.ne', hv.2.2.ne⟩
  have hKN : χ.symm '' low ∩ C ⊆ χ.symm '' N := by
    rintro _ ⟨⟨v, hv, rfl⟩, hvC⟩
    have h1 := (hmem v).1 (hCO hvC)
    exact ⟨v, ⟨trivial, hv.2.1.lt_of_ne h1.1.symm, hv.2.2.lt_of_ne h1.2⟩, rfl⟩
  by_cases hN : (χ.symm '' N ∩ C).Nonempty
  swap
  · rwa [sdiff_eq_left.2 (disjoint_left.2 fun z hz hzl => hN ⟨z, hKN ⟨hzl, hz.1⟩, hz.1⟩)]
  have hNC := hpiece (isPreconnected_coord_prod isPreconnected_univ isPreconnected_Ioo) hNO hN
  -- the rest of the core
  set g : ℝ → S := fun t => e (t, (0 : ℝ))
  have hec : Continuous e := he.contMDiff.continuous
  have hgc : Continuous g := hec.comp (continuous_id.prodMk continuous_const)
  have honline : ∀ x : ℝ, χ.symm !₂[x, 1] ∈ range g := fun x =>
    (hcore _ (hsrc _)).2 (by simp [hr])
  set G : Set S := (fun x : ℝ => χ.symm !₂[x, 1]) '' Icc (-(3 / 2)) (3 / 2)
  have hlc : Continuous fun x : ℝ => χ.symm !₂[x, (1 : ℝ)] := hψ.comp (by fun_prop)
  have hGout : ∀ x : ℝ, 3 / 2 < |x| → χ.symm !₂[x, 1] ∉ G := by
    rintro x hx ⟨y, hy, he'⟩
    have h1 := congrArg (fun v : E2 => v 0) (hψi he')
    simp only [Matrix.cons_val_zero] at h1
    exact absurd (abs_le.2 hy) (not_le.2 (h1.symm ▸ hx))
  obtain ⟨p, hp⟩ := honline 2
  obtain ⟨q, hq⟩ := honline (-2)
  obtain ⟨α, β, hαβ, harc, hends⟩ := exists_arc_off hgc (fun t => he.periodic t 0)
    (fun x y hxy => (he.injective_mod (x, 0) (y, 0) hxy).2.imp fun _ h => h.symm)
    (isPreconnected_Icc.image _ hlc.continuousOn) (isCompact_Icc.image hlc).isClosed
    (image_subset_iff.2 fun x _ => honline x) (p := p) (q := q)
    (hp ▸ hGout 2 (by norm_num)) (hq ▸ hGout (-2) (by norm_num))
  set K := χ.symm '' up ∪ χ.symm '' low
  have hcoreK : ∀ t ∈ Icc α β, g t ∉ K := by
    intro t ht hk
    refine harc t ht ?_
    obtain ⟨v, hv, hvt⟩ : ∃ v, |v 0| ≤ 3 / 2 ∧ χ.symm v = g t := by
      rcases hk with ⟨v, hv, hvt⟩ | ⟨v, hv, hvt⟩ <;> exact ⟨v, hv.1, hvt⟩
    have h1 : v 1 = 1 := by
      have h := (hcore _ (hsrc v)).1 ⟨t, hvt.symm⟩
      rwa [hr] at h
    refine ⟨v 0, abs_le.1 hv, ?_⟩
    show χ.symm !₂[v 0, 1] = g t
    rw [← hvt]
    congr 1
    ext l; fin_cases l <;> simp [h1]
  obtain ⟨η, hη, hηK⟩ :=
    (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open
    ((hupc.union hlowc).isOpen_compl.preimage hec) (by
      rintro ⟨t, s⟩ ⟨ht, rfl : s = 0⟩
      exact hcoreK t ht)
  set R : Set (ℝ × ℝ) := Ioo (α - η) (β + η) ×ˢ Ioo (-η) η
  have hRK : ∀ r ∈ R, e r ∉ K := by
    intro r hr'
    refine hηK (mem_thickening_iff.2 ⟨(max α (min r.1 β), 0), ⟨⟨le_max_left _ _,
      max_le hαβ (min_le_right _ _)⟩, rfl⟩, ?_⟩)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hr'
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    refine ⟨abs_lt.2 ?_, abs_lt.2 ⟨h3, h4⟩⟩
    rcases le_total r.1 α with h | h <;> rcases le_total r.1 β with h' | h' <;>
      simp [h, h', hαβ] <;> first | linarith | (constructor <;> linarith)
  -- the strip is on one side of the band near the segment
  obtain ⟨θ, hθ, hθe⟩ := (isCompact_Icc.image (f := fun x : ℝ => (!₂[x, 1] : E2))
    (by fun_prop)).exists_thickening_subset_open (he.isLocalDiffeomorph.isOpen_range.preimage hψ)
    (show (fun x : ℝ => (!₂[x, 1] : E2)) '' Icc (-2) 2 ⊆ χ.symm ⁻¹' range e by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨t, ht⟩ := honline x
      exact ⟨(t, 0), ht⟩)
  set A : Set E2 := {v | v 0 ∈ Icc (-2 : ℝ) 2 ∧ v 1 ∈ Ioo (max 0 (1 - θ)) 1}
  have hAN : A ⊆ N := fun v hv => ⟨trivial, (le_max_left _ _).trans_lt hv.2.1, hv.2.2⟩
  have hAe : χ.symm '' A ⊆ e '' (univ ×ˢ Ioi 0) ∪ e '' (univ ×ˢ Iio 0) := by
    rintro _ ⟨v, hv, rfl⟩
    have hd : dist v !₂[v 0, 1] < θ := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hθ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_self, sq_abs]
      nlinarith [hv.2.1, hv.2.2, le_max_right 0 (1 - θ)]
    obtain ⟨r, hre⟩ := hθe (mem_thickening_iff.2 ⟨_, ⟨v 0, hv.1, rfl⟩, hd⟩)
    have hr0 : r.2 ≠ 0 := fun h0 => by
      have h := (hcore _ (hsrc v)).1 ⟨r.1,
        (congrArg e (show (r.1, (0 : ℝ)) = r from Prod.ext rfl h0.symm)).trans hre⟩
      rw [hr] at h
      exact hv.2.2.ne h
    rcases hr0.lt_or_gt with h | h
    exacts [Or.inr ⟨r, ⟨trivial, h⟩, hre⟩, Or.inl ⟨r, ⟨trivial, h⟩, hre⟩]
  obtain ⟨J, hJ, hJ0, hJo, hJA⟩ : ∃ J : Set ℝ, IsPreconnected (J ∩ Ioo (-η) η) ∧ (0 : ℝ) ∉ J ∧
      IsOpen J ∧ χ.symm '' A ⊆ e '' (univ ×ˢ J) := by
    rcases isPreconnected_iff_subset_of_disjoint.1 ((isPreconnected_coord_prod isPreconnected_Icc
        isPreconnected_Ioo).image _ hψ.continuousOn) _ _
      (he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      (he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) hAe (by
        refine eq_empty_of_forall_notMem fun z ⟨_, ⟨r, hr₁, hr₂⟩, hz⟩ => ?_
        rw [← hr₂, he.apply_mem_image_prod_iff] at hz
        exact lt_asymm (mem_Ioi.1 hr₁.2) hz) with h | h
    · exact ⟨Ioi 0, (ordConnected_Ioi.inter ordConnected_Ioo).isPreconnected,
        self_notMem_Ioi, isOpen_Ioi, h⟩
    · exact ⟨Iio 0, (ordConnected_Iio.inter ordConnected_Ioo).isPreconnected,
        self_notMem_Iio, isOpen_Iio, h⟩
  set W := e '' (Ioo (α - η) (β + η) ×ˢ (J ∩ Ioo (-η) η))
  have hWpre : IsPreconnected W := (isPreconnected_Ioo.prod hJ).image _ hec.continuousOn
  have hWo : IsOpen W :=
    he.isLocalDiffeomorph.isOpenMap _ (isOpen_Ioo.prod (hJo.inter isOpen_Ioo))
  have hWK : ∀ z ∈ W, z ∉ K := by
    rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
    exact hRK r ⟨h1, h2.2⟩
  -- the band meets both half strips
  have hmeet : ∀ x : ℝ, |x| = 2 → ∃ y ∈ Ioo (0 : ℝ) 1, χ.symm !₂[x, y] ∈ W := by
    intro x hx
    obtain ⟨t, ht, htx⟩ : ∃ t ∈ Icc α β, g t = χ.symm !₂[x, 1] := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 hx with rfl | rfl <;> rcases hends with h | h
      exacts [⟨α, ⟨le_rfl, hαβ⟩, h.1.trans hp⟩, ⟨β, ⟨hαβ, le_rfl⟩, h.2.trans hp⟩,
        ⟨β, ⟨hαβ, le_rfl⟩, h.2.trans hq⟩, ⟨α, ⟨le_rfl, hαβ⟩, h.1.trans hq⟩]
    have hnhds : e '' R ∈ 𝓝 (χ.symm !₂[x, 1]) :=
      (he.isLocalDiffeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        ⟨(t, 0), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, hη⟩, htx⟩
    have hlim : Tendsto (fun y : ℝ => χ.symm !₂[x, y]) (𝓝[<] 1) (𝓝 (χ.symm !₂[x, 1])) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((hψ.comp (by fun_prop)).tendsto' 1 _ rfl)
    obtain ⟨y, hy, hyI⟩ := ((hlim.eventually_mem hnhds).and
      (Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith : 1 - θ < 1)))).exists
    refine ⟨y, ⟨(le_max_left _ _).trans_lt hyI.1, hyI.2⟩, ?_⟩
    obtain ⟨r, hrR, hre⟩ := hy
    have hrJ : e r ∈ e '' (univ ×ˢ J) := hre ▸ hJA ⟨!₂[x, y], ⟨by
      simpa using abs_le.1 hx.le, by simpa using hyI⟩, rfl⟩
    exact ⟨r, ⟨hrR.1, he.apply_mem_image_prod_iff.1 hrJ, hrR.2⟩, hre⟩
  obtain ⟨y₁, hy₁, hW₁⟩ := hmeet 2 (by norm_num)
  obtain ⟨y₂, hy₂, hW₂⟩ := hmeet (-2) (by norm_num)
  have hWC : W ⊆ C := by
    have hzC : χ.symm !₂[2, y₁] ∈ C := hNC ⟨_, ⟨trivial, by simpa using hy₁⟩, rfl⟩
    show _ ⊆ connectedComponentIn O a
    rw [connectedComponentIn_eq hzC]
    refine hWpre.subset_connectedComponentIn hW₁ ?_
    rintro _ ⟨r, hr', rfl⟩
    exact hband r fun h0 => hJ0 (h0 ▸ hr'.2.1)
  have hNo : IsOpen N := (isOpen_univ.preimage (hc1 0)).inter (isOpen_Ioo.preimage (hc1 1))
  refine Canon.isPreconnected_diff hC₁ ((hψo hNo).union hWo) hlowc
    (fun z hz => Or.inl (hKN ⟨hz.1, hz.2.1⟩)) ?_
  set Lf : Set E2 := {v | v 0 ∈ Iio (-(3 / 2) : ℝ) ∧ v 1 ∈ Ioo (0 : ℝ) 1}
  set Rt : Set E2 := {v | v 0 ∈ Ioi (3 / 2 : ℝ) ∧ v 1 ∈ Ioo (0 : ℝ) 1}
  have hset : ((χ.symm '' N ∪ W) ∩ (C \ χ.symm '' up)) \ χ.symm '' low =
      χ.symm '' Lf ∪ W ∪ χ.symm '' Rt := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨⟨v, hv, rfl⟩ | hzW, -⟩, hzl⟩
      · rcases lt_or_ge (3 / 2) (v 0) with h | h
        · exact Or.inr ⟨v, ⟨h, hv.2⟩, rfl⟩
        rcases lt_or_ge (v 0) (-(3 / 2)) with h' | h'
        · exact Or.inl (Or.inl ⟨v, ⟨h', hv.2⟩, rfl⟩)
        exact (hzl ⟨v, ⟨abs_le.2 ⟨h', h⟩, hv.2.1.le, hv.2.2.le⟩, rfl⟩).elim
      · exact Or.inl (Or.inr hzW)
    · have hstrip : ∀ v : E2, 3 / 2 < |v 0| → v 1 ∈ Ioo (0 : ℝ) 1 →
          χ.symm v ∈ ((χ.symm '' N ∪ W) ∩ (C \ χ.symm '' up)) \ χ.symm '' low := fun v h0 h1 =>
        ⟨⟨Or.inl ⟨v, ⟨trivial, h1⟩, rfl⟩, hNC ⟨v, ⟨trivial, h1⟩, rfl⟩,
          fun ⟨w, hw, he'⟩ => (hψi he' ▸ hw.1).not_gt h0⟩,
          fun ⟨w, hw, he'⟩ => (hψi he' ▸ hw.1).not_gt h0⟩
      rintro z ((⟨v, hv, rfl⟩ | hzW) | ⟨v, hv, rfl⟩)
      · exact hstrip v (by linarith [neg_le_abs (v 0), mem_Iio.1 hv.1]) hv.2
      · exact ⟨⟨Or.inr hzW, hWC hzW, fun h => hWK z hzW (Or.inl h)⟩,
          fun h => hWK z hzW (Or.inr h)⟩
      · exact hstrip v ((mem_Ioi.1 hv.1).trans_le (le_abs_self _)) hv.2
  rw [hset]
  refine IsPreconnected.union (χ.symm !₂[2, y₁]) (Or.inr hW₁) ?_ ?_
    ((isPreconnected_coord_prod isPreconnected_Ioi isPreconnected_Ioo).image _ hψ.continuousOn)
  · exact ⟨!₂[2, y₁], ⟨by simp; norm_num, by simpa using hy₁⟩, rfl⟩
  · exact IsPreconnected.union (χ.symm !₂[-2, y₂])
      ⟨!₂[-2, y₂], ⟨by simp; norm_num, by simpa using hy₂⟩, rfl⟩ hW₂
      ((isPreconnected_coord_prod isPreconnected_Iio isPreconnected_Ioo).image _ hψ.continuousOn)
      hWpre

end Sutured.Nice
