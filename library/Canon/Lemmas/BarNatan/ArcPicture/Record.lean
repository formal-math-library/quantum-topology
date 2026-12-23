/-
Every picture of a planar arc diagram has a record.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.ArcPicture.ClosedSides
import Canon.Lemmas.BarNatan.ArcPicture.NextMark
import Canon.Lemmas.BarNatan.ArcPicture.RegionCount
import Canon.Lemmas.BarNatan.ArcPicture.Winding
import Canon.Lemmas.BarNatan.CycleLift
import Canon.Lemmas.BarNatan.RegionCocycle

/-!
# Records of pictures

Every picture of a planar arc diagram has a record.

## Main result

* `BarNatan.ArcPicture.exists_isRecord`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- An arc joins every marked point to another one. -/
theorem exists_partner (x : ArcEnd ι ks k) : ∃ y, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark y) ∧
    A \ {P.mark x, P.mark y} ⊆ P.inner := by
  obtain ⟨A, hA, hx⟩ := P.exists_arc x
  rcases P.closed_or_ends A hA with h | ⟨y, z, h, hin⟩
  · exact absurd (P.mark_mem x) ((P.disjoint_inner_range _).notMem_of_mem_left (h.2 hx))
  · change IsArc A (P.mark y) (P.mark z) at h
    have h1 : P.mark x ∈ ({P.mark y, P.mark z} : Set ℂ) := by
      by_contra hne
      exact (P.disjoint_inner_range _).le_bot ⟨hin ⟨hx, hne⟩, P.mark_mem x⟩
    rcases h1 with h1 | h1
    · obtain rfl := P.mark_injective h1
      exact ⟨z, A, hA, h, hin⟩
    · obtain rfl := P.mark_injective h1
      exact ⟨y, A, hA, h.symm, by rw [pair_comm]; exact hin⟩

variable {P} {A : Set ℂ}

theorem subset_of_mem_regions {S : Set ℂ} (hS : S ∈ P.regions) : S ⊆ P.surface \ ⋃₀ P.arcs := by
  obtain ⟨z, -, rfl⟩ := hS
  exact connectedComponentIn_subset _ _

/-- A connected set off the arcs lies in a region. -/
theorem exists_region_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hSX : S ⊆ P.surface \ ⋃₀ P.arcs) : ∃ R ∈ P.regions, S ⊆ R := by
  obtain ⟨z, hz⟩ := hne
  exact ⟨_, ⟨z, hSX hz, rfl⟩, hS.subset_connectedComponentIn hz hSX⟩

variable [Fintype ι]

/-- The two regions next to an arc between two marked points. -/
theorem exists_regions_arc (hA : A ∈ P.arcs) {x y : ArcEnd ι ks k}
    (h : IsArc A (P.mark x) (P.mark y)) (hin : A \ {P.mark x, P.mark y} ⊆ P.inner) :
    ∃ R ∈ P.regions, ∃ R' ∈ P.regions, (∀ᶠ t in 𝓝[>] (0 : ℝ),
      P.point (ArcDiagram.circle x)
        (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t) ∈ R ∧
      P.point (ArcDiagram.circle x)
        (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t) ∈ R' ∧
      P.point (ArcDiagram.circle y)
        (P.angle y + HoledDisc.sense (ArcDiagram.circle y) * t) ∈ R ∧
      P.point (ArcDiagram.circle y)
        (P.angle y - HoledDisc.sense (ArcDiagram.circle y) * t) ∈ R') ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface → p ∈ A ∪ R ∪ R' := by
  have hAU : A ⊆ (⋃₀ (P.arcs \ {A}))ᶜ := fun z hz ⟨B, hB, hzB⟩ =>
    hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hz)
  have hU := (isClosed_sUnion (P := P) (S := P.arcs \ {A}) sdiff_subset).isOpen_compl
  obtain ⟨S, S', hS, hS', hSS, h1, h2⟩ := P.exists_sides h hin hU hAU
  have hX : S ∪ S' ⊆ P.surface \ ⋃₀ P.arcs := fun z hz => by
    refine ⟨(hSS hz).1.1, fun ⟨B, hB, hzB⟩ => ?_⟩
    by_cases hBA : B = A
    · exact (hSS hz).2 (hBA ▸ hzB)
    · exact (hSS hz).1.2 ⟨B, ⟨hB, hBA⟩, hzB⟩
  obtain ⟨t, h3, h4, -⟩ := h1.exists
  obtain ⟨R, hR, hSR⟩ := exists_region_of_isPreconnected hS ⟨_, h3⟩ (subset_union_left.trans hX)
  obtain ⟨R', hR', hSR'⟩ := exists_region_of_isPreconnected hS' ⟨_, h4⟩
    (subset_union_right.trans hX)
  exact ⟨R, hR, R', hR', h1.mono fun t ht => ⟨hSR ht.1, hSR' ht.2.1, hSR ht.2.2.1, hSR' ht.2.2.2⟩,
    fun z hz => (h2 z hz).mono fun p hp hps =>
      union_subset_union (union_subset_union_right A hSR) hSR' (hp hps)⟩

/-- The two regions next to a closed arc. -/
theorem exists_regions_closed (hA : A ∈ P.arcs) (hJ : IsJordanCurve A) :
    ∃ R ∈ P.regions, ∃ R' ∈ P.regions, R ⊆ inside A ∧ R' ⊆ outside A ∧
      A ⊆ closure R ∧ A ⊆ closure R' ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface → p ∈ A ∪ R ∪ R' := by
  have hAU : A ⊆ (⋃₀ (P.arcs \ {A}))ᶜ := fun z hz ⟨B, hB, hzB⟩ =>
    hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hz)
  have hU := (isClosed_sUnion (P := P) (S := P.arcs \ {A}) sdiff_subset).isOpen_compl
  obtain ⟨S, S', hS, hS', hSS, hSS', h2⟩ := P.exists_closed_sides hJ
    (subset_inner_of_isJordanCurve hA hJ) hU hAU
  have hX : S ∪ S' ⊆ P.surface \ ⋃₀ P.arcs := by
    have h3 : S ∪ S' ⊆ (P.inner ∩ (⋃₀ (P.arcs \ {A}))ᶜ) \ A := union_subset
      (fun z hz => ⟨(hSS hz).1, fun h => inside_subset_compl (hSS hz).2 h⟩)
      fun z hz => ⟨(hSS' hz).1, fun h => outside_subset_compl (hSS' hz).2 h⟩
    refine fun z hz => ⟨P.inner_subset_surface (h3 hz).1.1, fun ⟨B, hB, hzB⟩ => ?_⟩
    by_cases hBA : B = A
    · exact (h3 hz).2 (hBA ▸ hzB)
    · exact (h3 hz).1.2 ⟨B, ⟨hB, hBA⟩, hzB⟩
  have hzS : A ⊆ closure S := fun z hz => by
    have h3 : ∃ᶠ p in 𝓝 z, p ∈ inside A := by
      rw [← mem_closure_iff_frequently, hJ.closure_inside]
      exact Or.inr hz
    rw [mem_closure_iff_frequently]
    refine (h3.and_eventually (h2 z hz)).mono ?_
    rintro p ⟨hp, (h | h) | h⟩
    · exact absurd h (inside_subset_compl hp)
    · exact h
    · exact absurd (hSS' h).2 (disjoint_left.1 (disjoint_inside_outside A) hp)
  have hzS' : A ⊆ closure S' := fun z hz => by
    have h3 : ∃ᶠ p in 𝓝 z, p ∈ outside A := by
      rw [← mem_closure_iff_frequently, hJ.closure_outside]
      exact Or.inr hz
    rw [mem_closure_iff_frequently]
    refine (h3.and_eventually (h2 z hz)).mono ?_
    rintro p ⟨hp, (h | h) | h⟩
    · exact absurd h (outside_subset_compl hp)
    · exact absurd hp (disjoint_left.1 (disjoint_inside_outside A) (hSS h).2)
    · exact h
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 (hJ.nonempty.mono hzS)
  obtain ⟨w', hw'⟩ := closure_nonempty_iff.1 (hJ.nonempty.mono hzS')
  obtain ⟨R, hR, hSR⟩ := exists_region_of_isPreconnected hS ⟨w, hw⟩ (subset_union_left.trans hX)
  obtain ⟨R', hR', hSR'⟩ := exists_region_of_isPreconnected hS' ⟨w', hw'⟩
    (subset_union_right.trans hX)
  exact ⟨R, hR, R', hR', subset_inside_of_isPreconnected (isPreconnected_of_mem_regions hR)
    (disjoint_of_mem_regions hR hA) (hSR hw) (hSS hw).2,
    subset_outside_of_isPreconnected (isPreconnected_of_mem_regions hR')
      (disjoint_of_mem_regions hR' hA) (hSR' hw') (hSS' hw').2,
    hzS.trans (closure_mono hSR), hzS'.trans (closure_mono hSR'), fun z hz => (h2 z hz).mono
      fun p hp _ => union_subset_union (union_subset_union_right A hSR) hSR' hp⟩

variable [DecidableEq ι]

/-- **Every picture has a record.** -/
theorem exists_isRecord (P : ArcPicture ι ks k) : ∃ c, P.IsRecord c := by
  choose pair A hA harc hin using P.exists_partner
  have hpp : ∀ x, pair (pair x) = x := fun x =>
    partner_unique (hA (pair x)) (hA x) (harc (pair x)) (harc x).symm
  have hne : ∀ x, pair x ≠ x := fun x h => (harc x).ne (by rw [h])
  -- the regions at the marked points
  choose r hr r' hr' hends hnear using fun x => exists_regions_arc (hA x) (harc x) (hin x)
  have hrr : ∀ x, r' x = r (pair x) := fun x => by
    obtain ⟨t, h1, h2⟩ := ((hends x).and (hends (pair x))).exists
    exact eq_of_mem_regions (hr' x) (hr (pair x)) h1.2.2.2 h2.1
  -- the closed arcs
  have hCfin : Finite {B ∈ P.arcs | IsJordanCurve B} := P.finite_arcs.subset (sep_subset _ _)
  obtain ⟨N, ⟨eL⟩⟩ := Finite.exists_equiv_fin {B ∈ P.arcs | IsJordanCurve B}
  set L : Fin N → Set ℂ := fun l => (eL.symm l).1 with hL
  have hLA : ∀ l, L l ∈ P.arcs := fun l => (eL.symm l).2.1
  have hLJ : ∀ l, IsJordanCurve (L l) := fun l => (eL.symm l).2.2
  choose s hs s' hs' hsin hsout hsc hsc' hsnear using fun l =>
    exists_regions_closed (hLA l) (hLJ l)
  have hcases : ∀ B ∈ P.arcs, (∃ x, B = A x) ∨ ∃ l, B = L l := by
    intro B hB
    rcases P.closed_or_ends B hB with h | ⟨x, y, h, -⟩
    · exact Or.inr ⟨eL ⟨B, hB, h.1⟩, by simp [hL]⟩
    · exact Or.inl ⟨x, P.disjoint_arcs.elim_set hB (hA x) _ h.left_mem (harc x).left_mem⟩
  have hfin : Finite P.regions := finite_regions fun B hB => by
    rcases hcases B hB with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨r x, hr x, r' x, hr' x, hnear x⟩
    · exact ⟨s l, hs l, s' l, hs' l, hsnear l⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P.regions
  set R : Fin n → Set ℂ := fun i => (e.symm i).1 with hR
  have hbase : ∀ c, P.point c 0 ∈ P.surface \ ⋃₀ P.arcs := fun c => by
    refine ⟨P.range_circleMap_subset_surface c ⟨_, rfl⟩, fun h => ?_⟩
    obtain ⟨p, hp⟩ := exists_angle_eq ⟨le_rfl, Real.two_pi_pos.le⟩ h
    exact (P.angle_mem _).1.ne' hp
  set region : ArcEnd ι ks k → Fin n := fun x => e ⟨r x, hr x⟩ with hregion
  set base : Option ι → Fin n := fun c => e ⟨_, P.point c 0, hbase c, rfl⟩ with hbasedef
  set sides : Fin N → Sym2 (Fin n) := fun l => s(e ⟨s l, hs l⟩, e ⟨s' l, hs' l⟩) with hsides
  have hRr : ∀ x, R (region x) = r x := fun x => by simp [hR, hregion]
  -- the region stays the same along an arc
  have hrot : ∀ x, r (ArcDiagram.rotPerm ι ks k (pair x)) = r x := fun x => by
    have h1 := P.eventually_mem_rotPerm (hr x) (pair x) ((hends x).mono fun t ht => ht.2.2.1)
    obtain ⟨t, h2, h3⟩ := (h1.and (hends (ArcDiagram.rotPerm ι ks k (pair x)))).exists
    have h4 := h3.1
    rw [ArcDiagram.circle_rotPerm] at h4
    exact eq_of_mem_regions (hr _) (hr x) h4 h2
  set D : ArcDiagram ι ks k := ⟨pair, hpp, hne, N⟩ with hD
  have hface : ∀ x, region (ArcDiagram.rotPerm ι ks k (D.pair x)) = region x := fun x => by
    simp only [hregion, hD, hrot]
  -- functions on the regions with given differences
  have hflow : ∀ Z : ArcEnd ι ks k → ℤ, (∀ x, Z (pair x) = -Z x) →
      (∀ i, ∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) = 0) → ∃ v : Set ℂ → ℤ,
        (∀ x, v (r (pair x)) - v (r x) = Z x) ∧ ∀ l, v (s l) = v (s' l) := by
    intro Z hZ hhole
    obtain ⟨w, hw, hjump⟩ := P.exists_winding hpp harc hin hZ hhole
    classical
    have hv : ∀ S ∈ P.regions, ∀ p ∈ S, (if h : S.Nonempty then w h.some else 0) = w p := by
      intro S hS p hp
      rw [dif_pos ⟨p, hp⟩]
      exact hw S (isPreconnected_of_mem_regions hS) ((subset_of_mem_regions hS).trans
        (sdiff_subset_sdiff_right (iUnion_subset fun x => subset_sUnion_of_mem (hA x)))) _
          (Set.Nonempty.some_mem _) p hp
    refine ⟨fun S => if h : S.Nonempty then w h.some else 0, fun x => ?_, fun l => ?_⟩
    · obtain ⟨t, h1, h2⟩ := ((hends x).and (hjump x)).exists
      rw [← h2, ← hrr x]
      exact congrArg₂ _ (hv _ (hr' x) _ h1.2.1) (hv _ (hr x) _ h1.1)
    · obtain ⟨z, hz⟩ := (hLJ l).nonempty
      have hzA : (⋃ x, A x)ᶜ ∈ 𝓝 z := by
        refine (isClosed_iUnion_of_finite fun x =>
          (harc x).isCompact.isClosed).isOpen_compl.mem_nhds fun h => ?_
        obtain ⟨x, hx⟩ := mem_iUnion.1 h
        refine (hLJ l).not_isArc (P.mark x) (P.mark (pair x)) ?_
        rw [P.disjoint_arcs.elim_set (hLA l) (hA x) z hz hx]
        exact harc x
      obtain ⟨S, hSX, hS, hSz⟩ := HoledDisc.exists_isPreconnected_nhds
        (P.inner_subset_surface (subset_inner_of_isJordanCurve (hLA l) (hLJ l) hz)) hzA
      have key : ∀ T ∈ P.regions, z ∈ closure T → ∃ p ∈ T, p ∈ S := fun T hT hzT => by
        obtain ⟨p, hp, hp'⟩ := ((mem_closure_iff_frequently.1 hzT).and_eventually
          (eventually_nhdsWithin_iff.1 hSz)).exists
        exact ⟨p, hp, hp' (subset_of_mem_regions hT hp).1⟩
      obtain ⟨p, hp, hpS⟩ := key _ (hs l) (hsc l hz)
      obtain ⟨p', hp', hpS'⟩ := key _ (hs' l) (hsc' l hz)
      exact (hv _ (hs l) p hp).trans ((hw S hS hSX p hpS p' hpS').trans (hv _ (hs' l) p' hp').symm)
  have hdraw : D.IsDrawable := by
    refine ArcDiagram.isDrawable_of_forall_exists_potential fun Z hZ _ hhole => ?_
    obtain ⟨v, hv, -⟩ := hflow Z hZ hhole
    refine ⟨fun x => -(v (r x) : ℚ), fun x => ?_, fun x => ?_⟩
    · simp only [hD, hrot]
    · rw [← hv x]
      push_cast
      ring
  have hconn : ∀ f : Fin n → Bool, (∀ x, f (region (D.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ i j, f i = f j := by
    classical
    intro f hf hl i j
    have h1 : ∀ i, (if h : R i ∈ P.regions then f (e ⟨R i, h⟩) else true) = f i := fun i => by
      rw [dif_pos (e.symm i).2]
      exact congrArg f (e.apply_symm_apply i)
    rw [← h1 i, ← h1 j]
    refine eq_of_sides (f := fun S => if h : S ∈ P.regions then f (e ⟨S, h⟩) else true)
      (fun B hB => ?_) (e.symm i).2 (e.symm j).2
    rcases hcases B hB with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨r x, hr x, r' x, hr' x, ?_, hnear x⟩
      simp only [hrr x, hr x, hr (pair x), dif_pos]
      exact (hf x).symm
    · refine ⟨s l, hs l, s' l, hs' l, ?_, hsnear l⟩
      simp only [hs l, hs' l, dif_pos]
      exact hl l
  have hcl : ∀ x, P.mark x ∈ closure (r x) ∧ P.mark x ∈ closure (r (pair x)) := fun x => by
    have h1 : ∀ ε : ℝ, Tendsto (fun t : ℝ => P.point (ArcDiagram.circle x) (P.angle x + ε * t))
        (𝓝[>] 0) (𝓝 (P.mark x)) := fun ε => by
      have h2 : Continuous fun t : ℝ => P.point (ArcDiagram.circle x) (P.angle x + ε * t) :=
        (P.continuous_point _).comp (by fun_prop)
      simpa [mark] using (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine ⟨mem_closure_of_tendsto (h1 (-HoledDisc.sense (ArcDiagram.circle x)))
      ((hends x).mono fun t ht => ?_), mem_closure_of_tendsto
        (h1 (HoledDisc.sense (ArcDiagram.circle x))) ((hends x).mono fun t ht => hrr x ▸ ht.2.1)⟩
    rw [neg_mul, ← sub_eq_add_neg]
    exact ht.1
  have hsurj : ∀ z ∈ CombinatorialMapB.oneCycles (ZMod 2) (ArcDiagram.rotPerm ι ks k) D.pairPerm,
      ∀ m : Fin D.loops → ZMod 2, ∃ f : Fin n → ZMod 2,
        D.regionCoboundary region sides f = (z, m) := by
    classical
    intro z hz m
    obtain ⟨Z, hZ, -, hhole, hZz⟩ := hdraw.exists_int_cycle hz
    obtain ⟨v, hv, hv'⟩ := hflow Z hZ hhole
    refine ⟨fun i => v (R i) + ∑ l, if R i ⊆ inside (L l) then m l else 0,
      Prod.ext (funext fun x => ?_) (funext fun l => ?_)⟩
    · have h1 : ∀ l, r x ⊆ inside (L l) ↔ r (pair x) ⊆ inside (L l) := fun l => by
        have h2 : P.mark x ∉ L l := fun h => (P.disjoint_inner_range _).le_bot
          ⟨subset_inner_of_isJordanCurve (hLA l) (hLJ l) h, P.mark_mem x⟩
        rw [subset_inside_iff_mem (hr x) (hLA l) (hLJ l) (hcl x).1 h2,
          subset_inside_iff_mem (hr _) (hLA l) (hLJ l) (hcl x).2 h2]
      rw [ArcDiagram.regionCoboundary_fst, hRr, hRr]
      simp only [h1, hD]
      rw [← hZz x, ← hv x]
      push_cast
      rw [CharTwo.sub_eq_add]
      linear_combination (∑ l, if r (pair x) ⊆ inside (L l) then m l else 0) *
        CharTwo.two_eq_zero (R := ZMod 2)
    · have h1 : ∀ l', l' ≠ l → (s l ⊆ inside (L l') ↔ s' l ⊆ inside (L l')) := fun l' hl' => by
        obtain ⟨z, hz⟩ := (hLJ l).nonempty
        have h2 : z ∉ L l' := fun h => hl' (eL.symm.injective (Subtype.ext
          (P.disjoint_arcs.elim_set (hLA l') (hLA l) z h hz)))
        rw [subset_inside_iff_mem (hs l) (hLA l') (hLJ l') (hsc l hz) h2,
          subset_inside_iff_mem (hs' l) (hLA l') (hLJ l') (hsc' l hz) h2]
      have h2 : ¬s' l ⊆ inside (L l) := fun h => by
        obtain ⟨p, hp⟩ := nonempty_of_mem_regions (hs' l)
        exact disjoint_left.1 (disjoint_inside_outside (L l)) (h hp) (hsout l hp)
      have h3 : ∀ S (hS : S ∈ P.regions), R (e ⟨S, hS⟩) = S := fun S hS => by simp [hR]
      rw [ArcDiagram.regionCoboundary_snd]
      simp only [hsides, sideSum_mk, h3, hv' l]
      have h4 : ∑ l', (if s l ⊆ inside (L l') then m l' else 0) +
          ∑ l', (if s' l ⊆ inside (L l') then m l' else 0) = m l := by
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single l]
        · rw [if_pos (hsin l), if_neg h2, add_zero]
        · intro l' _ hl'
          simp only [h1 l' hl']
          exact CharTwo.add_self_eq_zero _
        · exact fun h => absurd (Finset.mem_univ l) h
      linear_combination h4 + (v (s' l) : ZMod 2) * CharTwo.two_eq_zero (R := ZMod 2)
  have hcount := ArcDiagram.card_regions_of_exists_regionCoboundary_eq hdraw (base none) hface hconn
    hsurj
  -- one-sided neighbourhoods of the marked points
  have hgt : ∀ q : Fin k, ∀ᶠ θ in 𝓝[>] P.angle (Sum.inl q), P.point none θ ∈ r (Sum.inl q) := by
    intro q
    have h1 : Tendsto (fun θ => θ - P.angle (Sum.inl q)) (𝓝[>] P.angle (Sum.inl q)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun θ hθ =>
        sub_pos.2 (mem_Ioi.1 hθ)⟩
      simpa using ((continuous_sub_right (P.angle (Sum.inl q))).tendsto
        (P.angle (Sum.inl q))).mono_left
        (nhdsWithin_le_nhds (s := Ioi (P.angle (Sum.inl q))))
    refine (h1.eventually (hends (Sum.inl q))).mono fun θ hθ => ?_
    simpa [ArcDiagram.circle, HoledDisc.sense] using hθ.1
  have hlt : ∀ y : Σ i, Fin (ks i), ∀ᶠ θ in 𝓝[<] P.angle (Sum.inr y),
      P.point (some y.1) θ ∈ r (Sum.inr y) := by
    intro y
    have h1 : Tendsto (fun θ => P.angle (Sum.inr y) - θ) (𝓝[<] P.angle (Sum.inr y)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun θ hθ =>
        sub_pos.2 (mem_Iio.1 hθ)⟩
      simpa using ((continuous_sub_left (P.angle (Sum.inr y))).tendsto
        (P.angle (Sum.inr y))).mono_left
        (nhdsWithin_le_nhds (s := Iio (P.angle (Sum.inr y))))
    refine (h1.eventually (hends (Sum.inr y))).mono fun θ hθ => ?_
    simpa [ArcDiagram.circle, HoledDisc.sense] using hθ.1
  have hRb : ∀ c, P.point c 0 ∈ R (base c) := fun c => by
    simp only [hR, hbasedef, Equiv.symm_apply_apply]
    exact mem_connectedComponentIn (hbase c)
  have hreg : ∀ {x c}, P.point c 0 ∈ r x → region x = base c := fun {x c} h =>
    e.symm.injective (Subtype.ext ((hRr x).trans
      (eq_of_mem_regions (hr x) (e.symm (base c)).2 h (hRb c))))
  have hmem : ∀ l i, i ∈ sides l ↔ (L l ∩ closure (R i)).Nonempty := fun l i => by
    have h1 : ∀ S (hS : S ∈ P.regions), i = e ⟨S, hS⟩ ↔ R i = S := fun S hS => by
      rw [← e.symm_apply_eq, Subtype.ext_iff]
    rw [hsides, Sym2.mem_iff, h1, h1]
    refine ⟨fun h => ?_, fun ⟨z, hz, hzR⟩ => ?_⟩
    · obtain ⟨z, hz⟩ := (hLJ l).nonempty
      rcases h with h | h
      · exact ⟨z, hz, h ▸ hsc l hz⟩
      · exact ⟨z, hz, h ▸ hsc' l hz⟩
    · obtain ⟨p, hp, hp'⟩ := ((mem_closure_iff_frequently.1 hzR).and_eventually
        (hsnear l z hz)).exists
      rcases hp' (subset_of_mem_regions (e.symm i).2 hp).1 with (h | h) | h
      · exact absurd h (disjoint_left.1 (disjoint_of_mem_regions (e.symm i).2 (hLA l)) hp)
      · exact Or.inl (eq_of_mem_regions (e.symm i).2 (hs l) hp h)
      · exact Or.inr (eq_of_mem_regions (e.symm i).2 (hs' l) hp h)
  refine ⟨PlanarArcCode.mk D n region base sides ⟨hdraw, hface, ⟨fun q hq =>
    hreg ((base_mem (hr _)).1 q hq (hgt q)), fun i p hp =>
      hreg ((base_mem (hr _)).2 i p hp (hlt ⟨i, p⟩))⟩, hconn, hcount⟩, L, R, ?_⟩
  constructor
  · exact fun x => ⟨A x, hA x, harc x⟩
  · exact ⟨fun l _ => (eL.symm l).2, fun l _ l' _ h => eL.symm.injective (Subtype.ext h),
      fun B hB => ⟨eL ⟨B, hB⟩, mem_univ _, by simp [hL]⟩⟩
  · exact ⟨fun i _ => (e.symm i).2, fun i _ j _ h => e.symm.injective (Subtype.ext h),
      fun S hS => ⟨e ⟨S, hS⟩, mem_univ _, by simp [hR]⟩⟩
  · exact fun q => (hRr (Sum.inl q)).symm ▸ hgt q
  · exact fun y => (hRr (Sum.inr y)).symm ▸ hlt y
  · exact hRb
  · exact hmem

end BarNatan.ArcPicture
