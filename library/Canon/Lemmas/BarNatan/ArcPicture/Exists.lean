/-
Every picture of a planar arc diagram has a record.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Colourings
import Canon.Lemmas.BarNatan.ArcPicture.Corners
import Canon.Lemmas.BarNatan.ArcPicture.FiniteRegions
import Canon.Lemmas.BarNatan.ArcPicture.Pairing
import Canon.Lemmas.BarNatan.ArcPicture.Winding

/-!
# Every picture has a record

The wiring diagram and the regions of a picture of a planar arc diagram satisfy the conditions on
records.  Euler's formula and the count of the regions hold since every flow along the arcs has a
winding number, which is a function on the regions, and since every closed arc has an inside.

## Main result

* `BarNatan.ArcPicture.exists_isRecord`
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- The points of a circle next to a marked point lie off the arcs. -/
theorem eventually_point_mem [Finite ι] {A : Set ℂ} (hA : A ∈ P.arcs) {x y : ArcEnd ι ks k}
    (hxy : Jordan.IsArc A (P.mark x) (P.mark y)) (hin : A \ {P.mark x, P.mark y} ⊆ P.inner) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      P.point (ArcDiagram.circle x) (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t) ∈
          P.surface \ ⋃₀ P.arcs ∧
        P.point (ArcDiagram.circle x) (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t) ∈
          P.surface \ ⋃₀ P.arcs := by
  obtain ⟨R, R', hR, hR', hsub, hnear, hcov⟩ := P.toHoledDisc.exists_sides hxy hin
    (isOpen_compl_other_arcs A) (subset_compl_other_arcs hA)
  have hsub' := hsub.trans sdiff_subset_of_compl_other_arcs
  exact hnear.mono fun t ht => ⟨hsub' (Or.inl ht.1), hsub' (Or.inr ht.2.1)⟩

/-- A base point lies off the arcs. -/
theorem base_mem (c : Option ι) : P.point c 0 ∈ P.surface \ ⋃₀ P.arcs := by
  refine ⟨P.range_circleMap_subset_surface c (P.range_point c ▸ mem_range_self _), fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_angle_eq ⟨le_rfl, Real.two_pi_pos.le⟩ h
  exact (P.angle_mem _).1.ne' hp

/-- **Every picture of a planar arc diagram has a record.** -/
theorem exists_isRecord [Fintype ι] [DecidableEq ι] : ∃ c, P.IsRecord c := by
  classical
  obtain ⟨pair, hpp, hpne, A, hA, harc, hin, -, hall⟩ := P.exists_pair
  set G := P.surface \ ⋃₀ P.arcs with hGdef
  -- the numbers of the regions and of the closed arcs
  have hfin : Finite P.regions := P.finite_regions.to_subtype
  let e : Fin (Nat.card P.regions) ≃ P.regions := (Finite.equivFin _).symm
  let R : Fin (Nat.card P.regions) → Set ℂ := fun i => e i
  have hreg : ∀ z ∈ G, connectedComponentIn G z ∈ P.regions := fun z hz => ⟨z, hz, rfl⟩
  let F : ℂ → Fin (Nat.card P.regions) := fun z => if h : z ∈ G then
    e.symm ⟨connectedComponentIn G z, hreg z h⟩ else e.symm ⟨_, hreg _ (P.base_mem none)⟩
  have hRF : ∀ z ∈ G, z ∈ R (F z) := fun z hz => by
    simp only [R, F, dif_pos hz, Equiv.apply_symm_apply]
    exact mem_connectedComponentIn hz
  have hRG : ∀ r, R r ⊆ G := fun r => by
    obtain ⟨a, -, ha⟩ := (e r).2
    exact (show R r = _ from ha) ▸ connectedComponentIn_subset _ _
  have hFR : ∀ r, ∀ z ∈ R r, F z = r := fun r z hz =>
    e.injective (Subtype.ext (eq_of_mem_regions (e _).2 (e r).2 (hRF z (hRG r hz)) hz))
  have hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ P.surface \ ⋃₀ P.arcs →
      ∀ p ∈ S, ∀ q ∈ S, F p = F q := fun S hS hSG p hp q hq =>
    (hFR _ q (subset_of_isPreconnected (e (F p)).2 hS hSG ⟨p, hp, hRF p (hSG hp)⟩ hq)).symm
  have hloops : Finite {B ∈ P.arcs | Jordan.IsJordanCurve B} :=
    (P.finite_arcs.subset fun B hB => hB.1).to_subtype
  let eL : Fin (Nat.card {B ∈ P.arcs | Jordan.IsJordanCurve B}) ≃
    {B ∈ P.arcs | Jordan.IsJordanCurve B} := (Finite.equivFin _).symm
  let L : Fin (Nat.card {B ∈ P.arcs | Jordan.IsJordanCurve B}) → Set ℂ := fun l => eL l
  have hL : ∀ l, L l ∈ P.arcs := fun l => (eL l).2.1
  have hLc : ∀ l, Jordan.IsJordanCurve (L l) := fun l => (eL l).2.2
  have hLi : ∀ l l', l' ≠ l → Disjoint (L l') (L l) := fun l l' h =>
    P.disjoint_arcs (hL l') (hL l) fun h' => h (eL.injective (Subtype.ext h'))
  -- the regions at the marked points and next to the closed arcs
  obtain ⟨region, hc, hb0, hbi⟩ := exists_corners hF
  have hmem := fun x => P.eventually_point_mem (hA x) (harc x) (hin x)
  have hside := fun x => eventually_eq_or_eq hF hc (hA x) (harc x) (hin x)
  choose lr lr' hl using fun l => exists_loop_values hF (hL l) (hLc l)
  let D : ArcDiagram ι ks k := ⟨pair, hpp, hpne, Nat.card {B ∈ P.arcs | Jordan.IsJordanCurve B}⟩
  let sides : Fin D.loops → Sym2 (Fin (Nat.card P.regions)) := fun l => s(lr l, lr' l)
  -- functions on the regions
  choose pt hpt using fun r => nonempty_of_mem_regions (e r).2
  have hval : ∀ {Y : Type} {N : ℂ → Y}, (∀ S : Set ℂ, IsPreconnected S → S ⊆ G →
      ∀ p ∈ S, ∀ q ∈ S, N p = N q) → ∀ z ∈ G, N (pt (F z)) = N z := fun hN z hz =>
    hN _ (isPreconnected_of_mem_regions (e (F z)).2) (hRG _) _ (hpt _) _ (hRF z hz)
  have hloop : ∀ {Y : Type} {N : ℂ → Y}, (∀ S : Set ℂ, IsPreconnected S → S ⊆ G →
      ∀ p ∈ S, ∀ q ∈ S, N p = N q) → ∀ l, ∀ z ∈ L l, (∀ᶠ p in 𝓝 z, N p = N z) →
      N (pt (lr l)) = N (pt (lr' l)) := fun {Y N} hN l z hz hNz => by
    obtain ⟨p, ⟨hpG, -, hp⟩, hpN⟩ := ((hl l z hz).1.and_eventually hNz).exists
    obtain ⟨q, ⟨hqG, -, hq⟩, hqN⟩ := ((hl l z hz).2.1.and_eventually hNz).exists
    rw [← hp, ← hq, hval hN p hpG, hval hN q hqG, hpN, hqN]
  have h4 : ∀ f : Fin (Nat.card P.regions) → Bool,
      (∀ x, f (region (D.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r' := by
    intro f hf1 hf2 r r'
    let F' : Set ℂ → Bool := fun S => if h : S ∈ P.regions then f (e.symm ⟨S, h⟩) else false
    have hF' : ∀ z ∈ G, F' (connectedComponentIn G z) = f (F z) := fun z hz => by
      simp only [F', F, dif_pos hz, dif_pos (hreg z hz)]
    have hF'R : ∀ r, F' (R r) = f r := fun r => by
      have h : R r ∈ P.regions := (e r).2
      simp only [F', dif_pos h]
      exact congrArg f (e.symm_apply_apply r)
    rw [← hF'R, ← hF'R]
    refine P.eq_of_forall_arcs F' (fun B hB => ?_) _ (e r).2 _ (e r').2
    rcases hall B hB with ⟨hBc, -⟩ | ⟨x, rfl⟩
    · obtain ⟨l, hlB⟩ : ∃ l, L l = B := ⟨eL.symm ⟨B, hB, hBc⟩, by
        simp only [L, Equiv.apply_symm_apply]⟩
      refine ⟨f (lr l), fun z hz => eventually_nhdsWithin_iff.2 ?_⟩
      have hd : f (lr l) = f (lr' l) := hf2 l
      filter_upwards [(hl l z (hlB ▸ hz)).2.2] with p hp hpG
      rw [hF' p hpG]
      rcases hp hpG with h | h
      exacts [congrArg f h, (congrArg f h).trans hd.symm]
    · refine ⟨f (region x), fun z hz => eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [(hside x).2.2 z hz] with p hp hpG
      rw [hF' p hpG]
      rcases hp hpG with h | h
      exacts [congrArg f h, (congrArg f h).trans (hf1 x)]
  have h5 : ∀ Z : ArcEnd ι ks k → ℤ, (∀ x, Z (D.pair x) = -Z x) →
      (∀ i, ∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) = 0) →
      ∃ f : Fin (Nat.card P.regions) → ℤ,
        (∀ x, f (region (ArcDiagram.rotPerm ι ks k x)) - f (region x) = Z x) ∧
        ∀ l, ((sides l).map f).IsDiag := by
    intro Z hZ hZ0
    obtain ⟨N, hN, hNj⟩ := P.exists_winding hpp harc hin hZ hZ0
    have hGA : G ⊆ P.surface \ ⋃ x, A x := fun z hz =>
      ⟨hz.1, fun h => (mem_iUnion.1 h).elim fun x hx => hz.2 ⟨A x, hA x, hx⟩⟩
    have hN' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ G → ∀ p ∈ S, ∀ q ∈ S, N p = N q :=
      fun S hS hSG => hN S hS (hSG.trans hGA)
    refine ⟨fun r => N (pt r), fun x => ?_, fun l => ?_⟩
    · obtain ⟨t, h1, h2, h3⟩ := ((hNj x).and ((hc x).and (hmem x))).exists
      dsimp only
      rw [← h2.1, ← h2.2, hval hN' _ h3.1, hval hN' _ h3.2, h1]
    · obtain ⟨z, hz⟩ := (hLc l).nonempty
      refine hloop hN' l z hz ?_
      have hclosed : IsClosed (⋃ x, A x) :=
        isClosed_iUnion_of_finite fun x => (isCompact_of_mem_arcs (hA x)).isClosed
      have hzA : z ∉ ⋃ x, A x := fun h => by
        obtain ⟨x, hx⟩ := mem_iUnion.1 h
        have h' := P.disjoint_arcs.elim_set (hL l) (hA x) z hz hx
        exact (hLc l).not_isArc _ _ (h' ▸ harc x)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_inner.sdiff hclosed) z
        ⟨subset_inner_of_isJordanCurve (hL l) (hLc l) hz, hzA⟩
      filter_upwards [ball_mem_nhds z hε] with p hp
      exact hN _ (convex_ball z ε).isPreconnected
        (fun w hw => ⟨P.inner_subset_surface (hball hw).1, (hball hw).2⟩) p hp z (mem_ball_self hε)
  have h6 : ∀ l, ∃ f : Fin (Nat.card P.regions) → ZMod 2,
      (∀ x, f (region (ArcDiagram.rotPerm ι ks k x)) = f (region x)) ∧
      sideSum f (sides l) = 1 ∧ ∀ l' ≠ l, sideSum f (sides l') = 0 := by
    intro l
    let N : ℂ → ZMod 2 := fun z => if z ∈ Jordan.inside (L l) then 1 else 0
    have hN : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (L l) → ∀ p ∈ S, ∀ q ∈ S, N p = N q := by
      intro S hS hSL p hp q hq
      have h : p ∈ Jordan.inside (L l) ↔ q ∈ Jordan.inside (L l) :=
        ⟨fun h => Jordan.subset_inside_of_isPreconnected hS hSL hp h hq,
          fun h => Jordan.subset_inside_of_isPreconnected hS hSL hq h hp⟩
      simp only [N, h]
    have hN' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ G → ∀ p ∈ S, ∀ q ∈ S, N p = N q :=
      fun S hS hSG => hN S hS (disjoint_left.2 fun z hz hzL => (hSG hz).2 ⟨L l, hL l, hzL⟩)
    refine ⟨fun r => N (pt r), fun x => ?_, ?_, fun l' hl' => ?_⟩
    · obtain ⟨t, h2, h3⟩ := ((hc x).and (hmem x)).exists
      dsimp only
      rw [← h2.1, ← h2.2, hval hN' _ h3.1, hval hN' _ h3.2]
      have hi := subset_inner_of_isJordanCurve (hL l) (hLc l)
      refine hN (range (P.point (ArcDiagram.circle x)))
        (isPreconnected_range (P.continuous_point _)) ?_ _ (mem_range_self _) _ (mem_range_self _)
      rw [P.range_point]
      exact ((P.disjoint_inner_range _).mono_left hi).symm
    · obtain ⟨z, hz⟩ := (hLc l).nonempty
      obtain ⟨p, hpG, hpi, hp⟩ := (hl l z hz).1.exists
      obtain ⟨q, hqG, hqi, hq⟩ := (hl l z hz).2.1.exists
      have h1 : N (pt (lr l)) = 1 := by
        rw [← hp, hval hN' p hpG]
        exact if_pos hpi
      have h2 : N (pt (lr' l)) = 0 := by
        rw [← hq, hval hN' q hqG]
        exact if_neg hqi
      simp only [sides, sideSum_mk, h1, h2, add_zero]
    · obtain ⟨z, hz⟩ := (hLc l').nonempty
      have hcl : IsClosed (L l) := (isCompact_of_mem_arcs (hL l)).isClosed
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z
        (disjoint_left.1 (hLi l l' hl') hz)
      have h1 := hloop hN' l' z hz (by
        filter_upwards [ball_mem_nhds z hε] with p hp
        exact hN _ (convex_ball z ε).isPreconnected (disjoint_left.2 fun w hw => hball hw) p hp z
          (mem_ball_self hε))
      simp only [sides, sideSum_mk, h1]
      exact CharTwo.add_self_eq_zero _
  have hD : D.IsRegions (Nat.card P.regions) region (fun c => F (P.point c 0)) sides :=
    ArcDiagram.isRegions_of_colourings D region _ sides (fun x => (hside x).1) ⟨hb0, hbi⟩ h4 h5 h6
  refine ⟨PlanarArcCode.mk D _ region _ sides hD, L, R, ?_⟩
  have hsub : ∀ a : ℝ, Tendsto (fun θ => θ - a) (𝓝[>] a) (𝓝[>] 0) := fun a => by
    have h : Tendsto (fun θ : ℝ => θ - a) (𝓝 a) (𝓝 0) :=
      Continuous.tendsto' (continuous_id.sub continuous_const) a 0 (sub_self a)
    refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun θ hθ => ?_⟩
    exact sub_pos.2 (mem_Ioi.1 hθ)
  have hsub' : ∀ a : ℝ, Tendsto (fun θ => a - θ) (𝓝[<] a) (𝓝[>] 0) := fun a => by
    have h : Tendsto (fun θ : ℝ => a - θ) (𝓝 a) (𝓝 0) :=
      Continuous.tendsto' (continuous_const.sub continuous_id) a 0 (sub_self a)
    refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun θ hθ => ?_⟩
    exact sub_pos.2 (mem_Iio.1 hθ)
  have hsides : ∀ l (r : Fin (Nat.card P.regions)), r ∈ s(lr l, lr' l) ↔
      (L l ∩ closure (R r)).Nonempty := fun l r => by
    refine Sym2.mem_iff.trans ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := (hLc l).nonempty
      rintro (rfl | rfl)
      · exact ⟨z, hz, mem_closure_iff_frequently.2 ((hl l z hz).1.mono fun p hp =>
          hp.2.2 ▸ hRF p hp.1)⟩
      · exact ⟨z, hz, mem_closure_iff_frequently.2 ((hl l z hz).2.1.mono fun p hp =>
          hp.2.2 ▸ hRF p hp.1)⟩
    · rintro ⟨z, hz, hzr⟩
      obtain ⟨p, hp, hp'⟩ := ((mem_closure_iff_frequently.1 hzr).and_eventually
        (hl l z hz).2.2).exists
      have h := hp' (hRG r hp)
      rwa [hFR r p hp] at h
  have houter : ∀ q : Fin k, ∀ᶠ θ in 𝓝[>] P.angle (Sum.inl q),
      P.point none θ ∈ R (region (Sum.inl q)) := fun q => by
    filter_upwards [(hsub _).eventually ((hc (Sum.inl q)).and (hmem (Sum.inl q)))] with θ hθ
    have h := hRF _ hθ.2.1
    rw [hθ.1.1] at h
    simpa [HoledDisc.sense, ArcDiagram.circle] using h
  have hhole : ∀ y : Σ i, Fin (ks i), ∀ᶠ θ in 𝓝[<] P.angle (Sum.inr y),
      P.point (some y.1) θ ∈ R (region (Sum.inr y)) := fun y => by
    filter_upwards [(hsub' _).eventually ((hc (Sum.inr y)).and (hmem (Sum.inr y)))] with θ hθ
    have h := hRF _ hθ.2.1
    rw [hθ.1.1] at h
    simpa [HoledDisc.sense, ArcDiagram.circle] using h
  refine ⟨fun x => ⟨A x, hA x, harc x⟩, ⟨fun l _ => (eL l).2, fun l _ l' _ h =>
      eL.injective (Subtype.ext h), fun B hB => ⟨eL.symm ⟨B, hB⟩, mem_univ _, ?_⟩⟩,
    ⟨fun r _ => (e r).2, fun r _ r' _ h => e.injective (Subtype.ext h), fun S hS =>
      ⟨e.symm ⟨S, hS⟩, mem_univ _, ?_⟩⟩, houter, hhole, fun i => hRF _ (P.base_mem i), hsides⟩
  · simp only [L, Equiv.apply_symm_apply]
  · simp only [R, Equiv.apply_symm_apply]

end BarNatan.ArcPicture
