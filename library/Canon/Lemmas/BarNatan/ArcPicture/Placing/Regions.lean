/-
The regions of a picture that is put together from pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Basic
import Canon.Lemmas.BarNatan.ArcPicture.Record

/-!
# The regions of a picture that is put together from pictures

Let pictures be placed into the holes of a picture.  Every region of the result consists of regions
of the pictures, and two of these belong to one region of the result only if they are joined along
the boundaries of the holes.

## Main results

* `BarNatan.ArcPicture.IsPlacing.exists_regionMap`: every region of the pictures lies in a region of
  the result.
* `BarNatan.ArcPicture.IsPlacing.glue_regions`: which regions lie in one region of the result.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

namespace ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- A region is closed off the arcs. -/
theorem mem_of_mem_closure {P : ArcPicture ι ks k} {R : Set ℂ} (hR : R ∈ P.regions) {z : ℂ}
    (hz : z ∈ closure R) (hzA : z ∉ ⋃₀ P.arcs) : z ∈ R := by
  have hc : IsClosed P.surface := isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  have hR' := subset_of_mem_regions hR
  refine subset_of_isPreconnected hR ((isPreconnected_of_mem_regions hR).subset_closure
    (subset_insert z R) (insert_subset hz subset_closure)) (insert_subset ⟨?_, hzA⟩ hR') ?_
    (mem_insert z R)
  · exact closure_minimal (hR'.trans sdiff_subset) hc hz
  · obtain ⟨w, hw⟩ := nonempty_of_mem_regions hR
    exact ⟨w, mem_insert_of_mem _ hw, hw⟩

variable {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type} {D : ArcPicture ι ks k}
  {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
  {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

theorem IsPlacing.angle_outer (h : D.IsPlacing E τ F) (q : Fin k) :
    F.angle (Sum.inl q) = D.angle (Sum.inl q) :=
  F.injOn_point none (F.angle_mem_Ico _) (D.angle_mem_Ico _)
    ((h.mark_outer q).trans (h.point_none _).symm)

theorem IsPlacing.angle_hole (h : D.IsPlacing E τ F) (c : ι')
    (p : Fin (ls (τ.symm c).1 (τ.symm c).2)) :
    F.angle (Sum.inr ⟨c, p⟩) = (E (τ.symm c).1).angle (Sum.inr ⟨(τ.symm c).2, p⟩) :=
  F.injOn_point (some c) (F.angle_mem_Ico _) ((E _).angle_mem_Ico _)
    ((h.mark_hole c p).trans (h.point_some c _).symm)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {d : PlanarArcCode ι ks k} {e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
  {L' : ∀ i, Fin (e i).toArcDiagram.loops → Set ℂ} {R' : ∀ i, Fin (e i).regions → Set ℂ}

/-- A connected set off the arcs lies in a region with a number. -/
theorem IsNumbering.exists_subset {P : ArcPicture ι ks k} {L : Fin d.toArcDiagram.loops → Set ℂ}
    (h : P.IsNumbering d L R) {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hSX : S ⊆ P.surface \ ⋃₀ P.arcs) : ∃ r, S ⊆ R r := by
  obtain ⟨_, hR, hSR⟩ := exists_region_of_isPreconnected hS hne hSX
  obtain ⟨r, -, rfl⟩ := h.regions.surjOn hR
  exact ⟨r, hSR⟩

/-- Two regions with a common point have the same number. -/
theorem IsNumbering.eq_of_mem {P : ArcPicture ι ks k} {L : Fin d.toArcDiagram.loops → Set ℂ}
    (h : P.IsNumbering d L R) {r s : Fin d.regions} {z : ℂ} (hr : z ∈ R r) (hs : z ∈ R s) :
    r = s :=
  h.regions.injOn (mem_univ _) (mem_univ _)
    (eq_of_mem_regions (h.regions.mapsTo (mem_univ _)) (h.regions.mapsTo (mem_univ _)) hr hs)

/-- Before a marked point of the outer circle lies the region of the marked point before it. -/
theorem IsNumbering.point_mem_rotPerm {P : ArcPicture ι ks k}
    {L : Fin d.toArcDiagram.loops → Set ℂ} (h : P.IsNumbering d L R) {p : Fin k} {θ : ℝ}
    (hθ : 0 ≤ θ) (hp : θ < P.angle (Sum.inl p))
    (hfree : ∀ q, P.angle (Sum.inl q) ∉ Ico θ (P.angle (Sum.inl p))) :
    P.point none θ ∈ R (d.region (ArcDiagram.rotPerm ι ks k (Sum.inl p))) := by
  obtain ⟨q, rfl⟩ := (finRotate k).surjective p
  have hr : ArcDiagram.rotPerm ι ks k (Sum.inl (finRotate k q)) = Sum.inl q :=
    congrArg Sum.inl ((finRotate k).symm_apply_apply q)
  rw [hr]
  have hθ' : θ ≤ 2 * π := hp.le.trans (P.angle_mem _).2.le
  obtain _ | k := k
  · exact q.elim0
  by_cases hq : q = Fin.last k
  · subst hq
    rw [d.isRegions.2.2.1.1 (Fin.last k) rfl]
    rw [finRotate_last] at hp
    exact h.point_mem_base ⟨hθ, hθ'⟩
      (.inr fun r : Fin (k + 1) => hp.trans_le (P.angle_outer.monotone r.zero_le))
  · have hv := coe_finRotate_of_ne_last hq
    refine h.point_mem_outer hθ' (not_le.1 fun hle => hfree q ⟨hle, P.angle_outer ?_⟩)
      fun (r : Fin (k + 1)) hr => ?_
    · exact Fin.lt_def.2 (hv ▸ Nat.lt_succ_self _)
    · have h₁ : (q : ℕ) < r := P.angle_outer.lt_iff_lt.1 hr.1
      have h₂ : (r : ℕ) < finRotate (k + 1) q := P.angle_outer.lt_iff_lt.1 (hr.2.trans_lt hp)
      omega

namespace IsPlacing

/-- A point of the boundary of a hole off the arcs lies in two regions, one of the picture and one
of the picture in the hole, which meet at a seam. -/
theorem mem_seam (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) {i : ι} {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π))
    (hθD : ∀ p, D.angle (Sum.inr ⟨i, p⟩) ≠ θ) :
    (∃ p, D.point (some i) θ ∈ R (d.region (Sum.inr ⟨i, p⟩)) ∧
      (E i).point none θ ∈
        R' i ((e i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p)))) ∨
    D.point (some i) θ ∈ R (d.base (some i)) ∧ (E i).point none θ ∈ R' i ((e i).base none) := by
  by_cases hex : ∃ p : Fin (ks i), θ < D.angle (Sum.inr ⟨i, p⟩)
  · obtain ⟨p, hp, hmin⟩ :=
      (toFinite {p : Fin (ks i) | θ < D.angle (Sum.inr ⟨i, p⟩)}).exists_minimal hex
    have hfree : ∀ q : Fin (ks i), D.angle (Sum.inr ⟨i, q⟩) ∉ Ico θ (D.angle (Sum.inr ⟨i, p⟩)) :=
      fun q hq => ((D.angle_hole i).le_iff_le.2 (hmin (hq.1.lt_of_ne (hθD q).symm)
        ((D.angle_hole i).lt_iff_lt.1 hq.2).le)).not_gt hq.2
    refine .inl ⟨p, hd.point_mem_hole hθ.1 hp hfree, (he i).point_mem_rotPerm hθ.1 ?_ fun q => ?_⟩
    · exact h.angle_eq i p ▸ hp
    · rw [h.angle_eq, h.angle_eq]
      exact hfree q
  · have hlt (q) : D.angle (Sum.inr ⟨i, q⟩) < θ := (not_lt.1 fun hq => hex ⟨q, hq⟩).lt_of_ne (hθD q)
    exact .inr ⟨hd.point_mem_base hθ (.inl hlt), (he i).point_mem_base hθ
      (.inl fun q => (h.angle_eq i q).trans_lt (hlt q))⟩

/-- The region at a marked point of a hole and the region of the picture in the hole at the marked
point before it have a common point. -/
theorem exists_mem_seam (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (i : ι) (p : Fin (ks i)) :
    ∃ θ, D.point (some i) θ ∈ R (d.region (Sum.inr ⟨i, p⟩)) ∧
      (E i).point none θ ∈
        R' i ((e i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))) := by
  have hfree : ∀ᶠ θ in 𝓝[<] D.angle (Sum.inr ⟨i, p⟩), ∀ q : Fin (ks i),
      D.angle (Sum.inr ⟨i, q⟩) ∉ Ico θ (D.angle (Sum.inr ⟨i, p⟩)) := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : D.angle (Sum.inr ⟨i, q⟩) < D.angle (Sum.inr ⟨i, p⟩)
    · filter_upwards [Ioo_mem_nhdsLT hq] with θ hθ h' using h'.1.not_gt hθ.1
    · exact .of_forall fun θ h' => hq h'.2
  obtain ⟨θ, h₁, h₂, h₃⟩ := ((hd.region_hole ⟨i, p⟩).and
    (hfree.and (Ioo_mem_nhdsLT (D.angle_mem (Sum.inr ⟨i, p⟩)).1))).exists
  refine ⟨θ, h₁, (he i).point_mem_rotPerm h₃.1.le (h.angle_eq i p ▸ h₃.2) fun q => ?_⟩
  rw [h.angle_eq, h.angle_eq]
  exact h₂ q

/-- The point set of a region of the pictures. -/
private def part (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i))
    (R : Fin d.regions → Set ℂ) (R' : ∀ i, Fin (e i).regions → Set ℂ) :
    PlanarArcCode.SubstRegion d e → Set ℂ :=
  Sum.elim R fun y => D.inHole y.1 (E y.1).toHoledDisc '' R' y.1 y.2

/-- The regions of the pictures cover the result. -/
private theorem exists_mem_part (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) {z : ℂ} (hz : z ∈ F.surface \ ⋃₀ F.arcs) :
    ∃ x, z ∈ part D E R R' x := by
  have hz₁ := hz.1
  rw [h.surface_eq] at hz₁
  rcases hz₁ with hz₁ | hz₁
  · obtain ⟨r, hr⟩ := hd.exists_subset isPreconnected_singleton (singleton_nonempty z)
      (singleton_subset_iff.2 ⟨hz₁, fun hA => hz.2 ((h.mem_sUnion_arcs_iff hz₁).2 hA)⟩)
    exact ⟨.inl r, singleton_subset_iff.1 hr⟩
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz₁
    obtain ⟨r, hr⟩ := (he i).exists_subset isPreconnected_singleton (singleton_nonempty w)
      (singleton_subset_iff.2 ⟨hw, fun hA => hz.2 ((h.inHole_mem_sUnion_arcs_iff hw).2 hA)⟩)
    exact ⟨.inr ⟨i, r⟩, w, singleton_subset_iff.1 hr, rfl⟩

/-- The regions of the pictures are closed off the arcs. -/
private theorem mem_part_of_mem_closure (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) {z : ℂ} (hz : z ∉ ⋃₀ F.arcs)
    {x : PlanarArcCode.SubstRegion d e} (hx : z ∈ closure (part D E R R' x)) :
    z ∈ part D E R R' x := by
  rw [h.sUnion_arcs] at hz
  rcases x with r | ⟨i, r⟩
  · exact mem_of_mem_closure (hd.regions.mapsTo (mem_univ r)) hx fun hA => hz (.inl hA)
  · have hi := D.isHomeomorph_inHole i (E i).toHoledDisc
    change z ∈ closure (D.inHole i (E i).toHoledDisc '' R' i r) at hx
    rw [hi.isClosedMap.closure_image_eq_of_continuous hi.continuous] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, mem_of_mem_closure ((he i).regions.mapsTo (mem_univ r)) hw
      fun hA => hz (.inr (mem_iUnion.2 ⟨i, w, hA, rfl⟩)), rfl⟩

/-- Two regions of the pictures with a common point are joined by a seam, if they are not equal. -/
private theorem eq_of_mem_part (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) {Y : Type*}
    {g : PlanarArcCode.SubstRegion d e → Y}
    (h₁ : ∀ i p, g (Sum.inl (d.region (Sum.inr ⟨i, p⟩))) =
      g (Sum.inr ⟨i, (e i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (h₂ : ∀ i, g (Sum.inl (d.base (some i))) = g (Sum.inr ⟨i, (e i).base none⟩)) {z : ℂ}
    {x y : PlanarArcCode.SubstRegion d e} (hx : z ∈ part D E R R' x) (hy : z ∈ part D E R R' y) :
    g x = g y := by
  have key {r : Fin d.regions} {i : ι} {s : Fin (e i).regions} {w : ℂ} (hw : w ∈ R' i s)
      (hr : D.inHole i (E i).toHoledDisc w ∈ R r) : g (.inl r) = g (.inr ⟨i, s⟩) := by
    have hD := subset_of_mem_regions (hd.regions.mapsTo (mem_univ r)) hr
    have hE := subset_of_mem_regions ((he i).regions.mapsTo (mem_univ s)) hw
    have hw₁ : w ∉ ball 0 1 := fun h' => hD.1.2 (mem_iUnion.2 ⟨i, (D.inHole_mem_ball i _).2 h'⟩)
    obtain ⟨θ, hθ, rfl⟩ := (E i).exists_point_eq (c := none) (z := w) (by
      rw [(E i).range_circleMap_none]
      exact le_antisymm hE.1.1 (not_lt.1 hw₁))
    rw [D.inHole_point_none] at hr hD
    rcases h.mem_seam hd he (i := i) (Ico_subset_Icc_self hθ) (fun p hp =>
      hD.2 (hp ▸ D.exists_arc (Sum.inr ⟨i, p⟩))) with ⟨p, h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rw [hd.eq_of_mem hr h₃, (he i).eq_of_mem hw h₄, h₁]
    · rw [hd.eq_of_mem hr h₃, (he i).eq_of_mem hw h₄, h₂]
  rcases x with r | ⟨i, r⟩ <;> rcases y with s | ⟨j, s⟩
  · rw [hd.eq_of_mem hx hy]
  · obtain ⟨w, hw, rfl⟩ := hy
    exact key hw hx
  · obtain ⟨w, hw, rfl⟩ := hx
    exact (key hw hy).symm
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨w', hw', hww⟩ := hy
    have hE := subset_of_mem_regions ((he i).regions.mapsTo (mem_univ r)) hw
    have hE' := subset_of_mem_regions ((he j).regions.mapsTo (mem_univ s)) hw'
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (D.pairwise_disjoint hij) ((D.inHole_mem_closedBall i _).2 hE.1.1)
        (hww ▸ (D.inHole_mem_closedBall j _).2 hE'.1.1)
    rw [(D.isHomeomorph_inHole i _).injective hww] at hw'
    obtain rfl := (he i).eq_of_mem hw hw'
    rfl

variable [Fintype ι'] [DecidableEq ι']
  {f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {L₁ : Fin f.toArcDiagram.loops → Set ℂ} {R₁ : Fin f.regions → Set ℂ}

/-- Every region of the pictures lies in a region of the result. -/
theorem exists_regionMap (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (hf : F.IsNumbering f L₁ R₁) :
    ∃ J : PlanarArcCode.SubstRegion d e → Fin f.regions, (∀ r, R r ⊆ R₁ (J (Sum.inl r))) ∧
      ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩)) := by
  have h₁ (r) : ∃ s, R r ⊆ R₁ s := by
    have hr := hd.regions.mapsTo (mem_univ r)
    refine hf.exists_subset (isPreconnected_of_mem_regions hr) (nonempty_of_mem_regions hr)
      fun z hz => ?_
    have hz' := subset_of_mem_regions hr hz
    exact ⟨h.surface_eq ▸ .inl hz'.1, fun hA => hz'.2 ((h.mem_sUnion_arcs_iff hz'.1).1 hA)⟩
  have h₂ (x : Σ i, Fin (e i).regions) :
      ∃ s, D.inHole x.1 (E x.1).toHoledDisc '' R' x.1 x.2 ⊆ R₁ s := by
    have hr := (he x.1).regions.mapsTo (mem_univ x.2)
    refine hf.exists_subset ((isPreconnected_of_mem_regions hr).image _
      (D.isHomeomorph_inHole _ _).continuous.continuousOn) ((nonempty_of_mem_regions hr).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := subset_of_mem_regions hr hz
    exact ⟨h.surface_eq ▸ .inr (mem_iUnion.2 ⟨_, _, hz'.1, rfl⟩),
      fun hA => hz'.2 ((h.inHole_mem_sUnion_arcs_iff hz'.1).1 hA)⟩
  choose J₁ hJ₁ using h₁
  choose J₂ hJ₂ using h₂
  exact ⟨Sum.elim J₁ J₂, hJ₁, fun i r => hJ₂ ⟨i, r⟩⟩

/-- Which regions of the pictures lie in one region of the result. -/
theorem glue_regions (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (hf : F.IsNumbering f L₁ R₁)
    {J : PlanarArcCode.SubstRegion d e → Fin f.regions} (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r)))
    (hJ' : ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩))) :
    Function.Surjective J ∧
    (∀ i p, J (Sum.inl (d.region (Sum.inr ⟨i, p⟩))) =
      J (Sum.inr ⟨i, (e i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩)) ∧
    (∀ i, J (Sum.inl (d.base (some i))) = J (Sum.inr ⟨i, (e i).base none⟩)) ∧
    (∀ g : PlanarArcCode.SubstRegion d e → Bool,
      (∀ i p, g (Sum.inl (d.region (Sum.inr ⟨i, p⟩))) =
        g (Sum.inr ⟨i, (e i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩)) →
      (∀ i, g (Sum.inl (d.base (some i))) = g (Sum.inr ⟨i, (e i).base none⟩)) →
      ∀ a b, J a = J b → g a = g b) ∧
    (∀ q, f.region (Sum.inl q) = J (Sum.inl (d.region (Sum.inl q)))) ∧
    (∀ c p, f.region (Sum.inr ⟨c, p⟩) =
      J (Sum.inr ⟨(τ.symm c).1, (e (τ.symm c).1).region (Sum.inr ⟨(τ.symm c).2, p⟩)⟩)) ∧
    f.base none = J (Sum.inl (d.base none)) ∧
    ∀ c, f.base (some c) =
      J (Sum.inr ⟨(τ.symm c).1, (e (τ.symm c).1).base (some (τ.symm c).2)⟩) := by
  have seam {i : ι} {r r'} {θ : ℝ} (h₁ : D.point (some i) θ ∈ R r)
      (h₂ : (E i).point none θ ∈ R' i r') : J (Sum.inl r) = J (Sum.inr ⟨i, r'⟩) :=
    hf.eq_of_mem (hJ _ h₁) (hJ' i r' ⟨_, h₂, D.inHole_point_none i _ θ⟩)
  have hJp : ∀ x, part D E R R' x ⊆ R₁ (J x) := Sum.rec hJ fun y => hJ' y.1 y.2
  refine ⟨fun s => ?_, fun i p => ?_, fun i => seam (hd.base _) ((he i).base _),
    fun g h₁ h₂ a b hab => ?_, fun q => ?_, fun c p => ?_, ?_, fun c => ?_⟩
  · have hs := hf.regions.mapsTo (mem_univ s)
    obtain ⟨z, hz⟩ := nonempty_of_mem_regions hs
    obtain ⟨x, hx⟩ := h.exists_mem_part hd he (subset_of_mem_regions hs hz)
    exact ⟨x, hf.eq_of_mem (hJp x hx) hz⟩
  · obtain ⟨θ, h₁, h₂⟩ := h.exists_mem_seam hd he i p
    exact seam h₁ h₂
  · have hs := hf.regions.mapsTo (mem_univ (J a))
    have hne : ∀ x, (part D E R R' x).Nonempty := Sum.rec
      (fun r => nonempty_of_mem_regions (hd.regions.mapsTo (mem_univ r)))
      fun y => (nonempty_of_mem_regions ((he y.1).regions.mapsTo (mem_univ y.2))).image _
    have hcl (v : Bool) : IsClosed (⋃ x ∈ {x | g x = v}, closure (part D E R R' x)) :=
      (toFinite _).isClosed_biUnion fun _ _ => isClosed_closure
    have hcov (x) {z : ℂ} (hz : z ∈ part D E R R' x) :
        z ∈ ⋃ y ∈ {y | g y = g x}, closure (part D E R R' y) :=
      mem_iUnion₂.2 ⟨x, rfl, subset_closure hz⟩
    by_contra hgab
    obtain ⟨u, hu⟩ := hne a
    obtain ⟨v, hv⟩ := hne b
    obtain ⟨z, hz, hza, hzb⟩ := isPreconnected_closed_iff.1 (isPreconnected_of_mem_regions hs)
      _ _ (hcl (g a)) (hcl (g b)) (fun z hz => by
        obtain ⟨x, hx⟩ := h.exists_mem_part hd he (subset_of_mem_regions hs hz)
        have hx' := hcov x hx
        rcases (by decide : ∀ u v w : Bool, u ≠ v → w = u ∨ w = v) _ _ (g x) hgab with h' | h' <;>
          rw [h'] at hx'
        exacts [.inl hx', .inr hx']) ⟨u, hJp a hu, hcov a hu⟩ ⟨v, hab ▸ hJp b hv, hcov b hv⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hza
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzb
    have hzA := (subset_of_mem_regions hs hz).2
    have hxy := h.eq_of_mem_part hd he h₁ h₂ (h.mem_part_of_mem_closure hd he hzA hzx)
      (h.mem_part_of_mem_closure hd he hzA hzy)
    exact hgab (hx.symm.trans (hxy.trans hy))
  · obtain ⟨θ, h₁, h₂⟩ := ((hf.region_outer q).and
      (h.angle_outer q ▸ hd.region_outer q)).exists
    exact hf.eq_of_mem h₁ (h.point_none θ ▸ hJ _ h₂)
  · obtain ⟨θ, h₁, h₂⟩ := ((hf.region_hole ⟨c, p⟩).and
      (h.angle_hole c p ▸ (he _).region_hole ⟨_, p⟩)).exists
    exact hf.eq_of_mem h₁ (h.point_some c θ ▸ hJ' _ _ ⟨_, h₂, rfl⟩)
  · exact hf.eq_of_mem (hf.base none) (h.point_none 0 ▸ hJ _ (hd.base none))
  · exact hf.eq_of_mem (hf.base (some c)) (h.point_some c 0 ▸ hJ' _ _ ⟨_, (he _).base _, rfl⟩)

end IsPlacing

end ArcPicture

end BarNatan
