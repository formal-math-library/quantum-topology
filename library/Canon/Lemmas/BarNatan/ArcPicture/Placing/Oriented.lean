/-
Placing oriented planar arc diagrams is placing their pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Oriented
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Substitution
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.UnorientedRenaming

/-!
# Placing oriented planar arc diagrams is placing their pictures

## Main definitions

* `BarNatan.OrientedArcPicture.IsPlacing`: an oriented picture is the result of placing oriented
  pictures into the holes of an oriented picture.

## Main results

* `BarNatan.OrientedPlanarArcDiagram.isSubst_mk_iff_exists_isPlacing`: an oriented planar arc
  diagram arises by placing oriented diagrams into the holes of an oriented diagram exactly when
  pictures of them do.
-/

open Set Filter Topology Jordan

noncomputable section

namespace BarNatan

variable {ι ι' : Type} {κ : ι → Type} {τ : (Σ i, κ i) ≃ ι'}

namespace ArcPicture

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ks : ι → ℕ}
  {k : ℕ} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {d : PlanarArcCode ι ks k} {e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
  {L' : ∀ i, Fin (e i).toArcDiagram.loops → Set ℂ} {R' : ∀ i, Fin (e i).regions → Set ℂ}

/-- After a marked point of a hole lies the region at the other end of its arc. -/
theorem IsNumbering.region_hole_pair (h : D.IsNumbering d L R) (y : Σ i, Fin (ks i)) :
    ∀ᶠ θ in 𝓝[>] D.angle (Sum.inr y),
      D.point (some y.1) θ ∈ R (d.region (d.toArcDiagram.pair (Sum.inr y))) := by
  obtain ⟨x, A, hA, hyx, hin⟩ := D.exists_partner (Sum.inr y)
  obtain ⟨A', hA', hyx'⟩ := h.pair (Sum.inr y)
  obtain rfl := partner_unique hA hA' hyx hyx'
  obtain ⟨_, -, S, hS, hn, -⟩ := exists_regions_arc hA hyx hin
  obtain ⟨t, ht, ht'⟩ := (hn.and (h.eventually_mem_region _)).exists
  obtain rfl := eq_of_mem_regions hS (h.regions.mapsTo (mem_univ _)) ht.2.2.2 ht'
  rw [← add_zero (D.angle _), ← map_add_left_nhdsGT, eventually_map]
  filter_upwards [hn] with t ht
  simpa [HoledDisc.sense, ArcDiagram.circle] using ht.2.1

/-- A region lies inside a closed arc if one of its points does. -/
theorem IsNumbering.subset_inside_iff_of_mem (h : D.IsNumbering d L R)
    {l : Fin d.toArcDiagram.loops} {r : Fin d.regions} {z : ℂ} (hz : z ∈ R r) :
    R r ⊆ inside (L l) ↔ z ∈ inside (L l) := by
  obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
  have hr := h.regions.mapsTo (mem_univ r)
  exact subset_inside_iff_mem hr hA hJ (subset_closure hz)
    (disjoint_left.1 (disjoint_of_mem_regions hr hA) hz)

/-- The regions of the result are numbered as a given gluing of the regions says. -/
theorem IsPlacing.exists_isNumbering (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i))
    (hw : f.toArcDiagram = (d.toArcDiagram.subst fun i => (e i).toArcDiagram).reindex τ)
    {J : PlanarArcCode.SubstRegion d e → Fin f.regions} (g : PlanarArcCode.IsGluing d e τ f J) :
    ∃ L₁ R₁, F.IsNumbering f L₁ R₁ ∧ (∀ r, R r ⊆ R₁ (J (Sum.inl r))) ∧
      ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩)) := by
  obtain ⟨f₀, hf₀⟩ := F.exists_isRecord
  have hw₀ := h.toArcDiagram_eq ⟨L, R, hd⟩ (fun i => ⟨_, _, he i⟩) hf₀
  obtain ⟨L₀, R₀, hf₀⟩ := hf₀
  obtain ⟨J₀, hJ, hJ'⟩ := h.exists_regionMap hd he hf₀
  have g₀ := h.isGluing hd he hf₀ hJ hJ'
  obtain ⟨eL, eR, h₁, h₂, h₃⟩ := g₀.exists_equiv_of_renaming g (fun _ => .refl _)
    (fun _ => .refl _) (fun _ _ => rfl) (fun _ => rfl) (by simp) fun _ _ => Iff.rfl
  have hr : f₀.IsRenaming f eL eR := by
    refine ⟨fun x => by rw [hw, hw₀], ?_, ?_, h₃⟩
    · rintro (q | ⟨c, p⟩)
      · rw [g.region_outer, g₀.region_outer, h₁]
      · rw [g.region_hole, g₀.region_hole, h₂]
        rfl
    · rintro (_ | c)
      · rw [g.base_outer, g₀.base_outer, h₁]
      · rw [g.base_hole, g₀.base_hole, h₂]
        rfl
  refine ⟨_, _, hf₀.of_isRenaming hr, fun r => ?_, fun i r => ?_⟩
  · rw [← h₁, Function.comp_apply, eR.symm_apply_apply]
    exact hJ r
  · have := h₂ i r
    rw [Equiv.refl_apply] at this
    rw [← this, Function.comp_apply, eR.symm_apply_apply]
    exact hJ' i r

end ArcPicture

namespace OrientedArcPicture

variable {ss : ι → List Bool} {s : List Bool} {ts : ∀ i, κ i → List Bool}

/-- The oriented picture `F` is the result of placing the oriented pictures `E i` into the holes of
the oriented picture `D`: it is so without the directions, the closed arcs of `D` and of the `E i`
keep their directions, and a closed arc made up of arcs of `D` and of the `E i` is directed as these
are.  Where an arc of `D` leaves a hole, the points after it on the boundary of the hole are on its
left; they lie inside the closed arc if and only if this runs counterclockwise. -/
structure IsPlacing (D : OrientedArcPicture ι ss s)
    (E : ∀ i, OrientedArcPicture (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι')
    (F : OrientedArcPicture ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s) : Prop where
  isPlacing : D.toArcPicture.IsPlacing (fun i => (E i).toArcPicture) τ F.toArcPicture
  closed_arcs : ∀ A ∈ D.arcs, A ∈ F.counterclockwise ↔ A ∈ D.counterclockwise
  closed_arcs_hole : ∀ i, ∀ A ∈ (E i).arcs,
    D.inHole i (E i).toHoledDisc '' A ∈ F.counterclockwise ↔ A ∈ (E i).counterclockwise
  closed_curves : ∀ i p, ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true → ∀ A ∈ F.arcs,
    IsJordanCurve A → D.mark (Sum.inr ⟨i, p⟩) ∈ A → (A ∈ F.counterclockwise ↔
      ∀ᶠ θ in 𝓝[>] D.angle (Sum.inr ⟨i, p⟩), D.point (some i) θ ∈ inside A)

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]
  {D : OrientedArcPicture ι ss s} {E : ∀ i, OrientedArcPicture (κ i) (ts i) (ss i)}
  {F : OrientedArcPicture ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
  {d : OrientedPlanarArcCode ι ss s} {e : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {f : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
  {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
  {L' : ∀ i, Fin (e i).toArcDiagram.loops → Set ℂ} {R' : ∀ i, Fin (e i).regions → Set ℂ}
  {L₁ : Fin f.toArcDiagram.loops → Set ℂ} {R₁ : Fin f.regions → Set ℂ}
  {J : PlanarArcCode.SubstRegion d.toPlanarArcCode (fun i => (e i).toPlanarArcCode) →
    Fin f.regions}

/-- The directions of the arcs of the result are those that the records say. -/
theorem isPlacing_iff_isLeftGluing
    (h : D.toArcPicture.IsPlacing (fun i => (E i).toArcPicture) τ F.toArcPicture)
    (hd : D.IsNumbering d.toPlanarArcCode L R)
    (hdl : ∀ l, R (d.left l) ⊆ inside (L l) ↔ L l ∈ D.counterclockwise)
    (he : ∀ i, (E i).IsNumbering (e i).toPlanarArcCode (L' i) (R' i))
    (hel : ∀ i l, R' i ((e i).left l) ⊆ inside (L' i l) ↔ L' i l ∈ (E i).counterclockwise)
    (hf : F.IsNumbering f.toPlanarArcCode L₁ R₁)
    (hfl : ∀ l, R₁ (f.left l) ⊆ inside (L₁ l) ↔ L₁ l ∈ F.counterclockwise)
    (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r)))
    (hJ' : ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩))) :
    D.IsPlacing E τ F ↔ OrientedPlanarArcCode.IsLeftGluing d e τ f J := by
  have hi i := D.isHomeomorph_inHole i (E i).toHoledDisc
  have hinj {l l'} (hl : L₁ l = L₁ l') : l = l' :=
    hf.closed_arcs.injOn (mem_univ _) (mem_univ _) hl
  -- the region on the left of a closed arc
  have hleft {l r} (hr : r ∈ f.toPlanarArcCode.sides l) {z} (hz : z ∈ R₁ r) :
      f.left l = r ↔ (L₁ l ∈ F.counterclockwise ↔ z ∈ inside (L₁ l)) := by
    rw [← hf.subset_inside_iff_of_mem hz, ← hfl]
    exact ⟨by rintro rfl; rfl, hf.side_unique (f.left_mem l) hr⟩
  have h1 {l l'} (hl : L₁ l' = L l)
      (hs : f.toPlanarArcCode.sides l' = (d.toPlanarArcCode.sides l).map fun a => J (Sum.inl a)) :
      f.left l' = J (Sum.inl (d.left l)) ↔
        (L l ∈ F.counterclockwise ↔ L l ∈ D.counterclockwise) := by
    obtain ⟨z, hz⟩ := ArcPicture.nonempty_of_mem_regions (hd.regions.mapsTo (mem_univ (d.left l)))
    rw [hleft (hs ▸ Sym2.mem_map.2 ⟨_, d.left_mem l, rfl⟩) (hJ _ hz), hl, ← hdl,
      hd.subset_inside_iff_of_mem hz]
  have h2 {i l l'} (hl : L₁ l' = D.inHole i (E i).toHoledDisc '' L' i l)
      (hs : f.toPlanarArcCode.sides l' =
        ((e i).toPlanarArcCode.sides l).map fun b => J (Sum.inr ⟨i, b⟩)) :
      f.left l' = J (Sum.inr ⟨i, (e i).left l⟩) ↔
        (D.inHole i (E i).toHoledDisc '' L' i l ∈ F.counterclockwise ↔
          L' i l ∈ (E i).counterclockwise) := by
    obtain ⟨z, hz⟩ := ArcPicture.nonempty_of_mem_regions
      ((he i).regions.mapsTo (mem_univ ((e i).left l)))
    rw [hleft (hs ▸ Sym2.mem_map.2 ⟨_, (e i).left_mem l, rfl⟩) (hJ' i _ ⟨z, hz, rfl⟩), hl, ← hel,
      (he i).subset_inside_iff_of_mem hz]
    have hin : inside (D.inHole i (E i).toHoledDisc '' L' i l) =
        D.inHole i (E i).toHoledDisc '' inside (L' i l) := inside_image ((hi i).homeomorph _) _
    rw [hin, (hi i).injective.mem_set_image]
  have h3 {i p l'} (hst : ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true)
      (hs : f.toPlanarArcCode.sides l' = s(J (Sum.inl (d.region (Sum.inr ⟨i, p⟩))),
        J (Sum.inl (d.region (d.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))) :
      f.left l' = J (Sum.inl (d.region (d.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))) ↔
        (L₁ l' ∈ F.counterclockwise ↔ ∀ᶠ θ in 𝓝[>] D.angle (Sum.inr ⟨i, p⟩),
          D.point (some i) θ ∈ inside (L₁ l')) := by
    have hn := hd.region_hole_pair ⟨i, p⟩
    obtain ⟨θ, hθ⟩ := hn.exists
    rw [hleft (hs ▸ Sym2.mem_mk_right _ _) (hJ _ hθ), ← hf.subset_inside_iff_of_mem (hJ _ hθ)]
    refine iff_congr Iff.rfl ⟨fun h' => hn.mono fun θ hθ => h' (hJ _ hθ), fun h' => ?_⟩
    obtain ⟨θ, h₁, h₂⟩ := (hn.and h').exists
    exact (hf.subset_inside_iff_of_mem (hJ _ h₁)).2 h₂
  have hmark x : D.mark x ∈ ArcPicture.seamCurve d.toArcDiagram (fun i => (e i).toArcDiagram)
      D.toArcPicture (fun i => (E i).toArcPicture) (Sum.inl x) :=
    ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt (P := D.toArcPicture) x)
  constructor
  · intro hP u r
    constructor
    · rintro ⟨l', rfl, rfl⟩
      rcases h.loop_cases hd he hf l' with ⟨l, hl⟩ | ⟨i, l, hl⟩ | ⟨i, p, hp, hl⟩
      · obtain ⟨l'', hl'', hs⟩ := h.exists_loop hd he hf hJ l
        obtain rfl := hinj (hl''.trans hl.symm)
        exact .inl ⟨l, hs.symm, ((h1 hl hs).2
          (hP.closed_arcs _ (hd.closed_arcs.mapsTo (mem_univ l)).1)).symm⟩
      · obtain ⟨l'', hl'', hs⟩ := h.exists_loop_hole hd he hf hJ' i l
        obtain rfl := hinj (hl''.trans hl.symm)
        exact .inr (.inl ⟨i, l, hs.symm, ((h2 hl hs).2
          (hP.closed_arcs_hole i _ ((he i).closed_arcs.mapsTo (mem_univ l)).1)).symm⟩)
      · obtain ⟨j, q, hr, hst⟩ := OrientedPlanarArcCode.exists_isStart_of_closed d e hp
        have hq : PlanarArcCode.OnSubstLoop d.toArcDiagram (fun i => (e i).toArcDiagram) j q :=
          fun x hx => hp x (Setoid.trans' _ (Setoid.symm' _ hr) hx)
        obtain ⟨l'', hl'', hs⟩ := h.exists_loop_seam hd he hf hJ hq
        obtain rfl := hinj (hl''.trans ((ArcPicture.seamCurve_eq hr).trans hl.symm))
        exact .inr (.inr ⟨j, q, hq, hst, hs.symm, ((h3 hst hs).2 (hP.closed_curves j q hst _
          (hf.closed_arcs.mapsTo (mem_univ l'')).1 (hf.closed_arcs.mapsTo (mem_univ l'')).2
            (hl'' ▸ hmark _))).symm⟩)
    · rintro (⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ | ⟨i, p, hp, hst, rfl, rfl⟩)
      · obtain ⟨l', hl, hs⟩ := h.exists_loop hd he hf hJ l
        exact ⟨l', hs, (h1 hl hs).2 (hP.closed_arcs _ (hd.closed_arcs.mapsTo (mem_univ l)).1)⟩
      · obtain ⟨l', hl, hs⟩ := h.exists_loop_hole hd he hf hJ' i l
        exact ⟨l', hs, (h2 hl hs).2
          (hP.closed_arcs_hole i _ ((he i).closed_arcs.mapsTo (mem_univ l)).1)⟩
      · obtain ⟨l', hl, hs⟩ := h.exists_loop_seam hd he hf hJ hp
        exact ⟨l', hs, (h3 hst hs).2 (hP.closed_curves i p hst _
          (hf.closed_arcs.mapsTo (mem_univ l')).1 (hf.closed_arcs.mapsTo (mem_univ l')).2
            (hl ▸ hmark _))⟩
  · intro hg
    have key {l u r} (hs : f.toPlanarArcCode.sides l = u)
        (hl : ∃ l, f.toPlanarArcCode.sides l = u ∧ f.left l = r) : f.left l = r := by
      obtain ⟨l', h', rfl⟩ := hl
      rw [f.toPlanarArcCode.sides_injective (hs.trans h'.symm)]
    refine ⟨h, fun A hA => ?_, fun i A hA => ?_, fun i p hst A hA hAJ hm => ?_⟩
    · by_cases hAJ : IsJordanCurve A
      · obtain ⟨l, -, rfl⟩ := hd.closed_arcs.surjOn ⟨hA, hAJ⟩
        obtain ⟨l', hl, hs⟩ := h.exists_loop hd he hf hJ l
        exact (h1 hl hs).1 (key hs ((hg _ _).2 (.inl ⟨l, rfl, rfl⟩)))
      · exact iff_of_false (fun h' => hAJ (F.counterclockwise_subset h').2)
          fun h' => hAJ (D.counterclockwise_subset h').2
    · by_cases hAJ : IsJordanCurve A
      · obtain ⟨l, -, rfl⟩ := (he i).closed_arcs.surjOn ⟨hA, hAJ⟩
        obtain ⟨l', hl, hs⟩ := h.exists_loop_hole hd he hf hJ' i l
        exact (h2 hl hs).1 (key hs ((hg _ _).2 (.inr (.inl ⟨i, l, rfl, rfl⟩))))
      · refine iff_of_false (fun h' => hAJ ?_) fun h' => hAJ ((E i).counterclockwise_subset h').2
        exact ((hi i).homeomorph _).symm_image_image A ▸
          (F.counterclockwise_subset h').2.image ((hi i).homeomorph _).symm
    · obtain ⟨l', -, rfl⟩ := hf.closed_arcs.surjOn ⟨hA, hAJ⟩
      have hz := F.disjoint_arcs.elim_set (h.arcs_eq hd.pair (fun i => (he i).pair) ▸ .inr ⟨_, rfl⟩)
        hA _ (hmark _) hm
      have hp := (ArcPicture.isJordanCurve_seamCurve_iff h.angle_eq hd.pair
        fun i => (he i).pair).1 (hz ▸ hAJ)
      obtain ⟨l'', hl, hs⟩ := h.exists_loop_seam hd he hf hJ hp
      obtain rfl := hinj (hl.trans hz)
      exact (h3 hst hs).1 (key hs ((hg _ _).2 (.inr (.inr ⟨i, p, hp, hst, rfl, rfl⟩))))

end OrientedArcPicture

/-- **Placing oriented planar arc diagrams into the holes of an oriented planar arc diagram is
placing their pictures into the holes of its picture.** -/
theorem OrientedPlanarArcDiagram.isSubst_mk_iff_exists_isPlacing [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ss : ι → List Bool} {s : List Bool} {ts : ∀ i, κ i → List Bool}
    {d : OrientedPlanarArcCode ι ss s} {e : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
    {f : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s} :
    (mk d).IsSubst (fun i => mk (e i)) τ (mk f) ↔ ∃ (P : OrientedArcPicture ι ss s)
      (Q : ∀ i, OrientedArcPicture (κ i) (ts i) (ss i))
      (R : OrientedArcPicture ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s),
        P.IsPlacing Q τ R ∧ P.IsRecord d ∧ (∀ i, (Q i).IsRecord (e i)) ∧ R.IsRecord f := by
  rw [isSubst_mk_iff]
  constructor
  · rintro ⟨hw, J, g, hl⟩
    obtain ⟨P₀, hP₀⟩ := ArcPicture.exists_picture d.toPlanarArcCode
    choose Q₀ hQ₀ using fun i => ArcPicture.exists_picture (e i).toPlanarArcCode
    obtain ⟨Q₁, R₀, hQ₁, h⟩ := P₀.exists_isotopic_isPlacing Q₀ τ
    obtain ⟨P, rfl, hP⟩ := OrientedArcPicture.exists_picture_of_isRecord hP₀
    choose Q hQQ hQ using fun i =>
      OrientedArcPicture.exists_picture_of_isRecord ((hQ₁ i).isRecord (hQ₀ i))
    obtain rfl := funext hQQ
    obtain ⟨L, R, hd, hdl⟩ := id hP
    choose L' R' he hel using id hQ
    obtain ⟨L₁, R₁, hf, hJ, hJ'⟩ := h.exists_isNumbering hd he hw g
    obtain ⟨R, rfl, hfl⟩ : ∃ R' : OrientedArcPicture ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s,
        R₀ = R'.toArcPicture ∧
          ∀ l, R₁ (f.left l) ⊆ inside (L₁ l) ↔ L₁ l ∈ R'.counterclockwise := by
      have hm : ∀ l, R₁ (f.left l) ⊆ inside (L₁ l) ↔
          L₁ l ∈ L₁ '' {l | R₁ (f.left l) ⊆ inside (L₁ l)} := by
        intro l
        constructor
        · exact fun hl => ⟨l, hl, rfl⟩
        · rintro ⟨l', hl', e⟩
          obtain rfl := hf.closed_arcs.injOn (mem_univ _) (mem_univ _) e
          exact hl'
      have hR : R₀.IsRecord f.toPlanarArcCode := ⟨L₁, R₁, hf⟩
      -- Only the closed arcs have to be directed anew, to suit the numbering at hand.
      obtain ⟨R, rfl, -⟩ := OrientedArcPicture.exists_picture_of_isRecord hR
      refine' ⟨{ toArcPicture := R.toArcPicture
                 counterclockwise := L₁ '' {l | R₁ (f.left l) ⊆ inside (L₁ l)}
                 .. }, rfl, hm⟩
      all_goals first
        | (cases R; assumption)
        | (rintro _ ⟨l, -, rfl⟩
           first
             | exact hf.closed_arcs.mapsTo (mem_univ l)
             | exact (hf.closed_arcs.mapsTo (mem_univ l)).1
             | exact (hf.closed_arcs.mapsTo (mem_univ l)).2)
    exact ⟨P, Q, R, (OrientedArcPicture.isPlacing_iff_isLeftGluing h hd hdl he hel hf hfl hJ hJ').2
      hl, hP, hQ, L₁, R₁, hf, hfl⟩
  · rintro ⟨P, Q, R, h, ⟨L, R, hd, hdl⟩, hQ, L₁, R₁, hf, hfl⟩
    choose L' R' he hel using hQ
    obtain ⟨J, hJ, hJ'⟩ := h.isPlacing.exists_regionMap hd he hf
    exact ⟨h.isPlacing.toArcDiagram_eq ⟨L, R, hd⟩ (fun i => ⟨_, _, he i⟩) ⟨_, _, hf⟩, J,
      h.isPlacing.isGluing hd he hf hJ hJ',
      (OrientedArcPicture.isPlacing_iff_isLeftGluing h.isPlacing hd hdl he hel hf hfl hJ hJ').1 h⟩

end BarNatan
