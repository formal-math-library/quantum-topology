/-
Products of functions of framed links over disjoint surfaces.
-/
import Canon.Lemmas.BareCurves.SkeinValue
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.SqrtSign

/-!
# Products of functions of framed links

A framed link over the union of two disjoint open surfaces consists of a link over the first and a
link over the second. If `g` and `h` are functions of the links over these surfaces with the
relations of the framed skein, then so is the product of their values at the two parts.

## Main definition

* `BareCurves.select L J`: the closed curves of `L` with the numbers in `J`.

## Main result

* `BareCurves.exists_isSkeinValue_prod`: the product.
-/

open Homfly Set

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F F' H : Set ℂ} {L : FramedCurves}

/-- The closed curves of `L` with the numbers in `J`. -/
def select (L : FramedCurves) (J : Finset (Fin L.2.1)) : FramedCurves :=
  ⟨0, J.card, fun i => (i.elim0, i.elim0), fun i => L.2.2.2 (J.orderEmbOfFin rfl i)⟩

/-- The selected curves are a framed link over `F` if they lie over `F`. -/
theorem isSurfaceTangle_select (hF : IsOpen F) (hL : IsSurfaceTangle H ∅ ∅ L)
    {J : Finset (Fin L.2.1)} (hJ : ∀ j ∈ J, ∀ t, shadow ((L.2.2.2 j).1 t) ∈ F) :
    IsSurfaceTangle F ∅ ∅ (select L J) := by
  refine ⟨fun i => i.elim0, fun i => hL.2.1 _, fun i => i.elim0, fun i i' t ht t' ht' h => ?_,
    fun i => i.elim0, fun i => i.elim0,
    fun i t => by
      rw [thickening, hF.interior_eq]
      exact hJ _ (J.orderEmbOfFin_mem rfl i) t,
    by simp [select], by simp [select], fun i => i.elim0⟩
  obtain ⟨h1, h2⟩ := hL.2.2.2.1 _ _ t ht t' ht' h
  exact ⟨(J.orderEmbOfFin rfl).injective h1, h2⟩

/-- If the selected curves are those over `F`, then their framed points are those over `F`. -/
theorem points_select (hF : IsOpen F) (hL : IsSurfaceTangle H ∅ ∅ L) {J : Finset (Fin L.2.1)}
    (hJ : ∀ j t, shadow ((L.2.2.2 j).1 t) ∈ F ↔ j ∈ J) :
    (select L J).points = L.points ∩ {q | shadow q.1 ∈ F} := by
  ext q
  rw [mem_inter_iff, hL.mem_points_iff,
    (isSurfaceTangle_select hF hL fun j hj t => (hJ j t).2 hj).mem_points_iff]
  constructor
  · rintro ⟨i, t, a, e, b, ha, he, rfl⟩
    exact ⟨⟨_, t, a, e, b, ha, he, rfl⟩, (hJ _ t).2 (J.orderEmbOfFin_mem rfl i)⟩
  · rintro ⟨⟨j, t, a, e, b, ha, he, rfl⟩, hq⟩
    obtain ⟨i, rfl⟩ : j ∈ range (J.orderEmbOfFin rfl) := by
      rw [J.range_orderEmbOfFin]
      exact (hJ j t).1 hq
    exact ⟨i, t, a, e, b, ha, he, rfl⟩

/-- In a family of curves over two disjoint surfaces the same curves are always over `F`. -/
theorem exists_forall_mem_iff (hF : IsOpen F) (hF' : IsOpen F') (hd : Disjoint F F') {n : ℕ}
    {c : ℝ → Fin n → ℝ → R3} (hc : ∀ j, Continuous fun p : ℝ × ℝ => c p.1 j p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, shadow (c u j t) ∈ F ∪ F') :
    ∃ J : Finset (Fin n), ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, shadow (c u j t) ∈ F ↔ j ∈ J := by
  classical
  refine ⟨Finset.univ.filter fun j => shadow (c 0 j 0) ∈ F, fun u hu j t => ?_⟩
  rw [Finset.mem_filter_univ]
  set S := (fun p : ℝ × ℝ => shadow (c p.1 j p.2)) '' Icc (0 : ℝ) 1 ×ˢ univ
  have hs : IsPreconnected S := (isPreconnected_Icc.prod isPreconnected_univ).image _
    (SkeinCount.contDiff_shadow (n := 0).continuous.comp (hc j)).continuousOn
  have hm : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → shadow (c p.1 j p.2) ∈ S := fun p hp =>
    ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
  have key : ∀ p q : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 →
      shadow (c p.1 j p.2) ∈ F → shadow (c q.1 j q.2) ∈ F := fun p q hp hq hF0 =>
    hs.subset_left_of_subset_union hF hF' hd (image_subset_iff.2 fun p hp => h _ hp.1 _ _)
      ⟨_, hm p hp, hF0⟩ (hm q hq)
  exact ⟨key (u, t) (0, 0) hu (by simp), key (0, 0) (u, t) (by simp) hu⟩

/-- The part of a link over `F`. -/
theorem exists_over (hF : IsOpen F) (hF' : IsOpen F') (hd : Disjoint F F') (hH : H ⊆ F ∪ F')
    (E : ClosedLink H) :
    ∃ D : ClosedLink F, D.1.points = E.1.points ∩ {q | shadow q.1 ∈ F} := by
  obtain ⟨J, hJ⟩ := exists_forall_mem_iff hF hF' hd (c := fun _ j => (E.1.2.2.2 j).1)
    (fun j => (E.2.2.1 j).1.continuous.comp continuous_snd)
    fun u _ j t => hH (interior_subset (E.2.2.2.2.2.2.2.1 j t))
  exact ⟨⟨_, isSurfaceTangle_select hF E.2 fun j hj t => (hJ 0 (by simp) j t).2 hj⟩,
    points_select hF E.2 (hJ 0 (by simp))⟩

/-- The parts over `F` of isotopic links are isotopic. -/
theorem isotopic_over (hF : IsOpen F) (hF' : IsOpen F') (hd : Disjoint F F') (hH : H ⊆ F ∪ F')
    {E E' : ClosedLink H} (h : FramedCurves.Isotopic _ E E') {D D' : ClosedLink F}
    (hD : D.1.points = E.1.points ∩ {q | shadow q.1 ∈ F})
    (hD' : D'.1.points = E'.1.points ∩ {q | shadow q.1 ∈ F}) :
    FramedCurves.Isotopic _ D D' := by
  obtain ⟨m, n, a, af, c, cf, ha, hc, hadm, h0, h1⟩ := h
  obtain ⟨J, hJ⟩ := exists_forall_mem_iff hF hF' hd (fun j => (hc j).1.continuous)
    fun u hu j t => hH (interior_subset ((hadm u hu).2.2.2.2.2.2.1 j t))
  refine ⟨0, J.card, fun _ i => i.elim0, fun _ i => i.elim0,
    fun u i => c u (J.orderEmbOfFin rfl i), fun u i => cf u (J.orderEmbOfFin rfl i),
    fun i => i.elim0, fun i => hc _, fun u hu => ?_, ?_, ?_⟩
  · exact isSurfaceTangle_select hF (hadm u hu) fun j hj t => (hJ u hu j t).2 hj
  · exact (points_select hF (hadm 0 (by simp)) (hJ 0 (by simp))).trans (by rw [h0, hD])
  · exact (points_select hF (hadm 1 (by simp)) (hJ 1 (by simp))).trans (by rw [h1, hD'])

variable {φ : R3 → R3} {T T' : ClosedLink H} {D D' : ClosedLink F}

/-- A cube over two disjoint surfaces lies over one of them. -/
theorem isChartIn_or (hF : IsOpen F) (hF' : IsOpen F') (hd : Disjoint F F') (hH : H ⊆ F ∪ F')
    (hφ : IsChartIn (thickening H) φ) :
    IsChartIn (thickening F) φ ∨ IsChartIn (thickening F') φ := by
  have hs : ∀ G : Set ℂ, IsOpen G → IsOpen (shadow ⁻¹' G) := fun G hG =>
    hG.preimage (SkeinCount.contDiff_shadow (n := 0)).continuous
  have h := (Skein.convex_standardBall.isPreconnected.image φ
    hφ.1.1.continuous.continuousOn).subset_or_subset (hs F hF) (hs F' hF') (hd.preimage _)
    fun p hp => hH (interior_subset (hφ.2 hp))
  rw [thickening, thickening, hF.interior_eq, hF'.interior_eq]
  exact h.imp (⟨hφ.1, ·⟩) (⟨hφ.1, ·⟩)

/-- The framed points of a link over `F` lie over `F`. -/
theorem shadow_mem {q : R3 × R3 × R3} (hq : q ∈ D.1.points) : shadow q.1 ∈ F := by
  obtain ⟨j, t, _, _, _, -, -, rfl⟩ := D.2.mem_points_iff.1 hq
  exact interior_subset (D.2.2.2.2.2.2.2.1 j t)

/-- In a cube over `F` one sees the part of a link over `F`. -/
theorem showsPicture_over (hφ : IsChartIn (thickening F) φ) {P : Set (R3 × R3 × R3)}
    (hD : D.1.points = T.1.points ∩ {q | shadow q.1 ∈ F}) (h : ShowsPicture φ P T) :
    ShowsPicture φ P D := by
  rw [ShowsPicture, hD, ← h]
  ext q
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, show shadow q.1 ∈ F from interior_subset (hφ.2 h.2)⟩, h.2⟩⟩

/-- If two links agree outside a cube, then so do their parts over `F`. -/
theorem agreeOff_over (hD : D.1.points = T.1.points ∩ {q | shadow q.1 ∈ F})
    (hD' : D'.1.points = T'.1.points ∩ {q | shadow q.1 ∈ F}) (h : AgreeOff φ T T') :
    AgreeOff φ D D' := by
  rw [AgreeOff, hD, hD', inter_sdiff_right_comm, h, ← inter_sdiff_right_comm]

/-- If two links agree outside a cube over `F'`, then their parts over `F` are the same. -/
theorem points_eq_over (hd : Disjoint F F') (hφ : IsChartIn (thickening F') φ)
    (hD : D.1.points = T.1.points ∩ {q | shadow q.1 ∈ F})
    (hD' : D'.1.points = T'.1.points ∩ {q | shadow q.1 ∈ F}) (h : AgreeOff φ T T') :
    D.1.points = D'.1.points := by
  have h1 := agreeOff_over hD hD' h
  have h2 : ∀ D : ClosedLink F, D.1.points \ Prod.fst ⁻¹' (φ '' Skein.standardBall) = D.1.points :=
    fun D => sdiff_eq_left.2 (disjoint_left.2 fun q hq hq' =>
      disjoint_left.1 hd (shadow_mem hq) (interior_subset (hφ.2 hq')))
  rwa [AgreeOff, h2, h2] at h1

open Classical in
/-- **The product of a function of links over `F` and one of links over `F'`.** -/
theorem exists_isSkeinValue_prod (hF : IsOpen F) (hF' : IsOpen F') (hd : Disjoint F F')
    {ι ι' R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {part : EuclideanSpace ℝ (Fin 3) → ι} {part' : EuclideanSpace ℝ (Fin 3) → ι'} {a : ι → Rˣ}
    {a' : ι' → Rˣ} {z : R} {g : ClosedLink F → R} {h : ClosedLink F' → V}
    (hg : IsSkeinValue part a z g) (hh : IsSkeinValue part' a' z h) :
    ∃ Φ : ClosedLink (F ∪ F') → V,
      IsSkeinValue (fun p => if shadow p ∈ F then Sum.inl (part p) else Sum.inr (part' p))
        (Sum.elim a a') z Φ ∧
      ∀ (D : ClosedLink F) (D' : ClosedLink F') (E : ClosedLink (F ∪ F')),
        E.1.points = D.1.points ∪ D'.1.points → Φ E = g D • h D' := by
  have hH : F ∪ F' ⊆ F' ∪ F := (union_comm F F').subset
  choose p hp using exists_over hF hF' hd subset_rfl
  choose p' hp' using exists_over hF' hF hd.symm hH
  have eg : ∀ {D D' : ClosedLink F}, D.1.points = D'.1.points → g D = g D' := fun h =>
    hg.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _ h)
  have eh : ∀ {D D' : ClosedLink F'}, D.1.points = D'.1.points → h D = h D' := fun h =>
    hh.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _ h)
  have hi : ∀ {φ : R3 → R3}, IsChartIn (thickening F) φ → shadow (φ 0) ∈ F := fun hφ =>
    interior_subset (hφ.2 (mem_image_of_mem _ Skein.zero_mem_standardBall))
  have hi' : ∀ {φ : R3 → R3}, IsChartIn (thickening F') φ → shadow (φ 0) ∉ F := fun hφ h =>
    disjoint_left.1 hd h
      (interior_subset (hφ.2 (mem_image_of_mem _ Skein.zero_mem_standardBall)))
  refine ⟨fun E => g (p E) • h (p' E), ⟨⟨fun E E' hE => ?_, fun φ T T' hφ h₁ h₂ hT => ?_⟩,
    fun φ Tp Tm Tz hφ hp₁ hm₁ hz₁ hm hz => ?_, fun φ T T' hφ h₁ h₂ hT => ?_⟩, fun D D' E hE => ?_⟩
  · rw [hg.isotopic _ _ (isotopic_over hF hF' hd subset_rfl hE (hp E) (hp E')),
      hh.isotopic _ _ (isotopic_over hF' hF hd.symm hH hE (hp' E) (hp' E'))]
  · obtain h1 | h1 := isChartIn_or hF hF' hd subset_rfl hφ
    · rw [if_pos (hi h1), eh (points_eq_over hd.symm h1 (hp' T) (hp' T') hT),
        hg.curl φ _ _ h1 (showsPicture_over h1 (hp T) h₁) (showsPicture_over h1 (hp T') h₂)
          (agreeOff_over (hp T) (hp T') hT), smul_assoc, Sum.elim_inl]
    · rw [if_neg (hi' h1), eg (points_eq_over hd h1 (hp T) (hp T') hT),
        hh.curl φ _ _ h1 (showsPicture_over h1 (hp' T) h₁) (showsPicture_over h1 (hp' T') h₂)
          (agreeOff_over (hp' T) (hp' T') hT), smul_comm, Sum.elim_inr]
  · obtain h1 | h1 := isChartIn_or hF hF' hd subset_rfl hφ
    · rw [eh (points_eq_over hd.symm h1 (hp' Tp) (hp' Tz) hz),
        eh (points_eq_over hd.symm h1 (hp' Tm) (hp' Tz) (hm.symm.trans hz)), ← sub_smul,
        hg.crossing φ _ _ _ h1 (showsPicture_over h1 (hp Tp) hp₁)
          (showsPicture_over h1 (hp Tm) hm₁) (showsPicture_over h1 (hp Tz) hz₁)
          (agreeOff_over (hp Tp) (hp Tm) hm) (agreeOff_over (hp Tp) (hp Tz) hz), smul_assoc]
    · rw [eg (points_eq_over hd h1 (hp Tp) (hp Tz) hz),
        eg (points_eq_over hd h1 (hp Tm) (hp Tz) (hm.symm.trans hz)), ← smul_sub,
        hh.crossing φ _ _ _ h1 (showsPicture_over h1 (hp' Tp) hp₁)
          (showsPicture_over h1 (hp' Tm) hm₁) (showsPicture_over h1 (hp' Tz) hz₁)
          (agreeOff_over (hp' Tp) (hp' Tm) hm) (agreeOff_over (hp' Tp) (hp' Tz) hz), smul_comm]
  · obtain h1 | h1 := isChartIn_or hF hF' hd subset_rfl hφ
    · rw [if_pos (hi h1), eh (points_eq_over hd.symm h1 (hp' T) (hp' T') hT), ← smul_assoc,
        hg.circle φ _ _ h1 (showsPicture_over h1 (hp T) h₁) (showsPicture_over h1 (hp T') h₂)
          (agreeOff_over (hp T) (hp T') hT), smul_assoc, Sum.elim_inl]
    · rw [if_neg (hi' h1), eg (points_eq_over hd h1 (hp T) (hp T') hT), smul_comm,
        hh.circle φ _ _ h1 (showsPicture_over h1 (hp' T) h₁) (showsPicture_over h1 (hp' T') h₂)
          (agreeOff_over (hp' T) (hp' T') hT), smul_comm, Sum.elim_inr]
  · have h1 : (p E).1.points = D.1.points := by
      rw [hp, hE]
      ext q
      exact ⟨fun h => h.1.resolve_right fun h' => disjoint_left.1 hd h.2 (shadow_mem h'),
        fun h => ⟨Or.inl h, shadow_mem h⟩⟩
    have h2 : (p' E).1.points = D'.1.points := by
      rw [hp', hE]
      ext q
      exact ⟨fun h => h.1.resolve_left fun h' => disjoint_left.1 hd (shadow_mem h') h.2,
        fun h => ⟨Or.inr h, shadow_mem h⟩⟩
    exact congrArg₂ (· • ·) (eg h1) (eh h2)

end BareCurves
