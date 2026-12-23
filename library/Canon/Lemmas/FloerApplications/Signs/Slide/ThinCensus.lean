/-
The positions, windows and census of the generators of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandJump
import Canon.Lemmas.FloerApplications.Signs.Slide.Generators
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# The census of a thin slide

The generators after a thin slide are translates of those before it and pairs.  Each end of a
pair sits in the windows of the position of the pair, and the positions tell the pairs apart.  On
the slid circle the translates lie left of the middle of the band and the copies right of it: the
census of an end is zero for a translated generator and one for the end of a pair, and it is zero
where the slid circle meets the circles before the slide.

## Main results

* `FarFloer.Signs.IsThinTranslates.isSlideCrossing`: the crossings of a thin slide.
* `FarFloer.Signs.windowCount_of_mem_core`: the census on the circles before the slide.
* `FarFloer.Signs.exists_thinPairs`: the generators with angles, windows and census.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

section Windows

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b : Fin d → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- A crossing is on the circle of its window. -/
theorem IsWindowData.circ_eq (hfar : IsWindowData a b Q K circ lo hi ch q) (ha : IsCurveFamily a)
    {p : S} (hp : p ∈ circleSet a ∩ circleSet b) {k : Fin d} (hk : p ∈ range (a k)) :
    circ p = k := by
  obtain ⟨-, θ, -, hθ⟩ := hfar.window p hp
  exact by_contra fun hne => disjoint_left.1 (ha.disjoint hne) ⟨_, hθ⟩ hk

/-- **The windows tell the crossings apart.**  Only the crossing itself counts in its window. -/
theorem IsWindowData.eq_of_windowCount (hfar : IsWindowData a b Q K circ lo hi ch q)
    (ha : IsCurveFamily a) {p p' : S} (hp : p ∈ circleSet a ∩ circleSet b)
    (hp' : p' ∈ circleSet a ∩ circleSet b) {k : Fin d} {t t' : ℝ}
    (ht : a k (Circle.exp t) = p) (ht' : a k (Circle.exp t') = p')
    (h : windowCount (lo p) (hi p) t' = windowCount (lo p) (hi p) t) : p' = p := by
  have hk : circ p = k := hfar.circ_eq ha hp ⟨_, ht⟩
  have hk' : circ p' = k := hfar.circ_eq ha hp' ⟨_, ht'⟩
  obtain ⟨hlen, θ, hθ, hpθ⟩ := hfar.window p hp
  obtain ⟨-, θ', hθ', hpθ'⟩ := hfar.window p' hp'
  rw [hk] at hpθ; rw [hk'] at hpθ'
  have he : Circle.exp t = Circle.exp θ := ha.injective k (ht.trans hpθ.symm)
  have he' : Circle.exp t' = Circle.exp θ' := ha.injective k (ht'.trans hpθ'.symm)
  rw [windowCount_eq_of_exp_eq he, windowCount_eq_of_exp_eq he',
    windowCount_eq_one hlen ⟨hθ.1.le, hθ.2⟩] at h
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos (lo p) θ'
  have hex : Circle.exp (toIcoMod Real.two_pi_pos (lo p) θ') = Circle.exp θ' := by
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos (lo p) θ', zsmul_eq_mul,
      Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  rw [← windowCount_eq_of_exp_eq hex] at h
  rcases lt_or_ge (toIcoMod Real.two_pi_pos (lo p) θ') (hi p) with hlt | hge
  · exact hfar.separated p' hp' p hp (hk'.trans hk.symm) θ' (Ioo_subset_Icc_self hθ') _
      ⟨hmod.1, hlt.le⟩ hex.symm
  · rw [windowCount_eq_zero (hθ.1.trans hθ.2).le ⟨hge, hmod.2⟩] at h
    exact absurd h zero_ne_one

end Windows

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}
  {a : Fin d → Circle → S} {Q Kw : Set S} {circ : S → Fin d}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S} {W : S → Set S}
  {T T' : S → S}

/-- **The crossings of a thin slide** are translates and copies as `IsSlideCrossing` asks. -/
theorem IsThinTranslates.isSlideCrossing (H : IsThinTranslates B ν η a Kw circ lo hi W T T')
    (ha : IsCurveFamily a) (hb : IsCurveFamily B.coreCurve) :
    IsSlideCrossing (range ∘ a) (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) B.kept B.slid
      T T' where
  disjoint_lower := ha.disjoint
  disjoint_old := hb.disjoint
  disjoint_new := H.isCurveFamily.disjoint
  ne := B.kept_ne
  bijOn i hi j := by
    have hsub : range (a j) ⊆ circleSet a := subset_iUnion (fun j => range (a j)) j
    have hsub' : range (B.coreCurve i) ⊆ circleSet B.coreCurve :=
      subset_iUnion (fun i => range (B.coreCurve i)) i
    refine ⟨fun p hp => ⟨((H.near p ⟨hsub hp.1, hsub' hp.2⟩).2 j).1 hp.1,
      ((H.bijOn i hi).mapsTo ⟨hsub hp.1, hp.2⟩).2⟩,
      (H.bijOn i hi).injOn.mono (inter_subset_inter_left _ hsub), fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := (H.bijOn i hi).surjOn ⟨hsub hx.1, hx.2⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp.1
    obtain rfl : l = j := by_contra fun hne => disjoint_left.1 (ha.disjoint hne)
      (((H.near p ⟨hp.1, hsub' hp.2⟩).2 l).1 hl) hx.1
    exact ⟨p, ⟨hl, hp.2⟩, rfl⟩
  slid_eq j := by
    have hsub : range (a j) ⊆ circleSet a := subset_iUnion (fun j => range (a j)) j
    ext x
    constructor
    · intro hx
      rcases H.inter_slid.subset ⟨hsub hx.1, hx.2⟩ with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hp.1
        obtain rfl : l = j := by_contra fun hne => disjoint_left.1 (ha.disjoint hne)
          (((H.near p ⟨hp.1, mem_iUnion.2 ⟨_, hp.2⟩⟩).2 l).1 hl) hx.1
        exact Or.inl ⟨p, ⟨hl, hp.2⟩, rfl⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hp.1
        obtain rfl : l = j := by_contra fun hne => disjoint_left.1 (ha.disjoint hne)
          (((H.near' p hp).2 l).1 hl) hx.1
        exact Or.inr ⟨p, ⟨hl, hp.2⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨((H.near p ⟨hsub hp.1, mem_iUnion.2 ⟨_, hp.2⟩⟩).2 j).1 hp.1,
          (H.inter_slid.superset (Or.inl ⟨p, ⟨hsub hp.1, hp.2⟩, rfl⟩)).2⟩
      · exact ⟨((H.near' p ⟨hsub hp.1, hp.2⟩).2 j).1 hp.1,
          (H.inter_slid.superset (Or.inr ⟨p, ⟨hsub hp.1, hp.2⟩, rfl⟩)).2⟩
  injOn j := H.injOn.mono (inter_subset_inter (subset_iUnion (fun j => range (a j)) j)
    (subset_iUnion (fun i => range (B.coreCurve i)) B.slid))
  injOn_copy j := H.injOn'.mono (inter_subset_inter_left _
    (subset_iUnion (fun j => range (a j)) j))
  disjoint_copy j := H.disjoint_copy.mono
    (image_mono (inter_subset_inter_left _ (subset_iUnion (fun j => range (a j)) j)))
    (image_mono (inter_subset_inter_left _ (subset_iUnion (fun j => range (a j)) j)))

/-- A point of the window on the thin slid circle is read by the thin curve. -/
theorem thinCurve_eq_of_chart (P : IsThinParam B ν η) {z : ℂ} (hz : z ∈ B.window) {t : ℝ}
    (he : B.chart z = thinFamily B ν η B.slid (Circle.exp t)) :
    thinCurve B ν η (Circle.exp t) = z := by
  rw [thinFamily_slid, comp_apply] at he
  refine B.isDisc.injOn (B.window_subset ?_) (B.window_subset hz) he.symm
  refine P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩ ?_
  simp [thinCurve, movingProfile, profileMap]

/-- **The census on the circles before the slide is zero**: the slid circle meets them left of the
middle of the band only. -/
theorem windowCount_of_mem_core (P : IsThinParam B ν η) {t : ℝ}
    (h : thinFamily B ν η B.slid (Circle.exp t) ∈ circleSet B.coreCurve) :
    windowCount (-bandAngle B η) (bandAngle B η) t = 0 := by
  refine (windowCount_bandAngle P t).2 ?_
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  set z := thinCurve B ν η (Circle.exp t)
  obtain ⟨hzI, him⟩ := (mem_range_profileCurve_iff (show B.shape.oldLeft + η < B.shape.keptRight + η
    by linarith) (fun x _ => P.slidProfile_pos x) z).1 ⟨_, rfl⟩
  have hzw : z ∈ B.window := by
    refine P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩ ?_
    simp [z, thinCurve, movingProfile, profileMap]
  rw [thinFamily_slid, comp_apply] at h
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  rw [B.range_coreCurve] at hl
  -- on a round core in the window the curve satisfies its equation
  have round : ∀ {p r : ℝ}, p < r → range (roundCurve p r) ⊆ B.window →
      B.chart z ∈ B.chart '' roundCircle p r → (z.re - p) * (z.re - r) + z.im ^ 2 = 0 := by
    rintro p r hpr hsub ⟨w, hw, he⟩
    rw [← range_roundCurve hpr] at hw
    rw [B.isDisc.injOn (B.window_subset (hsub hw)) (B.window_subset hzw) he,
      range_roundCurve hpr] at hw
    exact (roundForm_eq _ _ z).symm.trans hw
  by_cases hls : l = B.slid
  · subst hls
    rw [B.shell_slid, range_roundBand_core _ B.shape.old_lt hδ] at hl
    have := (mem_Icc_of_form_nonpos B.shape.old_lt.le (round B.shape.old_lt
      (B.range_roundCurve_subset_window B.shape.old_lt
        (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩))) hl).le).2
    unfold bandMid
    linarith
  by_cases hlk : l = B.kept
  · subst hlk
    rw [B.shell_kept, range_roundBand_core _ B.shape.kept_lt hδ] at hl
    have he := round B.shape.kept_lt (B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)) hl
    have := P.lt_slid_of_kept (show B.shape.keptLeft - η < B.shape.keptLeft by linarith) le_rfl
      (show B.shape.keptRight < B.shape.keptRight + η by linarith)
      (mem_Icc_of_form_nonpos B.shape.kept_lt.le he.le)
    rw [← him] at this
    linarith
  obtain ⟨θ, hθ⟩ := hl
  exact absurd ⟨z, hzw, hθ.symm⟩ (B.shell_window l hlk hls (θ, 0) (by simp))

/-- **The generators of a thin slide with their census.**  They are the translated generators and
pairs; their ends have angles in the windows of the positions, which tell them apart, and on the
slid circle census zero for the translated generators and one for the pairs. -/
theorem exists_thinPairs (P : IsThinParam B ν η) (ha : IsCurveFamily a)
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (hfar : IsWindowData a B.coreCurve Q Kw circ lo hi ch q)
    (H : IsThinTranslates B ν η a Kw circ lo hi W T T') (before : S → S → Prop)
    (htri : ∀ u ∈ circleSet a ∩ range (B.coreCurve B.kept),
      ∀ v ∈ circleSet a ∩ range (B.coreCurve B.kept), u ≠ v → (before u v ↔ ¬ before v u)) :
    ∃ (E : Type) (_ : Finite E)
      (pos : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ E → Fin d → S)
      (j₀ j₁ : E → Fin d)
      (e : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ (E ⊕ E) ≃
        ↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η)))
      (par par' : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ E → Fin d → ℝ),
      Finite ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ∧
      (∀ i j, pos i j ∈ range (a j) ∩ circleSet B.coreCurve) ∧
      (∀ x, SymmetricProductSpace.mk (pos (.inl x)) = x.1) ∧
      (∀ m, j₀ m ≠ j₁ m ∧ pos (.inr m) (j₀ m) ∈ range (B.coreCurve B.kept) ∧
        pos (.inr m) (j₁ m) ∈ range (B.coreCurve B.kept) ∧
        before (pos (.inr m) (j₀ m)) (pos (.inr m) (j₁ m))) ∧
      (∀ x, (e (.inl x)).1 = SymmetricProductSpace.mk (T ∘ pos (.inl x))) ∧
      (∀ m, (e (.inr (.inl m))).1 = SymmetricProductSpace.mk
        (update (T ∘ pos (.inr m)) (j₀ m) (T' (pos (.inr m) (j₀ m))))) ∧
      (∀ m, (e (.inr (.inr m))).1 = SymmetricProductSpace.mk
        (update (T ∘ pos (.inr m)) (j₁ m) (T' (pos (.inr m) (j₁ m))))) ∧
      (∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par i k))) =
        Sum.elim Subtype.val (fun m => (e (.inr (.inl m))).1) i) ∧
      (∀ i, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' i k))) =
        (e (Sum.map id Sum.inr i)).1) ∧
      (∀ i, ∀ p ∈ circleSet a ∩ circleSet B.coreCurve,
        windowCount (lo p) (hi p) (par' i (circ p)) = windowCount (lo p) (hi p) (par i (circ p))) ∧
      (∀ i i', (∀ p ∈ circleSet a ∩ circleSet B.coreCurve,
        windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par i' (circ p))) →
          i = i') ∧
      (∀ m, ∀ t : Fin d → ℝ,
        SymmetricProductSpace.mk (fun k => thinFamily B ν η k (Circle.exp (t k))) =
          (e (.inr (.inl m))).1 →
        windowCount (-bandAngle B η) (bandAngle B η) (t B.slid) = 1) ∧
      ∀ i, ∀ t : Fin d → ℝ,
        SymmetricProductSpace.mk (fun k => thinFamily B ν η k (Circle.exp (t k))) =
          (e (Sum.map id Sum.inr i)).1 →
        windowCount (-bandAngle B η) (bandAngle B η) (t B.slid) =
          Sum.elim (fun _ => 0) (fun _ => 1) i := by
  have hfin : ((⋃ j, range (a j)) ∩ ⋃ i, range (B.coreCurve i)).Finite :=
    finite_curves_inter ha hb hab
  obtain ⟨E, hE, pos, j₀, j₁, e, hX, hinjpos, hpos, hposx, hpair, hel, her₀, her₁⟩ :=
    exists_slideGeneratorEquiv (H.isSlideCrossing ha hb) hfin before htri
  have hcross : ∀ i j, pos i j ∈ circleSet a ∩ circleSet B.coreCurve := fun i j =>
    ⟨mem_iUnion.2 ⟨j, (hpos i j).1⟩, (hpos i j).2⟩
  have hT : ∀ i j, T (pos i j) ∈ range (a j) := fun i j =>
    ((H.near _ (hcross i j)).2 j).1 (hpos i j).1
  -- the two ends of each
  set sp : _ → Fin d → S := Sum.elim (fun x => pos (.inl x))
    fun m => update (T ∘ pos (.inr m)) (j₀ m) (T' (pos (.inr m) (j₀ m))) with hsp
  set tp : _ → Fin d → S := Sum.elim (fun x => T ∘ pos (.inl x))
    fun m => update (T ∘ pos (.inr m)) (j₁ m) (T' (pos (.inr m) (j₁ m))) with htp
  set θ : (↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ E) → Fin d → ℝ := fun i j =>
    Classical.choose (Circle.exp_surjective (hpos i j).1.choose) with hθdef
  have hθ : ∀ i j, a j (Circle.exp (θ i j)) = pos i j := fun i j => by
    rw [hθdef, Classical.choose_spec (Circle.exp_surjective (hpos i j).1.choose)]
    exact (hpos i j).1.choose_spec
  -- an end at `pos i j` or next to it is in the same windows
  have next_ : ∀ i j (x : S), x = pos i j ∨ x = T (pos i j) ∨
      (pos i j ∈ range (B.coreCurve B.kept) ∧ x = T' (pos i j)) →
      ∃ s, a j (Circle.exp s) = x ∧ ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, circ p = j →
        windowCount (lo p) (hi p) s = windowCount (lo p) (hi p) (θ i j) := by
    intro i j x hx
    rcases hx with rfl | rfl | ⟨hk, rfl⟩
    · exact ⟨θ i j, hθ i j, fun _ _ _ => rfl⟩
    · obtain ⟨u, hu⟩ := hT i j
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨s, hu, ((H.near _ (hcross i j)).2 j).2 _ _ (hθ i j) hu⟩
    · have hk' : pos i j ∈ circleSet a ∩ range (B.coreCurve B.kept) := ⟨(hcross i j).1, hk⟩
      obtain ⟨u, hu⟩ := ((H.near' _ hk').2 j).1 (hpos i j).1
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨s, hu, ((H.near' _ hk').2 j).2 _ _ (hθ i j) hu⟩
  have hspn : ∀ i j, sp i j = pos i j ∨ sp i j = T (pos i j) ∨
      (pos i j ∈ range (B.coreCurve B.kept) ∧ sp i j = T' (pos i j)) := by
    rintro (x | m) j
    · exact Or.inl rfl
    · rcases eq_or_ne j (j₀ m) with rfl | hj
      · exact Or.inr (Or.inr ⟨(hpair m).2.1, by simp [hsp]⟩)
      · exact Or.inr (Or.inl (by simp [hsp, hj]))
  have htpn : ∀ i j, tp i j = pos i j ∨ tp i j = T (pos i j) ∨
      (pos i j ∈ range (B.coreCurve B.kept) ∧ tp i j = T' (pos i j)) := by
    rintro (x | m) j
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_ne j (j₁ m) with rfl | hj
      · exact Or.inr (Or.inr ⟨(hpair m).2.2.1, by simp [htp]⟩)
      · exact Or.inr (Or.inl (by simp [htp, hj]))
  choose par hpar hparw using fun i j => next_ i j _ (hspn i j)
  choose par' hpar' hparw' using fun i j => next_ i j _ (htpn i j)
  -- the census of a tuple whose slid coordinate is known
  have census : ∀ (x : Fin d → S) (t : Fin d → ℝ),
      SymmetricProductSpace.mk (fun k => thinFamily B ν η k (Circle.exp (t k))) =
        SymmetricProductSpace.mk x →
      ∃ j, thinFamily B ν η B.slid (Circle.exp (t B.slid)) = x j := fun x t he => by
    obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 he.symm
    exact ⟨σ B.slid, congrFun hσ B.slid⟩
  -- a translate on the slid circle comes from the old one
  have old : ∀ (t : ℝ) (p : S), p ∈ circleSet a ∩ circleSet B.coreCurve →
      thinFamily B ν η B.slid (Circle.exp t) = T p → p ∈ range (B.coreCurve B.slid) := by
    intro t p hp he
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp.2
    by_cases hls : l = B.slid
    · exact hls ▸ hl
    · exact absurd ⟨_, he⟩ fun hmem => disjoint_left.1 (H.isCurveFamily.disjoint hls)
        ((H.bijOn l hls).mapsTo ⟨hp.1, hl⟩).2 hmem
  have hone : ∀ m (j' : Fin d), pos (.inr m) j' ∈ range (B.coreCurve B.kept) →
      ∀ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => thinFamily B ν η k (Circle.exp (t k))) =
        SymmetricProductSpace.mk (update (T ∘ pos (.inr m)) j' (T' (pos (.inr m) j'))) →
      windowCount (-bandAngle B η) (bandAngle B η) (t B.slid) = 1 := fun m j' hk t he => by
    obtain ⟨j, hj⟩ := census _ t he
    rcases eq_or_ne j j' with rfl | hne
    · rw [update_self] at hj
      obtain ⟨z, hz, hzre, hze⟩ := H.right _ ⟨(hcross (.inr m) j).1, hk⟩
      refine (windowCount_bandAngle P _).1 ?_
      rw [thinCurve_eq_of_chart P hz (hze.trans hj.symm)]
      have := widthBounds B
      unfold bandMid
      linarith [P.η_le]
    · rw [update_of_ne hne] at hj
      exact absurd (old _ _ (hcross (.inr m) j) hj) ((hpair m).2.2.2.2 j).1
  refine ⟨E, hE, pos, j₀, j₁, e, par, par', hX, hpos, hposx,
    fun m => ⟨(hpair m).1, (hpair m).2.1, (hpair m).2.2.1, (hpair m).2.2.2.1⟩, hel, her₀, her₁,
    ?_, ?_, fun i p hp => ?_, fun i i' hii => hinjpos (funext fun j => ?_), ?_, ?_⟩
  · rintro (x | m) <;> simp only [hpar]
    · exact hposx x
    · exact (her₀ m).symm
  · rintro (x | m) <;> simp only [hpar']
    · exact (hel x).symm
    · exact (her₁ m).symm
  · exact (hparw' i _ p hp rfl).trans (hparw i _ p hp rfl).symm
  · have hp := hcross i j
    have hc : circ (pos i j) = j := hfar.circ_eq ha hp (hpos i j).1
    have h := hii _ hp
    rw [hc, hparw i j _ hp hc, hparw i' j _ hp hc] at h
    exact (hfar.eq_of_windowCount ha hp (hcross i' j) (hθ i j) (hθ i' j) h.symm).symm
  · intro m t he
    exact hone m _ (hpair m).2.1 t (he.trans (her₀ m))
  · rintro (x | m) t he
    · obtain ⟨j, hj⟩ := census _ t (he.trans (hel x))
      obtain ⟨z, hz, hzre, hze⟩ := H.left _ ⟨(hcross (.inl x) j).1, old _ _ (hcross _ j) hj⟩
      refine (windowCount_bandAngle P _).2 ?_
      rw [thinCurve_eq_of_chart P hz (hze.trans hj.symm)]
      have := widthBounds B
      unfold bandMid
      nlinarith [P.η_le, P.ν_le, P.η_pos]
    · exact hone m _ (hpair m).2.2.1 t (he.trans (her₁ m))

end FarFloer.Signs
