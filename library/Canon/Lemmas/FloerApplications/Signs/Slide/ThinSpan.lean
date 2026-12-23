/-
The thin family of a slide is spanned by the circles before it and joined to them.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.PantsTurns
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FloerAnalysis.HS.PantsRegions

/-!
# The middle pair of a thin slide

The thin family moves back to the circles after the slide, and on the pants the outer circle turns
as the two inner ones, so for all maps to the circle the thin circles and the circles before the
slide are combinations of each other.  Each of these meets only the thin circle of its index, and
two common points are joined along both with equal turns, so the points of both tori are joined by
discs.

## Main results

* `FarFloer.Signs.exists_sum_degree_thinFamily`, `exists_sum_degree_coreCurve`: combinations.
* `FarFloer.Signs.nonempty_whitneyClass_thinFamily`: the discs.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FarFloer.Signs

/-- The ends of a continuous family of circles have equal degrees. -/
theorem degree_eq_of_family {S : Type*} [TopologicalSpace S] {F : ℝ × Circle → S}
    (hF : Continuous F) (u : C(S, Circle)) :
    Circle.degree (u.comp ⟨fun z => F (0, z), hF.comp (Continuous.prodMk_right 0)⟩) =
      Circle.degree (u.comp ⟨fun z => F (1, z), hF.comp (Continuous.prodMk_right 1)⟩) :=
  Circle.degree_eq_of_homotopic
    ⟨⟨⟨fun q => u (F ((q.1 : ℝ), q.2)), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- A round circle is its profile. -/
theorem roundCircle_eq_profileSet {a b : ℝ} (hab : a ≤ b) :
    roundCircle a b = profileSet a b fun _ => 1 := by
  ext z
  show roundForm a b z = 0 ↔ _
  rw [roundForm_eq, profileSet, mem_ofPred_eq, mul_one]
  exact ⟨fun h => ⟨mem_Icc_of_form_nonpos hab h.le, by linarith⟩, fun h => by linarith [h.2]⟩

/-- A path of tuples, entry by entry, turns by the sum of the turns of the entries. -/
theorem displacement_mk {S : Type*} [TopologicalSpace S] {d : ℕ} {p q : Fin d → S}
    (P : ∀ k, Path (p k) (q k)) (u : C(S, Circle)) :
    Circle.displacement (ClassExistence.productMap u)
        ((Path.pi P).map SymmetricProductSpace.mk.continuous) =
      ∑ k, Circle.displacement u (P k) := by
  choose L hL using fun k => Circle.exists_angle u (P k)
  rw [Circle.displacement_eq _ _ ⟨fun r => ∑ k, L k r, by fun_prop⟩ fun r => by
    show Circle.exp (∑ k, L k r) = ClassExistence.productMap u
      (SymmetricProductSpace.mk fun k => P k r)
    rw [ClassExistence.productMap_mk]
    exact (map_sum Circle.expHom (fun k => L k r) Finset.univ).trans
      (congrArg _ (funext fun k => hL k r))]
  simp only [Circle.displacement_eq u (P _) (L _) (hL _), ContinuousMap.coe_mk,
    ← Finset.sum_sub_distrib, Finset.sum_div]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ} (P : IsThinParam B ν η)

omit [CompactSpace S] in
/-- The circles before the slide off the pants. -/
theorem range_coreCurve_band (l : Fin d) :
    range (B.coreCurve l) = range (bandCurve B.shell 0 l) := by
  rw [B.range_coreCurve, B.isBandFamily_shell.range_bandCurve_zero]

/-- The two round circles before the slide are in the window. -/
theorem range_roundCurve_cores_subset :
    range (roundCurve B.shape.oldLeft B.shape.oldRight) ⊆ B.window ∧
      range (roundCurve B.shape.keptLeft B.shape.keptRight) ⊆ B.window := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  exact ⟨B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)),
    B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)⟩

include P

/-- The thin circles turn as the start of the moving family. -/
theorem exists_continuous_thinFamilyAt_zero (hc : ∀ l, Continuous (thinFamily B ν η l))
    (l : Fin d) : ∃ h₀ : Continuous (thinFamilyAt B ν η 0 l), ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨thinFamily B ν η l, hc l⟩) =
        Circle.degree (u.comp ⟨thinFamilyAt B ν η 0 l, h₀⟩) := by
  set F : ℝ × Circle → S := fun q => thinFamilyAt B ν η (Real.smoothTransition q.1) l q.2
  have hF : Continuous F := by
    by_cases hl : l = B.slid
    · subst hl
      exact P.contMDiff_slid.continuous
    · exact (P.contMDiff_other hl).continuous
  have h0 : (fun z => F (0, z)) = thinFamilyAt B ν η 0 l := by
    funext z
    simp [F, Real.smoothTransition.zero_of_nonpos le_rfl]
  refine ⟨h0 ▸ hF.comp (Continuous.prodMk_right 0), fun u => ?_⟩
  refine (congrArg Circle.degree (congrArg u.comp (ContinuousMap.ext fun z => ?_))).trans
    ((degree_eq_of_family hF u).symm.trans (congrArg Circle.degree
      (congrArg u.comp (ContinuousMap.ext fun z => congrFun h0 z))))
  simp [F, thinFamily, Real.smoothTransition.one_of_one_le le_rfl]

omit P in
/-- Off the slid circle the moving family starts at the circles before the slide. -/
theorem range_thinFamilyAt_zero_of_ne {l : Fin d} (hl : l ≠ B.slid) :
    range (thinFamilyAt B ν η 0 l) = range (B.coreCurve l) := by
  classical
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have h := range_thinFamilyAt_zero (B := B) (ν := ν) (η := η)
    (upper := Function.update B.coreCurve B.slid
      (B.chart ∘ roundCurve B.shape.outLeft B.shape.outRight))
    (by rw [update_self, range_comp, range_roundCurve (by linarith)])
    (fun k hk => by rw [update_of_ne hk, B.range_coreCurve]) l
  rwa [update_of_ne hl] at h

/-- The thin slid circle turns as the old and the kept circle together. -/
theorem degree_thinFamily_slid (hc : ∀ l, Continuous (thinFamily B ν η l))
    {gOld gKept : C(Circle, S)}
    (hold : ⇑gOld = B.chart ∘ roundCurve B.shape.oldLeft B.shape.oldRight)
    (hkept : ⇑gKept = B.chart ∘ roundCurve B.shape.keptLeft B.shape.keptRight) (u : C(S, Circle)) :
    Circle.degree (u.comp ⟨thinFamily B ν η B.slid, hc B.slid⟩) =
      Circle.degree (u.comp gOld) + Circle.degree (u.comp gKept) := by
  obtain ⟨h₀, hu⟩ := exists_continuous_thinFamilyAt_zero P hc B.slid
  have h1 : profileMap (movingProfile B ν η 0) = id := funext fun z =>
    profileMap_of_eq_one (by simp [movingProfile])
  rw [hu]
  exact degree_outer_eq_add B.shape (gOld := gOld) (gKept := gKept)
    (B.isDisc.contMDiffOn.continuousOn.mono (B.pants_subset_window.trans B.window_subset))
    (by simp [thinFamilyAt, h1]) hold hkept u

/-- **The thin circles are combinations of the circles before the slide** for all maps to the
circle. -/
theorem exists_sum_degree_thinFamily (hc : ∀ l, Continuous (thinFamily B ν η l)) (l : Fin d) :
    ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨thinFamily B ν η l, hc l⟩) = ∑ k, m k *
        Circle.degree (u.comp ⟨B.coreCurve k,
          (B.isSmoothEmbedding_coreCurve k).isEmbedding.continuous⟩) := by
  classical
  have hemb : ∀ k, Topology.IsEmbedding (B.coreCurve k) := fun k =>
    (B.isSmoothEmbedding_coreCurve k).isEmbedding
  by_cases hl : l = B.slid
  · -- the outer circle turns as the old and the kept one
    subst hl
    have hcont : ∀ {a b : ℝ}, range (roundCurve a b) ⊆ B.window →
        Continuous (B.chart ∘ roundCurve a b) := fun {a b} h =>
      B.isDisc.contMDiffOn.continuousOn.comp_continuous (by unfold roundCurve; fun_prop)
        fun z => B.window_subset (h (mem_range_self z))
    set gOld : C(Circle, S) := ⟨_, hcont (range_roundCurve_cores_subset (B := B)).1⟩
    set gKept : C(Circle, S) := ⟨_, hcont (range_roundCurve_cores_subset (B := B)).2⟩
    obtain ⟨m, hm⟩ := exists_degree_of_range_subset (hemb B.slid) gOld.continuous (by
      simp only [gOld, ContinuousMap.coe_mk, range_comp, range_roundCurve B.shape.old_lt,
        range_coreCurve_round.1, subset_rfl])
    obtain ⟨n, hn⟩ := exists_degree_of_range_subset (hemb B.kept) gKept.continuous (by
      simp only [gKept, ContinuousMap.coe_mk, range_comp, range_roundCurve B.shape.kept_lt,
        range_coreCurve_round.2, subset_rfl])
    refine ⟨Pi.single B.slid m + Pi.single B.kept n, fun u => ?_⟩
    rw [degree_thinFamily_slid P hc (gOld := gOld) (gKept := gKept) rfl rfl u]
    refine (congrArg₂ (· + ·) (hm u) (hn u)).trans ?_
    simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · obtain ⟨h₀, hu⟩ := exists_continuous_thinFamilyAt_zero P hc l
    obtain ⟨m, hm⟩ := exists_degree_of_range_subset (hemb l) h₀
      (range_thinFamilyAt_zero_of_ne hl).subset
    exact ⟨Pi.single l m, fun u => by simpa [hu u, Pi.single_apply] using hm u⟩

/-- **The circles before the slide are combinations of the thin circles** for all maps to the
circle. -/
theorem exists_sum_degree_coreCurve (hc : ∀ l, Continuous (thinFamily B ν η l)) (l : Fin d) :
    ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨B.coreCurve l,
          (B.isSmoothEmbedding_coreCurve l).isEmbedding.continuous⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨thinFamily B ν η k, hc k⟩) := by
  classical
  have hcontc : ∀ k, Continuous (B.coreCurve k) := fun k =>
    (B.isSmoothEmbedding_coreCurve k).isEmbedding.continuous
  -- a circle other than the slid one is a multiple of its thin circle
  have hother : ∀ k, k ≠ B.slid → ∃ c : ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨B.coreCurve k, hcontc k⟩) =
        c * Circle.degree (u.comp ⟨thinFamily B ν η k, hc k⟩) := fun k hk => by
    obtain ⟨h₀, hu⟩ := exists_continuous_thinFamilyAt_zero P hc k
    obtain ⟨c, hcu⟩ := exists_degree_of_range_subset
      ((thinFamilyAt_spec P (left_mem_Icc.2 zero_le_one)).1 k).1.isEmbedding (hcontc k)
      (range_thinFamilyAt_zero_of_ne hk).symm.subset
    exact ⟨c, fun u => by rw [hcu u, hu u]⟩
  by_cases hl : l = B.slid
  · subst hl
    obtain ⟨hold, hkept⟩ := range_roundCurve_cores_subset (B := B)
    have he₁ := isSmoothEmbedding_comp_roundCurve B.isDisc B.shape.old_lt
      (hold.trans B.window_subset)
    have he₂ := isSmoothEmbedding_comp_roundCurve B.isDisc B.shape.kept_lt
      (hkept.trans B.window_subset)
    set gOld : C(Circle, S) := ⟨_, he₁.isEmbedding.continuous⟩
    set gKept : C(Circle, S) := ⟨_, he₂.isEmbedding.continuous⟩
    obtain ⟨m, hm⟩ := exists_degree_of_range_subset he₁.isEmbedding (hcontc B.slid) (by
      rw [range_comp, range_roundCurve B.shape.old_lt, range_coreCurve_round.1])
    obtain ⟨n, hn⟩ := exists_degree_of_range_subset
      (B.isSmoothEmbedding_coreCurve B.kept).isEmbedding gKept.continuous (by
        simp only [gKept, ContinuousMap.coe_mk, range_comp, range_roundCurve B.shape.kept_lt,
          range_coreCurve_round.2, subset_rfl])
    obtain ⟨c, hcu⟩ := hother B.kept B.kept_ne
    refine ⟨Pi.single B.slid m - Pi.single B.kept (m * n * c), fun u => ?_⟩
    have h := degree_thinFamily_slid P hc (gOld := gOld) (gKept := gKept) rfl rfl u
    have h' : Circle.degree (u.comp gKept) = n * Circle.degree (u.comp ⟨_, hcontc B.kept⟩) := hn u
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hm u, h, h', hcu u]
    ring
  · obtain ⟨c, hcu⟩ := hother l hl
    exact ⟨Pi.single l c, fun u => by simpa [Pi.single_apply] using hcu u⟩

/-- The thin circles on the pants are profiles in the enlarged pants. -/
theorem profileSet_subset_pants :
    (range (thinFamily B ν η B.slid) = B.chart '' profileSet (B.shape.oldLeft + η)
        (B.shape.keptRight + η) (slidProfile B ν η) ∧
      profileSet (B.shape.oldLeft + η) (B.shape.keptRight + η) (slidProfile B ν η) ⊆
        (B.shape.enlarge B.small).pants) ∧
    range (thinFamily B ν η B.kept) = B.chart '' profileSet (B.shape.keptLeft + η / 2)
        (B.shape.keptRight + η / 2) fun _ => 1 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos
  have hlr : B.shape.oldLeft + η < B.shape.keptRight + η := by linarith
  have e : range (profileMap (slidProfile B ν η) ∘
      roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η)) =
        profileSet (B.shape.oldLeft + η) (B.shape.keptRight + η) (slidProfile B ν η) :=
    Set.ext fun z => mem_range_profileCurve_iff hlr (fun x _ => P.slidProfile_pos x) z
  have h1 : movingProfile B ν η 1 = slidProfile B ν η := funext fun x => by simp [movingProfile]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← e, ← range_comp]
    simp [thinFamily, thinFamilyAt, h1]
  · rw [← e]
    simpa [h1] using P.range_thinCurve_subset_pants (s := 1) ⟨zero_le_one, le_rfl⟩
  · rw [thinFamily_kept, range_comp, range_roundCurve (by linarith),
      roundCircle_eq_profileSet (by linarith)]

/-- A circle before the slide meets only the thin circle of its index. -/
theorem eq_of_mem_thinFamily {i j : Fin d} {p : S} (hi : p ∈ range (B.coreCurve i))
    (hj : p ∈ range (thinFamily B ν η j)) : i = j := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hsmall : |((η, 0) : ℝ × ℝ).1| + |((η, 0) : ℝ × ℝ).2| < 1 := by
    simp [abs_of_pos hη, P.η_lt]
  obtain ⟨⟨hS, hSP⟩, hKt⟩ := profileSet_subset_pants P
  -- the window holds the circles on the pants
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.window := fun hab ha hb =>
    range_roundCurve hab ▸ B.range_roundCurve_subset_window hab ha hb
  have hO := hround B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hk₀ := hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  have hk₁ := hround (show B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 by linarith)
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  have hSw := hSP.trans B.enlarge_subset
  rw [roundCircle_eq_profileSet (by linarith)] at hk₁
  by_cases hip : i = B.slid ∨ i = B.kept
  · have hpW : p ∈ B.chart '' B.window := by
      rcases hip with rfl | rfl
      · rw [range_coreCurve_round.1] at hi; exact image_mono hO hi
      · rw [range_coreCurve_round.2] at hi; exact image_mono hk₀ hi
    have hjp : j = B.slid ∨ j = B.kept := by
      by_contra h
      rw [thinFamily_other B ν η (not_or.1 h).1 (not_or.1 h).2] at hj
      exact disjoint_left.1
        (B.disjoint_bandCurve_window hsmall (not_or.1 h).2 (not_or.1 h).1) hj hpW
    rcases hip with rfl | rfl <;> rcases hjp with rfl | rfl
    · rfl
    · exfalso
      rw [range_coreCurve_round.1] at hi
      rw [hKt] at hj
      obtain ⟨z, hz, rfl⟩ := hi
      obtain ⟨z', hz', he⟩ := hj
      obtain rfl := B.isDisc.injOn (B.window_subset (hk₁ hz')) (B.window_subset (hO hz)) he
      rw [← roundCircle_eq_profileSet (by linarith)] at hz'
      exact (roundForm_pos_of_lt B.shape.old_lt.le (show B.shape.oldRight <
        B.shape.keptLeft + η / 2 by linarith [B.shape.oldRight_lt]) (by linarith)
        (le_of_eq hz')).ne' hz
    · exfalso
      rw [range_coreCurve_round.2, roundCircle_eq_profileSet B.shape.kept_lt.le] at hi
      rw [hS] at hj
      obtain ⟨z, hz, rfl⟩ := hi
      obtain ⟨z', hz', he⟩ := hj
      rw [← roundCircle_eq_profileSet B.shape.kept_lt.le] at hz
      obtain rfl := B.isDisc.injOn (B.window_subset (hSw hz')) (B.window_subset (hk₀ hz)) he
      rw [roundCircle_eq_profileSet B.shape.kept_lt.le] at hz
      have := P.lt_slid_of_kept (p := B.shape.keptLeft) (q := B.shape.keptRight) (by linarith)
        le_rfl (by linarith) hz.1
      linarith [hz.2, hz'.2]
    · rfl
  · obtain ⟨hs, hk⟩ := not_or.1 hip
    rw [range_coreCurve_band] at hi
    have hnW := disjoint_left.1 (B.disjoint_bandCurve_window (by simp) hk hs) hi
    by_cases hjp : j = B.slid ∨ j = B.kept
    · exfalso
      rcases hjp with rfl | rfl
      · rw [hS] at hj; exact hnW (image_mono hSw hj)
      · rw [hKt] at hj; exact hnW (image_mono hk₁ hj)
    rw [thinFamily_other B ν η (not_or.1 hjp).1 (not_or.1 hjp).2,
      B.isBandFamily_shell.range_bandCurve] at hj
    rw [B.isBandFamily_shell.range_bandCurve] at hi
    obtain ⟨t, ht⟩ := hi
    obtain ⟨t', ht'⟩ := hj
    exact (B.isBandFamily_shell.exists_eq_of_mem (by simp) hsmall (ht.trans ht'.symm)).1

/-- **Paths along a circle before the slide and the thin one of its index** with equal turns
between two common points. -/
theorem exists_thinPaths {l : Fin d} {p p' : S}
    (hp : p ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l))
    (hp' : p' ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) :
    ∃ A A' : Path p p', (∀ r, A r ∈ range (B.coreCurve l)) ∧
      (∀ r, A' r ∈ range (thinFamily B ν η l)) ∧
      ∀ u : C(S, Circle), Circle.displacement u A = Circle.displacement u A' := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  set p8 := B.shape.enlarge B.small
  have hψ : ContinuousOn B.chart p8.pants :=
    B.isDisc.contMDiffOn.continuousOn.mono (B.enlarge_subset.trans B.window_subset)
  have hinj : InjOn B.chart p8.pants :=
    B.isDisc.injOn.mono (B.enlarge_subset.trans B.window_subset)
  -- two profiles through both points
  have key : ∀ {a b a' b' : ℝ} {k k' : ℝ → ℝ}, Continuous k → Continuous k' → (∀ x, 0 ≤ k x) →
      (∀ x, 0 ≤ k' x) → profileSet a b k ⊆ p8.pants → profileSet a' b' k' ⊆ p8.pants →
      (∀ t ∈ uIcc a a', t ∈ B.shape.axis (8 * B.δ)) →
      range (B.coreCurve l) = B.chart '' profileSet a b k →
      range (thinFamily B ν η l) = B.chart '' profileSet a' b' k' →
      ∃ A A' : Path p p', (∀ r, A r ∈ range (B.coreCurve l)) ∧
        (∀ r, A' r ∈ range (thinFamily B ν η l)) ∧
        ∀ u : C(S, Circle), Circle.displacement u A = Circle.displacement u A' := by
    intro a b a' b' k k' hk hk' hk0 hk0' hR hR' hseg h1 h2
    have pick : ∀ {q}, q ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l) →
        ∃ z ∈ profileSet a b k ∩ profileSet a' b' k', B.chart z = q := by
      rintro q ⟨hq, hq'⟩
      rw [h1] at hq
      rw [h2] at hq'
      obtain ⟨z, hz, rfl⟩ := hq
      obtain ⟨z', hz', he⟩ := hq'
      exact ⟨z, ⟨hz, hinj (hR' hz') (hR hz) he ▸ hz'⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := pick hp
    obtain ⟨z', hz', rfl⟩ := pick hp'
    rw [h1, h2]
    exact exists_profilePaths hψ hk hk' (fun x _ => hk0 x) (fun x _ => hk0' x) hR hR'
      (fun t ht => B.shape.ofReal_mem_enlarge B.small (hseg t ht)) hz hz'
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      profileSet a b (fun _ => 1) ⊆ p8.pants := fun hab ha hb => by
    rw [← roundCircle_eq_profileSet hab.le, ← range_roundCurve hab]
    exact B.shape.range_roundCurve_subset_enlarge B.small hab ha hb
  obtain ⟨⟨hS, hSP⟩, hKt⟩ := profileSet_subset_pants P
  by_cases hs : l = B.slid
  · subst hs
    refine key continuous_const P.contDiff_slidProfile.continuous (fun _ => zero_le_one)
      (fun x => (P.slidProfile_pos x).le) (hround B.shape.old_lt
        (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
      hSP (fun t ht => ?_)
      (range_coreCurve_round.1.trans (by rw [roundCircle_eq_profileSet B.shape.old_lt.le])) hS
    rw [uIcc_of_le (by linarith)] at ht
    exact Or.inl (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  by_cases hk : l = B.kept
  · subst hk
    refine key continuous_const continuous_const (fun _ => zero_le_one) (fun _ => zero_le_one)
      (hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩))
      (hround (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)) (fun t ht => ?_)
      (range_coreCurve_round.2.trans (by rw [roundCircle_eq_profileSet B.shape.kept_lt.le])) hKt
    rw [uIcc_of_le (by linarith)] at ht
    exact Or.inl (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [range_coreCurve_band, thinFamily_other B ν η hs hk] at hp hp' ⊢
  exact exists_wavePaths B.isBandFamily_shell (by simp) (by simp [abs_of_pos hη, P.η_lt]) hp hp'

/-- **Discs between the common points of the tori** of the circles before the slide and the thin
family. -/
theorem nonempty_whitneyClass_thinFamily {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η))
    (hy : y ∈ torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η)) :
    Nonempty (WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η))
      x y) := by
  have entries : ∀ {x}, x ∈ torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η) →
      ∃ p : Fin d → S, SymmetricProductSpace.mk p = x ∧
        ∀ k, p k ∈ range (B.coreCurve k) ∩ range (thinFamily B ν η k) := by
    rintro x ⟨⟨p, hp, rfl⟩, q, hq, he⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
    refine ⟨p, rfl, fun k => ⟨hp k, ?_⟩⟩
    have h : p k = q (τ k) := congrFun hτ k
    have hj : p k ∈ range (thinFamily B ν η (τ k)) := h ▸ hq (τ k)
    rwa [← eq_of_mem_thinFamily P (hp k) hj] at hj
  obtain ⟨p, rfl, hp⟩ := entries hx
  obtain ⟨q, rfl, hq⟩ := entries hy
  choose A A' hA hA' hdis using fun k => exists_thinPaths P (hp k) (hq k)
  have hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1) := by
    have : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rw [Fintype.card_fin] at this
    exact Or.inl this
  have : Nonempty S := ⟨p B.kept⟩
  obtain ⟨w, hw, -⟩ := Surgery.exists_isWhitneyDisk_of_turns hS hd
    ((Path.pi A).map SymmetricProductSpace.mk.continuous)
    ((Path.pi A').map SymmetricProductSpace.mk.continuous)
    (Tα := torus (range ∘ B.coreCurve)) (Tβ := torus (range ∘ thinFamily B ν η))
    (fun r => ⟨_, fun k => hA k r, rfl⟩) (fun r => ⟨_, fun k => hA' k r, rfl⟩)
    fun u => by simp [displacement_mk, hdis]
  exact ⟨Quot.mk _ ⟨w, hw⟩⟩

end FarFloer.Signs

end
