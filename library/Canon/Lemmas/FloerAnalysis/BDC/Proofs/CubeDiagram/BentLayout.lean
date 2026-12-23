/-
Bridge data of a layout with some crossings smoothed.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BendModel
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripPlaces

/-!
# Layouts with smoothed crossings

Smoothing some crossings of bridge data in strips changes two lower arcs in each of their strips
and keeps the points.  Bending the chords changes the link by a homeomorphism of the sphere only.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.smoothedData`: the data with smoothed crossings.

## Main results

* `FloerAnalysis.BDC.StripLayout.coarseEquivalent_smoothedData`: bent and straight chords give
  the same link.
* `FloerAnalysis.BDC.StripLayout.smoothedData_inter_finite`: upper and lower arcs meet in
  finitely many points.
-/

open Set Metric BranchedCover.BridgeModel BranchedCover.BridgeLink

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {y : ℝ}

theorem finite_index {g : ℕ} {X : Type} (L : StripLayout g X) : Finite X :=
  Finite.of_injective (fun x => L.lowerIdx ⟨x, .cross⟩) fun _ _ h =>
    congrArg Sigma.fst (L.lowerIdx.injective h)

/-- The lower arcs after smoothings. -/
def smoothedLower (y : ℝ) (v : X → Option Bool) (bent : X → Bool) (i : Fin (g + 1)) : Set ℂ :=
  L.place (L.lowerIdx.symm i).1 '' smoothArc (L.turn (L.lowerIdx.symm i).1) y
    (v (L.lowerIdx.symm i).1) (bent (L.lowerIdx.symm i).1) (L.lowerIdx.symm i).2

theorem smoothedLower_idx (y : ℝ) (v : X → Option Bool) (bent : X → Bool) (x : X)
    (r : LowerRole (L.num x)) : L.smoothedLower y v bent (L.lowerIdx ⟨x, r⟩) =
      L.place x '' smoothArc (L.turn x) y (v x) (bent x) r := by
  rw [smoothedLower, Equiv.symm_apply_apply]

theorem smoothedLower_none (y : ℝ) (v : X → Option Bool) (bent : X → Bool) {x : X}
    {r : LowerRole (L.num x)} (h : v x = none ∨ r ≠ .cross ∧ r ≠ .gap) :
    L.smoothedLower y v bent (L.lowerIdx ⟨x, r⟩) = L.data.lower (L.lowerIdx ⟨x, r⟩) := by
  rw [L.smoothedLower_idx, L.lower_eq]
  rcases h with h | ⟨h, h'⟩
  · rw [h, smoothArc_none]
  · rw [smoothArc_of_ne _ _ _ h h']

/-- The placed ends are the ends. -/
theorem range_place_lowerEnd :
    range (fun p : (Σ x, LowerRole (L.num x)) × Bool =>
      L.place p.1.1 (lowerEnd (L.turn p.1.1) p.1.2 p.2)) =
    range fun p : Fin (g + 1) × Bool => L.data.upperEnd p.1 p.2 := by
  rw [L.data.ends_eq]
  refine Subset.antisymm (range_subset_iff.2 fun ⟨⟨x, r⟩, b⟩ => ?_)
    (range_subset_iff.2 fun ⟨i, b⟩ => ?_)
  · have h := L.dir_place_lowerEnd_mem_points x r b
    rw [L.data.points_eq_lower] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, dir_injective hp⟩
  · obtain ⟨x, r, b', -, e⟩ := L.exists_lowerEnd_eq i b
    exact ⟨(⟨x, r⟩, b'), e.symm⟩

theorem smoothArc_cases {e : ℤˣ} {n : ℕ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : Option Bool)
    (bent : Bool) {r r' : LowerRole n} (hne : r ≠ r')
    (hold : Disjoint (lowerArc e r) (lowerArc e r')) :
    Disjoint (smoothArc e y v bent r) (smoothArc e y v bent r') := by
  cases v with
  | none => rwa [smoothArc_none, smoothArc_none]
  | some b =>
    have hbox : ∀ r : LowerRole n, r = .cross ∨ r = .gap → smoothArc e y (some b) bent r ⊆
        {z | z.re ∈ Icc (-1) 1 ∧ z.im ∈ Ioo (-2) 2} := fun r hr z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small hy hr hz
      exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    by_cases hr : r = .cross ∨ r = .gap <;> by_cases hr' : r' = .cross ∨ r' = .gap
    · rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
      exacts [absurd rfl hne, disjoint_smoothArc hy b bent, (disjoint_smoothArc hy b bent).symm,
        absurd rfl hne]
    · rw [not_or] at hr'
      rw [smoothArc_of_ne _ _ _ hr'.1 hr'.2]
      exact ((disjoint_lowerArc_box hr'.1 hr'.2).mono_right (hbox r hr)).symm
    · rw [not_or] at hr
      rw [smoothArc_of_ne _ _ _ hr.1 hr.2]
      exact (disjoint_lowerArc_box hr.1 hr.2).mono_right (hbox r' hr')
    · rw [not_or] at hr hr'
      rwa [smoothArc_of_ne _ _ _ hr.1 hr.2, smoothArc_of_ne _ _ _ hr'.1 hr'.2]

/-- **The data with smoothed crossings.** -/
def smoothedData (hy : y ∈ Ioo (-(2 / 5)) 0) (v : X → Option Bool) (bent : X → Bool) :
    BridgeData (g + 1) where
  upper := L.data.upper
  lower := L.smoothedLower y v bent
  upperEnd := L.data.upperEnd
  lowerEnd i b := L.place (L.lowerIdx.symm i).1
    (smoothEnd (L.turn (L.lowerIdx.symm i).1) (v (L.lowerIdx.symm i).1) (L.lowerIdx.symm i).2 b)
  isArc_upper := L.data.isArc_upper
  isArc_lower i := by
    obtain ⟨γ, hγ, hinj, himg, h0, h1⟩ := isArc_smoothArc (e := L.turn (L.lowerIdx.symm i).1) hy
      (v (L.lowerIdx.symm i).1) (bent (L.lowerIdx.symm i).1) (L.lowerIdx.symm i).2
    exact ⟨L.place (L.lowerIdx.symm i).1 ∘ γ, (L.place _).continuous.comp_continuousOn hγ,
      (L.place _).injective.comp_injOn hinj, by rw [image_comp, himg]; rfl,
      congrArg (L.place _) h0, congrArg (L.place _) h1⟩
  disjoint_upper := L.data.disjoint_upper
  disjoint_lower i j hne := by
    obtain ⟨⟨x, r⟩, rfl⟩ := L.lowerIdx.surjective i
    obtain ⟨⟨x', r'⟩, rfl⟩ := L.lowerIdx.surjective j
    rw [L.smoothedLower_idx, L.smoothedLower_idx]
    by_cases hx : x = x'
    · subst hx
      have hrr : r ≠ r' := fun h => hne (by rw [h])
      refine disjoint_image_of_injective (L.place x).injective (smoothArc_cases hy _ _ hrr ?_)
      have := L.data.disjoint_lower hne
      simp only [L.lower_eq] at this
      exact (disjoint_image_iff (L.place x).injective).1 this
    · exact (L.disjoint_strip hx).mono (image_mono (smoothArc_subset_strip hy _ _ r))
        (image_mono (smoothArc_subset_strip hy _ _ r'))
  ends_eq := by
    rw [← L.range_place_lowerEnd]
    refine Subset.antisymm (range_subset_iff.2 fun ⟨⟨x, r⟩, b⟩ => ?_)
      (range_subset_iff.2 fun ⟨i, b⟩ => ?_)
    · obtain ⟨⟨r', b'⟩, h⟩ := (range_smoothEnd (e := L.turn x) (n := L.num x) (v x)).ge ⟨(r, b), rfl⟩
      refine ⟨(L.lowerIdx ⟨x, r'⟩, b'), ?_⟩
      simp only
      rw [Equiv.symm_apply_apply]
      exact congrArg (L.place x) h
    · obtain ⟨⟨r', b'⟩, h⟩ := (range_smoothEnd (e := L.turn (L.lowerIdx.symm i).1) (v _)).le
        ⟨((L.lowerIdx.symm i).2, b), rfl⟩
      exact ⟨(⟨_, r'⟩, b'), congrArg (L.place _) h⟩

variable (hy : y ∈ Ioo (-(2 / 5)) 0)

/-- Where upper and lower arcs meet. -/
theorem smoothedData_inter_subset (v : X → Option Bool) (bent : X → Bool) :
    ((⋃ i, L.data.upper i) ∩ ⋃ i, (L.smoothedData hy v bent).lower i) ⊆
      range (fun p : Fin (g + 1) × Bool => L.data.upperEnd p.1 p.2) ∪
        (fun x => L.place x 0) '' {x | v x = none ∨ bent x = true} := by
  rintro w ⟨hu, hw⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  obtain ⟨⟨x, r⟩, rfl⟩ := L.lowerIdx.surjective i
  obtain ⟨z, hz, rfl⟩ := (L.smoothedLower_idx y v bent x r).le hi
  have hs := smoothArc_subset_strip hy (v x) (bent x) r hz
  rcases smoothArc_inter_upperSet hy (v x) (bent x) hz ((L.mem_upper_iff_upperSet hs).1 hu) with
    ⟨⟨r', b⟩, rfl⟩ | ⟨rfl, -, h⟩
  · exact Or.inl (L.range_place_lowerEnd ▸ ⟨(⟨x, r'⟩, b), rfl⟩)
  · exact Or.inr ⟨x, h, rfl⟩

theorem smoothedData_inter_finite (v : X → Option Bool) (bent : X → Bool) :
    ((⋃ i, (L.smoothedData hy v bent).upper i) ∩
      ⋃ i, (L.smoothedData hy v bent).lower i).Finite :=
  have := L.finite_index
  ((finite_range _).union (toFinite _)).subset (L.smoothedData_inter_subset hy v bent)

/-- Bending one chord. -/
theorem coarseEquivalent_smoothedData_update [DecidableEq X] (v : X → Option Bool)
    (bent : X → Bool) (x : X) :
    Knot.CoarseEquivalent (L.smoothedData hy v (Function.update bent x false)).carrier
      (L.smoothedData hy v (Function.update bent x true)).carrier := by
  rcases hv : v x with _ | b
  · have hl : L.smoothedLower y v (Function.update bent x false) =
        L.smoothedLower y v (Function.update bent x true) := funext fun i => by
      obtain ⟨⟨x', r⟩, rfl⟩ := L.lowerIdx.surjective i
      rw [L.smoothedLower_idx, L.smoothedLower_idx]
      by_cases hx : x' = x
      · have hv' : v x' = none := hx ▸ hv
        rw [hv', smoothArc_none, smoothArc_none]
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    refine ⟨Homeomorph.refl _, ?_⟩
    simp only [Homeomorph.refl_apply, id_eq, image_id', BridgeData.carrier, BridgeData.bridges,
      BridgeData.points, smoothedData, hl]
  · obtain ⟨φ, hc, hb, -, hkite, hbox⟩ := exists_bendFrame hy b
    refine coarseEquivalent_bend (B := L.smoothedData hy v (Function.update bent x false))
      (B' := L.smoothedData hy v (Function.update bent x true)) rfl rfl (L.lowerIdx ⟨x, .cross⟩)
      (fun j hj => ?_) (φ.trans (L.place x)) one_pos one_pos ?_ ?_ (fun j hj => ?_)
      (L.smoothedData_inter_finite hy v _) (L.smoothedData_inter_finite hy v _)
    · obtain ⟨⟨x', r⟩, rfl⟩ := L.lowerIdx.surjective j
      show L.smoothedLower _ _ _ _ = L.smoothedLower _ _ _ _
      rw [L.smoothedLower_idx, L.smoothedLower_idx]
      by_cases hx : x' = x
      · subst hx
        rw [hv]
        cases r with
        | cross => exact absurd rfl hj
        | _ => rfl
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    · show L.smoothedLower _ _ _ _ = _
      rw [L.smoothedLower_idx, hv, Function.update_self]
      exact (congrArg _ hc).trans (image_image _ _ _)
    · show L.smoothedLower _ _ _ _ = _
      rw [L.smoothedLower_idx, hv, Function.update_self]
      exact (congrArg _ hb).trans (image_image _ _ _)
    · obtain ⟨⟨x', r⟩, rfl⟩ := L.lowerIdx.surjective j
      show Disjoint (L.smoothedLower _ _ _ _) _
      have himg : φ.trans (L.place x) '' kite 1 1 = L.place x '' (φ '' kite 1 1) := by
        rw [image_image]; rfl
      rw [L.smoothedLower_idx, himg]
      by_cases hx : x' = x
      · subst hx
        rw [hv]
        refine disjoint_image_of_injective (L.place x').injective ?_
        cases r with
        | cross => exact absurd rfl hj
        | gap => exact hkite.symm
        | _ =>
          exact Disjoint.mono_right
            (fun z hz => show z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im ∈ Ioo (-2 : ℝ) 2 from
              ⟨Ioo_subset_Icc_self (hbox z hz).1, (hbox z hz).2⟩)
            (disjoint_lowerArc_box (by simp) (by simp))
      · refine (L.disjoint_strip hx).mono (image_mono (smoothArc_subset_strip hy _ _ r))
          (image_mono fun z hz => mem_strip_of_small ?_)
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbox z hz
        linarith [(abs_lt.2 ⟨h1, h2⟩ : |z.re| < 1), (abs_lt.2 ⟨h3, h4⟩ : |z.im| < 2)]

/-- **Bent and straight chords give the same link.** -/
theorem coarseEquivalent_smoothedData (v : X → Option Bool) :
    Knot.CoarseEquivalent (L.smoothedData hy v fun _ => false).carrier
      (L.smoothedData hy v fun _ => true).carrier := by
  classical
  have := L.finite_index
  have := Fintype.ofFinite X
  suffices h : ∀ T : Finset X, Knot.CoarseEquivalent (L.smoothedData hy v fun _ => false).carrier
      (L.smoothedData hy v fun c => decide (c ∈ T)).carrier by
    simpa using h Finset.univ
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨Homeomorph.refl _, by simp⟩
  | @insert x T hx ih =>
    have h1 : Function.update (fun c => decide (c ∈ T)) x false = fun c => decide (c ∈ T) := by
      refine funext fun c => ?_
      by_cases hc : c = x
      · subst hc; simp [hx]
      · simp [hc]
    have h2 : Function.update (fun c => decide (c ∈ T)) x true =
        fun c => decide (c ∈ insert x T) := by
      refine funext fun c => ?_
      by_cases hc : c = x
      · subst hc; simp
      · simp [hc]
    have h := L.coarseEquivalent_smoothedData_update hy v (fun c => decide (c ∈ T)) x
    rw [h1, h2] at h
    obtain ⟨f, hf⟩ := ih
    obtain ⟨f', hf'⟩ := h
    exact ⟨f.trans f', by rw [← hf', ← hf, image_image]; rfl⟩

end FloerAnalysis.BDC.StripLayout
