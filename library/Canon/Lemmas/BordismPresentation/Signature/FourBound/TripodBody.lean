/-
The compact region of the tripod and its frontier.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.TripodBicollar
import Canon.Lemmas.BordismPresentation.Signature.FourBound.TripodPlane

/-!
# The body of the tripod

The body of the tripod is the product of the plane tripod with `Y` together with `[-1, 1]` times
the three fillings.  It is compact and its frontier lies on the bicollars of the three doubles.

## Main results

* `BordismPresentation.Signature.Tripod.isCompact_body`: the body is compact.
* `BordismPresentation.Signature.Tripod.IsBranch.mem_body_iff`: a bicollar is in the body on
  one side.
* `BordismPresentation.Signature.Tripod.exists_of_mem_frontier_body`: its frontier.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology Filter

noncomputable section

namespace BordismPresentation.Signature.Tripod

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A B C : Filling Y)

/-- The three fillings below the height `-4` of their ends. -/
def core : Set (Arms A B C) :=
  {x | Sum.elim (· ∉ A.endMap '' {p | -4 < p.1})
    (Sum.elim (· ∉ B.endMap '' {p | -4 < p.1}) (· ∉ C.endMap '' {p | -4 < p.1})) x}

omit [Nonempty Y.carrier] in
theorem isCompact_core : IsCompact (core A B C) := by
  have h : core A B C = Sum.inl '' (A.endMap '' {p | -4 < p.1})ᶜ ∪
      Sum.inr '' (Sum.inl '' (B.endMap '' {p | -4 < p.1})ᶜ ∪
        Sum.inr '' (C.endMap '' {p | -4 < p.1})ᶜ) := by
    ext x
    rcases x with a | b | c <;> simp [core]
  rw [h]
  exact ((A.isCompact_compl _).image continuous_inl).union
    ((((B.isCompact_compl _).image continuous_inl).union
      ((C.isCompact_compl _).image continuous_inr)).image continuous_inr)

omit [Nonempty Y.carrier] in
theorem core_subset_compl_tails : core A B C ⊆ (tails A B C)ᶜ := by
  have key : ∀ {F : Filling Y} {a : F.carrier}, a ∉ F.endMap '' {p | -4 < p.1} →
      a ∉ F.endMap '' {p | -3 ≤ p.1} := fun {F a} h h' =>
    h (image_mono (fun _ hp => show (-4 : ℝ) < _ from lt_of_lt_of_le (by norm_num) hp) h')
  rintro (a | b | c) h
  exacts [key h, key h, key h]

omit [Nonempty Y.carrier] in
theorem core_mem_nhds {x : Arms A B C} (hx : x ∉ onEnd A B C) : core A B C ∈ 𝓝 x := by
  have key : ∀ {F : Filling Y} {a : F.carrier}, a ∉ range F.endMap →
      (F.endMap '' {p | -4 < p.1})ᶜ ∈ 𝓝 a := fun {F a} h =>
    mem_of_superset ((F.isClosed_image_ge (-4)).isOpen_compl.mem_nhds
      fun ⟨q, _, hq⟩ => h ⟨q, hq⟩) (compl_subset_compl.2
        (image_mono fun q hq => show -4 ≤ q.1 from le_of_lt (show -4 < q.1 from hq)))
  rcases x with a | b | c
  · exact mem_of_superset (IsOpenMap.image_mem_nhds isOpenMap_inl (key (F := A) hx))
      (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  · exact mem_of_superset (IsOpenMap.image_mem_nhds isOpenMap_inr
      (IsOpenMap.image_mem_nhds isOpenMap_inl (key (F := B) hx)))
      (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy)
  · exact mem_of_superset (IsOpenMap.image_mem_nhds isOpenMap_inr
      (IsOpenMap.image_mem_nhds isOpenMap_inr (key (F := C) hx)))
      (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy)

omit [Nonempty Y.carrier] in
theorem mem_stripDomain_of_core {p : ℝ × Arms A B C} (hs : |p.1| ≤ 1) (hx : p.2 ∈ core A B C) :
    p ∈ stripDomain A B C :=
  ⟨by linarith, core_subset_compl_tails A B C hx⟩

/-- The body of the tripod. -/
def body : Set (Space A B C) :=
  planeIn A B C '' {q | (q.1, q.2.1) ∈ region ∧ |q.1| ≤ 20 ∧ |q.2.1| ≤ 20} ∪
    stripIn A B C '' {p | |p.1| ≤ 1 ∧ p.2 ∈ core A B C}

/-- The body is compact. -/
theorem isCompact_body : IsCompact (body A B C) := by
  refine IsCompact.union ?_ ?_
  · refine IsCompact.image ?_ (isLocalDiffeomorph_planeIn A B C).isLocalHomeomorph.continuous
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).of_isClosed_subset
      ((isClosed_region.preimage
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        ((isClosed_le continuous_fst.abs continuous_const).inter
          (isClosed_le (continuous_fst.comp continuous_snd).abs continuous_const)))
      fun q hq => ⟨abs_le.1 hq.2.1, abs_le.1 hq.2.2, mem_univ _⟩
  · refine IsCompact.image_of_continuousOn ?_ fun p hp =>
      (isLocalDiffeomorphAt_stripIn A B C
        (mem_stripDomain_of_core A B C hp.1 hp.2)).contMDiffAt.continuousAt.continuousWithinAt
    have h : {p : ℝ × Arms A B C | |p.1| ≤ 1 ∧ p.2 ∈ core A B C} = Icc (-1) 1 ×ˢ core A B C := by
      ext p
      simp [abs_le]
    rw [h]
    exact isCompact_Icc.prod (isCompact_core A B C)

theorem toLeft_mem_region {s t : ℝ} (hs : |s| ≤ 1) (ht : t ≤ -4) :
    toLeft (s, t) ∈ region := by
  rw [abs_le] at hs
  simp only [toLeft, region, mem_ofPred_eq]
  rw [absS_of_le (by linarith), absS_of_ge (by linarith)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem toTop_mem_region {s t : ℝ} (hs : |s| ≤ 1) (ht : t ≤ -4) :
    toTop (s, t) ∈ region := by
  rw [abs_le] at hs
  simp only [toTop, region, mem_ofPred_eq]
  rw [absS_of_le (by linarith), absS_of_le (by linarith)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem toRight_mem_region {s t : ℝ} (hs : |s| ≤ 1) (ht : t ≤ -4) :
    toRight (s, t) ∈ region := by
  rw [abs_le] at hs
  simp only [toRight, region, mem_ofPred_eq]
  rw [absS_of_ge (by linarith), absS_of_le (by linarith)]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A point of the plane is in the body exactly when it is over the plane tripod. -/
theorem planeIn_mem_body {q : ℝ × (ℝ × Y.carrier)} :
    planeIn A B C q ∈ body A B C ↔ (q.1, q.2.1) ∈ region := by
  constructor
  · rintro (⟨q', hq', he⟩ | ⟨⟨s, x⟩, ⟨hs, hx⟩, he⟩)
    · cases injective_planeIn A B C he
      exact hq'.1
    · replace hs : |s| ≤ 1 := hs
      have hon : x ∈ onEnd A B C := by
        by_contra hx'
        exact stripIn_ne_planeIn A B C (mem_stripDomain_of_core A B C hs hx) hx' q he
      have key : ∀ {F : Filling Y} {t : ℝ} {z : Y.carrier},
          F.endMap (t, z) ∉ F.endMap '' {p | -4 < p.1} → t ≤ -4 := fun {F t z} h =>
        le_of_not_gt fun h' => h ⟨(t, z), h', rfl⟩
      have h2 : |s| < 2 := by linarith
      rcases x with a | b | c
      · obtain ⟨⟨t, z⟩, rfl⟩ := hon
        have ht := key hx
        rw [IsArm.stripIn_endMap A B C (isArm_left A B C) h2 (by linarith)] at he
        cases injective_planeIn A B C he
        exact toLeft_mem_region hs ht
      · obtain ⟨⟨t, z⟩, rfl⟩ := hon
        have ht := key hx
        have he' := IsArm.stripIn_endMap A B C (isArm_top A B C) (t := t) h2 (by linarith) z
        simp only [comp_apply] at he'
        rw [he'] at he
        cases injective_planeIn A B C he
        exact toTop_mem_region hs ht
      · obtain ⟨⟨t, z⟩, rfl⟩ := hon
        have ht := key hx
        have he' := IsArm.stripIn_endMap A B C (isArm_right A B C) (t := t) h2 (by linarith) z
        simp only [comp_apply] at he'
        rw [he'] at he
        cases injective_planeIn A B C he
        exact toRight_mem_region hs ht
  · intro hq
    obtain ⟨y, x, z⟩ := q
    have key : ∀ {F : Filling Y} {t : ℝ}, t < -4 →
        F.endMap (t, z) ∉ F.endMap '' {p | -4 < p.1} := fun {F t} ht ⟨p, hp, he⟩ => by
      cases F.injective_endMap he
      exact absurd (show (-4 : ℝ) < t from hp) (by linarith)
    rcases mem_arm hq with ⟨hy, hx⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩
    · exact .inl ⟨_, ⟨hq, hy, hx⟩, rfl⟩
    · rcases lt_abs.1 (show 20 < |x| from hx) with h | h
      · refine .inr ⟨(-y, Sum.inr (Sum.inr (C.endMap (2 - x, z)))),
          ⟨by simpa using hy, key (by linarith)⟩, ?_⟩
        refine (IsArm.stripIn_endMap A B C (isArm_right A B C) ?_ (by linarith) z).trans ?_
        · rw [abs_neg]
          exact lt_of_le_of_lt hy (by norm_num)
        · simp [lift, toRight]
      · refine .inr ⟨(y, Sum.inl (A.endMap (x + 2, z))), ⟨hy, key (by linarith)⟩, ?_⟩
        refine (IsArm.stripIn_endMap A B C (isArm_left A B C)
          (lt_of_le_of_lt hy (by norm_num)) (by linarith) z).trans ?_
        simp [lift, toLeft]
    · refine .inr ⟨(x, Sum.inr (Sum.inl (B.endMap (-y, z)))),
        ⟨hx, key (by linarith [show (20 : ℝ) < y from hy])⟩, ?_⟩
      refine (IsArm.stripIn_endMap A B C (isArm_top A B C) (lt_of_le_of_lt hx (by norm_num))
        (by linarith [show (20 : ℝ) < y from hy]) z).trans ?_
      simp [lift, toTop]

/-- A point of a strip off the ends is in the body exactly when it is in the middle part. -/
theorem stripIn_mem_body {p : ℝ × Arms A B C} (hp : p ∈ stripDomain A B C)
    (he : p.2 ∉ onEnd A B C) : stripIn A B C p ∈ body A B C ↔ |p.1| ≤ 1 := by
  constructor
  · rintro (⟨q, -, h⟩ | ⟨p', ⟨hs, hx⟩, h⟩)
    · exact absurd h.symm (stripIn_ne_planeIn A B C hp he q)
    · cases injOn_stripIn A B C (mem_stripDomain_of_core A B C hs hx) hp h
      exact hs
  · exact fun hs => .inr ⟨p, ⟨hs, mem_of_mem_nhds (core_mem_nhds A B C he)⟩, rfl⟩

variable {A B C}

/-- A branch is in the body on the inner side. -/
theorem IsBranch.mem_body_iff {F : Filling Y} {ι : F.carrier → Arms A B C}
    {j γ : ℝ × ℝ → ℝ × ℝ} {c : ℝ → ℝ} {δ : ℝ} (h : IsBranch ι j γ c δ) {p : ℝ × F.carrier}
    (hp : |p.1| < δ) (hγ : ∀ t, γ (p.1, t) ∈ region ↔ 0 ≤ p.1)
    (hc : |c p.1| ≤ 1 ↔ 0 ≤ p.1) : branch ι γ c p ∈ body A B C ↔ 0 ≤ p.1 := by
  obtain ⟨s, x⟩ := p
  by_cases hx : x ∈ range F.endMap
  · obtain ⟨⟨t, z⟩, rfl⟩ := hx
    rw [branch_endMap, planeIn_mem_body]
    exact hγ t
  · have hn : x ∉ F.endMap '' {q | -4 ≤ q.1} := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
    rw [h.branch_far hp hn, stripIn_mem_body A B C (h.mem_stripDomain hp hn)
      fun hE => hx ((h.arm.mem_onEnd x).1 hE)]
    exact hc

variable (A B C)

/-- A point of the tripod is in the plane or in a strip off the ends. -/
theorem exists_planeIn_or_core (x : Space A B C) :
    (∃ q, planeIn A B C q = x) ∨
      ∃ p ∈ stripDomain A B C, p.2 ∉ onEnd A B C ∧ stripIn A B C p = x := by
  rcases exists_planeIn_or_stripIn A B C x with h | ⟨⟨s, e⟩, hp, rfl⟩
  · exact .inl h
  by_cases he : e ∈ onEnd A B C
  · obtain ⟨F, ι, j, a, hF, rfl⟩ := exists_arm A B C e
    obtain ⟨⟨t, z⟩, rfl⟩ := (hF.mem_onEnd a).1 he
    have ht : t < -3 := lt_of_not_ge fun h => hp.2 ((hF.mem_tails _).2 ⟨(t, z), h, rfl⟩)
    exact .inl ⟨_, (IsArm.stripIn_endMap A B C hF hp.1 ht z).symm⟩
  · exact .inr ⟨(s, e), hp, he, rfl⟩

/-- The frontier of the body: over the frontier of the plane tripod, and the two ends of the
strips off the ends. -/
theorem exists_of_mem_frontier_body {x : Space A B C} (hx : x ∈ frontier (body A B C)) :
    (∃ q : ℝ × (ℝ × Y.carrier), (q.1, q.2.1) ∈ frontier region ∧ planeIn A B C q = x) ∨
      ∃ p ∈ stripDomain A B C, p.2 ∉ onEnd A B C ∧ |p.1| = 1 ∧ stripIn A B C p = x := by
  have hmem := (isCompact_body A B C).isClosed.frontier_subset hx
  rcases exists_planeIn_or_core A B C x with ⟨q, rfl⟩ | ⟨p, hp, he, rfl⟩
  · refine .inl ⟨q, ⟨subset_closure ((planeIn_mem_body A B C).1 hmem), fun hi => hx.2 ?_⟩, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset
      ((isLocalDiffeomorph_planeIn A B C).isLocalHomeomorph.isOpenMap.image_mem_nhds
        ((isOpen_interior.preimage (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).mem_nhds hi)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (planeIn_mem_body A B C).2 (interior_subset hr)
  · refine .inr ⟨p, hp, he, le_antisymm ((stripIn_mem_body A B C hp he).1 hmem) ?_, rfl⟩
    refine not_lt.1 fun hlt => hx.2 ?_
    rw [mem_interior_iff_mem_nhds]
    have hd := isLocalDiffeomorphAt_stripIn A B C hp
    have hinv : hd.localInverse (stripIn A B C p) = p :=
      hd.localInverse_left_inv hd.localInverse_mem_target
    have hcont : ContinuousAt hd.localInverse (stripIn A B C p) :=
      hd.localInverse_contMDiffAt.continuousAt
    have hn : {r : ℝ × Arms A B C | |r.1| ≤ 1 ∧ r.2 ∈ core A B C} ∈
        𝓝 (hd.localInverse (stripIn A B C p)) := by
      rw [hinv]
      exact inter_mem (mem_of_superset
        ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds hlt)
        fun r hr => (show |r.1| < 1 from hr).le) (continuousAt_snd (core_mem_nhds A B C he))
    filter_upwards [hd.localInverse_eventuallyEq_right, hcont hn] with y hy hy'
    exact .inr ⟨hd.localInverse y, hy', hy⟩

end BordismPresentation.Signature.Tripod
