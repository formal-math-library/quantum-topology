/-
Reading polygons in the annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.GraphNet

/-!
# Reading polygons in the annulus

A polygon in the annulus that is read as a word of cups and caps gives a polygonal picture with one
hole whose list of slices is that word.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsVertexPicture.reads`: the list of slices of a polygon.
* `ComparisonTheorems.AnnularIsotopy.isIsotopic_of_polygons`: a moving polygon joins isotopic words.
-/

open Set PlanarAlgebra PlanarAlgebraB Autonomous AnnularTL Filter Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ}

/-! ### Heights -/

/-- Points are passed from top to bottom, and from right to left. -/
theorem before_toSweep {A B : ℂ} :
    Before 0 (toSweep A) (toSweep B) ↔ B.im < A.im ∨ A.im = B.im ∧ B.re < A.re := by
  rw [before_zero, toSweep_apply, toSweep_apply]
  simp only [neg_lt_neg_iff, neg_inj]

/-- An edge that does not cross the height of a point passes on its left exactly when its lower end
lies there on that height. -/
theorem over_toSweep {A B P : ℂ} (hAB : A.im ≠ B.im) (h : ¬ (B.im < P.im ∧ P.im < A.im)) :
    Over (toSweep A) (toSweep B) (toSweep P) ↔ B.im = P.im ∧ B.re < P.re ∧ B.im < A.im := by
  have hc : cross (toSweep B - toSweep A) (toSweep P - toSweep A) =
      (A.im - B.im) * (A.re - P.re) - (A.re - B.re) * (A.im - P.im) := by
    simp only [cross, toSweep_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [Over, before_toSweep, before_toSweep, hc]
  constructor
  · rintro ⟨h₁ | ⟨h₁, h₁'⟩, h₂ | ⟨h₂, h₂'⟩, h₃⟩
    · exact absurd ⟨h₂, h₁⟩ h
    · exact ⟨h₂.symm, h₂', h₂ ▸ h₁⟩
    · rw [h₁, sub_self, mul_zero, sub_zero] at h₃
      nlinarith
    · exact absurd (h₁.trans h₂) hAB
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨Or.inl (h₁ ▸ h₃), Or.inr ⟨h₁.symm, h₂⟩, ?_⟩
    rw [← h₁]
    nlinarith

/-- A segment in the annulus that starts at a marked point of the inner rectangle leads away from
that rectangle. -/
theorem side_of_segment {s : Bool × Fin j} {B : ℂ}
    (h : ∀ z ∈ segment ℝ (innerMark j s) B, z ∈ annulus j k) :
    bif s.1 then 1 ≤ B.im else B.im ≤ 0 := by
  have hc : ContinuousAt (fun t : ℝ => innerMark j s + t • (B - innerMark j s)) 0 := by fun_prop
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, (innerMark j s + t • (B - innerMark j s)).re ∈ Ioo 0 ((j : ℝ) + 1) :=
    (Complex.continuous_re.continuousAt.comp hc).eventually
      (Ioo_mem_nhds (by simpa using (re_innerMark_mem s).1) (by simpa using (re_innerMark_mem s).2))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, (innerMark j s + t • (B - innerMark j s)).im ∈
      Ioo ((innerMark j s).im - 1) ((innerMark j s).im + 1) :=
    (Complex.continuous_im.continuousAt.comp hc).eventually
      (Ioo_mem_nhds (by simp) (by simp))
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := (((h₁.and h₂).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hz := h (innerMark j s + t • (B - innerMark j s)) (by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  rw [mem_annulus' rfl rfl rfl] at hz
  have him : (innerMark j s + t • (B - innerMark j s)).im =
      (innerMark j s).im + t * (B.im - (innerMark j s).im) := by simp
  rw [him] at ht₂ hz
  have h0 := ht.1
  obtain ⟨_ | _, i⟩ := s <;> simp only [innerMark, cond_true, cond_false] at ht₁ ht₂ hz ⊢ <;>
    by_contra hB <;> refine hz.2 ⟨ht₁, ?_, ?_⟩ <;> nlinarith [ht₂.1, ht₂.2]

/-! ### Ends of edges at a vertex -/

variable {W : Type} {Adj : W → W → Prop} {E : Set W} {p : W → ℂ}

namespace IsPolygonIn

variable (hP : IsPolygonIn j k Adj E p) (hG : IsCurveGraph Adj E)
  {m : Bool × Fin j → W} (hm : ∀ s, p (m s) = innerMark j s) {D : Bool × Fin k → Pair Adj × Bool}
include hP hG hm

/-- Two edges of the picture that end at a vertex are the two edges of the polygon there, or the
edge of the polygon and the spoke at a marked point of the inner rectangle. -/
theorem exists_ends_iff (R : Option W → Prop) (x : W) :
    (∃ d d', d' ≠ d ∧ (graphNet m D).vert d = some x ∧ (graphNet m D).vert d' = some x ∧
      R ((graphNet m D).far d) ∧ R ((graphNet m D).far d')) ↔
    (x ∉ E ∧ ∀ y, Adj x y → R (some y)) ∨ ∃ s, m s = x ∧ R none ∧ ∀ y, Adj x y → R (some y) := by
  have hmix : ∀ (e : Pair Adj × Bool) (s : Bool × Fin j), Pair.vert e = x → m s = x →
      R (some (Pair.vert (Net.flip e))) → ∀ y, Adj x y → R (some y) := by
    rintro e s rfl hs he y hy
    obtain ⟨u, hu⟩ := hG.outer _ (hs ▸ hP.mark_mem hm s)
    rwa [(hu y).1 hy, ← (hu _).1 (hG.adj e)]
  constructor
  · rintro ⟨⟨e | s, b⟩, ⟨e' | s', b'⟩, hne, h, h', hR, hR'⟩
    · have e₁ : Pair.vert (e, b) = x := Option.some_injective _ h
      have e₂ : Pair.vert (e', b') = x := Option.some_injective _ h'
      have hx : x ∉ E := fun hx => hne (congrArg (Prod.map Sum.inl id)
        (hG.eq_of_vert_eq (e₂.trans e₁.symm) (e₁ ▸ hx)))
      refine Or.inl ⟨hx, fun y hy => ?_⟩
      obtain ⟨d, -, hd⟩ := hG.exists_ne_vert_eq (e, b) (e₁ ▸ hx)
      obtain ⟨d', h₁, rfl⟩ := hG.exists_pair hy
      have h₂ := ((hd _).1 (e₂.trans e₁.symm)).resolve_left fun h =>
        hne (congrArg (Prod.map Sum.inl id) h)
      rcases (hd d').1 (h₁.trans e₁.symm) with rfl | rfl
      · exact hR
      · rw [← h₂]
        exact hR'
    · obtain ⟨rfl, hs⟩ := vert_spoke_eq_some.1 h'
      exact Or.inr ⟨s', hs, hR', hmix (e, b) s' (Option.some_injective _ h) hs hR⟩
    · obtain ⟨rfl, hs⟩ := vert_spoke_eq_some.1 h
      exact Or.inr ⟨s, hs, hR, hmix (e', b') s (Option.some_injective _ h') hs hR'⟩
    · obtain ⟨rfl, hs⟩ := vert_spoke_eq_some.1 h
      obtain ⟨rfl, hs'⟩ := vert_spoke_eq_some.1 h'
      exact absurd (by rw [mark_injective hm (hs'.trans hs.symm)]) hne
  · rintro (⟨hx, h⟩ | ⟨s, rfl, hR, h⟩)
    · obtain ⟨u, w, huw, hu⟩ := hG.inner x hx
      obtain ⟨d, h₁, rfl⟩ := hG.exists_pair ((hu u).2 (Or.inl rfl))
      obtain ⟨d', h₂, rfl⟩ := hG.exists_pair ((hu w).2 (Or.inr rfl))
      refine ⟨(Sum.inl d.1, d.2), (Sum.inl d'.1, d'.2), fun hd => huw ?_, congrArg some h₁,
        congrArg some h₂, h _ ((hu _).2 (Or.inl rfl)), h _ ((hu _).2 (Or.inr rfl))⟩
      rw [show d' = d from Prod.ext (Sum.inl_injective (congrArg Prod.fst hd))
        (congrArg Prod.snd hd :)]
    · obtain ⟨w, hw⟩ := exists_adj hG (m s)
      obtain ⟨d, h₁, rfl⟩ := hG.exists_pair hw
      exact ⟨(Sum.inl d.1, d.2), (Sum.inr s, true), fun h => Sum.inr_ne_inl (congrArg Prod.fst h),
        congrArg some h₁, rfl, h _ hw, hR⟩

omit hP in
/-- The number of edges on the left of a point whose height no edge crosses. -/
theorem height_eq {P : ℂ} {o : Option W} (ho : graphPlace j p o = toSweep P)
    (hP' : P = holeCentre j ∨ 1 < P.im ∨ P.im < 0) (h₁ : ∀ x y, Adj x y → (p x).im ≠ (p y).im)
    (h₂ : ∀ x y, Adj x y → ¬ ((p x).im < P.im ∧ P.im < (p y).im))
    (h₃ : ∀ z, (p z).im = P.im → (p z).re < P.re →
      ∃ x y, Adj z x ∧ Adj z y ∧ (p x).im < (p z).im ∧ (p z).im < (p y).im) :
    (graphNet m D).height (graphPlace j p) o = {z | (p z).im = P.im ∧ (p z).re < P.re}.ncard := by
  have hup : ∀ z : {z | (p z).im = P.im ∧ (p z).re < P.re}, ∃ d : Pair Adj × Bool,
      Pair.vert d = z ∧ (p z).im < (p (Pair.vert (Net.flip d))).im := by
    rintro ⟨z, hz, hz'⟩
    obtain ⟨x, y, -, hy, -, hlt⟩ := h₃ z hz hz'
    obtain ⟨d, hd, rfl⟩ := hG.exists_pair hy
    exact ⟨d, hd, hlt⟩
  choose d hd hd' using hup
  have huniq : ∀ z y y', (p z).im = P.im → (p z).re < P.re → Adj z y → Adj z y' →
      (p z).im < (p y).im → (p z).im < (p y').im → y = y' := by
    intro z y y' hz hz' hy hy' hlt hlt'
    obtain ⟨x, -, hx, -, hxz, -⟩ := h₃ z hz hz'
    by_cases hzE : z ∈ E
    · obtain ⟨u, hu⟩ := hG.outer z hzE
      rw [(hu _).1 hy, (hu _).1 hy']
    · obtain ⟨u, w, -, hu⟩ := hG.inner z hzE
      rcases (hu _).1 hx with rfl | rfl <;> rcases (hu _).1 hy with rfl | rfl <;>
        rcases (hu _).1 hy' with rfl | rfl <;> first | rfl | exact absurd hxz hlt.asymm |
          exact absurd hxz hlt'.asymm
  have hov : ∀ e : Pair Adj × Bool, Over (graphPlace j p ((graphNet m D).vert (Sum.inl e.1, e.2)))
      (graphPlace j p ((graphNet m D).far (Sum.inl e.1, e.2))) (graphPlace j p o) ↔
        (p (Pair.vert (Net.flip e))).im = P.im ∧ (p (Pair.vert (Net.flip e))).re < P.re ∧
          (p (Pair.vert (Net.flip e))).im < (p (Pair.vert e)).im := by
    intro e
    rw [ho]
    exact over_toSweep (h₁ _ _ (hG.adj e)) (h₂ _ _ (hG.symm _ _ (hG.adj e)))
  have hspo : ∀ s b, ¬ Over (graphPlace j p ((graphNet m D).vert (Sum.inr s, b)))
      (graphPlace j p ((graphNet m D).far (Sum.inr s, b))) (graphPlace j p o) := by
    have him : ∀ A B : ℂ, (A = holeCentre j ∨ B = holeCentre j) → A.im ∈ Icc (0 : ℝ) 1 →
        B.im ∈ Icc (0 : ℝ) 1 → ¬ Over (toSweep A) (toSweep B) (toSweep P) := by
      rintro A B hAB hA hB ⟨h₄, h₅, -⟩
      rcases hP' with rfl | hP' | hP'
      · rcases hAB with rfl | rfl
        · exact Before.irrefl _ _ h₄
        · exact Before.irrefl _ _ h₅
      · rcases before_toSweep.1 h₄ with h | ⟨h, -⟩ <;> linarith [hA.2]
      · rcases before_toSweep.1 h₅ with h | ⟨h, -⟩ <;> linarith [hB.1]
    have hc : (holeCentre j).im ∈ Icc (0 : ℝ) 1 := by norm_num [holeCentre]
    have hms : ∀ s, (p (m s)).im ∈ Icc (0 : ℝ) 1 := by
      rintro ⟨_ | _, i⟩ <;> rw [hm] <;> norm_num [innerMark]
    rw [ho]
    rintro s (_ | _)
    · exact him _ _ (Or.inl rfl) hc (hms s)
    · exact him _ _ (Or.inr rfl) (hms s) hc
  have hF := fun z => (hov (Net.flip (d z))).2 (by
    rw [Net.flip_flip, hd]
    exact ⟨z.2.1, z.2.2, hd' z⟩)
  rw [Net.height, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun z => ⟨Sum.inl (d z).1, _, hF z⟩) ⟨?_, ?_⟩)).symm
  · intro z z' h
    have h' : (d z').1 = (d z).1 := Sum.inl_injective (congrArg Subtype.val h).symm
    refine Subtype.ext ?_
    by_cases hdd : d z = d z'
    · rw [← hd, ← hd, hdd]
    · have h'' := hd' z
      rw [← Net.eq_flip h' hdd, hd, z.2.1, z'.2.1] at h''
      exact absurd h'' (lt_irrefl _)
  · rintro ⟨e | s, b, h⟩
    · obtain ⟨h₄, h₅, h₆⟩ := (hov (e, b)).1 h
      refine ⟨⟨_, h₄, h₅⟩, Subtype.ext (congrArg Sum.inl ?_)⟩
      have h₇ := hG.adj (d ⟨_, h₄, h₅⟩)
      rw [hd] at h₇
      exact congrArg Prod.fst (Pair.ext_vert (hd ⟨_, h₄, h₅⟩) (huniq _ _ _ h₄ h₅ h₇
        (hG.adj _) (hd' ⟨_, h₄, h₅⟩) (by rwa [Net.flip_flip])))
    · exact absurd h (hspo s b)

omit hG in
/-- The neighbour of a marked point of the inner rectangle lies on the other side of its edge. -/
theorem side_of_adj (h₁ : ∀ x y, Adj x y → (p x).im ≠ (p y).im) {s : Bool × Fin j} {y : W}
    (hy : Adj (m s) y) : bif s.1 then 1 < (p y).im else (p y).im < 0 := by
  have h := side_of_segment (s := s) (B := p y) (by rw [← hm]; exact hP.mem _ _ hy)
  have h' := h₁ _ _ hy
  rw [hm] at h'
  obtain ⟨_ | _, i⟩ := s <;> simp only [innerMark, cond_true, cond_false] at h h' ⊢
  · exact lt_of_le_of_ne h h'.symm
  · exact lt_of_le_of_ne h h'

/-- The picture turns back after a vertex exactly when its neighbours are below it. -/
theorem opens_iff (h₁ : ∀ x y, Adj x y → (p x).im ≠ (p y).im) (x : W) :
    (graphNet m D).Opens (graphPlace j p) (some x) ↔
      x ∉ E ∧ ∀ y, Adj x y → (p y).im < (p x).im := by
  have hR : ∀ y, Adj x y → (Before 0 (graphPlace j p (some x)) (graphPlace j p (some y)) ↔
      (p y).im < (p x).im) := fun y hy =>
    before_toSweep.trans (or_iff_left fun h => h₁ _ _ hy h.1)
  refine (and_iff_right (Option.some_ne_none x)).trans
    ((hP.exists_ends_iff hG hm (fun o => Before 0 (graphPlace j p (some x)) (graphPlace j p o))
      x).trans ?_)
  rw [forall₂_congr hR, or_iff_left_iff_imp]
  rintro ⟨s, rfl, h, h'⟩
  obtain ⟨y, hy⟩ := exists_adj hG (m s)
  have h₂ := h' y hy
  have h₃ := hP.side_of_adj hm h₁ hy
  have h₄ : (holeCentre j).im < (p (m s)).im ∨ (p (m s)).im = (holeCentre j).im ∧ _ :=
    before_toSweep.1 h
  rw [hm] at h₂ h₄
  obtain ⟨_ | _, i⟩ := s <;>
    simp only [innerMark, holeCentre, cond_true, cond_false] at h₂ h₃ h₄
  · norm_num at h₄
  · linarith

/-- The picture turns back before a vertex exactly when its neighbours are above it. -/
theorem closes_iff (h₁ : ∀ x y, Adj x y → (p x).im ≠ (p y).im) (x : W) :
    (graphNet m D).Closes (graphPlace j p) (some x) ↔
      x ∉ E ∧ ∀ y, Adj x y → (p x).im < (p y).im := by
  have hR : ∀ y, Adj x y → (Before 0 (graphPlace j p (some y)) (graphPlace j p (some x)) ↔
      (p x).im < (p y).im) := fun y hy =>
    before_toSweep.trans (or_iff_left fun h => h₁ _ _ hy h.1.symm)
  refine (and_iff_right (Option.some_ne_none x)).trans
    ((hP.exists_ends_iff hG hm (fun o => Before 0 (graphPlace j p o) (graphPlace j p (some x)))
      x).trans ?_)
  rw [forall₂_congr hR, or_iff_left_iff_imp]
  rintro ⟨s, rfl, h, h'⟩
  obtain ⟨y, hy⟩ := exists_adj hG (m s)
  have h₂ := h' y hy
  have h₃ := hP.side_of_adj hm h₁ hy
  have h₄ : (p (m s)).im < (holeCentre j).im ∨ (holeCentre j).im = (p (m s)).im ∧ _ :=
    before_toSweep.1 h
  rw [hm] at h₂ h₄
  obtain ⟨_ | _, i⟩ := s <;>
    simp only [innerMark, holeCentre, cond_true, cond_false] at h₂ h₃ h₄
  · linarith
  · norm_num at h₄

end IsPolygonIn

/-- Every entry of a list has a partner in the other list. -/
private theorem exists_of_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {x : α} (hx : x ∈ l) : ∃ y, R x y := by
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | cons h _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, h⟩
    · exact ih hx

/-- The list of slices of a polygon is the word that is read from it. -/
theorem IsVertexPicture.reads {a b : ShadedObj} {w : AnnularTLTangle a b}
    (hpic : IsVertexPicture Adj E p w) (hP : IsPolygonIn a.weight b.weight Adj E p)
    (hG : IsCurveGraph Adj E) {m : Bool × Fin a.weight → W} (hm : ∀ s, p (m s) = innerMark _ s)
    {D : Bool × Fin b.weight → Pair Adj × Bool} :
    (graphNet m D).Reads a.weight (graphPlace a.weight p) w.word := by
  obtain ⟨u, v, hpw, hu, hut, hv, hvt, hreg, hhor, hcr, hmid, hleft⟩ := hpic
  have huv : ∀ x ∈ u ++ v, x ∉ E ∧ (1 < (p x).im ∨ (p x).im < 0) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(hu x hx).1, Or.inl (hu x hx).2⟩
    · exact ⟨(hv x hx).1, Or.inr (hv x hx).2⟩
  have hfr : ∀ x, (p x).im = -(1 / 2) ∨ (p x).im = (a.weight : ℝ) + 3 / 2 → x ∈ E := by
    intro x hx
    have h := hP.mem_annulus hG x
    rw [mem_annulus' rfl rfl rfl] at h
    refine hP.mem_of_mem_frontier hG ?_
    rw [mem_frontier_annulus]
    exact Or.inl ⟨h.1.1, h.1.2, Or.inr (Or.inr hx)⟩
  have hmark : ∀ z ∈ E, (p z).im ∈ Icc (0 : ℝ) 1 ∧ (p z).im ≠ 1 / 2 ∨
      (p z).im = -(1 / 2) ∨ (p z).im = (a.weight : ℝ) + 3 / 2 := by
    intro z hz
    rcases mem_annulusMarks_iff.1 (hP.mem_iff.1 hz) with ⟨⟨_ | _, i⟩, hi⟩ | ⟨⟨_ | _, i⟩, hi⟩ <;>
      rw [← hi]
    · exact Or.inl (by norm_num [innerMark])
    · exact Or.inl (by norm_num [innerMark])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hlev : ∀ z ∈ E, ∀ x ∈ u ++ v, (p z).im ≠ (p x).im := by
    intro z hz x hx h
    have h' := hmark z hz
    rw [h] at h'
    rcases h' with ⟨h', -⟩ | h'
    · exact (huv x hx).2.elim (fun h => absurd h h'.2.not_gt) fun h => absurd h h'.1.not_gt
    · exact (huv x hx).1 (hfr x h')
  have hinj : ∀ z ∈ u ++ v, ∀ x ∈ u ++ v, (p z).im = (p x).im → z = x := by
    have : Std.Symm fun x y : W => (p x).im ≠ (p y).im := ⟨fun _ _ => Ne.symm⟩
    have h := (hpw.imp (S := fun x y => (p x).im ≠ (p y).im) fun h => h.ne').forall
    exact fun z hz x hx hzx => by_contra fun hne => h hz hx hne hzx
  have hturn : ∀ x, x ∈ u ++ v ↔ (graphNet m D).Closes (graphPlace a.weight p) (some x) ∨
      (graphNet m D).Opens (graphPlace a.weight p) (some x) := by
    intro x
    rw [hP.closes_iff hG hm hhor, hP.opens_iff hG hm hhor]
    constructor
    · intro hx
      obtain ⟨⟨n, _ | _⟩, -, h⟩ : ∃ g, VertexTurns Adj p x g := by
        rcases List.mem_append.1 hx with hx | hx
        · exact exists_of_mem hut hx
        · exact exists_of_mem hvt hx
      · exact Or.inl ⟨(huv x hx).1, h⟩
      · exact Or.inr ⟨(huv x hx).1, h⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> by_contra hxuv <;>
        obtain ⟨y, z, hy, hz, hlt, hlt'⟩ := hreg x hx hxuv
      · exact hlt.asymm (h y hy)
      · exact hlt'.asymm (h z hz)
  have hslice : ∀ l : List W, (∀ x ∈ l, x ∈ u ++ v) → ∀ g : List (ℕ × Bool),
      List.Forall₂ (VertexTurns Adj p) l g →
      List.Forall₂ ((graphNet m D).IsSlice a.weight (graphPlace a.weight p)) (l.map some)
        (plainWord g) := by
    intro l hl g hg
    rw [plainWord, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine ((List.forall₂_and_left _ _).2 ⟨hl, hg⟩).imp ?_
    rintro x ⟨n, c⟩ ⟨hx, hn, hc⟩
    refine ⟨hn.symm.trans (IsPolygonIn.height_eq hG hm (P := p x) (o := some x) rfl
      (Or.inr (huv x hx).2) hhor (fun y z hyz => hcr y z hyz x hx) fun z hz hz' =>
        hreg z (fun hzE => hlev z hzE x hx hz) fun hzuv => ?_).symm, Or.inr ?_⟩
    · rw [hinj z hzuv x hx hz] at hz'
      exact lt_irrefl _ hz'
    · cases c
      · exact Or.inl ⟨(hP.closes_iff hG hm hhor x).2 ⟨(huv x hx).1, hc⟩, rfl⟩
      · exact Or.inr ⟨(hP.opens_iff hG hm hhor x).2 ⟨(huv x hx).1, hc⟩, rfl⟩
  refine ⟨u.map some ++ none :: v.map some, ?_, ?_, ?_⟩
  · have hB : ∀ x y, (p y).im < (p x).im → Before 0 (graphPlace a.weight p (some x))
        (graphPlace a.weight p (some y)) := fun x y h => before_toSweep.2 (Or.inl h)
    obtain ⟨h₁, h₂, h₃⟩ := List.pairwise_append.1 hpw
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (h₁.imp (hB _ _)),
      List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 (h₂.imp (hB _ _))⟩, ?_⟩
    · intro o ho
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ho
      exact before_toSweep.2 (Or.inl ((hv y hy).2.trans (by norm_num [holeCentre])))
    · intro o ho o' ho'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact before_toSweep.2 (Or.inl (lt_trans (by norm_num [holeCentre]) (hu x hx).2))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ho'
        exact hB _ _ (h₃ x hx y hy)
  · rintro (_ | x)
    · exact iff_of_true (by simp) (Or.inl rfl)
    · refine Iff.trans ?_ ((hturn x).trans (or_iff_right (Option.some_ne_none x)).symm)
      simp
  · refine List.rel_append (hslice u (fun x hx => List.mem_append_left _ hx) _ hut)
      (List.Forall₂.cons ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
        (hslice v (fun x hx => List.mem_append_right _ hx) _ hvt))
    have hhalf : ∀ z, (p z).im = 1 / 2 → z ∉ E := by
      intro z hz hzE
      have h := hmark z hzE
      rw [hz] at h
      have ha : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
      rcases h with ⟨-, h⟩ | h | h
      · exact h rfl
      · norm_num at h
      · linarith
    refine hleft.symm.trans (Eq.trans ?_ (IsPolygonIn.height_eq hG hm (P := holeCentre a.weight) rfl
      (Or.inl rfl) hhor hmid fun z hz hz' => hreg z (hhalf z hz) fun hzuv => ?_).symm)
    · refine congrArg Set.ncard (Set.ext fun z => and_congr_right fun hz => ?_)
      have ha : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
      refine ⟨fun h => h.trans (by simp only [holeCentre]; linarith), fun h => ?_⟩
      have h₁ := hP.mem_annulus hG z
      rw [mem_annulus' rfl rfl rfl, hz] at h₁
      have h₂ : (p z).re < a.weight + 1 := h.trans (by simp only [holeCentre]; linarith)
      refine lt_of_le_of_ne (not_lt.1 fun h₃ => h₁.2 ⟨⟨h₃, h₂⟩, by norm_num⟩) fun h₃ => ?_
      refine hhalf z hz (hP.mem_of_mem_frontier hG ?_)
      rw [mem_frontier_annulus, hz, h₃]
      exact Or.inr ⟨⟨le_rfl, by linarith⟩, by norm_num, Or.inl rfl⟩
    · have hz'' : (p z).im = 1 / 2 := hz
      rcases (huv z hzuv).2 with h | h <;> linarith

/-- When a polygon moves in the annulus with its marked vertices fixed, the words read at the
beginning and at the end are isotopic. -/
theorem isIsotopic_of_polygons [Finite W] {a b : ShadedObj} {w w' : AnnularTLTangle a b}
    (hG : IsCurveGraph Adj E) {p : ℝ → W → ℂ} (hp : ∀ v, ContinuousOn (fun t => p t v) (Icc 0 1))
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, IsPolygonIn a.weight b.weight Adj E (p t))
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ E, p t v = p 0 v) (hw : IsVertexPicture Adj E (p 0) w)
    (hw' : IsVertexPicture Adj E (p 1) w') : w.IsIsotopic w' := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : ∀ s, ∃ v ∈ E, p 0 v = innerMark a.weight s := fun s =>
    (hP 0 h₀).marks.ge (mem_annulusMarks_iff.2 (Or.inl ⟨s, rfl⟩))
  have hD : ∀ s, ∃ d : Pair Adj × Bool, Pair.vert d ∈ E ∧
      p 0 (Pair.vert d) = outerMark a.weight b.weight s := by
    intro s
    obtain ⟨v, hv, hvs⟩ := (hP 0 h₀).marks.ge (mem_annulusMarks_iff.2 (Or.inr ⟨s, rfl⟩))
    obtain ⟨x, hx⟩ := IsPolygonIn.exists_adj hG v
    obtain ⟨d, rfl, -⟩ := hG.exists_pair hx
    exact ⟨d, hv, hvs⟩
  choose m hmE hm using hm
  choose D hDE hD using hD
  have hm' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, p t (m s) = innerMark a.weight s := fun t ht s =>
    (hE t ht _ (hmE s)).trans (hm s)
  have hD' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, p t (Pair.vert (D s)) = outerMark a.weight b.weight s :=
    fun t ht s => (hE t ht _ (hDE s)).trans (hD s)
  refine Net.isIsotopic_of_motion (N := graphNet m D) (q := fun t => graphPlace a.weight (p t))
    List.length_ofFn List.length_ofFn ?_ (fun t ht => (hP t ht).isDrawn hG (hm' t ht) (hD' t ht)) ?_
    (hw.reads (hP 0 h₀) hG hm) (hw'.reads (hP 1 h₁) hG (hm' 1 h₁))
  · rintro (_ | v)
    · exact continuousOn_const (c := toSweep (holeCentre a.weight))
    · exact (Complex.continuous_im.comp_continuousOn (hp v)).neg.prodMk
        (Complex.continuous_re.comp_continuousOn (hp v)).neg
  · intro t ht d hd
    obtain ⟨s, rfl⟩ : ∃ s, (Sum.inl (D s).1, (D s).2) = d := by
      rcases hd with hd | hd <;> obtain ⟨i, hi⟩ := List.mem_ofFn.1 hd <;> exact ⟨_, hi⟩
    exact congrArg toSweep (hE t ht _ (hDE s))

end ComparisonTheorems.AnnularIsotopy
