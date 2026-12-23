import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Collar
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Standard

/-!
# Transport of a family of bordisms to a new place of its objects

Families of embedded bordisms with fixed intervals are considered over their first objects in one
direction, the parts over the first interval. When the objects move along a simplex, the bordisms
follow: the trace of the moving objects is inserted before a collar after the first interval.

## Main definitions

* `AdditionalLemmas.PBordSegal.carrySet`: the points of the transported family.

## Main results

* `AdditionalLemmas.PBordSegal.exists_carry`: the transported family.
* `AdditionalLemmas.PBordSegal.reindex_carry`: its objects are at the new place.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.PBordSegal

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-! ### Changes of one coordinate -/

/-- The change of the `i`-th box coordinate alone. -/
def only (i : Fin d) (f : ℝ → ExtSimplex m → ℝ) : Fin d → ℝ → ExtSimplex m → ℝ :=
  Function.update (fun _ x _ => x) i f

/-- The points of a family in which one box coordinate has changed. -/
theorem mem_change_only {i : Fin d} {σ : PBordSimplex r n d k l} {K : ∀ j, IntSimplex (k' j) m}
    {f : ℝ → ExtSimplex m → ℝ} {γ : ℝ → ExtSimplex m → ExtSimplex l}
    {h : IsChange i σ.I K (only i f) γ} {x : Total r d m} :
    x ∈ (change σ h).M ↔ x.2 ∈ boxFamily K ∧
      (x.1, Function.update x.2.1 i (f (x.2.1 i) x.2.2), γ (x.2.1 i) x.2.2) ∈ σ.M := by
  have e : (fun j => only i f j (x.2.1 j) x.2.2) = Function.update x.2.1 i (f (x.2.1 i) x.2.2) :=
    funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [only, Function.update_self, Function.update_self]
      · rw [only, Function.update_of_ne hj, Function.update_of_ne hj]
  rw [← e]
  rfl

/-- A move of one coordinate, while the others stay. -/
theorem isMove_only {i : Fin d} {I K : ∀ j, IntSimplex (k j) l} {f : ℝ → ExtSimplex l → ℝ}
    (hi : IsMove (I i) (K i) f) (hj : ∀ j ≠ i, K j = I j) (j : Fin d) :
    IsMove (I j) (K j) (only i f j) := by
  rcases eq_or_ne j i with rfl | h
  · rwa [only, Function.update_self]
  · rw [only, Function.update_of_ne h, hj j h]
    exact isMove_id _

/-! ### Between two maps of extended simplices -/

section Between

variable {l' : ℕ} (α' α : Fin (l + 1) → Fin (m + 1)) (t : ℝ) (s : ExtSimplex l)

/-- The point at the time `t` of the segment between the images of `s` under two maps of
vertices. -/
def between : ExtSimplex m :=
  ⟨(1 - t) • (ExtSimplex.map α' s).1 + t • (ExtSimplex.map α s).1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ExtSimplex.sum_eq_one, mul_one, sub_add_cancel]⟩

/-- The segments begin with the first map. -/
theorem between_zero : between α' α 0 s = ExtSimplex.map α' s :=
  ExtSimplex.ext (by simp [between])

/-- The segments end with the second map. -/
theorem between_one : between α' α 1 s = ExtSimplex.map α s :=
  ExtSimplex.ext (by simp [between])

/-- The segments of a map with itself are constant. -/
theorem between_self : between α α t s = ExtSimplex.map α s :=
  ExtSimplex.ext (Convex.combo_self (sub_add_cancel 1 t) _)

/-- The segments are natural. -/
theorem between_map (f : Fin (l' + 1) → Fin (l + 1)) (s : ExtSimplex l') :
    between α' α t (ExtSimplex.map f s) = between (α' ∘ f) (α ∘ f) t s := by
  simp only [between, ExtSimplex.map_comp]

/-- The segments depend smoothly on the time and the point. -/
theorem isSmoothTrack_between {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    IsSmoothTrack fun x s => (between α' α (τ x) s).1 :=
  ⟨fun q => (1 - τ q.1) • ExtSimplex.pushforward α' q.2 + τ q.1 • ExtSimplex.pushforward α q.2,
    ((contDiff_const.sub (hτ.comp contDiff_fst)).smul
      ((ExtSimplex.pushforward α').contDiff.comp contDiff_snd)).add
      ((hτ.comp contDiff_fst).smul ((ExtSimplex.pushforward α).contDiff.comp contDiff_snd)),
    fun _ _ => rfl⟩

end Between

/-! ### The intervals -/

variable {k₀ : Fin d → ℕ} {i : Fin d} {J : ∀ j, IntSimplex (k j) 0} {z₀ z₁ : ℝ}
  {c : ∀ j, Fin (k₀ j + 1) →o Fin (k j + 1)}

/-- The points of the box with fixed intervals in all directions but `i`. -/
theorem mem_boxFamily_update {I : IntSimplex (k i) l} {q : (Fin d → ℝ) × ExtSimplex l} :
    q ∈ boxFamily (Function.update (fun j => still (J j) l) i I) ↔
      q.1 i ∈ Ioo (I.a 0 q.2) (I.b (Fin.last _) q.2) ∧
        ∀ j ≠ i, q.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt) := by
  refine ⟨fun h => ⟨?_, fun j hj => ?_⟩, fun h j => ?_⟩
  · simpa only [Function.update_self, mem_Ioo] using h i
  · simpa only [Function.update_of_ne hj, still_a, still_b, mem_Ioo] using h j
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact h.1
    · rw [Function.update_of_ne hj, still_a, still_b]
      exact h.2 j hj

/-- The points of the box with fixed intervals. -/
theorem mem_boxFamily_still (i : Fin d) {q : (Fin d → ℝ) × ExtSimplex l} :
    q ∈ boxFamily (fun j => still (J j) l) ↔
      q.1 i ∈ Ioo ((J i).a 0 pt) ((J i).b (Fin.last _) pt) ∧
        ∀ j ≠ i, q.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt) := by
  have h := mem_boxFamily_update (J := J) (i := i) (I := still (J i) l) (q := q)
  rwa [Function.update_eq_self i fun j => still (J j) l, still_a, still_b] at h

/-- The maps `c` select the first interval in the direction `i` and all intervals in the other
directions. -/
def IsFirst (i : Fin d) (c : ∀ j, Fin (k₀ j + 1) →o Fin (k j + 1)) : Prop :=
  (∀ x, c i x = 0) ∧ ∀ j ≠ i, Function.Surjective (c j)

/-- The points of the box of the objects. -/
theorem IsFirst.mem_boxFamily (hc : IsFirst i c) {q : (Fin d → ℝ) × ExtSimplex l} :
    q ∈ boxFamily (fun j => still ((J j).reindex (c j)) l) ↔
      q.1 i ∈ Ioo ((J i).a 0 pt) ((J i).b 0 pt) ∧
        ∀ j ≠ i, q.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt) := by
  have h₀ : ∀ j ≠ i, c j 0 = 0 := fun j hj => by
    obtain ⟨x, hx⟩ := hc.2 j hj 0
    exact le_antisymm (((c j).monotone (Fin.zero_le x)).trans_eq hx) (Fin.zero_le _)
  have h₁ : ∀ j ≠ i, c j (Fin.last _) = Fin.last _ := fun j hj => by
    obtain ⟨x, hx⟩ := hc.2 j hj (Fin.last _)
    exact le_antisymm (Fin.le_last _) (hx.symm.trans_le ((c j).monotone (Fin.le_last x)))
  rw [mem_boxFamily_still i, IntSimplex.reindex_a, IntSimplex.reindex_b, hc.1, hc.1]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [IntSimplex.reindex_a, IntSimplex.reindex_b, h₀ j hj, h₁ j hj]

/-! ### The transport of a family -/

section Carry

/-- The time at which the transport of a family is at a height: it passes from the first interval to
the level `z₀`. -/
def time {k : ℕ} (J : IntSimplex k 0) (z₀ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - J.b 0 pt) / (z₀ - J.b 0 pt))

/-- The transport has not begun over the first interval. -/
theorem time_eq_zero {k : ℕ} {J : IntSimplex k 0} (hz : IsCollar J z₀ z₁) {x : ℝ}
    (h : x ≤ J.b 0 pt) : time J z₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hz.1).le)

/-- The transport has ended at the beginning of the collar. -/
theorem time_eq_one {k : ℕ} {J : IntSimplex k 0} (hz : IsCollar J z₀ z₁) {x : ℝ}
    (h : z₀ ≤ x) : time J z₀ x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hz.1)).2 (sub_le_sub_right h _))

variable (hc : IsFirst i c) (hJ : IsSeparated (J i)) (hz : IsCollar (J i) z₀ z₁)

/-- The first interval, prolonged by the collar. -/
abbrev front (l : ℕ) : ∀ j, IntSimplex (k j) l :=
  Function.update (fun j => still (J j) l) i (IntSimplex.const (k i) l ((J i).a 0 pt) z₁ hz.lt)

/-- The intervals, the first one being replaced by the collar. -/
abbrev back (l : ℕ) : ∀ j, IntSimplex (k j) l :=
  Function.update (fun j => still (J j) l) i (still (replaceFirst hz hz.2.1) l)

include hc in
/-- The trace of the moving objects is a change of coordinates of the family of objects. -/
theorem isChange_front (α' α : Fin (l + 1) → Fin (m + 1)) {I : ∀ j, IntSimplex (k₀ j) m}
    (hI : I = fun j => still ((J j).reindex (c j)) m) :
    IsChange i I (front hz l) (only i fun _ _ => stepHeight (J i) 0)
      fun x s => between α' α (time (J i) z₀ x) s := by
  have hi : ∀ s, stepHeight (J i) 0 ∈ cuts (I i) s := fun s => by
    rw [hI, mem_cuts_still]
    refine ⟨0, ?_⟩
    rw [IntSimplex.reindex_a, IntSimplex.reindex_b, hc.1]
    exact Ioo_subset_Icc_self (stepHeight_mem (J i) 0)
  have hself : only i (fun _ (_ : ExtSimplex l) => stepHeight (J i) 0) i =
      fun _ _ => stepHeight (J i) 0 := Function.update_self _ _ _
  have hne : ∀ j ≠ i, only i (fun _ (_ : ExtSimplex l) => stepHeight (J i) 0) j = fun x _ => x :=
    fun j h => Function.update_of_ne h _ _
  refine ⟨fun j => ?_, isSmoothTrack_between _ _ (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)), fun q hq => ?_, fun q hq j h => ?_,
    fun q hq j h => ?_, fun q hq h => absurd ?_ h⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [hself]
      exact ⟨fun _ => stepHeight (J j) 0, contDiff_const, fun _ _ => rfl⟩
    · rw [hne j hj]
      exact ⟨Prod.fst, contDiff_fst, fun _ _ => rfl⟩
  · rw [hI, hc.mem_boxFamily]
    refine ⟨?_, fun j hj => ?_⟩
    · change only i _ i _ _ ∈ _
      rw [hself]
      exact stepHeight_mem (J i) 0
    · change only i _ j _ _ ∈ _
      rw [hne j hj]
      exact (mem_boxFamily_update.1 hq).2 j hj
  · rcases eq_or_ne j i with rfl | hj
    · rw [hself]
      exact hi _
    · rw [front, Function.update_of_ne hj, mem_cuts_still] at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨y, rfl⟩ := hc.2 j hj a
      rw [hne j hj, hI, mem_cuts_still]
      exact ⟨y, ha⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [hself]
      exact hi _
    · rw [hne j hj] at h
      simp at h
  · rw [hself]
    exact hi _

include hJ in
/-- The move to the stairs, over the part from the collar on. -/
theorem isChange_back {I : ∀ j, IntSimplex (k j) l} (hI : I = fun j => still (J j) l) :
    IsChange i I (back hz l) (only i fun x _ => climb hz x) fun _ s => s := by
  refine isChange_of_isMove (isMove_only ?_ fun j hj => by
    rw [back, Function.update_of_ne hj, hI]) i
  have h := isMove_climb hJ hz (l := l) (t := fun _ => 1) (ExtSimplex.isSmooth_const 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (K := still (replaceFirst hz hz.2.1) l) (fun s a => ?_)
    fun s a => ?_
  · simpa only [sub_self, zero_mul, one_mul, zero_add, Function.update_self, hI] using h
  · rw [still_a]
    change _ ≤ if a = 0 then z₀ else (J i).a a pt
    split_ifs with ha
    exacts [ha ▸ ((J i).lt 0 pt).le.trans hz.1.le, le_rfl]
  · rw [still_b]
    by_cases ha : a = 0
    exacts [.inr ⟨rfl, ha, (if_pos ha).le⟩, .inl (if_neg ha).le]

/-- A family has the same points over its first interval as the family of its objects. -/
theorem mem_iff_of_reindex (hc : IsFirst i c) {α : Fin (l + 1) → Fin (m + 1)}
    {N : PBordSimplex r n d k₀ m} {M : PBordSimplex r n d k l} (hM : M.I = fun j => still (J j) l)
    (h : M.reindex c = N.spatial α) {x : Total r d l}
    (hx : ∀ j ≠ i, x.2.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt)) {t : ℝ}
    (ht : t ∈ Ioo ((J i).a 0 pt) ((J i).b 0 pt)) :
    (x.1, Function.update x.2.1 i t, x.2.2) ∈ M.M ↔
      (x.1, Function.update x.2.1 i t, ExtSimplex.map α x.2.2) ∈ N.M := by
  have h' : M.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (M.I j).reindex (c j)) = Total.map α ⁻¹' N.M :=
    congrArg PBordSimplex.M h
  rw [hM] at h'
  refine ⟨fun hxM => h'.subset ⟨hxM, hc.mem_boxFamily.2 ?_⟩, fun hxN => (h'.superset hxN).1⟩
  simp only [Function.update_self]
  exact ⟨ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩

/-- The points of the transported family: up to the collar they are the trace of the objects on the
way to their new place, and from the collar on the points of the given family. -/
def carrySet (α' α : Fin (l + 1) → Fin (m + 1)) (N : Set (Total r d m)) (M : Set (Total r d l)) :
    Set (Total r d l) :=
  {x | (∀ j ≠ i, x.2.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt)) ∧
    (x.2.1 i ∈ Ioo ((J i).a 0 pt) z₁ ∧ (x.1, Function.update x.2.1 i (stepHeight (J i) 0),
        between α' α (time (J i) z₀ (x.2.1 i)) x.2.2) ∈ N ∨
      x.2.1 i ∈ Ioo z₀ ((J i).b (Fin.last _) pt) ∧
        (x.1, Function.update x.2.1 i (climb hz (x.2.1 i)), x.2.2) ∈ M)}

include hc hJ in
/-- **The transport of a family** to a new place of its objects. -/
theorem exists_carry (hk : k i ≠ 0) (α' α : Fin (l + 1) → Fin (m + 1))
    {N : PBordSimplex r n d k₀ m} (hN : N.I = fun j => still ((J j).reindex (c j)) m)
    {M : PBordSimplex r n d k l} (hM : M.I = fun j => still (J j) l)
    (h : M.reindex c = N.spatial α) :
    ∃ M' : PBordSimplex r n d k l, M'.I = (fun j => still (J j) l) ∧
      M'.M = carrySet hz α' α N.M M.M := by
  let σ₁ : PBordSimplex r n d k l := change N (isChange_front hc hz α' α hN)
  let σ₂ : PBordSimplex r n d k l := change M (isChange_back hJ hz hM)
  have b₁ : ∀ {q}, q ∈ boxFamily σ₁.I ↔ q.1 i ∈ Ioo ((J i).a 0 pt) z₁ ∧
      ∀ j ≠ i, q.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt) := mem_boxFamily_update
  have b₂ : ∀ {q}, q ∈ boxFamily σ₂.I ↔ q.1 i ∈ Ioo z₀ ((J i).b (Fin.last _) pt) ∧
      ∀ j ≠ i, q.1 j ∈ Ioo ((J j).a 0 pt) ((J j).b (Fin.last _) pt) := fun {q} => by
    rw [← show (replaceFirst hz hz.2.1).b (Fin.last _) pt = (J i).b (Fin.last _) pt from
      if_neg fun h => hk (congrArg Fin.val h)]
    exact mem_boxFamily_update
  -- on the collar both parts are given by the objects
  have key : ∀ x : Total r d l, x.2 ∈ boxFamily σ₁.I → x.2 ∈ boxFamily σ₂.I →
      (x ∈ σ₁.M ↔ x ∈ σ₂.M) := fun x h₁ h₂ => by
    refine mem_change_only.trans (((and_iff_right h₁).trans ?_).trans
      ((and_iff_right h₂).symm.trans mem_change_only.symm))
    have h₁ := b₁.1 h₁
    rw [time_eq_one hz (b₂.1 h₂).1.1.le, between_one,
      climb_eq hJ hz h₁.1.1.le (.inr ⟨rfl, h₁.1.2.le⟩)]
    exact (mem_iff_of_reindex hc hM h h₁.2 (stepHeight_mem _ 0)).symm
  have e₁ : σ₁.I = front hz l := rfl
  have e₂ : σ₂.I = back hz l := rfl
  obtain ⟨M', hI, hM'⟩ := PBordSimplex.exists_glue (fun j => still (J j) l) σ₁ σ₂
    (fun q hq => (mem_boxFamily_still i).2
      ⟨⟨(b₁.1 hq).1.1, (b₁.1 hq).1.2.trans (hz.lt_right hk)⟩, (b₁.1 hq).2⟩)
    (fun q hq => (mem_boxFamily_still i).2
      ⟨⟨hz.lt_left.trans (b₂.1 hq).1.1, (b₂.1 hq).1.2⟩, (b₂.1 hq).2⟩)
    (fun q hq => by
      have hq := (mem_boxFamily_still i).1 hq
      rcases lt_or_ge (q.1 i) z₁ with h | h
      · exact .inl (b₁.2 ⟨⟨hq.1.1, h⟩, hq.2⟩)
      · exact .inr (b₂.2 ⟨⟨hz.2.1.trans_le h, hq.1.2⟩, hq.2⟩))
    (Set.ext fun x => ⟨fun hx => ⟨(key x (σ₁.subset_box x hx.1) hx.2).1 hx.1, σ₁.subset_box x hx.1⟩,
      fun hx => ⟨(key x hx.2 (σ₂.subset_box x hx.1)).2 hx.1, σ₂.subset_box x hx.1⟩⟩)
    fun j a x hx ha hb => by
      rw [still_a] at ha
      rw [still_b] at hb
      rcases eq_or_ne j i with rfl | hj
      · rcases eq_or_ne a 0 with rfl | h₀
        · have hx : x ∈ σ₁.M := hx.resolve_right fun h =>
            (b₂.1 (σ₂.subset_box x h)).1.1.not_gt (hb.trans_lt hz.1)
          refine .inl ⟨hx, 0, ?_⟩
          rw [e₁, front, Function.update_self]
          exact ⟨ha, (b₁.1 (σ₁.subset_box x hx)).1.2.le⟩
        · refine .inr ⟨hx.resolve_left fun h =>
            (b₁.1 (σ₁.subset_box x h)).1.2.not_gt ((hz.2.2 a h₀).trans_le ha), a, ?_⟩
          rw [e₂, back, Function.update_self, still_a, still_b]
          exact ⟨(if_neg h₀).trans_le ha, hb.trans_eq (if_neg h₀).symm⟩
      · refine hx.imp (fun h => ⟨h, a, ?_⟩) fun h => ⟨h, a, ?_⟩
        · rw [e₁, front, Function.update_of_ne hj, still_a, still_b]
          exact ⟨ha, hb⟩
        · rw [e₂, back, Function.update_of_ne hj, still_a, still_b]
          exact ⟨ha, hb⟩
  refine ⟨M', hI, hM'.trans (Set.ext fun x => ?_)⟩
  refine (or_congr (mem_change_only.trans (and_congr_left' b₁))
    (mem_change_only.trans (and_congr_left' b₂))).trans ?_
  change _ ↔ _ ∧ (_ ∨ _)
  tauto

include hJ in
/-- The transported family does not change along its intervals. -/
theorem isProduct_carry {α' α : Fin (l + 1) → Fin (m + 1)} {N : Set (Total r d m)}
    {M : Set (Total r d l)} {M' : PBordSimplex r n d k l} (hI : M'.I = fun j => still (J j) l)
    (hM' : M'.M = carrySet hz α' α N M) : IsProduct i M' := by
  intro a x hx t hxi ht
  rw [hI, still_a, still_b] at hxi ht
  rw [hM'] at hx ⊢
  refine ⟨fun j hj => by simpa only [Function.update_of_ne hj] using hx.1 j hj, ?_⟩
  simp only [Function.update_self, Function.update_idem]
  rcases eq_or_ne a 0 with rfl | ha
  · refine hx.2.imp (fun h => ⟨⟨ht.1, ht.2.trans (hz.1.trans hz.2.1)⟩, ?_⟩) fun h =>
      absurd (hxi.2.trans hz.1) h.1.1.not_gt
    rw [time_eq_zero hz ht.2.le, ← time_eq_zero hz hxi.2.le]
    exact h.2
  · refine hx.2.imp (fun h => absurd ((hz.2.2 a ha).trans hxi.1) h.1.2.not_gt) fun h =>
      ⟨⟨(hz.2.1.trans (hz.2.2 a ha)).trans ht.1,
        ht.2.trans_le ((J i).b_mono _ _ (Fin.le_last a) pt)⟩, ?_⟩
    rw [climb_eq hJ hz ht.1.le (.inl ht.2.le), ← climb_eq hJ hz hxi.1.le (.inl hxi.2.le)]
    exact h.2

/-- A family that does not change along its intervals has the same points at all their heights. -/
theorem IsProduct.update_mem_iff {σ : PBordSimplex r n d k l} (hσ : IsProduct i σ)
    (hI : σ.I = fun j => still (J j) l) {a : Fin (k i + 1)} {x : Total r d l} {t : ℝ}
    (hx : x.2.1 i ∈ Ioo ((J i).a a pt) ((J i).b a pt))
    (ht : t ∈ Ioo ((J i).a a pt) ((J i).b a pt)) :
    (x.1, Function.update x.2.1 i t, x.2.2) ∈ σ.M ↔ x ∈ σ.M := by
  have hσ := hσ a
  simp only [hI, still_a, still_b] at hσ
  refine ⟨fun h => ?_, fun h => hσ x h t hx ht⟩
  have h' := hσ _ h (x.2.1 i) (by simpa only [Function.update_self] using ht) hx
  simpa only [Function.update_idem, Function.update_eq_self] using h'

include hc in
/-- The objects of the transported family are at the new place. -/
theorem reindex_carry {α' α : Fin (l + 1) → Fin (m + 1)} {N : PBordSimplex r n d k₀ m}
    (hN : N.I = fun j => still ((J j).reindex (c j)) m) (hNi : IsProduct i N)
    {M : Set (Total r d l)} {M' : PBordSimplex r n d k l} (hI : M'.I = fun j => still (J j) l)
    (hM' : M'.M = carrySet hz α' α N.M M) : M'.reindex c = N.spatial α' := by
  have hi : (fun j => (M'.I j).reindex (c j)) = fun j => still ((J j).reindex (c j)) l := by
    rw [hI]
    rfl
  refine PBordSimplex.ext ?_ (Set.ext fun x => ?_)
  · refine hi.trans (funext fun j => ?_)
    change _ = (N.I j).spatial α'
    rw [hN, ← IntSimplex.spatial_comp]
    rfl
  · change x ∈ M'.M ∧ x.2 ∈ boxFamily (fun j => (M'.I j).reindex (c j)) ↔ Total.map α' x ∈ N.M
    have h₀ : ∀ t, t ∈ Ioo ((J i).a 0 pt) ((J i).b 0 pt) ↔
        t ∈ Ioo (((J i).reindex (c i)).a 0 pt) (((J i).reindex (c i)).b 0 pt) := fun t => by
      rw [IntSimplex.reindex_a, IntSimplex.reindex_b, hc.1]
    have key : x.2.1 i ∈ Ioo ((J i).a 0 pt) ((J i).b 0 pt) → ((x.1, Function.update x.2.1 i
        (stepHeight (J i) 0), between α' α (time (J i) z₀ (x.2.1 i)) x.2.2) ∈ N.M ↔
          Total.map α' x ∈ N.M) := fun h => by
      rw [time_eq_zero hz h.2.le, between_zero]
      exact hNi.update_mem_iff (x := Total.map α' x) hN ((h₀ _).1 h) ((h₀ _).1 (stepHeight_mem _ 0))
    rw [hi, hM', hc.mem_boxFamily]
    refine ⟨fun h => (key h.2.1).1 (h.1.2.resolve_right fun h' =>
      (h.2.1.2.trans hz.1).not_gt h'.1.1).2, fun h => ?_⟩
    have hx := N.subset_box _ h
    rw [hN, hc.mem_boxFamily] at hx
    exact ⟨⟨hx.2, .inl ⟨⟨hx.1.1, hx.1.2.trans (hz.1.trans hz.2.1)⟩, (key hx.1).2 h⟩⟩, hx⟩

/-- The transport is compatible with the maps of the parameters. -/
theorem preimage_carrySet {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {α' α : Fin (l + 1) → Fin (m + 1)} {N : Set (Total r d m)} {M : Set (Total r d l)} :
    Total.map f ⁻¹' carrySet hz α' α N M =
      carrySet hz (α' ∘ f) (α ∘ f) N (Total.map f ⁻¹' M) := by
  ext x
  change _ ∧ (_ ∧ (x.1, _, between α' α _ (ExtSimplex.map f x.2.2)) ∈ N ∨ _) ↔ _
  rw [between_map]
  rfl

end Carry

end AdditionalLemmas.PBordSegal
