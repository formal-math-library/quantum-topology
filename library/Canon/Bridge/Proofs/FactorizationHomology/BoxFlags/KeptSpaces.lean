import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Split
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Spaces of flags of boxes that keep flats

Hyperplanes perpendicular to the axes are given by their coordinates `S`, and `𝒯` consists of sets
of directions; a flat is an intersection of hyperplanes, one in each direction of a member of `𝒯`.
We consider the space of flags of boxes none of whose boxes touches a flat only with its boundary.

The roots of such a flag have centres in the flats that they meet, which depend continuously on the
flag. A flag is moved by scaling all its boxes about the centres of their roots and moving the
centres.

## Main definitions

* `FactorizationHomology.BoxForest.keptIn`: the space of flags.
* `FactorizationHomology.BoxForest.scale`: a flag, scaled about centres of its roots.
* `FactorizationHomology.BoxForest.Fits`: the scaled roots lie where they should.

## Main results

* `FactorizationHomology.BoxForest.exists_continuous_isCentre`: the roots have centres that depend
  continuously on the flag.
* `FactorizationHomology.BoxForest.isWeakEquivalence_keptIn`: an isotopy that keeps the flats gives
  a weak equivalence.
-/

open CategoryTheory Set Topology
open Canon (IsWeakEquivalence)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {ι : Type} (S : Fin n → Finset ℝ)

/-- The open box between two points meets a flat in the directions `T`. -/
def EndsMeet (T : Set (Fin n)) (e : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ d ∈ T, ∃ s ∈ S d, e.1 d < s ∧ s < e.2 d

/-- The closed box between two points misses the flats in the directions `T`. -/
def EndsMiss (T : Set (Fin n)) (e : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∃ d ∈ T, ∀ s ∈ S d, s < e.1 d ∨ e.2 d < s

/-- The box meets a flat in the directions `T`. -/
abbrev RnBox.Meets (T : Set (Fin n)) (b : RnBox n) : Prop :=
  EndsMeet S T (b.lo, b.hi)

/-- The box meets at most one flat in the directions of each member of `𝒯`. -/
def RnBox.MeetsOnce (𝒯 : Set (Set (Fin n))) (b : RnBox n) : Prop :=
  ∀ T ∈ 𝒯, b.Meets S T → ∀ d ∈ T, ∀ s ∈ S d, ∀ s' ∈ S d,
    b.lo d < s → s < b.hi d → b.lo d < s' → s' < b.hi d → s = s'

/-- The box between two points, scaled by `l` about `p` and moved with `p` to `q`. -/
def scaleEnds (l : ℝ) (p q : Fin n → ℝ) (e : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun d => q d + l * (e.1 d - p d), fun d => q d + l * (e.2 d - p d))

variable {S}

theorem EndsMiss.mono {T : Set (Fin n)} {e e' : (Fin n → ℝ) × (Fin n → ℝ)} (h : EndsMiss S T e)
    (he : ∀ d, e.1 d ≤ e'.1 d ∧ e'.2 d ≤ e.2 d) : EndsMiss S T e' :=
  h.imp fun d hd => ⟨hd.1, fun s hs => (hd.2 s hs).imp (fun h => h.trans_le (he d).1)
    fun h => (he d).2.trans_lt h⟩

theorem EndsMiss.not_endsMeet {T : Set (Fin n)} {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : EndsMiss S T e) : ¬EndsMeet S T e := fun h' => by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨s, hs, h₁, h₂⟩ := h' d hd
  exact (h s hs).elim h₁.not_gt h₂.not_gt

theorem EndsMiss.eventually {A : Type*} [TopologicalSpace A] {T : Set (Fin n)} {x : A}
    {e : A → (Fin n → ℝ) × (Fin n → ℝ)} (hc : ContinuousAt e x) (h : EndsMiss S T (e x)) :
    ∀ᶠ y in 𝓝 x, EndsMiss S T (e y) := by
  obtain ⟨d, hd, h⟩ := h
  have h₁ : ContinuousAt (fun y => (e y).1 d) x := by fun_prop
  have h₂ : ContinuousAt (fun y => (e y).2 d) x := by fun_prop
  refine ((Finset.eventually_all (S d)).2 fun s hs => ?_).mono fun y hy => ⟨d, hd, hy⟩
  rcases h s hs with h | h
  · exact (h₁.eventually_const_lt h).mono fun _ => .inl
  · exact (h₂.eventually_lt_const h).mono fun _ => .inr

theorem EndsMeet.eventually {A : Type*} [TopologicalSpace A] {T : Set (Fin n)} {x : A}
    {e : A → (Fin n → ℝ) × (Fin n → ℝ)} (hc : ContinuousAt e x) (h : EndsMeet S T (e x)) :
    ∀ᶠ y in 𝓝 x, EndsMeet S T (e y) := by
  refine (Filter.eventually_all.2 fun d => ?_)
  by_cases hd : d ∈ T
  · obtain ⟨s, hs, h, h'⟩ := h d hd
    have h₁ : ContinuousAt (fun y => (e y).1 d) x := by fun_prop
    have h₂ : ContinuousAt (fun y => (e y).2 d) x := by fun_prop
    exact ((h₁.eventually_lt_const h).and (h₂.eventually_const_lt h')).mono
      fun y hy _ => ⟨s, hs, hy⟩
  · exact .of_forall fun _ h => absurd h hd

theorem continuousAt_scaleEnds {A : Type*} [TopologicalSpace A] {x : A} {l : A → ℝ}
    {p q : A → Fin n → ℝ} {e : A → (Fin n → ℝ) × (Fin n → ℝ)} (hl : ContinuousAt l x)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (he : ContinuousAt e x) :
    ContinuousAt (fun y => scaleEnds (l y) (p y) (q y) (e y)) x := by
  have hp := continuousAt_pi.1 hp
  have hq := continuousAt_pi.1 hq
  have h₁ := continuousAt_pi.1 he.fst
  have h₂ := continuousAt_pi.1 he.snd
  exact (continuousAt_pi.2 fun d => (hq d).add (hl.mul ((h₁ d).sub (hp d)))).prodMk
    (continuousAt_pi.2 fun d => (hq d).add (hl.mul ((h₂ d).sub (hp d))))

theorem disjoint_closedSet_of_lt {e e' : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : ∃ d, e.2 d < e'.1 d ∨ e'.2 d < e.1 d) :
    Disjoint (RnBox.closedSet e) (RnBox.closedSet e') := by
  obtain ⟨d, h⟩ := h
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases h with h | h
  · exact ((hx.2 d).trans_lt h).not_ge (hx'.1 d)
  · exact ((hx'.2 d).trans_lt h).not_ge (hx.1 d)

theorem exists_lt_of_disjoint_closedSet {e e' : (Fin n → ℝ) × (Fin n → ℝ)} (he : ∀ d, e.1 d < e.2 d)
    (he' : ∀ d, e'.1 d < e'.2 d) (h : Disjoint (RnBox.closedSet e) (RnBox.closedSet e')) :
    ∃ d, e.2 d < e'.1 d ∨ e'.2 d < e.1 d := by
  by_contra! hc
  exact Set.disjoint_left.1 h (show (fun d => max (e.1 d) (e'.1 d)) ∈ _ from
    ⟨fun d => le_max_left _ _, fun d => max_le (he d).le (hc d).1⟩)
    ⟨fun d => le_max_right _ _, fun d => max_le (hc d).2 (he' d).le⟩

namespace BoxForest

variable (S) (F : BoxForest ι)

/-- The flags of a forest with disjoint roots. -/
abbrev disjointShape (n : ℕ) : FlagShape n ι :=
  F.shapeAt (fun _ => univ) fun _ _ => True

variable (𝒯 : Set (Set (Fin n)))

/-- The points of the space of flags none of whose boxes touches a flat only with its boundary, and
whose roots lie in boxes of one member of `𝒰`. -/
def keptIn (𝒰 : Set (Set (RnBox n))) : Set (F.disjointShape n).top :=
  {e | (∀ a, ∀ T ∈ 𝒯, EndsMeet S T (e.1 a) ∨ EndsMiss S T (e.1 a)) ∧
    ∃ M ∈ 𝒰, ∀ r : F.Root, ∃ b ∈ M, ∀ d, b.lo d < (e.1 r.1).1 d ∧ (e.1 r.1).2 d < b.hi d}

/-- The families of points, indexed by the roots, that lie in boxes of one member of `𝒰`. -/
def pointsIn (𝒰 : Set (Set (RnBox n))) : Set (F.Root → Fin n → ℝ) :=
  {c | ∃ M ∈ 𝒰, ∀ r, ∃ b ∈ M, c r ∈ b.set}

variable {S 𝒯 F}

theorem keptIn_mono {𝒰 𝒱 : Set (Set (RnBox n))} (h : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) :
    F.keptIn S 𝒯 𝒰 ⊆ F.keptIn S 𝒯 𝒱 := fun _ ⟨h₁, M, hM, h₂⟩ =>
  let ⟨N, hN, hMN⟩ := h M hM
  ⟨h₁, N, hN, fun r => let ⟨b, hb, h'⟩ := h₂ r; ⟨b, hMN hb, h'⟩⟩

/-! ### Scaled flags -/

variable {𝒰 𝒱 : Set (Set (RnBox n))}

variable (F) in
/-- The root above an index. -/
def rootOf (a : ι) : F.Root :=
  match h : F.parent a with
  | none => ⟨a, h⟩
  | some b =>
    have := F.depth_lt h
    rootOf b
termination_by F.depth a

theorem rootOf_root (r : F.Root) : F.rootOf r.1 = r := by
  have h := r.2
  rw [rootOf]
  split
  · rfl
  · simp_all

theorem rootOf_eq {a b : ι} (h : F.parent a = some b) : F.rootOf a = F.rootOf b := by
  rw [rootOf]
  split
  · simp_all
  · rename_i b' h'
    rw [Option.some_injective _ (h.symm.trans h')]

/-- A box of a flag lies in the box of its root. -/
theorem le_rootOf (e : (F.disjointShape n).top) (a : ι) (d : Fin n) :
    (e.1 (F.rootOf a).1).1 d ≤ (e.1 a).1 d ∧ (e.1 a).2 d ≤ (e.1 (F.rootOf a).1).2 d := by
  induction hd : F.depth a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    cases h : F.parent a with
    | none => rw [rootOf_root ⟨a, h⟩]; exact ⟨le_rfl, le_rfl⟩
    | some b =>
      rw [rootOf_eq h]
      have h₁ := ih _ (hd ▸ F.depth_lt h) b rfl
      have h₂ := e.2.2.1 a b h d
      exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

variable (S 𝒯 𝒰) in
/-- The roots of a flag, scaled about `p` and moved to `q`, are disjoint, lie in boxes of one member
of `𝒰` and miss all flats that the roots themselves do not meet. -/
def Fits (l : ℝ) (p q : F.Root → Fin n → ℝ) (e : ι → (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ r r' : F.Root, r ≠ r' → ∃ d,
    (scaleEnds l (p r) (q r) (e r.1)).2 d < (scaleEnds l (p r') (q r') (e r'.1)).1 d ∨
    (scaleEnds l (p r') (q r') (e r'.1)).2 d < (scaleEnds l (p r) (q r) (e r.1)).1 d) ∧
  (∃ M ∈ 𝒰, ∀ r : F.Root, ∃ b ∈ M, ∀ d, b.lo d < (scaleEnds l (p r) (q r) (e r.1)).1 d ∧
    (scaleEnds l (p r) (q r) (e r.1)).2 d < b.hi d) ∧
  ∀ r : F.Root, ∀ T ∈ 𝒯, EndsMeet S T (e r.1) ∨ EndsMiss S T (scaleEnds l (p r) (q r) (e r.1))

theorem Fits.mono {l l' : ℝ} {p q : F.Root → Fin n → ℝ} {e : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (h : Fits S 𝒯 𝒰 l p q e) (hl : l' ≤ l)
    (hp : ∀ r d, (e r.1).1 d ≤ p r d ∧ p r d ≤ (e r.1).2 d) : Fits S 𝒯 𝒰 l' p q e := by
  have hle (r d) : (scaleEnds l (p r) (q r) (e r.1)).1 d ≤ (scaleEnds l' (p r) (q r) (e r.1)).1 d ∧
      (scaleEnds l' (p r) (q r) (e r.1)).2 d ≤ (scaleEnds l (p r) (q r) (e r.1)).2 d :=
    ⟨add_le_add_right (mul_le_mul_of_nonpos_right hl (sub_nonpos.2 (hp r d).1)) _,
      add_le_add_right (mul_le_mul_of_nonneg_right hl (sub_nonneg.2 (hp r d).2)) _⟩
  obtain ⟨h₁, ⟨M, hM, h₂⟩, h₃⟩ := h
  refine ⟨fun r r' hr => (h₁ r r' hr).imp fun d => Or.imp
      (fun h => (hle r d).2.trans_lt (h.trans_le (hle r' d).1))
      fun h => (hle r' d).2.trans_lt (h.trans_le (hle r d).1),
    ⟨M, hM, fun r => (h₂ r).imp fun b hb => ⟨hb.1, fun d =>
      ⟨(hb.2 d).1.trans_le (hle r d).1, (hle r d).2.trans_lt (hb.2 d).2⟩⟩⟩,
    fun r T hT => (h₃ r T hT).imp_right fun h => h.mono (hle r)⟩

theorem Fits.eventually [Finite ι] {A : Type*} [TopologicalSpace A] {x : A} {l : A → ℝ}
    {p q : A → F.Root → Fin n → ℝ} {e : A → ι → (Fin n → ℝ) × (Fin n → ℝ)} (hl : ContinuousAt l x)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (he : ContinuousAt e x)
    (h : Fits S 𝒯 𝒰 (l x) (p x) (q x) (e x)) :
    ∀ᶠ y in 𝓝 x, Fits S 𝒯 𝒰 (l y) (p y) (q y) (e y) := by
  obtain ⟨h₁, ⟨M, hM, h₂⟩, h₃⟩ := h
  have hr (r : F.Root) := continuousAt_pi.1 he r.1
  have hs (r : F.Root) := continuousAt_scaleEnds hl (continuousAt_pi.1 hp r)
    (continuousAt_pi.1 hq r) (hr r)
  have hlo (r : F.Root) := continuousAt_pi.1 (hs r).fst
  have hhi (r : F.Root) := continuousAt_pi.1 (hs r).snd
  refine ((Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_).and
    ((Filter.eventually_all.2 fun r => ?_).and (Filter.eventually_all.2 fun r =>
      Filter.eventually_all.2 fun T => ?_))).mono fun y hy => ⟨hy.1, ⟨M, hM, hy.2.1⟩, hy.2.2⟩
  · by_cases hrr : r = r'
    · exact .of_forall fun _ h => absurd hrr h
    · obtain ⟨d, h | h⟩ := h₁ r r' hrr
      · exact ((hhi r d).eventually_lt (hlo r' d) h).mono fun y hy _ => ⟨d, .inl hy⟩
      · exact ((hhi r' d).eventually_lt (hlo r d) h).mono fun y hy _ => ⟨d, .inr hy⟩
  · obtain ⟨b, hb, h⟩ := h₂ r
    exact (Filter.eventually_all.2 fun d => ((hlo r d).eventually_const_lt (h d).1).and
      ((hhi r d).eventually_lt_const (h d).2)).mono fun y hy => ⟨b, hb, hy⟩
  · by_cases hT : T ∈ 𝒯
    · rcases h₃ r T hT with h | h
      · exact (h.eventually (hr r)).mono fun y hy _ => .inl hy
      · exact (h.eventually (hs r)).mono fun y hy _ => .inr hy
    · exact .of_forall fun _ h => absurd h hT

variable (S 𝒯) in
/-- Centres of the roots of a flag that lie in the flats which the roots meet. -/
def IsCentre (p : F.Root → Fin n → ℝ) (e : ι → (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ r : F.Root, ∀ d, (e r.1).1 d < p r d ∧ p r d < (e r.1).2 d) ∧
    ∀ r : F.Root, ∀ T ∈ 𝒯, EndsMeet S T (e r.1) → ∀ d ∈ T, p r d ∈ S d

/-- All boxes of a flag, scaled about the centre of their root. -/
def scale (l : ℝ) (p q : F.Root → Fin n → ℝ) (e : ι → (Fin n → ℝ) × (Fin n → ℝ)) (a : ι) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  scaleEnds l (p (F.rootOf a)) (q (F.rootOf a)) (e a)

theorem scale_mem_space {l : ℝ} {p q : F.Root → Fin n → ℝ} (e : (F.disjointShape n).top)
    (hl : 0 < l) (h : Fits S 𝒯 𝒰 l p q e.1) : scale l p q e.1 ∈ (F.disjointShape n).space := by
  have hlt {x y : ℝ} (h : x < y) (p q : ℝ) : q + l * (x - p) < q + l * (y - p) :=
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h p) hl) q
  refine ⟨fun a d => hlt (e.2.1 a d) _ _, fun a b hab d => ?_, fun a a' haa hne => ?_,
    fun a x _ _ => trivial⟩
  · have h := e.2.2.1 a b hab d
    rw [scale, scale, rootOf_eq hab]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h.1 _) hl.le) _,
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 _) hl.le) _⟩
  · refine disjoint_closedSet_of_lt ?_
    rcases haa with ⟨b, hb, hb'⟩ | ⟨ha, ha', -⟩
    · rw [scale, scale, rootOf_eq hb, rootOf_eq hb']
      exact (exists_lt_of_disjoint_closedSet (e.2.1 a) (e.2.1 a')
        (e.2.2.2.1 a a' (.inl ⟨b, hb, hb'⟩) hne)).imp
          fun d => Or.imp (fun h => hlt h _ _) fun h => hlt h _ _
    · have := h.1 ⟨a, ha⟩ ⟨a', ha'⟩ fun h => hne (congrArg Subtype.val h)
      rwa [scale, scale, rootOf_root ⟨a, ha⟩, rootOf_root ⟨a', ha'⟩]

/-- Scaling a flag about centres of its roots keeps it in the space if the roots fit. -/
theorem scale_mem_keptIn (h𝒰 : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯)
    (h𝒱 : ∀ N ∈ 𝒱, ∀ b ∈ N, b.MeetsOnce S 𝒯) {l : ℝ} {p q : F.Root → Fin n → ℝ}
    (e : F.keptIn S 𝒯 𝒱) (hl : 0 < l) (hp : IsCentre S 𝒯 p e.1.1)
    (hq : ∀ r : F.Root, ∀ T ∈ 𝒯, EndsMeet S T (e.1.1 r.1) → ∀ d ∈ T, q r d ∈ S d)
    (h : Fits S 𝒯 𝒰 l p q e.1.1) :
    (⟨scale l p q e.1.1, scale_mem_space e.1 hl h⟩ : (F.disjointShape n).top) ∈ F.keptIn S 𝒯 𝒰 := by
  obtain ⟨e, he, N, hN, heN⟩ := e
  obtain ⟨-, ⟨M, hM, h₂⟩, h₃⟩ := id h
  refine ⟨fun a T hT => ?_, M, hM, fun r => ?_⟩
  · have hle (d) : (scaleEnds l (p (F.rootOf a)) (q (F.rootOf a)) (e.1 (F.rootOf a).1)).1 d ≤
        (scale l p q e.1 a).1 d ∧ (scale l p q e.1 a).2 d ≤
          (scaleEnds l (p (F.rootOf a)) (q (F.rootOf a)) (e.1 (F.rootOf a).1)).2 d :=
      (le_rootOf e a d).imp
        (fun h => add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hl.le) _)
        fun h => add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hl.le) _
    rcases h₃ (F.rootOf a) T hT with hr | hr
    · obtain ⟨b, hb, hb'⟩ := h₂ (F.rootOf a)
      obtain ⟨c, hc, hc'⟩ := heN (F.rootOf a)
      have hpr := hp.1 (F.rootOf a)
      have hpS := hp.2 (F.rootOf a) T hT hr
      have hqS := hq (F.rootOf a) T hT hr
      have hq₁ {x y : ℝ} (h : x < y) : l * (x - y) < 0 := mul_neg_of_pos_of_neg hl (sub_neg.2 h)
      have hq₂ {x y : ℝ} (h : y < x) : 0 < l * (x - y) := mul_pos hl (sub_pos.2 h)
      have hpc (d) (hd : d ∈ T) (s) (hs : s ∈ S d) (h₁ : c.lo d < s) (h₂ : s < c.hi d) :
          s = p (F.rootOf a) d :=
        h𝒱 N hN c hc T hT (fun d hd => ⟨_, hpS d hd, (hc' d).1.trans (hpr d).1,
          (hpr d).2.trans (hc' d).2⟩) d hd s hs _ (hpS d hd) h₁ h₂ ((hc' d).1.trans (hpr d).1)
          ((hpr d).2.trans (hc' d).2)
      have hqr (d) : b.lo d < q (F.rootOf a) d ∧ q (F.rootOf a) d < b.hi d :=
        ⟨(hb' d).1.trans (add_lt_of_neg_right _ (hq₁ (hpr d).1)),
          (lt_add_of_pos_right _ (hq₂ (hpr d).2)).trans (hb' d).2⟩
      have hqb (d) (hd : d ∈ T) (s) (hs : s ∈ S d) (h₁ : b.lo d < s) (h₂ : s < b.hi d) :
          s = q (F.rootOf a) d :=
        h𝒰 M hM b hb T hT (fun d hd => ⟨_, hqS d hd, hqr d⟩) d hd s hs _ (hqS d hd) h₁ h₂ (hqr d).1
          (hqr d).2
      refine (he a T hT).imp (fun hm d hd => ?_) fun ⟨d, hd, hs⟩ => ⟨d, hd, fun s hs' => ?_⟩
      · obtain ⟨s, hs, h₁, h₂⟩ := hm d hd
        obtain rfl := hpc d hd s hs (((hc' d).1.trans_le (le_rootOf e a d).1).trans h₁)
          (h₂.trans ((le_rootOf e a d).2.trans_lt (hc' d).2))
        exact ⟨_, hqS d hd, add_lt_of_neg_right _ (hq₁ h₁), lt_add_of_pos_right _ (hq₂ h₂)⟩
      · by_contra! hc
        obtain rfl := hqb d hd s hs' (((hb' d).1.trans_le (hle d).1).trans_le hc.1)
          (hc.2.trans_lt ((hle d).2.trans_lt (hb' d).2))
        rcases hs _ (hpS d hd) with h | h
        · exact hc.1.not_gt (lt_add_of_pos_right _ (hq₂ h))
        · exact hc.2.not_gt (add_lt_of_neg_right _ (hq₁ h))
    · exact .inr (hr.mono hle)
  · obtain ⟨b, hb, h⟩ := h₂ r
    refine ⟨b, hb, ?_⟩
    change ∀ d, b.lo d < (scale l p q e.1 r.1).1 d ∧ (scale l p q e.1 r.1).2 d < b.hi d
    rwa [scale, rootOf_root]

theorem metrizableSpace_keptIn [Finite ι] : TopologicalSpace.MetrizableSpace (F.keptIn S 𝒯 𝒱) := by
  have := Fintype.ofFinite ι
  exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
    IsEmbedding fun e : F.keptIn S 𝒯 𝒱 => e.1.1).metrizableSpace

/-- The roots of flags have centres that depend continuously on the flag. -/
theorem exists_continuous_isCentre [Finite ι] (h𝒱 : ∀ N ∈ 𝒱, ∀ b ∈ N, b.MeetsOnce S 𝒯) :
    ∃ c : C(F.keptIn S 𝒯 𝒱, F.Root → Fin n → ℝ), ∀ e, IsCentre S 𝒯 (c e) e.1.1 := by
  have := metrizableSpace_keptIn (F := F) (S := S) (𝒯 := 𝒯) (𝒱 := 𝒱)
  let := TopologicalSpace.metrizableSpaceMetric (F.keptIn S 𝒯 𝒱)
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun e : F.keptIn S 𝒯 𝒱 => {c | IsCentre S 𝒯 c e.1.1}) (fun e => ?_) fun e => ?_
  · obtain ⟨e, he, N, hN, heN⟩ := e
    intro c hc c' hc' α β hα hβ hαβ
    refine ⟨fun r d => convex_Ioo (𝕜 := ℝ) (e.1 r.1 |>.1 d) _ (hc.1 r d) (hc'.1 r d) hα hβ hαβ,
      fun r T hT hm d hd => ?_⟩
    obtain ⟨b, hb, hb'⟩ := heN r
    have h := h𝒱 N hN b hb T hT (fun d hd => (hm d hd).imp fun s hs => ⟨hs.1,
      (hb' d).1.trans hs.2.1, hs.2.2.trans (hb' d).2⟩) d hd _ (hc.2 r T hT hm d hd) _
      (hc'.2 r T hT hm d hd) ((hb' d).1.trans (hc.1 r d).1) ((hc.1 r d).2.trans (hb' d).2)
      ((hb' d).1.trans (hc'.1 r d).1) ((hc'.1 r d).2.trans (hb' d).2)
    have : (α • c + β • c') r d = c r d := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← h, ← add_mul, hαβ, one_mul]
    rw [this]
    exact hc.2 r T hT hm d hd
  · have hx (r : F.Root) (d : Fin n) : ∃ x, ((e.1.1 r.1).1 d < x ∧ x < (e.1.1 r.1).2 d) ∧
        ((∃ s ∈ S d, (e.1.1 r.1).1 d < s ∧ s < (e.1.1 r.1).2 d) → x ∈ S d) := by
      by_cases h : ∃ s ∈ S d, (e.1.1 r.1).1 d < s ∧ s < (e.1.1 r.1).2 d
      · obtain ⟨s, hs, h⟩ := h
        exact ⟨s, h, fun _ => hs⟩
      · obtain ⟨x, hx⟩ := exists_between (e.1.2.1 r.1 d)
        exact ⟨x, hx, fun h' => absurd h' h⟩
    choose c hc hc' using hx
    refine ⟨c, ?_⟩
    have hr (r : F.Root) : Continuous fun y : F.keptIn S 𝒯 𝒱 => y.1.1 r.1 :=
      (continuous_apply r.1).comp (continuous_subtype_val.comp continuous_subtype_val)
    refine ((Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun d =>
      ((((continuous_apply d).comp (hr r).fst).continuousAt.eventually_lt_const (hc r d).1).and
        (((continuous_apply d).comp (hr r).snd).continuousAt.eventually_const_lt (hc r d).2))).and
      (Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun T => ?_)).mono fun y hy => hy
    by_cases hT : T ∈ 𝒯
    · rcases e.2.1 r.1 T hT with h | h
      · exact .of_forall fun _ _ _ d hd => hc' r d (h d hd)
      · exact (h.eventually (hr r).continuousAt).mono fun y hy _ hy' => absurd hy' hy.not_endsMeet
    · exact .of_forall fun _ h => absurd h hT

/-- Distinct points in boxes of a member of `𝒰` fit, if they avoid the flats that the roots miss. -/
theorem fits_zero {p q : F.Root → Fin n → ℝ} {e : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (hq : Function.Injective q) (h𝒰 : q ∈ F.pointsIn 𝒰)
    (hS : ∀ r : F.Root, ∀ T ∈ 𝒯, EndsMeet S T (e r.1) ∨ ∃ d ∈ T, q r d ∉ S d) :
    Fits S 𝒯 𝒰 0 p q e := by
  have h₀ (r : F.Root) : scaleEnds 0 (p r) (q r) (e r.1) = (q r, q r) := by simp [scaleEnds]
  obtain ⟨M, hM, h⟩ := h𝒰
  simp only [Fits, h₀]
  refine ⟨fun r r' hr => ?_, ⟨M, hM, fun r => (h r).imp fun b hb => ⟨hb.1, RnBox.mem_set.1 hb.2⟩⟩,
    fun r T hT => (hS r T hT).imp_right fun ⟨d, hd, hs⟩ => ⟨d, hd, fun s hs' =>
      lt_or_gt_of_ne fun h : s = q r d => hs (h ▸ hs')⟩⟩
  by_contra! hc
  exact hr (hq (funext fun d => le_antisymm (hc d).2 (hc d).1))

/-- If the points fit, then so do boxes around them, of a size that depends continuously on the
flag. -/
theorem exists_continuous_fits [Finite ι] {Z : Type} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] {e : Z → ι → (Fin n → ℝ) × (Fin n → ℝ)} (he : Continuous e)
    {p : Z → F.Root → Fin n → ℝ} (hp : Continuous p) {q : I × Z → F.Root → Fin n → ℝ}
    (hq : Continuous q)
    (hpe : ∀ z, ∀ r : F.Root, ∀ d, (e z r.1).1 d ≤ p z r d ∧ p z r d ≤ (e z r.1).2 d)
    (h : ∀ t z, Fits S 𝒯 𝒰 0 (p z) (q (t, z)) (e z)) :
    ∃ l : C(Z, ℝ), ∀ z, l z ∈ Ioc 0 1 ∧ ∀ t, Fits S 𝒯 𝒰 (l z) (p z) (q (t, z)) (e z) := by
  let := TopologicalSpace.metrizableSpaceMetric Z
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun z => {l | l ∈ Ioc (0 : ℝ) 1 ∧ ∀ t, Fits S 𝒯 𝒰 l (p z) (q (t, z)) (e z)})
    (fun z => OrdConnected.convex ⟨fun l hl l' hl' l'' h =>
      ⟨⟨hl.1.1.trans_le h.1, h.2.trans hl'.1.2⟩, fun t => (hl'.2 t).mono h.2 (hpe z)⟩⟩) fun z => ?_
  have hz : ∀ᶠ y : ℝ × Z in 𝓝 (0, z), ∀ t ∈ (univ : Set I),
      Fits S 𝒯 𝒰 y.1 (p y.2) (q (t, y.2)) (e y.2) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      Fits.eventually (A := (ℝ × Z) × I) (x := ((0, z), t)) (l := fun y => y.1.1)
        (p := fun y => p y.1.2) (q := fun y => q (y.2, y.1.2)) (e := fun y => e y.1.2)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (h t z)
  obtain ⟨l, hl, hl'⟩ := ((hz.curry_nhds.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨l, hl.mono fun y hy => ⟨hl', fun t => hy t trivial⟩⟩

section

variable {𝒲 : Set (Set (RnBox n))} (h𝒲 : ∀ M ∈ 𝒲, ∀ b ∈ M, b.MeetsOnce S 𝒯)
  (h𝒱 : ∀ N ∈ 𝒱, ∀ b ∈ N, b.MeetsOnce S 𝒯) {c : C(F.keptIn S 𝒯 𝒱, F.Root → Fin n → ℝ)}
  (hc : ∀ e, IsCentre S 𝒯 (c e) e.1.1) {Z : Type} [TopologicalSpace Z] (e : C(Z, F.keptIn S 𝒯 𝒱))

include h𝒲 h𝒱 hc

/-- Flags that are scaled and moved continuously. -/
theorem exists_scaleMap {l : Z → ℝ} (hl : Continuous l) {q : Z → F.Root → Fin n → ℝ}
    (hq : Continuous q) (h : ∀ z, 0 < l z ∧ (∀ r : F.Root, ∀ T ∈ 𝒯, EndsMeet S T ((e z).1.1 r.1) →
      ∀ d ∈ T, q z r d ∈ S d) ∧ Fits S 𝒯 𝒲 (l z) (c (e z)) (q z) (e z).1.1) :
    ∃ g : C(Z, F.keptIn S 𝒯 𝒲), ∀ z, (g z).1.1 = scale (l z) (c (e z)) (q z) (e z).1.1 := by
  have hcont : Continuous fun z => scale (l z) (c (e z)) (q z) (e z).1.1 :=
    continuous_pi fun a => continuous_iff_continuousAt.2 fun z =>
      continuousAt_scaleEnds hl.continuousAt (by fun_prop) (by fun_prop) ((continuous_apply a).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous))).continuousAt
  exact ⟨⟨fun z => ⟨⟨_, scale_mem_space _ (h z).1 (h z).2.2⟩,
    scale_mem_keptIn h𝒲 h𝒱 _ (h z).1 (hc _) (h z).2.1 (h z).2.2⟩,
    (hcont.subtype_mk _).subtype_mk _⟩, fun _ => rfl⟩

/-- Two ways of scaling flags are homotopic if a path of ways joins them. -/
theorem homotopic_scaleMap {l : I × Z → ℝ} (hl : Continuous l) {q : I × Z → F.Root → Fin n → ℝ}
    (hq : Continuous q) (h : ∀ s z, 0 < l (s, z) ∧ (∀ r : F.Root, ∀ T ∈ 𝒯,
      EndsMeet S T ((e z).1.1 r.1) → ∀ d ∈ T, q (s, z) r d ∈ S d) ∧
        Fits S 𝒯 𝒲 (l (s, z)) (c (e z)) (q (s, z)) (e z).1.1) {f g : C(Z, F.keptIn S 𝒯 𝒲)}
    (hf : ∀ z, (f z).1.1 = scale (l (0, z)) (c (e z)) (q (0, z)) (e z).1.1)
    (hg : ∀ z, (g z).1.1 = scale (l (1, z)) (c (e z)) (q (1, z)) (e z).1.1) : f.Homotopic g := by
  obtain ⟨H, hH⟩ := exists_scaleMap h𝒲 h𝒱 hc (e.comp ContinuousMap.snd) hl hq fun z => h z.1 z.2
  exact ⟨⟨H, fun z => Subtype.ext (Subtype.ext ((hH (0, z)).trans (hf z).symm)),
    fun z => Subtype.ext (Subtype.ext ((hH (1, z)).trans (hg z).symm))⟩⟩

end

theorem scale_one (p : F.Root → Fin n → ℝ) (e : ι → (Fin n → ℝ) × (Fin n → ℝ)) :
    scale 1 p p e = e := by
  ext a d <;> simp [scale, scaleEnds]

/-- The roots of a flag fit without scaling. -/
theorem fits_one (p : F.Root → Fin n → ℝ) (e : F.keptIn S 𝒯 𝒰) : Fits S 𝒯 𝒰 1 p p e.1.1 := by
  have h (r : F.Root) : scaleEnds 1 (p r) (p r) (e.1.1 r.1) = e.1.1 r.1 := by
    ext d <;> simp [scaleEnds]
  simp only [Fits, h]
  exact ⟨fun r r' hr => exists_lt_of_disjoint_closedSet (e.1.2.1 r.1) (e.1.2.1 r'.1)
    (e.1.2.2.2.1 r.1 r'.1 (.inr ⟨r.2, r'.2, trivial⟩) fun h => hr (Subtype.ext h)), e.2.2,
      fun r T hT => e.2.1 r.1 T hT⟩

theorem Fits.combination {l l' : ℝ} {p q : F.Root → Fin n → ℝ}
    {e : ι → (Fin n → ℝ) × (Fin n → ℝ)} (h : Fits S 𝒯 𝒰 l p q e) (h' : Fits S 𝒯 𝒰 l' p q e)
    (hp : ∀ r d, (e r.1).1 d ≤ p r d ∧ p r d ≤ (e r.1).2 d) (s : I) :
    Fits S 𝒯 𝒰 ((1 - s) * l + s * l') p q e := by
  have hs := Convex.combo_le_max l l' (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  rcases le_total l l' with hl | hl
  · exact h'.mono (hs.trans_eq (max_eq_right hl)) hp
  · exact h.mono (hs.trans_eq (max_eq_left hl)) hp

/-- An isotopy `h` that keeps the flats and moves the points of `𝒱` into `𝒰` gives a weak
equivalence of spaces of flags. -/
theorem isWeakEquivalence_keptIn [Finite ι] {𝒰 𝒱 : Set (Set (RnBox n))}
    (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) (honce : ∀ N ∈ 𝒱, ∀ b ∈ N, b.MeetsOnce S 𝒯)
    (h : I × (Fin n → ℝ) → Fin n → ℝ) (hc : ContinuousOn h (univ ×ˢ ⋃ N ∈ 𝒱, ⋃ b ∈ N, b.set))
    (h₀ : ∀ N ∈ 𝒱, ∀ b ∈ N, ∀ x ∈ b.set, h (0, x) = x)
    (hinj : ∀ t, InjOn (fun x => h (t, x)) (⋃ N ∈ 𝒱, ⋃ b ∈ N, b.set))
    (hflat : ∀ t, ∀ N ∈ 𝒱, ∀ b ∈ N, ∀ x ∈ b.set, ∀ T ∈ 𝒯,
      (∀ d ∈ T, h (t, x) d ∈ S d) ↔ ∀ d ∈ T, x d ∈ S d)
    (h𝒱 : ∀ t, ∀ c ∈ F.pointsIn 𝒱, (fun r => h (t, c r)) ∈ F.pointsIn 𝒱)
    (h𝒰 : ∀ t, ∀ c ∈ F.pointsIn 𝒰, (fun r => h (t, c r)) ∈ F.pointsIn 𝒰)
    (h₁ : ∀ c ∈ F.pointsIn 𝒱, (fun r => h (1, c r)) ∈ F.pointsIn 𝒰) :
    IsWeakEquivalence (TopCat.toSSet.map (X := TopCat.of (F.keptIn S 𝒯 𝒰))
      (Y := TopCat.of (F.keptIn S 𝒯 𝒱))
      (TopCat.ofHom ⟨Set.inclusion (keptIn_mono hle), continuous_inclusion _⟩)) := by
  have honce' : ∀ M ∈ 𝒰, ∀ b ∈ M, b.MeetsOnce S 𝒯 := fun M hM b hb =>
    have ⟨N, hN, hMN⟩ := hle M hM
    honce N hN b (hMN hb)
  obtain ⟨c, hcc⟩ := exists_continuous_isCentre (F := F) honce
  have hpe (e : F.keptIn S 𝒯 𝒱) (r : F.Root) (d) :
      (e.1.1 r.1).1 d ≤ c e r d ∧ c e r d ≤ (e.1.1 r.1).2 d :=
    ⟨((hcc e).1 r d).1.le, ((hcc e).1 r d).2.le⟩
  have hmem {𝒲 : Set (Set (RnBox n))} (e : F.keptIn S 𝒯 𝒱) (he : e.1 ∈ F.keptIn S 𝒯 𝒲) :
      c e ∈ F.pointsIn 𝒲 :=
    have ⟨_, M, hM, h⟩ := he
    ⟨M, hM, fun r => (h r).imp fun b hb => ⟨hb.1, RnBox.mem_set.2 fun d =>
      ⟨(hb.2 d).1.trans ((hcc e).1 r d).1, ((hcc e).1 r d).2.trans (hb.2 d).2⟩⟩⟩
  have hreg (e : F.keptIn S 𝒯 𝒱) (r : F.Root) : ∃ N ∈ 𝒱, ∃ b ∈ N, c e r ∈ b.set :=
    have ⟨N, hN, h⟩ := hmem e e.2
    ⟨N, hN, h r⟩
  have hreg' (e : F.keptIn S 𝒯 𝒱) (r : F.Root) : c e r ∈ ⋃ N ∈ 𝒱, ⋃ b ∈ N, b.set := by
    simpa using hreg e r
  -- the centres moved by the isotopy
  let q : I × F.keptIn S 𝒯 𝒱 → F.Root → Fin n → ℝ := fun y r => h (y.1, c y.2 r)
  have hq : Continuous q := continuous_pi fun r => hc.comp_continuous (by fun_prop)
    fun y => ⟨trivial, hreg' y.2 r⟩
  have hq₀ (e) : q (0, e) = c e := funext fun r =>
    have ⟨N, hN, b, hb, hx⟩ := hreg e r
    h₀ N hN b hb _ hx
  have hqS (t e) (r : F.Root) (T) (hT : T ∈ 𝒯) :
      (∀ d ∈ T, q (t, e) r d ∈ S d) ↔ ∀ d ∈ T, c e r d ∈ S d :=
    have ⟨N, hN, b, hb, hx⟩ := hreg e r
    hflat t N hN b hb _ hx T hT
  have hmark (t e) (r : F.Root) (T) (hT : T ∈ 𝒯) (hm : EndsMeet S T (e.1.1 r.1)) :=
    (hqS t e r T hT).2 ((hcc e).2 r T hT hm)
  have hfit {𝒲 : Set (Set (RnBox n))} (t e) (hqW : q (t, e) ∈ F.pointsIn 𝒲) :
      Fits S 𝒯 𝒲 0 (c e) (q (t, e)) e.1.1 := by
    refine fits_zero (fun r r' hr => ?_) hqW fun r T hT => (e.2.1 r.1 T hT).imp_right fun hm => ?_
    · by_contra hne
      have hcr := hinj t (hreg' e r) (hreg' e r') hr
      refine Set.disjoint_left.1 (e.1.2.2.2.1 r.1 r'.1 (.inr ⟨r.2, r'.2, trivial⟩)
        fun h => hne (Subtype.ext h)) ⟨fun d => (hpe e r d).1, fun d => (hpe e r d).2⟩ ?_
      rw [hcr]
      exact ⟨fun d => (hpe e r' d).1, fun d => (hpe e r' d).2⟩
    · by_contra! hS
      exact hm.not_endsMeet fun d hd => ⟨_, (hqS t e r T hT).1 hS d hd, (hcc e).1 r d⟩
  -- sizes for which the scaled flags fit
  let i : C(F.keptIn S 𝒯 𝒰, F.keptIn S 𝒯 𝒱) :=
    ⟨Set.inclusion (keptIn_mono hle), continuous_inclusion _⟩
  have hi : Continuous fun e : F.keptIn S 𝒯 𝒰 => (i e).1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp i.continuous)
  have hv : Continuous fun e : F.keptIn S 𝒯 𝒱 => e.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have := metrizableSpace_keptIn (F := F) (S := S) (𝒯 := 𝒯) (𝒱 := 𝒱)
  have := metrizableSpace_keptIn (F := F) (S := S) (𝒯 := 𝒯) (𝒱 := 𝒰)
  obtain ⟨l₁, hl₁⟩ := exists_continuous_fits (𝒰 := 𝒱) hv c.continuous hq hpe fun t e =>
    hfit t e (h𝒱 t _ (hmem e e.2))
  obtain ⟨l₂, hl₂⟩ := exists_continuous_fits (𝒰 := 𝒰) hv c.continuous
    (q := fun y => q (1, y.2)) (by fun_prop) hpe fun _ e => hfit 1 e (h₁ _ (hmem e e.2))
  obtain ⟨l₃, hl₃⟩ := exists_continuous_fits (𝒰 := 𝒰) hi (c.comp i).continuous
    (q := fun y => q (y.1, i y.2)) (by fun_prop) (fun e => hpe (i e)) fun t e =>
      hfit t (i e) (h𝒰 t _ (hmem (i e) e.2))
  let l (e : F.keptIn S 𝒯 𝒱) : ℝ := min (l₁ e) (l₂ e)
  have hl : Continuous l := l₁.continuous.min l₂.continuous
  have hl₀ (e) : 0 < l e := lt_min (hl₁ e).1.1 (hl₂ e).1.1
  have hl𝒱 (t e) := ((hl₁ e).2 t).mono (min_le_left _ (l₂ e)) (hpe e)
  have hl𝒰 (e) := ((hl₂ e).2 0).mono (min_le_right (l₁ e) _) (hpe e)
  have hpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : I) : 0 < (1 - (s : ℝ)) * a + s * b :=
    BoxMap.combination_pos ha hb s
  obtain ⟨f, hf⟩ := exists_scaleMap honce' honce hcc (.id _) hl (q := fun e => q (1, e))
    (by fun_prop) fun e => ⟨hl₀ e, hmark 1 e, hl𝒰 e⟩
  obtain ⟨g, hg⟩ := exists_scaleMap honce honce hcc (.id _) hl (q := fun e => q (0, e))
    (by fun_prop) fun e => ⟨hl₀ e, hmark 0 e, hl𝒱 0 e⟩
  obtain ⟨g₀, hg₀⟩ := exists_scaleMap honce' honce hcc i l₃.continuous (q := fun e => q (0, i e))
    (by fun_prop) fun e => ⟨(hl₃ e).1.1, hmark 0 (i e), (hl₃ e).2 0⟩
  obtain ⟨g₁, hg₁⟩ := exists_scaleMap honce' honce hcc i l₃.continuous (q := fun e => q (1, i e))
    (by fun_prop) fun e => ⟨(hl₃ e).1.1, hmark 1 (i e), (hl₃ e).2 1⟩
  refine Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (F.keptIn S 𝒯 𝒰))
    (Y := TopCat.of (F.keptIn S 𝒯 𝒱)) { toFun := i, invFun := f, left_inv := ?_, right_inv := ?_ }
  · have h₁ : (ContinuousMap.id _).Homotopic g₀ := homotopic_scaleMap honce' honce hcc i
      (l := fun y => (1 - (y.1 : ℝ)) * 1 + y.1 * l₃ y.2) (by fun_prop) (q := fun y => q (0, i y.2))
      (by fun_prop) (fun s e => ⟨hpos one_pos (hl₃ e).1.1 s, hmark 0 (i e),
        (by rw [hq₀]; exact fits_one _ e : Fits S 𝒯 𝒰 1 _ _ _).combination ((hl₃ e).2 0)
          (hpe (i e)) s⟩)
      (fun e => by simp [hq₀, scale_one, i]) fun e => by simp [hg₀]
    have h₂ : g₀.Homotopic g₁ := homotopic_scaleMap honce' honce hcc i (l := fun y => l₃ y.2)
      (by fun_prop) (q := fun y => q (y.1, i y.2)) (by fun_prop)
      (fun t e => ⟨(hl₃ e).1.1, hmark t (i e), (hl₃ e).2 t⟩) hg₀ hg₁
    have h₃ : g₁.Homotopic (f.comp i) := homotopic_scaleMap honce' honce hcc i
      (l := fun y => (1 - (y.1 : ℝ)) * l₃ y.2 + y.1 * l (i y.2)) (by fun_prop)
      (q := fun y => q (1, i y.2)) (by fun_prop) (fun s e => ⟨hpos (hl₃ e).1.1 (hl₀ _) s,
        hmark 1 (i e), ((hl₃ e).2 1).combination (hl𝒰 (i e)) (hpe (i e)) s⟩)
      (fun e => by simp [hg₁]) fun e => by simp [hf]
    exact ((h₁.trans h₂).trans h₃).symm
  · have h₁ : (ContinuousMap.id _).Homotopic g := homotopic_scaleMap honce honce hcc (.id _)
      (l := fun y => (1 - (y.1 : ℝ)) * 1 + y.1 * l y.2) (by fun_prop) (q := fun y => q (0, y.2))
      (by fun_prop) (fun s e => ⟨hpos one_pos (hl₀ e) s, hmark 0 e,
        (by rw [hq₀]; exact fits_one _ e : Fits S 𝒯 𝒱 1 _ _ _).combination (hl𝒱 0 e) (hpe e) s⟩)
      (fun e => by simp [hq₀, scale_one]) fun e => by simp [hg]
    have h₂ : g.Homotopic (i.comp f) := homotopic_scaleMap honce honce hcc (.id _)
      (l := fun y => l y.2) (by fun_prop) hq (fun t e => ⟨hl₀ e, hmark t e, hl𝒱 t e⟩) hg hf
    exact (h₁.trans h₂).symm

end BoxForest

end FactorizationHomology

