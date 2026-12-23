import Canon.Lemmas.FactorizationHomology.BoxOperad.Box
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Orders of flags of boxes model spaces of flags

A flag is a family of boxes in which some pairs of boxes are nested, some are disjoint and each
lies in an open bound.  Flags are closed under meets of boxes that share a smaller flag, so the
nerve of their order is weakly equivalent to the singular simplicial set of the space of flags
whose disjoint pairs have disjoint closures and whose closures lie in the bounds: the flags that
strictly contain a point of this space form a convex cover of it.  Chains of families of boxes
of any length with given maps of indices are flags.

## Main definitions

* `FactorizationHomology.FlagShape`: which pairs are nested or disjoint, and the bounds.
* `FactorizationHomology.FlagShape.Flag`: the order of flags.
* `FactorizationHomology.FlagShape.space`: the space of flags.
* `FactorizationHomology.FlagShape.zigzag`: the mapping simplex between the two models.

## Main results

* `FactorizationHomology.FlagShape.isWeakEquivalence_toNerve`,
  `FactorizationHomology.FlagShape.isWeakEquivalence_toSingular`
* `FactorizationHomology.FlagShape.isWeakEquivalence_inclusion_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Topology
open CartesianMonoidalCategory (fst snd)
open Canon (IsWeakEquivalence singularIn)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {ι : Type}

/-- The conditions on a family of boxes indexed by `ι`: the pairs that are nested, the pairs that
are disjoint, and the bounds. -/
structure FlagShape (n : ℕ) (ι : Type) where
  /-- The first box of such a pair lies in the second. -/
  nest : ι → ι → Prop
  /-- The boxes of such a pair, when different, are disjoint. -/
  sep : ι → ι → Prop
  /-- The bound of a box. -/
  bound : ι → Set (Fin n → ℝ)

namespace RnBox

/-- The closed box between two points. -/
def closedSet (e : (Fin n → ℝ) × (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  Icc e.1 e.2

/-- The meet of two boxes that strictly contain a third. -/
theorem exists_meet_of_lt {a b : RnBox n} {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (he : ∀ i, e.1 i ≤ e.2 i) (ha : ∀ i, a.lo i < e.1 i ∧ e.2 i < a.hi i)
    (hb : ∀ i, b.lo i < e.1 i ∧ e.2 i < b.hi i) :
    ∃ r : RnBox n, IsGLB {a, b} r ∧ (r.lo = fun i => max (a.lo i) (b.lo i)) ∧
      r.hi = fun i => min (a.hi i) (b.hi i) := by
  refine ⟨ofEnds (fun i => max (a.lo i) (b.lo i)) (fun i => min (a.hi i) (b.hi i)) fun i =>
    ((max_lt (ha i).1 (hb i).1).trans_le (he i)).trans (lt_min (ha i).2 (hb i).2),
    ⟨?_, fun s hs i => ?_⟩, by simp, by simp⟩
  · rintro s (rfl | rfl) <;> intro i <;> simp
  · simp [(hs (mem_insert _ _) i).1, (hs (mem_insert _ _) i).2,
      (hs (mem_insert_of_mem _ rfl) i).1, (hs (mem_insert_of_mem _ rfl) i).2]

end RnBox

namespace FlagShape

variable (F : FlagShape n ι)

/-- A family of boxes is a flag of the shape. -/
structure IsFlag (z : ι → RnBox n) : Prop where
  /-- Nested pairs. -/
  le : ∀ a b, F.nest a b → z a ≤ z b
  /-- Disjoint pairs. -/
  disjoint : ∀ a a', F.sep a a' → a ≠ a' → Disjoint (z a).set (z a').set
  /-- Each box lies in its bound. -/
  subset : ∀ a, (z a).set ⊆ F.bound a

/-- The flags of a shape, ordered box by box. -/
abbrev Flag : Type :=
  {z : ι → RnBox n // F.IsFlag z}

/-- The space of flags, by the ends of the boxes: disjoint pairs have disjoint closures and the
closures lie in the bounds. -/
def space : Set (ι → (Fin n → ℝ) × (Fin n → ℝ)) :=
  {e | (∀ a i, (e a).1 i < (e a).2 i) ∧
    (∀ a b, F.nest a b → ∀ i, (e b).1 i ≤ (e a).1 i ∧ (e a).2 i ≤ (e b).2 i) ∧
    (∀ a a', F.sep a a' → a ≠ a' → Disjoint (RnBox.closedSet (e a)) (RnBox.closedSet (e a'))) ∧
    ∀ a, RnBox.closedSet (e a) ⊆ F.bound a}

/-- The space of flags, as an object of `TopCat`. -/
abbrev top : TopCat.{0} :=
  TopCat.of F.space

/-- The flags of the space whose closures lie in a given flag. -/
def member (z : F.Flag) : Set F.top :=
  {e | ∀ a i, (z.1 a).lo i < (e.1 a).1 i ∧ (e.1 a).2 i < (z.1 a).hi i}

theorem monotone_member : Monotone F.member := fun _ _ h _ he a i =>
  ⟨((h a) i).1.trans_lt (he a i).1, (he a i).2.trans_le ((h a) i).2⟩

theorem isOpen_member [Finite ι] (z : F.Flag) : IsOpen (F.member z) := by
  simp only [member, ofPred_forall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous fun e : F.top => e.1 a :=
    (continuous_apply a).comp continuous_subtype_val
  exact (isOpen_lt continuous_const ((continuous_apply i).comp hc.fst)).and
    (isOpen_lt ((continuous_apply i).comp hc.snd) continuous_const)

theorem exists_glb_member (p q : F.Flag) (h : (F.member p ∩ F.member q).Nonempty) :
    ∃ r, IsGLB {p, q} r ∧ F.member p ∩ F.member q ⊆ F.member r := by
  obtain ⟨e, hp, hq⟩ := h
  choose r hr hlo hhi using fun a =>
    RnBox.exists_meet_of_lt (fun i => (e.2.1 a i).le) (hp a) (hq a)
  have hrp : ∀ a, r a ≤ p.1 a := fun a => (hr a).1 (mem_insert _ _)
  have hrq : ∀ a, r a ≤ q.1 a := fun a => (hr a).1 (mem_insert_of_mem _ rfl)
  refine ⟨⟨r, fun a b hab => (hr b).2 ?_, fun a a' hs hne => (p.2.disjoint a a' hs hne).mono
    (RnBox.set_mono (hrp a)) (RnBox.set_mono (hrp a')),
    fun a => (RnBox.set_mono (hrp a)).trans (p.2.subset a)⟩,
    ⟨?_, fun s hs a => (hr a).2 ?_⟩, fun x hx a i => ?_⟩
  · rintro s (rfl | rfl)
    exacts [(hrp a).trans (p.2.le a b hab), (hrq a).trans (q.2.le a b hab)]
  · rintro s (rfl | rfl)
    exacts [hrp, hrq]
  · rintro b (rfl | rfl)
    exacts [hs (mem_insert _ _) a, hs (mem_insert_of_mem _ rfl) a]
  · rw [show (r a).lo = _ from hlo a, show (r a).hi = _ from hhi a]
    exact ⟨max_lt (hx.1 a i).1 (hx.2 a i).1, lt_min (hx.1 a i).2 (hx.2 a i).2⟩

theorem exists_mem_member [Finite ι] (hbound : ∀ a, IsOpen (F.bound a)) (e : F.top) :
    ∃ z, e ∈ F.member z := by
  obtain ⟨hlt, hnest, hsep, hsub⟩ := e.2
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a,
      Metric.cthickening t (RnBox.closedSet (e.1 a)) ⊆ F.bound a := eventually_all.2 fun a => by
    obtain ⟨δ, hδ, hδ'⟩ := (isCompact_Icc (a := (e.1 a).1) (b := (e.1 a).2)
      ).exists_cthickening_subset_open (hbound a) (hsub a)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using
      (Metric.cthickening_mono ht.2.le _).trans hδ'
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a a', F.sep a a' → a ≠ a' → ∃ i,
      (e.1 a).2 i + t ≤ (e.1 a').1 i - t ∨ (e.1 a').2 i + t ≤ (e.1 a).1 i - t :=
    eventually_all.2 fun a => eventually_all.2 fun a' => by
      by_cases h : F.sep a a' ∧ a ≠ a'
      · obtain ⟨i, hi⟩ : ∃ i, (e.1 a).2 i < (e.1 a').1 i ∨ (e.1 a').2 i < (e.1 a).1 i := by
          by_contra hc
          push Not at hc
          exact (hsep a a' h.1 h.2).ne_of_mem
            (a := fun i => max ((e.1 a).1 i) ((e.1 a').1 i))
            (b := fun i => max ((e.1 a).1 i) ((e.1 a').1 i))
            ⟨fun i => le_max_left _ _, fun i => max_le (hlt a i).le (hc i).1⟩
            ⟨fun i => le_max_right _ _, fun i => max_le (hc i).2 (hlt a' i).le⟩ rfl
        obtain ⟨d, hd, hd'⟩ : ∃ d > 0, (e.1 a).2 i + d ≤ (e.1 a').1 i ∨
            (e.1 a').2 i + d ≤ (e.1 a).1 i := by
          rcases hi with hi | hi
          · exact ⟨_, sub_pos.2 hi, .inl (by simp)⟩
          · exact ⟨_, sub_pos.2 hi, .inr (by simp)⟩
        filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with t ht _ _
        exact ⟨i, hd'.imp (fun hd' => by linarith [ht.2]) fun hd' => by linarith [ht.2]⟩
      · exact Eventually.of_forall fun t h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  obtain ⟨t, ht, htb, hts⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (hb.and hs)).exists
  replace ht : 0 < t := ht
  let z : ι → RnBox n := fun a => .ofEnds (fun i => (e.1 a).1 i - t) (fun i => (e.1 a).2 i + t)
    fun i => by linarith [hlt a i]
  refine ⟨⟨z, fun a b h i => ?_, fun a a' h hne => ?_, fun a x hx => htb a ?_⟩, fun a i => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hnest a b h i
    simp [z, h₁, h₂]
  · obtain ⟨i, hi⟩ := hts a a' h hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h₁ := RnBox.mem_set.1 hx i
    have h₂ := RnBox.mem_set.1 hx' i
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds] at h₁ h₂
    rcases hi with hi | hi <;> linarith
  · refine Metric.mem_cthickening_of_dist_le x
      (fun i => max ((e.1 a).1 i) (min ((e.1 a).2 i) (x i))) _ _
      ⟨fun i => le_max_left _ _, fun i => max_le (hlt a i).le (min_le_left _ _)⟩
      ((dist_pi_le_iff ht.le).2 fun i => ?_)
    have h₁ := RnBox.mem_set.1 hx i
    simp only [z, RnBox.lo_ofEnds, RnBox.hi_ofEnds] at h₁
    have := hlt a i
    rw [Real.dist_eq, abs_le]
    rcases max_cases ((e.1 a).1 i) (min ((e.1 a).2 i) (x i)) with h | h <;>
      rcases min_cases ((e.1 a).2 i) (x i) with h' | h' <;> constructor <;> linarith
  · simp [z, ht]

/-- The ends of the boxes that lie strictly in a flag and are nested as it prescribes. -/
def memberEnds (z : F.Flag) : Set (ι → (Fin n → ℝ) × (Fin n → ℝ)) :=
  {e | ∀ a i, (z.1 a).lo i < (e a).1 i ∧ (e a).1 i < (e a).2 i ∧ (e a).2 i < (z.1 a).hi i ∧
    ∀ b, F.nest a b → (e b).1 i ≤ (e a).1 i ∧ (e a).2 i ≤ (e b).2 i}

theorem convex_memberEnds (z : F.Flag) : Convex ℝ (F.memberEnds z) := by
  intro e he e' he' s t hs ht hst a i
  obtain ⟨h₁, h₂, h₃, h₄⟩ := he a i
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := he' a i
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → s * x + t * x' < s * y + t * y' :=
    fun {x y x' y'} h h' => by
      rcases hs.eq_or_lt with rfl | hs'
      · obtain rfl : t = 1 := by linarith
        simpa using h'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hs')
          (mul_le_mul_of_nonneg_left h'.le ht)
  have hconst : ∀ x : ℝ, x = s * x + t * x := fun x => by rw [← add_mul, hst, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨(hconst _).trans_lt (hlt h₁ h₁'), hlt h₂ h₂', (hlt h₃ h₃').trans_eq (hconst _).symm,
    fun b hb => ⟨add_le_add (mul_le_mul_of_nonneg_left (h₄ b hb).1 hs)
        (mul_le_mul_of_nonneg_left (h₄' b hb).1 ht),
      add_le_add (mul_le_mul_of_nonneg_left (h₄ b hb).2 hs)
        (mul_le_mul_of_nonneg_left (h₄' b hb).2 ht)⟩⟩

theorem nonempty_memberEnds [Finite ι] (z : F.Flag) : (F.memberEnds z).Nonempty := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a i, 2 * t < (z.1 a).hi i - (z.1 a).lo i :=
    eventually_all.2 fun a => eventually_all.2 fun i => by
      have h := sub_pos.2 ((z.1 a).lo_lt_hi i)
      filter_upwards [Ioo_mem_nhdsGT (half_pos h)] with t ht using by linarith [ht.2]
  obtain ⟨t, ht, htz⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and this).exists
  replace ht : 0 < t := ht
  refine ⟨fun a => (fun i => (z.1 a).lo i + t, fun i => (z.1 a).hi i - t),
    fun a i => ⟨by simp [ht], by linarith [htz a i], by simp [ht], fun b hb => ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := z.2.le a b hb i
  constructor <;> simp only <;> linarith

theorem memberEnds_subset_space (z : F.Flag) : F.memberEnds z ⊆ F.space := fun e he => by
  have hsub : ∀ a, RnBox.closedSet (e a) ⊆ (z.1 a).set := fun a x hx => RnBox.mem_set.2 fun i =>
    ⟨(he a i).1.trans_le (hx.1 i), (hx.2 i).trans_lt (he a i).2.2.1⟩
  exact ⟨fun a i => (he a i).2.1, fun a b h i => (he a i).2.2.2 b h,
    fun a a' h hne => (z.2.disjoint a a' h hne).mono (hsub a) (hsub a'),
    fun a => (hsub a).trans (z.2.subset a)⟩

/-- A member of the cover is a convex set of ends. -/
def memberHomeomorph (z : F.Flag) : F.member z ≃ₜ F.memberEnds z where
  toFun x := ⟨x.1.1, fun a i => ⟨(x.2 a i).1, x.1.2.1 a i, (x.2 a i).2,
    fun b hb => x.1.2.2.1 a b hb i⟩⟩
  invFun x := ⟨⟨x.1, F.memberEnds_subset_space z x.2⟩,
    fun a i => ⟨(x.2 a i).1, (x.2 a i).2.2.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance [Finite ι] (z : F.Flag) : ContractibleSpace (F.member z) :=
  have : ContractibleSpace (F.memberEnds z) :=
    (F.convex_memberEnds z).contractibleSpace (F.nonempty_memberEnds z)
  (F.memberHomeomorph z).contractibleSpace

/-- The mapping simplex of the cover: pairs of a chain of flags and a singular simplex of the
space in its members. -/
abbrev zigzag : (nerve F.Flag ⊗ TopCat.toSSet.obj F.top : SSet.{0}).Subcomplex :=
  SSet.mappingSimplex (singularIn.family F.member)

/-- The projection of the zigzag to the nerve of the order of flags. -/
abbrev toNerve : (F.zigzag : SSet.{0}) ⟶ nerve F.Flag :=
  F.zigzag.ι ≫ fst _ _

/-- The projection of the zigzag to the singular simplices of the space of flags. -/
abbrev toSingular : (F.zigzag : SSet.{0}) ⟶ TopCat.toSSet.obj F.top :=
  F.zigzag.ι ≫ snd _ _

/-- The zigzag models the order of flags. -/
theorem isWeakEquivalence_toNerve [Finite ι] : IsWeakEquivalence F.toNerve :=
  singularIn.isWeakEquivalence_fst F.member F.monotone_member

/-- The zigzag models the space of flags, the bounds being open. -/
theorem isWeakEquivalence_toSingular [Finite ι] (hbound : ∀ a, IsOpen (F.bound a)) :
    IsWeakEquivalence F.toSingular :=
  singularIn.isWeakEquivalence_snd F.member F.isOpen_member (F.exists_mem_member hbound)
    F.exists_glb_member

/-- A shape is at most another if its flags and points are flags and points of the other. -/
def LE (G : FlagShape n ι) : Prop :=
  (∀ a b, G.nest a b → F.nest a b) ∧ (∀ a a', G.sep a a' → F.sep a a') ∧
    ∀ a, F.bound a ⊆ G.bound a

variable {F} {G : FlagShape n ι}

theorem LE.space_subset (h : F.LE G) : F.space ⊆ G.space := fun _ he =>
  ⟨he.1, fun a b hab => he.2.1 a b (h.1 a b hab),
    fun a a' hs => he.2.2.1 a a' (h.2.1 a a' hs), fun a => (he.2.2.2 a).trans (h.2.2 a)⟩

/-- A flag of a shape as a flag of a weaker shape. -/
def LE.flag (h : F.LE G) (z : F.Flag) : G.Flag :=
  ⟨z.1, fun a b hab => z.2.le a b (h.1 a b hab),
    fun a a' hs => z.2.disjoint a a' (h.2.1 a a' hs), fun a => (z.2.subset a).trans (h.2.2 a)⟩

theorem LE.monotone_flag (h : F.LE G) : Monotone h.flag :=
  fun _ _ hab => hab

/-- The map of nerves of flags given by weakening the shape. -/
def inclusion (h : F.LE G) : nerve F.Flag ⟶ nerve G.Flag :=
  nerveMap h.monotone_flag.functor

/-- The map of singular simplices of flag spaces given by weakening the shape. -/
def singularMap (h : F.LE G) : TopCat.toSSet.obj F.top ⟶ TopCat.toSSet.obj G.top :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion h.space_subset, continuous_inclusion _⟩)

/-- The map of zigzags given by weakening the shape. -/
def zigzagMap (h : F.LE G) : (F.zigzag : SSet.{0}) ⟶ (G.zigzag : SSet.{0}) :=
  SSet.Subcomplex.lift (F.zigzag.ι ≫ (inclusion h ⊗ₘ singularMap h)) (by
    rintro m - ⟨p, rfl⟩ i z
    exact p.2 i z)

/-- Weakening a shape gives a weak equivalence of nerves exactly when it gives one of spaces of
flags. -/
theorem isWeakEquivalence_inclusion_iff [Finite ι] (hF : ∀ a, IsOpen (F.bound a))
    (hG : ∀ a, IsOpen (G.bound a)) (h : F.LE G) :
    IsWeakEquivalence (inclusion h) ↔ IsWeakEquivalence (singularMap h) := by
  have e₁ : zigzagMap h ≫ G.toSingular = F.toSingular ≫ singularMap h := rfl
  have e₂ : zigzagMap h ≫ G.toNerve = F.toNerve ≫ inclusion h := rfl
  rw [← F.isWeakEquivalence_toNerve.comp_iff_right, ← e₂,
    G.isWeakEquivalence_toNerve.comp_iff_left,
    ← (G.isWeakEquivalence_toSingular hG).comp_iff_left, e₁,
    (F.isWeakEquivalence_toSingular hF).comp_iff_right]

end FlagShape

end FactorizationHomology
