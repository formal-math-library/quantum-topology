/-
The parameters of the columns of a frame of a spine along the ribbons.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTubes
import Canon.Homfly.GraphBasis.Proofs.Spanning.Stretch

/-!
# Parameters of frames

Along every ribbon of a spine the cuts are near the bases and the column of the ribbon runs from
the middle of one cut to that of the other.  Round a coupon the legs are given up to their
parameters `H`, straight from the parameters `L` on; these parts lie in the middles of cuts.

## Main definitions

* `SkeinStructure.GraphBasis.IsFrameTimes`: parameters of cuts and columns that fit together.

## Main results

* `SkeinStructure.GraphBasis.exists_frameTimes`: such parameters exist.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open TangleB (revParam revParam_revParam)
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)

/-- The heights of the column of a cut with its middle. -/
def cutHeights (b : SpineCut M) : Set ℝ :=
  Icc (-1) 2 ∪ cutInterval M b

open Classical in
/-- The ends of these heights. -/
def cutEnd (b : SpineCut M) (top : Bool) : ℝ :=
  if M.graph.diagram.graph.IsFree b.1 then
    if b.1.2 = M.graph.diagram.graph.dir b.1.1 then (if top then 3 else -1)
    else (if top then 2 else -2)
  else (if top then 2 else -1)

/-- The point of a leg of a coupon at the distance `t` from its base. -/
def legPoint (c : Fin M.graph.diagram.graph.coupons)
    (i : Fin (M.graph.diagram.graph.legs c true).length) (t : ℝ) : ℝ × ℝ × ℝ :=
  M.graph.diagram.strand ((M.graph.diagram.graph.legs c true).get i).1
    (revParam ((M.graph.diagram.graph.legs c true).get i).2 t)

/-- The cuts `f` and the columns `g` of the ribbons fit together and with the legs, which are
straight on `[L, H]`. -/
structure IsFrameTimes (δ : ℝ)
    (L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ)
    (f : SpineCut M → ℝ → ℝ) (g : Fin M.graph.diagram.graph.ribbons → ℝ → ℝ) : Prop where
  /-- The heights of the cuts are smooth in the parameters and increase. -/
  cut_smooth : ∀ b, ContDiff ℝ ∞ (f b) ∧ ∀ t, 0 < deriv (f b) t
  /-- So are those of the ribbons. -/
  edge_smooth : ∀ r, ContDiff ℝ ∞ (g r) ∧ ∀ t, 0 < deriv (g r) t
  /-- The cuts are arcs. -/
  cut_arc : ∀ b, IsArc M.graph.diagram b.1.1 (f b (cutEnd M b false)) (f b (cutEnd M b true))
  /-- They are in the open cube but for free ends. -/
  cut_open : ∀ b, ∀ z ∈ cutHeights M b, orientedStrand M.graph.diagram b.1.1 (f b z) ∈ openCube
  /-- They meet no coupon. -/
  cut_plaque : ∀ b, ∀ z ∈ Icc (cutEnd M b false) (cutEnd M b true), ∀ c, ∀ q ∈ unitSquare,
    orientedStrand M.graph.diagram b.1.1 (f b z) ≠ M.graph.diagram.plaque c q
  /-- They are apart. -/
  cut_apart : ∀ b b', b ≠ b' → ∀ z ∈ Icc (cutEnd M b false) (cutEnd M b true),
    ∀ z' ∈ Icc (cutEnd M b' false) (cutEnd M b' true),
      orientedStrand M.graph.diagram b.1.1 (f b z) ≠ orientedStrand M.graph.diagram b'.1.1 (f b' z')
  /-- At a free base the cut ends in the face. -/
  cut_end : ∀ b : SpineCut M, M.graph.diagram.graph.IsFree b.1 →
    f b (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2) =
      level (b.1.2 == M.graph.diagram.graph.dir b.1.1)
  /-- The columns of the ribbons are arcs. -/
  edge_arc : ∀ r, IsArc M.graph.diagram r (g r (-1)) (g r 2)
  /-- They are in the open cube. -/
  edge_open : ∀ r, ∀ z ∈ Icc (-1 : ℝ) 2, orientedStrand M.graph.diagram r (g r z) ∈ openCube
  /-- They meet no coupon. -/
  edge_plaque : ∀ r, ∀ z ∈ Icc (-1 : ℝ) 2, ∀ c, ∀ q ∈ unitSquare,
    orientedStrand M.graph.diagram r (g r z) ≠ M.graph.diagram.plaque c q
  /-- They do not meet the given parts of the legs. -/
  edge_leg : ∀ r, ∀ z ∈ Icc (-1 : ℝ) 2, ∀ c i, ∀ t ∈ Icc 0 (H c i),
    orientedStrand M.graph.diagram r (g r z) ≠ legPoint M c i t
  /-- The rest of a cut is in the middle parts of legs and columns. -/
  cut_rest : ∀ b, ∀ z ∈ Icc (-1 : ℝ) 2, z ∉ cutInterval M b →
    (∃ c i, ∃ t ∈ Ioo 0 (L c i),
      orientedStrand M.graph.diagram b.1.1 (f b z) = legPoint M c i t) ∨
    ∃ z' ∈ Ioo δ (1 - δ), orientedStrand M.graph.diagram b.1.1 (f b z) =
      orientedStrand M.graph.diagram b.1.1 (g b.1.1 z')
  /-- Everything is covered. -/
  covers : ∀ r, ∀ s ∈ strandDomain M.graph.diagram r,
    orientedStrand M.graph.diagram r s ∈ openCube →
      (∃ c i, ∃ t ∈ Ico 0 (L c i), orientedStrand M.graph.diagram r s = legPoint M c i t) ∨
      (∃ b, ∃ z ∈ cutInterval M b,
        orientedStrand M.graph.diagram r s = orientedStrand M.graph.diagram b.1.1 (f b z)) ∨
      ∃ z ∈ Ioo δ (1 - δ),
        orientedStrand M.graph.diagram r s = orientedStrand M.graph.diagram r (g r z)
  /-- Every cut meets a straight end of the column of its ribbon. -/
  meets : ∀ b, ∃ t ∈ Ioo (3 / 8 : ℝ) (5 / 8), ∃ z ∈ Ioo (-1 : ℝ) 2, (z ≤ δ ∨ 1 - δ ≤ z) ∧
    orientedStrand M.graph.diagram b.1.1 (f b t) = orientedStrand M.graph.diagram b.1.1 (g b.1.1 z)

/-- An increasing smooth function through four values. -/
theorem exists_through_four {a b c d a' b' c' d' : ℝ} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (h₁' : a' < b') (h₂' : b' < c') (h₃' : c' < d') :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      f a = a' ∧ f b = b' ∧ f c = c' ∧ f d = d' := by
  obtain ⟨f, hf, hf', hv, -⟩ := exists_strictMono_through (n := 3) ![a, b, c, d] ![a', b', c', d']
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [h₁, h₂, h₃])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [h₁', h₂', h₃'])
    (ε := 1) one_pos
  exact ⟨f, hf, hf', hv 0, hv 1, hv 2, hv 3⟩

/-- A value between two values of a continuous increasing function. -/
theorem exists_mem_Ioo_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b y : ℝ} (hab : a ≤ b)
    (hy : y ∈ Ioo (f a) (f b)) : ∃ x ∈ Ioo a b, f x = y :=
  intermediate_value_Ioo hab hf.continuous.continuousOn hy

variable {M}

/-- The leg at a base is unique. -/
theorem leg_unique {c c' : Fin M.graph.diagram.graph.coupons}
    {i : Fin (M.graph.diagram.graph.legs c true).length}
    {i' : Fin (M.graph.diagram.graph.legs c' true).length}
    (h : (M.graph.diagram.graph.legs c true).get i = (M.graph.diagram.graph.legs c' true).get i') :
    (⟨c, i⟩ : Σ c, Fin (M.graph.diagram.graph.legs c true).length) = ⟨c', i'⟩ := by
  by_cases hc : c = c'
  · subst hc
    rw [(M.graph.diagram.graph.legs_nodup c true).injective_get h]
  · exact (M.graph.diagram.graph.legs_disjoint c true c' true
      (fun e => hc (congrArg Prod.fst e)) (List.get_mem _ i) (h ▸ List.get_mem _ i')).elim

/-- The distance from a base in the direction of the ribbon. -/
theorem legPoint_eq (c : Fin M.graph.diagram.graph.coupons)
    (i : Fin (M.graph.diagram.graph.legs c true).length) (t : ℝ) :
    legPoint M c i t = orientedStrand M.graph.diagram ((M.graph.diagram.graph.legs c true).get i).1
      (revParam (((M.graph.diagram.graph.legs c true).get i).2 ==
        M.graph.diagram.graph.dir ((M.graph.diagram.graph.legs c true).get i).1) t) := by
  unfold legPoint orientedStrand
  cases M.graph.diagram.graph.dir ((M.graph.diagram.graph.legs c true).get i).1 <;>
    cases ((M.graph.diagram.graph.legs c true).get i).2 <;> simp [revParam]

/-- A base of a ribbon that is no annulus is free or at the top of a coupon. -/
theorem isFree_or_leg (hlegs : ∀ c, M.graph.diagram.graph.legs c false = [])
    {b : Fin M.graph.diagram.graph.ribbons × Bool}
    (hb : M.graph.diagram.graph.annular b.1 = false) :
    M.graph.diagram.graph.IsFree b ∨
      ∃ c i, (M.graph.diagram.graph.legs c true).get i = b := by
  by_cases h : M.graph.diagram.graph.IsFree b
  · exact Or.inl h
  · obtain ⟨c, top, hc⟩ : ∃ c top, b ∈ M.graph.diagram.graph.legs c top := by
      by_contra hne
      push Not at hne
      exact h ⟨hb, hne⟩
    cases top
    · rw [hlegs c] at hc
      simp at hc
    · exact Or.inr ⟨c, List.get_of_mem hc⟩

/-- Distances from a base that serve a cut and an end of a column. -/
theorem exists_baseTimes {η : ℝ} (hη : η < 1 / 2)
    {L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ}
    (hLH : ∀ c i, 0 < L c i ∧ L c i < H c i ∧ H c i < η)
    (b : Fin M.graph.diagram.graph.ribbons × Bool) :
    ∃ j l a d m k : ℝ, (0 ≤ j ∧ j < l ∧ l < a ∧ a < d ∧ d < m ∧ m < k ∧ k < 1 / 2) ∧
      (M.graph.diagram.graph.IsFree b → j = 0) ∧
      ∀ c i, (M.graph.diagram.graph.legs c true).get i = b → 0 < j ∧ l < L c i ∧ H c i < a := by
  by_cases h : ∃ c i, (M.graph.diagram.graph.legs c true).get i = b
  · obtain ⟨c, i, rfl⟩ := h
    obtain ⟨h0, h1, h2⟩ := hLH c i
    refine ⟨L c i / 4, L c i / 2, (H c i + η) / 2, ((H c i + η) / 2 + η) / 2, η,
      (η + 1 / 2) / 2, ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩, fun hf => absurd (List.get_mem _ i) (hf.2 c true),
      fun c' i' h' => ?_⟩
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 (leg_unique h')
    obtain rfl := eq_of_heq hi
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨0, 1 / 16, 1 / 8, 3 / 16, 1 / 4, 3 / 8,
      ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      fun _ => rfl, fun c i e => absurd ⟨c, i, e⟩ h⟩

/-- The lower end of the heights of a cut. -/
theorem cutEnd_false_le (b : SpineCut M) : cutEnd M b false ≤ -1 := by
  unfold cutEnd
  split_ifs <;> simp_all

/-- The upper end of the heights of a cut. -/
theorem two_le_cutEnd_true (b : SpineCut M) : 2 ≤ cutEnd M b true := by
  simp only [cutEnd, if_true]
  split_ifs <;> norm_num

/-- The heights of a cut lie between their ends. -/
theorem cutHeights_subset (b : SpineCut M) :
    cutHeights M b ⊆ Icc (cutEnd M b false) (cutEnd M b true) := by
  rintro z (hz | hz)
  · exact ⟨(cutEnd_false_le b).trans hz.1, hz.2.trans (two_le_cutEnd_true b)⟩
  · revert hz
    unfold cutInterval cutEnd
    split_ifs <;> rintro ⟨h1, h2⟩ <;> simp_all <;> constructor <;> linarith

/-- The cuts and columns have the given values at their knots. -/
structure IsKnotValues (δ : ℝ) (L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ)
    (j l a d m k : Fin M.graph.diagram.graph.ribbons × Bool → ℝ)
    (f : SpineCut M → ℝ → ℝ) (g : Fin M.graph.diagram.graph.ribbons → ℝ → ℝ) : Prop where
  /-- Straight ends are short. -/
  delta : δ ∈ Ioo (0 : ℝ) (1 / 2)
  /-- The coupons have no bottom legs. -/
  bottom : ∀ c, M.graph.diagram.graph.legs c false = []
  /-- The order of the distances from a base. -/
  order : ∀ b, 0 ≤ j b ∧ j b < l b ∧ l b < a b ∧ a b < d b ∧ d b < m b ∧ m b < k b ∧ k b < 1 / 2
  /-- At a free base. -/
  free : ∀ b, M.graph.diagram.graph.IsFree b → j b = 0
  /-- At a coupon. -/
  leg : ∀ b c i, (M.graph.diagram.graph.legs c true).get i = b → 0 < j b ∧ l b < L c i ∧ H c i < a b
  /-- The cuts. -/
  cut_smooth : ∀ b, ContDiff ℝ ∞ (f b) ∧ ∀ t, 0 < deriv (f b) t
  /-- The columns of the ribbons. -/
  edge_smooth : ∀ r, ContDiff ℝ ∞ (g r) ∧ ∀ t, 0 < deriv (g r) t
  /-- The cut of an annulus. -/
  cut_loop : ∀ b : SpineCut M, M.graph.diagram.graph.annular b.1.1 = true →
    f b (cutEnd M b false) = 1 / 8 ∧ f b (3 / 8) = 1 / 4 ∧ f b (5 / 8) = 3 / 4 ∧
      f b (cutEnd M b true) = 7 / 8
  /-- A cut at the end of a ribbon. -/
  cut_last : ∀ b : SpineCut M, M.graph.diagram.graph.annular b.1.1 = false →
    b.1.2 = M.graph.diagram.graph.dir b.1.1 →
    f b (cutEnd M b false) = 1 - k b.1 ∧ f b (3 / 8) = 1 - m b.1 ∧ f b (5 / 8) = 1 - l b.1 ∧
      f b (cutEnd M b true) = 1 - j b.1
  /-- A cut at the start of a ribbon. -/
  cut_first : ∀ b : SpineCut M, M.graph.diagram.graph.annular b.1.1 = false →
    b.1.2 ≠ M.graph.diagram.graph.dir b.1.1 →
    f b (cutEnd M b false) = j b.1 ∧ f b (3 / 8) = l b.1 ∧ f b (5 / 8) = m b.1 ∧
      f b (cutEnd M b true) = k b.1
  /-- The column of an annulus. -/
  edge_loop : ∀ r, M.graph.diagram.graph.annular r = true →
    g r (-1) = 5 / 8 ∧ g r δ = 11 / 16 ∧ g r (1 - δ) = 11 / 8 ∧ g r 2 = 3 / 2
  /-- The column of another ribbon. -/
  edge_arc : ∀ r, M.graph.diagram.graph.annular r = false →
    g r (-1) = a (r, !M.graph.diagram.graph.dir r) ∧ g r δ = d (r, !M.graph.diagram.graph.dir r) ∧
      g r (1 - δ) = 1 - d (r, M.graph.diagram.graph.dir r) ∧
      g r 2 = 1 - a (r, M.graph.diagram.graph.dir r)

namespace IsKnotValues

variable {δ : ℝ} {L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ}
  {j l a d m k : Fin M.graph.diagram.graph.ribbons × Bool → ℝ}
  {f : SpineCut M → ℝ → ℝ} {g : Fin M.graph.diagram.graph.ribbons → ℝ → ℝ}
  (hK : IsKnotValues δ L H j l a d m k f g)

include hK

/-- The cuts increase. -/
theorem cut_mono (b : SpineCut M) : StrictMono (f b) :=
  strictMono_of_deriv_pos (hK.cut_smooth b).2

/-- The columns increase. -/
theorem edge_mono (r : Fin M.graph.diagram.graph.ribbons) : StrictMono (g r) :=
  strictMono_of_deriv_pos (hK.edge_smooth r).2

/-- The cuts are arcs. -/
theorem cut_isArc (b : SpineCut M) :
    IsArc M.graph.diagram b.1.1 (f b (cutEnd M b false)) (f b (cutEnd M b true)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b.1
  refine ⟨(hK.cut_mono b).monotone (by linarith [cutEnd_false_le b, two_le_cutEnd_true b]), ?_⟩
  cases hb : M.graph.diagram.graph.annular b.1.1
  · rw [if_neg Bool.false_ne_true]
    by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
    · obtain ⟨e1, -, -, e4⟩ := hK.cut_last b hb h
      rw [e1, e4]
      constructor <;> linarith
    · obtain ⟨e1, -, -, e4⟩ := hK.cut_first b hb h
      rw [e1, e4]
      constructor <;> linarith
  · obtain ⟨e1, -, -, e4⟩ := hK.cut_loop b hb
    rw [if_pos rfl, e1, e4]
    norm_num

/-- The columns of the ribbons are arcs. -/
theorem edge_isArc (r : Fin M.graph.diagram.graph.ribbons) :
    IsArc M.graph.diagram r (g r (-1)) (g r 2) := by
  refine ⟨(hK.edge_mono r).monotone (by norm_num), ?_⟩
  cases hr : M.graph.diagram.graph.annular r
  · obtain ⟨e1, -, -, e4⟩ := hK.edge_arc r hr
    obtain ⟨h1, h2, h3, -, -, -, -⟩ := hK.order (r, !M.graph.diagram.graph.dir r)
    obtain ⟨k1, k2, k3, -, -, -, -⟩ := hK.order (r, M.graph.diagram.graph.dir r)
    rw [if_neg Bool.false_ne_true, e1, e4]
    constructor <;> linarith
  · obtain ⟨e1, -, -, e4⟩ := hK.edge_loop r hr
    rw [if_pos rfl, e1, e4]
    norm_num

/-- The middle of a cut has all values between those of its ends. -/
theorem exists_middle (b : SpineCut M) {y : ℝ} (hy : y ∈ Ioo (f b (3 / 8)) (f b (5 / 8))) :
    ∃ z ∈ cutInterval M b, f b z = y := by
  obtain ⟨z, hz, e⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (by norm_num) hy
  refine ⟨z, ?_, e⟩
  unfold cutInterval
  split_ifs <;> constructor <;> linarith [hz.1, hz.2]

/-- The middle of the cut at a base. -/
theorem exists_cut_at {b : Fin M.graph.diagram.graph.ribbons × Bool}
    (hb : M.graph.diagram.graph.annular b.1 = false) {t : ℝ} (ht : t ∈ Ioo (l b) (m b)) :
    ∃ b', ∃ z ∈ cutInterval M b',
      orientedStrand M.graph.diagram b.1 (revParam (b.2 == M.graph.diagram.graph.dir b.1) t) =
        orientedStrand M.graph.diagram b'.1.1 (f b' z) := by
  let b' : SpineCut M := ⟨b, fun h => absurd (hb.symm.trans h) (by simp)⟩
  have key : revParam (b.2 == M.graph.diagram.graph.dir b.1) t ∈
      Ioo (f b' (3 / 8)) (f b' (5 / 8)) := by
    by_cases h : b.2 = M.graph.diagram.graph.dir b.1
    · obtain ⟨-, e2, e3, -⟩ := hK.cut_last b' hb h
      rw [e2, e3, h, beq_self_eq_true]
      simp only [revParam, if_true, b']
      constructor <;> linarith [ht.1, ht.2]
    · obtain ⟨-, e2, e3, -⟩ := hK.cut_first b' hb h
      rw [e2, e3, beq_eq_false_iff_ne.2 h]
      exact ht
  obtain ⟨z, hz, e⟩ := hK.exists_middle b' key
  exact ⟨b', z, hz, by rw [e]⟩

/-- A cut as a range of distances from its base. -/
theorem cut_range (b : SpineCut M) (hb : M.graph.diagram.graph.annular b.1.1 = false) {z : ℝ}
    (hz : z ∈ Icc (cutEnd M b false) (cutEnd M b true)) :
    revParam (b.1.2 == M.graph.diagram.graph.dir b.1.1) (f b z) ∈ Icc (j b.1) (k b.1) := by
  have h1 := (hK.cut_mono b).monotone hz.1
  have h2 := (hK.cut_mono b).monotone hz.2
  by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
  · obtain ⟨e1, -, -, e4⟩ := hK.cut_last b hb h
    rw [e1] at h1
    rw [e4] at h2
    rw [h, beq_self_eq_true]
    simp only [revParam, if_true]
    constructor <;> linarith
  · obtain ⟨e1, -, -, e4⟩ := hK.cut_first b hb h
    rw [e1] at h1
    rw [e4] at h2
    rw [beq_eq_false_iff_ne.2 h]
    exact ⟨h1, h2⟩

/-- A column as a range of parameters. -/
theorem edge_range {r : Fin M.graph.diagram.graph.ribbons}
    (hr : M.graph.diagram.graph.annular r = false) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2) :
    g r z ∈ Icc (a (r, !M.graph.diagram.graph.dir r)) (1 - a (r, M.graph.diagram.graph.dir r)) := by
  obtain ⟨e1, -, -, e4⟩ := hK.edge_arc r hr
  exact ⟨e1 ▸ (hK.edge_mono r).monotone hz.1, e4 ▸ (hK.edge_mono r).monotone hz.2⟩

/-- The end of a free cut. -/
theorem cut_free (b : SpineCut M) (hb : M.graph.diagram.graph.IsFree b.1) :
    f b (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2) =
      level (b.1.2 == M.graph.diagram.graph.dir b.1.1) := by
  by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
  · obtain ⟨-, -, -, e4⟩ := hK.cut_last b hb.1 h
    simp only [cutEnd, if_pos hb, if_pos h, if_true, hK.free _ hb, sub_zero] at e4
    rw [if_pos h, e4, h, beq_self_eq_true]
    rfl
  · obtain ⟨e1, -, -, -⟩ := hK.cut_first b hb.1 h
    simp only [cutEnd, if_pos hb, if_neg h, Bool.false_eq_true, if_false, hK.free _ hb] at e1
    rw [if_neg h, e1, beq_eq_false_iff_ne.2 h]
    rfl

omit hK in
/-- Inside a ribbon all is in the open cube, off the coupons. -/
theorem interior {r : Fin M.graph.diagram.graph.ribbons} {s : ℝ}
    (hs : M.graph.diagram.graph.annular r = true ∨ 0 < s ∧ s < 1) :
    orientedStrand M.graph.diagram r s ∈ openCube ∧
      ∀ c, ∀ q ∈ unitSquare, orientedStrand M.graph.diagram r s ≠ M.graph.diagram.plaque c q := by
  have hdom : s ∈ strandDomain M.graph.diagram r := hs.imp id fun h => ⟨h.1.le, h.2.le⟩
  refine ⟨orientedStrand_mem_openCube hdom fun e he es => ?_, fun c q hq es => ?_⟩
  · obtain ⟨h0, h1⟩ := hs.resolve_left (by simp [he.1])
    rw [es] at h0 h1
    revert h0 h1
    cases e == M.graph.diagram.graph.dir r <;> norm_num [level]
  · obtain ⟨e, top, -, hr, es'⟩ := orientedStrand_eq_plaque hdom hq es
    obtain ⟨h0, h1⟩ := hs.resolve_left (by simp [hr])
    rw [es'] at h0 h1
    revert h0 h1
    cases e == M.graph.diagram.graph.dir r <;> norm_num [level]

omit hK in
/-- The parameter of a base from that base and from the other one. -/
theorem revParam_level_base (b : Fin M.graph.diagram.graph.ribbons × Bool) :
    revParam (b.2 == M.graph.diagram.graph.dir b.1)
        (level (b.2 == M.graph.diagram.graph.dir b.1)) = 0 ∧
      revParam (b.2 == M.graph.diagram.graph.dir b.1)
        (level ((!b.2) == M.graph.diagram.graph.dir b.1)) = 1 := by
  cases b.2 <;> cases M.graph.diagram.graph.dir b.1 <;> norm_num [revParam, level]

/-- The cuts are in the cube but for free ends. -/
theorem cut_cube (b : SpineCut M) {z : ℝ} (hz : z ∈ cutHeights M b) :
    orientedStrand M.graph.diagram b.1.1 (f b z) ∈ openCube := by
  have hzI := cutHeights_subset b hz
  have hdom := (hK.cut_isArc b).mem_strandDomain
    ⟨(hK.cut_mono b).monotone hzI.1, (hK.cut_mono b).monotone hzI.2⟩
  cases hb : M.graph.diagram.graph.annular b.1.1
  case true => exact (interior (Or.inl hb)).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b.1
  refine orientedStrand_mem_openCube hdom fun e he es => ?_
  have hr := hK.cut_range b hb hzI
  rw [es] at hr
  rcases Decidable.eq_or_ne e b.1.2 with rfl | hne
  · have hz' : z ≠ if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2 := by
      have he' : M.graph.diagram.graph.IsFree b.1 := he
      revert hz
      unfold cutHeights cutInterval
      rw [if_pos he']
      by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
      · rw [if_pos h, if_pos h]
        rintro (⟨-, h8⟩ | ⟨-, h8⟩) <;> linarith
      · rw [if_neg h, if_neg h]
        rintro (⟨h8, -⟩ | ⟨h8, -⟩) <;> linarith
    exact hz' ((hK.cut_mono b).injective (es.trans (hK.cut_free b he).symm))
  · rw [Bool.eq_not.2 hne, (revParam_level_base b.1).2] at hr
    linarith [hr.2]

/-- The cuts meet no coupon. -/
theorem cut_off (b : SpineCut M) {z : ℝ} (hz : z ∈ Icc (cutEnd M b false) (cutEnd M b true))
    (c : Fin M.graph.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    orientedStrand M.graph.diagram b.1.1 (f b z) ≠ M.graph.diagram.plaque c q := by
  intro es
  have hdom := (hK.cut_isArc b).mem_strandDomain
    ⟨(hK.cut_mono b).monotone hz.1, (hK.cut_mono b).monotone hz.2⟩
  obtain ⟨e, top, hl, hb, es'⟩ := orientedStrand_eq_plaque hdom hq es
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b.1
  have hr := hK.cut_range b hb hz
  rw [es'] at hr
  rcases Decidable.eq_or_ne e b.1.2 with rfl | hne
  · obtain ⟨c', i, ei⟩ :=
      (isFree_or_leg hK.bottom hb).resolve_left fun hF => hF.2 c top hl
    rw [(revParam_level_base b.1).1] at hr
    linarith [hr.1, (hK.leg _ c' i ei).1]
  · rw [Bool.eq_not.2 hne, (revParam_level_base b.1).2] at hr
    linarith [hr.2]

/-- Different cuts are apart. -/
theorem cut_separate {b b' : SpineCut M} (hne : b ≠ b') {z z' : ℝ}
    (hz : z ∈ Icc (cutEnd M b false) (cutEnd M b true))
    (hz' : z' ∈ Icc (cutEnd M b' false) (cutEnd M b' true)) :
    orientedStrand M.graph.diagram b.1.1 (f b z) ≠
      orientedStrand M.graph.diagram b'.1.1 (f b' z') := by
  intro es
  obtain ⟨he, n, hn, hn0⟩ := orientedStrand_injective
    ((hK.cut_isArc b).mem_strandDomain
      ⟨(hK.cut_mono b).monotone hz.1, (hK.cut_mono b).monotone hz.2⟩)
    ((hK.cut_isArc b').mem_strandDomain
      ⟨(hK.cut_mono b').monotone hz'.1, (hK.cut_mono b').monotone hz'.2⟩) es
  cases hr : M.graph.diagram.graph.annular b.1.1
  case true => exact hne (Subtype.ext (Prod.ext he ((b.2 hr).trans (b'.2 (he ▸ hr)).symm)))
  obtain rfl : n = 0 := hn0.resolve_left (by simp [hr])
  rw [Int.cast_zero, add_zero] at hn
  have hR := hK.cut_range b hr hz
  have hR' := hK.cut_range b' (he ▸ hr) hz'
  rw [hn, ← he] at hR'
  obtain ⟨-, -, -, -, -, -, h7⟩ := hK.order b.1
  obtain ⟨-, -, -, -, -, -, h7'⟩ := hK.order b'.1
  have hee : b.1.2 ≠ b'.1.2 := fun h => hne (Subtype.ext (Prod.ext he h))
  revert hR hR'
  cases hd : M.graph.diagram.graph.dir b.1.1 <;> cases h₁ : b.1.2 <;> cases h₂ : b'.1.2 <;>
    simp_all [revParam] <;> intros <;> linarith

/-- The columns are off the parts of the legs. -/
theorem edge_off {r : Fin M.graph.diagram.graph.ribbons} {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2)
    (c : Fin M.graph.diagram.graph.coupons)
    (i : Fin (M.graph.diagram.graph.legs c true).length) {t : ℝ} (ht : t ∈ Icc 0 (H c i)) :
    orientedStrand M.graph.diagram r (g r z) ≠ legPoint M c i t := by
  intro es
  rw [legPoint_eq] at es
  obtain ⟨b, hb⟩ : ∃ b, (M.graph.diagram.graph.legs c true).get i = b := ⟨_, rfl⟩
  rw [hb] at es
  have hnann : M.graph.diagram.graph.annular b.1 = false := by
    by_contra h
    exact M.graph.diagram.graph.annular_not_leg b.1 b.2 c true (by simpa using h)
      (hb ▸ List.get_mem _ i)
  obtain ⟨-, hl', hH⟩ := hK.leg b c i hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b
  obtain ⟨rfl, n, hn, hn0⟩ := orientedStrand_injective
    ((hK.edge_isArc r).mem_strandDomain
      ⟨(hK.edge_mono r).monotone hz.1, (hK.edge_mono r).monotone hz.2⟩)
    (Or.inr (revParam_mem_Icc_iff.2 ⟨ht.1, by linarith [ht.2]⟩)) es
  obtain rfl : n = 0 := hn0.resolve_left (by simp [hnann])
  rw [Int.cast_zero, add_zero] at hn
  have he := hK.edge_range hnann hz
  rw [← hn] at he
  by_cases hd : b.2 = M.graph.diagram.graph.dir b.1
  · rw [show (b.1, M.graph.diagram.graph.dir b.1) = b from Prod.ext rfl hd.symm] at he
    simp only [hd, beq_self_eq_true, revParam, if_true] at he
    linarith [he.2, ht.2]
  · rw [show (b.1, !M.graph.diagram.graph.dir b.1) = b from
      Prod.ext rfl (Bool.eq_not.2 hd).symm] at he
    simp only [beq_eq_false_iff_ne.2 hd, revParam, Bool.false_eq_true, if_false] at he
    linarith [he.1, ht.2]

/-- A value in the middle of a column. -/
theorem exists_edge_middle (r : Fin M.graph.diagram.graph.ribbons) {y : ℝ}
    (hy : y ∈ Ioo (g r δ) (g r (1 - δ))) : ∃ z ∈ Ioo δ (1 - δ), g r z = y :=
  exists_mem_Ioo_eq (hK.edge_smooth r).1 (by linarith [hK.delta.2]) hy

/-- The rest of a cut is in middle parts. -/
theorem cut_outside (b : SpineCut M) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2)
    (hzn : z ∉ cutInterval M b) :
    (∃ c i, ∃ t ∈ Ioo 0 (L c i),
      orientedStrand M.graph.diagram b.1.1 (f b z) = legPoint M c i t) ∨
    ∃ z' ∈ Ioo δ (1 - δ), orientedStrand M.graph.diagram b.1.1 (f b z) =
      orientedStrand M.graph.diagram b.1.1 (g b.1.1 z') := by
  have hzI : z ∈ Icc (cutEnd M b false) (cutEnd M b true) :=
    cutHeights_subset b (Or.inl hz)
  have hside : z ≤ 3 / 8 ∧ (¬ M.graph.diagram.graph.IsFree b.1 ∨
        b.1.2 = M.graph.diagram.graph.dir b.1.1) ∨
      5 / 8 ≤ z ∧ (¬ M.graph.diagram.graph.IsFree b.1 ∨
        b.1.2 ≠ M.graph.diagram.graph.dir b.1.1) := by
    revert hzn
    unfold cutInterval
    split_ifs with h h' <;> intro hzn <;> rw [mem_Ioo, not_and_or, not_lt, not_lt] at hzn <;>
      rcases hzn with hzn | hzn <;> first
        | exact Or.inl ⟨hzn, Or.inl h⟩
        | exact Or.inl ⟨hzn, Or.inr h'⟩
        | exact Or.inr ⟨hzn, Or.inl h⟩
        | exact Or.inr ⟨hzn, Or.inr h'⟩
        | linarith [hz.1, hz.2]
  cases hb : M.graph.diagram.graph.annular b.1.1
  case true =>
    right
    obtain ⟨e1, e2, e3, e4⟩ := hK.cut_loop b hb
    obtain ⟨g1, g2, g3, g4⟩ := hK.edge_loop b.1.1 hb
    have u1 := (hK.cut_mono b).monotone hzI.1
    have u2 := (hK.cut_mono b).monotone hzI.2
    rcases hside with ⟨h, -⟩ | ⟨h, -⟩ <;> have u3 := (hK.cut_mono b).monotone h
    · obtain ⟨z', hz', e⟩ := hK.exists_edge_middle b.1.1 (y := f b z + 1)
        (by rw [g2, g3]; constructor <;> linarith)
      refine ⟨z', hz', ?_⟩
      rw [e, ← Int.cast_one, (orientedStrand_add_int (Or.inl hb) (f b z)).1]
    · obtain ⟨z', hz', e⟩ := hK.exists_edge_middle b.1.1 (y := f b z)
        (by rw [g2, g3]; constructor <;> linarith)
      exact ⟨z', hz', by rw [e]⟩
  obtain ⟨g1, g2, g3, g4⟩ := hK.edge_arc b.1.1 hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b.1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK.order (b.1.1, !M.graph.diagram.graph.dir b.1.1)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hK.order (b.1.1, M.graph.diagram.graph.dir b.1.1)
  have htR := hK.cut_range b hb hzI
  have hnear : ∀ t, t = revParam (b.1.2 == M.graph.diagram.graph.dir b.1.1) (f b z) → t ≤ l b.1 →
      ¬ M.graph.diagram.graph.IsFree b.1 → ∃ c i, ∃ t ∈ Ioo 0 (L c i),
        orientedStrand M.graph.diagram b.1.1 (f b z) = legPoint M c i t := by
    intro t ht htl hF
    obtain ⟨c, i, e⟩ := (isFree_or_leg hK.bottom hb).resolve_left hF
    obtain ⟨hj, hl', -⟩ := hK.leg _ c i e
    refine ⟨c, i, t, ⟨by linarith [htR.1], by linarith⟩, ?_⟩
    rw [legPoint_eq, e, ht, revParam_revParam]
  by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
  · have hb' : b.1 = (b.1.1, M.graph.diagram.graph.dir b.1.1) := Prod.ext rfl h
    obtain ⟨e1, e2, e3, e4⟩ := hK.cut_last b hb h
    rw [hb'] at e1 e2 e3 e4
    rw [h, beq_self_eq_true, hb'] at htR
    simp only [revParam, if_true] at htR
    rcases hside with ⟨hs, -⟩ | ⟨hs, hF⟩ <;> have u3 := (hK.cut_mono b).monotone hs
    · obtain ⟨z', hz', e⟩ := hK.exists_edge_middle b.1.1 (y := f b z)
        (by rw [g2, g3]; constructor <;> linarith [htR.2])
      exact Or.inr ⟨z', hz', by rw [e]⟩
    · refine Or.inl (hnear (1 - f b z) (by simp [h, revParam]) ?_ (hF.resolve_right fun hn => hn h))
      rw [hb']
      linarith
  · have hb' : b.1 = (b.1.1, !M.graph.diagram.graph.dir b.1.1) := Prod.ext rfl (Bool.eq_not.2 h)
    obtain ⟨e1, e2, e3, e4⟩ := hK.cut_first b hb h
    rw [hb'] at e1 e2 e3 e4
    rw [beq_eq_false_iff_ne.2 h, hb'] at htR
    simp only [revParam, Bool.false_eq_true, if_false] at htR
    rcases hside with ⟨hs, hF⟩ | ⟨hs, -⟩ <;> have u3 := (hK.cut_mono b).monotone hs
    · refine Or.inl (hnear (f b z) (by simp [beq_eq_false_iff_ne.2 h, revParam]) ?_
        (hF.resolve_right h))
      rw [hb']
      linarith
    · obtain ⟨z', hz', e⟩ := hK.exists_edge_middle b.1.1 (y := f b z)
        (by rw [g2, g3]; constructor <;> linarith [htR.2])
      exact Or.inr ⟨z', hz', by rw [e]⟩

/-- Near a base a point is on a leg or in the middle of a cut. -/
theorem base_covered {r : Fin M.graph.diagram.graph.ribbons}
    (hr : M.graph.diagram.graph.annular r = false) (e : Bool) {t : ℝ}
    (ht : t ∈ Ico 0 (m (r, e))) {s : ℝ}
    (es : s = revParam (e == M.graph.diagram.graph.dir r) t)
    (hcube : orientedStrand M.graph.diagram r s ∈ openCube) :
    (∃ c i, ∃ t ∈ Ico 0 (L c i), orientedStrand M.graph.diagram r s = legPoint M c i t) ∨
      ∃ b, ∃ z ∈ cutInterval M b,
        orientedStrand M.graph.diagram r s = orientedStrand M.graph.diagram b.1.1 (f b z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order (r, e)
  rcases isFree_or_leg hK.bottom (b := (r, e)) hr with hF | ⟨c, i, he⟩
  · right
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
      have e' : revParam (!M.graph.diagram.graph.dir r) s = level e := by
        rw [es, ← h0]
        cases e <;> cases M.graph.diagram.graph.dir r <;> simp [revParam, level]
      obtain ⟨top, p, -, -, -, hv⟩ := M.graph.diagram.free_end _ hF
      rw [orientedStrand, e', hv.1] at hcube
      cases top
      · exact lt_irrefl (0 : ℝ) hcube.2.1
      · exact lt_irrefl (1 : ℝ) hcube.2.2
    let b : SpineCut M := ⟨(r, e), fun h => absurd (hr.symm.trans h) (by simp)⟩
    have hend := hK.cut_free b hF
    by_cases hd : e = M.graph.diagram.graph.dir r
    · obtain ⟨-, e2, -, -⟩ := hK.cut_last b hr hd
      rw [if_pos hd, show (b.1.2 == M.graph.diagram.graph.dir b.1.1) = true from
        beq_iff_eq.2 hd, show level true = 1 from if_pos rfl] at hend
      rw [hd, beq_self_eq_true] at es
      simp only [revParam, if_true] at es
      obtain ⟨z', hz', e'⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (a := 3 / 8) (b := 3) (y := s)
        (by norm_num) (by rw [e2, hend]; constructor <;> linarith [ht.2])
      exact ⟨b, z', by unfold cutInterval; rw [if_pos hF, if_pos hd]; exact hz', by rw [e']⟩
    · obtain ⟨-, -, e3, -⟩ := hK.cut_first b hr hd
      rw [if_neg hd, show (b.1.2 == M.graph.diagram.graph.dir b.1.1) = false from
        beq_eq_false_iff_ne.2 hd, show level false = 0 from if_neg Bool.false_ne_true] at hend
      rw [beq_eq_false_iff_ne.2 hd] at es
      simp only [revParam, Bool.false_eq_true, if_false] at es
      obtain ⟨z', hz', e'⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (a := -2) (b := 5 / 8) (y := s)
        (by norm_num) (by rw [hend, e3]; constructor <;> linarith [ht.2])
      exact ⟨b, z', by unfold cutInterval; rw [if_pos hF, if_neg hd]; exact hz', by rw [e']⟩
  · obtain ⟨hj, hl', -⟩ := hK.leg _ c i he
    by_cases htL : t < L c i
    · exact Or.inl ⟨c, i, t, ⟨ht.1, htL⟩, by rw [legPoint_eq, he, ← es]⟩
    · obtain ⟨b', z', hz', e'⟩ := hK.exists_cut_at (b := (r, e)) hr (t := t) ⟨by linarith, ht.2⟩
      exact Or.inr ⟨b', z', hz', by rw [es]; exact e'⟩

/-- Everything is covered. -/
theorem all_covered {r : Fin M.graph.diagram.graph.ribbons} {s : ℝ}
    (hs : s ∈ strandDomain M.graph.diagram r)
    (hcube : orientedStrand M.graph.diagram r s ∈ openCube) :
    (∃ c i, ∃ t ∈ Ico 0 (L c i), orientedStrand M.graph.diagram r s = legPoint M c i t) ∨
      (∃ b, ∃ z ∈ cutInterval M b,
        orientedStrand M.graph.diagram r s = orientedStrand M.graph.diagram b.1.1 (f b z)) ∨
      ∃ z ∈ Ioo δ (1 - δ),
        orientedStrand M.graph.diagram r s = orientedStrand M.graph.diagram r (g r z) := by
  cases hr : M.graph.diagram.graph.annular r
  case true =>
    -- the representative in `[11/16, 27/16)`
    let n : ℤ := -⌊s - 11 / 16⌋
    have u1 : 11 / 16 ≤ s + n := by
      simp only [n, Int.cast_neg]
      linarith [Int.floor_le (s - 11 / 16)]
    have u2 : s + n < 27 / 16 := by
      simp only [n, Int.cast_neg]
      linarith [Int.lt_floor_add_one (s - 11 / 16)]
    rw [← (orientedStrand_add_int (n := n) (Or.inl hr) s).1]
    let b : SpineCut M := ⟨(r, false), fun _ => rfl⟩
    obtain ⟨-, e2, e3, -⟩ := hK.cut_loop b hr
    obtain ⟨g1, g2, g3, g4⟩ := hK.edge_loop r hr
    right
    by_cases hlo : s + n < 3 / 4
    · obtain ⟨z', hz', e⟩ :=
        hK.exists_middle b (y := s + n) (by rw [e2, e3]; constructor <;> linarith)
      exact Or.inl ⟨b, z', hz', by rw [e]⟩
    by_cases hhi : 11 / 8 ≤ s + n
    · obtain ⟨z', hz', e⟩ :=
        hK.exists_middle b (y := s + n - 1) (by rw [e2, e3]; constructor <;> linarith)
      refine Or.inl ⟨b, z', hz', ?_⟩
      rw [e, ← (orientedStrand_add_int (n := 1) (Or.inl hr) (s + n - 1)).1, Int.cast_one,
        sub_add_cancel]
    · obtain ⟨z', hz', e⟩ := hK.exists_edge_middle r (y := s + n)
        (by rw [g2, g3]; constructor <;> linarith)
      exact Or.inr ⟨z', hz', by rw [e]⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := hs.resolve_left (by simp [hr])
  obtain ⟨g1, g2, g3, g4⟩ := hK.edge_arc r hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order (r, !M.graph.diagram.graph.dir r)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK.order (r, M.graph.diagram.graph.dir r)
  by_cases hlo : s < m (r, !M.graph.diagram.graph.dir r)
  · exact (hK.base_covered hr _ ⟨hs'.1, hlo⟩ (by simp [revParam]) hcube).imp id Or.inl
  by_cases hhi : 1 - m (r, M.graph.diagram.graph.dir r) < s
  · exact (hK.base_covered hr (M.graph.diagram.graph.dir r) (t := 1 - s)
      ⟨by linarith [hs'.2], by linarith⟩ (by simp [revParam]) hcube).imp id Or.inl
  obtain ⟨z', hz', e⟩ := hK.exists_edge_middle r (y := s)
    (by rw [g2, g3]; constructor <;> linarith)
  exact Or.inr (Or.inr ⟨z', hz', by rw [e]⟩)

/-- Every cut meets an end of the column of its ribbon. -/
theorem cut_meets_edge (b : SpineCut M) : ∃ t ∈ Ioo (3 / 8 : ℝ) (5 / 8), ∃ z ∈ Ioo (-1 : ℝ) 2,
    (z ≤ δ ∨ 1 - δ ≤ z) ∧ orientedStrand M.graph.diagram b.1.1 (f b t) =
      orientedStrand M.graph.diagram b.1.1 (g b.1.1 z) := by
  have hz₁ : δ ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hK.delta.1], by linarith [hK.delta.2]⟩
  have hz₂ : 1 - δ ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hK.delta.2], by linarith [hK.delta.1]⟩
  cases hb : M.graph.diagram.graph.annular b.1.1
  case true =>
    obtain ⟨-, e2, e3, -⟩ := hK.cut_loop b hb
    obtain ⟨-, g2, -, -⟩ := hK.edge_loop b.1.1 hb
    obtain ⟨t, ht, e⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (a := 3 / 8) (b := 5 / 8)
      (y := g b.1.1 δ) (by norm_num) (by rw [e2, e3, g2]; norm_num)
    exact ⟨t, ht, δ, hz₁, Or.inl le_rfl, by rw [e]⟩
  obtain ⟨-, g2, g3, -⟩ := hK.edge_arc b.1.1 hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hK.order b.1
  by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
  · have hb' : b.1 = (b.1.1, M.graph.diagram.graph.dir b.1.1) := Prod.ext rfl h
    obtain ⟨-, e2, e3, -⟩ := hK.cut_last b hb h
    rw [← hb'] at g3
    obtain ⟨t, ht, e⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (a := 3 / 8) (b := 5 / 8)
      (y := g b.1.1 (1 - δ)) (by norm_num) (by rw [e2, e3, g3]; constructor <;> linarith)
    exact ⟨t, ht, 1 - δ, hz₂, Or.inr le_rfl, by rw [e]⟩
  · have hb' : b.1 = (b.1.1, !M.graph.diagram.graph.dir b.1.1) := Prod.ext rfl (Bool.eq_not.2 h)
    obtain ⟨-, e2, e3, -⟩ := hK.cut_first b hb h
    rw [← hb'] at g2
    obtain ⟨t, ht, e⟩ := exists_mem_Ioo_eq (hK.cut_smooth b).1 (a := 3 / 8) (b := 5 / 8)
      (y := g b.1.1 δ) (by norm_num) (by rw [e2, e3, g2]; constructor <;> linarith)
    exact ⟨t, ht, δ, hz₁, Or.inl le_rfl, by rw [e]⟩

/-- Values at the knots give parameters of frames. -/
theorem isFrameTimes : IsFrameTimes M δ L H f g where
  cut_smooth := hK.cut_smooth
  edge_smooth := hK.edge_smooth
  cut_arc := hK.cut_isArc
  cut_open b _ hz := hK.cut_cube b hz
  cut_plaque b _ hz c _ hq := hK.cut_off b hz c hq
  cut_apart _ _ hne _ hz _ hz' := hK.cut_separate hne hz hz'
  cut_end := hK.cut_free
  edge_arc := hK.edge_isArc
  edge_open r z hz := (interior (by
    cases hr : M.graph.diagram.graph.annular r
    · refine Or.inr ?_
      obtain ⟨h1, h2, h3, -, -, -, -⟩ := hK.order (r, !M.graph.diagram.graph.dir r)
      obtain ⟨k1, k2, k3, -, -, -, -⟩ := hK.order (r, M.graph.diagram.graph.dir r)
      have := hK.edge_range hr hz
      constructor <;> linarith [this.1, this.2]
    · exact Or.inl rfl)).1
  edge_plaque r z hz := (interior (by
    cases hr : M.graph.diagram.graph.annular r
    · refine Or.inr ?_
      obtain ⟨h1, h2, h3, -, -, -, -⟩ := hK.order (r, !M.graph.diagram.graph.dir r)
      obtain ⟨k1, k2, k3, -, -, -, -⟩ := hK.order (r, M.graph.diagram.graph.dir r)
      have := hK.edge_range hr hz
      constructor <;> linarith [this.1, this.2]
    · exact Or.inl rfl)).2
  edge_leg _ _ hz c i _ ht := hK.edge_off hz c i ht
  cut_rest b _ hz hzn := hK.cut_outside b hz hzn
  covers _ _ hs hcube := hK.all_covered hs hcube
  meets := hK.cut_meets_edge

end IsKnotValues

/-- **Parameters of frames exist.** -/
theorem exists_frameTimes (hlegs : ∀ c, M.graph.diagram.graph.legs c false = [])
    {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hη : η < 1 / 2)
    {L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ}
    (hLH : ∀ c i, 0 < L c i ∧ L c i < H c i ∧ H c i < η) :
    ∃ f g, IsFrameTimes M δ L H f g := by
  choose j l a d m k hord hfree hleg using exists_baseTimes (M := M) hη hLH
  have hlo := fun b : SpineCut M => cutEnd_false_le b
  have hhi := fun b : SpineCut M => two_le_cutEnd_true b
  have hf : ∀ b : SpineCut M, ∃ f : ℝ → ℝ, (ContDiff ℝ ∞ f ∧ ∀ t, 0 < deriv f t) ∧
      (M.graph.diagram.graph.annular b.1.1 = true →
        f (cutEnd M b false) = 1 / 8 ∧ f (3 / 8) = 1 / 4 ∧ f (5 / 8) = 3 / 4 ∧
          f (cutEnd M b true) = 7 / 8) ∧
      (M.graph.diagram.graph.annular b.1.1 = false →
        b.1.2 = M.graph.diagram.graph.dir b.1.1 →
        f (cutEnd M b false) = 1 - k b.1 ∧ f (3 / 8) = 1 - m b.1 ∧ f (5 / 8) = 1 - l b.1 ∧
          f (cutEnd M b true) = 1 - j b.1) ∧
      (M.graph.diagram.graph.annular b.1.1 = false →
        b.1.2 ≠ M.graph.diagram.graph.dir b.1.1 →
        f (cutEnd M b false) = j b.1 ∧ f (3 / 8) = l b.1 ∧ f (5 / 8) = m b.1 ∧
          f (cutEnd M b true) = k b.1) := by
    intro b
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hord b.1
    have := hlo b
    have := hhi b
    cases hb : M.graph.diagram.graph.annular b.1.1
    · by_cases h : b.1.2 = M.graph.diagram.graph.dir b.1.1
      · obtain ⟨f, hs, hd, hv⟩ := exists_through_four (a := cutEnd M b false) (b := 3 / 8)
          (c := 5 / 8) (d := cutEnd M b true) (a' := 1 - k b.1) (b' := 1 - m b.1)
          (c' := 1 - l b.1) (d' := 1 - j b.1) (by linarith) (by norm_num) (by linarith)
          (by linarith) (by linarith) (by linarith)
        exact ⟨f, ⟨hs, hd⟩, fun h => absurd h Bool.false_ne_true, fun _ _ => hv,
          fun _ hn => absurd h hn⟩
      · obtain ⟨f, hs, hd, hv⟩ := exists_through_four (a := cutEnd M b false) (b := 3 / 8)
          (c := 5 / 8) (d := cutEnd M b true) (a' := j b.1) (b' := l b.1)
          (c' := m b.1) (d' := k b.1) (by linarith) (by norm_num) (by linarith)
          (by linarith) (by linarith) (by linarith)
        exact ⟨f, ⟨hs, hd⟩, fun h => absurd h Bool.false_ne_true, fun _ h' => absurd h' h,
          fun _ _ => hv⟩
    · obtain ⟨f, hs, hd, hv⟩ := exists_through_four (a := cutEnd M b false) (b := 3 / 8)
        (c := 5 / 8) (d := cutEnd M b true) (a' := 1 / 8) (b' := 1 / 4)
        (c' := 3 / 4) (d' := 7 / 8) (by linarith) (by norm_num) (by linarith)
        (by norm_num) (by norm_num) (by norm_num)
      exact ⟨f, ⟨hs, hd⟩, fun _ => hv, fun h => absurd h.symm Bool.false_ne_true,
        fun h => absurd h.symm Bool.false_ne_true⟩
  have hg : ∀ r, ∃ g : ℝ → ℝ, (ContDiff ℝ ∞ g ∧ ∀ t, 0 < deriv g t) ∧
      (M.graph.diagram.graph.annular r = true →
        g (-1) = 5 / 8 ∧ g δ = 11 / 16 ∧ g (1 - δ) = 11 / 8 ∧ g 2 = 3 / 2) ∧
      (M.graph.diagram.graph.annular r = false →
        g (-1) = a (r, !M.graph.diagram.graph.dir r) ∧ g δ = d (r, !M.graph.diagram.graph.dir r) ∧
          g (1 - δ) = 1 - d (r, M.graph.diagram.graph.dir r) ∧
          g 2 = 1 - a (r, M.graph.diagram.graph.dir r)) := by
    intro r
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hord (r, !M.graph.diagram.graph.dir r)
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hord (r, M.graph.diagram.graph.dir r)
    cases hr : M.graph.diagram.graph.annular r
    · obtain ⟨g, hs, hd, hv⟩ := exists_through_four (a := -1) (b := δ) (c := 1 - δ) (d := 2)
        (a' := a (r, !M.graph.diagram.graph.dir r)) (b' := d (r, !M.graph.diagram.graph.dir r))
        (c' := 1 - d (r, M.graph.diagram.graph.dir r))
        (d' := 1 - a (r, M.graph.diagram.graph.dir r))
        (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.1]) (by linarith)
        (by linarith) (by linarith)
      exact ⟨g, ⟨hs, hd⟩, fun h => absurd h Bool.false_ne_true, fun _ => hv⟩
    · obtain ⟨g, hs, hd, hv⟩ := exists_through_four (a := -1) (b := δ) (c := 1 - δ) (d := 2)
        (a' := 5 / 8) (b' := 11 / 16) (c' := 11 / 8) (d' := 3 / 2)
        (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.1]) (by norm_num)
        (by norm_num) (by norm_num)
      exact ⟨g, ⟨hs, hd⟩, fun _ => hv, fun h => absurd h.symm Bool.false_ne_true⟩
  choose f hfs hf1 hf2 hf3 using hf
  choose g hgs hg1 hg2 using hg
  exact ⟨f, g, IsKnotValues.isFrameTimes
    ⟨hδ, hlegs, hord, hfree, hleg, hfs, hgs, hf1, hf2, hf3, hg1, hg2⟩⟩

end SkeinStructure.GraphBasis

end
