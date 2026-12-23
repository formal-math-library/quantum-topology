/-
Parabolic paths follow the gaps of the discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Bundle
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.StripPairs
import Canon.Lemmas.FurtherTheory.LabelledWalk

/-!
# Walks through the gaps

The strips of a prime disc system are sorted by their pairs of faces.  Each gap of a disc leads
from one pair to another, with the letter of the disc.  Parabolic paths, and joins of strips on the
same faces, follow these steps: their words are those of walks.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.gapEdges`: the steps.
* `SkeinStructure.Guts.DiscSystem.GapWalk`: the words of the walks.
* `SkeinStructure.Guts.DiscSystem.SameStrip`: joins of strips on the same faces.

## Main results

* `SkeinStructure.Guts.DiscSystem.gapWalk_of_generated`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A relation between the ends and the value of a path, closed under composition, holds for the
paths in a set when it holds for those inside the members of an open cover. -/
theorem rel_of_local {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {ι : Type*}
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {S : Set X}
    (Φ : ∀ {x y : X}, Path x y → G)
    (hΦ : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), Φ (γ.trans δ) = Φ γ * Φ δ)
    (hΦh : ∀ {x y : X} {γ δ : Path x y}, γ.Homotopic δ → Φ γ = Φ δ) {R : X → X → G → Prop}
    (hR : ∀ {x y z g h}, R x y g → R y z h → R x z (g * h))
    (hloc : ∀ (i : ι) {x y : X} (γ : Path x y), (∀ t, γ t ∈ U i) → (∀ t, γ t ∈ S) → R x y (Φ γ))
    {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ S) : R x y (Φ γ) := by
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => γ ⁻¹' U i)
      (fun i => (hU i).preimage γ.continuous) (fun s _ => mem_iUnion.2 (hcov (γ s)))
  have hS : ∀ a b s, γ.subpath a b s ∈ S := fun a b s => by
    obtain ⟨r, -, h⟩ := (γ.range_subpath a b).subset (mem_range_self s)
    exact h ▸ hγ r
  have step : ∀ k, R (γ 0) (γ (t k)) (Φ (γ.subpath 0 (t k))) := by
    intro k
    induction k with
    | zero =>
      rw [ht0]
      obtain ⟨i, hi⟩ := hcov (γ 0)
      refine hloc i _ (fun s => ?_) (hS _ _)
      rw [Path.subpath_self]
      exact hi
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      have h := (⟨Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))⟩ :
        Path.Homotopic _ _)
      rw [← hΦh h, hΦ]
      refine hR ih (hloc i _ (fun s => ?_) (hS _ _))
      have hs : γ.subpath (t k) (t (k + 1)) s ∈ range (γ.subpath (t k) (t (k + 1))) :=
        mem_range_self s
      rw [Path.range_subpath_of_le γ _ _ (htm (Nat.le_succ k))] at hs
      obtain ⟨r, hr, hrs⟩ := hs
      exact hrs ▸ hi hr
  have hcast : ∀ {a b a' b' : X} (δ : Path a b) (h : a' = a) (h' : b' = b),
      R a' b' (Φ (δ.cast h h')) ↔ R a b (Φ δ) := by
    rintro a b a' b' δ rfl rfl
    rfl
  have h := step n
  rw [hn n le_rfl, Path.subpath_zero_one] at h
  exact (hcast γ _ _).1 h

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The gaps of the discs, given by their disc and the pairs of faces beside them on the sides. -/
def gapEdges : Set (Fin m × Set (Set X) × Set (Set X)) :=
  range fun s : Σ i, Fin (D.sides i) => (s.1, D.gapFaces s.1 false s.2, D.gapFaces s.1 true s.2)

variable (D) in
/-- The ends and words of the walks through the gaps, from pair to pair of faces. -/
def GapWalk : Set (Set X) → Set (Set X) → FreeGroup (Fin m) → Prop :=
  FurtherTheory.LabelledWalk (fun e : D.gapEdges => e.1.2.1) (fun e => e.1.2.2) fun e => e.1.1

/-- The step through a gap. -/
theorem gapWalk_gap (i : Fin m) (j : Fin (D.sides i)) :
    D.GapWalk (D.gapFaces i false j) (D.gapFaces i true j) (FreeGroup.of i) :=
  FurtherTheory.LabelledWalk.edge (src := fun e : D.gapEdges => e.1.2.1)
    (tgt := fun e => e.1.2.2) (lab := fun e => e.1.1) ⟨_, ⟨i, j⟩, rfl⟩

variable (D) in
/-- Strips on the same faces, joined with the trivial word. -/
def SameStrip (u v : X) (g : FreeGroup (Fin m)) : Prop :=
  u ∈ parabolic P ∩ D.cut ∧ v ∈ parabolic P ∩ D.cut ∧ D.stripFaces u = D.stripFaces v ∧ g = 1

/-- A prime system has paired strips, when those on the same faces count as joined. -/
theorem hasPairedStrips_sameStrip [T2Space X] (hX : IsPared P) (hD : D.IsPrime) :
    D.HasPairedStrips D.SameStrip where
  encard_le u hu := by
    obtain ⟨c, b, -, h⟩ := hD.exists_facial_stripFaces hX hu
    rw [h]
    exact (encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)
  exists_flank u hu := by
    obtain ⟨c, b, hc, h⟩ := hD.exists_facial_stripFaces hX hu
    exact ⟨c, b, hc, h.superset⟩
  join u hu v hv _ h := .of ⟨hu, hv, h, rfl⟩

/-- Connected parabolic sets in the balls lie in one strip. -/
theorem stripFaces_eq_of_isPreconnected {S : Set X} (hS : IsPreconnected S)
    (hSP : S ⊆ parabolic P ∩ D.cut) {u v : X} (hu : u ∈ S) (hv : v ∈ S) :
    D.stripFaces u = D.stripFaces v := by
  rw [stripFaces, stripFaces, connectedComponentIn_eq (hS.subset_connectedComponentIn hu hSP hv)]

/-- The faces of the strip beside a gap. -/
theorem stripFaces_side_gapArc [T2Space X] (hX : IsPared P) (hD : D.IsPrime) (i : Fin m) (b : Bool)
    (j : Fin (D.sides i)) (u : I) :
    D.stripFaces (D.side i b (D.gapArc i j u)) = D.gapFaces i b j := by
  have hs : ∀ u, D.side i b (D.gapArc i j u) ∈ parabolic P ∩ D.cut := fun u =>
    ⟨(slab_gapArc_mem i j u _).1, side_mem_cut i b _⟩
  have hc := (isPreconnected_range ((continuous_side i b).comp (continuous_gapArc i j))
    ).subset_connectedComponentIn (mem_range_self u) (range_subset_iff.2 hs)
  obtain ⟨h0, h1⟩ := face_gapArc_mem (D := D) i b j
  refine (hasPairedStrips_sameStrip hX hD).stripFaces_eq_pair (hs u)
    (h0 ▸ h1 ▸ hD.face_gapArc_ne i b j) ?_
  rintro _ (rfl | rfl)
  · exact ⟨_, ⟨hc (mem_range_self 0), (slab_gapArc_mem i j 0 _).2.2 (Or.inl rfl)⟩, h0⟩
  · exact ⟨_, ⟨hc (mem_range_self 1), (slab_gapArc_mem i j 1 _).2.2 (Or.inr rfl)⟩, h1⟩

open scoped Classical in
variable (D) in
/-- The faces of the strip to which a parabolic point is pushed off the discs, upwards from the
middle. -/
def pushedFaces (x : X) : Set (Set X) :=
  if h : ∃ i p, D.slab i p = x then
    D.stripFaces (D.side h.choose (decide (0 ≤ h.choose_spec.choose.2)) h.choose_spec.choose.1)
  else D.stripFaces x

/-- The faces at a point of a slab. -/
theorem pushedFaces_slab (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) :
    D.pushedFaces (D.slab i p) = D.stripFaces (D.side i (decide (0 ≤ p.2)) p.1) := by
  have h : ∃ j q, D.slab j q = D.slab i p := ⟨i, p, rfl⟩
  rw [pushedFaces, dif_pos h]
  have key : ∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × ℝ), D.slab j q = D.slab i p →
      D.stripFaces (D.side j (decide (0 ≤ q.2)) q.1) =
        D.stripFaces (D.side i (decide (0 ≤ p.2)) p.1) := by
    intro j q hq
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) ⟨_, hq⟩ ⟨p, rfl⟩
    rw [(D.isOpenEmbedding_slab j).injective hq]
  exact key _ _ h.choose_spec.choose_spec

/-- Points of a slab over one point of a disc, outside on one side, lie in one strip. -/
theorem stripFaces_slab {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (hz : D.slab i (z, t) ∈ parabolic P) (ht : t ∉ Ioo (-1 : ℝ) 1) :
    D.stripFaces (D.slab i (z, t)) = D.stripFaces (D.side i (decide (0 ≤ t)) z) := by
  have hline : ∀ r : ℝ, D.slab i (z, r) ∈ parabolic P := fun r =>
    (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i _).1 hz :)
  have key : ∀ S : Set ℝ, Convex ℝ S → Disjoint S (Ioo (-1) 1) → t ∈ S →
      height (decide (0 ≤ t)) ∈ S →
        D.stripFaces (D.slab i (z, t)) = D.stripFaces (D.side i (decide (0 ≤ t)) z) :=
    fun S hS hd h h' => stripFaces_eq_of_isPreconnected (hS.isPreconnected.image _
      ((D.isOpenEmbedding_slab i).continuous.comp (continuous_const.prodMk continuous_id)
        ).continuousOn) (by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨hline r, (slab_mem_cut_iff i _).2 (disjoint_left.1 hd hr)⟩) ⟨t, h, rfl⟩ ⟨_, h', rfl⟩
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with h | h
  · refine key (Iic (-1)) (convex_Iic _) (disjoint_left.2 fun r hr hr' => hr'.1.not_ge hr) h ?_
    rw [decide_eq_false (by linarith)]
    simp [height]
  · refine key (Ici 1) (convex_Ici _) (disjoint_left.2 fun r hr hr' => hr'.2.not_ge hr) h ?_
    rw [decide_eq_true (by linarith)]
    simp [height]

/-- Off the middle discs these are the faces at the push. -/
theorem pushedFaces_eq {x : X} (hx : x ∈ parabolic P) (hm : x ∉ D.middle) :
    D.pushedFaces x = D.stripFaces (D.push x 1) := by
  by_cases h : ∃ i p, D.slab i p = x
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
    have h0 : t ≠ 0 := fun h => hm (h ▸ slab_zero_mem_middle i z)
    rw [pushedFaces_slab]
    by_cases ht : |t| ≤ 1
    · rw [push_slab_eq_side i z h0 ht]
      congr 2
      exact decide_eq_decide.2 h0.symm.le_iff_lt
    · have ht' : 1 ≤ |t| := (not_le.1 ht).le
      rw [push_slab, pushHeight_of_one_le ht']
      exact (stripFaces_slab hx fun h => ht (abs_lt.2 h).le).symm
  · rw [pushedFaces, dif_neg h, push, dif_neg h]

/-- In the balls these are the faces of the strip. -/
theorem pushedFaces_eq_stripFaces {x : X} (hx : x ∈ parabolic P ∩ D.cut) :
    D.pushedFaces x = D.stripFaces x := by
  have hm : x ∉ D.middle := fun h => by
    obtain ⟨i, q, hq : q.2 = 0, e⟩ := mem_iUnion.1 h
    exact hx.2 i ⟨q, by simp [hq], e⟩
  rw [pushedFaces_eq hx.1 hm, push_eq_self]
  rintro i ⟨q, hq, e⟩
  exact hx.2 i ⟨q, abs_lt.1 hq, e⟩

/-- **Parabolic paths and joins of strips on the same faces have the ends and words of walks
through the gaps.** -/
theorem gapWalk_of_generated [T2Space X] (hX : IsPared P) (hD : D.IsPrime) {x y : X}
    {g : FreeGroup (Fin m)} (h : D.Generated D.SameStrip x y g) :
    D.GapWalk (D.pushedFaces x) (D.pushedFaces y) g := by
  induction h with
  | of h =>
    obtain ⟨hu, hv, h, rfl⟩ := h
    rw [pushedFaces_eq_stripFaces hu, pushedFaces_eq_stripFaces hv, h]
    exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | parabolic γ hγ =>
    refine rel_of_local D.crossings.isOpen_U D.crossings.exists_mem_U (fun γ => D.word γ)
      (fun γ δ => D.word_trans γ δ) (fun h => D.word_eq_of_homotopic h)
      (R := fun x y g => D.GapWalk (D.pushedFaces x) (D.pushedFaces y) g)
      (fun h h' => h.trans h') (fun c x y γ hc hγ => ?_) γ hγ
    match c with
    | none =>
      have hm : ∀ t, γ t ∉ D.middle := hc
      have hx := pushedFaces_eq (γ.source ▸ hγ 0) (γ.source ▸ hm 0)
      have hy := pushedFaces_eq (γ.target ▸ hγ 1) (γ.target ▸ hm 1)
      show D.GapWalk _ _ (D.word γ)
      rw [D.word_eq_one_of_forall_notMem γ hm, hx, hy, stripFaces_eq_of_isPreconnected
        (isPreconnected_range (D.continuousOn_push.comp_continuous γ.continuous hm))
        (range_subset_iff.2 fun t => ⟨push_mem_parabolic (hγ t) 1, (D.push_mem (hm t)
          zero_le_one).2⟩) ⟨0, congrArg (D.push · 1) γ.source⟩
            ⟨1, congrArg (D.push · 1) γ.target⟩]
      exact .refl _
    | some i =>
      have hi : ∀ t, γ t ∈ range (D.slab i) := hc
      choose p hp using hi
      have hpc : Continuous p := by
        rw [(D.isOpenEmbedding_slab i).isEmbedding.continuous_iff]
        exact γ.continuous.congr fun t => (hp t).symm
      have hx : D.slab i (p 0) = x := (hp 0).trans γ.source
      have hy : D.slab i (p 1) = y := (hp 1).trans γ.target
      have hpar : ∀ t (r : ℝ), D.slab i ((p t).1, r) ∈ parabolic P := fun t r =>
        (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i _).1 ((hp t).symm ▸ hγ t) :)
      have hside : ∀ b, D.stripFaces (D.side i b (p 0).1) = D.stripFaces (D.side i b (p 1).1) :=
        fun b => stripFaces_eq_of_isPreconnected (isPreconnected_range
          ((continuous_side i b).comp (continuous_fst.comp hpc)))
          (range_subset_iff.2 fun t => ⟨hpar t _, side_mem_cut i b _⟩) ⟨0, rfl⟩ ⟨1, rfl⟩
      obtain ⟨j, u, hj⟩ := exists_eq_gapArc (sides_ne_zero_of_mem_parabolic (hpar 0 0)) (hpar 0 0)
      have hedge := gapWalk_gap (D := D) i j
      have hw : D.word γ = (D.crossings.g (some i) x)⁻¹ * D.crossings.g (some i) y :=
        D.crossings.hol_eq_of_forall_mem (some i) γ hc
      show D.GapWalk _ _ (D.word γ)
      rw [hw, ← hx, ← hy, pushedFaces_slab, pushedFaces_slab, ← hside, hj,
        stripFaces_side_gapArc hX hD, stripFaces_side_gapArc hX hD, crossings_g_slab,
        crossings_g_slab]
      by_cases h₀ : 0 ≤ (p 0).2 <;> by_cases h₁ : 0 ≤ (p 1).2 <;> simp only [h₀, h₁, decide_true,
        decide_false, if_true, if_false, inv_one, one_mul, mul_one, inv_mul_cancel]
      exacts [.refl _, hedge.symm, hedge, .refl _]

end DiscSystem

end SkeinStructure.Guts

end
