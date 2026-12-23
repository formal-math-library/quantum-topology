/-
The Y-claspers of a diagram, placed by an embedding of the slab.
-/
import Canon.Jacobi.Diagram
import Canon.Lemmas.FiniteTypeFoundations.Realisation.LinkModel
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Placement

/-!
# The Y-claspers of a diagram

The vertices of a diagram become small Y-claspers in a row on the front face of the slab.  Each of
their arms climbs to a height of its own edge: there the leaf of a leg goes round the circle of its
colour, and the two leaves of an edge between vertices are linked in a box.  An embedding of the
slab carries all this into a three-manifold.

## Main results

* `FiniteTypeFoundations.Unfolding.exists_placedFamily`: the Y-claspers in a three-manifold.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper (stdOr)

variable {g f n m : ℕ}

/-- The place of the node of vertex `v` in the row. -/
def rowNode (n : ℕ) (v : Fin n) : ℂ :=
  ⟨-1 + 2 * (((v : ℕ) : ℝ) + 1) / ((n : ℝ) + 1), -1⟩

/-- The size of the nodes. -/
def rowSize (n : ℕ) : ℝ :=
  1 / (20 * ((n : ℝ) + 1))

/-- The height of the edge between vertices whose first half is `a`. -/
private def edgeHeight (m : ℕ) {n : ℕ} (a : Fin n × Fin 3) : ℝ :=
  102 * ((m + 3 * (a.1 : ℕ) + (a.2 : ℕ) + 1 : ℕ) : ℝ)

/-- The height of a leg. -/
def legHeight {m : ℕ} (l : Fin m) : ℝ :=
  102 * (((l : ℕ) + 1 : ℕ) : ℝ)

/-- The goal of the slot `a` of the diagram. -/
def portGoal (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f)
    (a : Fin n × Fin 3) : Goal :=
  match D.pair (Sum.inl a) with
  | .inr l =>
    match col l with
    | .inl i => topGoal i (legHeight l)
    | .inr j => bottomGoal j (legHeight l)
  | .inl b =>
    if toLex a < toLex b then firstGoal (edgeHeight m a) else secondGoal (edgeHeight m b)

/-- The box of the edge whose first half is `a`, as a map of three-space. -/
private def edgeBall (m : ℕ) {n : ℕ} {W : Type*} (J : ℝ × ℂ → W) (a : Fin n × Fin 3)
    (q : Space) : W :=
  J (linkModel (edgeHeight m a) (Clasper.modelToEuclidean.symm q))

private theorem mul_le_dist {i j : ℕ} (h : i ≠ j) : 102 ≤ |102 * (i : ℝ) - 102 * (j : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h <;> [rw [abs_sub_comm]; skip] <;>
    refine le_trans ?_ (le_abs_self _)
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

/-- The leaf at the second half of an edge is a little higher than that at the first half. -/
private theorem le_abs_add {c x s : ℝ} (h : c + 1 ≤ |x|) (hs : |s| ≤ 1 / 20) : c ≤ |x + s| := by
  have := abs_sub_abs_le_abs_sub x (-s)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

private theorem edgeHeight_ge (a : Fin n × Fin 3) : 100 ≤ edgeHeight m a := by
  have : (1 : ℝ) ≤ ((m + 3 * (a.1 : ℕ) + (a.2 : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast by omega
  rw [edgeHeight]
  linarith

theorem legHeight_ge (l : Fin m) : 100 ≤ legHeight l := by
  have : (1 : ℝ) ≤ (((l : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast by omega
  rw [legHeight]
  linarith

private theorem edgeHeight_dist {a a' : Fin n × Fin 3} (h : a ≠ a') :
    102 ≤ |edgeHeight m a - edgeHeight m a'| := by
  refine mul_le_dist fun e => h ?_
  have := a.2.isLt
  have := a'.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem legHeight_dist {l l' : Fin m} (h : l ≠ l') :
    102 ≤ |legHeight l - legHeight l'| :=
  mul_le_dist fun e => h (Fin.ext (by omega))

private theorem legHeight_edgeHeight_dist (l : Fin m) (a : Fin n × Fin 3) :
    102 ≤ |legHeight l - edgeHeight m a| :=
  mul_le_dist (by have := l.isLt; omega)

variable {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}

theorem portGoal_leg {a : Fin n × Fin 3} {l : Fin m}
    (h : D.pair (Sum.inl a) = Sum.inr l) :
    (∃ i, col l = Sum.inl i ∧ portGoal D col a = topGoal i (legHeight l)) ∨
      ∃ j, col l = Sum.inr j ∧ portGoal D col a = bottomGoal j (legHeight l) := by
  rcases hc : col l with i | j
  · exact .inl ⟨i, rfl, by simp [portGoal, h, hc]⟩
  · exact .inr ⟨j, rfl, by simp [portGoal, h, hc]⟩

private theorem pair_symm {a b : Fin n × Fin 3} (h : D.pair (Sum.inl a) = Sum.inl b) :
    D.pair (Sum.inl b) = Sum.inl a := by
  rw [← h, D.pair_pair]

private theorem portGoal_edge {a b : Fin n × Fin 3} (ha : toLex a < toLex b)
    (h : D.pair (Sum.inl a) = Sum.inl b) :
    portGoal D col a = firstGoal (edgeHeight m a) ∧
      portGoal D col b = secondGoal (edgeHeight m a) := by
  constructor
  · simp [portGoal, h, ha]
  · simp [portGoal, pair_symm h, not_lt.2 ha.le]

/-- A slot is at a leg, or is a half of an edge with a first half. -/
private theorem port_cases (D : Jacobi.Diagram (Fin n) (Fin m)) (a : Fin n × Fin 3) :
    (∃ l, D.pair (Sum.inl a) = Sum.inr l) ∨
      ∃ c c', toLex c < toLex c' ∧ D.pair (Sum.inl c) = Sum.inl c' ∧ (a = c ∨ a = c') := by
  rcases h : D.pair (Sum.inl a) with b | l
  · rcases lt_or_ge (toLex a) (toLex b) with hab | hab
    · exact .inr ⟨a, b, hab, h, .inl rfl⟩
    · refine .inr ⟨b, a, lt_of_le_of_ne hab fun e => ?_, pair_symm h, .inr rfl⟩
      exact D.pair_ne (Sum.inl a) (by rw [h, toLex.injective e])
  · exact .inl ⟨l, rfl⟩

private theorem portGoal_fits (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (a : Fin n × Fin 3) : (portGoal D col a).Fits g f := by
  rcases port_cases D a with ⟨l, hl⟩ | ⟨c, c', hcc, hp, e⟩
  · rcases portGoal_leg (col := col) hl with ⟨i, -, e⟩ | ⟨j, -, e⟩ <;> rw [e]
    · exact fits_topGoal i (legHeight_ge l)
    · exact fits_bottomGoal j (legHeight_ge l)
  · obtain ⟨e1, e2⟩ := portGoal_edge (col := col) hcc hp
    rcases e with rfl | rfl
    · rw [e1]; exact fits_firstGoal (edgeHeight_ge a)
    · rw [e2]; exact fits_secondGoal (edgeHeight_ge c)

private theorem portGoal_height_edge {a b : Fin n × Fin 3} (hab : toLex a < toLex b)
    (h : D.pair (Sum.inl a) = Sum.inl b) (x : Fin n × Fin 3) (hx : x = a ∨ x = b) :
    ∃ s : ℝ, |s| ≤ 1 / 20 ∧ (portGoal D col x).height = edgeHeight m a + s := by
  obtain ⟨e1, e2⟩ := portGoal_edge (col := col) hab h
  rcases hx with rfl | rfl
  · exact ⟨0, by norm_num, by rw [e1]; exact (add_zero _).symm⟩
  · exact ⟨1 / 20, by norm_num, by rw [e2]; rfl⟩

private theorem portGoal_height_leg {a : Fin n × Fin 3} {l : Fin m}
    (h : D.pair (Sum.inl a) = Sum.inr l) : (portGoal D col a).height = legHeight l := by
  rcases portGoal_leg (col := col) h with ⟨i, -, e⟩ | ⟨j, -, e⟩ <;> rw [e] <;> rfl

/-- Only the two halves of an edge end near its height. -/
private theorem portGoal_far {a b x : Fin n × Fin 3} (hab : toLex a < toLex b)
    (h : D.pair (Sum.inl a) = Sum.inl b) (ha : x ≠ a) (hb : x ≠ b) :
    101 ≤ |(portGoal D col x).height - edgeHeight m a| := by
  rcases port_cases D x with ⟨l, hl⟩ | ⟨c, c', hcc, hp, e⟩
  · rw [portGoal_height_leg hl]
    linarith [legHeight_edgeHeight_dist l a]
  · obtain ⟨s, hs, e'⟩ := portGoal_height_edge (col := col) hcc hp x e
    have hne : c ≠ a := by
      rintro rfl
      rcases e with rfl | rfl
      · exact ha rfl
      · exact hb (Sum.inl_injective (hp.symm.trans h))
    rw [e', add_sub_right_comm]
    exact le_abs_add (by linarith [edgeHeight_dist (m := m) hne]) hs

private theorem portGoal_apart (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) {a a' : Fin n × Fin 3} (hne : a ≠ a') :
    GoalsApart (portGoal D col a) (portGoal D col a') := by
  rcases port_cases D a with ⟨l, hl⟩ | ⟨c, c', hcc, hp, e⟩
  · rcases port_cases D a' with ⟨l', hl'⟩ | ⟨c, c', hcc, hp, e⟩
    · refine .inl ?_
      rw [portGoal_height_leg hl, portGoal_height_leg hl']
      refine (by norm_num : (100 : ℝ) ≤ 102).trans (legHeight_dist fun e => hne
        (Sum.inl_injective (D.pair.injective ?_)))
      rw [hl, hl', e]
    · refine .inl ?_
      obtain ⟨s, hs, e'⟩ := portGoal_height_edge (col := col) hcc hp a' e
      rw [portGoal_height_leg hl, e', ← sub_sub, sub_eq_add_neg]
      exact le_abs_add (by linarith [legHeight_edgeHeight_dist l c]) (by rwa [abs_neg])
  · obtain ⟨g1, g2⟩ := portGoal_edge (col := col) hcc hp
    by_cases h' : a' = c ∨ a' = c'
    · refine .inr ⟨edgeHeight m c, edgeHeight_ge c, ?_⟩
      rcases e with rfl | rfl <;> rcases h' with rfl | rfl
      · exact absurd rfl hne
      · exact .inl ⟨g1, g2⟩
      · exact .inr ⟨g2, g1⟩
      · exact absurd rfl hne
    · push Not at h'
      refine .inl ?_
      obtain ⟨s, hs, e'⟩ := portGoal_height_edge (col := col) hcc hp a e
      rw [abs_sub_comm, e', ← sub_sub, sub_eq_add_neg]
      exact le_abs_add (by linarith [portGoal_far (col := col) hcc hp h'.1 h'.2]) (by rwa [abs_neg])

private theorem rowNode_facts (v : Fin n) :
    |(rowNode n v).re| + 4 * rowSize n < 1 ∧ 0 < rowSize n ∧ rowSize n ≤ 1 / 20 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv : ((v : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast v.isLt
  have hs : 0 < rowSize n := by rw [rowSize]; positivity
  refine ⟨?_, hs, ?_⟩
  · have hx : |(rowNode n v).re| ≤ 1 - 2 / ((n : ℝ) + 1) := by
      have e : (rowNode n v).re = (2 * ((v : ℕ) : ℝ) + 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
        simp [rowNode]
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne',
        abs_le]
      constructor <;> linarith [(v : ℕ).cast_nonneg (α := ℝ)]
    have e : 4 * rowSize n = 1 / 5 * (1 / ((n : ℝ) + 1)) := by
      rw [rowSize]
      field_simp
      ring
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have e2 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith
  · rw [rowSize]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])

private theorem rowNode_dist {v w : Fin n} (h : v ≠ w) :
    20 * rowSize n ≤ |(rowNode n v).re - (rowNode n w).re| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (rowNode n v).re - (rowNode n w).re =
      2 * (((v : ℕ) : ℝ) - ((w : ℕ) : ℝ)) / ((n : ℝ) + 1) := by
    simp [rowNode]
    ring
  rw [e, abs_div, abs_of_pos hn, abs_mul, rowSize, le_div_iff₀ hn]
  have h1 : (1 : ℝ) ≤ |((v : ℕ) : ℝ) - ((w : ℕ) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.2 h) with h | h
    · have : ((v : ℕ) : ℝ) + 1 ≤ (w : ℕ) := by exact_mod_cast h
      rw [abs_sub_comm]
      linarith [le_abs_self (((w : ℕ) : ℝ) - ((v : ℕ) : ℝ))]
    · have : ((w : ℕ) : ℝ) + 1 ≤ (v : ℕ) := by exact_mod_cast h
      linarith [le_abs_self (((v : ℕ) : ℝ) - ((w : ℕ) : ℝ))]
  rw [abs_two, show 20 * (1 / (20 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) = 1 by field_simp]
  linarith

private theorem placeable_row (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (v : Fin n) :
    Placeable g f (rowNode n v) (rowSize n) fun k => portGoal D col (v, k) where
  im_eq := rfl
  abs_re := (rowNode_facts v).1
  size_pos := (rowNode_facts v).2.1
  size_le := (rowNode_facts v).2.2
  fits _ := portGoal_fits D col _
  apart _ _ h := portGoal_apart D col fun e => h (congrArg Prod.snd e)

private theorem edgeBall_spec (m : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) ∞ W] (oW : Manifold.Orientation (𝓡 3) W) {J : ℝ × ℂ → W}
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J (slab g f)) (hJi : InjOn J (slab g f))
    (hJo : ∀ p ∈ slab g f, (stdOr).PreservesAt oW J p) (a : Fin n × Fin 3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (edgeBall m J a) ∧ Function.Injective (edgeBall m J a) ∧
      (Manifold.Orientation.euclidean 3).Preserves oW (edgeBall m J a) ∧
      range (edgeBall m J a) = J '' linkBox (edgeHeight m a) := by
  set H := edgeHeight m a
  have hmem : ∀ p, linkModel H p ∈ slab g f := fun p =>
    linkBox_subset_slab H (range_linkModel H ▸ mem_range_self p)
  have hL : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (linkModel H) :=
    (contDiff_linkModel H).contMDiff
  have hJat : ∀ p ∈ slab g f, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J p := fun p hp =>
    hJ.contMDiffAt ((isOpen_slab g f).mem_nhds hp)
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ (edgeBall m J a) := fun q =>
    (hJat _ (hmem _)).comp q
      ((hL _).comp q Clasper.modelToEuclidean.symm.contDiff.contMDiff.contMDiffAt)
  have hpres : (Manifold.Orientation.euclidean 3).Preserves oW (edgeBall m J a) := by
    intro q
    obtain ⟨p, rfl⟩ := Clasper.modelToEuclidean.surjective q
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (Clasper.preserves_modelToEuclidean p) ?_ ((hc _).mdifferentiableAt (by simp))
      (Clasper.modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    have e : edgeBall m J a ∘ Clasper.modelToEuclidean = J ∘ linkModel H := by
      funext x; simp [edgeBall, H]
    rw [e]
    exact Manifold.Orientation.PreservesAt.comp (hJo _ (hmem p)) (preserves_linkModel H p)
      ((hJat _ (hmem p)).mdifferentiableAt (by simp)) ((hL p).mdifferentiableAt (by simp))
  refine ⟨fun q => ?_, fun p q e => ?_, hpres, ?_⟩
  · obtain ⟨A, hA, -⟩ := hpres q
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hc y) ?_
    have : ⇑(mfderiv (𝓡 3) (𝓡 3) (edgeBall m J a) q) = A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  · exact Clasper.modelToEuclidean.symm.injective
      (injective_linkModel H (hJi (hmem _) (hmem _) e))
  · rw [← range_linkModel H, ← range_comp]
    exact Clasper.modelToEuclidean.symm.surjective.range_comp (J ∘ linkModel H)


/-- **The Y-claspers of a diagram.**  An embedding `J` of the slab carries disjoint Y-claspers for
the vertices of a diagram into the manifold.  The two leaves at an edge between vertices are the
standard Hopf link in a ball of their own, which their bands enter in two half planes, and the
circles of the leaf at a leg are those of the goal of its colour. -/
theorem exists_placedFamily (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f)
    {W : Type*} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
    {oW : Manifold.Orientation (𝓡 3) W} {J : ℝ × ℂ → W}
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J (slab g f)) (hJi : InjOn J (slab g f))
    (hJo : ∀ p ∈ slab g f, (stdOr).PreservesAt oW J p) :
    ∃ (S : Fin n → Clasper.GraphClasper oW (∅ : Set W))
      (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
        Fin (S v).numEdges × Bool)
      (χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → W)
      (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) (φ : Fin n × Fin 3 → Space → W),
      (∀ v, (S v).IsYGraph) ∧ (Pairwise fun v w => Disjoint (S v).carrier (S w).carrier) ∧
      (∀ v, Clasper.IsAtlas oW ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
        (fun _ => false) (χ v)) ∧
      (∀ v, Function.Bijective (leafAt v)) ∧
      (∀ v i u, (ends v (.inl (leafAt v i))).1 = (ends v (.inr (.inr (u, i)))).1) ∧
      (∀ a : Fin n × Fin 3, ∀ t : ℝ, ∀ r ∈ Icc (1 : ℝ) (3 / 2), ∃ p ∈ slab g f,
        (route (rowNode n a.1) (rowSize n) a.2 (portGoal D col a)).map
          (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) = p ∧
        χ a.1 (.inl (leafAt a.1 a.2)) (0, (r : ℂ) * Complex.exp (t * Complex.I)) = J p) ∧
      (Pairwise fun a b => Disjoint (range (φ a)) (range (φ b))) ∧
      ∀ a b, toLex a < toLex b → D.pair (.inl a) = .inl b →
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ a) ∧ Function.Injective (φ a) ∧
        (Manifold.Orientation.euclidean 3).Preserves oW (φ a) ∧
        (∀ x ∈ ({a, b} : Set (Fin n × Fin 3)), (S x.1).leaf (leafAt x.1 x.2) ⊆ range (φ a)) ∧
        (∀ w, (S w).carrier ∩ range (φ a) ⊆
          ⋃ x ∈ {x : Fin n × Fin 3 | x = a ∨ x = b}, ⋃ (_ : x.1 = w),
            (S x.1).leaf (leafAt x.1 x.2) ∪
              (S x.1).edge (ends x.1 (.inl (leafAt x.1 x.2))).1) ∧
        ((S a.1).edge (ends a.1 (.inl (leafAt a.1 a.2))).1 ∩ range (φ a) ⊆
          φ a '' Clasper.hopfStub false) ∧
        ((S b.1).edge (ends b.1 (.inl (leafAt b.1 b.2))).1 ∩ range (φ a) ⊆
          φ a '' Clasper.hopfStub true) ∧
        ∀ t : ℝ, ∀ r ∈ Icc (1 : ℝ) (3 / 2),
          χ a.1 (.inl (leafAt a.1 a.2)) (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
            φ a (Clasper.hopfCircle false (4 / 5 + r / 5) t) ∧
          χ b.1 (.inl (leafAt b.1 b.2)) (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
            φ a (Clasper.hopfCircle true (4 / 5 + r / 5) t) := by
  let G : Fin n → Fin 3 → Goal := fun v k => portGoal D col (v, k)
  let s := rowSize n
  have hP : ∀ v, Placeable g f (rowNode n v) s (G v) := placeable_row D col
  let Y : Fin n → ℝ × ℂ → W := fun v => J ∘ yMap (rowNode n v) s (G v)
  choose χ hatlas hχ using fun v => exists_isAtlas_placed (hP v) oW hJ hJi hJo
  let S : Fin n → Clasper.GraphClasper oW (∅ : Set W) := fun v =>
    { numLeaves := 3
      numDiskLeaves := 0
      numNodes := 1
      numEdges := 3
      leaf := fun k => Y v '' flatLeaf k
      diskLeaf := fun d => d.elim0
      node := fun _ => Y v '' Clasper.stdDisc
      edge := fun k => Y v '' flatBand k
      exists_atlas' := ⟨Clasper.flatYEnds, fun _ => false, χ v, hatlas v⟩ }
  have hcar : ∀ v, (S v).carrier = Y v '' flatSurface := fun v => by
    have hd : (⋃ d, (S v).diskLeaf d) = ∅ := iUnion_eq_empty.2 fun d => d.elim0
    have hn : (⋃ u, (S v).node u) = Y v '' Clasper.stdDisc := iUnion_const _
    rw [Clasper.GraphClasper.carrier, hd, hn, union_empty, flatSurface_eq, image_union,
      image_union, image_iUnion, image_iUnion]
  have hslab : ∀ v, ∀ p ∈ flatSurface, yMap (rowNode n v) s (G v) p ∈ slab g f := fun v p hp =>
    yMap_mem_slab (hP v) hp
  have hcont : ∀ v, ContinuousOn (Y v) flatSurface := fun v p hp =>
    ((hJ.contMDiffAt ((isOpen_slab g f).mem_nhds (hslab v p hp))).continuousAt.comp
      (contMDiffAt_yMap (hP v).fits (hP v).size_pos
        (yMap_surface (hP v) hp).1).continuousAt).continuousWithinAt
  have hleaf : ∀ k, flatLeaf k ⊆ flatSurface := fun k p hp => by
    rw [flatSurface_eq]
    exact .inl (.inl (mem_iUnion.2 ⟨k, hp⟩))
  have hband : ∀ k, flatBand k ⊆ flatSurface := fun k p hp => by
    rw [flatSurface_eq]
    exact .inr (mem_iUnion.2 ⟨k, hp⟩)
  have hcircle : ∀ (x : Fin n × Fin 3) (t r : ℝ), 1 ≤ r → r ≤ 3 / 2 →
      χ x.1 (Sum.inl x.2) (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
        J ((route (rowNode n x.1) s x.2 (portGoal D col x)).map
          (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I))) ∧
      (route (rowNode n x.1) s x.2 (portGoal D col x)).map
          (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) ∈ slab g f := by
    intro x t r hr hr'
    obtain ⟨h1, h2⟩ := yMap_circle (rowNode n x.1) s (G x.1) x.2 hr hr' t
    have h3 := hslab x.1 _ (hleaf x.2 ⟨_, h1, rfl⟩)
    beta_reduce at h3
    rw [h2] at h3
    exact ⟨by rw [hχ x.1 x.2 _ h1, h2], h3⟩
  have hY : ∀ v, (S v).IsYGraph := fun v => ⟨rfl, rfl, rfl, by
    rw [hcar]
    exact Clasper.isConnected_flatY_carrier.image _ (hcont v)⟩
  have hdis : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier := fun v w hvw => by
    beta_reduce
    rw [hcar, hcar, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact Set.disjoint_left.1 (disjoint_image_yMap (hP v) (hP w) (rowNode_dist hvw) fun k k' =>
      portGoal_apart D col fun e => hvw (congrArg Prod.fst e))
      ⟨p, hp, rfl⟩ ⟨q, hq, hJi (hslab w q hq) (hslab v p hp) e⟩
  refine ⟨S, fun _ => Clasper.flatYEnds, χ, fun _ => id, edgeBall m J, hY, hdis, hatlas,
    fun _ => Function.bijective_id, fun _ _ _ => rfl,
    fun a t r hr => ⟨_, (hcircle a t r hr.1 hr.2).2, rfl, (hcircle a t r hr.1 hr.2).1⟩,
    fun a a' hne => ?_, fun a b hab hpair => ?_⟩
  · beta_reduce
    rw [(edgeBall_spec m oW hJ hJi hJo a).2.2.2, (edgeBall_spec m oW hJ hJi hJo a').2.2.2]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain rfl : y = x := hJi (linkBox_subset_slab _ hy) (linkBox_subset_slab _ hx) e
    obtain ⟨⟨a1, a2⟩, -⟩ := hx
    obtain ⟨⟨b1, b2⟩, -⟩ := hy
    have hd := edgeHeight_dist (m := m) hne
    rcases abs_cases (edgeHeight m a - edgeHeight m a') with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at hd <;> linarith
  -- the linked leaves in the box of an edge
  obtain ⟨h1, h2, h3, h4⟩ := edgeBall_spec m oW hJ hJi hJo a
  obtain ⟨ga, gb⟩ := portGoal_edge (col := col) hab hpair
  have hpull : ∀ {w p}, p ∈ flatSurface → Y w p ∈ range (edgeBall m J a) →
      yMap (rowNode n w) s (G w) p ∈ linkBox (edgeHeight m a) := fun {w p} hp hx => by
    rw [h4] at hx
    obtain ⟨x, hx, e⟩ := hx
    rwa [← hJi (linkBox_subset_slab _ hx) (hslab w p hp) e]
  have hstub : ∀ {w k p c}, p ∈ flatBand k → Y w p ∈ range (edgeBall m J a) →
      (yMap (rowNode n w) s (G w) p ∈ linkBox (edgeHeight m a) →
        if c then (yMap (rowNode n w) s (G w) p).2.re = 0 ∧
          (yMap (rowNode n w) s (G w) p).2.im < -(2 / 5)
        else 0 < (yMap (rowNode n w) s (G w) p).2.re ∧
          (yMap (rowNode n w) s (G w) p).2.im = -(2 / 5)) →
      Y w p ∈ edgeBall m J a '' Clasper.hopfStub c := fun {w k p c} hp hx h => by
    have hx := hpull (hband k hp) hx
    obtain ⟨q, hq⟩ := (range_linkModel (edgeHeight m a)).symm ▸ hx
    refine ⟨Clasper.modelToEuclidean q, (mem_hopfStub_iff (edgeHeight m a) c q).2 ?_, ?_⟩
    · rw [hq]
      exact h hx
    · rw [edgeBall, ContinuousLinearEquiv.symm_apply_apply, hq]
      rfl
  refine ⟨h1, h2, h3, ?_, fun w => ?_, ?_, ?_, fun t r hr => ?_⟩
  · rintro x hx _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, e⟩ := yMap_leaf (hP x.1) x.2 hp
    rw [h4]
    refine ⟨_, ?_, rfl⟩
    rw [e]
    refine spot_mem_linkBox hu ?_
    rcases hx with rfl | rfl
    exacts [.inl ga, .inr gb]
  · rw [hcar]
    rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    have hx := hpull hp hx
    obtain ⟨-, ⟨-, h0, en⟩ | ⟨k, -, hz, hlb⟩⟩ := yMap_surface (hP w) hp
    · exfalso
      rw [en] at hx
      have h5 := hx.1.1
      simp only [nodeMap, h0] at h5
      linarith [edgeHeight_ge (m := m) a]
    have hk : (w, k) = a ∨ (w, k) = b := by
      by_contra hne
      push Not at hne
      exact not_inZone_of_mem_linkBox ((hP w).fits k) (hP w).size_pos (hP w).size_le
        (hP w).abs_re' (edgeHeight_ge a)
        (by linarith [portGoal_far (col := col) hab hpair hne.1 hne.2]) hx hz
    refine mem_iUnion₂.2 ⟨(w, k), hk, mem_iUnion.2 ⟨rfl, ?_⟩⟩
    exact hlb.imp (fun h => ⟨p, h, rfl⟩) fun h => ⟨p, h, rfl⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    exact hstub (c := false) hp hx fun hx =>
      (yMap_band_of_mem_linkBox (hP a.1) (edgeHeight_ge a) hp hx).1 ga
  · rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    exact hstub (c := true) hp hx fun hx =>
      (yMap_band_of_mem_linkBox (hP b.1) (edgeHeight_ge a) hp hx).2 gb
  · have hc : (1 : ℝ) ≤ 4 / 5 + r / 5 := by linarith [hr.1]
    obtain ⟨l1, l2⟩ := linkModel_hopfCircle (edgeHeight m a) hc (by linarith [hr.2]) t
    have ha := (hcircle a t r hr.1 hr.2).1
    have hb := (hcircle b t r hr.1 hr.2).1
    rw [ga, firstGoal_circle (edgeHeight_ge a) hr.1 hr.2 rfl t] at ha
    rw [gb, secondGoal_circle (edgeHeight_ge a) hr.1 hr.2 rfl t] at hb
    exact ⟨ha.trans (by rw [edgeBall, l1]), hb.trans (by rw [edgeBall, l2])⟩

end FiniteTypeFoundations.Unfolding
