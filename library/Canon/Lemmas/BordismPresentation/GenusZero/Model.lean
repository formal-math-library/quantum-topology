/-
The model holed disc, its markings given by bracketings, and parametrisations of e-surfaces by it.
-/
import Canon.BordismPresentation.GenusZero
import Canon.Lemmas.BordismPresentation.GenusZero.Rotation
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# The planar model of the genus zero Lego game

The model disc with `k ≥ 2` holes has holes of radius `1/2` centred at the real points
`2 i + 1 - k`, `i < k`, and outer radius `k - 1/(2k)`.  For `k = 1` the outer circle is the circle
of the hole, so the formulas give no annulus; the model is used for `k ≥ 2` only.

The holes `s, …, s + m - 1` lie in the round disc about `2 s + m - k` of radius `m - 1/(2m)`; these
discs are nested or disjoint as the intervals are.  So every bracketing of `k` letters gives nested
circles, the curves of a marking, and a node map of each node gives its seams.

## Main definitions

* `BordismPresentation.GenusZero.IsNodeMap`, `nodeMap`: the standard pair of pants at a node.
* `BordismPresentation.GenusZero.IsParam X k Φ`: `Φ` parametrises the e-surface by the model.
* `BordismPresentation.GenusZero.IsTreeMarking X Φ t M`: `M` is the marking of the bracketing
  `t` in the parametrisation `Φ`.
* `BordismPresentation.GenusZero.IsModelHomeo`, `adjacentTwist`, `holeTwist`, `ModelIsotopic`:
  homeomorphisms of the model which translate the holes, and their classes.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-! ### Circles of the model -/

/-- The centre of the hole with index `i` of the model disc with `k` holes. -/
def holeCentre (k i : ℕ) : ℂ :=
  ((2 * i + 1 - k : ℝ) : ℂ)

/-- The centre of the circle around the holes `s, …, s + m - 1`. -/
def nodeCentre (k s m : ℕ) : ℂ :=
  ((2 * s + m - k : ℝ) : ℂ)

/-- The radius of the circle around `m` consecutive holes. -/
def nodeRadius (m : ℕ) : ℝ :=
  m - 1 / (2 * m)

/-- The centres of the holes of the model disc with `k` holes. -/
def holeCentres (k : ℕ) : Finset ℂ :=
  (Finset.range k).image (holeCentre k)

/-- The closed model disc with `k` holes, for `k ≥ 2`.  There is no annulus among these sets: the
formula gives a circle for `k = 1` (`modelDisc_one`) and a point for `k = 0`. -/
def modelDisc (k : ℕ) : Set ℂ :=
  Planar.holedDisc (nodeRadius k) (holeCentres k)

/-- The open model disc with `k` holes, for `k ≥ 2`.  For `k ≤ 1` the formula gives the empty set
(`modelRegion_one`). -/
def modelRegion (k : ℕ) : Set ℂ :=
  Planar.openHoledDisc (nodeRadius k) (holeCentres k)

/-- The boundary circles of the model disc. -/
def modelCircles (k : ℕ) : Set (Set ℂ) :=
  Planar.circles (nodeRadius k) (holeCentres k)

/-- The lowest points of the boundary circles of the model disc. -/
def modelVertices (k : ℕ) : Set ℂ :=
  Planar.vertices (nodeRadius k) (holeCentres k)

theorem mem_holeCentres {k : ℕ} {a : ℂ} : a ∈ holeCentres k ↔ ∃ i < k, holeCentre k i = a := by
  simp [holeCentres]

theorem holeCentre_eq_nodeCentre (k i : ℕ) : holeCentre k i = nodeCentre k i 1 := by
  simp [holeCentre, nodeCentre]

theorem nodeRadius_one : nodeRadius 1 = 1 / 2 := by
  norm_num [nodeRadius]

theorem nodeRadius_two : nodeRadius 2 = 7 / 4 := by
  norm_num [nodeRadius]

/-- With one hole the formula of the closed model disc gives the circle of the hole. -/
theorem modelDisc_one : modelDisc 1 = sphere 0 (1 / 2) := by
  simp [modelDisc, Planar.holedDisc, holeCentres, holeCentre, nodeRadius_one]

/-- With one hole the formula of the open model disc gives the empty set. -/
theorem modelRegion_one : modelRegion 1 = ∅ := by
  simpa [modelRegion, Planar.openHoledDisc, holeCentres, holeCentre, nodeRadius_one] using
    sdiff_eq_bot_iff.2 (ball_subset_closedBall (x := (0 : ℂ)) (ε := 2⁻¹))

theorem nodeCentre_self (k : ℕ) : nodeCentre k 0 k = 0 := by
  simp [nodeCentre]

theorem nodeRadius_pos {m : ℕ} (hm : 1 ≤ m) : 0 < nodeRadius m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [nodeRadius, sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

theorem norm_nodeCentre_sub (k s m s' m' : ℕ) :
    ‖nodeCentre k s m - nodeCentre k s' m'‖ = |2 * (s : ℝ) + m - (2 * s' + m')| := by
  rw [nodeCentre, nodeCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  ring

/-- The distance of two hole centres. -/
theorem norm_holeCentre_sub (k i j : ℕ) :
    ‖holeCentre k i - holeCentre k j‖ = 2 * |(i : ℝ) - j| := by
  rw [holeCentre, holeCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show (2 * (i : ℝ) + 1 - k) - (2 * j + 1 - k) = 2 * ((i : ℝ) - j) by ring, abs_mul, abs_two]

/-- Two different holes have centres at distance at least two. -/
theorem two_le_norm_holeCentre_sub {k i j : ℕ} (h : i ≠ j) :
    2 ≤ ‖holeCentre k i - holeCentre k j‖ := by
  rw [norm_holeCentre_sub]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  linarith

/-- The hole centres lie within `k - 1` of the origin. -/
theorem norm_holeCentre_le {k i : ℕ} (hi : i < k) : ‖holeCentre k i‖ ≤ (k : ℝ) - 1 := by
  rw [holeCentre, Complex.norm_real, Real.norm_eq_abs]
  have h : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- With at least two holes the outer radius is at least `k - 1/4`. -/
theorem sub_le_nodeRadius {k : ℕ} (hk : 2 ≤ k) : (k : ℝ) - 1 / 4 ≤ nodeRadius k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [nodeRadius]
  gcongr
  linarith

/-- The circles of an interval and of a proper subinterval are strictly nested, the gap being at
least `1 - 1/(2m)`, and in particular at least `3/4`. -/
theorem norm_nodeCentre_sub_add_le {k s m s' m' : ℕ} (hm' : 1 ≤ m') (hs : s ≤ s')
    (he : s' + m' ≤ s + m) :
    ‖nodeCentre k s' m' - nodeCentre k s m‖ + nodeRadius m' ≤ m - 1 / (2 * m') := by
  rw [norm_nodeCentre_sub]
  have h1 : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have h2 : (s' : ℝ) + m' ≤ s + m := by exact_mod_cast he
  have h3 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  have h4 : |2 * (s' : ℝ) + m' - (2 * s + m)| ≤ m - m' := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [nodeRadius]
  linarith

theorem norm_nodeCentre_sub_add_lt {k s m s' m' : ℕ} (hm' : 1 ≤ m') (hlt : m' < m) (hs : s ≤ s')
    (he : s' + m' ≤ s + m) :
    ‖nodeCentre k s' m' - nodeCentre k s m‖ + nodeRadius m' < nodeRadius m := by
  refine (norm_nodeCentre_sub_add_le hm' hs he).trans_lt ?_
  have h : (m' : ℝ) < m := by exact_mod_cast hlt
  have h' : (0 : ℝ) < m' := by exact_mod_cast hm'
  simp only [nodeRadius]
  gcongr

/-- The circles of disjoint intervals bound disjoint discs. -/
theorem nodeRadius_add_le {k s m s' m' : ℕ} (he : s + m ≤ s') :
    nodeRadius m + nodeRadius m' + (1 / (2 * m) + 1 / (2 * m')) ≤
      ‖nodeCentre k s m - nodeCentre k s' m'‖ := by
  rw [norm_nodeCentre_sub, abs_sub_comm]
  have h1 : (s : ℝ) + m ≤ s' := by exact_mod_cast he
  refine le_trans ?_ (le_abs_self _)
  simp only [nodeRadius]
  linarith

/-! ### Node maps -/

/-- The homeomorphism `μ` is a node map for blocks of `p` and `q` holes: it carries the standard
pair of pants to the node, its holes, scaled, onto the discs of the two blocks, doubles or scales
outside, commutes with conjugation and keeps the upper half plane. -/
structure IsNodeMap (p q : ℕ) (μ : ℂ ≃ₜ ℂ) : Prop where
  /-- The left hole goes to the disc of the first block. -/
  left : ∀ z, ‖z + 1‖ ≤ 1 / 2 → μ z = -(q : ℂ) + (2 * nodeRadius p : ℝ) * (z + 1)
  /-- The right hole goes to the disc of the second block. -/
  right : ∀ z, ‖z - 1‖ ≤ 1 / 2 → μ z = (p : ℂ) + (2 * nodeRadius q : ℝ) * (z - 1)
  /-- The outside is scaled. -/
  outer : ∀ z, 2 ≤ ‖z‖ → μ z = (nodeRadius (p + q) / 2 : ℝ) * z
  /-- It commutes with conjugation. -/
  map_conj : ∀ z, μ (conj z) = conj (μ z)
  /-- It keeps the upper half plane. -/
  im_pos : ∀ z : ℂ, 0 < z.im → 0 < (μ z).im

open Classical in
/-- A node map for blocks of `p` and `q` holes, centred at the origin. -/
def baseNodeMap (p q : ℕ) : ℂ ≃ₜ ℂ :=
  if h : ∃ μ, IsNodeMap p q μ then h.choose else Homeomorph.refl ℂ

theorem isNodeMap_baseNodeMap {p q : ℕ} (h : ∃ μ, IsNodeMap p q μ) :
    IsNodeMap p q (baseNodeMap p q) := by
  rw [baseNodeMap, dif_pos h]
  exact h.choose_spec

/-- The node map of the node with the blocks `s, …, s + p - 1` and `s + p, …, s + p + q - 1`. -/
def nodeMap (k s p q : ℕ) : ℂ ≃ₜ ℂ :=
  (baseNodeMap p q).trans (Homeomorph.addLeft (nodeCentre k s (p + q)))

theorem nodeMap_apply (k s p q : ℕ) (z : ℂ) :
    nodeMap k s p q z = nodeCentre k s (p + q) + baseNodeMap p q z :=
  rfl

/-! ### Markings of bracketings -/

/-- The number of letters of a bracketing. -/
def size (t : Bracketing Unit) : ℕ :=
  t.word.length

theorem size_leaf (a : Unit) : size (.leaf a) = 1 :=
  rfl

theorem size_join (l r : Bracketing Unit) : size (.join l r) = size l + size r :=
  List.length_append

theorem one_le_size (t : Bracketing Unit) : 1 ≤ size t :=
  List.length_pos_iff.2 t.word_ne_nil

/-- The nodes of a bracketing which starts at the letter `s`: the first letter and the sizes of
the two blocks. -/
def pieces : ℕ → Bracketing Unit → List (ℕ × ℕ × ℕ)
  | _, .leaf _ => []
  | s, .join l r => (s, size l, size r) :: (pieces s l ++ pieces (s + size l) r)

/-- The blocks of a node are nonempty and lie in the interval of the bracketing. -/
theorem mem_pieces {s : ℕ} {t : Bracketing Unit} {x : ℕ × ℕ × ℕ} (hx : x ∈ pieces s t) :
    1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ s ≤ x.1 ∧ x.1 + x.2.1 + x.2.2 ≤ s + size t := by
  induction t generalizing s with
  | leaf a => simp [pieces] at hx
  | join l r hl hr =>
    have := size_join l r
    have := one_le_size l
    have := one_le_size r
    simp only [pieces, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only
      omega
    · have := hl hx
      omega
    · have := hr hx
      omega

/-- Every node other than the root has a smaller interval. -/
theorem mem_pieces_tail {s : ℕ} {t : Bracketing Unit} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (pieces s t).tail) : x.2.1 + x.2.2 < size t := by
  cases t with
  | leaf a => simp [pieces] at hx
  | join l r =>
    have := size_join l r
    have := one_le_size l
    have := one_le_size r
    simp only [pieces, List.tail_cons, List.mem_append] at hx
    rcases hx with hx | hx <;>
    · have := mem_pieces hx
      omega

/-- The circle of a node of a bracketing of `k` letters. -/
def nodeCircle (k : ℕ) (x : ℕ × ℕ × ℕ) : Set ℂ :=
  sphere (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2))

/-- The lowest point of the circle of a node. -/
def nodePoint (k : ℕ) (x : ℕ × ℕ × ℕ) : ℂ :=
  nodeCentre k x.1 (x.2.1 + x.2.2) - nodeRadius (x.2.1 + x.2.2) * Complex.I

/-- The seams of a node. -/
def nodeSeams (k : ℕ) (x : ℕ × ℕ × ℕ) : Set (Set ℂ) :=
  (fun A => nodeMap k x.1 x.2.1 x.2.2 '' A) '' Planar.standardSeams

/-- The curves of a bracketing: the circles of its nodes other than the root. -/
def treeCircles (t : Bracketing Unit) : Set (Set ℂ) :=
  nodeCircle (size t) '' {x | x ∈ (pieces 0 t).tail}

/-- The points on the curves of a bracketing. -/
def treePoints (t : Bracketing Unit) : Set ℂ :=
  nodePoint (size t) '' {x | x ∈ (pieces 0 t).tail}

/-- The seams of a bracketing. -/
def treeSeams (t : Bracketing Unit) : Set (Set ℂ) :=
  ⋃ x ∈ {x | x ∈ pieces 0 t}, nodeSeams (size t) x

/-! ### Parametrisations -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The map `Φ` parametrises the e-surface by the model disc with `k` holes, boundary to boundary
and lowest points to marked points, preserving orientation. -/
structure IsParam (X : ESurface I S) (k : ℕ) (Φ : ℂ → S) : Prop where
  /-- It is continuous on the model. -/
  continuousOn : ContinuousOn Φ (modelDisc k)
  /-- It is injective on the model. -/
  injOn : InjOn Φ (modelDisc k)
  /-- It is onto. -/
  image_eq : Φ '' modelDisc k = univ
  /-- It preserves orientation in the interior. -/
  preserves : ∀ z ∈ modelRegion k, PreservesOrientationAt X.orientation Φ z
  /-- The boundary is the image of the circles. -/
  boundary_eq : I.boundary S = Φ '' ⋃₀ modelCircles k
  /-- The lowest points go to marked points. -/
  mapsTo_vertices : MapsTo Φ (modelVertices k) X.markedPoints

/-- The marking `M` is that of the bracketing `t` in the parametrisation `Φ`. -/
structure IsTreeMarking (X : ESurface I S) (Φ : ℂ → S) (t : Bracketing Unit) (M : Marking X) :
    Prop where
  /-- The curves. -/
  curves_eq : M.curves = (fun C => Φ '' C) '' treeCircles t
  /-- The points. -/
  points_eq : M.points = Φ '' treePoints t
  /-- The seams. -/
  seams_eq : M.seams = (fun A => Φ '' A) '' treeSeams t

omit [FiniteDimensional ℝ E] in
/-- A bracketing has at most one marking in a parametrisation. -/
theorem IsTreeMarking.unique {X : ESurface I S} {Φ : ℂ → S} {t : Bracketing Unit}
    {M M' : Marking X} (h : IsTreeMarking X Φ t M) (h' : IsTreeMarking X Φ t M') : M = M' :=
  Marking.ext (h.curves_eq.trans h'.curves_eq.symm) (h.points_eq.trans h'.points_eq.symm)
    (h.seams_eq.trans h'.seams_eq.symm)

variable [T2Space S]

/-- The vertex of a standard marking in the graph of moves. -/
def stdVertex {X : ESurface I S} (M : Marking X) (hM : M.IsStandard) : StandardMarkingClass X :=
  ⟨M.toClass, M, rfl, hM⟩

/-- The markings of two bracketings in two parametrisations lie in one component of the graph of
moves. -/
def TreeConnected (X : ESurface I S) (Φ : ℂ → S) (t : Bracketing Unit) (Φ' : ℂ → S)
    (t' : Bracketing Unit) : Prop :=
  ∀ (M M' : Marking X) (hM : M.IsStandard) (hM' : M'.IsStandard), IsTreeMarking X Φ t M →
    IsTreeMarking X Φ' t' M' →
      (planarMoveGraph X).Reachable (stdVertex M hM) (stdVertex M' hM')

/-! ### Homeomorphisms of the model -/

/-- The homeomorphism `g` of the plane fixes the outside of the model and permutes the holes by
translations. -/
structure IsModelHomeo (k : ℕ) (g : ℂ ≃ₜ ℂ) : Prop where
  /-- The outside is fixed. -/
  fixed : ∀ z, nodeRadius k ≤ ‖z‖ → g z = z
  /-- The holes are translated onto holes. -/
  translate : ∃ π : Equiv.Perm (Fin k), ∀ (i : Fin k) z, ‖z - holeCentre k i‖ ≤ 1 / 2 →
    g z = z + (holeCentre k (π i) - holeCentre k i)

/-- The half twist which exchanges the holes `i` and `i + 1`, translating them. -/
def adjacentTwist (k i : ℕ) : ℂ ≃ₜ ℂ :=
  ((Planar.turnHomeo (holeCentre k (i + 1)) (-Real.pi) (1 / 2) (3 / 5)).trans
    (Planar.turnHomeo (holeCentre k i) (-Real.pi) (1 / 2) (3 / 5))).trans
      (Planar.turnHomeo (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4))

/-- The full twist in a collar of the hole `j`. -/
def holeTwist (k j : ℕ) : ℂ ≃ₜ ℂ :=
  Planar.turnHomeo (holeCentre k j) (2 * Real.pi) (1 / 2) (3 / 5)

/-- The half twists of neighbours and the twists of the holes. -/
def elementaryHomeos (k : ℕ) : Set (ℂ ≃ₜ ℂ) :=
  {g | ∃ i, i + 1 < k ∧ g = adjacentTwist k i} ∪ {g | ∃ j < k, g = holeTwist k j}

/-- Two homeomorphisms of the model differ by an isotopy which fixes everything off the open
model. -/
def ModelIsotopic (k : ℕ) (g g' : ℂ ≃ₜ ℂ) : Prop :=
  Homeomorph.IsotopicThrough (Homeomorph.fixing (modelRegion k)ᶜ) (g'⁻¹ * g) 1

end BordismPresentation.GenusZero
