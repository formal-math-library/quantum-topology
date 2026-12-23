/-
The tropical seed and the quiver after the mutations of a flip of two triangles.
-/
import Canon.Cluster.TriangulationQuiver
import Canon.Lemmas.Cluster.FlipGram
import Canon.Lemmas.Cluster.FlipRun

/-!
# A flip of two triangles of a triangulation, on tropical seeds

`η` is a skew form on a lattice and `c` a tropical seed whose matrix `η (c a) (c b)` is that of
the amalgamated quivers of the triangles `T₁ = NSW`, `T₂ = SNE` and of a rest `R` that does not
see the inner vertices of their quadrilateral.  Along `Cluster.Flip.mutations T₁ T₂` all
mutations are green, and afterwards the matrix is that of `Cluster.Flip.upper`, `Flip.lower`
and the same rest.

* `Cluster.FlipSeed.quadVertex`: the vertex at a point of the quadrilateral.
* `Cluster.FlipSeed.squareCentres`: the centres of a step, in the order of the mutations.
* `Cluster.FlipSeed.IsFlipPair`: the labellings agree on the diagonal and nowhere else.
* `Cluster.FlipSeed.IsRest`: the rest vanishes at the inner vertices.
* `Cluster.FlipSeed.amalgamate_fromBCA`, `amalgamate_fromCAB`: rotating a triangle.
* `Cluster.FlipSeed.flip_mutations`: the arguments, the seed and the matrix after a flip.
-/

namespace Cluster

namespace FlipSeed

variable {I : Type*} {m : ℕ}

/-- Being a vertex of the quadrilateral is decided by integer inequalities. -/
instance decidableInQuad (m : ℤ) (p : ℤ × ℤ) : Decidable (InQuad m p) :=
  inferInstanceAs (Decidable ((p.1 - m) % 2 = 0 ∧
    (p.1 ≤ m ∧ -m ≤ p.1 ∧ 2 * p.2 - p.1 ≤ m ∧ -m ≤ 2 * p.2 - p.1) ∧
    (p.2 < m ∧ -m < p.2) ∧ p.1 - p.2 < m ∧ -m < p.1 - p.2))

/-- The vertex at the point `(σ, x)` of the quadrilateral of two triangles `T₁ = NSW`,
`T₂ = SNE`. -/
def quadVertex (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I) (p : ℤ × ℤ) : I :=
  if h : InQuad (m : ℤ) p then
    if h' : p.2 ≤ 0 then
      T₁ (.of (((m : ℤ) + p.1) / 2).toNat (((m : ℤ) - p.1 + 2 * p.2) / 2).toNat (-p.2).toNat
        (by simp only [InQuad] at h; omega))
    else
      T₂ (.of (((m : ℤ) - p.1) / 2).toNat (((m : ℤ) + p.1 - 2 * p.2) / 2).toNat p.2.toNat
        (by simp only [InQuad] at h; omega))
  else T₁ (.of 1 (m - 1) 0 (by omega))

/-- The centre of the square `(a, b)` of step `s + 1` of a flip. -/
def squarePoint (m s a b : ℕ) : ℤ × ℤ :=
  (2 * (a : ℤ) + 2 * (b : ℤ) + 2 - m, 2 * (a : ℤ) - s)

/-- The centres of step `s + 1` of a flip, in the order in which the mutations take them. -/
def squareCentres (m s : ℕ) : List (ℤ × ℤ) :=
  (List.range (s + 1)).flatMap fun a => (List.range (m - 1 - s)).map fun b => squarePoint m s a b

/-- The labellings of two triangles agree on the diagonal of their quadrilateral, and identify
no other vertices of it. -/
def IsFlipPair (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I) : Prop :=
  (∀ p r : TriangleVertex m, p.z = 0 → r.x = p.y → r.y = p.x → T₁ p = T₂ r) ∧
    Set.InjOn (quadVertex hm T₁ T₂) {p | InQuad (m : ℤ) p}

/-- A matrix that vanishes in the rows and columns of the inner vertices of the quadrilateral. -/
def IsRest (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I) (R : Matrix I I ℤ) : Prop :=
  ∀ u, IsInner (m : ℤ) u → ∀ b,
    R (quadVertex hm T₁ T₂ u) b = 0 ∧ R b (quadVertex hm T₁ T₂ u) = 0

/-- The quarter turn read backwards: the point of the quadrilateral at a turned point. -/
def unturn (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - 2 * p.2, p.1 - p.2)

/-- The point of a vertex of the first triangle. -/
def firstPoint (p : TriangleVertex m) : ℤ × ℤ :=
  ((p.x : ℤ) - p.y - p.z, -p.z)

/-- The point of a vertex of the second triangle. -/
def secondPoint (p : TriangleVertex m) : ℤ × ℤ :=
  ((p.y : ℤ) - p.x + p.z, p.z)

/-- The vertices of the first triangle lie in the quadrilateral. -/
theorem inQuad_firstPoint (p : TriangleVertex m) : InQuad (m : ℤ) (firstPoint p) := by
  have := p.valid
  simp only [InQuad, firstPoint]
  omega

/-- The vertices of the second triangle lie in the quadrilateral. -/
theorem inQuad_secondPoint (p : TriangleVertex m) : InQuad (m : ℤ) (secondPoint p) := by
  have := p.valid
  simp only [InQuad, secondPoint]
  omega

/-- The quarter turn maps the quadrilateral to itself. -/
theorem inQuad_turn {m : ℤ} {p : ℤ × ℤ} (h : InQuad m p) : InQuad m (turn p) := by
  simp only [InQuad, turn] at *
  omega

/-- The inverse quarter turn maps the quadrilateral to itself. -/
theorem inQuad_unturn {m : ℤ} {p : ℤ × ℤ} (h : InQuad m p) : InQuad m (unturn p) := by
  simp only [InQuad, unturn] at *
  omega

/-- The inverse quarter turn undoes the quarter turn. -/
theorem turn_unturn (p : ℤ × ℤ) : turn (unturn p) = p := by
  ext <;> simp only [turn, unturn] <;> omega

/-- An inner vertex is a vertex. -/
theorem inQuad_of_isInner {m : ℤ} {p : ℤ × ℤ} (h : IsInner m p) : InQuad m p := by
  simp only [InQuad, IsInner] at *
  omega

/-- An inner vertex is on no side. -/
theorem quadForm_of_isInner {m : ℤ} {u : ℤ × ℤ} (h : IsInner m u) (v : ℤ × ℤ) :
    quadForm m u v = 2 * pairing u v := by
  rw [quadForm, if_neg]
  simp only [OnOneSide, IsInner] at *
  omega

/-- The vertices of the first triangle in the quadrilateral. -/
theorem quadVertex_firstPoint (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I)
    (p : TriangleVertex m) : quadVertex hm T₁ T₂ (firstPoint p) = T₁ p := by
  have := p.valid
  have h : (firstPoint p).2 ≤ 0 := by simp only [firstPoint]; omega
  rw [quadVertex, dif_pos (inQuad_firstPoint p), dif_pos h]
  congr 1
  ext <;> simp only [firstPoint] <;> omega

/-- The vertices of the second triangle in the quadrilateral. -/
theorem quadVertex_secondPoint (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I}
    (hT : IsFlipPair hm T₁ T₂) (p : TriangleVertex m) :
    quadVertex hm T₁ T₂ (secondPoint p) = T₂ p := by
  have := p.valid
  rw [quadVertex, dif_pos (inQuad_secondPoint p)]
  split_ifs with h
  · simp only [secondPoint] at h
    refine hT.1 _ p ?_ ?_ ?_ <;> simp only [secondPoint] <;> omega
  · congr 1
    ext <;> simp only [secondPoint] <;> omega

/-- Turning the pair of new triangles gives back the same vertices. -/
theorem quadVertex_turn (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} (_hT : IsFlipPair hm T₁ T₂)
    {p : ℤ × ℤ} (hp : InQuad (m : ℤ) p) :
    quadVertex hm (fun r => Flip.upper T₁ T₂ r.fromCAB) (fun r => Flip.lower T₁ T₂ r.fromCAB)
      (turn p) = quadVertex hm T₁ T₂ p := by
  obtain ⟨σ, x⟩ := p
  have hq := inQuad_turn hp
  rw [quadVertex, dif_pos hq, quadVertex, dif_pos hp]
  have hp' := hp
  have hq' := hq
  simp only [InQuad, turn] at hp' hq'
  by_cases h : x - σ ≤ 0
  · rw [dif_pos (show (turn (σ, x)).2 ≤ 0 from h)]
    simp only [Flip.upper]
    by_cases h' : x ≤ 0
    · rw [dif_pos h', dif_pos (by simp only [TriangleVertex.fromCAB, turn]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB, turn] <;> omega
    · rw [dif_neg h', dif_neg (by simp only [TriangleVertex.fromCAB, turn]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB, turn] <;> omega
  · rw [dif_neg (show ¬(turn (σ, x)).2 ≤ 0 from h)]
    simp only [Flip.lower]
    by_cases h' : x ≤ 0
    · rw [dif_pos h', dif_pos (by simp only [TriangleVertex.fromCAB, turn]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB, turn] <;> omega
    · rw [dif_neg h', dif_neg (by simp only [TriangleVertex.fromCAB, turn]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB, turn] <;> omega

/-- The new triangles, read from the new diagonal, form a flip pair. -/
theorem isFlipPair_flip (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I}
    (hT : IsFlipPair hm T₁ T₂) :
    IsFlipPair hm (fun r => Flip.upper T₁ T₂ r.fromCAB) (fun r => Flip.lower T₁ T₂ r.fromCAB) := by
  refine ⟨fun p r hp h1 h2 => ?_, fun a ha b hb h => ?_⟩
  · have := p.valid
    have := r.valid
    simp only [Flip.upper, Flip.lower]
    by_cases h : p.x ≤ p.y
    · rw [dif_pos (show p.fromCAB.z ≤ p.fromCAB.x from h),
        dif_pos (by simp only [TriangleVertex.fromCAB]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB] <;> omega
    · rw [dif_neg (show ¬p.fromCAB.z ≤ p.fromCAB.x from h),
        dif_neg (by simp only [TriangleVertex.fromCAB]; omega)]
      congr 1; ext <;> simp only [TriangleVertex.fromCAB] <;> omega
  · rw [← turn_unturn a, ← turn_unturn b, quadVertex_turn hm hT (inQuad_unturn ha),
      quadVertex_turn hm hT (inQuad_unturn hb)] at h
    rw [← turn_unturn a, ← turn_unturn b, hT.2 (inQuad_unturn ha) (inQuad_unturn hb) h]

/-- A centre of the list of mutations is the vertex at its point. -/
theorem squareCentre_eq_quadVertex (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I)
    (s : Fin (m - 1)) (a : Fin ((s : ℕ) + 1)) (b : Fin (m - 1 - (s : ℕ))) :
    Flip.squareCentre T₁ T₂ s a b = quadVertex hm T₁ T₂ (squarePoint m s a b) := by
  have hs := s.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hq : InQuad (m : ℤ) (squarePoint m s a b) := by
    simp only [InQuad, squarePoint]; omega
  rw [quadVertex, dif_pos hq, Flip.squareCentre]
  by_cases h : 2 * (a : ℕ) ≤ s
  · rw [dif_pos h, dif_pos (by simp only [squarePoint]; omega)]
    congr 1; ext <;> simp only [squarePoint] <;> omega
  · rw [dif_neg h, dif_neg (by simp only [squarePoint]; omega)]
    congr 1; ext <;> simp only [squarePoint] <;> omega

/-- The mutations of a flip are the vertices at the centres of its steps. -/
theorem mutations_eq_map (hm : 2 ≤ m) (T₁ T₂ : TriangleVertex m → I) :
    Flip.mutations T₁ T₂ =
      ((List.range (m - 1)).flatMap (squareCentres m)).map (quadVertex hm T₁ T₂) := by
  simp only [Flip.mutations, squareCentres, List.map_flatMap, List.map_map,
    ← List.map_coe_finRange_eq_range, List.flatMap_map, Function.comp_def,
    squareCentre_eq_quadVertex hm T₁ T₂]

/-- The centres of the steps, as listed, are the centres of a flip. -/
theorem isFlipSequence_squareCentres (m : ℕ) : IsFlipSequence (m : ℤ) (squareCentres m) := by
  intro s hs
  refine ⟨List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩, fun p => ?_⟩
  · exact List.nodup_range.map fun b b' h => by
      simp only [squarePoint, Prod.mk.injEq] at h; omega
  · refine List.nodup_range.imp fun {a a'} h p hp hp' => h ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', -, h'⟩ := List.mem_map.1 hp'
    simp only [squarePoint, Prod.mk.injEq] at h'
    omega
  · obtain ⟨σ, x⟩ := p
    simp only [squareCentres, List.mem_flatMap, List.mem_map, List.mem_range, squarePoint,
      InStep, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl, rfl⟩
      omega
    · intro h
      exact ⟨((x + s) / 2).toNat, by omega,
        ((σ + m - 2 - (x + s)) / 2).toNat, by omega, by omega, by omega⟩

/-- The vectors of the seed after the flip, by their parts. -/
theorem after_eq_parts {L : Type*} [AddCommGroup L] (e : ℤ × ℤ → L) {m : ℤ} (_hm : 2 ≤ m)
    {p : ℤ × ℤ} (hp : InQuad m p) :
    after e m (m - 1) p =
      ((Kind.of m p).parts m p).1 • e (p.1, ((Kind.of m p).parts m p).2.1) +
        ((Kind.of m p).parts m p).2.2.1 • segment e p.1 ((Kind.of m p).parts m p).2.2.2.1
          ((Kind.of m p).parts m p).2.2.2.2 := by
  obtain ⟨σ, x⟩ := p
  simp only [InQuad] at hp
  simp only [after, afterData, Kind.of]
  rw [if_neg (show ¬(m - 1 < x ∨ x < -(m - 1)) by omega)]
  by_cases hB : σ = m ∨ σ = -m ∨ 2 * x - σ = m ∨ 2 * x - σ = -m
  · rw [if_pos hB, if_pos hB]
    by_cases hG : (x < 0 ∧ 0 < σ - x) ∨ (0 < x ∧ σ - x < 0)
    · rw [if_pos hG, if_pos hG]
      simp only [Kind.parts, value, segment, one_smul]
      rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with h | h
      · rw [if_pos h, min_eq_left h.le, max_eq_right (by omega),
          show (-x + 1).toNat = (-x).toNat + 1 by omega, Finset.sum_range_succ', add_comm]
        refine congrArg₂ (· + ·) (congrArg e ?_) (Finset.sum_congr rfl fun t _ => congrArg e ?_)
        · simp
        · simp only [Prod.mk.injEq, true_and]; push_cast; ring
      · rw [if_neg (by omega), min_eq_right h.le, max_eq_left (by omega),
          show (x + 1).toNat = x.toNat + 1 by omega, Finset.sum_range_succ, add_comm]
        refine congrArg₂ (· + ·) (congrArg e ?_) rfl
        simp only [Prod.mk.injEq, true_and]; omega
    · rw [if_neg hG, if_neg hG]
      simp [Kind.parts, value, segment]
  · rw [if_neg hB, if_neg hB]
    rcases lt_trichotomy (σ - x) 0 with h | h | h
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
      simp [Kind.parts, value, segment]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp [Kind.parts, value, segment]
    · rw [if_pos (by omega), if_pos h, if_pos h]
      simp [Kind.parts, value, segment]

/-- A vertex of the first triangle is that of a point exactly when the points agree. -/
theorem firstPoint_eq (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂)
    {p : TriangleVertex m} {u : ℤ × ℤ} (hu : InQuad (m : ℤ) u)
    (h : T₁ p = quadVertex hm T₁ T₂ u) : firstPoint p = u :=
  hT.2 (inQuad_firstPoint p) hu ((quadVertex_firstPoint hm T₁ T₂ p).trans h)

/-- A vertex of the second triangle is that of a point exactly when the points agree. -/
theorem secondPoint_eq (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂)
    {p : TriangleVertex m} {u : ℤ × ℤ} (hu : InQuad (m : ℤ) u)
    (h : T₂ p = quadVertex hm T₁ T₂ u) : secondPoint p = u :=
  hT.2 (inQuad_secondPoint p) hu ((quadVertex_secondPoint hm hT p).trans h)

/-- An indicator depends only on the truth of its proposition. -/
theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q :=
  if_congr h rfl rfl

/-- The pairing of two points on the west of the old diagonal, not both on it. -/
theorem pairing_of_nonpos {u v : ℤ × ℤ} (hu : u.2 ≤ 0) (hv : v.2 ≤ 0)
    (h : u.2 ≠ 0 ∨ v.2 ≠ 0) :
    pairing u v = ind (v.1 = u.1 + 2 ∧ u.2 = v.2 - 1) + ind (v.1 = u.1 - 2 ∧ u.2 = v.2)
      + ind (v.1 = u.1 ∧ u.2 = v.2 + 1) - ind (v.1 = u.1 - 2 ∧ u.2 = v.2 + 1)
      - ind (v.1 = u.1 + 2 ∧ u.2 = v.2) - ind (v.1 = u.1 ∧ u.2 = v.2 - 1) := by
  have h' : ¬(0 ≤ u.2 ∧ 0 ≤ v.2) := by omega
  simp [pairing, ind, hu, hv, ← and_assoc, h']

/-- The pairing of two points on the east of the old diagonal, not both on it. -/
theorem pairing_of_nonneg {u v : ℤ × ℤ} (hu : 0 ≤ u.2) (hv : 0 ≤ v.2)
    (h : u.2 ≠ 0 ∨ v.2 ≠ 0) :
    pairing u v = ind (v.1 = u.1 - 2 ∧ u.2 = v.2 + 1) + ind (v.1 = u.1 + 2 ∧ u.2 = v.2)
      + ind (v.1 = u.1 ∧ u.2 = v.2 - 1) - ind (v.1 = u.1 + 2 ∧ u.2 = v.2 - 1)
      - ind (v.1 = u.1 - 2 ∧ u.2 = v.2) - ind (v.1 = u.1 ∧ u.2 = v.2 + 1) := by
  have h' : ¬(u.2 ≤ 0 ∧ v.2 ≤ 0) := by omega
  simp [pairing, ind, hu, hv, ← and_assoc, h']

/-- The weight of the steps of a triangle by their three directions. -/
theorem triangleArrow_eq (p r : TriangleVertex m) :
    triangleArrow p r =
      (if (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) ∨ (p.z = 0 ∧ r.z = 0) then 1 else 2) *
        (ind (r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z) +
          ind (r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z) +
          ind (r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1)) := by
  rw [triangleArrow]
  generalize (if (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) ∨ (p.z = 0 ∧ r.z = 0) then (1 : ℤ)
    else 2) = c
  simp only [ind]
  split_ifs <;> omega

/-- The matrix of the first triangle is the quadrilateral's form, off the diagonal. -/
theorem triangleMatrix_firstPoint {p r : TriangleVertex m} (h : p.z ≠ 0 ∨ r.z ≠ 0) :
    triangleMatrix m p r = -quadForm m (firstPoint p) (firstPoint r) := by
  have := p.valid
  have := r.valid
  rw [quadForm, pairing_of_nonpos (by simp only [firstPoint]; omega)
    (by simp only [firstPoint]; omega) (by simp only [firstPoint]; omega)]
  have hside : OnOneSide (m : ℤ) (firstPoint p) (firstPoint r) ↔
      (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) := by
    simp only [OnOneSide, firstPoint]; omega
  rw [if_congr hside rfl rfl]
  simp only [triangleMatrix_apply, triangleArrow_eq, firstPoint]
  rw [ind_congr (P := r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z + 2 ∧ -(p.z : ℤ) = -r.z - 1) (by omega),
    ind_congr (P := r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z - 2 ∧ -(p.z : ℤ) = -r.z) (by omega),
    ind_congr (P := r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z ∧ -(p.z : ℤ) = -r.z + 1) (by omega),
    ind_congr (P := p.x = r.x + 1 ∧ p.y = r.y ∧ p.z + 1 = r.z)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z - 2 ∧ -(p.z : ℤ) = -r.z + 1) (by omega),
    ind_congr (P := p.x + 1 = r.x ∧ p.y = r.y + 1 ∧ p.z = r.z)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z + 2 ∧ -(p.z : ℤ) = -r.z) (by omega),
    ind_congr (P := p.x = r.x ∧ p.y + 1 = r.y ∧ p.z = r.z + 1)
      (Q := (r.x : ℤ) - r.y - r.z = p.x - p.y - p.z ∧ -(p.z : ℤ) = -r.z - 1) (by omega)]
  by_cases hs : (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0)
  · rw [if_pos hs, if_pos (by omega), if_pos (by omega)]
    ring_nf
  · rw [if_neg hs, if_neg (by omega), if_neg (by omega)]
    ring_nf

/-- The matrix of the second triangle is the quadrilateral's form, off the diagonal. -/
theorem triangleMatrix_secondPoint {p r : TriangleVertex m} (h : p.z ≠ 0 ∨ r.z ≠ 0) :
    triangleMatrix m p r = -quadForm m (secondPoint p) (secondPoint r) := by
  have := p.valid
  have := r.valid
  rw [quadForm, pairing_of_nonneg (by simp only [secondPoint]; omega)
    (by simp only [secondPoint]; omega) (by simp only [secondPoint]; omega)]
  have hside : OnOneSide (m : ℤ) (secondPoint p) (secondPoint r) ↔
      (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) := by
    simp only [OnOneSide, secondPoint]; omega
  rw [if_congr hside rfl rfl]
  simp only [triangleMatrix_apply, triangleArrow_eq, secondPoint]
  rw [ind_congr (P := r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z - 2 ∧ (p.z : ℤ) = r.z + 1) (by omega),
    ind_congr (P := r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z + 2 ∧ (p.z : ℤ) = r.z) (by omega),
    ind_congr (P := r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z ∧ (p.z : ℤ) = r.z - 1) (by omega),
    ind_congr (P := p.x = r.x + 1 ∧ p.y = r.y ∧ p.z + 1 = r.z)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z + 2 ∧ (p.z : ℤ) = r.z - 1) (by omega),
    ind_congr (P := p.x + 1 = r.x ∧ p.y = r.y + 1 ∧ p.z = r.z)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z - 2 ∧ (p.z : ℤ) = r.z) (by omega),
    ind_congr (P := p.x = r.x ∧ p.y + 1 = r.y ∧ p.z = r.z + 1)
      (Q := (r.y : ℤ) - r.x + r.z = p.y - p.x + p.z ∧ (p.z : ℤ) = r.z + 1) (by omega)]
  by_cases hs : (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0)
  · rw [if_pos hs, if_pos (by omega), if_pos (by omega)]
    ring_nf
  · rw [if_neg hs, if_neg (by omega), if_neg (by omega)]
    ring_nf

/-- The two matrices cancel along the common diagonal. -/
theorem triangleMatrix_diagonal {p r p' r' : TriangleVertex m} (hp : p.z = 0) (hr : r.z = 0)
    (hp' : p'.z = 0) (hr' : r'.z = 0) (hpx : p'.x = p.y) (hrx : r'.x = r.y) :
    triangleMatrix m p r + triangleMatrix m p' r' = 0 := by
  have := p.valid
  have := r.valid
  have := p'.valid
  have := r'.valid
  have e₁ : ((r'.x + 1 = p'.x ∧ r'.y = p'.y + 1 ∧ r'.z = p'.z) ∨
      (r'.x = p'.x ∧ r'.y + 1 = p'.y ∧ r'.z = p'.z + 1) ∨
      (r'.x = p'.x + 1 ∧ r'.y = p'.y ∧ r'.z + 1 = p'.z)) ↔
      ((p.x + 1 = r.x ∧ p.y = r.y + 1 ∧ p.z = r.z) ∨
      (p.x = r.x ∧ p.y + 1 = r.y ∧ p.z = r.z + 1) ∨
      (p.x = r.x + 1 ∧ p.y = r.y ∧ p.z + 1 = r.z)) := by omega
  have e₂ : ((p'.x + 1 = r'.x ∧ p'.y = r'.y + 1 ∧ p'.z = r'.z) ∨
      (p'.x = r'.x ∧ p'.y + 1 = r'.y ∧ p'.z = r'.z + 1) ∨
      (p'.x = r'.x + 1 ∧ p'.y = r'.y ∧ p'.z + 1 = r'.z)) ↔
      ((r.x + 1 = p.x ∧ r.y = p.y + 1 ∧ r.z = p.z) ∨
      (r.x = p.x ∧ r.y + 1 = p.y ∧ r.z = p.z + 1) ∨
      (r.x = p.x + 1 ∧ r.y = p.y ∧ r.z + 1 = p.z)) := by omega
  simp only [triangleMatrix_apply, triangleArrow]
  rw [if_pos (show _ ∨ _ ∨ (r.z = 0 ∧ p.z = 0) from .inr (.inr ⟨hr, hp⟩)),
    if_pos (show _ ∨ _ ∨ (p.z = 0 ∧ r.z = 0) from .inr (.inr ⟨hp, hr⟩)),
    if_pos (show _ ∨ _ ∨ (r'.z = 0 ∧ p'.z = 0) from .inr (.inr ⟨hr', hp'⟩)),
    if_pos (show _ ∨ _ ∨ (p'.z = 0 ∧ r'.z = 0) from .inr (.inr ⟨hp', hr'⟩)),
    if_congr e₁ rfl rfl, if_congr e₂ rfl rfl]
  ring

/-- Two points strictly on opposite sides of the old diagonal are not joined. -/
theorem quadForm_eq_zero {m : ℤ} {u v : ℤ × ℤ}
    (h : (u.2 < 0 ∧ 0 < v.2) ∨ (v.2 < 0 ∧ 0 < u.2)) : quadForm m u v = 0 := by
  have : pairing u v = 0 := by simp (disch := omega) only [pairing, ind, if_neg]; rfl
  rw [quadForm, this]; simp

/-- The old diagonal carries no arrow. -/
theorem quadForm_diagonal {m : ℤ} {u v : ℤ × ℤ} (hu : u.2 = 0) (hv : v.2 = 0) :
    quadForm m u v = 0 := by
  have : pairing u v = 0 := by simp [pairing, ind, hu, hv]
  rw [quadForm, this]; simp


/-- Rotating a triangle keeps its matrix. -/
theorem triangleMatrix_fromBCA (p r : TriangleVertex m) :
    triangleMatrix m p.fromBCA r.fromBCA = triangleMatrix m p r := by
  simp only [triangleMatrix_apply, triangleArrow, TriangleVertex.fromBCA]
  congr 1 <;> refine if_congr ?_ (if_congr ?_ rfl rfl) rfl <;> omega

section Flip

variable [DecidableEq I] {L : Type*} [AddCommGroup L] (η : L →+ L →+ ℤ)

/-- A vertex outside a triangle has a zero row and column in its amalgamated matrix. -/
theorem amalgamate_eq_zero (T : TriangleVertex m → I) {a : I} (ha : ∀ p, T p ≠ a) (b : I) :
    amalgamate T (triangleMatrix m) a b = 0 ∧ amalgamate T (triangleMatrix m) b a = 0 := by
  simp [amalgamate, Finset.filter_false_of_mem (fun p _ => ha p)]

/-- An injective labelling carries a triangle's matrix to the entries at its labels. -/
theorem amalgamate_apply (T : TriangleVertex m → I) (hT : Function.Injective T)
    (p r : TriangleVertex m) :
    amalgamate T (triangleMatrix m) (T p) (T r) = triangleMatrix m p r := by
  simp [amalgamate, hT.eq_iff, Finset.filter_eq']

omit [DecidableEq I] in
/-- The labels of the first triangle of a flip pair are distinct. -/
theorem injective_fst (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂) :
    Function.Injective T₁ := fun p r h => by
  have e := hT.2 (inQuad_firstPoint p) (inQuad_firstPoint r)
    (by rw [quadVertex_firstPoint, quadVertex_firstPoint, h])
  have := p.valid
  have := r.valid
  simp only [firstPoint, Prod.mk.injEq] at e
  ext <;> omega

omit [DecidableEq I] in
/-- The labels of the second triangle of a flip pair are distinct. -/
theorem injective_snd (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂) :
    Function.Injective T₂ := fun p r h => by
  have e := hT.2 (inQuad_secondPoint p) (inQuad_secondPoint r)
    (by rw [quadVertex_secondPoint hm hT, quadVertex_secondPoint hm hT, h])
  have := p.valid
  have := r.valid
  simp only [secondPoint, Prod.mk.injEq] at e
  ext <;> omega

/-- The points on the west of the diagonal are those of the first triangle. -/
theorem exists_firstPoint {u : ℤ × ℤ} (hu : InQuad (m : ℤ) u) (h : u.2 ≤ 0) :
    ∃ p : TriangleVertex m, firstPoint p = u := by
  obtain ⟨σ, x⟩ := u
  simp only [InQuad] at hu
  refine ⟨.of (((m : ℤ) + σ) / 2).toNat (((m : ℤ) - σ + 2 * x) / 2).toNat (-x).toNat (by omega), ?_⟩
  ext <;> simp only [firstPoint] <;> omega

/-- The points on the east of the diagonal are those of the second triangle. -/
theorem exists_secondPoint {u : ℤ × ℤ} (hu : InQuad (m : ℤ) u) (h : 0 ≤ u.2) :
    ∃ p : TriangleVertex m, secondPoint p = u := by
  obtain ⟨σ, x⟩ := u
  simp only [InQuad] at hu
  refine ⟨.of (((m : ℤ) - σ) / 2).toNat (((m : ℤ) + σ - 2 * x) / 2).toNat x.toNat (by omega), ?_⟩
  ext <;> simp only [secondPoint] <;> omega

/-- The sum of the amalgamated matrices of two triangles is twice the arrows of the
quadrilateral, sides counted half. -/
theorem amalgamate_quadVertex (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I}
    (hT : IsFlipPair hm T₁ T₂) {u w : ℤ × ℤ} (hu : InQuad (m : ℤ) u) (hw : InQuad (m : ℤ) w) :
    amalgamate T₁ (triangleMatrix m) (quadVertex hm T₁ T₂ u) (quadVertex hm T₁ T₂ w) +
        amalgamate T₂ (triangleMatrix m) (quadVertex hm T₁ T₂ u) (quadVertex hm T₁ T₂ w) =
      -quadForm m u w := by
  have h1 : ∀ {u}, InQuad (m : ℤ) u → 0 < u.2 → ∀ p, T₁ p ≠ quadVertex hm T₁ T₂ u :=
    fun hu h p he => by
      have := congrArg Prod.snd (firstPoint_eq hm hT hu he)
      simp only [firstPoint] at this
      omega
  have h2 : ∀ {u}, InQuad (m : ℤ) u → u.2 < 0 → ∀ p, T₂ p ≠ quadVertex hm T₁ T₂ u :=
    fun hu h p he => by
      have := congrArg Prod.snd (secondPoint_eq hm hT hu he)
      simp only [secondPoint] at this
      omega
  have hw1 : ∀ p r, quadVertex hm T₁ T₂ (firstPoint p) = T₁ p ∧
      amalgamate T₁ (triangleMatrix m) (T₁ p) (T₁ r) = triangleMatrix m p r := fun p r =>
    ⟨quadVertex_firstPoint hm T₁ T₂ p, amalgamate_apply T₁ (injective_fst hm hT) p r⟩
  have hw2 : ∀ p r, quadVertex hm T₁ T₂ (secondPoint p) = T₂ p ∧
      amalgamate T₂ (triangleMatrix m) (T₂ p) (T₂ r) = triangleMatrix m p r := fun p r =>
    ⟨quadVertex_secondPoint hm hT p, amalgamate_apply T₂ (injective_snd hm hT) p r⟩
  rcases (by omega : (u.2 < 0 ∧ w.2 ≤ 0) ∨ (u.2 ≤ 0 ∧ w.2 < 0) ∨ (0 < u.2 ∧ 0 ≤ w.2) ∨
      (0 ≤ u.2 ∧ 0 < w.2) ∨ (u.2 = 0 ∧ w.2 = 0) ∨
      ((u.2 < 0 ∧ 0 < w.2) ∨ (w.2 < 0 ∧ 0 < u.2))) with h | h | h | h | h | h
  · rw [(amalgamate_eq_zero T₂ (h2 hu h.1) _).1, add_zero]
    obtain ⟨p, rfl⟩ := exists_firstPoint hu h.1.le
    obtain ⟨r, rfl⟩ := exists_firstPoint hw h.2
    rw [(hw1 p r).1, (hw1 r p).1, (hw1 p r).2,
      triangleMatrix_firstPoint (.inl (by simp only [firstPoint] at h; omega))]
  · rw [(amalgamate_eq_zero T₂ (h2 hw h.2) _).2, add_zero]
    obtain ⟨p, rfl⟩ := exists_firstPoint hu h.1
    obtain ⟨r, rfl⟩ := exists_firstPoint hw h.2.le
    rw [(hw1 p r).1, (hw1 r p).1, (hw1 p r).2,
      triangleMatrix_firstPoint (.inr (by simp only [firstPoint] at h; omega))]
  · rw [(amalgamate_eq_zero T₁ (h1 hu h.1) _).1, zero_add]
    obtain ⟨p, rfl⟩ := exists_secondPoint hu h.1.le
    obtain ⟨r, rfl⟩ := exists_secondPoint hw h.2
    rw [(hw2 p r).1, (hw2 r p).1, (hw2 p r).2,
      triangleMatrix_secondPoint (.inl (by simp only [secondPoint] at h; omega))]
  · rw [(amalgamate_eq_zero T₁ (h1 hw h.2) _).2, zero_add]
    obtain ⟨p, rfl⟩ := exists_secondPoint hu h.1
    obtain ⟨r, rfl⟩ := exists_secondPoint hw h.2.le
    rw [(hw2 p r).1, (hw2 r p).1, (hw2 p r).2,
      triangleMatrix_secondPoint (.inr (by simp only [secondPoint] at h; omega))]
  · rw [quadForm_diagonal h.1 h.2, neg_zero]
    obtain ⟨p, rfl⟩ := exists_firstPoint hu h.1.le
    obtain ⟨r, rfl⟩ := exists_firstPoint hw h.2.le
    simp only [firstPoint] at h
    have := p.valid
    have := r.valid
    have e : ∀ p : TriangleVertex m, p.z = 0 → ∃ p' : TriangleVertex m,
        p'.z = 0 ∧ p'.x = p.y ∧ T₁ p = T₂ p' := fun p hp => by
      have := p.valid
      exact ⟨.of p.y p.x 0 (by omega), rfl, rfl, hT.1 p _ hp rfl rfl⟩
    obtain ⟨p', hp', hpx, hpe⟩ := e p (by omega)
    obtain ⟨r', hr', hrx, hre⟩ := e r (by omega)
    rw [(hw1 p r).1, (hw1 r p).1, (hw1 p r).2, hpe, hre, (hw2 p' r').2]
    exact triangleMatrix_diagonal (by omega) (by omega) hp' hr' hpx hrx
  · rw [quadForm_eq_zero h, neg_zero]
    rcases h with h | h
    · rw [(amalgamate_eq_zero T₁ (h1 hw h.2) _).2, (amalgamate_eq_zero T₂ (h2 hu h.1) _).1,
        add_zero]
    · rw [(amalgamate_eq_zero T₁ (h1 hu h.2) _).1, (amalgamate_eq_zero T₂ (h2 hw h.1) _).2,
        add_zero]

/-- Rotating a triangle does not change its amalgamated matrix. -/
theorem amalgamate_fromBCA (T : TriangleVertex m → I) :
    amalgamate (fun p => T p.fromBCA) (triangleMatrix m) = amalgamate T (triangleMatrix m) := by
  ext a b
  let e : TriangleVertex m ≃ TriangleVertex m :=
    ⟨TriangleVertex.fromBCA, TriangleVertex.fromCAB, fun _ => rfl, fun _ => rfl⟩
  simp only [amalgamate, Matrix.of_apply, Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  refine if_congr Iff.rfl (Fintype.sum_equiv e _ _ fun r => ?_) rfl
  exact if_congr Iff.rfl (triangleMatrix_fromBCA p r).symm rfl

/-- Rotating a triangle the other way does not change its amalgamated matrix. -/
theorem amalgamate_fromCAB (T : TriangleVertex m → I) :
    amalgamate (fun p => T p.fromCAB) (triangleMatrix m) = amalgamate T (triangleMatrix m) :=
  (amalgamate_fromBCA fun p => T p.fromCAB).symm

/-- A flip of two triangles on tropical seeds: the arguments of its mutations are the segments of
the squares; the seed afterwards is `after` inside the quadrilateral and unchanged outside; its
matrix is that of the two new triangles and the same rest. -/
theorem flip_mutations (hη : ∀ x y, η x y = -η y x) (hm : 2 ≤ m) (c : I → L)
    {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂) {R : Matrix I I ℤ}
    (hR : IsRest hm T₁ T₂ R)
    (hc : ∀ a b, η (c a) (c b) = amalgamate T₁ (triangleMatrix m) a b +
      amalgamate T₂ (triangleMatrix m) a b + R a b) :
    GreenRun.args (-η) c (Flip.mutations T₁ T₂) =
        (List.range (m - 1)).flatMap (fun s => (squareCentres m s).map
          (stepVector (c ∘ quadVertex hm T₁ T₂) ((s : ℤ) + 1))) ∧
      (∀ p, InQuad (m : ℤ) p →
        GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) (quadVertex hm T₁ T₂ p) =
          after (c ∘ quadVertex hm T₁ T₂) m ((m : ℤ) - 1) p) ∧
      (∀ z, (∀ p, InQuad (m : ℤ) p → quadVertex hm T₁ T₂ p ≠ z) →
        GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) z = c z) ∧
      ∀ a b, η (GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) a)
          (GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) b) =
        amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) a b +
          amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) a b + R a b := by
  have hskew : ∀ x y, (-η) x y = -(-η) y x := fun x y => by
    simp only [AddMonoidHom.neg_apply, hη x y]
  set v := quadVertex hm T₁ T₂ with hv
  have hq : IsQuadSeed (-η) (c ∘ v) (m : ℤ) := fun u w hu hw => by
    simp only [Function.comp_apply, AddMonoidHom.neg_apply, hc]
    rw [hv, amalgamate_quadVertex hm hT (inQuad_of_isInner hu) hw, (hR u hu _).1, add_zero,
      neg_neg, quadForm_of_isInner hu]
  have hne : ∀ z, (∀ p, InQuad (m : ℤ) p → v p ≠ z) →
      (∀ p, T₁ p ≠ z) ∧ ∀ p, T₂ p ≠ z := fun z hz =>
    ⟨fun p h => hz _ (inQuad_firstPoint p) ((quadVertex_firstPoint hm T₁ T₂ p).trans h),
      fun p h => hz _ (inQuad_secondPoint p) ((quadVertex_secondPoint hm hT p).trans h)⟩
  have hout : ∀ z, (∀ p, InQuad (m : ℤ) p → v p ≠ z) → ∀ u, IsInner (m : ℤ) u →
      (-η) (c (v u)) (c z) = 0 := fun z hz u hu => by
    simp only [AddMonoidHom.neg_apply, hc, (amalgamate_eq_zero T₁ (hne z hz).1 _).2,
      (amalgamate_eq_zero T₂ (hne z hz).2 _).2, hv, (hR u hu z).1, add_zero, neg_zero]
  obtain ⟨hargs, hin, hz⟩ := seedAfter_flip hskew c v hT.2 hq hout
    (isFlipSequence_squareCentres m) (m - 1) (by omega)
  rw [← mutations_eq_map] at hargs hin hz
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  simp only [hm1] at hin
  refine ⟨hargs, hin, hz, ?_⟩
  have hT' := isFlipPair_flip hm hT
  set v' := quadVertex hm (fun r => Flip.upper T₁ T₂ r.fromCAB)
    (fun r => Flip.lower T₁ T₂ r.fromCAB) with hv'
  have hvv : ∀ p, InQuad (m : ℤ) p → v' (turn p) = v p := fun p hp => quadVertex_turn hm hT hp
  have hnew : ∀ a b, amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) a b +
      amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) a b =
      amalgamate (fun r => Flip.upper T₁ T₂ r.fromCAB) (triangleMatrix m) a b +
        amalgamate (fun r => Flip.lower T₁ T₂ r.fromCAB) (triangleMatrix m) a b := fun a b => by
    rw [amalgamate_fromCAB, amalgamate_fromCAB]
  have hne' : ∀ z, (∀ p, InQuad (m : ℤ) p → v p ≠ z) → ∀ b,
      (amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) z b +
          amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) z b = 0) ∧
        amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) b z +
          amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) b z = 0 := fun z hz' b => by
    have hz'' : ∀ p, InQuad (m : ℤ) p → v' p ≠ z := fun p hp h => hz' (unturn p)
      (inQuad_unturn hp) (by rw [← hvv _ (inQuad_unturn hp), turn_unturn, h])
    rw [hnew, hnew]
    constructor
    · rw [(amalgamate_eq_zero _ (fun p h => hz'' _ (inQuad_firstPoint p)
        ((quadVertex_firstPoint hm _ _ p).trans h)) b).1, (amalgamate_eq_zero _ (fun p h =>
        hz'' _ (inQuad_secondPoint p) ((quadVertex_secondPoint hm hT' p).trans h)) b).1, add_zero]
    · rw [(amalgamate_eq_zero _ (fun p h => hz'' _ (inQuad_firstPoint p)
        ((quadVertex_firstPoint hm _ _ p).trans h)) b).2, (amalgamate_eq_zero _ (fun p h =>
        hz'' _ (inQuad_secondPoint p) ((quadVertex_secondPoint hm hT' p).trans h)) b).2, add_zero]
  set c' := GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) with hc'
  set e := c ∘ v with he
  -- the pairing of an old vertex or an old inner segment with an old vertex
  have hpt : ∀ u w, InQuad (m : ℤ) u → InQuad (m : ℤ) w →
      η (e u) (e w) = -quadForm m u w + R (v u) (v w) := fun u w hu hw => by
    simp only [he, Function.comp_apply, hc, hv]
    rw [amalgamate_quadVertex hm hT hu hw]
  have hseg : ∀ (σ a : ℤ) (k : ℕ), a ≤ 0 → 0 < a + k →
      (∀ t : ℕ, t < k → IsInner (m : ℤ) (σ, a + t)) → ∀ w, InQuad (m : ℤ) w →
        η (segment e σ a k) (e w) = -(2 * rowPairing σ a k w) := by
    intro σ a k ha hk hin' w hw
    simp only [segment, map_sum, AddMonoidHom.finsetSum_apply]
    rw [Finset.sum_congr rfl fun (t : ℕ) ht => (show η (e (σ, a + (t : ℤ))) (e w) =
        -(2 * pairing (σ, a + t) w) by
      rw [hpt _ _ (inQuad_of_isInner (hin' t (Finset.mem_range.1 ht))) hw,
        quadForm_of_isInner (hin' t (Finset.mem_range.1 ht)), hv,
        (hR _ (hin' t (Finset.mem_range.1 ht)) _).1, add_zero]),
      Finset.sum_neg_distrib, ← Finset.mul_sum, sum_pairing _ _ _ ha hk]
  have hparts : ∀ p, InQuad (m : ℤ) p →
      let d := (Kind.of (m : ℤ) p).parts m p
      (d.1 = 0 ∨ InQuad (m : ℤ) (p.1, d.2.1)) ∧
        (d.1 = 0 → IsInner (m : ℤ) p) ∧ (d.1 = 0 ∨ d.1 = 1) ∧
        ((d.2.1 = p.2 ∧ d.1 = 1) ∨ IsInner (m : ℤ) p) ∧
        (IsInner (m : ℤ) p → d.1 = 0 ∨ IsInner (m : ℤ) (p.1, d.2.1)) ∧
        (d.2.2.1 = 0 ∨ (d.2.2.2.1 ≤ 0 ∧ 0 < d.2.2.2.1 + d.2.2.2.2 ∧
          ∀ t : ℕ, t < d.2.2.2.2 → IsInner (m : ℤ) (p.1, d.2.2.2.1 + t))) := by
    rintro ⟨σ, x⟩ hp
    simp only [InQuad] at hp
    simp only [Kind.of]
    split_ifs
    all_goals simp only [Kind.parts, IsInner, InQuad]
    all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try split_ifs)
    all_goals (try simp only [and_self, and_true, or_true, true_or, false_or, one_ne_zero,
      false_imp_iff, implies_true])
    all_goals first
      | omega
      | refine ⟨?_, ?_, fun t ht => ?_⟩ <;> omega
      | refine Or.inr ⟨?_, ?_, fun t ht => ?_⟩ <;> omega
  have key : ∀ p r, InQuad (m : ℤ) p → InQuad (m : ℤ) r →
      (Kind.of (m : ℤ) p = .grown → Kind.of (m : ℤ) r = .grown) →
      η (c' (v p)) (c' (v r)) = -quadForm m (turn p) (turn r) + R (v p) (v r) := by
    intro p r hp hr hpr
    rw [hin p hp, hin r hr, after_eq_parts e (by omega) hp, after_eq_parts e (by omega) hr]
    obtain ⟨hu, hu0, hu1, hub, hui, hs⟩ := hparts p hp
    obtain ⟨hw, hw0, hw1, hwb, hwi, hs'⟩ := hparts r hr
    rw [← kindPairing_eq_quadForm hp hr hpr, partsPairing]
    generalize (Kind.of (m : ℤ) p).parts m p = d at hu hu0 hu1 hub hui hs
    generalize (Kind.of (m : ℤ) r).parts m r = d' at hw hw0 hw1 hwb hwi hs'
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have t1 : d.1 * d'.1 * η (e (p.1, d.2.1)) (e (r.1, d'.2.1)) =
        -(d.1 * d'.1 * quadForm m (p.1, d.2.1) (r.1, d'.2.1)) + R (v p) (v r) := by
      by_cases hip : IsInner (m : ℤ) p
      · rw [show R (v p) (v r) = 0 from (hR p hip _).1]
        rcases hui hip with h | h
        · rw [h]; ring
        rcases hw1 with h' | h'
        · rw [h']; ring
        rcases hw with h'' | h''
        · omega
        rw [hpt _ _ (inQuad_of_isInner h) h'', show R (v (p.1, d.2.1)) (v (r.1, d'.2.1)) = 0
          from (hR _ h _).1]
        ring
      obtain ⟨hx, hd⟩ := hub.resolve_right hip
      by_cases hir : IsInner (m : ℤ) r
      · rw [show R (v p) (v r) = 0 from (hR r hir _).2]
        rcases hwi hir with h | h
        · rw [h]; ring
        rw [hpt _ _ (by rw [hx]; exact hp) (inQuad_of_isInner h),
          show R (v (p.1, d.2.1)) (v (r.1, d'.2.1)) = 0 from (hR _ h _).2]
        ring
      obtain ⟨hy, hd'⟩ := hwb.resolve_right hir
      rw [hd, hd', hx, hy, hpt _ _ hp hr]
      ring
    have t2 : d.2.2.1 * d'.1 * η (segment e p.1 d.2.2.2.1 d.2.2.2.2) (e (r.1, d'.2.1)) =
        -(2 * (d.2.2.1 * d'.1 *
          rowPairing p.1 d.2.2.2.1 d.2.2.2.2 (r.1, d'.2.1))) := by
      rcases hs with h | ⟨ha, hk, hi⟩
      · rw [h]; ring
      rcases hw with h' | h'
      · rw [h']; ring
      rw [hseg _ _ _ ha hk hi _ h']
      ring
    have t3 : d.1 * d'.2.2.1 * η (e (p.1, d.2.1)) (segment e r.1 d'.2.2.2.1 d'.2.2.2.2) =
        2 * (d.1 * d'.2.2.1 * rowPairing r.1 d'.2.2.2.1 d'.2.2.2.2 (p.1, d.2.1)) := by
      rcases hs' with h | ⟨ha, hk, hi⟩
      · rw [h]; ring
      rcases hu with h' | h'
      · rw [h']; ring
      rw [hη, hseg _ _ _ ha hk hi _ h']
      ring
    have t4 : d.2.2.1 * d'.2.2.1 * η (segment e p.1 d.2.2.2.1 d.2.2.2.2)
          (segment e r.1 d'.2.2.2.1 d'.2.2.2.2) =
        -(2 * (d.2.2.1 * d'.2.2.1 * segmentPairing p.1 d.2.2.2.1 d.2.2.2.2 r.1
          d'.2.2.2.1 d'.2.2.2.2)) := by
      rcases hs with h | ⟨ha, hk, hi⟩
      · rw [h]; ring
      rcases hs' with h | ⟨ha', hk', hi'⟩
      · rw [h]; ring
      rw [show segment e r.1 d'.2.2.2.1 d'.2.2.2.2 = ∑ t ∈ Finset.range d'.2.2.2.2,
        e (r.1, d'.2.2.2.1 + t) from rfl, map_sum,
        Finset.sum_congr rfl fun t ht => hseg _ _ _ ha hk hi _
          (inQuad_of_isInner (hi' t (Finset.mem_range.1 ht)))]
      have hsum : ∀ (b c τ : ℤ) (k : ℕ), ∑ t ∈ Finset.range k, ind (r.1 = τ ∧ b + (t : ℤ) = c) =
          ind (r.1 = τ ∧ b ≤ c ∧ c < b + k) := fun b c τ k => sum_range_ind _ b c k
      simp only [rowPairing, segmentPairing, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
      ring
    linear_combination t1 + t2 + t3 + t4
  intro a b
  by_cases ha : ∃ p, InQuad (m : ℤ) p ∧ v p = a
  · obtain ⟨p, hp, rfl⟩ := ha
    by_cases hb : ∃ r, InQuad (m : ℤ) r ∧ v r = b
    · obtain ⟨r, hr, rfl⟩ := hb
      rw [hnew, ← hvv p hp, ← hvv r hr,
        amalgamate_quadVertex hm hT' (inQuad_turn hp) (inQuad_turn hr), hvv p hp, hvv r hr]
      by_cases hpr : Kind.of (m : ℤ) p = .grown → Kind.of (m : ℤ) r = .grown
      · rw [key p r hp hr hpr]
      · rw [Classical.not_imp] at hpr
        rw [hη, key r p hr hp fun _ => hpr.1, quadForm_skew _ (turn r)]
        have hRskew := hc (v r) (v p)
        have hRskew' := hc (v p) (v r)
        rw [hη, hRskew'] at hRskew
        rw [amalgamate_quadVertex hm hT hp hr, amalgamate_quadVertex hm hT hr hp,
          quadForm_skew _ r] at hRskew
        omega
    · push Not at hb
      have hzb := hz b hb
      rw [(hne' b hb _).2, zero_add, hin p hp, hzb, after_eq_parts e (by omega) hp]
      obtain ⟨hu, hu0, hu1, hub, hui, hs⟩ := hparts p hp
      generalize (Kind.of (m : ℤ) p).parts m p = d at hu hu0 hu1 hub hui hs
      simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      have hz1 : ∀ u, InQuad (m : ℤ) u → η (e u) (c b) = R (v u) b := fun u _ => by
        simp only [he, Function.comp_apply, hc, (amalgamate_eq_zero T₁ (hne b hb).1 _).2,
          (amalgamate_eq_zero T₂ (hne b hb).2 _).2, zero_add]
      have hsz : d.2.2.1 * η (segment e p.1 d.2.2.2.1 d.2.2.2.2) (c b) = 0 := by
        rcases hs with h | ⟨-, -, hi⟩
        · rw [h, zero_mul]
        simp only [segment, map_sum, AddMonoidHom.finsetSum_apply]
        rw [Finset.sum_eq_zero fun t ht => ?_, mul_zero]
        rw [hz1 _ (inQuad_of_isInner (hi t (Finset.mem_range.1 ht))), hv,
          (hR _ (hi t (Finset.mem_range.1 ht)) _).1]
      rw [hsz, add_zero]
      by_cases hip : IsInner (m : ℤ) p
      · rw [show R (v p) b = 0 from (hR p hip _).1]
        rcases hui hip with h | h
        · rw [h, zero_mul]
        rw [hz1 _ (inQuad_of_isInner h), show R (v (p.1, d.2.1)) b = 0 from (hR _ h _).1,
          mul_zero]
      · obtain ⟨hx, hd⟩ := hub.resolve_right hip
        rw [hd, hx, hz1 _ hp, one_mul]
  · push Not at ha
    rw [(hne' a ha _).1, zero_add, hz a ha]
    by_cases hb : ∃ r, InQuad (m : ℤ) r ∧ v r = b
    · obtain ⟨r, hr, rfl⟩ := hb
      rw [hin r hr, after_eq_parts e (by omega) hr]
      obtain ⟨hw, hw0, hw1, hwb, hwi, hs⟩ := hparts r hr
      generalize (Kind.of (m : ℤ) r).parts m r = d at hw hw0 hw1 hwb hwi hs
      simp only [map_add, map_zsmul, smul_eq_mul]
      have hz1 : ∀ u, InQuad (m : ℤ) u → η (c a) (e u) = R a (v u) := fun u _ => by
        simp only [he, Function.comp_apply, hc, (amalgamate_eq_zero T₁ (hne a ha).1 _).1,
          (amalgamate_eq_zero T₂ (hne a ha).2 _).1, zero_add]
      have hsz : d.2.2.1 * η (c a) (segment e r.1 d.2.2.2.1 d.2.2.2.2) = 0 := by
        rcases hs with h | ⟨-, -, hi⟩
        · rw [h, zero_mul]
        simp only [segment, map_sum]
        rw [Finset.sum_eq_zero fun t ht => ?_, mul_zero]
        rw [hz1 _ (inQuad_of_isInner (hi t (Finset.mem_range.1 ht))), hv,
          (hR _ (hi t (Finset.mem_range.1 ht)) _).2]
      rw [hsz, add_zero]
      by_cases hir : IsInner (m : ℤ) r
      · rw [show R a (v r) = 0 from (hR r hir _).2]
        rcases hwi hir with h | h
        · rw [h, zero_mul]
        rw [hz1 _ (inQuad_of_isInner h), show R a (v (r.1, d.2.1)) = 0 from (hR _ h _).2,
          mul_zero]
      · obtain ⟨hy, hd⟩ := hwb.resolve_right hir
        rw [hd, hy, hz1 _ hr, one_mul]
    · push Not at hb
      rw [hz b hb, hc, (amalgamate_eq_zero T₁ (hne a ha).1 _).1,
        (amalgamate_eq_zero T₂ (hne a ha).2 _).1, zero_add, zero_add]

end Flip

end FlipSeed

end Cluster
