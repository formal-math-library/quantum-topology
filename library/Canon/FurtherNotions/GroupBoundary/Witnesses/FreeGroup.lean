/-
The boundary of a free group.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.BoundaryTopology
import Canon.Lemmas.ComparisonTheorems.Anosov.FreeWordLength
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria

/-!
# The boundary of a free group

The geodesic rays from `1` in a free group spell the infinite reduced words in the free generators.
So these words are the points of the boundary of a free group of finite rank, and two points are
near each other when the words have a long piece in common at their beginning.
-/

namespace ComparisonTheorems.Anosov.FreeBoundary

open FockGoncharov

variable (α : Type*)

/-- The **infinite reduced words**: the sequences of generators and inverses of generators in which
none is followed by its inverse. -/
def words : Set (ℕ → α × Bool) :=
  {w | ∀ i, (w i).1 = (w (i + 1)).1 → (w i).2 = (w (i + 1)).2}

/-- The free generators. -/
abbrev gen : Set (FreeGroup α) := Set.range FreeGroup.of

variable {α}

/-- The piece of length `n` of a sequence of letters that begins at the index `i`. -/
def piece (w : ℕ → α × Bool) (i n : ℕ) : List (α × Bool) :=
  (List.range n).map fun k => w (i + k)

/-- A piece of length `m + n` is one of length `m` followed by one of length `n`. -/
theorem piece_add (w : ℕ → α × Bool) (i m n : ℕ) :
    piece w i (m + n) = piece w i m ++ piece w (i + m) n := by
  simp [piece, List.range_add, add_assoc]

/-- The pieces of an infinite reduced word are reduced words. -/
theorem isReduced_piece {w : ℕ → α × Bool} (hw : w ∈ words α) (i n : ℕ) :
    FreeGroup.IsReduced (piece w i n) := by
  rw [FreeGroup.IsReduced, piece, List.isChain_map, List.isChain_range]
  exact fun m _ => hw (i + m)

/-- The element that a piece of length `n` of an infinite reduced word spells has the norm `n`. -/
theorem norm_piece [DecidableEq α] {w : ℕ → α × Bool} (hw : w ∈ words α) (i n : ℕ) :
    (FreeGroup.mk (piece w i n)).norm = n := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, (isReduced_piece hw i n).reduce_eq]
  simp [piece]

/-- The geodesic ray from `1` that spells an infinite reduced word. -/
def ray (w : words α) : GeodesicRay (gen α) :=
  ⟨fun i => FreeGroup.mk (piece w.1 0 i), fun i j hij => by
    classical
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    beta_reduce
    rw [piece_add, ← FreeGroup.mul_mk, inv_mul_cancel_left, wordLength_freeGroup, norm_piece w.2]
    omega⟩

/-- The rays of two words that part at the index `k` move away from each other from there on. -/
theorem norm_inv_mul [DecidableEq α] {w w' : ℕ → α × Bool} (hw : w ∈ words α) (hw' : w' ∈ words α)
    {k : ℕ} (hk : w k ≠ w' k) (n : ℕ) :
    ((FreeGroup.mk (piece w k n))⁻¹ * FreeGroup.mk (piece w' k n)).norm = 2 * n := by
  have h : FreeGroup.IsReduced (FreeGroup.invRev (piece w k n) ++ piece w' k n) := by
    refine List.isChain_append.2 ⟨?_, isReduced_piece hw' k n, fun x hx y hy h => ?_⟩
    · exact FreeGroup.isReduced_iff_reduce_eq.2
        (by rw [FreeGroup.reduce_invRev, (isReduced_piece hw k n).reduce_eq])
    · cases n with
      | zero => simp [piece] at hy
      | succ n =>
        obtain rfl : ((w k).1, !(w k).2) = x := by
          simpa [FreeGroup.invRev, piece, List.range_succ_eq_map] using hx
        obtain rfl : w' k = y := by simpa [piece, List.range_succ_eq_map] using hy
        exact Bool.not_eq.2 fun h' => hk (Prod.ext h h')
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.norm, FreeGroup.toWord_mk, h.reduce_eq]
  simp [piece, two_mul]

/-- Each geodesic ray from `1` spells an infinite reduced word. -/
theorem exists_eq_ray (r : GeodesicRay (gen α)) (hr : r.1 0 = 1) : ∃ w, r = ray w := by
  classical
  have h1 : ∀ i, ∃ a, (r.1 i)⁻¹ * r.1 (i + 1) = FreeGroup.mk [a] := fun i => by
    have h := r.2 i (i + 1) (by omega)
    rw [wordLength_freeGroup, Nat.add_sub_cancel_left] at h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h
    exact ⟨a, by rw [← ha, FreeGroup.mk_toWord]⟩
  choose w hw using h1
  refine ⟨⟨w, fun i h => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
  · have h2 := r.2 i (i + 2) (by omega)
    have h3 : (r.1 i)⁻¹ * r.1 (i + 2) = FreeGroup.mk [w i, w (i + 1)] := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← hw, ← hw]
      group
    rw [h3, wordLength_freeGroup, Nat.add_sub_cancel_left] at h2
    by_contra h4
    simp [FreeGroup.norm, FreeGroup.reduce.cons, h, Bool.eq_not.2 h4] at h2
  · show r.1 i = FreeGroup.mk (piece w 0 i)
    induction i with
    | zero => rw [hr]; rfl
    | succ i ih =>
      rw [piece_add, ← FreeGroup.mul_mk, ← ih, ← inv_mul_eq_iff_eq_mul, hw]
      simp [piece]

/-- A word is the product of its first letter and of the rest, in the boundary too. -/
theorem smul_endpoint_ray (w w' : words α) (h : ∀ i, w'.1 i = w.1 (i + 1)) :
    FreeGroup.mk [w.1 0] • (ray w').endpoint = (ray w).endpoint := by
  classical
  refine Quot.sound ⟨1, fun i => ?_⟩
  have h1 : FreeGroup.mk [w.1 0] * FreeGroup.mk (piece w'.1 0 i) =
      FreeGroup.mk (piece w.1 0 i) * FreeGroup.mk (piece w.1 (0 + i) 1) := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk, ← piece_add]
    simp [piece, List.range_succ_eq_map, h]
    rfl
  show wordLength _ ((FreeGroup.mk [w.1 0] * FreeGroup.mk (piece w'.1 0 i))⁻¹ *
    FreeGroup.mk (piece w.1 0 i)) ≤ 1
  rw [h1, mul_inv_rev, inv_mul_cancel_right, wordLength_freeGroup, FreeGroup.norm_inv_eq,
    norm_piece w.2]

variable [Finite α] [TopologicalSpace α] [DiscreteTopology α]

/-- **The boundary of a free group** of finite rank is the space of infinite reduced words. -/
theorem isHomeomorph_endpoint :
    IsHomeomorph fun w : words α => (ray w).endpoint := by
  classical
  have hG := Group.isWordHyperbolic_freeGroup α
  have hS : (gen α).Finite := Set.finite_range _
  have hgen : Subgroup.closure (gen α) = ⊤ := FreeGroup.closure_range_of α
  have := (metrizableSpace_groupBoundary hG hS hgen).2.1
  have : CompactSpace (words α) := by
    have h : words α = ⋂ i, (fun w : ℕ → α × Bool => (w i, w (i + 1))) ⁻¹'
        {p | p.1.1 = p.2.1 → p.1.2 = p.2.2} := by
      ext w
      simp [words]
    exact isCompact_iff_compactSpace.1 (h ▸ isClosed_iInter fun i => (isClosed_discrete _).preimage
      ((continuous_apply i).prodMk (continuous_apply (i + 1)))).isCompact
  refine isHomeomorph_iff_continuous_bijective.2 ⟨isQuotientMap_endpoint.continuous.comp ?_,
    fun w w' h => ?_, fun x => ?_⟩
  · let _ : TopologicalSpace (FreeGroup α) := ⊥
    have : DiscreteTopology (FreeGroup α) := ⟨rfl⟩
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    show Continuous fun w : words α => FreeGroup.mk (piece w.1 0 i)
    induction i with
    | zero => exact continuous_const (y := FreeGroup.mk [])
    | succ i ih =>
      have hm : Continuous fun p : FreeGroup α × (α × Bool) => p.1 * FreeGroup.mk [p.2] :=
        continuous_of_discreteTopology
      simp only [piece_add, ← FreeGroup.mul_mk]
      exact hm.comp (ih.prodMk ((continuous_apply (0 + i)).comp continuous_subtype_val))
  · by_contra hne
    have hk : ∃ k, w.1 k ≠ w'.1 k := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    obtain ⟨D, hD⟩ := (endpoint_eq_endpoint hgen _ _).1 h
    have h1 : piece w.1 0 (Nat.find hk) = piece w'.1 0 (Nat.find hk) :=
      List.map_congr_left fun i hi => by
        simpa using Nat.find_min hk (List.mem_range.1 hi)
    have h2 := norm_inv_mul w.2 w'.2 (Nat.find_spec hk) (D + 1)
    have h3 := hD (Nat.find hk + (D + 1))
    rw [← wordLength_inv_mul hgen] at h3
    change wordLength _ ((FreeGroup.mk (piece w.1 0 _))⁻¹ * FreeGroup.mk (piece w'.1 0 _)) ≤ D at h3
    rw [piece_add w.1, piece_add w'.1, ← h1, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left, zero_add, wordLength_freeGroup, h2] at h3
    omega
  · obtain ⟨r, h0, rfl⟩ := exists_ray_endpoint hG hS hgen x 1
    obtain ⟨w, rfl⟩ := exists_eq_ray r h0
    exact ⟨w, rfl⟩

end ComparisonTheorems.Anosov.FreeBoundary
