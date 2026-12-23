/-
The height on a collared gluing.
-/
import Canon.BlobComplex.LowerPart

/-!
# Height on a collared gluing

The height of a point of a collared gluing is its level in the collar, `0` on `M` and `1` on
`M'`.  It is continuous, and the part below a level consists of the points not above it.

## Main definitions

* `FieldTheoryResults.BlobGluing.collarHeight X`: the height.
* `FieldTheoryResults.BlobGluing.lowerHeight X h0 h1`: the height on a lower part.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p')

/-- The three pieces, mapped onto the collared gluing. -/
def collarCover : C((M ⊕ Y.cylinder (zero_lt_one' ℝ)) ⊕ M', X.total) :=
  ⟨Sum.elim (Sum.elim X.left X.collar) X.right, continuous_sumElim.2
    ⟨continuous_sumElim.2 ⟨X.left.continuous, X.collar.continuous⟩, X.right.continuous⟩⟩

theorem collarCover_surjective : Function.Surjective (collarCover X) := fun x => by
  rcases X.mem_range_or x with ⟨m, rfl⟩ | ⟨q, rfl⟩ | ⟨m, rfl⟩
  exacts [⟨Sum.inl (Sum.inl m), rfl⟩, ⟨Sum.inl (Sum.inr q), rfl⟩, ⟨Sum.inr m, rfl⟩]

/-- The levels of the three pieces. -/
def collarLevels (M M' : Manifold (k + 1)) (Y : Manifold k) :
    C((M ⊕ Y.cylinder (zero_lt_one' ℝ)) ⊕ M', ℝ) :=
  ⟨Sum.elim (Sum.elim (fun _ => 0) fun q => (q.2 : ℝ)) fun _ => 1, continuous_sumElim.2
    ⟨continuous_sumElim.2 ⟨continuous_const, continuous_subtype_val.comp continuous_snd⟩,
      continuous_const⟩⟩

theorem collarLevels_factors :
    Function.FactorsThrough (collarLevels M M' Y) (collarCover X) := by
  rintro ((m | q) | m) ((m' | q') | m') e
  · rfl
  · exact ((X.left_eq_collar_iff m q').1 e).2.symm
  · exact (X.left_ne_right _ _ e).elim
  · exact ((X.left_eq_collar_iff m' q).1 e.symm).2
  · exact congrArg (fun z : Y.cylinder (zero_lt_one' ℝ) => (z.2 : ℝ)) (X.collar_injective e)
  · exact ((X.right_eq_collar_iff m' q).1 e.symm).2
  · exact (X.left_ne_right _ _ e.symm).elim
  · exact ((X.right_eq_collar_iff m q').1 e).2.symm
  · rfl

theorem isQuotientMap_collarCover : IsQuotientMap (collarCover X) :=
  (collarCover X).continuous.isClosedMap.isQuotientMap (collarCover X).continuous
    (collarCover_surjective X)

/-- The height of a point of a collared gluing. -/
def collarHeight : C(X.total, ℝ) :=
  (isQuotientMap_collarCover X).lift (f := collarCover X) (collarLevels M M' Y)
    (collarLevels_factors X)

theorem collarHeight_cover (u : (M ⊕ Y.cylinder (zero_lt_one' ℝ)) ⊕ M') :
    collarHeight X (collarCover X u) = collarLevels M M' Y u :=
  ContinuousMap.congr_fun ((isQuotientMap_collarCover X).lift_comp (f := collarCover X)
    (g := collarLevels M M' Y) (h := collarLevels_factors X)) u

@[simp] theorem collarHeight_left (m : M) : collarHeight X (X.left m) = 0 :=
  collarHeight_cover X (Sum.inl (Sum.inl m))

@[simp] theorem collarHeight_collar (q : Y.cylinder (zero_lt_one' ℝ)) :
    collarHeight X (X.collar q) = q.2 :=
  collarHeight_cover X (Sum.inl (Sum.inr q))

@[simp] theorem collarHeight_right (m : M') : collarHeight X (X.right m) = 1 :=
  collarHeight_cover X (Sum.inr m)

/-- The part below a level consists of the points not above it. -/
theorem mem_lowerSet_iff {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (x : X.total) :
    x ∈ X.lowerSet t ↔ collarHeight X x ≤ t := by
  constructor
  · rintro (⟨m, rfl⟩ | ⟨q, hq, rfl⟩)
    · simpa using h0
    · simpa using hq
  · intro hx
    rcases X.mem_range_or x with h | ⟨q, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by simpa using hx, rfl⟩
    · simp only [collarHeight_right] at hx
      linarith

/-- The height on the part below a level. -/
def lowerHeight {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : C(X.lower h0 h1, ℝ) :=
  (collarHeight X).comp (X.lowerIncl h0 h1)

theorem lowerHeight_apply {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : X.lower h0 h1) :
    lowerHeight X h0 h1 x = collarHeight X x.1 :=
  rfl

theorem lowerHeight_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : X.lower h0 h1) :
    lowerHeight X h0 h1 x ≤ t :=
  (mem_lowerSet_iff X h0.le h1 x.1).1 x.2

end FieldTheoryResults.BlobGluing

end
