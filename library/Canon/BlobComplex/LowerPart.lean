/-
The part of a collared gluing below a level of the collar.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.ChainFactorization.Gluing.Cylinder
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# The lower part of a collared gluing

For a level `t` of the collar, `M ∪ (Y × [0, t])` is a compact manifold.  Its boundary consists
of the rest of `∂M`, the side `∂Y × [0, t]` and the end `Y × {t}`, so fields on these assemble
to a field on the boundary.

## Main definitions

* `BlobComplex.CollaredGluing.lower X h0 h1`: the manifold `M ∪ (Y × [0, t])`.
* `BlobComplex.CollaredGluing.lowerIncl X h0 h1`: its inclusion in the collared gluing.
-/

open Set Topology

noncomputable section

namespace BlobComplex.CollaredGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {t : ℝ}

/-- The part of the collar up to `t`. -/
abbrev collarUpTo (_h0 : 0 < t) (h1 : t < 1) (q : Y × Icc 0 t) : X.total :=
  X.collar (q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.trans h1.le⟩)

theorem isClosed_lowerSet : IsClosed (X.lowerSet t) :=
  (isCompact_range X.left.continuous).isClosed.union
    ((IsClosed.isCompact (isClosed_le (continuous_subtype_val.comp continuous_snd)
      continuous_const)).image X.collar.continuous).isClosed

/-- The points strictly below the level `t`. -/
theorem isOpen_below (h0 : 0 < t) (h1 : t < 1) :
    IsOpen (range X.left ∪ X.collar '' {q | (q.2 : ℝ) < t}) := by
  have : range X.left ∪ X.collar '' {q | (q.2 : ℝ) < t} =
      (range X.right ∪ X.collar '' {q | t ≤ (q.2 : ℝ)})ᶜ := by
    ext x
    constructor
    · rintro (⟨m, rfl⟩ | ⟨q, hq, rfl⟩) (⟨m', hm'⟩ | ⟨q', hq', he⟩)
      · exact X.left_ne_right m m' hm'.symm
      · have := ((X.left_eq_collar_iff m q').1 he.symm).2
        exact absurd (show t ≤ (q'.2 : ℝ) from hq') (by linarith)
      · have := ((X.right_eq_collar_iff m' q).1 hm').2
        exact absurd (show (q.2 : ℝ) < t from hq) (by linarith)
      · obtain rfl := X.collar_injective he
        exact absurd (show (q'.2 : ℝ) < t from hq) (not_lt.2 hq')
    · intro hx
      rcases X.mem_range_or x with h | ⟨q, rfl⟩ | h
      · exact Or.inl h
      · exact Or.inr ⟨q, show (q.2 : ℝ) < t from not_le.1 fun hq => hx (Or.inr ⟨q, hq, rfl⟩), rfl⟩
      · exact (hx (Or.inl h)).elim
  rw [this, isOpen_compl_iff]
  exact (isCompact_range X.right.continuous).isClosed.union
    ((IsClosed.isCompact (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).image X.collar.continuous).isClosed

theorem below_subset : range X.left ∪ X.collar '' {q | (q.2 : ℝ) < t} ⊆ X.lowerSet t :=
  union_subset_union le_rfl (image_mono fun _ h => le_of_lt (α := ℝ) h)

/-- The open part below `t`, inside the lower part. -/
theorem isOpenEmbedding_below (h0 : 0 < t) (h1 : t < 1) :
    IsOpenEmbedding (inclusion (X.below_subset (t := t))) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    exact (X.isOpen_below h0 h1).preimage continuous_subtype_val⟩

/-- The part of the collar in `(0, t]`, inside the lower part. -/
theorem isOpenEmbedding_band (h0 : 0 < t) (h1 : t < 1) :
    IsOpenEmbedding fun q : {q : Y.cylinder h0 | 0 < (q.2 : ℝ)} =>
      (⟨X.collarUpTo h0 h1 q.1, Or.inr ⟨_, q.1.2.2.2, rfl⟩⟩ : ↥(X.lowerSet t)) := by
  let f : Y.cylinder h0 → X.total := X.collarUpTo h0 h1
  have hf : IsClosedEmbedding f := Continuous.isClosedEmbedding
    (X.collar.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_snd) _))) fun a b he => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collar_injective he)
      exact Prod.ext h₁ (Subtype.ext (Subtype.ext_iff.1 h₂ :))
  refine ⟨(hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (X.lowerSet t) _, ?_⟩
  have key : ∀ x : ↥(X.lowerSet t), x ∈ range (fun q : {q : Y.cylinder h0 | 0 < (q.2 : ℝ)} =>
      (⟨X.collarUpTo h0 h1 q.1, Or.inr ⟨_, q.1.2.2.2, rfl⟩⟩ : ↥(X.lowerSet t))) ↔
        x.1 ∉ range X.left ∪ range X.right := by
    intro x
    constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩ (⟨m, hm⟩ | ⟨m, hm⟩)
      · have := ((X.left_eq_collar_iff m _).1 hm).2
        exact (ne_of_gt (show (0 : ℝ) < q.2 from hq)) this
      · have := ((X.right_eq_collar_iff m _).1 hm).2
        exact absurd this (ne_of_lt (q.2.2.2.trans_lt h1))
    · intro hx
      rcases x.2 with h | ⟨q, hq, hqx⟩
      · exact (hx (Or.inl h)).elim
      · have hq0 : 0 < (q.2 : ℝ) := by
          refine q.2.2.1.lt_of_ne fun h => hx (Or.inl ⟨(p.incl q.1).1, ?_⟩)
          rw [← hqx]
          exact (X.left_eq_collar_iff _ q).2 ⟨rfl, h.symm⟩
        exact ⟨⟨(q.1, ⟨q.2.1, q.2.2.1, hq⟩), hq0⟩, Subtype.ext hqx⟩
  rw [Set.ext key]
  exact ((isCompact_range X.left.continuous).isClosed.union
    (isCompact_range X.right.continuous).isClosed).isOpen_compl.preimage continuous_subtype_val

theorem isTopologicalManifold_lowerSet (h0 : 0 < t) (h1 : t < 1) :
    TopManifold.IsTopologicalManifold (k + 1) ↥(X.lowerSet t) := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart ?_
  rintro ⟨x, hm | ⟨q, hq, rfl⟩⟩
  · exact (X.total.isTopologicalManifold.of_isOpen (X.isOpen_below h0 h1)
      ).exists_halfSpace_chart_apply (X.isOpenEmbedding_below h0 h1) ⟨x, Or.inl hm⟩
  · rcases (q.2.2.1).eq_or_lt with h | h
    · exact (X.total.isTopologicalManifold.of_isOpen (X.isOpen_below h0 h1)
        ).exists_halfSpace_chart_apply (X.isOpenEmbedding_below h0 h1)
        ⟨X.collar q, Or.inl ⟨(p.incl q.1).1, (X.left_eq_collar_iff _ q).2 ⟨rfl, h.symm⟩⟩⟩
    · exact ((Y.cylinder h0).isTopologicalManifold.of_isOpen
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
        ).exists_halfSpace_chart_apply (X.isOpenEmbedding_band h0 h1)
        ⟨(q.1, ⟨q.2.1, q.2.2.1, hq⟩), h⟩

/-- The **manifold `M ∪ (Y × [0, t])`**: the part of a collared gluing up to the level `t` of
the collar.

See more: morrison-walker-blob-complex p.80
See more: morrison-walker-blob-complex p.98
Convention: a marked interval from `0` to `t`, both ends included, gives `M` with the collar up to `t`, a subspace of the collared gluing; it is shown to be a manifold. -/
def lower (h0 : 0 < t) (h1 : t < 1) : Manifold (k + 1) where
  carrier := ↥(X.lowerSet t)
  compactSpace := isCompact_iff_compactSpace.1 X.isClosed_lowerSet.isCompact
  isTopologicalManifold := X.isTopologicalManifold_lowerSet h0 h1

variable (h0 : 0 < t) (h1 : t < 1)

/-- The inclusion of `M` in the lower part. -/
def leftIncl : C(M, X.lower h0 h1) :=
  ⟨fun m => ⟨X.left m, Or.inl ⟨m, rfl⟩⟩, X.left.continuous.subtype_mk _⟩

/-- The inclusion of the lower part in the collared gluing. -/
def lowerIncl : C(X.lower h0 h1, X.total) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the collar up to `t` in the lower part. -/
def collarIncl : C(Y.cylinder h0, X.lower h0 h1) :=
  ⟨fun q => ⟨X.collarUpTo h0 h1 q, Or.inr ⟨_, q.2.2.2, rfl⟩⟩,
    (X.collar.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_snd) _))).subtype_mk _⟩

theorem leftIncl_eq_collarIncl_iff (m : M) (q : Y.cylinder h0) :
    X.leftIncl h0 h1 m = X.collarIncl h0 h1 q ↔ (p.incl q.1).1 = m ∧ (q.2 : ℝ) = 0 :=
  Subtype.ext_iff.trans (X.left_eq_collar_iff m _)

theorem collarIncl_injective : Function.Injective (X.collarIncl h0 h1) := fun a b he => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collar_injective (congrArg Subtype.val he))
  exact Prod.ext h₁ (Subtype.ext (Subtype.ext_iff.1 h₂ :))

theorem mem_boundarySet_total_left (m : M) :
    X.left m ∈ X.total.boundarySet ↔ ∃ a, (p.restIncl a).1 = m := by
  rw [X.boundarySet_eq]
  constructor
  · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨q, hq, he⟩)
    · exact ⟨a, X.left_injective ha⟩
    · exact (X.left_ne_right m _ ha.symm).elim
    · obtain ⟨rfl, -⟩ := (X.left_eq_collar_iff m q).1 he.symm
      obtain ⟨a, ha⟩ := (p.incl_mem_range_restIncl_iff q.1).2 hq
      exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, rfl⟩
    exact Or.inl (Or.inl ⟨a, rfl⟩)

/-- The boundary of the lower part: the rest, the side and the end at `t`. -/
theorem mem_boundarySet_lower (x : X.lower h0 h1) :
    x ∈ (X.lower h0 h1).boundarySet ↔ (∃ a, X.leftIncl h0 h1 (p.restIncl a).1 = x) ∨
      ∃ q, (q.1 ∈ Y.rim ∨ (q.2 : ℝ) = t) ∧ X.collarIncl h0 h1 q = x := by
  by_cases hx : x.1 ∈ range X.left ∪ X.collar '' {q | (q.2 : ℝ) < t}
  · have hiff : x ∈ (X.lower h0 h1).boundarySet ↔ x.1 ∈ X.total.boundarySet :=
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding (X.isOpenEmbedding_below h0 h1)
        ⟨x.1, hx⟩).trans
        (TopManifold.mem_boundary_iff_of_isOpenEmbedding
          (X.isOpen_below h0 h1).isOpenEmbedding_subtypeVal ⟨x.1, hx⟩).symm
    rw [hiff]
    constructor
    · intro hb
      rcases hx with ⟨m, hm⟩ | ⟨q, hq, hqx⟩
      · rw [← hm, X.mem_boundarySet_total_left] at hb
        obtain ⟨a, rfl⟩ := hb
        exact Or.inl ⟨a, Subtype.ext hm⟩
      · rw [X.boundarySet_eq] at hb
        rcases hb with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨q', hq', he⟩
        · exact Or.inl ⟨a, Subtype.ext ha⟩
        · have := ((X.right_eq_collar_iff _ q).1 (ha.trans hqx.symm)).2
          exact absurd (show (q.2 : ℝ) < t from hq) (by linarith)
        · obtain rfl := X.collar_injective (he.trans hqx.symm)
          exact Or.inr ⟨(q'.1, ⟨q'.2.1, q'.2.2.1, le_of_lt hq⟩), Or.inl hq', Subtype.ext hqx⟩
    · rintro (⟨a, rfl⟩ | ⟨q, hq | hq, rfl⟩)
      · exact (X.mem_boundarySet_total_left _).2 ⟨a, rfl⟩
      · rw [X.boundarySet_eq]
        exact Or.inr ⟨_, hq, rfl⟩
      · rcases hx with ⟨m, hm⟩ | ⟨q', hq', hqx⟩
        · have : (q.2 : ℝ) = 0 := ((X.left_eq_collar_iff m _).1 hm).2
          linarith
        · have := congrArg (fun z : Y.cylinder (zero_lt_one' ℝ) => (z.2 : ℝ))
            (X.collar_injective hqx)
          simp only at this
          exact absurd (show (q'.2 : ℝ) < t from hq') (by linarith)
  · obtain ⟨q, hq, hqx⟩ : ∃ q : Y.cylinder h0, (q.2 : ℝ) = t ∧ X.collarIncl h0 h1 q = x := by
      rcases x.2 with h | ⟨q, hq, hqx⟩
      · exact (hx (Or.inl h)).elim
      · exact ⟨(q.1, ⟨q.2.1, q.2.2.1, hq⟩),
          (show (q.2 : ℝ) ≤ t from hq).eq_or_lt.resolve_right
            fun h => hx (Or.inr ⟨q, h, hqx⟩), Subtype.ext hqx⟩
    refine iff_of_true ?_ (Or.inr ⟨q, Or.inr hq, hqx⟩)
    have hq0 : 0 < (q.2 : ℝ) := by rw [hq]; exact h0
    rw [← hqx]
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (X.isOpenEmbedding_band h0 h1)
      ⟨q, hq0⟩).2 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
          ).isOpenEmbedding_subtypeVal ⟨q, hq0⟩).1 ?_)
    exact (Y.mem_boundarySet_cylinder h0 q).2 (Or.inr (Or.inr hq))

end BlobComplex.CollaredGluing

end
