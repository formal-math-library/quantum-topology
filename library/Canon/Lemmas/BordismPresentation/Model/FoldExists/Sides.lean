/-
The source, the sides and the boundary of the space of a fold.
-/
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Carrier
import Canon.Lemmas.BordismPresentation.Model.FoldExists.EndCollars
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Orientation

/-!
# Source and sides of a fold

The collars of the edges `v = 0`, `w = 0` and `w = 1` of the square over the incoming end lie
outside the small U-turn, so they give collars of the source and of the two sides of the space of
a fold.  The rest of its boundary is the upper edge of the two squares and the two ends of the
middle piece.

## Main definitions

* `BordismPresentation.Fold.foldSourceCollar`, `BordismPresentation.Fold.foldInCollar`,
  `BordismPresentation.Fold.foldOutCollar`: the collars of the source and of the sides.

## Main results

* `BordismPresentation.Fold.boundary_foldSpace_eq`: with any set of boundary points containing
  the upper edges and the ends of the middle piece, they exhaust the boundary.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord isLocalDiffeomorph_subtype_val)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

theorem endSource_mem_foldInEnd (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    endSource M p ∈ foldInEnd M := by
  have h : ((endSource M p).1 : ℝ) < 1 / 8 := range_endSource_subset M (mem_range_self p)
  refine lt_of_lt_of_le (by norm_num) (le_of_not_gt fun h' => ?_ : 1 / 4 ≤ bendRadius _)
  have : 5 / 8 < ((endSource M p).1 : ℝ) := five_eighths_lt_of_bendRadius_lt h'
  linarith

theorem endLeft_mem_foldInEnd (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    endLeft M p ∈ foldInEnd M := by
  have h : (squarePos (endLeft M p)).2 < 1 / 8 := range_endLeft_subset M (mem_range_self p)
  refine lt_of_lt_of_le (by norm_num) (le_of_not_gt fun h' => ?_ : 1 / 4 ≤ bendRadius _)
  linarith [(quarter_lt_of_bendRadius_lt h').1]

theorem endRight_mem_foldInEnd (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    endRight M p ∈ foldInEnd M := by
  have h : 1 - 1 / 8 < (squarePos (endRight M p)).2 := range_endRight_subset M (mem_range_self p)
  refine lt_of_lt_of_le (by norm_num) (le_of_not_gt fun h' => ?_ : 1 / 4 ≤ bendRadius _)
  linarith [(quarter_lt_of_bendRadius_lt h').2]

variable [Nonempty (M.carrier ⊕ N.carrier)]

/-- The collar of the source of a fold. -/
def foldSourceCollar (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) : FoldSpace S :=
  foldIn S ⟨endSource M p, endSource_mem_foldInEnd p⟩

/-- The collar of the incoming side of a fold. -/
def foldInCollar (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) : FoldSpace S :=
  foldIn S ⟨endLeft M p, endLeft_mem_foldInEnd p⟩

/-- The collar of the outgoing side of a fold. -/
def foldOutCollar (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) : FoldSpace S :=
  foldIn S ⟨endRight M p, endRight_mem_foldInEnd p⟩

/-- A local diffeomorphism into the piece over the incoming end gives one into the fold. -/
theorem isLocalDiffeomorph_foldIn_comp
    {f : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
      Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier}
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f)
    (h : ∀ p, f p ∈ foldInEnd M) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun p => foldIn S ⟨f p, h p⟩ := fun p =>
  IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (FoldSpace S)
    (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (f := fun p => (⟨f p, h p⟩ : foldInEnd M))
      (isLocalDiffeomorph_subtype_val (foldInEnd M) ⟨f p, h p⟩) (hf p)
      (hf.contMDiff.continuous.subtype_mk h).continuousAt)
    (isLocalDiffeomorph_foldIn S _)

theorem isLocalDiffeomorph_foldSourceCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (foldSourceCollar S) :=
  isLocalDiffeomorph_foldIn_comp S (isLocalDiffeomorph_endSource M) _

theorem isLocalDiffeomorph_foldInCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (foldInCollar S) :=
  isLocalDiffeomorph_foldIn_comp S (isLocalDiffeomorph_endLeft M) _

theorem isLocalDiffeomorph_foldOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (foldOutCollar S) :=
  isLocalDiffeomorph_foldIn_comp S (isLocalDiffeomorph_endRight M) _

theorem injective_foldSourceCollar : Injective (foldSourceCollar S) := fun _ _ h =>
  injective_endSource M (congrArg Subtype.val ((isOpenEmbedding_foldIn S).injective h))

theorem injective_foldInCollar : Injective (foldInCollar S) := fun _ _ h =>
  injective_endLeft M (congrArg Subtype.val ((isOpenEmbedding_foldIn S).injective h))

theorem injective_foldOutCollar : Injective (foldOutCollar S) := fun _ _ h =>
  injective_endRight M (congrArg Subtype.val ((isOpenEmbedding_foldIn S).injective h))

/-- The collar of the source preserves orientation. -/
theorem preserves_foldSourceCollar :
    (BordismB.halfLine.prod (BordismB.cylinder M).orientation).Preserves (foldOrientation S)
      (foldSourceCollar S) := fun p => by
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
      (fun p => (⟨endSource M p, endSource_mem_foldInEnd p⟩ : foldInEnd M)) p :=
    (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (f := fun p => (⟨endSource M p, endSource_mem_foldInEnd p⟩ : foldInEnd M))
      (isLocalDiffeomorph_subtype_val (foldInEnd M) _) (isLocalDiffeomorph_endSource M p)
      ((isLocalDiffeomorph_endSource M).contMDiff.continuous.subtype_mk _).continuousAt
      ).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun p => (⟨endSource M p, endSource_mem_foldInEnd p⟩ : foldInEnd M)) (g := foldIn S)
    (preserves_foldIn S _)
    (Manifold.Orientation.PreservesAt.of_comp_left
      ((squareOrientation M).restrictOpens_preserves (foldInEnd M) _) (preserves_endSource M p)
      ((isLocalDiffeomorph_subtype_val (n := 1) (foldInEnd M) _).mdifferentiableAt one_ne_zero) hd)
    ((isLocalDiffeomorph_foldIn S _).mdifferentiableAt (by simp)) hd

theorem disjoint_range_foldInCollar_foldOutCollar :
    Disjoint (range (foldInCollar S)) (range (foldOutCollar S)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨p', h⟩
  exact disjoint_left.1 (disjoint_range_endLeft_endRight M) ⟨p, rfl⟩
    ⟨p', congrArg Subtype.val ((isOpenEmbedding_foldIn S).injective h)⟩

/-- The corner of the source and the incoming side. -/
theorem foldSourceCollar_inCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    foldSourceCollar S (s, (BordismB.cylinder M).inCollar (t, x)) =
      foldInCollar S (t, (BordismB.cylinder M).inCollar (s, x)) :=
  congrArg (foldIn S) (Subtype.ext (endSource_inCollar M x hs ht))

/-- The corner of the source and the outgoing side. -/
theorem foldSourceCollar_outCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    foldSourceCollar S (s, (BordismB.cylinder M).outCollar (t, x)) =
      foldOutCollar S (t, (BordismB.cylinder M).inCollar (s, x)) :=
  congrArg (foldIn S) (Subtype.ext (endSource_outCollar M x hs ht))

omit [Nonempty (M.carrier ⊕ N.carrier)] in
/-- The boundary of the product of the square and a closed manifold: the four edges. -/
theorem mem_boundary_square {Y : ClosedOrientedManifold m}
    {q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier} :
    q ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier) ↔
      ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨
        ((squarePos q).2 = 0 ∨ (squarePos q).2 = 1) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc,
    ← (cylinderDiffeomorph Y).isLocalDiffeomorph.preimage_boundary (by simp),
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨h | h, -⟩)
    · rcases h with h | h
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    · exact Or.inl (Or.inl (congrArg Subtype.val h))
    · exact Or.inl (Or.inr (congrArg Subtype.val h))
  · rintro ((h | h) | h | h)
    · exact Or.inr ⟨Or.inl (Subtype.ext h), trivial⟩
    · exact Or.inr ⟨Or.inr (Subtype.ext h), trivial⟩
    · exact Or.inl ⟨trivial, Or.inl (Subtype.ext h), trivial⟩
    · exact Or.inl ⟨trivial, Or.inr (Subtype.ext h), trivial⟩

/-- The source, the two sides and any set of boundary points which contains the upper edges of
the squares and the ends of the middle piece exhaust the boundary. -/
theorem boundary_foldSpace_eq {T : Set (FoldSpace S)}
    (hin : ∀ q : foldInEnd M, (q.1.1 : ℝ) = 1 → foldIn S q ∈ T)
    (hout : ∀ q : foldOutEnd N, (q.1.1 : ℝ) = 1 → foldOut S q ∈ T)
    (hmid : ∀ c : foldCore S, (c.1.1 : ℝ) = 0 ∨ (c.1.1 : ℝ) = 1 → foldMid S c ∈ T)
    (hT : T ⊆ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (FoldSpace S)) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (FoldSpace S) =
      (foldSourceCollar S '' {p | p.1.1 0 = 0} ∪ T) ∪
        (foldInCollar S '' {p | p.1.1 0 = 0} ∪ foldOutCollar S '' {p | p.1.1 0 = 0}) := by
  refine Subset.antisymm ?_ ?_
  · rw [boundary_foldSpace]
    rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨c, hc, rfl⟩)
    · rw [← (isLocalDiffeomorph_subtype_val (n := 1) (foldInEnd M)).preimage_boundary one_ne_zero,
        mem_preimage, mem_boundary_square] at hq
      rcases hq with (h | h) | h | h
      · obtain ⟨p, hp, e⟩ := (image_endSource_zero M).ge h
        exact Or.inl (Or.inl ⟨p, hp, congrArg (foldIn S) (Subtype.ext e)⟩)
      · exact Or.inl (Or.inr (hin q h))
      · obtain ⟨p, hp, e⟩ := (image_endLeft_zero M).ge h
        exact Or.inr (Or.inl ⟨p, hp, congrArg (foldIn S) (Subtype.ext e)⟩)
      · obtain ⟨p, hp, e⟩ := (image_endRight_zero M).ge h
        exact Or.inr (Or.inr ⟨p, hp, congrArg (foldIn S) (Subtype.ext e)⟩)
    · rw [← (isLocalDiffeomorph_subtype_val (n := 1) (foldOutEnd N)).preimage_boundary one_ne_zero,
        mem_preimage, mem_boundary_square] at hq
      rcases hq with (h | h) | h
      · have hv : 5 / 8 < (q.1.1 : ℝ) := five_eighths_lt_of_bendRadius_lt q.2
        linarith
      · exact Or.inl (Or.inr (hout q h))
      · obtain ⟨h₁, h₂⟩ := quarter_lt_of_bendRadius_lt (z := squarePos q.1) q.2
        rcases h with h | h <;> linarith
    · rw [← (isLocalDiffeomorph_subtype_val (n := 1) (foldCore S)).preimage_boundary one_ne_zero,
        mem_preimage, ModelWithCorners.boundary_prod, boundary_Icc, S.boundary_eq] at hc
      rcases hc with ⟨-, ⟨p, hp, e⟩ | ⟨p, hp, e⟩⟩ | ⟨h, -⟩
      · refine absurd (Or.inl ⟨p, ?_, e⟩) c.2
        show collarProfile (halfLineCoord p.1) ≤ 1 / 4
        rw [show halfLineCoord p.1 = 0 from hp, collarProfile_zero]
        norm_num
      · refine absurd (Or.inr ⟨p, ?_, e⟩) c.2
        show Real.arctan (halfLineCoord p.1) ≤ Real.pi / 16
        rw [show halfLineCoord p.1 = 0 from hp, Real.arctan_zero]
        linarith [Real.pi_pos]
      · refine Or.inl (Or.inr (hmid c ?_))
        rcases h with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
  · have key : ∀ (q : foldInEnd M), q.1 ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary
        (Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) →
        foldIn S q ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (FoldSpace S) := fun q hq => by
      rw [boundary_foldSpace]
      refine Or.inl (Or.inl ⟨q, ?_, rfl⟩)
      rw [← (isLocalDiffeomorph_subtype_val (n := 1) (foldInEnd M)).preimage_boundary one_ne_zero]
      exact hq
    rintro _ ((⟨p, hp, rfl⟩ | h) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact key _ (mem_boundary_square.2 (Or.inl (Or.inl
        ((image_endSource_zero M).le ⟨p, hp, rfl⟩))))
    · exact hT h
    · exact key _ (mem_boundary_square.2 (Or.inr (Or.inl
        ((image_endLeft_zero M).le ⟨p, hp, rfl⟩))))
    · exact key _ (mem_boundary_square.2 (Or.inr (Or.inr
        ((image_endRight_zero M).le ⟨p, hp, rfl⟩))))

end BordismPresentation.Fold
