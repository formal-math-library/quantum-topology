/-
A part of the boundary of a piece with a product band next to it.
-/
import Canon.BlobComplex.CylinderBoundary
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.ChainFactorization.Gluing.CollaredExistence
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Seams with a side

The boundary of a cylinder, or of the part of a collared gluing below a level, is made of an end
that is glued to another piece, a side over the rim of `Y`, and an outer part that meets the side
in its other end.  The outer part and the side form a manifold, so the end is a codimension zero
part of the boundary.

## Main definitions

* `FieldTheoryResults.BlobGluing.EndShape`: a boundary in these three parts.
* `FieldTheoryResults.BlobGluing.EndShape.rest`: the outer part with the side.
* `FieldTheoryResults.BlobGluing.EndShape.part`: the end as a part of the boundary.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

/-- The rim of an open piece is the rim of the manifold. -/
theorem mem_rim_iff_of_isOpenEmbedding : ∀ {k : ℕ} {A B : Manifold k} {O : Set A} (_ : IsOpen O)
    {f : O → B} (_ : IsOpenEmbedding f) (x : O), f x ∈ B.rim ↔ x.1 ∈ A.rim
  | 0, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, hO, _, hf, x =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x).trans
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal x).symm

/-- A space in which each point has an open piece of a manifold around it is a manifold. -/
theorem isTopologicalManifold_of_openPieces : ∀ {k : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X],
    (∀ x : X, ∃ (A : Manifold k) (O : Set A) (f : O → X),
      IsOpen O ∧ IsOpenEmbedding f ∧ x ∈ range f) → TopManifold.IsTopologicalManifold k X
  | 0, X, _, _, _, h => by
      have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun x => by
        obtain ⟨A, O, f, -, hf, y, rfl⟩ := h x
        have := A.isTopologicalManifold.discreteTopology
        rw [← image_singleton]
        exact hf.isOpenMap _ (isOpen_discrete _)
      exact TopManifold.isTopologicalManifold_zero_iff.2
        ⟨TopologicalSpace.separableSpace_iff_countable.1 inferInstance, this⟩
  | m + 1, X, _, _, _, h => TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => by
      obtain ⟨A, O, f, hO, hf, y, rfl⟩ := h x
      exact (A.isTopologicalManifold.of_isOpen hO).exists_halfSpace_chart_apply hf y

variable {n : ℕ}

/-- A boundary in three parts: an outer part `A`, an end `Y` and the side over the rim of `Y`.
The side meets `Y` at the height `near` and `A`, along `corner`, at the height `far`. -/
structure EndShape (P : Manifold (n + 1)) (Y A : Manifold n) {r s : ℝ} (h : r < s) where
  /-- The three parts. -/
  parts : C((A.sum Y).sum (Y.side h), P.boundary)
  /-- The height of the end. -/
  near : Icc r s
  /-- The height of the outer corner. -/
  far : Icc r s
  ends : ((near : ℝ) = s ∧ (far : ℝ) = r) ∨ ((near : ℝ) = r ∧ (far : ℝ) = s)
  /-- The rim of `Y` as the rim of `A`. -/
  corner : ↥Y.rim ≃ₜ ↥A.rim
  surjective : Function.Surjective parts
  inl_injective : Function.Injective fun q => parts (Sum.inl q)
  side_injective : Function.Injective fun q => parts (Sum.inr q)
  outer_eq_side_iff : ∀ a q,
    parts (Sum.inl (Sum.inl a)) = parts (Sum.inr q) ↔ q.2 = far ∧ a = (corner q.1).1
  end_eq_side_iff : ∀ y q,
    parts (Sum.inl (Sum.inr y)) = parts (Sum.inr q) ↔ q.2 = near ∧ y = q.1.1

namespace EndShape

variable {P : Manifold (n + 1)} {Y A : Manifold n} {r s : ℝ} {h : r < s}
  (σ : EndShape P Y A h)

/-- The near and the far height differ. -/
theorem near_ne_far : σ.near ≠ σ.far := fun e => by
  have e' := congrArg (fun x : Icc r s => (x : ℝ)) e
  rcases σ.ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.ne' (h₁.symm.trans (e'.trans h₂))
  · exact h.ne (h₁.symm.trans (e'.trans h₂))

/-- A height in the rim of the side is near or far. -/
theorem mem_rim_side_iff (q : Y.side h) :
    q ∈ (Y.side h).rim ↔ q.2 = σ.near ∨ q.2 = σ.far := by
  rw [Manifold.mem_rim_side]
  rcases σ.ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [Subtype.ext_iff, h₁, h₂]
  exact or_comm

/-- The end, in the boundary. -/
def seam : C(Y, P.boundary) :=
  σ.parts.comp ⟨fun y => Sum.inl (Sum.inr y), continuous_inl.comp continuous_inr⟩

/-- The outer part, in the boundary. -/
def outer : C(A, P.boundary) :=
  σ.parts.comp ⟨fun a => Sum.inl (Sum.inl a), continuous_inl.comp continuous_inl⟩

/-- The side, in the boundary. -/
def side : C(Y.side h, P.boundary) := σ.parts.comp ⟨Sum.inr, continuous_inr⟩

theorem seam_injective : Function.Injective σ.seam := fun _ _ e =>
  Sum.inr.inj (σ.inl_injective e)

theorem outer_injective : Function.Injective σ.outer := fun _ _ e =>
  Sum.inl.inj (σ.inl_injective e)

theorem outer_ne_seam (a : A) (y : Y) : σ.outer a ≠ σ.seam y := fun e =>
  Sum.inl_ne_inr (σ.inl_injective e)

theorem side_far (b : Y.rim) : σ.side (b, σ.far) = σ.outer (σ.corner b).1 :=
  ((σ.outer_eq_side_iff _ (b, σ.far)).2 ⟨rfl, rfl⟩).symm

theorem side_near (b : Y.rim) : σ.side (b, σ.near) = σ.seam b.1 :=
  ((σ.end_eq_side_iff _ (b, σ.near)).2 ⟨rfl, rfl⟩).symm

/-- The outer part with the side. -/
def restSet : Set P.boundary := range σ.outer ∪ range σ.side

theorem isClosed_restSet : IsClosed σ.restSet :=
  (isCompact_range σ.outer.continuous).isClosed.union
    (isCompact_range σ.side.continuous).isClosed

theorem compl_seam_subset : (range σ.seam)ᶜ ⊆ σ.restSet := fun x hx => by
  obtain ⟨(a | y) | q, rfl⟩ := σ.surjective x
  · exact Or.inl ⟨a, rfl⟩
  · exact absurd ⟨y, rfl⟩ hx
  · exact Or.inr ⟨q, rfl⟩

theorem isOpen_compl_seam : IsOpen (range σ.seam)ᶜ :=
  (isCompact_range σ.seam.continuous).isClosed.isOpen_compl

theorem isOpenEmbedding_compl_seam : IsOpenEmbedding (inclusion σ.compl_seam_subset) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    exact σ.isOpen_compl_seam.preimage continuous_subtype_val⟩

theorem isOpen_band : IsOpen {q : Y.side h | q.2 ≠ σ.far} :=
  (isClosed_eq continuous_snd continuous_const).isOpen_compl

/-- The side off the far end, in the outer part with the side. -/
def band (q : {q : Y.side h | q.2 ≠ σ.far}) : σ.restSet :=
  ⟨σ.side q.1, Or.inr ⟨q.1, rfl⟩⟩

theorem range_band : range σ.band = {x | x.1 ∈ (range σ.outer)ᶜ} := by
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨q, hq⟩, e⟩ ⟨a, ha⟩
    exact hq ((σ.outer_eq_side_iff a q).1 (ha.trans (congrArg Subtype.val e).symm)).1
  · rintro (hno : x ∉ range σ.outer)
    rcases hx with hx | ⟨q, rfl⟩
    · exact absurd hx hno
    · refine ⟨⟨q, fun hq => hno ⟨(σ.corner q.1).1, ?_⟩⟩, rfl⟩
      exact (σ.side_far q.1).symm.trans (congrArg σ.side (Prod.ext rfl hq.symm))

theorem isOpenEmbedding_band : IsOpenEmbedding σ.band := by
  refine ⟨(((σ.side.continuous.isClosedEmbedding σ.side_injective).isEmbedding.comp
    IsEmbedding.subtypeVal).codRestrict σ.restSet _), ?_⟩
  rw [σ.range_band]
  exact (isCompact_range σ.outer.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem isTopologicalManifold_restSet : TopManifold.IsTopologicalManifold n σ.restSet := by
  refine isTopologicalManifold_of_openPieces fun x => ?_
  by_cases hx : x.1 ∈ range σ.seam
  · refine ⟨Y.side h, _, σ.band, σ.isOpen_band, σ.isOpenEmbedding_band, σ.range_band ▸ ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨y, hy⟩ := hx
    exact σ.outer_ne_seam a y (ha.trans hy.symm)
  · exact ⟨P.boundary, _, inclusion σ.compl_seam_subset, σ.isOpen_compl_seam,
      σ.isOpenEmbedding_compl_seam, ⟨x.1, hx⟩, rfl⟩

/-- The outer part with the side, as a manifold. -/
def rest : Manifold n where
  carrier := σ.restSet
  compactSpace := isCompact_iff_compactSpace.1 σ.isClosed_restSet.isCompact
  isTopologicalManifold := σ.isTopologicalManifold_restSet

/-- The rim of the outer part with the side is the rim of the end. -/
theorem mem_rim_rest (x : σ.rest) : x ∈ σ.rest.rim ↔ x.1 ∈ range σ.seam := by
  by_cases hx : x.1 ∈ range σ.seam
  · refine iff_of_true ?_ hx
    have hb : x ∈ range σ.band := by
      rw [σ.range_band]
      rintro ⟨a, ha⟩
      obtain ⟨y, hy⟩ := hx
      exact σ.outer_ne_seam a y (ha.trans hy.symm)
    obtain ⟨q, rfl⟩ := hb
    refine (mem_rim_iff_of_isOpenEmbedding (B := σ.rest) σ.isOpen_band
      σ.isOpenEmbedding_band q).2 ((σ.mem_rim_side_iff q.1).2 (Or.inl ?_))
    obtain ⟨y, hy⟩ := hx
    exact ((σ.end_eq_side_iff y q.1).1 hy).1
  · refine iff_of_false (fun he => ?_) hx
    refine Set.notMem_empty _ ((Manifold.rim_boundary P).subset
      ((mem_rim_iff_of_isOpenEmbedding (B := σ.rest) σ.isOpen_compl_seam
        σ.isOpenEmbedding_compl_seam ⟨x.1, hx⟩).1 he))

/-- The end as a part of the boundary. -/
def part : BoundaryPart P Y where
  incl := σ.seam
  incl_injective := σ.seam_injective
  rest := σ.rest
  restIncl := ⟨Subtype.val, continuous_subtype_val⟩
  restIncl_injective := Subtype.val_injective
  mem_range_or x := (em (x ∈ range σ.seam)).imp id fun hx =>
    ⟨⟨x, σ.compl_seam_subset hx⟩, rfl⟩
  incl_mem_range_restIncl_iff y := by
    constructor
    · rintro ⟨⟨z, ⟨a, rfl⟩ | ⟨q, rfl⟩⟩, hz⟩
      · exact absurd hz (σ.outer_ne_seam a y)
      · obtain ⟨-, rfl⟩ := (σ.end_eq_side_iff y q).1 hz.symm
        exact q.1.2
    · exact fun hy => ⟨⟨_, Or.inr ⟨(⟨y, hy⟩, σ.near), rfl⟩⟩, σ.side_near ⟨y, hy⟩⟩
  restIncl_mem_range_incl_iff x := (σ.mem_rim_rest x).symm

/-- The outer part and the side, mapped to their union. -/
def capMap : C(A.sum (Y.side h), σ.rest) :=
  ⟨Sum.elim (fun a => ⟨σ.outer a, Or.inl ⟨a, rfl⟩⟩) fun q => ⟨σ.side q, Or.inr ⟨q, rfl⟩⟩,
    continuous_sumElim.2 ⟨σ.outer.continuous.subtype_mk _, σ.side.continuous.subtype_mk _⟩⟩

theorem capMap_surjective : Function.Surjective σ.capMap := by
  rintro ⟨x, ⟨a, rfl⟩ | ⟨q, rfl⟩⟩
  exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr q, rfl⟩]

/-- Two points go to one point of the union exactly if equal or at one point of the corner. -/
theorem capMap_eq_iff (u v : A.sum (Y.side h)) :
    σ.capMap u = σ.capMap v ↔ u = v ∨ ∃ b : Y.rim,
      (u = Sum.inl (σ.corner b).1 ∧ v = Sum.inr (b, σ.far)) ∨
        (u = Sum.inr (b, σ.far) ∧ v = Sum.inl (σ.corner b).1) := by
  constructor
  · intro e
    have e := congrArg Subtype.val e
    rcases u with a | q <;> rcases v with a' | q'
    · exact Or.inl (congrArg Sum.inl (σ.outer_injective e))
    · obtain ⟨hf, rfl⟩ := (σ.outer_eq_side_iff a q').1 e
      exact Or.inr ⟨q'.1, Or.inl ⟨rfl, congrArg Sum.inr (Prod.ext rfl hf)⟩⟩
    · obtain ⟨hf, rfl⟩ := (σ.outer_eq_side_iff a' q).1 e.symm
      exact Or.inr ⟨q.1, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl hf), rfl⟩⟩
    · exact Or.inl (congrArg Sum.inr (σ.side_injective e))
  · rintro (rfl | ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, Subtype.ext (σ.side_far b).symm, Subtype.ext (σ.side_far b)]

end EndShape

end FieldTheoryResults.BlobGluing

end
