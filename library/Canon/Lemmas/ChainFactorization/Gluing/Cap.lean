/-
The boundary of a cylinder without its bottom.
-/
import Canon.Lemmas.ChainFactorization.Gluing.Cylinder
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# The cap of a cylinder

The boundary of `Y × [s, t]` without the inside of the bottom `Y × {s}` is a manifold, the cap,
glued from the top and the side.  Its boundary is the rim of the bottom, along which it is glued
to the bottom.

## Main definitions

* `BlobComplex.Manifold.cap Y h`: the top and the side.
* `BlobComplex.Manifold.capParts Y h`: the gluing of the top and the side.
* `BlobComplex.Manifold.capGlue Y h`: the gluing of the bottom and the cap.
-/

open Set Topology

noncomputable section

namespace BlobComplex.Manifold

variable {k : ℕ} {s t : ℝ} (Y : Manifold (k + 1)) (h : s < t)

/-- The two ends of a cylinder are disjoint. -/
theorem cylinderParts_inl_injective :
    Function.Injective (fun p : Y.sum Y => Y.cylinderParts h (Sum.inl p)) := by
  rintro (y | y) (z | z) he <;> have he := congrArg Subtype.val he
  · exact congrArg Sum.inl (congrArg Prod.fst he)
  · exact (h.ne (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
  · exact (h.ne' (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
  · exact congrArg Sum.inr (congrArg Prod.fst he)

/-- The points of the cap. -/
def capSet : Set (Y.cylinder h).boundary := {q | q.1.1 ∈ Y.rim ∨ (q.1.2 : ℝ) = t}

theorem isClosed_capSet : IsClosed (Y.capSet h) :=
  ((Y.isClosed_rim.preimage continuous_fst).preimage
      (Y.cylinder h).boundaryIncl.continuous).union
    (isClosed_eq ((Y.cylinderHeight h).continuous.comp (Y.cylinder h).boundaryIncl.continuous)
      continuous_const)

theorem upper_subset_capSet :
    {q : (Y.cylinder h).boundary | s < (q.1.2 : ℝ)} ⊆ Y.capSet h := fun q hq => by
  rcases (Y.mem_boundarySet_cylinder h _).1 q.2 with hy | hs | ht
  exacts [Or.inl hy, (ne_of_gt (show s < (q.1.2 : ℝ) from hq) hs).elim, Or.inr ht]

theorem isOpen_upper : IsOpen {q : (Y.cylinder h).boundary | s < (q.1.2 : ℝ)} :=
  isOpen_lt continuous_const
    ((Y.cylinderHeight h).continuous.comp (Y.cylinder h).boundaryIncl.continuous)

theorem isOpenEmbedding_upper : IsOpenEmbedding (inclusion (Y.upper_subset_capSet h)) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    exact (Y.isOpen_upper h).preimage continuous_subtype_val⟩

theorem isOpen_band : IsOpen {p : Y.side h | (p.2 : ℝ) < t} :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

theorem isOpenEmbedding_band : IsOpenEmbedding fun p : {p : Y.side h | (p.2 : ℝ) < t} =>
    (⟨Y.sideIncl h p.1, Or.inl p.1.1.2⟩ : ↥(Y.capSet h)) := by
  have hf : IsClosedEmbedding (Y.sideIncl h) :=
    (Y.sideIncl h).continuous.isClosedEmbedding fun a b he =>
      Prod.ext (Subtype.ext (congrArg Prod.fst (congrArg Subtype.val he)))
        (Prod.ext_iff.1 (congrArg Subtype.val he)).2
  refine ⟨(hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (Y.capSet h) _, ?_⟩
  have key : ∀ x : ↥(Y.capSet h), x ∈ range (fun p : {p : Y.side h | (p.2 : ℝ) < t} =>
      (⟨Y.sideIncl h p.1, Or.inl p.1.1.2⟩ : ↥(Y.capSet h))) ↔ (x.1.1.2 : ℝ) < t := by
    refine fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, rfl⟩
      exact p.2
    · exact ⟨⟨(⟨x.1.1.1, x.2.resolve_right hx.ne⟩, x.1.1.2), hx⟩, rfl⟩
  rw [Set.ext key]
  exact isOpen_lt ((Y.cylinderHeight h).continuous.comp
    ((Y.cylinder h).boundaryIncl.continuous.comp continuous_subtype_val)) continuous_const

theorem isTopologicalManifold_capSet :
    TopManifold.IsTopologicalManifold (k + 1) ↥(Y.capSet h) := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : (x.1.1.2 : ℝ) < t
  · exact ((Y.side h).isTopologicalManifold.of_isOpen (Y.isOpen_band h)
      ).exists_halfSpace_chart_apply (Y.isOpenEmbedding_band h)
      ⟨(⟨x.1.1.1, x.2.resolve_right hx.ne⟩, x.1.1.2), hx⟩
  · exact ((Y.cylinder h).boundary.isTopologicalManifold.of_isOpen (Y.isOpen_upper h)
      ).exists_halfSpace_chart_apply (Y.isOpenEmbedding_upper h)
      ⟨x.1, h.trans_le (not_lt.1 hx)⟩

/-- The boundary of the cylinder without the inside of the bottom: the top and the side. -/
def cap : Manifold (k + 1) where
  carrier := ↥(Y.capSet h)
  compactSpace := isCompact_iff_compactSpace.1 (Y.isClosed_capSet h).isCompact
  isTopologicalManifold := Y.isTopologicalManifold_capSet h

/-- The boundary points of the cap are those at the bottom. -/
theorem mem_boundarySet_cap (x : Y.cap h) :
    x ∈ (Y.cap h).boundarySet ↔ (x.1.1.2 : ℝ) = s := by
  by_cases hx : (x.1.1.2 : ℝ) < t
  · let p : {p : Y.side h | (p.2 : ℝ) < t} := ⟨(⟨x.1.1.1, x.2.resolve_right hx.ne⟩, x.1.1.2), hx⟩
    refine ((TopManifold.mem_boundary_iff_of_isOpenEmbedding (Y.isOpenEmbedding_band h) p).trans
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (Y.isOpen_band h).isOpenEmbedding_subtypeVal p).symm).trans ?_
    refine (Y.boundary.mem_boundarySet_cylinder h p.1).trans ?_
    rw [rim_boundary]
    exact (or_iff_right (Set.notMem_empty _)).trans (or_iff_left hx.ne)
  · let p : {q : (Y.cylinder h).boundary | s < (q.1.2 : ℝ)} := ⟨x.1, h.trans_le (not_lt.1 hx)⟩
    refine ((TopManifold.mem_boundary_iff_of_isOpenEmbedding (Y.isOpenEmbedding_upper h) p).trans
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (Y.isOpen_upper h).isOpenEmbedding_subtypeVal p).symm).trans ?_
    exact iff_of_false (fun hp => Set.notMem_empty _ ((rim_boundary (Y.cylinder h)).subset hp))
      (ne_of_gt (h.trans_le (not_lt.1 hx)))

/-- The rim of the bottom in the boundary of the cap. -/
def capBottom : Y.boundary → (Y.cap h).boundary := fun b =>
  ⟨⟨Y.sideIncl h (b, ⟨s, left_mem_Icc.2 h.le⟩), Or.inl b.2⟩, (Y.mem_boundarySet_cap h _).2 rfl⟩

theorem continuous_capBottom : Continuous (Y.capBottom h) :=
  (((Y.sideIncl h).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
    _).subtype_mk _

theorem capBottom_bijective : Function.Bijective (Y.capBottom h) := by
  refine ⟨fun a b he => Subtype.ext ?_, fun z => ?_⟩
  · exact congrArg (fun q : (Y.cap h).boundary => q.1.1.1.1) he
  · have hs := (Y.mem_boundarySet_cap h z.1).1 z.2
    exact ⟨⟨z.1.1.1.1, z.1.2.resolve_right fun ht => h.ne (hs.symm.trans ht)⟩,
      Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext hs.symm))))⟩

/-- The rim of the bottom is the boundary of the cap. -/
def capBottomHomeo : Y.boundary ≃ₜ (Y.cap h).boundary :=
  homeoOfBijective (Y.capBottom h) (Y.continuous_capBottom h) (Y.capBottom_bijective h)

/-- The top and the side, mapped to the cap. -/
def capPartsMap : C(Y.sum (Y.side h), Y.cap h) :=
  ⟨Sum.elim (fun y => ⟨Y.endIncl h ⟨t, right_mem_Icc.2 h.le⟩ (Or.inr rfl) y, Or.inr rfl⟩)
      (fun p => ⟨Y.sideIncl h p, Or.inl p.1.2⟩),
    continuous_sumElim.2
      ⟨(ContinuousMap.continuous _).subtype_mk _, (Y.sideIncl h).continuous.subtype_mk _⟩⟩

/-- The gluing of the top and the side to the cap. -/
def capParts : Gluing (Y.sum (Y.side h)) (Y.cap h) where
  seam := Y.boundary
  fst := ⟨fun b => ⟨Sum.inl b.1, (inl_mem_boundarySet _).2 b.2⟩,
    Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _⟩
  snd := ⟨fun b => ⟨Sum.inr (Y.boundary.endsHomeo h (rim_boundary Y) (Sum.inr b)).1,
      (inr_mem_boundarySet (X := Y) (Y := Y.side h) _).2
        (Y.boundary.endsHomeo h (rim_boundary Y) (Sum.inr b)).2⟩,
    Continuous.subtype_mk (continuous_inr.comp (continuous_subtype_val.comp
      ((Y.boundary.endsHomeo h (rim_boundary Y)).continuous.comp continuous_inr))) _⟩
  fst_injective _ _ he := Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  snd_injective _ _ he := Sum.inr.inj ((Y.boundary.endsHomeo h (rim_boundary Y)).injective
    (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := Y.capPartsMap h
  proj_surjective := by
    rintro ⟨⟨⟨y, u⟩, hb⟩, hy | hu⟩
    · exact ⟨Sum.inr (⟨y, hy⟩, u), rfl⟩
    · exact ⟨Sum.inl y, Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext hu.symm)))⟩
  proj_eq_iff x y := by
    constructor
    · intro he
      have he := congrArg (fun q : Y.cap h => q.1.1) he
      rcases x with x | ⟨⟨x, hx⟩, u⟩ <;> rcases y with y | ⟨⟨y, hy⟩, v⟩ <;>
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      · exact Or.inl (congrArg Sum.inl h1)
      · exact Or.inr ⟨⟨y, hy⟩, Or.inl ⟨congrArg Sum.inl h1,
          congrArg Sum.inr (Prod.ext rfl h2.symm)⟩⟩
      · exact Or.inr ⟨⟨x, hx⟩, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl h2),
          congrArg Sum.inl h1.symm⟩⟩
      · exact Or.inl (congrArg Sum.inr (Prod.ext (Subtype.ext h1) h2))
    · rintro (rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> rfl

/-- The bottom and the cap, mapped to the boundary of the cylinder. -/
def capGlueMap : C(Y.sum (Y.cap h), (Y.cylinder h).boundary) :=
  ⟨Sum.elim (Y.endIncl h ⟨s, left_mem_Icc.2 h.le⟩ (Or.inl rfl)) Subtype.val,
    continuous_sumElim.2 ⟨ContinuousMap.continuous _, continuous_subtype_val⟩⟩

/-- The gluing of the bottom and the cap to the boundary of the cylinder. -/
def capGlue : Gluing (Y.sum (Y.cap h)) (Y.cylinder h).boundary where
  seam := Y.boundary
  fst := ⟨fun b => ⟨Sum.inl b.1, (inl_mem_boundarySet _).2 b.2⟩,
    Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _⟩
  snd := ⟨fun b => ⟨Sum.inr (Y.capBottom h b).1,
      (inr_mem_boundarySet (X := Y) (Y := Y.cap h) _).2 (Y.capBottom h b).2⟩,
    Continuous.subtype_mk
      (continuous_inr.comp (continuous_subtype_val.comp (Y.continuous_capBottom h))) _⟩
  fst_injective _ _ he := Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  snd_injective _ _ he :=
    (Y.capBottom_bijective h).1 (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := Y.capGlueMap h
  proj_surjective q := by
    rcases (Y.mem_boundarySet_cylinder h _).1 q.2 with hy | hs | ht
    · exact ⟨Sum.inr ⟨q, Or.inl hy⟩, rfl⟩
    · exact ⟨Sum.inl q.1.1, Subtype.ext (Prod.ext rfl (Subtype.ext hs.symm))⟩
    · exact ⟨Sum.inr ⟨q, Or.inr ht⟩, rfl⟩
  proj_eq_iff x y := by
    have hmix : ∀ (a : Y) (c : Y.cap h), Y.endIncl h ⟨s, left_mem_Icc.2 h.le⟩ (Or.inl rfl) a =
        c.1 → ∃ b : Y.boundary, a = b.1 ∧ c = (Y.capBottom h b).1 := fun a c he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val he)
      refine ⟨⟨a, ?_⟩, rfl, Subtype.ext he.symm⟩
      exact (show a = c.1.1.1 from h1) ▸
        c.2.resolve_right fun ht => h.ne ((congrArg Subtype.val h2).trans ht)
    constructor
    · intro he
      rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (congrArg (fun q : (Y.cylinder h).boundary => q.1.1) he))
      · obtain ⟨b, h1, h2⟩ := hmix x y he
        exact Or.inr ⟨b, Or.inl ⟨congrArg Sum.inl h1, congrArg Sum.inr h2⟩⟩
      · obtain ⟨b, h1, h2⟩ := hmix y x he.symm
        exact Or.inr ⟨b, Or.inr ⟨congrArg Sum.inr h2, congrArg Sum.inl h1⟩⟩
      · exact Or.inl (congrArg Sum.inr (Subtype.ext he))
    · rintro (rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> rfl

end BlobComplex.Manifold

end
