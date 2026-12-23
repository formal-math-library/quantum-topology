import Canon.Bordism.Higher.ColouredBoundary

/-!
# Including the structured bordisms at a prescribed height

The structured bordisms are included among the bordisms with coloured boundary by the shift of
`ℝ^∞` that puts the coordinate `1` in front (`HigherBord.PBordStrBdryGamma.inclusion`).  This
file records the same construction for every coordinate `a ≠ 0` put in front: the shifted
bordism misses the hyperplane, so it crosses it transversally, and its part over the closed
half-space is taken.

* For `a > 0` the shifted bordism lies inside the half-space, and the construction keeps all of
  it: this is a closed bordism as a bordism with empty coloured boundary.
* For `a < 0` the shifted bordism lies beyond the hyperplane, on the wrong side, and its part
  over the half-space is empty: every structured bordism is sent to the empty one.

The family is compatible with all structure maps, so each member is a map of `Γ`-objects, and
the member at `a = 1` is the inclusion.

## Main definitions

* `HigherBord.StableStrTuple.toBdryAt a ha`: a tuple of disjoint structured bordisms as a tuple
  of bordisms with coloured boundary, through the shift that puts `a` in front.
* `HigherBord.PBordStrBdryGamma.inclusionAt F E n d a ha`: the induced map of `Γ`-objects.

## Main results

* `HigherBord.StableStrTuple.toBdryAt_one`, `HigherBord.PBordStrBdryGamma.inclusionAt_one`: at
  `a = 1` these are `StableStrTuple.toBdry` and `PBordStrBdryGamma.inclusion`.
* `HigherBord.StableStrTuple.toBdryAt_of_pos`, `HigherBord.StableStrTuple.toBdryAt_of_neg`: the
  graphs of the image for `a > 0` and for `a < 0`.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

section Half

variable {d l : ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The points of a graph moved by the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front
do not lie on the hyperplane. -/
theorem GraphInf.disjoint_shift_wall_of_ne {a : ℝ} (ha : a ≠ 0) (G : Set (GraphInf F E d l)) :
    Disjoint (GraphInf.shift a '' G) (GraphInf.wall F E d l) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, -, rfl⟩ h0
  exact ha (h0 : a = 0)

/-- A graph moved by the shift of `ℝ^∞` that puts a coordinate `a ≥ 0` in front lies over the
closed half-space. -/
theorem GraphInf.shift_subset_halfSpace_of_nonneg {a : ℝ} (ha : 0 ≤ a)
    (G : Set (GraphInf F E d l)) :
    GraphInf.shift a '' G ⊆ GraphInf.halfSpace F E d l := by
  rintro _ ⟨_, -, rfl⟩
  exact (ha : (0 : ℝ) ≤ a)

/-- A graph moved by the shift of `ℝ^∞` that puts a coordinate `a < 0` in front has no point
over the closed half-space. -/
theorem GraphInf.shift_inter_halfSpace_of_neg {a : ℝ} (ha : a < 0)
    (G : Set (GraphInf F E d l)) :
    GraphInf.shift a '' G ∩ GraphInf.halfSpace F E d l = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨_, -, rfl⟩, h0⟩
  exact absurd (h0 : (0 : ℝ) ≤ a) (not_le.2 ha)

end Half

section Tuples

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

namespace StableStrTuple

/-- A tuple of disjoint structured bordisms as a tuple of disjoint bordisms with coloured
boundary, through the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front: the intervals are
kept, every graph is moved by the shift, which takes it off the hyperplane, and its part over
the closed half-space is taken.  For `a > 0` the moved bordism lies inside the half-space and
is kept whole; for `a < 0` it lies outside, and its part with coloured boundary is empty. -/
def toBdryAt (a : ℝ) (ha : a ≠ 0) (p : StableStrTuple F E n d m k l) :
    StableBdryTuple F E n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.shift a '' p.1.2 β ∩ GraphInf.halfSpace F E d l), p.shift a, rfl,
    fun β => GraphInf.isTransverse_of_disjoint_wall _
      (GraphInf.disjoint_shift_wall_of_ne ha (p.1.2 β)),
    fun _ => rfl⟩

/-- The shift that puts `1` in front gives the inclusion of the structured bordisms as the
bordisms with empty coloured boundary. -/
theorem toBdryAt_one (p : StableStrTuple F E n d m k l) :
    p.toBdryAt 1 one_ne_zero = p.toBdry := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  exact Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace (p.1.2 β))

/-- For `a > 0` the shift that puts `a` in front moves a structured bordism inside the
half-space: every graph of the image is the whole shifted graph. -/
theorem toBdryAt_of_pos {a : ℝ} (ha : 0 < a) (p : StableStrTuple F E n d m k l) (β : Fin m) :
    (p.toBdryAt a ha.ne').1.2 β = GraphInf.shift a '' p.1.2 β :=
  Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace_of_nonneg ha.le (p.1.2 β))

/-- For `a < 0` the shift that puts `a` in front moves a structured bordism outside the
half-space, on the wrong side of the hyperplane: every graph of the image is empty. -/
theorem toBdryAt_of_neg {a : ℝ} (ha : a < 0) (p : StableStrTuple F E n d m k l) (β : Fin m) :
    (p.toBdryAt a ha.ne).1.2 β = ∅ :=
  GraphInf.shift_inter_halfSpace_of_neg ha (p.1.2 β)

/-- The intervals of a tuple are not changed by the shift that puts `a` in front. -/
theorem toBdryAt_fst (a : ℝ) (ha : a ≠ 0) (p : StableStrTuple F E n d m k l) :
    (p.toBdryAt a ha).1.1 = p.1.1 :=
  rfl

/-- The shift that puts `a` in front, followed by the part over the half-space, commutes with
the spatial structure maps. -/
theorem toBdryAt_spatial (a : ℝ) (ha : a ≠ 0) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n d m k l) :
    (p.spatial f).toBdryAt a ha = (p.toBdryAt a ha).spatial f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  show GraphInf.shift a '' (GraphInf.map f ⁻¹' p.1.2 β) ∩ GraphInf.halfSpace F E d l' =
    GraphInf.map f ⁻¹' (GraphInf.shift a '' p.1.2 β) ∩ GraphInf.halfSpace F E d l'
  rw [GraphInf.preimage_map_shift a f (p.1.2 β)]

/-- The shift that puts `a` in front, followed by the part over the half-space, commutes with
the simplicial structure maps. -/
theorem toBdryAt_reindex (a : ℝ) (ha : a ≠ 0) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) :
    (p.reindex g).toBdryAt a ha = (p.toBdryAt a ha).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext z
  constructor
  · rintro ⟨⟨w, ⟨hw, hbox⟩, rfl⟩, hz⟩
    exact ⟨⟨⟨w, hw, rfl⟩, hz⟩, hbox⟩
  · rintro ⟨⟨⟨w, hw, rfl⟩, hz⟩, hbox⟩
    exact ⟨⟨w, ⟨hw, hbox⟩, rfl⟩, hz⟩

/-- The shift that puts `a` in front, followed by the part over the half-space, commutes with
the action of pointed maps. -/
theorem toBdryAt_gamma (a : ℝ) (ha : a ≠ 0) (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple F E n d m k l) :
    (p.gamma f).toBdryAt a ha = (p.toBdryAt a ha).gamma f := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  show GraphInf.shift a '' (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β) ∩
      GraphInf.halfSpace F E d l =
    ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ),
      GraphInf.shift a '' p.1.2 β ∩ GraphInf.halfSpace F E d l
  rw [Set.image_iUnion₂, Set.iUnion₂_inter]

end StableStrTuple

variable (F E) in
/-- The map of `Γ`-objects from the bordisms with an `(X, E)`-structure to the bordisms with
coloured boundary given by the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front: it keeps
the intervals of a tuple of structured bordisms, moves every entry off the hyperplane and takes
its part over the closed half-space.  For `a > 0` the entries are moved inside the half-space,
and this is an inclusion of the structured bordisms as the bordisms with empty coloured
boundary; for `a < 0` they are moved outside, and every tuple is sent to the tuple of empty
bordisms. -/
def PBordStrBdryGamma.inclusionAt (n d : ℕ) (a : ℝ) (ha : a ≠ 0) :
    PBordStrGamma F E n d ⟶ PBordStrBdryGamma F E n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableStrTuple.toBdryAt a ha)
          naturality := fun L L' f => by
            ext p : 3
            exact StableStrTuple.toBdryAt_spatial a ha f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.toBdryAt_reindex a ha (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.toBdryAt_gamma a ha f.hom.toFun p

/-- The member at `a = 1` of the family of shifts is the inclusion of the structured bordisms
among the bordisms with coloured boundary. -/
theorem PBordStrBdryGamma.inclusionAt_one (n d : ℕ) :
    PBordStrBdryGamma.inclusionAt F E n d 1 one_ne_zero = PBordStrBdryGamma.inclusion F E n d := by
  ext m K L p : 8
  exact StableStrTuple.toBdryAt_one p

end Tuples

end HigherBord
