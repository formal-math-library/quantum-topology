/-
Tests for the preimage map of a real function on a surface.
-/
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.IntervalOperad.Sanity
import Canon.FactorizationHomology.SurfaceExcision.Sanity
import Canon.FactorizationHomology.SurfacePreimage
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PlaneStrips
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Tests for preimages of intervals in a surface

* The preimage functor of families keeps the number of members, discards what a morphism
  discards and sends the inclusions to the inclusions of the preimages, which are strict.
* The first map of the preimage functor sends the one-member family of a disc-like open
  subset `U` to the surface `p ⁻¹' U`, an open subset of `M` whose points are the points `x`
  of `M` with `p x ∈ U`; on the plane with the projection to the second coordinate these are
  the strips `ℝ × (a, b)`, and for a constant function with the value `-1` the preimage of
  `[-1, 1)` is the whole surface.
* For the collar-gluing of the plane by its second coordinate, clamped to `[-1, 1]`, the first
  map sends `[-1, 1)` and `(-1, 1]` to the two pieces `y < 1` and `-1 < y`, which cover the
  plane, and `(-1, 1)` to the collar `-1 < y < 1`, in which they meet.  For every collar-gluing
  of the underlying space, the inclusion `[-1, a) ⊆ [-1, 1)`, an isotopy equivalence of disks,
  goes to an inclusion of homeomorphic surfaces.
* The cocone of the preimage functor starts at the diagram of the preimages and ends at `M`;
  its legs are the inclusions, and it is not constant: this is the part of the map to the
  surfaces over `M` that records the embeddings in `M`.
* On the half-plane, with the second coordinate clamped to `[-1, 1]`, the product of the boundary
  coordinate and the interval is a trivialisation over `(-1, 1)`: the first map is locally constant
  on `[-1, 1]`, and so inverts `[-1, 0) ⊆ [-1, 1)`.
* The first map is a map of ∞-operads.  For the projection of the plane to its second
  coordinate it sends the inclusion of an interval in a larger one to an invertible edge of
  the ∞-category of surfaces: on this bundle it inverts isotopy equivalences of intervals.
-/

namespace FactorizationHomology

namespace SurfacePreimageSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat
open scoped Manifold ContDiff

universe u

variable {s : Bool} (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
  (hp : ∀ x, p x ∈ J)

/-- The points of the preimage of a disc-like open subset `U` are the points of the surface
that `p` sends into `U`. -/
theorem mem_preimageOpens_iff (U : {U : Set ℝ // IntervalOp.IsDiscLike J U}) (x : M) :
    x ∈ M.preimageOpens p hp U ↔ p x ∈ U.1 :=
  Iff.rfl

/-- Disjoint disc-like open subsets have disjoint preimages. -/
theorem disjoint_preimageOpens {U U' : {U : Set ℝ // IntervalOp.IsDiscLike J U}}
    (h : Disjoint U.1 U'.1) :
    Disjoint (M.preimageOpens p hp U : Set M) (M.preimageOpens p hp U') :=
  h.preimage p

/-- The preimage of the empty set is the empty surface. -/
theorem isEmpty_preimageOpens_empty :
    IsEmpty (M.restrict (M.preimageOpens p hp ⟨∅, IntervalOp.isDiscLike_empty J⟩)) :=
  ⟨fun x => x.2⟩

/-- The preimage of a disc-like open subset that contains all the values of `p` is the whole
surface. -/
theorem preimageOpens_eq_top (U : {U : Set ℝ // IntervalOp.IsDiscLike J U})
    (h : Set.range p ⊆ U.1) : M.preimageOpens p hp U = ⊤ :=
  TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => h ⟨x, rfl⟩)

/-- Example: for the constant function `0` on the plane, the preimage of an interval is the
whole plane if the interval contains `0`, and it is empty otherwise. -/
theorem preimageOpens_const_plane (U : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}) :
    ((0 : ℝ) ∈ U.1 → (Surface.plane.{u} s).preimageOpens (ContinuousMap.const _ (0 : ℝ))
        (fun _ => Set.mem_univ _) U = ⊤) ∧
      ((0 : ℝ) ∉ U.1 → (Surface.plane.{u} s).preimageOpens (ContinuousMap.const _ (0 : ℝ))
        (fun _ => Set.mem_univ _) U = ⊥) :=
  ⟨fun h => TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun _ => h),
    fun h => TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun _ hx => h hx)⟩

/-! ### The preimage functor -/

/-- The preimage functor keeps the number of members of a family, and the member of index `i`
of the image is the open subset of the surface `M` whose points are sent by `p` into the
member of index `i`. -/
theorem preimage_functor_obj (X : IntervalOp.Fam.{u} J) :
    ∃ h : ((Mfld2Op.preimage.functor M p hp).obj X).1 = X.card, ∀ i : Fin X.card,
      ∃ U : TopologicalSpace.Opens M,
        ((Mfld2Op.preimage.functor M p hp).obj X).2 (Fin.cast h.symm i) = M.restrict U ∧
          ∀ x : M, x ∈ U ↔ p x ∈ X.mem i :=
  ⟨rfl, fun i => ⟨M.preimageOpens p hp (X.down.2 i), rfl, fun _ => Iff.rfl⟩⟩

/-- The preimage functor sends a morphism of families to a morphism with the same map of
index sets: a member that is discarded has its preimage discarded. -/
theorem preimage_functor_map_of_eq_none {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y)
    {i : Fin X.card} (h : f.down.1 i = none) :
    ((Mfld2Op.preimage.functor M p hp).map f).1 i = Sum.inl PUnit.unit :=
  M.preimageComponent_of_eq_none p hp f h

/-- The preimage functor sends a morphism of families to the inclusions of the preimages: a
member `U_i` that is included in `V_j` has its preimage sent to the preimage of `V_j` by a
strict morphism of surfaces whose underlying map is the inclusion of subsets of `M`. -/
theorem preimage_functor_map_of_eq_some {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y)
    {i : Fin X.card} {j : Fin Y.card} (h : f.down.1 i = some j) :
    ∃ (hij : M.preimageOpens p hp (X.down.2 i) ≤ M.preimageOpens p hp (Y.down.2 j))
      (g : M.restrict (M.preimageOpens p hp (X.down.2 i)) ⟶
        M.restrict (M.preimageOpens p hp (Y.down.2 j))),
      ((Mfld2Op.preimage.functor M p hp).map f).1 i = Sum.inr ⟨j, g⟩ ∧ Surface.Hom.IsStrict g ∧
        ∀ x : M.preimageOpens p hp (X.down.2 i),
          Surface.Hom.toContinuousMap g x = TopologicalSpace.Opens.inclusion hij x :=
  ⟨Surface.preimageOpens_mono (f.down.2.2 i j h), M.homOfLE _,
    M.preimageComponent_of_eq_some p hp f h, M.isStrict_homOfLE _,
    fun x => M.toContinuousMap_homOfLE _ x⟩

/-! ### The cocone of the inclusions -/

/-- The vertex of the cocone of the inclusions is the one-member family of the surface. -/
theorem preimage_cocone_pt :
    (Mfld2Op.preimage.cocone M p hp).pt = OperadicNerve.Fam.singleObj _ _ M :=
  rfl

/-- The leg of the cocone of the inclusions at a disc-like open subset `U` is a strict morphism
of surfaces from `p ⁻¹' U` to `M` whose underlying map is the inclusion of the subset. -/
theorem preimage_cocone_ι_app (U : IntervalOp.Disc.{u} J) :
    ∃ g : M.restrict (M.preimageOpens p hp U.down) ⟶ M,
      ((Mfld2Op.preimage.cocone M p hp).ι.app U).1 = (fun _ => Sum.inr ⟨(0 : Fin 1), g⟩) ∧
        Surface.Hom.IsStrict g ∧
        ∀ x : M.preimageOpens p hp U.down, Surface.Hom.toContinuousMap g x = (x : M) :=
  ⟨M.ofRestrict _, rfl, M.isStrict_ofRestrict _, fun x => M.toContinuousMap_ofRestrict _ x⟩

/-- The legs of the cocone of the inclusions are compatible with the inclusions of the
preimages: the inclusion of `p ⁻¹' U` in `p ⁻¹' U'` followed by the leg at `U'` is the leg at
`U`. -/
theorem preimage_cocone_w {U U' : IntervalOp.Disc.{u} J} (a : U ⟶ U') :
    (Mfld2Op.preimage.functor M p hp).map ((IntervalOp.Disc.single.{u} J).map a) ≫
        (Mfld2Op.preimage.cocone M p hp).ι.app U' = (Mfld2Op.preimage.cocone M p hp).ι.app U :=
  (Mfld2Op.preimage.cocone M p hp).w a

/-! ### The preimage functor in the ∞-category of surfaces -/

/-- The first map of the preimage functor sends the disc-like open subset `U` to the open
subset `p ⁻¹' U` of the surface. -/
theorem preimage_fst_app_pt {U : Set ℝ} (hU : IntervalOp.IsDiscLike J U) :
    (Mfld2Op.preimage M J p hp).1.1.app _ (IntervalOp.pt hU) =
      Mfld2Op.pt (M.restrict (M.preimageOpens p hp ⟨U, hU⟩)) :=
  congrArg ((Mfld2Op.ofNerve s).app _)
    (nerveMap_app_mk₀ (Mfld2Op.preimage.functor M p hp) (IntervalOp.Fam.single hU))

/-- A disc-like open subset that contains all the values of `p` has the whole surface, boundary
points included, as its preimage, and the first map of the preimage functor sends it there. -/
theorem preimage_fst_app_pt_of_range_subset (U : {U : Set ℝ // IntervalOp.IsDiscLike J U})
    (h : Set.range p ⊆ U.1) :
    M.preimageOpens p hp U = ⊤ ∧
      (Mfld2Op.preimage M J p hp).1.1.app _ (IntervalOp.pt U.2) = Mfld2Op.pt (M.restrict ⊤) :=
  ⟨preimageOpens_eq_top M p hp U h, (preimage_fst_app_pt M p hp U.2).trans
    (congrArg (fun S => Mfld2Op.pt (M.restrict S)) (preimageOpens_eq_top M p hp U h))⟩

/-- Over the vertex `0`, the cocone of the preimage functor is the diagram of the preimages of
the disc-like open subsets: the restriction of its first map to the one-member families. -/
theorem ι₀_preimage_snd :
    ι₀ ≫ (Mfld2Op.preimage M J p hp).2.1 =
      nerveMap (IntervalOp.Disc.single.{u} J) ≫ (Mfld2Op.preimage M J p hp).1.1 := by
  change ι₀ ≫ nerveCocone (Mfld2Op.preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s = _
  rw [ι₀_nerveCocone_assoc]
  rfl

/-- Over the vertex `1`, the cocone of the preimage functor is constant at the surface. -/
theorem ι₁_preimage_snd :
    ι₁ ≫ (Mfld2Op.preimage M J p hp).2.1 = SSet.const (Mfld2Op.pt M) := by
  change ι₁ ≫ nerveCocone (Mfld2Op.preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s = _
  rw [ι₁_nerveCocone_assoc]
  rfl

/-- Example: on the plane with the projection to its second coordinate, the first map of the
preimage functor sends the interval `(a, b)` to the strip `ℝ × (a, b)`: the open subset of the
plane whose points have their second coordinate in `(a, b)`. -/
theorem preimage_fst_plane_snd (s : Bool) {a b : ℝ} (hab : a < b) :
    ∃ S : TopologicalSpace.Opens (Surface.plane.{u} s),
      (Mfld2Op.preimage (Surface.plane.{u} s) univ
          (ContinuousMap.snd.comp (Surface.planeHomeo s : C(Surface.plane.{u} s, ℝ × ℝ)))
          (fun _ => mem_univ _)).1.1.app _
          (IntervalOp.pt (IntervalOperadSanity.isBasic_univ_Ioo hab).isDiscLike) =
        Mfld2Op.pt ((Surface.plane.{u} s).restrict S) ∧
      ∀ x, x ∈ S ↔ (Surface.planeHomeo s x).2 ∈ Ioo a b :=
  ⟨_, preimage_fst_app_pt _ _ _ _, fun _ => Iff.rfl⟩

/-- Example: for the constant function `-1` on the plane, with values in `[-1, 1]`, the first
map of the preimage functor sends the half-open interval `[-1, 1)` to the whole plane. -/
theorem preimage_fst_app_pt_Ico_const (s : Bool) :
    (Mfld2Op.preimage (Surface.plane.{u} s) (Icc (-1 : ℝ) 1) (ContinuousMap.const _ (-1))
        (fun _ => left_mem_Icc.2 (by norm_num))).1.1.app _
        (IntervalOp.pt (IntervalOp.isBasic_Icc_iff.2
          (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike) =
      Mfld2Op.pt ((Surface.plane.{u} s).restrict ⊤) := by
  refine (preimage_fst_app_pt _ _ _ _).trans ?_
  exact congrArg (fun S => Mfld2Op.pt ((Surface.plane.{u} s).restrict S))
    (preimageOpens_eq_top _ _ _ _ (by
      rintro _ ⟨x, rfl⟩
      exact left_mem_Ico.2 (by norm_num)))

/-- Example, a collar-gluing and its first piece.  The second coordinate of the plane, clamped
to `[-1, 1]`, is a collar-gluing of the plane, and the first map of its preimage functor sends
the half-open interval `[-1, 1)`, a disc-like open subset of `[-1, 1]`, to the piece `y < 1`
of the plane. -/
theorem preimage_fst_plane_clampSnd_Ico (s : Bool) :
    (Surface.plane.{u} s).IsCollarGluing ((clampSnd ℝ).comp (Surface.planeHomeo s)) ∧
      ∃ (h : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 1))
        (S : TopologicalSpace.Opens (Surface.plane.{u} s)),
        (Mfld2Op.preimage (Surface.plane.{u} s) (Icc (-1 : ℝ) 1)
            ((clampSnd ℝ).comp (Surface.planeHomeo s)) (fun _ => clamp_mem_Icc _)).1.1.app _
            (IntervalOp.pt h) = Mfld2Op.pt ((Surface.plane.{u} s).restrict S) ∧
        ∀ x, x ∈ S ↔ (Surface.planeHomeo s x).2 < 1 := by
  refine ⟨SurfaceExcisionSanity.isCollarGluing_clampSnd_comp _
    SurfaceExcisionSanity.isManifoldWithCorners_real (Surface.planeHomeo s),
    (IntervalOp.isBasic_Icc_iff.2 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike, _,
    preimage_fst_app_pt _ _ _ _, fun x => ?_⟩
  change max (-1 : ℝ) (min (Surface.planeHomeo s x).2 1) ∈ Ico (-1 : ℝ) 1 ↔ _
  rw [mem_Ico, max_lt_iff, min_lt_iff]
  exact ⟨fun h => h.2.2.resolve_right (lt_irrefl 1), fun h =>
    ⟨le_max_left _ _, by norm_num, Or.inl h⟩⟩

/-- Example, the second piece of a collar-gluing.  For the second coordinate of the plane,
clamped to `[-1, 1]`, the first map of the preimage functor sends the half-open interval
`(-1, 1]` to the piece `-1 < y` of the plane. -/
theorem preimage_fst_plane_clampSnd_Ioc (s : Bool) :
    ∃ (h : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ioc (-1 : ℝ) 1))
      (S : TopologicalSpace.Opens (Surface.plane.{u} s)),
      (Mfld2Op.preimage (Surface.plane.{u} s) (Icc (-1 : ℝ) 1)
          ((clampSnd ℝ).comp (Surface.planeHomeo s)) (fun _ => clamp_mem_Icc _)).1.1.app _
          (IntervalOp.pt h) = Mfld2Op.pt ((Surface.plane.{u} s).restrict S) ∧
      ∀ x, x ∈ S ↔ -1 < (Surface.planeHomeo s x).2 := by
  refine ⟨(IntervalOp.isBasic_Icc_iff.2
    (Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩))).isDiscLike, _,
    preimage_fst_app_pt _ _ _ _, fun x => ?_⟩
  change max (-1 : ℝ) (min (Surface.planeHomeo s x).2 1) ∈ Ioc (-1 : ℝ) 1 ↔ _
  rw [mem_Ioc, lt_max_iff, lt_min_iff]
  exact ⟨fun h => (h.1.resolve_left (lt_irrefl _)).1, fun h =>
    ⟨Or.inr ⟨h, by norm_num⟩, (clamp_mem_Icc _).2⟩⟩

/-- Example, the collar of a collar-gluing.  For the second coordinate of the plane, clamped
to `[-1, 1]`, the first map of the preimage functor sends the open interval `(-1, 1)` to the
collar, the strip `-1 < y < 1` in which the two pieces meet. -/
theorem preimage_fst_plane_clampSnd_Ioo (s : Bool) :
    ∃ (h : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1))
      (S : TopologicalSpace.Opens (Surface.plane.{u} s)),
      (Mfld2Op.preimage (Surface.plane.{u} s) (Icc (-1 : ℝ) 1)
          ((clampSnd ℝ).comp (Surface.planeHomeo s)) (fun _ => clamp_mem_Icc _)).1.1.app _
          (IntervalOp.pt h) = Mfld2Op.pt ((Surface.plane.{u} s).restrict S) ∧
      ∀ x, x ∈ S ↔ (Surface.planeHomeo s x).2 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨(IntervalOp.isBasic_Icc_iff.2
      (Or.inr (Or.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))).isDiscLike, _,
    preimage_fst_app_pt _ _ _ _, fun _ => clamp_mem_Ioo_iff _⟩

/-- An isotopy equivalence of disks goes to an inclusion of homeomorphic surfaces.  For a
collar-gluing `f` of the underlying space of the surface, a bundle over `(-1, 1)`, and
`-1 < a ≤ 1`, the first map of the preimage functor sends `[-1, a)` and `[-1, 1)` to the open
subsets `f ⁻¹' [-1, a) ⊆ f ⁻¹' [-1, 1)`, and these are homeomorphic: the collar is stretched. -/
theorem preimage_fst_homeomorph_of_isCollarGluing (f : C(M, ℝ)) (hf : IsCollarGluing 2 f)
    {a : ℝ} (ha : -1 < a) (ha1 : a ≤ 1) :
    ∃ (h : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) a))
      (h' : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 1))
      (S S' : TopologicalSpace.Opens M),
      (Mfld2Op.preimage M (Icc (-1 : ℝ) 1) f hf.2.1).1.1.app _ (IntervalOp.pt h) =
          Mfld2Op.pt (M.restrict S) ∧
        (Mfld2Op.preimage M (Icc (-1 : ℝ) 1) f hf.2.1).1.1.app _ (IntervalOp.pt h') =
          Mfld2Op.pt (M.restrict S') ∧
        S ≤ S' ∧ Nonempty (S ≃ₜ S') := by
  obtain ⟨e⟩ := hf.nonempty_homeomorph_preimage_Ico ha ha1
  exact ⟨(IntervalOp.isBasic_Icc_iff.2 (Or.inl ⟨a, ha, ha1, rfl⟩)).isDiscLike,
    (IntervalOp.isBasic_Icc_iff.2 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike, _, _,
    preimage_fst_app_pt _ _ _ _, preimage_fst_app_pt _ _ _ _,
    fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 ha1⟩, ⟨e.symm⟩⟩

/-- The first map of the preimage functor does not send the empty set to the surface, when the
surface has a point: its value is the empty surface. -/
theorem preimage_fst_app_pt_empty_ne [Nonempty M] :
    (Mfld2Op.preimage M J p hp).1.1.app _ (IntervalOp.pt (IntervalOp.isDiscLike_empty J)) ≠
      Mfld2Op.pt M := by
  intro h
  have h2 := congrArg OperadicNerve.family ((preimage_fst_app_pt M p hp _).symm.trans h)
  have h3 : M.restrict (M.preimageOpens p hp ⟨∅, IntervalOp.isDiscLike_empty J⟩) = M :=
    congrFun (eq_of_heq (Sigma.mk.inj h2).2) (0 : Fin 1)
  have h4 := congrArg (fun S : Surface.{u} s => Nonempty S) h3
  obtain ⟨y⟩ : Nonempty (M.restrict (M.preimageOpens p hp ⟨∅, IntervalOp.isDiscLike_empty J⟩)) :=
    h4 ▸ ‹Nonempty M›
  exact y.2

/-- The cocone of the preimage functor is not constant when the surface has a point: at the
empty set it starts at the empty surface and ends at the surface. -/
theorem ι₀_preimage_snd_ne_ι₁_preimage_snd [Nonempty M] :
    ι₀ ≫ (Mfld2Op.preimage M J p hp).2.1 ≠ ι₁ ≫ (Mfld2Op.preimage M J p hp).2.1 := by
  intro h
  rw [ι₀_preimage_snd, ι₁_preimage_snd] at h
  refine preimage_fst_app_pt_empty_ne M p hp ?_
  exact congrArg (fun f : nerve (IntervalOp.Disc.{u} J) ⟶ (Mfld2Op.{u} s).1 =>
    f.app (op ⦋0⦌) (nerveEquiv.symm
      (⟨⟨∅, IntervalOp.isDiscLike_empty J⟩⟩ : IntervalOp.Disc.{u} J))) h

/-! ### The map of coloured operads over the surface -/

/-- The first map of the preimage functor is a map of ∞-operads: it sends inert edges to inert
edges. -/
theorem preimage_fst_isOperadMap :
    IsOperadMap (IntervalOp J).2 (Mfld2Op.{u} s).2 (Mfld2Op.preimage M J p hp).1.1 := by
  have h := (Mfld2Op.preimage M J p hp).1.2.1
  refine ⟨h.1, fun e he => ⟨?_, h.2 e he.2⟩⟩
  have he' := congrArg (fun F : (IntervalOp.{u} J).1 ⟶ InfinityCat.NFin => F.app _ e) h.1
  exact (congrArg NFin.IsInertEdge he').mpr he.1

/-- The component of the cocone at a disc-like open subset `U` is the edge of the inclusion of
`p ⁻¹' U` in the surface, as a morphism of one-member families. -/
theorem preimage_snd_component (U : IntervalOp.Disc.{u} J) :
    ∃ g : M.restrict (M.preimageOpens p hp U.down) ⟶ M,
      (∀ x : M.preimageOpens p hp U.down, Surface.Hom.toContinuousMap g x = (x : M)) ∧
        SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm U)) (𝟙 Δ[1]) ≫
          (Mfld2Op.preimage M J p hp).2.1) = OperadicNerve.edge (Mfld2Op.singleHom g) := by
  refine ⟨M.ofRestrict _, fun x => M.toContinuousMap_ofRestrict _ x, ?_⟩
  refine (component_comp (nerveCocone (Mfld2Op.preimage.cocone M p hp)) _ _).trans ?_
  exact congrArg ((Mfld2Op.ofNerve s).app _) (component_nerveHomotopy _ U)

/-- Example, local constancy on a bundle.  For the projection of the plane to its second
coordinate and intervals `(a, b) ⊆ (c, d)`, whose inclusion is an isotopy equivalence of disks,
the inclusion of the strip `ℝ × (a, b)` in the strip `ℝ × (c, d)` is invertible in the
∞-category of surfaces, framed or oriented. -/
theorem isInvertibleEdge_preimage_plane_snd (s : Bool) {a b c d : ℝ} (hca : c ≤ a) (hab : a < b)
    (hbd : b ≤ d) :
    IsInvertibleEdge ((IntervalOp.inclEdge.{u}
        (IntervalOperadSanity.isBasic_univ_Ioo hab).isDiscLike
        (IntervalOperadSanity.isBasic_univ_Ioo ((hca.trans_lt hab).trans_le hbd)).isDiscLike
        (Ioo_subset_Ioo hca hbd)).map
      (Mfld2Op.preimage (Surface.plane.{u} s) univ
        (ContinuousMap.snd.comp (Surface.planeHomeo s : C(Surface.plane.{u} s, ℝ × ℝ)))
        (fun _ => mem_univ _)).1.1) := by
  obtain ⟨f, hf⟩ := Surface.exists_hom_plane_range_eq_strip.{u} s hab
  obtain ⟨g, hg⟩ :=
    Surface.exists_hom_plane_range_eq_strip.{u} s ((hca.trans_lt hab).trans_le hbd)
  let P := ContinuousMap.snd.comp (Surface.planeHomeo s : C(Surface.plane.{u} s, ℝ × ℝ))
  have hP : ∀ x, P x ∈ (univ : Set ℝ) := fun _ => mem_univ _
  have hle : (Surface.plane.{u} s).preimageOpens P hP
        ⟨_, (IntervalOperadSanity.isBasic_univ_Ioo hab).isDiscLike⟩ ≤
      (Surface.plane.{u} s).preimageOpens P hP ⟨_, (IntervalOperadSanity.isBasic_univ_Ioo
        ((hca.trans_lt hab).trans_le hbd)).isDiscLike⟩ :=
    fun x hx => Ioo_subset_Ioo hca hbd hx
  refine isInvertibleEdge_of_edge_eq ?_ (Mfld2Op.isInvertibleEdge_edge_singleHom
    (Surface.isIsotopyEquivalence_homOfLE_of_range_eq hle f g hf hg))
  refine (congrArg ((Mfld2Op.ofNerve s).app _) ?_).symm
  refine (CoherentNerve.mk₁_comp _ _).trans (congrArg ComposableArrows.mk₁ ?_)
  refine Subtype.ext (funext fun i => ?_)
  refine ((Surface.plane.{u} s).preimageComponent_of_eq_some P hP
    (IntervalOp.Fam.homMk
      (X := IntervalOp.Fam.single (IntervalOperadSanity.isBasic_univ_Ioo hab).isDiscLike)
      (Y := IntervalOp.Fam.single (IntervalOperadSanity.isBasic_univ_Ioo
        ((hca.trans_lt hab).trans_le hbd)).isDiscLike) some
      (IntervalOp.Fam.isAdmissible_some_single
        (IntervalOperadSanity.isBasic_univ_Ioo hab).isDiscLike
        (IntervalOperadSanity.isBasic_univ_Ioo ((hca.trans_lt hab).trans_le hbd)).isDiscLike
        (Ioo_subset_Ioo hca hbd))) (i := i) (j := i) rfl).trans ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The second coordinate of the half-plane, clamped to `[-1, 1]`. -/
noncomputable def clampHalfPlane (s : Bool) : C(Surface.disk.{0} s {0}, ℝ) :=
  ⟨fun x => max (-1) (min ((ModelDisk.down x : Orthant {0}).val 1) 1),
    continuous_const.max (((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (Orthant.continuous_val.comp ModelDisk.continuous_down)).min continuous_const)⟩

/-- The clamped coordinate takes its values in `[-1, 1]`. -/
theorem clampHalfPlane_mem (s : Bool) (x : Surface.disk.{0} s {0}) :
    clampHalfPlane s x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- Over `(-1, 1)` the clamped coordinate of the half-plane is the projection of the product of
the half-line and the interval, a manifold with boundary times an interval. -/
theorem exists_trivialisation_clampHalfPlane (s : Bool) :
    ∃ e : Diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) (Surface.disk.{0} s {0}).corners
        (EuclideanHalfSpace 1 ×
          (⟨interior (Icc (-1 : ℝ) 1), isOpen_interior⟩ : TopologicalSpace.Opens ℝ))
        (⟨clampHalfPlane s ⁻¹' interior (Icc (-1 : ℝ) 1),
          isOpen_interior.preimage (clampHalfPlane s).continuous⟩ :
          TopologicalSpace.Opens (Surface.disk.{0} s {0})) ∞,
      ∀ y, clampHalfPlane s (e y).1 = y.2.1 := by
  let v : Surface.disk.{0} s {0} → EuclideanSpace ℝ (Fin 2) := fun x =>
    (ModelDisk.down x : Orthant {0}).val
  have hv : ∀ x, clampHalfPlane s x ∈ interior (Icc (-1 : ℝ) 1) →
      clampHalfPlane s x = v x 1 := fun x hx => by
    rw [interior_Icc, mem_Ioo] at hx
    change -1 < max (-1) (min (v x 1) 1) ∧ max (-1) (min (v x 1) 1) < 1 at hx
    change max (-1) (min (v x 1) 1) = v x 1
    have h1 := hx.1
    have h2 := hx.2
    rw [lt_max_iff, lt_min_iff] at h1
    rw [max_lt_iff, min_lt_iff] at h2
    have h3 := (h1.resolve_left (lt_irrefl _)).1
    have h4 := h2.2.resolve_right (lt_irrefl _)
    rw [min_eq_left h4.le, max_eq_right h3.le]
  let f : EuclideanHalfSpace 1 × (⟨interior (Icc (-1 : ℝ) 1), isOpen_interior⟩ :
      TopologicalSpace.Opens ℝ) → Surface.disk.{0} s {0} := fun q =>
    ModelDisk.up ((orthantCorners {0}).symm (WithLp.toLp 2 ![q.1.val 0, q.2.1]))
  have hval : ∀ q, v (f q) = WithLp.toLp 2 ![q.1.val 0, q.2.1] := fun q => by
    refine (orthantCorners {0}).right_inv ?_
    rw [range_orthantCorners]
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact q.1.2
  have hf : ∀ q, clampHalfPlane s (f q) = q.2.1 := fun q => by
    have h2 : q.2.1 ∈ Ioo (-1 : ℝ) 1 := interior_Icc.subset q.2.2
    change max (-1) (min (v (f q) 1) 1) = _
    rw [hval]
    change max (-1) (min q.2.1 1) = _
    rw [min_eq_left h2.2.le, max_eq_right h2.1.le]
  have hmem : ∀ q, clampHalfPlane s (f q) ∈ interior (Icc (-1 : ℝ) 1) := fun q => by
    rw [hf]
    exact q.2.2
  let g : (⟨clampHalfPlane s ⁻¹' interior (Icc (-1 : ℝ) 1),
      isOpen_interior.preimage (clampHalfPlane s).continuous⟩ :
      TopologicalSpace.Opens (Surface.disk.{0} s {0})) → EuclideanHalfSpace 1 ×
        (⟨interior (Icc (-1 : ℝ) 1), isOpen_interior⟩ : TopologicalSpace.Opens ℝ) := fun x =>
    ((𝓡∂ 1).symm (WithLp.toLp 2 fun _ => v x.1 0), ⟨v x.1 1, by
      rw [← hv x.1 x.2]
      exact x.2⟩)
  have hg : ∀ x, ((g x).1).val = WithLp.toLp 2 fun _ => v x.1 0 := fun x => by
    refine (𝓡∂ 1).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (ModelDisk.down x.1 : Orthant {0}).2 0 (Finset.mem_singleton_self 0)
  have hvc : ContMDiff (Surface.disk.{0} s {0}).corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ v :=
    (orthantCorners {0}).contMDiff.comp (ModelDisk.contMDiff_down.{0} (orthantCorners {0}) ∞)
  refine ⟨{ toFun := fun q => ⟨f q, hmem q⟩
            invFun := g
            left_inv := fun q => ?_
            right_inv := fun x => Subtype.ext ?_
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }, hf⟩
  · refine Prod.ext (Subtype.ext ((hg _).trans ?_)) (Subtype.ext ?_)
    · ext i
      fin_cases i
      change v (f q) 0 = _
      rw [hval]
      rfl
    · change v (f q) 1 = _
      rw [hval]
      rfl
  · refine congrArg ModelDisk.up (Eq.trans ?_ ((orthantCorners {0}).left_inv (ModelDisk.down x.1)))
    refine congrArg _ ?_
    ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) (hg x)
    · rfl
  · refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    have hq : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ∞
        (fun q : EuclideanHalfSpace 1 × (⟨interior (Icc (-1 : ℝ) 1), isOpen_interior⟩ :
          TopologicalSpace.Opens ℝ) => (q.1.val, q.2.1)) :=
      ((𝓡∂ 1).contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_subtype_val.comp contMDiff_snd)
    have hl : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 1) × ℝ =>
        (WithLp.toLp 2 ![z.1 0, z.2] : EuclideanSpace ℝ (Fin 2)) := by
      refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i
      · change ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 1) × ℝ => z.1 0
        exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).comp contDiff_fst
      · exact contDiff_snd
    refine (ModelDisk.contMDiff_up.{0} (orthantCorners {0}) ∞).comp
      ((orthantCorners {0}).contMDiffOn_symm.comp_contMDiff (hl.contMDiff.comp hq) fun q => ?_)
    rw [range_orthantCorners]
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact q.1.2
  · refine ContMDiff.prodMk ?_ ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
    · have hl : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
          (WithLp.toLp 2 fun _ => z 0 : EuclideanSpace ℝ (Fin 1)) :=
        (contDiff_piLp 2).2 fun _ => contDiff_piLp_apply (p := 2)
      refine (𝓡∂ 1).contMDiffOn_symm.comp_contMDiff
        (hl.contMDiff.comp (hvc.comp contMDiff_subtype_val)) fun x => ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (ModelDisk.down x.1 : Orthant {0}).2 0 (Finset.mem_singleton_self 0)
    · exact ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).contMDiff.comp hvc).comp
        contMDiff_subtype_val

/-- Example, the case of a collar-gluing with boundary.  For the clamped coordinate of the
half-plane the first map of the preimage functor is locally constant on `[-1, 1]`, so it inverts
the inclusion of `[-1, 0)` in `[-1, 1)`. -/
theorem isLocallyConstant_preimage_clampHalfPlane (s : Bool) :
    IntervalOp.IsLocallyConstant (Icc (-1 : ℝ) 1)
        (Mfld2Op.preimage (Surface.disk.{0} s {0}) (Icc (-1 : ℝ) 1) (clampHalfPlane s)
          (clampHalfPlane_mem s)).1.1 ∧
      ∃ (h : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 0))
        (h' : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 1)),
        IsInvertibleEdge ((IntervalOp.inclEdge.{0} h h'
          (Ico_subset_Ico_right (by norm_num))).map
          (Mfld2Op.preimage (Surface.disk.{0} s {0}) (Icc (-1 : ℝ) 1) (clampHalfPlane s)
            (clampHalfPlane_mem s)).1.1) := by
  obtain ⟨e, he⟩ := exists_trivialisation_clampHalfPlane s
  have h := (Mfld2Op.preimage (Surface.disk.{0} s {0}) (Icc (-1 : ℝ) 1) (clampHalfPlane s)
    (clampHalfPlane_mem s)).1.2.2 (EuclideanHalfSpace 1) e ordConnected_Icc he
  exact ⟨h, _, _, h _ _ (IntervalSanity.isIsotopyEquivalence_Ico (by norm_num) (by norm_num)
    le_rfl)⟩

end SurfacePreimageSanity

end FactorizationHomology
