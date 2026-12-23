/-
Algebras on intervals: E₁-algebras, pairs of modules, and relative tensor products.
-/
import Canon.FactorizationHomology.IntervalOperad
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.NDelta
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.FactorizationHomology.IntervalGaps

/-!
# `E₁`-algebras, modules and relative tensor products on intervals

Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category.  An algebra on an interval `J` with
values in `V` assigns an object of `V` to every finite disjoint union of subintervals of `J`,
and a morphism to every inclusion, so that disjoint unions go to tensor products and the
inclusions that are isotopy equivalences go to equivalences.

* On the real line these are the `E₁`-algebras: the multiplication comes from the inclusion of
  two disjoint intervals in a larger one.
* On `[-1, 1]` they are the pairs of a left and a right module over an `E₁`-algebra: the
  modules are the values on the half-open intervals at the two ends, the algebra is the value
  on the open intervals in between.  Left and right refer to products whose factors are listed
  along the line from `1` down to `-1`; in the increasing order the sides are exchanged and the
  algebra is replaced by its opposite.
* The relative tensor product of such a pair is the colimit of its two-sided bar construction, a
  simplicial object.  Counting the gaps of a disc-like open subset of `[-1, 1]` that contains
  both end points gives an object of `Δᵒᵖ`, and the values of the pair on these subsets are the
  terms of the bar construction.

## Main definitions

* `FactorizationHomology.IsE1Algebra q B`: the map `B` from the disc-like open subsets of the
  line to `V` is an `E₁`-algebra.
* `FactorizationHomology.IsModulePair q B T`: the map `T` from the disc-like open subsets of
  `[-1, 1]` to `V` is a pair of a left and a right module over the `E₁`-algebra `B`.
* `FactorizationHomology.IsRelativeTensorProduct q B T c`: the cocone `c` exhibits its vertex as
  the relative tensor product, over `B`, of the right module and the left module of the pair `T`.

Their ingredients carry the name `IntervalOp`:

* `FactorizationHomology.IntervalOp.IsIsotopyEquivalence J U U'`: the inclusion `U ⊆ U'` of
  disc-like open subsets of `J` is an isotopy equivalence.
* `FactorizationHomology.IntervalOp.IsAlgebra J q T`: the map `T` is an algebra on `J`.
* `FactorizationHomology.IntervalOp.reparam φ`: the map from the disc-like open subsets of the
  line to those of `[-1, 1]` given by an increasing bijection `φ` from the line onto `(-1, 1)`.
* `FactorizationHomology.IntervalOp.Disc.containsEnds`: the disc-like open subsets of `[-1, 1]`
  that contain both end points.
* `FactorizationHomology.IntervalOp.Disc.gapsMap`: the map from their nerve to the nerve of
  `Δᵒᵖ` that counts the gaps between the components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {J U U' : Set ℝ}

/-- The inclusion `U ⊆ U'` of disc-like open subsets of `J` is an *isotopy equivalence*: the
two sets are unions of pairwise disjoint basic intervals `I 0, …, I (k - 1)` and
`I' 0, …, I' (k - 1)` of `J`, the same number of them, with `I i ⊆ I' i`, such that `I i`
contains every least and every greatest element of `J` that lies in `I' i`.  So every
component of `U'` contains exactly one component of `U`, and the two are both open intervals,
or both contain the same end point of `J`. -/
def IsIsotopyEquivalence (J U U' : Set ℝ) : Prop :=
  ∃ (k : ℕ) (I I' : Fin k → Set ℝ),
    (∀ i, IsBasic J (I i) ∧ IsBasic J (I' i) ∧ I i ⊆ I' i ∧
      ∀ x ∈ I' i, IsLeast J x ∨ IsGreatest J x → x ∈ I i) ∧
    Pairwise (Function.onFun Disjoint I') ∧ U = ⋃ i, I i ∧ U' = ⋃ i, I' i

theorem IsIsotopyEquivalence.isDiscLike_left (h : IsIsotopyEquivalence J U U') :
    IsDiscLike J U := by
  obtain ⟨k, I, I', hI, hd, hU, -⟩ := h
  exact ⟨k, I, fun i => (hI i).1, fun i j hij => (hd hij).mono (hI i).2.2.1 (hI j).2.2.1, hU⟩

theorem IsIsotopyEquivalence.isDiscLike_right (h : IsIsotopyEquivalence J U U') :
    IsDiscLike J U' := by
  obtain ⟨k, I, I', hI, hd, -, hU'⟩ := h
  exact ⟨k, I', fun i => (hI i).2.1, hd, hU'⟩

theorem IsIsotopyEquivalence.subset (h : IsIsotopyEquivalence J U U') : U ⊆ U' := by
  obtain ⟨k, I, I', hI, -, rfl, rfl⟩ := h
  exact Set.iUnion_mono fun i => (hI i).2.2.1

variable {V : SSet.{u + 1}}

/-- The map `T` from the simplicial set of finite families of disc-like open subsets of `J`
to `V` is an *algebra on `J`* in the symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)`:

* the map `q` is a symmetric monoidal ∞-category;
* `T` is compatible with the maps to the nerve of pointed finite sets and carries coCartesian
  edges to coCartesian edges; the coCartesian edges of the source are those that exhibit each
  member of the target family as the disjoint union of the members of the source family sent
  to it, so `T` sends disjoint unions to tensor products and the empty set to a unit object;
* `T` is locally constant: it carries the edge of every inclusion of disc-like open subsets
  that is an isotopy equivalence to an invertible edge of `V`. -/
def IsAlgebra (J : Set ℝ) (q : V ⟶ NFin.{u + 1}) (T : (IntervalOp.{u} J).1 ⟶ V) : Prop :=
  IsSymmetricMonoidal q ∧ IsSymMonFunctor (IntervalOp J).2 q T ∧
    ∀ (U U' : Set ℝ) (h : IsIsotopyEquivalence J U U'),
      IsInvertibleEdge ((inclEdge h.isDiscLike_left h.isDiscLike_right h.subset).map T)

/-- The functor from the families of disc-like open subsets of the real line to those of
`[-1, 1]` given by an increasing bijection `φ` from the line onto the open interval `(-1, 1)`:
every member of a family is replaced by its image under `φ`. -/
def reparamFunctor (φ : ℝ ≃o Set.Ioo (-1 : ℝ) 1) :
    Fam.{u} Set.univ ⥤ Fam.{u} (Set.Icc (-1 : ℝ) 1) where
  obj X := Fam.of fun i => ⟨(fun x : ℝ => (φ x : ℝ)) '' X.mem i,
    (X.down.2 i).2.image_orderIso φ⟩
  map f := Fam.homMk f.down.1
    ⟨fun i i' j hi hi' hne =>
        (Set.disjoint_image_iff (isOpenEmbedding_coe_orderIso φ).injective).2
          (f.down.2.1 i i' j hi hi' hne),
      fun i j hi => Set.image_mono (f.down.2.2 i j hi)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the simplicial set of families of disc-like open subsets of the real line to
that of `[-1, 1]` given by an increasing bijection `φ` from the line onto `(-1, 1)`. -/
def reparam (φ : ℝ ≃o Set.Ioo (-1 : ℝ) 1) :
    (IntervalOp.{u} Set.univ).1 ⟶ (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 :=
  nerveMap (reparamFunctor φ)

/-- The disc-like open subsets of `[-1, 1]` that *contain both end points*.  Such a set is a
disjoint union `[-1, a) ⊔ (b₁, c₁) ⊔ ⋯ ⊔ (b_p, c_p) ⊔ (d, 1]` with `p ≥ 0`, and the closed
intervals between its components, its gaps, of which there are `p + 1`, may be points. -/
def Disc.containsEnds : ObjectProperty (Disc.{u} (Set.Icc (-1 : ℝ) 1)) :=
  fun U => (-1 : ℝ) ∈ U.down.1 ∧ (1 : ℝ) ∈ U.down.1

/-- The left ends of the gaps of a subset `U` of `[-1, 1]`: the points `x` of `[-1, 1]` outside
`U` with an interval `(y, x)`, `y < x`, inside `U`. -/
def gapStarts (U : Set ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (-1 : ℝ) 1 ∧ x ∉ U ∧ ∃ y < x, Set.Ioo y x ⊆ U}

/-- The number `p` for a subset of `[-1, 1]` with `p + 1` gaps. -/
noncomputable def gapDegree (U : Set ℝ) : ℕ :=
  (gapStarts U).ncard - 1

section Gaps

variable (U : Disc.containsEnds.{u}.FullSubcategory)

theorem finite_gapStarts : (gapStarts U.obj.down.1).Finite :=
  U.obj.down.2.finite_setOf_leftEnd

theorem exists_gapStart {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxU : x ∉ U.obj.down.1) :
    ∃ s ∈ gapStarts U.obj.down.1, s ≤ x ∧ Disjoint (Set.Icc s x) U.obj.down.1 :=
  U.obj.down.2.exists_leftEnd U.property.1 hx hxU

theorem gapStarts_nonempty : (gapStarts U.obj.down.1).Nonempty := by
  have hU := U.obj.down.2
  by_contra hne
  have hsub : U.obj.down.1 = Set.Icc (-1 : ℝ) 1 :=
    subset_antisymm hU.subset fun x hx => by_contra fun hxU => hne <| by
      obtain ⟨s, hs, -⟩ := exists_gapStart U hx hxU
      exact ⟨s, hs⟩
  have hb := hU.isBasic_of_isPreconnected ⟨-1, U.property.1⟩ (by rw [hsub]; exact isPreconnected_Icc)
  exact hb.2.2.2.2 (by rw [hsub]; exact isCompact_Icc)

theorem card_gapStarts :
    (finite_gapStarts U).toFinset.card = gapDegree U.obj.down.1 + 1 := by
  rw [← Set.ncard_eq_toFinset_card _ (finite_gapStarts U), gapDegree]
  have := (gapStarts_nonempty U).ncard_pos (finite_gapStarts U)
  omega

/-- The left ends of the gaps of `U`, listed in increasing order. -/
noncomputable def gapStart : Fin (gapDegree U.obj.down.1 + 1) ↪o ℝ :=
  (finite_gapStarts U).toFinset.orderEmbOfFin (card_gapStarts U)

theorem gapStart_mem (i : Fin (gapDegree U.obj.down.1 + 1)) :
    gapStart U i ∈ gapStarts U.obj.down.1 :=
  (finite_gapStarts U).mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ i)

/-- A point of `[-1, 1]` outside `U` lies in a gap of `U`. -/
theorem exists_gap {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxU : x ∉ U.obj.down.1) :
    ∃ i, gapStart U i ≤ x ∧ Disjoint (Set.Icc (gapStart U i) x) U.obj.down.1 := by
  obtain ⟨s, hs, hsx, hd⟩ := exists_gapStart U hx hxU
  obtain ⟨i, rfl⟩ : s ∈ Set.range (gapStart U) := by
    rw [gapStart, Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 ((finite_gapStarts U).mem_toFinset.2 hs)
  exact ⟨i, hsx, hd⟩

/-- The index of the gap of `U` in which the point `x` of `[-1, 1]` outside `U` lies: the
greatest `i` whose gap starts at or below `x`. -/
noncomputable def gapIndex {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxU : x ∉ U.obj.down.1) :
    Fin (gapDegree U.obj.down.1 + 1) :=
  (Finset.univ.filter fun i => gapStart U i ≤ x).max' <| by
    obtain ⟨i, hi, -⟩ := exists_gap U hx hxU
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

variable {U}

theorem gapIndex_eq {x : ℝ} {hx : x ∈ Set.Icc (-1 : ℝ) 1} {hxU : x ∉ U.obj.down.1}
    {i : Fin (gapDegree U.obj.down.1 + 1)} (hi : gapStart U i ≤ x)
    (hd : Disjoint (Set.Icc (gapStart U i) x) U.obj.down.1) : gapIndex U hx hxU = i := by
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj => le_of_not_gt fun hlt => ?_)
    (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
  obtain ⟨-, -, y, hy, hsub⟩ := gapStart_mem U j
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt ((gapStart U).strictMono hlt) hy)
  exact Set.disjoint_left.1 hd
    ⟨((le_max_left _ _).trans_lt hv1).le, hv2.le.trans (Finset.mem_filter.1 hj).2⟩
    (hsub ⟨(le_max_right _ _).trans_lt hv1, hv2⟩)

theorem gapIndex_spec {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxU : x ∉ U.obj.down.1) :
    gapStart U (gapIndex U hx hxU) ≤ x ∧
      Disjoint (Set.Icc (gapStart U (gapIndex U hx hxU)) x) U.obj.down.1 := by
  obtain ⟨i, hi⟩ := exists_gap U hx hxU
  rw [gapIndex_eq hi.1 hi.2]
  exact hi

theorem gapIndex_mono {x x' : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxU : x ∉ U.obj.down.1)
    (hx' : x' ∈ Set.Icc (-1 : ℝ) 1) (hxU' : x' ∉ U.obj.down.1) (h : x ≤ x') :
    gapIndex U hx hxU ≤ gapIndex U hx' hxU' := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨-, -, y, hy, hsub⟩ := gapStart_mem U (gapIndex U hx hxU)
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt ((gapStart U).strictMono hlt) hy)
  exact Set.disjoint_left.1 (gapIndex_spec hx' hxU').2
    ⟨((le_max_left _ _).trans_lt hv1).le, hv2.le.trans ((gapIndex_spec hx hxU).1.trans h)⟩
    (hsub ⟨(le_max_right _ _).trans_lt hv1, hv2⟩)

/-- For `U ⊆ U'`, the monotone map that sends a gap of `U'` to the gap of `U` that contains
it. -/
noncomputable def gapMap {U U' : Disc.containsEnds.{u}.FullSubcategory}
    (h : U.obj.down.1 ⊆ U'.obj.down.1) :
    Fin (gapDegree U'.obj.down.1 + 1) →o Fin (gapDegree U.obj.down.1 + 1) where
  toFun i := gapIndex U (gapStart_mem U' i).1 fun hmem => (gapStart_mem U' i).2.1 (h hmem)
  monotone' _ _ hij := gapIndex_mono _ _ _ _ ((gapStart U').monotone hij)

theorem gapMap_id (U : Disc.containsEnds.{u}.FullSubcategory) :
    gapMap (U := U) (U' := U) subset_rfl = OrderHom.id :=
  OrderHom.ext _ _ <| funext fun i => gapIndex_eq (hx := (gapStart_mem U i).1) (hxU := (gapStart_mem U i).2.1)
    le_rfl <| Set.disjoint_left.2
    fun _ hw => le_antisymm hw.2 hw.1 ▸ (gapStart_mem U i).2.1

theorem gapMap_comp {U U' U'' : Disc.containsEnds.{u}.FullSubcategory}
    (h : U.obj.down.1 ⊆ U'.obj.down.1) (h' : U'.obj.down.1 ⊆ U''.obj.down.1) :
    gapMap (h.trans h') = (gapMap h).comp (gapMap h') :=
  OrderHom.ext _ _ <| funext fun i => by
    have hi := (gapStart_mem U'' i).1
    have hi' : gapStart U'' i ∉ U'.obj.down.1 := fun hm => (gapStart_mem U'' i).2.1 (h' hm)
    have hj := (gapStart_mem U' (gapIndex U' hi hi')).1
    have hj' : gapStart U' (gapIndex U' hi hi') ∉ U.obj.down.1 :=
      fun hm => (gapStart_mem U' _).2.1 (h hm)
    have h1 := gapIndex_spec (U := U') hi hi'
    have h2 := gapIndex_spec (U := U) hj hj'
    refine gapIndex_eq (hx := hi) (hxU := fun hm => hi' (h hm))
      (h2.1.trans h1.1) (Set.disjoint_left.2 fun w hw hwU => ?_)
    rcases le_total w (gapStart U' (gapIndex U' hi hi')) with hle | hle
    · exact Set.disjoint_left.1 h2.2 ⟨hw.1, hle⟩ hwU
    · exact Set.disjoint_left.1 h1.2 ⟨hle, hw.2⟩ (h hwU)

end Gaps

/-- The functor from the disc-like open subsets of `[-1, 1]` that contain both end points to
`Δᵒᵖ` that sends a set with `p + 1` gaps to `[p]`, the linearly ordered set of its gaps, and an
inclusion `U ⊆ U'` to the map that sends each gap of `U'` to the gap of `U` around it.  So an
inclusion that joins two neighbouring components is a face map, one that adds a component
inside a gap is a degeneracy, and one that only enlarges the components is an identity. -/
noncomputable def Disc.gaps :
    Disc.containsEnds.{u}.FullSubcategory ⥤ (DeltaN.{u + 1} 1)ᵒᵖ where
  obj U := Opposite.op (DeltaN.of fun _ => SimplexCategory.mk (gapDegree U.obj.down.1))
  map {U U'} a := Quiver.Hom.op (X := DeltaN.of fun _ => SimplexCategory.mk (gapDegree U'.obj.down.1))
    (Y := DeltaN.of fun _ => SimplexCategory.mk (gapDegree U.obj.down.1))
    fun _ => SimplexCategory.Hom.mk (gapMap a.hom.down.down)
  map_id U := Quiver.Hom.unop_inj <| funext fun _ =>
    SimplexCategory.Hom.ext _ _ (gapMap_id U)
  map_comp a b := Quiver.Hom.unop_inj <| funext fun _ =>
    SimplexCategory.Hom.ext _ _ (gapMap_comp a.hom.down.down b.hom.down.down)

/-- The map from the nerve of the disc-like open subsets of `[-1, 1]` that contain both end
points to the nerve of `Δᵒᵖ` given by the functor that counts gaps. -/
noncomputable def Disc.gapsMap :
    nerve Disc.containsEnds.{u}.FullSubcategory ⟶ NDelta.{u + 1} 1 where
  app _ := ↾fun X => (Disc.gaps.mapComposableArrows _).obj X

end IntervalOp

variable {V : SSet.{u + 1}}

/-- The map `B`, from the simplicial set of finite families of disc-like open subsets of the
real line to the symmetric monoidal ∞-category `V` presented by `q : V ⟶ N(Fin_*)`, is an
*`E₁`-algebra* in `V`.  A disc-like open subset of the line is a finite disjoint union of
open intervals, and `B` is asked to be an algebra on the line:

* `B` lies over the nerve of pointed finite sets and carries disjoint unions to tensor
  products (it preserves coCartesian edges), so that the value on a disjoint union of `k`
  intervals is the tensor product of the values on the intervals, and the value on the empty
  set is a unit object;
* `B` is locally constant: every inclusion of an open interval in another is carried to an
  equivalence, and so is every inclusion of disc-like open subsets that is a bijection on
  components.

The underlying object of the algebra is the value of `B` on the whole line.  The inclusion of
two disjoint intervals in a third gives the multiplication, the inclusion of the empty set the
unit, and the inclusions of three intervals the associativity.

Restriction to the families of bounded intervals identifies the `E₁`-algebras in `V`, up to
natural equivalence, with the algebras in `V` over the ∞-operad of little intervals.  The latter
make sense in every ∞-operad; this notion, which speaks of tensor products, makes sense only in
a symmetric monoidal ∞-category.

See more: lurie-ha p.959 ; lurie-ha p.960 ; ayala-francis-factorization-homology p.14
Convention: an E₁-algebra is presented as a locally constant algebra over the disks of the line, the finite disjoint unions of open intervals: a symmetric monoidal functor that sends isotopy equivalences to equivalences; the relation is false when `q` is not a symmetric monoidal ∞-category. -/
def IsE1Algebra (q : V ⟶ NFin.{u + 1}) (B : (IntervalOp.{u} Set.univ).1 ⟶ V) : Prop :=
  IntervalOp.IsAlgebra Set.univ q B

/-- The map `T`, from the simplicial set of finite families of disc-like open subsets of
`[-1, 1]` to the symmetric monoidal ∞-category `V` presented by `q : V ⟶ N(Fin_*)`, is a *pair
of a left module and a right module over the `E₁`-algebra `B`*:

* `B` is an `E₁`-algebra in `V`;
* `T` is an algebra on `[-1, 1]`: it lies over the nerve of pointed finite sets, carries
  disjoint unions to tensor products, and carries to equivalences the inclusions among the
  intervals `[-1, a)`, those among the intervals `(a, b)` and those among the intervals
  `(b, 1]`;
* the restriction of `T` to the disc-like open subsets of the open interval `(-1, 1)`,
  transported to the line by an increasing bijection of the line onto `(-1, 1)`, is
  equivalent to `B`, by a natural equivalence over the nerve of pointed finite sets.

Left and right refer to products whose factors are listed along the line from `1` down to `-1`:
of two disjoint intervals the upper one gives the first factor.  So the left module is the value
`M` of `T` on `[-1, 1)`, with action `B ⊗ M → M`, and the right module is its value `N` on
`(-1, 1]`, with action `N ⊗ B → N`.  If the factors are listed in increasing order instead, as
by Ayala and Francis, `M` is the right module and `N` the left one, over the opposite
multiplication.  The inclusion of `[-1, a)` and of an open interval above it in a larger interval
`[-1, a')` gives the action on the left module, and the inclusion of an open interval and of
`(b, 1]` above it in a larger interval `(b', 1]` gives the action on the right module; the
inclusions of the empty set give the unit maps of the two modules.

See more: ayala-francis-factorization-homology p.17 ; bzbj-integrating-quantum-groups p.18
Convention: the end -1 carries the left module and the end 1 the right module, as for Ben-Zvi, Brochier and Jordan, whose X₊ is where f < 1 (Ayala and Francis name them the other way); the pair is a locally constant algebra over the 1-disks in the interval from -1 to 1; false when `q` is not symmetric monoidal. -/
def IsModulePair (q : V ⟶ NFin.{u + 1}) (B : (IntervalOp.{u} Set.univ).1 ⟶ V)
    (T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V) : Prop :=
  IsE1Algebra q B ∧ IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) q T ∧
    ∃ φ : ℝ ≃o Set.Ioo (-1 : ℝ) 1,
      AreNaturallyEquivalentOver q B (IntervalOp.reparam φ ≫ T)

/-- The cocone `c`, a map to `V` from the product with `Δ[1]` of the nerve of the partially
ordered set of disc-like open subsets of `[-1, 1]`, *exhibits its vertex as the relative
tensor product* over the `E₁`-algebra `B` of the right module and the left module of the pair
`T`:

* `T` is a pair of a left module `M`, its value on `[-1, 1)`, and a right module `N`, its value
  on `(-1, 1]`, over the `E₁`-algebra `B`, where the factors of a product are listed from `1`
  down to `-1`, as in `FactorizationHomology.IsModulePair`;
* `c` is a cocone in the underlying ∞-category of `V` under the diagram `U ↦ T(U)` of the
  values of `T` on the disc-like open subsets `U` of `[-1, 1]`;
* there is a colimit cocone `bar` in the underlying ∞-category of `V` under a simplicial object,
  a functor on `Δᵒᵖ`, whose pullback along the count of gaps is naturally equivalent to the
  restriction of `c` to the disc-like open subsets that contain both end points.

The last condition makes the simplicial object the two-sided bar construction of the two
modules, in the presentation of the bar construction by gaps.  Every morphism of `Δᵒᵖ` is the
count of gaps of an inclusion, and an inclusion with a bijection of gaps is an isotopy
equivalence, which `T` inverts.  Thus the value at `[p]` is that of `T` on a set
`[-1, a) ⊔ (b₁, c₁) ⊔ ⋯ ⊔ (b_p, c_p) ⊔ (d, 1]`, which from `1` down to `-1` is the tensor
product of the right module `N`, of `p` copies of the algebra and of the left module `M`, so
that the colimit is `N ⊗_B M` (Ayala and Francis list the same factors in increasing order,
with `M` then the right module and `N` the left one); a face map is the value of `T` on an
inclusion that joins two neighbouring components, so an action or the multiplication, and a
degeneracy is the value of `T` on an inclusion that adds a component, so the unit.  The vertex
of `c` is the geometric realisation.
The leg of `c` at the empty set is a map from the unit object `T(∅)` to the vertex, which makes
the relative tensor product a pointed object.

See more: ayala-francis-factorization-homology p.17 ; bzbj-integrating-quantum-groups p.25 ; lurie-classification-tft-cobordism-hypothesis p.88
Convention: Ayala–Francis's bar construction (§3.2): the simplicial object, unique up to equivalence, pulling back by gap counting to `T` on disks with both ends, faces = `T` of inclusions joining neighbours; any symmetric monoidal ∞-category (Rem. 3.15); `c` also on disks missing an end: pointed vertex. -/
def IsRelativeTensorProduct (q : V ⟶ NFin.{u + 1}) (B : (IntervalOp.{u} Set.univ).1 ⟶ V)
    (T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V)
    (c : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V) : Prop :=
  IsModulePair q B T ∧
    ι₀ ≫ c = nerveMap (IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ T ∧
    ∃ (h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = c ∧ ι₁ ≫ h = SSet.const x ∧
        ∃ (bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
          (y : (underlying q : SSet.{u + 1}) _⦋0⦌),
          IsColimitCocone bar y ∧
            AreNaturallyEquivalent (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
              (IntervalOp.Disc.gapsMap ▷ Δ[1] ≫ bar)

end FactorizationHomology
