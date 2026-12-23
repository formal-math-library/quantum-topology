import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.InfinityCat.MonoidNerveTensor
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.MeetFamiliesDelta
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.MonoidalTensorIso
import Canon.Lemmas.InfinityCat.TruthValuesCutUnit
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.Associativity
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.MeetUnit
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.Objectwise
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.SegalTransformations
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique

/-!
# Tests of the tensor product and the unit of a monoidal infinity-category

Every monoidal infinity-category has a tensor product and a unit object, and a unit object is
joined by an invertible edge to the target of a coCartesian edge over the edge of `[1] → [0]`.
The tensor product is one functor up to natural equivalence and the unit one object up to
equivalence, so no choice made in the definitions matters, and tensoring with a unit object on
either side is naturally equivalent to the identity, and the two bracketings of a threefold
tensor product are naturally equivalent.

For the monoidal infinity-category of a monoid `M` with only identity morphisms, the tensor
products are exactly the maps that multiply the elements of two objects in their order: there
is one tensor product, the multiplication. Its unit objects are exactly the object of the unit
of `M`. For the permutations of three points the multiplication with its two variables
exchanged is not a tensor product, nor is the first projection, and the object of a
transposition is not a unit.

For the monoidal infinity-category of a lattice with the meet as tensor product, whose
underlying infinity-category is the nerve of the lattice, the tensor products are exactly the
one map that takes the meet of two elements. There is a natural transformation from it to the
first projection, which is not a tensor product: the transformation in the definition of a
tensor product is invertible. The unit objects are exactly the objects of the greatest element:
the least element has an edge to every unit object and need not be one.

For the monoidal infinity-category of truth values with disjunction as tensor product, the
unit objects are exactly the false objects. The true object receives an edge from a unit
object and is not one: the edge in the definition of a unit object is invertible.

For the trivial monoidal infinity-category, the identity of `N(Δᵒᵖ)`, every map of two
variables is a tensor product and the only object is a unit. Over a map that is not a monoidal
infinity-category, such as the inclusion of the empty simplicial subset or the nerve of the
elements of a constant functor at a set with two elements, nothing is a tensor product or a
unit object.

For the types with an involution without fixed point, with disjoint union as tensor product, some
map has at every pair of objects a value equivalent to that of a tensor product and is not one:
the equivalence in the definition is natural. A functor with transformations in both directions
that are not invertible in place of the inverse of the Segal equivalence gives a map that is no
tensor product.
-/

namespace InfinityCat

namespace MonoidalTensorSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open DeltaMonoidalSanity MonoidNerve

/-! ### Existence -/

section General

variable {C : SSet.{u}}

/-- A tensor product exists only for a monoidal infinity-category. -/
theorem IsMonoidalProduct.isDeltaMonoidal {p : C ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (h : IsMonoidalProduct p T) : IsDeltaMonoidal 1 p :=
  h.1

/-- A unit object exists only for a monoidal infinity-category. -/
theorem IsMonoidalUnit.isDeltaMonoidal {p : C ⟶ NDelta.{u} 1}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (h : IsMonoidalUnit p x) : IsDeltaMonoidal 1 p :=
  h.1

/-- Every monoidal infinity-category has a tensor product: the functor of the map `[1] → [2]`
with image `{0, 2}`, composed with an inverse of the Segal equivalence over `[2]`. -/
theorem exists_isMonoidalProduct (p : C ⟶ NDelta.{u} 1) [h : IsDeltaMonoidal 1 p] :
    ∃ T, IsMonoidalProduct p T :=
  h.exists_isMonoidalProduct

/-- Every monoidal infinity-category has a unit object: the value, at an object of the fibre
over `[0]`, of a functor of the edge of the map `[1] → [0]`. -/
theorem exists_isMonoidalUnit (p : C ⟶ NDelta.{u} 1) [h : IsDeltaMonoidal 1 p] :
    ∃ x, IsMonoidalUnit p x := by
  obtain ⟨y, hy⟩ := exists_vertex_over_pt Nat.one_pos p fun _ => ⦋0⦌
  obtain ⟨U, hU⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  exact ⟨U.app _ ⟨y, (vertex_mem_fibre_iff p _ y).2 hy⟩, h, U, _, Edge.id _, hU,
    isInvertibleEdge_id _⟩

/-- A unit object is joined by an invertible edge of the underlying infinity-category to the
target of a coCartesian edge that lies over the edge of the map `[1] → [0]`. -/
theorem IsMonoidalUnit.exists_isCoCartesianEdge {p : C ⟶ NDelta.{u} 1}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (h : IsMonoidalUnit p x) :
    ∃ (e : C _⦋1⦌) (x' : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) (f : Edge x' x),
      IsCoCartesianEdge p e ∧ p.app _ e = (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1))).edge ∧
        C.δ 0 e = x'.1 ∧ IsInvertibleEdge f := by
  obtain ⟨-, U, y, f, hU, hf⟩ := h
  obtain ⟨e, -, h0, hp, hco⟩ := hU.exists_isCoCartesianEdge y
  exact ⟨e, U.app _ y, f, hco, hp, h0, hf⟩

/-- An isomorphism over `N(Δᵒᵖ)` carries unit objects to unit objects: the image of a unit
object of `p` is a unit object of `q`. -/
theorem IsMonoidalUnit.exists_of_iso_over {D : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {q : D ⟶ NDelta.{u} 1} (e : C ≅ D) (h : e.hom ≫ q = p)
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsMonoidalUnit p x) :
    ∃ y : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌, IsMonoidalUnit q y ∧ y.1 = e.hom.app _ x.1 := by
  refine ⟨_, hx.of_iso_over e h, ?_⟩
  have h₁ := congrArg (fun m => e.hom.app (op ⦋0⦌) (m.app (op ⦋0⦌) x))
    (fibreIsoOfIsPullback_inv_ι (isPullback_iso_inv_over e h) (NDelta.corolla 1))
  have h₂ : ∀ z : D _⦋0⦌, e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun m => m.app (op ⦋0⦌) z) e.inv_hom_id
  exact (h₂ _).symm.trans h₁

/-- An isomorphism over `N(Δᵒᵖ)` intertwines tensor products: it restricts to an isomorphism
of the underlying infinity-categories, and a tensor product of `p` corresponds under it to a
tensor product of `q`. -/
theorem IsMonoidalProduct.exists_of_iso_over {D : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {q : D ⟶ NDelta.{u} 1} (e : C ≅ D) (h : e.hom ≫ q = p)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T) :
    ∃ (φ : (deltaUnderlying 1 q : SSet.{u}) ≅ (deltaUnderlying 1 p : SSet.{u}))
      (T' : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
        (deltaUnderlying 1 q : SSet.{u})),
      IsMonoidalProduct q T' ∧ φ.hom ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 q).ι ≫ e.inv ∧
        (φ.hom ⊗ₘ φ.hom) ≫ T = T' ≫ φ.hom :=
  ⟨fibreIsoOfIsoOver e h (NDelta.corolla 1), _, hT.of_iso_over e h,
    fibreIsoOfIsPullback_hom_ι (isPullback_iso_inv_over e h) (NDelta.corolla 1), by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- Whatever associated functors and inverse of the Segal equivalence are chosen, the tensor
product is the same up to natural equivalence; and each functor of that class is a tensor
product. -/
theorem isMonoidalProduct_iff_equivalent {p : C ⟶ NDelta.{u} 1}
    {T T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (h : IsMonoidalProduct p T) :
    IsMonoidalProduct p T' ↔ AreNaturallyEquivalent T T' :=
  FoundationalLemmas.MonoidalTensor.isMonoidalProduct_iff_areNaturallyEquivalent h

/-- The unit objects form one class of objects under invertible edges. -/
theorem isMonoidalUnit_iff_equivalent {p : C ⟶ NDelta.{u} 1}
    {x x' : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (h : IsMonoidalUnit p x) :
    IsMonoidalUnit p x' ↔ ∃ e : Edge x x', IsInvertibleEdge e :=
  FoundationalLemmas.MonoidalTensor.isMonoidalUnit_iff_exists_isInvertibleEdge h

/-- In every monoidal infinity-category the tensor product with a unit object, from the left or
from the right, is naturally equivalent to the identity. -/
theorem areNaturallyEquivalent_tensor_unit {p : C ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    (hT : IsMonoidalProduct p T) (hx : IsMonoidalUnit p x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 _) ≫ T) (𝟙 _) ∧
      AreNaturallyEquivalent (lift (𝟙 _) (SSet.const x) ≫ T) (𝟙 _) :=
  ⟨FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_left hT hx,
    FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_right hT hx⟩

/-- The tensor product is associative up to natural equivalence. -/
theorem areNaturallyEquivalent_tensor_assoc {p : C ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T) :
    AreNaturallyEquivalent ((T ▷ (deltaUnderlying 1 p : SSet.{u})) ≫ T)
      ((α_ _ _ _).hom ≫ ((deltaUnderlying 1 p : SSet.{u}) ◁ T) ≫ T) :=
  FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_assoc hT

end General

/-! ### The monoidal infinity-category of a monoid -/

section Monoid

variable (M : Type u) [Monoid M]

/-- The functor on the opposite of `Δ¹` of the sets `M^k` used in these tests is the bar
construction of `M` used in the tests of `InfinityCat.IsDeltaMonoidal`. -/
theorem barFunctor_eq_barFunctor : barFunctor M = MonoidBar.barFunctor M :=
  rfl

/-- The tensor products of the monoidal infinity-category of a monoid `M` are the maps of two
variables that multiply the elements of `M` attached to two objects, in their order. -/
theorem isMonoidalProduct_proj_iff
    (T : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
      (deltaUnderlying 1 (proj M) : SSet.{u})) :
    IsMonoidalProduct (proj M) T ↔
      ∀ x y : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌,
        element M (T.app (op ⦋0⦌) (x, y)) = element M x * element M y :=
  ⟨fun h => (exists_inverse_iff M T).1 h.2,
    fun h => ⟨isDeltaMonoidal_proj M, (exists_inverse_iff M T).2 h⟩⟩

/-- The multiplication of a monoid `M` is a tensor product of its monoidal
infinity-category. -/
theorem isMonoidalProduct_mulMap : IsMonoidalProduct (proj M) (mulMap M) :=
  (isMonoidalProduct_proj_iff M _).2 (element_mulMap M)

/-- The multiplication is the only tensor product of the monoidal infinity-category of a
monoid: its underlying infinity-category has no maps but identities, so that naturally
equivalent functors are equal. -/
theorem eq_mulMap_of_isMonoidalProduct
    {T : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
      (deltaUnderlying 1 (proj M) : SSet.{u})} (h : IsMonoidalProduct (proj M) T) :
    T = mulMap M := by
  refine fibreElements_hom_ext_of_app_zero (barFunctor M) fun w => ?_
  obtain ⟨x, y⟩ := w
  apply element_injective M
  exact ((isMonoidalProduct_proj_iff M T).1 h x y).trans (element_mulMap M x y).symm

/-- The unit objects of the monoidal infinity-category of a monoid `M` are the objects whose
element is the unit of `M`. -/
theorem isMonoidalUnit_proj_iff (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    IsMonoidalUnit (proj M) x ↔ element M x = 1 :=
  ⟨fun h => (exists_edge_iff M x).1 h.2,
    fun h => ⟨isDeltaMonoidal_proj M, (exists_edge_iff M x).2 h⟩⟩

/-- The object of the unit of `M` is a unit object, and it is the only one. -/
theorem isMonoidalUnit_iff_eq_object_one (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    IsMonoidalUnit (proj M) x ↔ x = object M 1 := by
  rw [isMonoidalUnit_proj_iff]
  constructor
  · intro h
    rw [← object_element M x, h]
  · rintro rfl
    exact element_object M 1

/-- In the monoidal infinity-category of a monoid the tensor product of a unit object with an
object `x`, on either side, is `x`. -/
theorem app_unit_of_isMonoidalProduct
    {T : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
      (deltaUnderlying 1 (proj M) : SSet.{u})} (hT : IsMonoidalProduct (proj M) T)
    {i : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌} (hi : IsMonoidalUnit (proj M) i)
    (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    T.app (op ⦋0⦌) (i, x) = x ∧ T.app (op ⦋0⦌) (x, i) = x := by
  have h1 := (isMonoidalUnit_proj_iff M i).1 hi
  constructor
  · apply element_injective M
    rw [(isMonoidalProduct_proj_iff M T).1 hT, h1, one_mul]
  · apply element_injective M
    rw [(isMonoidalProduct_proj_iff M T).1 hT, h1, mul_one]

end Monoid

/-! ### The monoidal infinity-category of a lattice -/

section Lattice

variable {L : Type u} [SemilatticeInf L] [OrderTop L] {V : SSet.{u}}
  {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ NDelta.{u} 1}

/-- For the monoidal infinity-category of a lattice `L` with the meet as tensor product, a
pullback along the nerve of the cut functor of the nerve of the finite families of elements of
`L`, the underlying infinity-category is identified with the nerve of `L`, whose objects are
the elements of `L` with a map from `a` to `b` exactly when `a ≤ b`, in such a way that the
tensor products are exactly the one map that takes the meet of two elements. Here the fibres
are not sets of objects, and the functors associated to the edges of `N(Δᵒᵖ)` act on maps. -/
theorem exists_iso_nerve_forall_isMonoidalProduct_iff
    (sq : IsPullback t p (MeetFam.proj L) (NDelta.cut.{u} 1)) :
    ∃ e : (deltaUnderlying 1 p : SSet.{u}) ≅ nerve L,
      ∀ T, IsMonoidalProduct p T ↔ T = (e.hom ⊗ₘ e.hom) ≫ MeetFam.infMap L ≫ e.inv :=
  ⟨MeetFam.deltaIso sq (NDelta.cut_corolla 1), MeetFam.isMonoidalProduct_iff sq
    NDelta.cutsTwo_cut (isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj L))⟩

omit [OrderTop L] in
/-- The map that takes the meet of two elements of a lattice sends the objects of `a` and `b`
to the object of `a ⊓ b`. -/
theorem nerveEquiv_infMap_app (a b : L) :
    nerveEquiv ((MeetFam.infMap L).app (op ⦋0⦌) (nerveEquiv.symm a, nerveEquiv.symm b)) =
      a ⊓ b :=
  MeetFam.nerveEquiv_infMap_app _

/-- For the monoidal infinity-category of a lattice there is a natural transformation from
every tensor product to the first projection: the meet of two elements is below the first of
them. -/
theorem exists_homotopy_fst_of_isMonoidalProduct_meetFam
    (sq : IsPullback t p (MeetFam.proj L) (NDelta.cut.{u} 1))
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T) :
    ∃ h : ((deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u})) ⊗ Δ[1] ⟶
        (deltaUnderlying 1 p : SSet.{u}),
      ι₀ ≫ h = T ∧ ι₁ ≫ h = fst _ _ :=
  MeetFam.exists_homotopy_fst_of_isMonoidalProduct sq NDelta.cutsTwo_cut hT

/-- A functor that only receives a natural transformation from a tensor product need not be a
tensor product: for a lattice with an element that is not below another one, the first
projection is not a tensor product. The transformation in the definition is invertible. -/
theorem not_isMonoidalProduct_fst_of_isPullback_cut_meetFam
    (sq : IsPullback t p (MeetFam.proj L) (NDelta.cut.{u} 1)) {a b : L} (hab : ¬ a ≤ b) :
    ¬ IsMonoidalProduct p
      (fst (deltaUnderlying 1 p : SSet.{u}) (deltaUnderlying 1 p : SSet.{u})) := by
  intro h
  let e := MeetFam.deltaIso sq (NDelta.cut_corolla 1)
  have hinv : ∀ y, e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y := fun y =>
    congrArg (fun φ : nerve L ⟶ nerve L => φ.app (op ⦋0⦌) y) e.inv_hom_id
  have h₁ : nerveEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveEquiv.symm a))) =
      nerveEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveEquiv.symm a))) ⊓
        nerveEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveEquiv.symm b))) :=
    MeetFam.nerveEquiv_deltaIso_app_of_isMonoidalProduct sq NDelta.cutsTwo_cut h
      (e.inv.app (op ⦋0⦌) (nerveEquiv.symm a), e.inv.app (op ⦋0⦌) (nerveEquiv.symm b))
  have hval : ∀ c : L,
      nerveEquiv (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveEquiv.symm c))) = c := fun c =>
    (congrArg nerveEquiv (hinv (nerveEquiv.symm c))).trans (Equiv.apply_symm_apply _ c)
  have h₂ : a = a ⊓ b :=
    (hval a).symm.trans (h₁.trans (congrArg₂ (· ⊓ ·) (hval a) (hval b)))
  exact hab (inf_eq_left.1 h₂.symm)

/-- Such a pullback exists: the chosen one. -/
theorem isPullback_pullback_meetFam :
    IsPullback (pullback.fst (MeetFam.proj L) (NDelta.cut.{u} 1)) (pullback.snd _ _)
      (MeetFam.proj L) (NDelta.cut.{u} 1) :=
  IsPullback.of_hasPullback _ _

end Lattice

/-! ### The truth values with disjunction -/

section TruthValues

/-- For the monoidal infinity-category of truth values with disjunction as tensor product,
whose underlying infinity-category is the nerve of the poset of truth values, the unit objects
are exactly the false objects: an object is a unit object exactly when its truth value does
not hold. -/
theorem isMonoidalUnit_deltaProj_iff
    (x : (deltaUnderlying 1 (PropFam.deltaProj.{u} 1) : SSet.{u}) _⦋0⦌) :
    IsMonoidalUnit (PropFam.deltaProj.{u} 1) x ↔
      ¬ PropFam.fibreVal (PropFam.deltaFst.{u} 1) (op (DeltaN.corolla 1)) x := by
  have sq : IsPullback (PropFam.deltaFst.{u} 1) (PropFam.deltaProj.{u} 1) PropFam.proj.{u}
      (PropFam.baseMap (DeltaN.cut.{u} 1)) := PropFam.isPullback_deltaProj.{u} 1
  let f : (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌) : (DeltaN.{u} 1)ᵒᵖ) ⟶ op (DeltaN.corolla 1) :=
    Quiver.Hom.op (show DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => ⦋0⦌ from
      fun _ => SimplexCategory.σ 0)
  constructor
  · rintro ⟨-, U, y, e, hU, g, -, -, -⟩ hx
    have hg := (PropFam.isThin_fibre sq (op (DeltaN.corolla 1))
      (DeltaN.numCells_corolla.{u} 1)).2.1 g.edge
    exact PropFam.not_fibreVal_app_of_card_eq_zero sq (f := f) rfl hU y
      ((congrArg (PropFam.fibreVal (PropFam.deltaFst.{u} 1) (op (DeltaN.corolla 1)))
        g.tgt_eq).mp (hg ((congrArg
          (PropFam.fibreVal (PropFam.deltaFst.{u} 1) (op (DeltaN.corolla 1))) g.src_eq).mpr hx)))
  · intro hx
    obtain ⟨y, rfl⟩ := PropFam.exists_pullPushMap_app_eq_of_not_fibreVal sq f hx
    exact ⟨PropFam.isDeltaMonoidal_deltaProj 1, PropFam.pullPushMap sq f, y, Edge.id _,
      PropFam.isAssociatedFunctor_pullPushMap sq f, isInvertibleEdge_id _⟩

/-- An object that only receives an edge from a unit object need not be a unit object: for
the truth values with disjunction there is an edge, from the false object to the true one,
whose source is a unit object and whose target is not. The edge in the definition is
invertible. -/
theorem exists_edge_isMonoidalUnit_δ_one_not_δ_zero_deltaProj :
    ∃ e : (deltaUnderlying 1 (PropFam.deltaProj.{u} 1) : SSet.{u}) _⦋1⦌,
      IsMonoidalUnit (PropFam.deltaProj.{u} 1)
          ((deltaUnderlying 1 (PropFam.deltaProj.{u} 1) : SSet.{u}).δ 1 e) ∧
        ¬ IsMonoidalUnit (PropFam.deltaProj.{u} 1)
          ((deltaUnderlying 1 (PropFam.deltaProj.{u} 1) : SSet.{u}).δ 0 e) := by
  have sq : IsPullback (PropFam.deltaFst.{u} 1) (PropFam.deltaProj.{u} 1) PropFam.proj.{u}
      (PropFam.baseMap (DeltaN.cut.{u} 1)) := PropFam.isPullback_deltaProj.{u} 1
  obtain ⟨e, h1, h0⟩ := PropFam.exists_edge_not_fibreVal_and_fibreVal sq
    (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
  exact ⟨e, (isMonoidalUnit_deltaProj_iff _).2 h1,
    fun h => (isMonoidalUnit_deltaProj_iff _).1 h h0⟩

end TruthValues

/-! ### The order of the factors and non-examples -/

section Permutations

/-- The tensor product keeps the order of the factors: for the permutations of three points,
the multiplication with its two variables exchanged is not a tensor product. -/
theorem not_isMonoidalProduct_braiding_mulMap :
    ¬ IsMonoidalProduct (proj (Equiv.Perm (Fin 3)))
      ((β_ _ _).hom ≫ mulMap (Equiv.Perm (Fin 3))) := by
  intro h
  have h₁ := (isMonoidalProduct_proj_iff _ _).1 h
    (object _ (Equiv.swap (0 : Fin 3) 1)) (object _ (Equiv.swap (1 : Fin 3) 2))
  have h₂ : element (Equiv.Perm (Fin 3)) ((mulMap (Equiv.Perm (Fin 3))).app (op ⦋0⦌)
      (object _ (Equiv.swap (1 : Fin 3) 2), object _ (Equiv.swap (0 : Fin 3) 1))) =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
    rw [element_object, element_object] at h₁
    exact h₁
  rw [element_mulMap, element_object, element_object] at h₂
  revert h₂
  decide

/-- For the permutations of three points the first projection is not a tensor product. -/
theorem not_isMonoidalProduct_fst :
    ¬ IsMonoidalProduct (proj (Equiv.Perm (Fin 3)))
      (fst (deltaUnderlying 1 (proj (Equiv.Perm (Fin 3))) : SSet.{0})
        (deltaUnderlying 1 (proj (Equiv.Perm (Fin 3))) : SSet.{0})) := by
  intro h
  have h₁ := (isMonoidalProduct_proj_iff _ _).1 h
    (object _ (Equiv.swap (0 : Fin 3) 1)) (object _ (Equiv.swap (1 : Fin 3) 2))
  have h₂ : element (Equiv.Perm (Fin 3)) (object _ (Equiv.swap (0 : Fin 3) 1)) =
      element (Equiv.Perm (Fin 3)) (object _ (Equiv.swap (0 : Fin 3) 1)) *
        element (Equiv.Perm (Fin 3)) (object _ (Equiv.swap (1 : Fin 3) 2)) := h₁
  rw [element_object, element_object] at h₂
  revert h₂
  decide

/-- For the permutations of three points the object of a transposition is not a unit
object. -/
theorem not_isMonoidalUnit_object_swap :
    ¬ IsMonoidalUnit (proj (Equiv.Perm (Fin 3))) (object _ (Equiv.swap (0 : Fin 3) 1)) := by
  rw [isMonoidalUnit_proj_iff, element_object]
  decide

end Permutations

section Trivial

/-- For the trivial monoidal infinity-category, the identity of `N(Δᵒᵖ)`, whose underlying
infinity-category is a point, every map of two variables is a tensor product. -/
theorem isMonoidalProduct_id
    (T : (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) ⊗
        (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) ⟶
      (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u})) :
    IsMonoidalProduct (𝟙 (NDelta.{u} 1)) T := by
  have := isDeltaMonoidal_id (n := 1)
  obtain ⟨T', hT'⟩ := exists_isMonoidalProduct (𝟙 (NDelta.{u} 1))
  rw [hom_ext_ofSimplex_vertex (NDelta.corolla.{u} 1) T T']
  exact hT'

/-- For the trivial monoidal infinity-category every object of the underlying
infinity-category, which is a point, is a unit object. -/
theorem isMonoidalUnit_id (x : (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) _⦋0⦌) :
    IsMonoidalUnit (𝟙 (NDelta.{u} 1)) x := by
  have := isDeltaMonoidal_id (n := 1)
  obtain ⟨x', hx'⟩ := exists_isMonoidalUnit (𝟙 (NDelta.{u} 1))
  have : x = x' := Subtype.ext (eq_of_mem_ofSimplex_vertex (NDelta.corolla.{u} 1) x.2 x'.2)
  rw [this]
  exact hx'

/-- Over the inclusion of the empty simplicial subset of `N(Δᵒᵖ)`, which is not a monoidal
infinity-category, no map is a tensor product. -/
theorem not_isMonoidalProduct_bot
    (T : (deltaUnderlying 1 (⊥ : (NDelta.{u} 1).Subcomplex).ι : SSet.{u}) ⊗
        (deltaUnderlying 1 (⊥ : (NDelta.{u} 1).Subcomplex).ι : SSet.{u}) ⟶
      (deltaUnderlying 1 (⊥ : (NDelta.{u} 1).Subcomplex).ι : SSet.{u})) :
    ¬ IsMonoidalProduct (⊥ : (NDelta.{u} 1).Subcomplex).ι T := fun h =>
  not_isDeltaMonoidal_bot Nat.one_pos h.1

/-- In the nerve of the category of elements of the constant functor at a set with two
elements, which is not a monoidal infinity-category, no object over `[1]` is a unit object. -/
theorem not_isMonoidalUnit_const
    (x : (deltaUnderlying 1 (C := nerve ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj
        (ULift.{u} Bool)).Elements) (nerveMap (CategoryOfElements.π
          ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (ULift.{u} Bool)))) : SSet.{u}) _⦋0⦌) :
    ¬ IsMonoidalUnit (C := nerve ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj
        (ULift.{u} Bool)).Elements) (nerveMap (CategoryOfElements.π
          ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (ULift.{u} Bool)))) x := fun h =>
  not_isDeltaMonoidal_const Nat.one_pos h.1

end Trivial

/-! ### Objectwise equivalence is not enough -/

/-- In the types with an involution without fixed point with disjoint union, some map is
objectwise equivalent to a tensor product and is not a tensor product. -/
theorem exists_objectwise_not_isMonoidalProduct {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric FoundationalLemmas.GoodTypes.InvolFam.proj p) :
    ∃ T T', IsMonoidalProduct p T ∧
      (∀ x, ∃ e : Edge (T.app (op ⦋0⦌) x) (T'.app (op ⦋0⦌) x), IsInvertibleEdge e) ∧
      ¬ IsMonoidalProduct p T' :=
  FoundationalLemmas.MonoidalTensor.exists_invertibleEdges_not_isMonoidalProduct h

/-! ### The unit of a lattice and the inverse of the Segal equivalence -/

/-- For a lattice with the meet as tensor product the unit objects are exactly the objects of
the greatest element. -/
theorem isMonoidalUnit_meetFam_iff {L : Type u} [SemilatticeInf L] [OrderTop L] {V : SSet.{u}}
    {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ NDelta.{u} 1}
    (sq : IsPullback t p (MeetFam.proj L) (NDelta.cut.{u} 1))
    (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    IsMonoidalUnit p x ↔
      nerveEquiv ((MeetFam.deltaIso sq (NDelta.cut_corolla 1)).hom.app _ x) = (⊤ : L) :=
  FoundationalLemmas.MonoidalTensor.isMonoidalUnit_meetFam_iff sq x

/-- An object with an edge to every unit object need not be a unit object: the false truth value
with the conjunction as tensor product. The edge in the definition is invertible. -/
theorem exists_edge_to_units_not_isMonoidalUnit :
    ∃ (V : SSet.{u}) (p : V ⟶ NDelta.{u} 1) (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌),
      IsDeltaMonoidal 1 p ∧ (∀ y, IsMonoidalUnit p y → Nonempty (Edge x y)) ∧
        ¬ IsMonoidalUnit p x := by
  have sq := IsPullback.of_hasPullback (MeetFam.proj (Set PUnit.{u + 1})) (NDelta.cut.{u} 1)
  let E := MeetFam.deltaIso sq (NDelta.cut_corolla 1)
  refine ⟨_, _, E.inv.app _ (nerveEquiv.symm ⊥),
    isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _), fun y _ => ?_,
    fun hu => ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, E.inv.app (op ⦋0⦌) (nerveEquiv.symm b) = y :=
      ⟨nerveEquiv (E.hom.app (op ⦋0⦌) y), (congrArg (E.inv.app (op ⦋0⦌))
        (Equiv.symm_apply_apply _ _)).trans (congrArg (fun φ => φ.app (op ⦋0⦌) y) E.hom_inv_id)⟩
    exact hb ▸ ⟨(nerve.edgeMk (homOfLE (bot_le (a := b)))).map E.inv⟩
  · have h := (isMonoidalUnit_meetFam_iff sq _).1 hu
    exact Set.empty_ne_univ (((congrArg nerveEquiv (congrArg (fun φ : nerve (Set PUnit.{u + 1}) ⟶
      nerve (Set PUnit.{u + 1}) => φ.app (op ⦋0⦌) (nerveEquiv.symm ⊥)) E.inv_hom_id)).trans
        (Equiv.apply_symm_apply _ _)).symm.trans h)

/-- In the types with an involution without fixed point with disjoint union, some functor with
natural transformations in both directions, in place of an inverse of the Segal equivalence,
gives a map that is not a tensor product: the transformations in the definition are invertible. -/
theorem exists_segal_transformations_not_isMonoidalProduct {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}
    (h : IsDeltaOfSymmetric FoundationalLemmas.GoodTypes.InvolFam.proj p) :
    ∃ (F₀ F₁ D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
        (deltaUnderlying 1 p : SSet.{1}))
      (G : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
        (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1})),
      IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
        IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
        IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.δ 1)) D ∧
        (∃ H, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = lift F₀ F₁ ≫ G) ∧
        (∃ H, ι₀ ≫ H = G ≫ lift F₀ F₁ ∧ ι₁ ≫ H = 𝟙 _) ∧ ¬ IsMonoidalProduct p (G ≫ D) :=
  FoundationalLemmas.MonoidalTensor.exists_transformations_not_isMonoidalProduct h

/-- `D` is associated to the edge of the map `[1] → [2]` with image `{0, 2}`, and `G` has natural
transformations, not asked to be invertible, to and from the identity with a pair of functors
associated to the two cells of `[2]`. -/
def HasSegalTransformations {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)
    (D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}))
    (G : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})) : Prop :=
  ∃ F₀ F₁ : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}),
    IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
      IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.δ 1)) D ∧
      (∃ H, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = lift F₀ F₁ ≫ G) ∧
      ∃ H, ι₀ ≫ H = G ≫ lift F₀ F₁ ∧ ι₁ ≫ H = 𝟙 _

/-- Natural transformations in place of an inverse of the Segal equivalence do not give a tensor
product. -/
theorem exists_hasSegalTransformations_not_isMonoidalProduct {V : SSet.{1}}
    {p : V ⟶ NDelta.{1} 1} (h : IsDeltaOfSymmetric FoundationalLemmas.GoodTypes.InvolFam.proj p) :
    ∃ D G, HasSegalTransformations p D G ∧ ¬ IsMonoidalProduct p (G ≫ D) :=
  let ⟨F₀, F₁, D, G, h₀, h₁, hD, hl, hr, hn⟩ :=
    exists_segal_transformations_not_isMonoidalProduct h
  ⟨D, G, ⟨F₀, F₁, h₀, h₁, hD, hl, hr⟩, hn⟩

end MonoidalTensorSanity

end InfinityCat
