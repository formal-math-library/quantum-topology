/-
Tests for the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.MonoidalCells
import Canon.Bordism.Signature.Sanity
import Canon.Lemmas.Bicategory.ChaoticLetters
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.InverseLetters
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.Bordism.SignatureQuadric
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.Bordism.SignatureTorus
import Canon.Lemmas.Bordism.SignatureTwoHomSum
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.OneBound
import Canon.Lemmas.FurtherTheory.BordismCellsRecover
import Canon.Lemmas.FurtherTheory.SignatureBicategory.Unique
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SignatureEmpty

/-!
# Tests for `Canon.Bordism.SignatureBicategory`

The bicategory is built by gluing from two facts on bordism groups: 3-dimensional bordisms have
bounding 4-manifolds of signature zero, and signatures determine bounding 4-manifolds up to bordism.
Any two are equivalent, so the tests of the structure are consequences of its description, for an
arbitrary choice of gluings.

Disjoint unions of oriented manifolds.  A manifold is the disjoint union of `A` and `B` by two
maps exactly when the maps make one orientation-preserving diffeomorphism from Mathlib's
disjoint union `A ⊕ B`; the two inclusions of `A ⊕ B` are an example.  The union does not depend
on the order of the pieces, the union with a manifold without points is the other piece, a
map out of a union is given by its values on the two pieces, and two unions of the same pieces
are compared by exactly one diffeomorphism.  Two copies of a manifold folded onto it, two of
three pieces, and the union with the opposite orientation are not disjoint unions, and the
union of two manifolds which both have a point is not connected.

Disjoint unions of cells.  The boundary of the bounding surface of a disjoint union of objects
is made of the boundaries of the two bounding surfaces, and that bounding surface is not
connected when both objects have a point.  Two disjoint tori with two disjoint solid tori are
the disjoint union of two copies of the torus with the solid torus, and two disjoint 3-tori
with two copies of `S¹ × (S¹ × D²)` are the disjoint union of two copies of the 3-torus with
`S¹ × (S¹ × D²)`.  A 1-morphism, or a representative of a 2-morphism, is the disjoint union of
itself and of one without points, and there are such a 1-morphism and such a representative
over the circle, whose bounding surfaces and collars are not empty; in a disjoint union of
1-morphisms the inclusions of the surfaces and of the bounding surfaces of the ends are
determined by those of the bounding 3-manifolds, the bounding surfaces of the ends of each
piece lie in the boundary of its own piece of the bounding 3-manifold and those of the two
pieces cannot be interchanged, the 1-manifolds of the ends of the union are covered by those
of the pieces, the boundary points of the surface of the union are those of the surfaces of
the pieces, two disjoint unions of the same 1-morphisms, or of the same
representatives, are compared by exactly one diffeomorphism of the bounding manifolds, and a
1-morphism is the disjoint union of itself and another over the identity of its bounding
3-manifold by identity maps only; the
collars of the side faces of a disjoint union of representatives follow the pieces and do not
meet, the collars of the surface of its source follow the surfaces of the two sources near the
boundary, the collars of the four faces of its bordism, and those of the bounding 3-manifold of a
disjoint union of 1-morphisms, are the collars of the pieces at every height, and the pieces of the
closed-up 3-manifold of each piece lie in its own piece of the bounding 4-manifold; the
disjoint union does not depend on the order of the two pieces; a representative with the collar
of its bounding 4-manifold cut down is not the disjoint union of the first and of nothing; the
surface, or the bordism, of each piece lies in the boundary of its own piece of
the bounding manifold; one with a connected bounding manifold is not the disjoint union of two
with a point each: the torus with the solid torus, and the 3-torus with `S¹ × (S¹ × D²)`, are
not the disjoint union of two copies of themselves, the torus with the solid torus is not the
disjoint union of two 1-morphisms without points, and two tori with two solid tori, or two
3-tori with two copies of `S¹ × (S¹ × D²)`, are not the disjoint union of the two pieces when
the two bounding manifolds are exchanged.

Any two representatives have a disjoint union, also when both have a non-empty boundary, and in it
the bounding 4-manifolds of the pieces, or of two copies within the second piece, cannot be
exchanged while the bordisms stay.

The bicategory.  Its cells are the manifolds with their bounding manifolds, each exactly once,
and every closed oriented 1-manifold and every oriented surface lies under one of them.
Forgetting the bounding manifolds is a pseudofunctor to the oriented bordism bicategory.  The
unit object has no points, in its 1-manifold and in its bounding surface.  The 1-manifold of
`a ⊗ b` and its bounding surface are the disjoint unions, and so are the surface of `f ⊗ g` and
its bounding 3-manifold; these bounding manifolds are not connected when both pieces have a
point.  The circle with the disc is an object other than the unit, and the bounding surface of
its tensor square is not connected: two circles are bounded by two discs, not by an annulus.
Composition glues the bounding 3-manifolds along the bounding surface of the middle object:
those of `f` and of `g` cover that of `f ≫ g` and meet exactly there, so that the composite of
two 1-cells with connected bounding 3-manifolds through an object with a point has a connected
bounding 3-manifold.  The two compositions of 2-cells glue the bounding 4-manifolds, which meet
exactly in the shared piece.  The bounding 3-manifold of an identity 1-cell is a product, the
identity 2-cells have signature weight zero, the bounding 3-manifold of the symmetry is the
product read through the one map which exchanges the two bounding surfaces, and the bounding
surface of `1 ⊗ a` is that of `a`.  The tensor product of two 2-cells has a representative
whose bordism and bounding 4-manifold are the disjoint unions of those of representatives of
the two, and this bounding 4-manifold is not connected when both have points.  The bounding
3-manifold of the associator is the product read through a map which matches the three bounding
surfaces, such a map is a bijection, and the inverse associator is read through a map which
matches them in the other direction.  The other structure 2-cells, the comparison 2-cells of
the tensor product, the naturality 2-cells, the units and counits of the adjoint equivalences,
the pentagonator, the 2-unitors, the hexagonators and the syllepsis, have representatives whose
bounding 4-manifolds have signature zero.  Two 2-cells can have the same class of 3-dimensional
bordisms and differ by the signature of the bounding 4-manifold.

The laws.  Each of the three groups of laws holds on the cells without points over a small
symmetric monoidal bicategory and fails after one value is changed: a nonzero weight on the
pentagonator, the middle 2-unitor or a hexagonator, a 3-torus as its own tensor square, a solid
torus as the associator, as one of the unitors or as the symmetry.
-/

namespace BordismB.SignatureBicategorySanity

open CategoryTheory Bicategory Set Function

open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans

/-! ### Disjoint unions of oriented manifolds -/

section DisjointUnion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {j₁ : A → X} {j₂ : B → X}

/-- A manifold is the disjoint union of `A` and `B` exactly when the two maps make one
orientation-preserving diffeomorphism from Mathlib's disjoint union `A ⊕ B`, with the
orientation `oA.sum oB`: a bijective local diffeomorphism which preserves the orientations. -/
theorem isDisjointUnion_iff :
    IsDisjointUnion I oA oB oX j₁ j₂ ↔
      Bijective (Sum.elim j₁ j₂) ∧ IsLocalDiffeomorph I I ∞ (Sum.elim j₁ j₂) ∧
        (oA.sum oB).Preserves oX (Sum.elim j₁ j₂) := by
  rw [isLocalDiffeomorph_sum_iff, Manifold.Orientation.preserves_sum_iff]
  have hbij : Bijective (Sum.elim j₁ j₂) ↔
      (Injective j₁ ∧ Injective j₂) ∧ IsCompl (range j₁) (range j₂) := by
    rw [Bijective, ← range_eq_univ, Sum.elim_range, Sum.elim_injective, isCompl_iff,
      codisjoint_iff, Set.disjoint_iff_forall_ne]
    change _ ∧ range j₁ ∪ range j₂ = univ ↔ _ ∧ _ ∧ range j₁ ∪ range j₂ = univ
    constructor
    · rintro ⟨⟨h1, h2, hne⟩, hun⟩
      refine ⟨⟨h1, h2⟩, ?_, hun⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact hne a b
    · rintro ⟨⟨h1, h2⟩, hdis, hun⟩
      exact ⟨⟨h1, h2, fun a b => hdis ⟨a, rfl⟩ ⟨b, rfl⟩⟩, hun⟩
  rw [hbij]
  simp only [IsDisjointUnion, Sum.elim_comp_inl, Sum.elim_comp_inr]
  tauto

/-- Mathlib's disjoint union `A ⊕ B`, with the orientation which restricts to the two given
ones, is the disjoint union of `A` and `B` by the two inclusions. -/
theorem isDisjointUnion_inl_inr (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B) :
    IsDisjointUnion I oA oB (oA.sum oB) Sum.inl Sum.inr :=
  ⟨⟨Sum.inl_injective, Sum.inr_injective⟩, isCompl_range_inl_range_inr,
    ⟨fun x => isLocalDiffeomorphAt_inl x, Manifold.Orientation.preserves_inl oA oB⟩,
    fun x => isLocalDiffeomorphAt_inr x, Manifold.Orientation.preserves_inr oA oB⟩

/-- The disjoint union does not depend on the order of its two pieces. -/
theorem isDisjointUnion_symm (h : IsDisjointUnion I oA oB oX j₁ j₂) :
    IsDisjointUnion I oB oA oX j₂ j₁ :=
  ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩

/-- The disjoint union of `A` and of a manifold without points is `A`: the first map is an
orientation-preserving diffeomorphism. -/
theorem isDisjointUnion_iff_of_isEmpty [IsEmpty B] :
    IsDisjointUnion I oA oB oX j₁ j₂ ↔
      Bijective j₁ ∧ IsLocalDiffeomorph I I ∞ j₁ ∧ oA.Preserves oX j₁ := by
  have h2 : range j₂ = ∅ := range_eq_empty j₂
  have hc : IsCompl (range j₁) (range j₂) ↔ Surjective j₁ := by
    rw [h2, ← range_eq_univ]
    exact ⟨fun h => eq_top_of_isCompl_bot h, fun h => h ▸ isCompl_top_bot⟩
  unfold IsDisjointUnion
  rw [hc]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2.2.1⟩,
    fun h => ⟨⟨h.1.1, injective_of_subsingleton j₂⟩, h.1.2, h.2, fun x => isEmptyElim x,
      Manifold.Orientation.preserves_of_isEmpty oB oX j₂⟩⟩

/-- Manifolds without points: the manifold without points is the disjoint union of two manifolds
without points. -/
theorem isDisjointUnion_of_isEmpty [IsEmpty X] : IsDisjointUnion I oA oB oX j₁ j₂ :=
  haveI : IsEmpty B := ⟨fun b => isEmptyElim (j₂ b)⟩
  isDisjointUnion_iff_of_isEmpty.2
    ⟨⟨fun a => isEmptyElim (j₁ a), fun x => isEmptyElim x⟩, fun a => isEmptyElim (j₁ a),
      fun a => isEmptyElim (j₁ a)⟩

/-- Two copies of a manifold folded onto it do not make a disjoint union: the two pieces
overlap. -/
theorem not_isDisjointUnion_id_id [Nonempty A] (o : Manifold.Orientation I A) :
    ¬ IsDisjointUnion I o o o id id := fun h =>
  (Nonempty.elim ‹Nonempty A›) fun a =>
    Set.disjoint_iff_forall_ne.1 h.2.1.disjoint (mem_range_self a) (mem_range_self a) rfl

/-- Two of three pieces do not make the disjoint union of the three: the two pieces must cover
the manifold. -/
theorem not_isDisjointUnion_of_three {C : Type} [TopologicalSpace C] [ChartedSpace H C]
    [IsManifold I 1 C] [Nonempty C] (oA : Manifold.Orientation I A)
    (oB : Manifold.Orientation I B) (oC : Manifold.Orientation I C) :
    ¬ IsDisjointUnion I oA oB ((oA.sum oB).sum oC) (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨(a | b), hx⟩ := (isDisjointUnion_iff.1 h).1.2 (Sum.inr c)
  · exact Sum.inl_ne_inr hx
  · exact Sum.inl_ne_inr hx

/-- The disjoint union with the opposite orientation is not the disjoint union: the two maps
must preserve the orientations. -/
theorem not_isDisjointUnion_neg [Nonempty A] (oA : Manifold.Orientation I A)
    (oB : Manifold.Orientation I B) :
    ¬ IsDisjointUnion I oA oB (-(oA.sum oB)) Sum.inl Sum.inr := fun h =>
  (Nonempty.elim ‹Nonempty A›) fun a =>
    (Manifold.Orientation.preserves_inl oA oB a).not_neg (h.2.2.1.2 a)

/-- A disjoint union of two manifolds which both have a point is not connected. -/
theorem not_connectedSpace_of_isDisjointUnion [Nonempty A] [Nonempty B]
    (h : IsDisjointUnion I oA oB oX j₁ j₂) : ¬ ConnectedSpace X := by
  intro hX
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have ho1 : IsOpen (range j₁) := IsLocalDiffeomorph.isOpen_range h.2.2.1.1
  have ho2 : IsOpen (range j₂) := IsLocalDiffeomorph.isOpen_range h.2.2.2.1
  have hcl : IsClosed (range j₁) := by
    rw [← isOpen_compl_iff, h.2.1.compl_eq]
    exact ho2
  rcases isClopen_iff.1 ⟨hcl, ho1⟩ with h0 | h1
  · exact (h0 ▸ mem_range_self a : j₁ a ∈ (∅ : Set X))
  · have : j₂ b ∈ range j₁ := h1 ▸ mem_univ _
    exact Set.disjoint_iff_forall_ne.1 h.2.1.disjoint this (mem_range_self b) rfl

/-- A map out of a disjoint union is given by its values on the two pieces, and is determined by
them. -/
theorem existsUnique_desc_of_isDisjointUnion (h : IsDisjointUnion I oA oB oX j₁ j₂) {Y : Type}
    (g₁ : A → Y) (g₂ : B → Y) :
    ∃! Φ : X → Y, (∀ a, Φ (j₁ a) = g₁ a) ∧ ∀ b, Φ (j₂ b) = g₂ b := by
  have hbij := (isDisjointUnion_iff.1 h).1
  let e := Equiv.ofBijective _ hbij
  have he1 : ∀ a, e.symm (j₁ a) = Sum.inl a := fun a => e.symm_apply_eq.2 rfl
  have he2 : ∀ b, e.symm (j₂ b) = Sum.inr b := fun b => e.symm_apply_eq.2 rfl
  refine ⟨Sum.elim g₁ g₂ ∘ e.symm, ⟨fun a => by simp [he1], fun b => by simp [he2]⟩, ?_⟩
  rintro Φ ⟨h1, h2⟩
  funext x
  obtain ⟨(a | b), rfl⟩ := hbij.2 x
  · simpa [he1] using h1 a
  · simpa [he2] using h2 b

/-- The disjoint union is determined up to a unique diffeomorphism: if `X` and `X'` are both
the disjoint union of `A` and `B`, exactly one diffeomorphism from `X` onto `X'` is compatible
with the inclusions of `A` and `B`. -/
theorem existsUnique_diffeomorph_of_isDisjointUnion {X' : Type} [TopologicalSpace X']
    [ChartedSpace H X'] [IsManifold I 1 X'] {oX' : Manifold.Orientation I X'} {j₁' : A → X'}
    {j₂' : B → X'} (h : IsDisjointUnion I oA oB oX j₁ j₂)
    (h' : IsDisjointUnion I oA oB oX' j₁' j₂') :
    ∃! Φ : X ≃ₘ^∞⟮I, I⟯ X', (∀ a, Φ (j₁ a) = j₁' a) ∧ ∀ b, Φ (j₂ b) = j₂' b := by
  obtain ⟨hb, hl, -⟩ := isDisjointUnion_iff.1 h
  obtain ⟨hb', hl', -⟩ := isDisjointUnion_iff.1 h'
  let e := hl.diffeomorphOfBijective hb
  let e' := hl'.diffeomorphOfBijective hb'
  have he₁ : ∀ a, e.symm (j₁ a) = Sum.inl a := fun a => e.toEquiv.symm_apply_eq.2 rfl
  have he₂ : ∀ b, e.symm (j₂ b) = Sum.inr b := fun b => e.toEquiv.symm_apply_eq.2 rfl
  refine ⟨e.symm.trans e', ⟨fun a => ?_, fun b => ?_⟩, ?_⟩
  · change e' (e.symm (j₁ a)) = j₁' a
    rw [he₁]
    rfl
  · change e' (e.symm (j₂ b)) = j₂' b
    rw [he₂]
    rfl
  · rintro Φ ⟨h1, h2⟩
    refine Diffeomorph.ext fun x => ?_
    obtain ⟨(a | b), rfl⟩ := hb.2 x
    · change Φ (j₁ a) = e' (e.symm (j₁ a))
      rw [he₁, h1]
      rfl
    · change Φ (j₂ b) = e' (e.symm (j₂ b))
      rw [he₂, h2]
      rfl

end DisjointUnion

/-! ### Disjoint unions of objects, of 1-morphisms and of representatives -/

section Cells

open CSig

variable {A B A' B' A'' B'' : CSig.Obj}

/-- An object which is the disjoint union of two objects which both have a point has a
disconnected bounding surface: two circles are bounded by two discs, never by an annulus. -/
theorem not_connectedSpace_bounding_of_isDisjointUnion {C : CSig.Obj}
    [Nonempty A.manifold.carrier] [Nonempty B.manifold.carrier]
    {s₁ : A.bounding.carrier → C.bounding.carrier} {s₂ : B.bounding.carrier → C.bounding.carrier}
    (h : A.IsDisjointUnion B C s₁ s₂) : ¬ ConnectedSpace C.bounding.carrier :=
  haveI : Nonempty A.bounding.carrier := (‹Nonempty A.manifold.carrier›).map A.bounding.outEnd
  haveI : Nonempty B.bounding.carrier := (‹Nonempty B.manifold.carrier›).map B.bounding.outEnd
  not_connectedSpace_of_isDisjointUnion h.1

/-- In a disjoint union of objects, over the disjoint union of the two 1-manifolds, the boundary
of the bounding surface is made of the boundaries of the bounding surfaces of the two pieces. -/
theorem range_outEnd_of_isDisjointUnion {C : CSig.Obj}
    (hC : C.manifold = A.manifold.sum B.manifold)
    {s₁ : A.bounding.carrier → C.bounding.carrier} {s₂ : B.bounding.carrier → C.bounding.carrier}
    (h : A.IsDisjointUnion B C s₁ s₂) :
    range C.bounding.outEnd =
      range (s₁ ∘ A.bounding.outEnd) ∪ range (s₂ ∘ B.bounding.outEnd) := by
  obtain ⟨-, ι₁, ι₂, h1, h2, e1, e2⟩ := h
  obtain ⟨M, F, hF⟩ := C
  dsimp only at hC
  subst hC
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  ext w
  constructor
  · rintro ⟨(x | y), rfl⟩
    · exact Or.inl ⟨x, (e1 _ x).symm⟩
    · exact Or.inr ⟨y, (e2 _ y).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨Sum.inl x, e1 _ x⟩
    · exact ⟨Sum.inr y, e2 _ y⟩

/-- Every 1-morphism is the disjoint union of itself and of a 1-morphism without points: the
disjoint union with the empty surface changes nothing. -/
theorem hom_isDisjointUnion_of_isEmpty (f : CSig.Hom A B) (g : CSig.Hom A' B')
    [IsEmpty g.closed.carrier]
    (s₂ : A'.bounding.carrier → A.bounding.carrier)
    (t₂ : B'.bounding.carrier → B.bounding.carrier)
    (j₂ : g.bordism.carrier → f.bordism.carrier) (k₂ : g.bounding.carrier → f.bounding.carrier) :
    f.IsDisjointUnion g f id s₂ id t₂ id j₂ id k₂ :=
  haveI := g.isEmpty_bounding
  haveI := g.isEmpty_bordism
  haveI := g.isEmpty_bounding_source
  haveI := g.isEmpty_bounding_target
  ⟨⟨isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩,
    isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩⟩,
    isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩,
    isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩,
    fun _ _ => rfl, fun _ q => isEmptyElim q, fun _ _ => rfl, fun _ q => isEmptyElim q,
    fun _ _ => rfl, fun _ q => isEmptyElim q,
    ⟨fun t a c hc => by
        obtain rfl : c = a := (Prod.ext_iff.1 (A.bounding.injective_outCollar hc)).2
        rfl,
      fun _ a => isEmptyElim (A'.bounding.outEnd a)⟩,
    fun t b c hc => by
      obtain rfl : c = b := (Prod.ext_iff.1 (B.bounding.injective_outCollar hc)).2
      rfl,
    fun _ b => isEmptyElim (B'.bounding.outEnd b)⟩

/-- Two disjoint tori with two disjoint solid tori are the disjoint union of two copies of the
torus with the solid torus, by the inclusions of the summands. -/
theorem isDisjointUnion_homSum [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
    [IsEmpty A'.manifold.carrier] [IsEmpty B'.manifold.carrier] [IsEmpty A''.manifold.carrier]
    [IsEmpty B''.manifold.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier) :
    (SolidTorus.hom A B).IsDisjointUnion (SolidTorus.hom A' B') (SolidTorus.homSum A'' B'')
      s₁ s₂ t₁ t₂ Sum.inl Sum.inr Sum.inl Sum.inr :=
  haveI := A.isEmpty_bounding
  haveI := A'.isEmpty_bounding
  haveI := A''.isEmpty_bounding
  haveI := B.isEmpty_bounding
  haveI := B'.isEmpty_bounding
  haveI := B''.isEmpty_bounding
  ⟨⟨isDisjointUnion_of_isEmpty, isDisjointUnion_of_isEmpty⟩, isDisjointUnion_inl_inr _ _,
    isDisjointUnion_inl_inr _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ p => isEmptyElim p,
    fun _ q => isEmptyElim q, fun _ p => isEmptyElim p, fun _ q => isEmptyElim q,
    ⟨fun _ a => isEmptyElim a, fun _ a => isEmptyElim a⟩, fun _ b => isEmptyElim b,
    fun _ b => isEmptyElim b⟩

/-- Two disjoint tori with two disjoint solid tori are not the disjoint union of two copies of
the torus with the solid torus when the two solid tori are exchanged: each torus is the
boundary of its own solid torus. -/
theorem not_isDisjointUnion_homSum_swap [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
    [IsEmpty A'.manifold.carrier] [IsEmpty B'.manifold.carrier] [IsEmpty A''.manifold.carrier]
    [IsEmpty B''.manifold.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier) :
    ¬ (SolidTorus.hom A B).IsDisjointUnion (SolidTorus.hom A' B') (SolidTorus.homSum A'' B'')
      s₁ s₂ t₁ t₂ Sum.inl Sum.inr Sum.inr Sum.inl := fun hd =>
  Sum.inl_ne_inr (hd.2.2.2.1 (Manifold.halfLineMk 0) (Manifold.TorusOverHalfSpace.mk 1 1))

/-- In a disjoint union of 1-morphisms the surface of each piece lies in the boundary of its own
piece of the bounding 3-manifold: the two bounding 3-manifolds are not exchanged. -/
theorem boundaryIncl_mem_range_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    (∀ p, h.boundaryIncl (h.inclBordism (j₁ p)) ∈ range k₁) ∧
      ∀ q, h.boundaryIncl (h.inclBordism (j₂ q)) ∈ range k₂ :=
  ⟨fun p => ⟨_, (hd.2.2.2.1 _ p).symm⟩, fun q => ⟨_, (hd.2.2.2.2.1 _ q).symm⟩⟩

/-- In a disjoint union of 1-morphisms the inclusions of the surfaces are determined by the
inclusions of the bounding 3-manifolds: each surface lies in the boundary of its own bounding
3-manifold in one way only.  So the inclusions of the surfaces need not be named. -/
theorem surface_incl_unique_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ j₁' : f.bordism.carrier → h.bordism.carrier}
    {j₂ j₂' : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂)
    (hd' : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁' j₂' k₁ k₂) : j₁ = j₁' ∧ j₂ = j₂' := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, -, hS⟩ := h.isClosedUp
  have hinj : Injective fun q => h.boundaryIncl (h.inclBordism q) := by
    intro q q' hq
    have h1 : h.inclBordism q = h.inclBordism q' :=
      (Prod.ext_iff.1 (h.bounding.injective_targetCollar hq)).2
    rw [hS] at h1
    exact h₁.injective_right (h₂.injective_left h1)
  exact ⟨funext fun p => hinj ((hd.2.2.2.1 _ p).trans (hd'.2.2.2.1 _ p).symm),
    funext fun q => hinj ((hd.2.2.2.2.1 _ q).trans (hd'.2.2.2.2.1 _ q).symm)⟩

/-- The three pieces of the closed-up surface of a 1-morphism, the bounding surface of its
source, its surface and the bounding surface of its target, lie injectively in the boundary of
its bounding 3-manifold. -/
theorem injective_boundaryIncl_pieces (h : CSig.Hom A B) :
    (Injective fun p => h.boundaryIncl (h.inclIn p)) ∧
      (Injective fun p => h.boundaryIncl (h.inclBordism p)) ∧
      Injective fun p => h.boundaryIncl (h.inclOut p) := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, hI, hS⟩ := h.isClosedUp
  have hb : Injective h.boundaryIncl := fun q q' hq =>
    (Prod.ext_iff.1 (h.bounding.injective_targetCollar hq)).2
  refine ⟨fun q q' hq => ?_, fun q q' hq => ?_, fun q q' hq => h₂.injective_right (hb hq)⟩
  · have h1 : h.inclIn q = h.inclIn q' := hb hq
    rw [hI] at h1
    exact h₁.injective_left (h₂.injective_left h1)
  · have h1 : h.inclBordism q = h.inclBordism q' := hb hq
    rw [hS] at h1
    exact h₁.injective_right (h₂.injective_left h1)

/-- In a disjoint union of 1-morphisms the inclusions of the bounding surfaces of the sources
and of the targets are determined by the inclusions of the bounding 3-manifolds: each bounding
surface lies in the boundary of its own bounding 3-manifold in one way only. -/
theorem end_incl_unique_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    {s₁ s₁' : A.bounding.carrier → A''.bounding.carrier}
    {s₂ s₂' : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ t₁' : B.bounding.carrier → B''.bounding.carrier}
    {t₂ t₂' : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ j₁' : f.bordism.carrier → h.bordism.carrier}
    {j₂ j₂' : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂)
    (hd' : f.IsDisjointUnion g h s₁' s₂' t₁' t₂' j₁' j₂' k₁ k₂) :
    s₁ = s₁' ∧ s₂ = s₂' ∧ t₁ = t₁' ∧ t₂ = t₂' := by
  obtain ⟨hin, -, hout⟩ := injective_boundaryIncl_pieces h
  obtain ⟨-, -, -, -, -, e₁, e₂, e₃, e₄, -⟩ := hd
  obtain ⟨-, -, -, -, -, e₁', e₂', e₃', e₄', -⟩ := hd'
  exact ⟨funext fun p => hin ((e₁ _ p).trans (e₁' _ p).symm),
    funext fun q => hin ((e₂ _ q).trans (e₂' _ q).symm),
    funext fun p => hout ((e₃ _ p).trans (e₃' _ p).symm),
    funext fun q => hout ((e₄ _ q).trans (e₄' _ q).symm)⟩

/-- In a disjoint union of 1-morphisms the bounding surfaces of the source and of the target of
each piece lie in the boundary of its own piece of the bounding 3-manifold. -/
theorem boundaryIncl_ends_mem_range_of_hom_isDisjointUnion {f : CSig.Hom A B}
    {g : CSig.Hom A' B'} {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    ((∀ p, h.boundaryIncl (h.inclIn (s₁ p)) ∈ range k₁) ∧
        ∀ q, h.boundaryIncl (h.inclIn (s₂ q)) ∈ range k₂) ∧
      (∀ p, h.boundaryIncl (h.inclOut (t₁ p)) ∈ range k₁) ∧
        ∀ q, h.boundaryIncl (h.inclOut (t₂ q)) ∈ range k₂ := by
  obtain ⟨-, -, -, -, -, e₁, e₂, e₃, e₄, -⟩ := hd
  exact ⟨⟨fun p => ⟨_, (e₁ _ p).symm⟩, fun q => ⟨_, (e₂ _ q).symm⟩⟩,
    fun p => ⟨_, (e₃ _ p).symm⟩, fun q => ⟨_, (e₄ _ q).symm⟩⟩

/-- The bounding surfaces of the ends of the two pieces of a disjoint union of 1-morphisms
cannot be interchanged.  If `h` is the disjoint union of `f` and `g`, both from `A` to `B`, and
the bounding surface of `A`, or that of `B`, has a point, then `h` is not their disjoint union
when the inclusions of the two bounding surfaces of the sources, or those of the targets, are
interchanged and the other inclusions are kept. -/
theorem not_hom_isDisjointUnion_swap_ends {f g : CSig.Hom A B} {h : CSig.Hom A'' B''}
    {s₁ s₂ : A.bounding.carrier → A''.bounding.carrier}
    {t₁ t₂ : B.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    (Nonempty A.bounding.carrier → ¬ f.IsDisjointUnion g h s₂ s₁ t₁ t₂ j₁ j₂ k₁ k₂) ∧
      (Nonempty B.bounding.carrier → ¬ f.IsDisjointUnion g h s₁ s₂ t₂ t₁ j₁ j₂ k₁ k₂) := by
  refine ⟨fun ⟨p⟩ hd' => ?_, fun ⟨p⟩ hd' => ?_⟩
  · obtain ⟨e, -⟩ := end_incl_unique_of_hom_isDisjointUnion hd hd'
    exact disjoint_left.1 hd.1.1.2.1.disjoint ⟨p, rfl⟩ ⟨p, congrFun e.symm p⟩
  · obtain ⟨-, -, e, -⟩ := end_incl_unique_of_hom_isDisjointUnion hd hd'
    exact disjoint_left.1 hd.1.2.2.1.disjoint ⟨p, rfl⟩ ⟨p, congrFun e.symm p⟩

/-- The boundary points of the surface of the 1-morphism `h` follow the two pieces `j₁`, `j₂`
of that surface.  Over a point of the 1-manifold of `A''` which lies over `A`, in the bounding
surfaces through `s₁`, the incoming boundary point of the surface of `h` is the image by `j₁`
of that of `f`; over a point which lies over `A'`, through `s₂`, it is the image by `j₂` of
that of `g`.  The same holds for the outgoing boundary points, over the points of the
1-manifold of `B''` which lie over `B`, through `t₁`, and over `B'`, through `t₂`. -/
def EndsFollow (f : CSig.Hom A B) (g : CSig.Hom A' B') (h : CSig.Hom A'' B'')
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : f.bordism.carrier → h.bordism.carrier) (j₂ : g.bordism.carrier → h.bordism.carrier) :
    Prop :=
  ((∀ (a : A.manifold.carrier) (c : A''.manifold.carrier),
      A''.bounding.outEnd c = s₁ (A.bounding.outEnd a) →
        h.bordism.inEnd c = j₁ (f.bordism.inEnd a)) ∧
    ∀ (a : A'.manifold.carrier) (c : A''.manifold.carrier),
      A''.bounding.outEnd c = s₂ (A'.bounding.outEnd a) →
        h.bordism.inEnd c = j₂ (g.bordism.inEnd a)) ∧
  (∀ (b : B.manifold.carrier) (c : B''.manifold.carrier),
      B''.bounding.outEnd c = t₁ (B.bounding.outEnd b) →
        h.bordism.outEnd c = j₁ (f.bordism.outEnd b)) ∧
    ∀ (b : B'.manifold.carrier) (c : B''.manifold.carrier),
      B''.bounding.outEnd c = t₂ (B'.bounding.outEnd b) →
        h.bordism.outEnd c = j₂ (g.bordism.outEnd b)

/-- In a disjoint union of 1-morphisms the boundary of the surface follows the pieces: the
incoming and the outgoing boundary points of the surface of the union over the first object
are those of the surface of `f`, and over the second object those of the surface of `g`.  So
the inclusions of the surfaces match their boundaries as the inclusions of the bounding
surfaces of the objects match theirs. -/
theorem endsFollow_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    EndsFollow f g h s₁ s₂ t₁ t₂ j₁ j₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨e₁, e₂⟩, e₃, e₄⟩ := hd
  exact ⟨⟨e₁ _, e₂ _⟩, e₃ _, e₄ _⟩

/-- The 1-manifold of `C` is covered by those of `A` and `A'`: every point of the 1-manifold of
`C` lies, in the bounding surfaces, over a point of the 1-manifold of `A`, through `s₁`, or
over a point of the 1-manifold of `A'`, through `s₂`. -/
def EndsCovered (A A' C : CSig.Obj) (s₁ : A.bounding.carrier → C.bounding.carrier)
    (s₂ : A'.bounding.carrier → C.bounding.carrier) : Prop :=
  ∀ c : C.manifold.carrier, (∃ a, C.bounding.outEnd c = s₁ (A.bounding.outEnd a)) ∨
    ∃ a', C.bounding.outEnd c = s₂ (A'.bounding.outEnd a')

/-- In a disjoint union of 1-morphisms the 1-manifolds of the ends are disjoint unions as well:
the 1-manifold of the source of the union is covered by those of the sources of the two pieces,
and the 1-manifold of its target by those of their targets.  The inclusions of the bounding
surfaces carry boundary to boundary. -/
theorem endsCovered_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    EndsCovered A A' A'' s₁ s₂ ∧ EndsCovered B B' B'' t₁ t₂ := by
  have aux : ∀ {Y : CSig.Obj} (p : Y.bounding.carrier),
      p ∈ (𝓡∂ (1 + 1)).boundary Y.bounding.carrier → ∃ a, p = Y.bounding.outEnd a := by
    intro Y p hp
    rw [Y.bounding.boundary_eq] at hp
    rcases hp with ⟨q, -, -⟩ | ⟨q, hq, rfl⟩
    · exact isEmptyElim q.2
    · exact ⟨q.2, by rw [Manifold.eq_halfLineMk_zero_prod hq]; rfl⟩
  have key : ∀ {X X' X'' : CSig.Obj} {u₁ : X.bounding.carrier → X''.bounding.carrier}
      {u₂ : X'.bounding.carrier → X''.bounding.carrier},
      BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) X.bounding.orientation X'.bounding.orientation
        X''.bounding.orientation u₁ u₂ → EndsCovered X X' X'' u₁ u₂ := by
    intro X X' X'' u₁ u₂ hu c
    have hc : X''.bounding.outEnd c ∈ (𝓡∂ (1 + 1)).boundary X''.bounding.carrier := by
      rw [X''.bounding.boundary_eq]
      exact Or.inr ⟨(Manifold.halfLineMk 0, c), by simp [Manifold.halfLineMk], rfl⟩
    have hcov : range u₁ ∪ range u₂ = univ := codisjoint_iff.1 hu.2.1.codisjoint
    rcases (hcov.symm ▸ mem_univ _ : X''.bounding.outEnd c ∈ range u₁ ∪ range u₂) with
      ⟨p, hp⟩ | ⟨p, hp⟩
    · have hp' : p ∈ u₁ ⁻¹' (𝓡∂ (1 + 1)).boundary X''.bounding.carrier := by
        rw [mem_preimage, hp]
        exact hc
      rw [IsLocalDiffeomorph.preimage_boundary (by simp) hu.2.2.1.1] at hp'
      obtain ⟨a, rfl⟩ := aux p hp'
      exact Or.inl ⟨a, hp.symm⟩
    · have hp' : p ∈ u₂ ⁻¹' (𝓡∂ (1 + 1)).boundary X''.bounding.carrier := by
        rw [mem_preimage, hp]
        exact hc
      rw [IsLocalDiffeomorph.preimage_boundary (by simp) hu.2.2.2.1] at hp'
      obtain ⟨a, rfl⟩ := aux p hp'
      exact Or.inr ⟨a, hp.symm⟩
  exact ⟨key hd.1.1, key hd.1.2⟩

/-- The 1-morphism `h` is the disjoint union of `f` and `g` by the inclusions `k₁`, `k₂` of
their bounding 3-manifolds, for some inclusions of their surfaces and of the bounding surfaces
of their sources and targets. -/
def IsUnionAlong (f : CSig.Hom A B) (g : CSig.Hom A' B') (h : CSig.Hom A'' B'')
    (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) : Prop :=
  ∃ s₁ s₂ t₁ t₂ j₁ j₂, f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂

/-- The disjoint union of two 1-morphisms is determined by them up to a unique diffeomorphism.
If `h` and `h'` are both the disjoint union of `f` and `g`, by the inclusions `k₁`, `k₂` and
`k₁'`, `k₂'` of the bounding 3-manifolds, exactly one diffeomorphism from the bounding
3-manifold of `h` onto that of `h'` is compatible with these inclusions. -/
theorem existsUnique_diffeomorph_of_hom_isDisjointUnion {C D : CSig.Obj} {f : CSig.Hom A B}
    {g : CSig.Hom A' B'} {h : CSig.Hom A'' B''} {h' : CSig.Hom C D}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {k₁' : f.bounding.carrier → h'.bounding.carrier}
    {k₂' : g.bounding.carrier → h'.bounding.carrier}
    (hd : IsUnionAlong f g h k₁ k₂) (hd' : IsUnionAlong f g h' k₁' k₂') :
    ∃! Φ : h.bounding.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        h'.bounding.carrier, (∀ a, Φ (k₁ a) = k₁' a) ∧ ∀ b, Φ (k₂ b) = k₂' b := by
  obtain ⟨s₁, s₂, t₁, t₂, j₁, j₂, hd⟩ := hd
  obtain ⟨s₁', s₂', t₁', t₂', j₁', j₂', hd'⟩ := hd'
  exact existsUnique_diffeomorph_of_isDisjointUnion hd.2.2.1 hd'.2.2.1

/-- A 1-morphism is the disjoint union of itself and of another, its bounding 3-manifold being
included by the identity, only when the bounding surfaces of its source and of its target and
its surface are included by the identity as well: the bounding surface of the source turned by
a diffeomorphism other than the identity does not give a disjoint union. -/
theorem eq_id_of_hom_isDisjointUnion_self {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {s₁ : A.bounding.carrier → A.bounding.carrier} {s₂ : A'.bounding.carrier → A.bounding.carrier}
    {t₁ : B.bounding.carrier → B.bounding.carrier} {t₂ : B'.bounding.carrier → B.bounding.carrier}
    {j₁ : f.bordism.carrier → f.bordism.carrier} {j₂ : g.bordism.carrier → f.bordism.carrier}
    {k₂ : g.bounding.carrier → f.bounding.carrier}
    (hd : f.IsDisjointUnion g f s₁ s₂ t₁ t₂ j₁ j₂ id k₂) : s₁ = id ∧ t₁ = id ∧ j₁ = id := by
  obtain ⟨hin, hS, hout⟩ := injective_boundaryIncl_pieces f
  obtain ⟨-, -, -, e₀, -, e₁, -, e₃, -⟩ := hd
  exact ⟨funext fun p => hin (e₁ _ p), funext fun p => hout (e₃ _ p),
    funext fun p => hS (e₀ _ p)⟩

/-- The disjoint union of two 1-morphisms does not depend on their order. -/
theorem hom_isDisjointUnion_symm {f : CSig.Hom A B} {g : CSig.Hom A' B'} {h : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) :
    g.IsDisjointUnion f h s₂ s₁ t₂ t₁ j₂ j₁ k₂ k₁ := by
  obtain ⟨⟨hs, ht⟩, hj, hk, h1, h2, h3, h4, h5, h6, ⟨c1, c2⟩, c3, c4⟩ := hd
  exact ⟨⟨isDisjointUnion_symm hs, isDisjointUnion_symm ht⟩, isDisjointUnion_symm hj,
    isDisjointUnion_symm hk, h2, h1, h4, h3, h6, h5, ⟨c2, c1⟩, c4, c3⟩

/-- A 1-morphism with a connected bounding 3-manifold is not the disjoint union of two
1-morphisms whose bounding 3-manifolds both have a point. -/
theorem not_connectedSpace_bounding_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''}
    [Nonempty f.bounding.carrier] [Nonempty g.bounding.carrier]
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) : ¬ ConnectedSpace h.bounding.carrier :=
  not_connectedSpace_of_isDisjointUnion hd.2.2.1

/-- Any two objects have a disjoint union: the disjoint union of their 1-manifolds, bounded by
the disjoint union of their bounding surfaces, with the collars of both. -/
theorem isDisjointUnion_objSum (A B : CSig.Obj) :
    A.IsDisjointUnion B (A.sum B) Sum.inl Sum.inr :=
  ⟨isDisjointUnion_inl_inr _ _, Sum.inl, Sum.inr, HEq.rfl, HEq.rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Any two 1-morphisms have a disjoint union, over the disjoint unions of their ends: the
surfaces and the bounding 3-manifolds side by side, with the collars of both, by the inclusions
of the summands. -/
theorem hom_isDisjointUnion_sum (f : CSig.Hom A B) (g : CSig.Hom A' B') :
    f.IsDisjointUnion g (f.sum g) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl
      Sum.inr := by
  refine ⟨⟨isDisjointUnion_inl_inr _ _, isDisjointUnion_inl_inr _ _⟩,
    isDisjointUnion_inl_inr _ _, isDisjointUnion_inl_inr _ _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro t a (c | c) hc
    · obtain rfl : c = a :=
        (Prod.ext_iff.1 (A.bounding.injective_outCollar (Sum.inl_injective hc))).2
      rfl
    · exact absurd hc Sum.inr_ne_inl
  · rintro t a (c | c) hc
    · exact absurd hc Sum.inl_ne_inr
    · obtain rfl : c = a :=
        (Prod.ext_iff.1 (A'.bounding.injective_outCollar (Sum.inr_injective hc))).2
      rfl
  · rintro t b (c | c) hc
    · obtain rfl : c = b :=
        (Prod.ext_iff.1 (B.bounding.injective_outCollar (Sum.inl_injective hc))).2
      rfl
    · exact absurd hc Sum.inr_ne_inl
  · rintro t b (c | c) hc
    · exact absurd hc Sum.inl_ne_inr
    · obtain rfl : c = b :=
        (Prod.ext_iff.1 (B'.bounding.injective_outCollar (Sum.inr_injective hc))).2
      rfl

/-- The maps from the surface of the 1-morphism `f` to that of the 1-morphism `h`. -/
abbrev SurfaceMap (f : CSig.Hom A B) (h : CSig.Hom A'' B'') : Type :=
  f.bordism.carrier → h.bordism.carrier

/-- The maps from the bounding 3-manifold of the 1-morphism `f` to that of the 1-morphism `h`. -/
abbrev BoundingMap (f : CSig.Hom A B) (h : CSig.Hom A'' B'') : Type :=
  f.bounding.carrier → h.bounding.carrier

/-- The map `Φ` carries both collars of the surface of `h` to those of the surface of `h'`, and
the map `Ψ` carries the collar of the bounding 3-manifold of `h` along its surface to that
of `h'`. -/
def CarriesCollars (h h' : CSig.Hom A B) (Φ : SurfaceMap h h') (Ψ : BoundingMap h h') : Prop :=
  (∀ t c, Φ (h.bordism.inCollar (t, c)) = h'.bordism.inCollar (t, c)) ∧
    (∀ t c, Φ (h.bordism.outCollar (t, c)) = h'.bordism.outCollar (t, c)) ∧
    ∀ t p, Ψ (h.bounding.targetCollar (t, h.inclBordism p)) =
      h'.bounding.targetCollar (t, h'.inclBordism (Φ p))

/-- The boundary identifications of a disjoint union of 1-morphisms are those of its pieces,
collars included.  If `h` and `h'` are both the disjoint union of `f` and `g`, with the same
inclusions of the bounding surfaces of the ends, the maps of surfaces and of bounding
3-manifolds compatible with the inclusions carry both collars of the surface of `h` to those of
`h'`, and the collar of its bounding 3-manifold along the surface to that of `h'`. -/
theorem collars_eq_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : SurfaceMap f h} {j₂ : SurfaceMap g h} {k₁ : BoundingMap f h} {k₂ : BoundingMap g h}
    {j₁' : SurfaceMap f h'} {j₂' : SurfaceMap g h'} {k₁' : BoundingMap f h'}
    {k₂' : BoundingMap g h'}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂)
    (hd' : f.IsDisjointUnion g h' s₁ s₂ t₁ t₂ j₁' j₂' k₁' k₂')
    {Φ : SurfaceMap h h'} {Ψ : BoundingMap h h'}
    (hΦ : (∀ p, Φ (j₁ p) = j₁' p) ∧ ∀ q, Φ (j₂ q) = j₂' q)
    (hΨ : (∀ p, Ψ (k₁ p) = k₁' p) ∧ ∀ q, Ψ (k₂ q) = k₂' q) : CarriesCollars h h' Φ Ψ := by
  obtain ⟨hA, hB⟩ := endsCovered_of_hom_isDisjointUnion hd
  obtain ⟨-, hj, -, e₁, e₂, -, -, -, -, ⟨c₁, c₂⟩, c₃, c₄⟩ := hd
  obtain ⟨-, -, -, e₁', e₂', -, -, -, -, ⟨c₁', c₂'⟩, c₃', c₄'⟩ := hd'
  refine ⟨fun t c => ?_, fun t c => ?_, fun t p => ?_⟩
  · rcases hA c with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [c₁ t a c ha, c₁' t a c ha, hΦ.1]
    · rw [c₂ t a c ha, c₂' t a c ha, hΦ.2]
  · rcases hB c with ⟨b, hb⟩ | ⟨b, hb⟩
    · rw [c₃ t b c hb, c₃' t b c hb, hΦ.1]
    · rw [c₄ t b c hb, c₄' t b c hb, hΦ.2]
  · obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hj).1.2 p
    · simp only [Sum.elim_inl]
      rw [e₁, hΨ.1, hΦ.1, e₁']
    · simp only [Sum.elim_inr]
      rw [e₂, hΨ.2, hΦ.2, e₂']

/-- Over the bounding surfaces of the source and of the target, the map `Ψ` carries the collar of
the bounding 3-manifold of `h` to that of `h'`. -/
def CarriesEndCollars (h h' : CSig.Hom A B) (Ψ : BoundingMap h h') : Prop :=
  (∀ t p, Ψ (h.bounding.targetCollar (t, h.inclIn p)) =
      h'.bounding.targetCollar (t, h'.inclIn p)) ∧
    ∀ t p, Ψ (h.bounding.targetCollar (t, h.inclOut p)) =
      h'.bounding.targetCollar (t, h'.inclOut p)

/-- The collars of the bounding 3-manifolds over the bounding surfaces of the ends are part of a
disjoint union of 1-morphisms.  If `h` and `h'` are both the disjoint union of `f` and `g`, with
the same inclusions of the bounding surfaces of the ends, the map of the bounding 3-manifolds
compatible with the inclusions carries the collar of `h` over these surfaces to that of `h'`, at
every height. -/
theorem endCollars_eq_of_hom_isDisjointUnion {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : SurfaceMap f h} {j₂ : SurfaceMap g h} {k₁ : BoundingMap f h} {k₂ : BoundingMap g h}
    {j₁' : SurfaceMap f h'} {j₂' : SurfaceMap g h'} {k₁' : BoundingMap f h'}
    {k₂' : BoundingMap g h'}
    (hd : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂)
    (hd' : f.IsDisjointUnion g h' s₁ s₂ t₁ t₂ j₁' j₂' k₁' k₂')
    {Ψ : BoundingMap h h'} (hΨ : (∀ p, Ψ (k₁ p) = k₁' p) ∧ ∀ q, Ψ (k₂ q) = k₂' q) :
    CarriesEndCollars h h' Ψ := by
  obtain ⟨⟨hs, ht⟩, -, -, -, -, e₁, e₂, e₃, e₄, -⟩ := hd
  obtain ⟨-, -, -, -, -, e₁', e₂', e₃', e₄', -⟩ := hd'
  refine ⟨fun t p => ?_, fun t p => ?_⟩
  · obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hs).1.2 p
    · simp only [Sum.elim_inl]
      rw [e₁, hΨ.1, e₁']
    · simp only [Sum.elim_inr]
      rw [e₂, hΨ.2, e₂']
  · obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 ht).1.2 p
    · simp only [Sum.elim_inl]
      erw [e₃, hΨ.1, e₃']
    · simp only [Sum.elim_inr]
      erw [e₄, hΨ.2, e₄']

/-- A 1-morphism with a changed collar of its surface is another 1-morphism, not the disjoint
union with nothing of the first: cutting down the incoming collar of the surface of `f`, which
moves no boundary point and nothing near the boundary, does not give the disjoint union of `f`
and of a 1-morphism by the identity maps. -/
theorem not_isDisjointUnion_shrinkInCollar (f : CSig.Hom A B) [Nonempty A.manifold.carrier]
    (g : CSig.Hom A' B') {δ : ℝ} (hδ : 0 < δ)
    (s₂ : A'.bounding.carrier → A.bounding.carrier)
    (t₂ : B'.bounding.carrier → B.bounding.carrier)
    (j₂ : g.bordism.carrier → f.bordism.carrier) (k₂ : g.bounding.carrier → f.bounding.carrier) :
    ¬ f.IsDisjointUnion g (f.shrinkInCollar hδ) id s₂ id t₂ id j₂ id k₂ := by
  rintro ⟨-, -, -, -, -, -, -, -, -, ⟨c₁, -⟩, -⟩
  obtain ⟨x⟩ := ‹Nonempty A.manifold.carrier›
  exact f.shrinkInCollar_bordism_ne hδ x (c₁ (Manifold.halfLineMk δ) x x rfl)

/-- A 1-morphism with a changed collar of its bounding 3-manifold is not the disjoint union with
nothing of the first: the bounding manifold is part of the 1-morphism, with its identification
of the boundary. -/
theorem not_isDisjointUnion_shrinkBounding (f : CSig.Hom A B) [Nonempty f.bordism.carrier]
    (g : CSig.Hom A' B') {δ : ℝ} (hδ : 0 < δ)
    (s₂ : A'.bounding.carrier → A.bounding.carrier)
    (t₂ : B'.bounding.carrier → B.bounding.carrier)
    (j₂ : g.bordism.carrier → f.bordism.carrier) (k₂ : g.bounding.carrier → f.bounding.carrier) :
    ¬ f.IsDisjointUnion g (f.shrinkBounding hδ) id s₂ id t₂ id j₂ id k₂ := by
  rintro ⟨-, -, -, e₁, -⟩
  obtain ⟨p⟩ := ‹Nonempty f.bordism.carrier›
  exact f.shrinkBounding_collar_ne hδ (f.inclBordism p) (e₁ (Manifold.halfLineMk δ) p)

/-- The torus with the solid torus is not the disjoint union of two copies of itself, whatever
the eight inclusions. -/
theorem not_isDisjointUnion_solidTorus [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
    [IsEmpty A'.manifold.carrier] [IsEmpty B'.manifold.carrier] [IsEmpty A''.manifold.carrier]
    [IsEmpty B''.manifold.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : (SolidTorus.hom A B).bordism.carrier → (SolidTorus.hom A'' B'').bordism.carrier)
    (j₂ : (SolidTorus.hom A' B').bordism.carrier → (SolidTorus.hom A'' B'').bordism.carrier)
    (k₁ : (SolidTorus.hom A B).bounding.carrier → (SolidTorus.hom A'' B'').bounding.carrier)
    (k₂ : (SolidTorus.hom A' B').bounding.carrier → (SolidTorus.hom A'' B'').bounding.carrier) :
    ¬ (SolidTorus.hom A B).IsDisjointUnion (SolidTorus.hom A' B') (SolidTorus.hom A'' B'')
      s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂ := fun hd =>
  haveI : Nonempty (SolidTorus.hom A B).bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus.toNonempty
  haveI : Nonempty (SolidTorus.hom A' B').bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus.toNonempty
  not_connectedSpace_bounding_of_hom_isDisjointUnion hd SolidTorus.connectedSpace_solidTorus

/-- The torus with the solid torus is not the disjoint union of two 1-morphisms whose bounding
3-manifolds have no points, whatever the eight inclusions: the two pieces cover the bounding
3-manifold of their disjoint union. -/
theorem not_isDisjointUnion_solidTorus_of_isEmpty [IsEmpty A''.manifold.carrier]
    [IsEmpty B''.manifold.carrier] (f : CSig.Hom A B) (g : CSig.Hom A' B')
    [IsEmpty f.bounding.carrier] [IsEmpty g.bounding.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : f.bordism.carrier → (SolidTorus.hom A'' B'').bordism.carrier)
    (j₂ : g.bordism.carrier → (SolidTorus.hom A'' B'').bordism.carrier)
    (k₁ : f.bounding.carrier → (SolidTorus.hom A'' B'').bounding.carrier)
    (k₂ : g.bounding.carrier → (SolidTorus.hom A'' B'').bounding.carrier) :
    ¬ f.IsDisjointUnion g (SolidTorus.hom A'' B'') s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂ := fun hd => by
  obtain ⟨w⟩ : Nonempty (SolidTorus.hom A'' B'').bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus.toNonempty
  have hcov : range k₁ ∪ range k₂ = univ := codisjoint_iff.1 hd.2.2.1.2.1.codisjoint
  rcases (hcov.symm ▸ mem_univ w : w ∈ range k₁ ∪ range k₂) with ⟨p, -⟩ | ⟨q, -⟩
  · exact isEmptyElim p
  · exact isEmptyElim q

/-- Three 1-morphisms without points: the third is the disjoint union of the two others,
whatever the eight inclusions. -/
theorem hom_isDisjointUnion_of_isEmpty_closed {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {h : CSig.Hom A'' B''} [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier]
    [IsEmpty h.closed.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : f.bordism.carrier → h.bordism.carrier) (j₂ : g.bordism.carrier → h.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) :
    f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂ :=
  haveI := h.isEmpty_bounding
  haveI := h.isEmpty_bordism
  haveI := h.isEmpty_bounding_source
  haveI := h.isEmpty_bounding_target
  ⟨⟨isDisjointUnion_of_isEmpty, isDisjointUnion_of_isEmpty⟩, isDisjointUnion_of_isEmpty,
    isDisjointUnion_of_isEmpty, fun _ p => (f.isEmpty_bordism).elim p,
    fun _ q => (g.isEmpty_bordism).elim q, fun _ p => (f.isEmpty_bounding_source).elim p,
    fun _ q => (g.isEmpty_bounding_source).elim q, fun _ p => (f.isEmpty_bounding_target).elim p,
    fun _ q => (g.isEmpty_bounding_target).elim q,
    ⟨fun _ a => (f.isEmpty_manifold_source).elim a, fun _ a => (g.isEmpty_manifold_source).elim a⟩,
    fun _ b => (f.isEmpty_manifold_target).elim b, fun _ b => (g.isEmpty_manifold_target).elim b⟩

/-- Every representative of a 2-morphism is the disjoint union of itself and of a representative
without points: the disjoint union with the empty 3-manifold changes nothing. -/
theorem twoHom_isDisjointUnion_of_isEmpty {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    (x : CSig.TwoHom f f') (y : CSig.TwoHom g g') [IsEmpty y.closed.carrier]
    (s₂ : A'.bounding.carrier → A.bounding.carrier)
    (t₂ : B'.bounding.carrier → B.bounding.carrier)
    (k₂ : g.bounding.carrier → f.bounding.carrier)
    (l₂ : g'.bounding.carrier → f'.bounding.carrier)
    (j₂ : y.bordism.carrier → x.bordism.carrier) (i₂ : y.bounding.carrier → x.bounding.carrier) :
    x.IsDisjointUnion y x id s₂ id t₂ id k₂ id l₂ id j₂ id i₂ := by
  have hbd : IsEmpty y.bounding.carrier :=
    ⟨fun w => (y.componentwise.1 w).elim fun p _ => isEmptyElim p⟩
  have hbo : IsEmpty y.bordism.carrier := ⟨fun p => isEmptyElim (y.inclBordism p)⟩
  have : IsEmpty g.closed.carrier := ⟨fun p => isEmptyElim (y.inclSource (g.boundaryIncl p))⟩
  have : IsEmpty g'.closed.carrier := ⟨fun p => isEmptyElim (y.inclTarget (g'.boundaryIncl p))⟩
  have hg := g.isEmpty_bordism
  have hg' := g'.isEmpty_bordism
  have hA' : IsEmpty A'.manifold.carrier :=
    ⟨fun a => (g.isEmpty_bounding_source).elim (A'.bounding.outEnd a)⟩
  have hB' : IsEmpty B'.manifold.carrier :=
    ⟨fun b => (g.isEmpty_bounding_target).elim (B'.bounding.outEnd b)⟩
  refine ⟨⟨id, fun q => isEmptyElim q, hom_isDisjointUnion_of_isEmpty f g s₂ t₂ _ k₂,
      fun _ _ => rfl, fun _ q => isEmptyElim q⟩,
    ⟨id, fun q => isEmptyElim q, hom_isDisjointUnion_of_isEmpty f' g' s₂ t₂ _ l₂,
      fun _ _ => rfl, fun _ q => isEmptyElim q⟩,
    isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩,
    fun v u a c hc => ?_, fun _ _ a => isEmptyElim a, fun v u b c hc => ?_,
    fun _ _ b => isEmptyElim b,
    isDisjointUnion_iff_of_isEmpty.2 ⟨bijective_id,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, Manifold.Orientation.Preserves.id _⟩,
    fun _ _ => rfl, fun _ p => isEmptyElim p, fun _ _ => rfl,
    fun _ p => isEmptyElim (y.inclSource p), fun _ _ => rfl,
    fun _ p => isEmptyElim (y.inclTarget p), fun _ _ _ => rfl,
    fun _ u p => isEmptyElim (y.inclIn (u, p)), fun _ _ _ => rfl,
    fun _ u p => isEmptyElim (y.inclOut (u, p))⟩
  · obtain rfl : c = a := (Prod.ext_iff.1 (A.bounding.injective_outCollar hc)).2
    rfl
  · obtain rfl : c = b := (Prod.ext_iff.1 (B.bounding.injective_outCollar hc)).2
    rfl

/-- Two disjoint 3-tori with two disjoint copies of `S¹ × (S¹ × D²)` are the disjoint union of
two copies of the 3-torus with `S¹ × (S¹ × D²)`, by the inclusions of the summands. -/
theorem isDisjointUnion_twoHomSum {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} [IsEmpty f.closed.carrier] [IsEmpty f'.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty g'.closed.carrier] [IsEmpty h.closed.carrier]
    [IsEmpty h'.closed.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) :
    (SolidTorus.twoHom f f').IsDisjointUnion (SolidTorus.twoHom g g') (SolidTorus.twoHomSum h h')
      s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ Sum.inl Sum.inr Sum.inl Sum.inr :=
  ⟨⟨fun p => (f.isEmpty_bordism).elim p, fun q => (g.isEmpty_bordism).elim q,
      hom_isDisjointUnion_of_isEmpty_closed _ _ _ _ _ _ _ _,
      fun _ p => (f.isEmpty_bordism).elim p, fun _ q => (g.isEmpty_bordism).elim q⟩,
    ⟨fun p => (f'.isEmpty_bordism).elim p, fun q => (g'.isEmpty_bordism).elim q,
      hom_isDisjointUnion_of_isEmpty_closed _ _ _ _ _ _ _ _,
      fun _ p => (f'.isEmpty_bordism).elim p, fun _ q => (g'.isEmpty_bordism).elim q⟩,
    isDisjointUnion_inl_inr _ _,
    fun _ _ a => (f.isEmpty_bounding_source).elim (A.bounding.outEnd a),
    fun _ _ a => (g.isEmpty_bounding_source).elim (A'.bounding.outEnd a),
    fun _ _ b => (f.isEmpty_bounding_target).elim (B.bounding.outEnd b),
    fun _ _ b => (g.isEmpty_bounding_target).elim (B'.bounding.outEnd b),
    isDisjointUnion_inl_inr _ _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ p => (f.isEmpty_bounding).elim p, fun _ p => (g.isEmpty_bounding).elim p,
    fun _ p => (f'.isEmpty_bounding).elim p, fun _ p => (g'.isEmpty_bounding).elim p,
    fun _ _ p => (f.isEmpty_bounding_source).elim p,
    fun _ _ p => (g.isEmpty_bounding_source).elim p,
    fun _ _ p => (f.isEmpty_bounding_target).elim p,
    fun _ _ p => (g.isEmpty_bounding_target).elim p⟩

/-- Two disjoint 3-tori with two disjoint copies of `S¹ × (S¹ × D²)` are not the disjoint union
of two copies of the 3-torus with `S¹ × (S¹ × D²)` when the two 4-manifolds are exchanged: each
3-torus is the boundary of its own 4-manifold. -/
theorem not_isDisjointUnion_twoHomSum_swap {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} [IsEmpty f.closed.carrier] [IsEmpty f'.closed.carrier]
    [IsEmpty g.closed.carrier] [IsEmpty g'.closed.carrier] [IsEmpty h.closed.carrier]
    [IsEmpty h'.closed.carrier]
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) :
    ¬ (SolidTorus.twoHom f f').IsDisjointUnion (SolidTorus.twoHom g g')
      (SolidTorus.twoHomSum h h') s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ Sum.inl Sum.inr Sum.inr Sum.inl :=
  fun hd => Sum.inl_ne_inr
    (hd.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk 0)
      ((1 : Circle), Manifold.TorusOverHalfSpace.mk 1 1))

/-- A representative with a changed collar of its bounding 4-manifold is not the disjoint union
with nothing of the first: cutting that collar down moves no boundary point, and does not give
the disjoint union of `x` and of another representative by the identity maps. -/
theorem not_isDisjointUnion_shrinkTwoBounding {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    (x : CSig.TwoHom f f') [Nonempty x.bordism.carrier] (y : CSig.TwoHom g g') {δ : ℝ}
    (hδ : 0 < δ) (s₂ : A'.bounding.carrier → A.bounding.carrier)
    (t₂ : B'.bounding.carrier → B.bounding.carrier)
    (k₂ : g.bounding.carrier → f.bounding.carrier)
    (l₂ : g'.bounding.carrier → f'.bounding.carrier)
    (j₂ : y.bordism.carrier → (x.shrinkBounding hδ).bordism.carrier)
    (i₂ : y.bounding.carrier → (x.shrinkBounding hδ).bounding.carrier) :
    ¬ x.IsDisjointUnion y (x.shrinkBounding hδ) id s₂ id t₂ id k₂ id l₂ id j₂ id i₂ := fun hd => by
  obtain ⟨p⟩ := ‹Nonempty x.bordism.carrier›
  exact x.shrinkBounding_collar_ne hδ (x.inclBordism p)
    (hd.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk δ) p)

/-- In a disjoint union of representatives of 2-morphisms the bordism of each piece lies in the
boundary of its own piece of the bounding 4-manifold: the two bounding 4-manifolds are not
exchanged. -/
theorem boundaryIncl_mem_range_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B}
    {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    range (z.boundaryIncl ∘ z.inclBordism ∘ j₁) ⊆ range i₁ ∧
      range (z.boundaryIncl ∘ z.inclBordism ∘ j₂) ⊆ range i₂ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (hd.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk 0) p).symm⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, (hd.2.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk 0) q).symm⟩

/-- The disjoint union of two representatives of 2-morphisms does not depend on their order. -/
theorem twoHom_isDisjointUnion_symm {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    y.IsDisjointUnion x z s₂ s₁ t₂ t₁ k₂ k₁ l₂ l₁ j₂ j₁ i₂ i₁ := by
  obtain ⟨⟨m₁, m₂, hm, hs1, hs2⟩, ⟨n₁, n₂, hn, ht1, ht2⟩, hj, c1, c2, c3, c4, hi, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10⟩ := hd
  exact ⟨⟨m₂, m₁, hom_isDisjointUnion_symm hm, hs2, hs1⟩,
    ⟨n₂, n₁, hom_isDisjointUnion_symm hn, ht2, ht1⟩, isDisjointUnion_symm hj, c2, c1, c4, c3,
    isDisjointUnion_symm hi, h2, h1, h4, h3, h6, h5, h8, h7, h10, h9⟩

/-- A representative with a connected bounding 4-manifold is not the disjoint union of two
representatives whose bounding 4-manifolds both have a point. -/
theorem not_connectedSpace_bounding_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B}
    {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z : CSig.TwoHom h h'} (p : x.bounding.carrier)
    (q : y.bounding.carrier)
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    ¬ ConnectedSpace z.bounding.carrier :=
  haveI : Nonempty x.bounding.carrier := ⟨p⟩
  haveI : Nonempty y.bounding.carrier := ⟨q⟩
  not_connectedSpace_of_isDisjointUnion hd.2.2.2.2.2.2.2.1

/-- In a disjoint union of representatives of 2-morphisms the sources and the targets are
disjoint unions as well: the bounding 3-manifold of the source of `z` is made of those of the
sources of `x` and `y`, and likewise for the targets. -/
theorem isCompl_range_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    IsCompl (range k₁) (range k₂) ∧ IsCompl (range l₁) (range l₂) := by
  obtain ⟨⟨m₁, m₂, hm, -⟩, ⟨n₁, n₂, hn, -⟩, -⟩ := hd
  exact ⟨hm.2.2.1.2.1, hn.2.2.1.2.1⟩

/-- In a disjoint union of representatives of 2-morphisms the collar of the source face of the
first piece is carried into the collar of the source face of the union: the source face of the
union is the union of the source faces. -/
theorem sourceCollar_range_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    range (j₁ ∘ x.bordism.sourceCollar) ⊆ range z.bordism.sourceCollar := by
  obtain ⟨⟨m₁, m₂, -, hs1, -⟩, -⟩ := hd
  rintro _ ⟨⟨u, p⟩, rfl⟩
  exact ⟨_, hs1 u p⟩

/-- In a disjoint union of representatives of 2-morphisms the collar of the target face of the
second piece is carried into the collar of the target face of the union. -/
theorem targetCollar_range_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    range (j₂ ∘ y.bordism.targetCollar) ⊆ range z.bordism.targetCollar := by
  obtain ⟨-, ⟨n₁, n₂, -, -, ht2⟩, -⟩ := hd
  rintro _ ⟨⟨u, q⟩, rfl⟩
  exact ⟨_, ht2 u q⟩

/-- The collars of the two side faces of the representative `z` follow two pieces `j₁`, `j₂` of
its bordism.  Over a point of the 1-manifold of `A''` which lies over `A`, in the bounding
surfaces through `s₁`, the incoming collar of `z` is in the piece `j₁`; over a point which lies
over `A'`, through `s₂`, it is in the piece `j₂`; and these two collars do not meet.  The same
holds for the outgoing collar over the points of the 1-manifold of `B''` which lie over `B`,
through `t₁`, and over `B'`, through `t₂`. -/
def SideCollarsFollow {h h' : CSig.Hom A'' B''} (z : CSig.TwoHom h h') {X Y : Type}
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : X → z.bordism.carrier) (j₂ : Y → z.bordism.carrier) : Prop :=
  (∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (a : A.manifold.carrier)
      (a' : A'.manifold.carrier) (c c' : A''.manifold.carrier),
      A''.bounding.outEnd c = s₁ (A.bounding.outEnd a) →
      A''.bounding.outEnd c' = s₂ (A'.bounding.outEnd a') →
      z.bordism.inCollar (v, (u, c)) ∈ range j₁ ∧ z.bordism.inCollar (v, (u, c')) ∈ range j₂ ∧
        z.bordism.inCollar (v, (u, c)) ≠ z.bordism.inCollar (v, (u, c'))) ∧
    ∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (b : B.manifold.carrier)
      (b' : B'.manifold.carrier) (c c' : B''.manifold.carrier),
      B''.bounding.outEnd c = t₁ (B.bounding.outEnd b) →
      B''.bounding.outEnd c' = t₂ (B'.bounding.outEnd b') →
      z.bordism.outCollar (v, (u, c)) ∈ range j₁ ∧ z.bordism.outCollar (v, (u, c')) ∈ range j₂ ∧
        z.bordism.outCollar (v, (u, c)) ≠ z.bordism.outCollar (v, (u, c'))

/-- In a disjoint union of representatives of 2-morphisms the collars of the two side faces
follow the pieces: over the first object the incoming and the outgoing collar of the union are
in the part of `x`, over the second object they are in the part of `y`, and the collars over
the two objects do not meet. -/
theorem sideCollarsFollow_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    SideCollarsFollow z s₁ s₂ t₁ t₂ j₁ j₂ := by
  obtain ⟨-, -, hj, hin₁, hin₂, hout₁, hout₂, -⟩ := hd
  have hne : ∀ p q, j₁ p ≠ j₂ q := fun p q =>
    Set.disjoint_iff_forall_ne.1 hj.2.1.disjoint ⟨p, rfl⟩ ⟨q, rfl⟩
  refine ⟨fun v u a a' c c' hc hc' => ?_, fun v u b b' c c' hc hc' => ?_⟩
  · have h₁ := hin₁ v u a c hc
    have h₂ := hin₂ v u a' c' hc'
    exact ⟨⟨_, h₁.symm⟩, ⟨_, h₂.symm⟩, by rw [h₁, h₂]; exact hne _ _⟩
  · have h₁ := hout₁ v u b c hc
    have h₂ := hout₂ v u b' c' hc'
    exact ⟨⟨_, h₁.symm⟩, ⟨_, h₂.symm⟩, by rw [h₁, h₂]; exact hne _ _⟩

/-- Four pieces of the closed-up 3-manifold of the representative `z` lie in the piece `i` of
its bounding 4-manifold: the bounding 3-manifold of the source, along `k`, that of the target,
along `l`, and the cylinders over the bounding surfaces of the two objects, along `s` and
`t`. -/
def PiecesFollow {h h' : CSig.Hom A'' B''} (z : CSig.TwoHom h h') {F F' S T X : Type}
    (k : F → h.bounding.carrier) (l : F' → h'.bounding.carrier) (s : S → A''.bounding.carrier)
    (t : T → B''.bounding.carrier) (i : X → z.bounding.carrier) : Prop :=
  range (z.boundaryIncl ∘ z.inclSource ∘ k) ⊆ range i ∧
    range (z.boundaryIncl ∘ z.inclTarget ∘ l) ⊆ range i ∧
    (∀ (u : Set.Icc (0 : ℝ) 1) (p : S), z.boundaryIncl (z.inclIn (u, s p)) ∈ range i) ∧
    ∀ (u : Set.Icc (0 : ℝ) 1) (p : T), z.boundaryIncl (z.inclOut (u, t p)) ∈ range i

/-- In a disjoint union of representatives of 2-morphisms the pieces of the closed-up
3-manifold of each piece lie in the boundary of its own piece of the bounding 4-manifold: the
bounding 3-manifolds of the source and of the target and the cylinders over the bounding
surfaces of the two objects of `x` lie in the part of `x`, and those of `y` in the part of
`y`. -/
theorem piecesFollow_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    PiecesFollow z k₁ l₁ s₁ t₁ i₁ ∧ PiecesFollow z k₂ l₂ s₂ t₂ i₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs₁, hs₂, ht₁, ht₂, hi₁, hi₂, ho₁, ho₂⟩ := hd
  refine ⟨⟨?_, ?_, fun u p => ⟨_, (hi₁ (Manifold.halfLineMk 0) u p).symm⟩,
      fun u p => ⟨_, (ho₁ (Manifold.halfLineMk 0) u p).symm⟩⟩,
    ?_, ?_, fun u p => ⟨_, (hi₂ (Manifold.halfLineMk 0) u p).symm⟩,
    fun u p => ⟨_, (ho₂ (Manifold.halfLineMk 0) u p).symm⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (hs₁ (Manifold.halfLineMk 0) p).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (ht₁ (Manifold.halfLineMk 0) p).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (hs₂ (Manifold.halfLineMk 0) p).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (ht₂ (Manifold.halfLineMk 0) p).symm⟩

/-- Near the boundary the collars of the surface of the 1-morphism `h` follow the surfaces of
`f` and of `g`.  The 1-morphism `h` is the disjoint union of `f` and `g`, by the inclusions
`k₁`, `k₂` of the bounding 3-manifolds and by inclusions `m₁`, `m₂` of the surfaces such that:
at small depth, over a point of the 1-manifold of `A''` which lies over `A`, in the bounding
surfaces through `s₁`, the incoming collar of the surface of `h` is that of the surface of `f`
followed by `m₁`; over a point which lies over `A'`, through `s₂`, it is that of the surface
of `g` followed by `m₂`; and the same holds for the outgoing collars, over the points of the
1-manifold of `B''` which lie over `B`, through `t₁`, and over `B'`, through `t₂`. -/
def SurfaceCollarsFollow (f : CSig.Hom A B) (g : CSig.Hom A' B') (h : CSig.Hom A'' B'')
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier) :
    Prop :=
  ∃ (m₁ : f.bordism.carrier → h.bordism.carrier) (m₂ : g.bordism.carrier → h.bordism.carrier),
    f.IsDisjointUnion g h s₁ s₂ t₁ t₂ m₁ m₂ k₁ k₂ ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ (v : EuclideanHalfSpace 1) (a : A.manifold.carrier)
        (c : A''.manifold.carrier), v.1 0 < δ →
        A''.bounding.outEnd c = s₁ (A.bounding.outEnd a) →
        h.bordism.inCollar (v, c) = m₁ (f.bordism.inCollar (v, a))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (v : EuclideanHalfSpace 1) (a : A'.manifold.carrier)
        (c : A''.manifold.carrier), v.1 0 < δ →
        A''.bounding.outEnd c = s₂ (A'.bounding.outEnd a) →
        h.bordism.inCollar (v, c) = m₂ (g.bordism.inCollar (v, a))) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (v : EuclideanHalfSpace 1) (b : B.manifold.carrier)
        (c : B''.manifold.carrier), v.1 0 < δ →
        B''.bounding.outEnd c = t₁ (B.bounding.outEnd b) →
        h.bordism.outCollar (v, c) = m₁ (f.bordism.outCollar (v, b))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (v : EuclideanHalfSpace 1) (b : B'.manifold.carrier)
        (c : B''.manifold.carrier), v.1 0 < δ →
        B''.bounding.outEnd c = t₂ (B'.bounding.outEnd b) →
        h.bordism.outCollar (v, c) = m₂ (g.bordism.outCollar (v, b))

/-- In a disjoint union of representatives of 2-morphisms the collars of the surfaces follow
the pieces near the boundary: the source of the union is the disjoint union of the sources of
the two pieces by inclusions of the surfaces which carry, at small depth, the collars of the
surfaces of the two sources to the collars of its surface.  Here the corners of the bordisms fix
them. -/
theorem surfaceCollarsFollow_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B}
    {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    SurfaceCollarsFollow f g h s₁ s₂ t₁ t₂ k₁ k₂ := by
  obtain ⟨⟨m₁, m₂, hh, hs₁, hs₂⟩, -, -, hin₁, hin₂, hout₁, hout₂, -⟩ := hd
  have h0 : ∀ {δ : ℝ}, 0 < δ → (Manifold.halfLineMk 0).1 0 < δ := fun hδ => by
    simpa [Manifold.halfLineMk] using hδ
  obtain ⟨εz, hεz, hz⟩ := z.bordism.exists_sourceCollar_inCollar
  obtain ⟨εz', hεz', hz'⟩ := z.bordism.exists_sourceCollar_outCollar
  obtain ⟨εx, hεx, hx⟩ := x.bordism.exists_sourceCollar_inCollar
  obtain ⟨εx', hεx', hx'⟩ := x.bordism.exists_sourceCollar_outCollar
  obtain ⟨εy, hεy, hy⟩ := y.bordism.exists_sourceCollar_inCollar
  obtain ⟨εy', hεy', hy'⟩ := y.bordism.exists_sourceCollar_outCollar
  refine ⟨m₁, m₂, hh, ⟨⟨min εz εx, lt_min hεz hεx, fun v a c hv hc => ?_⟩,
    ⟨min εz εy, lt_min hεz hεy, fun v a c hv hc => ?_⟩⟩,
    ⟨min εz' εx', lt_min hεz' hεx', fun v b c hv hc => ?_⟩,
    ⟨min εz' εy', lt_min hεz' hεy', fun v b c hv hc => ?_⟩⟩
  · have e1 := hz (Manifold.halfLineMk 0) v c (h0 hεz) (hv.trans_le (min_le_left _ _))
    have e2 := hx (Manifold.halfLineMk 0) v a (h0 hεx) (hv.trans_le (min_le_right _ _))
    have e3 := hin₁ v ((cylinder A.manifold).inCollar (Manifold.halfLineMk 0, a)).1 a c hc
    have e4 := hs₁ (Manifold.halfLineMk 0) (f.bordism.inCollar (v, a))
    exact (Prod.ext_iff.1 (z.bordism.injective_sourceCollar
      (e1.trans (e3.trans ((congrArg j₁ e2.symm).trans e4.symm))))).2
  · have e1 := hz (Manifold.halfLineMk 0) v c (h0 hεz) (hv.trans_le (min_le_left _ _))
    have e2 := hy (Manifold.halfLineMk 0) v a (h0 hεy) (hv.trans_le (min_le_right _ _))
    have e3 := hin₂ v ((cylinder A'.manifold).inCollar (Manifold.halfLineMk 0, a)).1 a c hc
    have e4 := hs₂ (Manifold.halfLineMk 0) (g.bordism.inCollar (v, a))
    exact (Prod.ext_iff.1 (z.bordism.injective_sourceCollar
      (e1.trans (e3.trans ((congrArg j₂ e2.symm).trans e4.symm))))).2
  · have e1 := hz' (Manifold.halfLineMk 0) v c (h0 hεz') (hv.trans_le (min_le_left _ _))
    have e2 := hx' (Manifold.halfLineMk 0) v b (h0 hεx') (hv.trans_le (min_le_right _ _))
    have e3 := hout₁ v ((cylinder B.manifold).inCollar (Manifold.halfLineMk 0, b)).1 b c hc
    have e4 := hs₁ (Manifold.halfLineMk 0) (f.bordism.outCollar (v, b))
    exact (Prod.ext_iff.1 (z.bordism.injective_sourceCollar
      (e1.trans (e3.trans ((congrArg j₁ e2.symm).trans e4.symm))))).2
  · have e1 := hz' (Manifold.halfLineMk 0) v c (h0 hεz') (hv.trans_le (min_le_left _ _))
    have e2 := hy' (Manifold.halfLineMk 0) v b (h0 hεy') (hv.trans_le (min_le_right _ _))
    have e3 := hout₂ v ((cylinder B'.manifold).inCollar (Manifold.halfLineMk 0, b)).1 b c hc
    have e4 := hs₂ (Manifold.halfLineMk 0) (g.bordism.outCollar (v, b))
    exact (Prod.ext_iff.1 (z.bordism.injective_sourceCollar
      (e1.trans (e3.trans ((congrArg j₂ e2.symm).trans e4.symm))))).2

/-- The map `Φ` carries the four collars of the bordism of the representative `z` to those of the
bordism of `z'`. -/
def CarriesFaceCollars {h h' : CSig.Hom A B} (z z' : CSig.TwoHom h h')
    (Φ : z.bordism.carrier → z'.bordism.carrier) : Prop :=
  ((∀ p, Φ (z.bordism.sourceCollar p) = z'.bordism.sourceCollar p) ∧
      ∀ p, Φ (z.bordism.targetCollar p) = z'.bordism.targetCollar p) ∧
    (∀ p, Φ (z.bordism.inCollar p) = z'.bordism.inCollar p) ∧
      ∀ p, Φ (z.bordism.outCollar p) = z'.bordism.outCollar p

/-- The collars of the four faces of the bordism are part of a disjoint union of representatives
of 2-morphisms.  If `z` and `z'` are both the disjoint union of `x` and `y`, with the same
inclusions of the bounding manifolds of the sources, of the targets and of the objects, the map
of the bordisms compatible with the inclusions carries the collars of `z` to those of `z'`, at
every height. -/
theorem faceCollars_eq_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z z' : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : BoundingMap f h} {k₂ : BoundingMap g h} {l₁ : BoundingMap f' h'} {l₂ : BoundingMap g' h'}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x.bordism.carrier → z'.bordism.carrier} {j₂' : y.bordism.carrier → z'.bordism.carrier}
    {i₁' : x.bounding.carrier → z'.bounding.carrier}
    {i₂' : y.bounding.carrier → z'.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂)
    (hd' : x.IsDisjointUnion y z' s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁' j₂' i₁' i₂')
    {Φ : z.bordism.carrier → z'.bordism.carrier}
    (hΦ : (∀ p, Φ (j₁ p) = j₁' p) ∧ ∀ q, Φ (j₂ q) = j₂' q) : CarriesFaceCollars z z' Φ := by
  obtain ⟨⟨m₁, m₂, hm, u₁, u₂⟩, ⟨n₁, n₂, hn, v₁, v₂⟩, -, c₁, c₂, c₃, c₄, -⟩ := hd
  obtain ⟨⟨m₁', m₂', hm', u₁', u₂'⟩, ⟨n₁', n₂', hn', v₁', v₂'⟩, -, c₁', c₂', c₃', c₄', -⟩ := hd'
  obtain ⟨rfl, rfl⟩ := surface_incl_unique_of_hom_isDisjointUnion hm hm'
  obtain ⟨rfl, rfl⟩ := surface_incl_unique_of_hom_isDisjointUnion hn hn'
  obtain ⟨hA, hB⟩ := endsCovered_of_hom_isDisjointUnion hm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, p⟩
    obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hm.2.1).1.2 p
    · simp only [Sum.elim_inl]
      rw [u₁, hΦ.1, u₁']
    · simp only [Sum.elim_inr]
      rw [u₂, hΦ.2, u₂']
  · rintro ⟨u, p⟩
    obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hn.2.1).1.2 p
    · simp only [Sum.elim_inl]
      rw [v₁, hΦ.1, v₁']
    · simp only [Sum.elim_inr]
      rw [v₂, hΦ.2, v₂']
  · rintro ⟨v, u, c⟩
    rcases hA c with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (congrArg Φ (c₁ v u a c ha)).trans ((hΦ.1 _).trans (c₁' v u a c ha).symm)
    · exact (congrArg Φ (c₂ v u a c ha)).trans ((hΦ.2 _).trans (c₂' v u a c ha).symm)
  · rintro ⟨v, u, c⟩
    rcases hB c with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact (congrArg Φ (c₃ v u b c hb)).trans ((hΦ.1 _).trans (c₃' v u b c hb).symm)
    · exact (congrArg Φ (c₄ v u b c hb)).trans ((hΦ.2 _).trans (c₄' v u b c hb).symm)

/-- Over the bounding 3-manifolds of the source and of the target and over the cylinders at the two
ends, the map `Ψ` carries the collar of the bounding 4-manifold of `z` to that of `z'`. -/
def CarriesPieceCollars {h h' : CSig.Hom A B} (z z' : CSig.TwoHom h h')
    (Ψ : z.bounding.carrier → z'.bounding.carrier) : Prop :=
  ((∀ v p, Ψ (z.bounding.collar (v, z.inclSource p)) = z'.bounding.collar (v, z'.inclSource p)) ∧
      ∀ v p, Ψ (z.bounding.collar (v, z.inclTarget p)) =
        z'.bounding.collar (v, z'.inclTarget p)) ∧
    (∀ v p, Ψ (z.bounding.collar (v, z.inclIn p)) = z'.bounding.collar (v, z'.inclIn p)) ∧
      ∀ v p, Ψ (z.bounding.collar (v, z.inclOut p)) = z'.bounding.collar (v, z'.inclOut p)

/-- The collar of the bounding 4-manifold is part of a disjoint union of representatives of
2-morphisms, also away from the bordism.  If `z` and `z'` are both the disjoint union of `x` and
`y`, with the same inclusions of the bounding manifolds of the sources, of the targets and of the
objects, the map of the bounding 4-manifolds compatible with the inclusions carries the collar of
`z` over the four other pieces of the closed-up 3-manifold to that of `z'`, at every height. -/
theorem pieceCollars_eq_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'} {y : CSig.TwoHom g g'}
    {z z' : CSig.TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : BoundingMap f h} {k₂ : BoundingMap g h} {l₁ : BoundingMap f' h'} {l₂ : BoundingMap g' h'}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x.bordism.carrier → z'.bordism.carrier} {j₂' : y.bordism.carrier → z'.bordism.carrier}
    {i₁' : x.bounding.carrier → z'.bounding.carrier}
    {i₂' : y.bounding.carrier → z'.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂)
    (hd' : x.IsDisjointUnion y z' s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁' j₂' i₁' i₂')
    {Ψ : z.bounding.carrier → z'.bounding.carrier}
    (hΨ : (∀ p, Ψ (i₁ p) = i₁' p) ∧ ∀ q, Ψ (i₂ q) = i₂' q) : CarriesPieceCollars z z' Ψ := by
  obtain ⟨⟨-, -, ⟨⟨hs, ht⟩, -, hk, -⟩, -⟩, ⟨-, -, ⟨-, -, hl, -⟩, -⟩, -, -, -, -, -, -, -, -,
    a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂⟩ := hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a₁', a₂', b₁', b₂', c₁', c₂', d₁', d₂'⟩ := hd'
  refine ⟨⟨fun v p => ?_, fun v p => ?_⟩, ?_, ?_⟩
  · obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hk).1.2 p
    · simp only [Sum.elim_inl]
      rw [a₁, hΨ.1, a₁']
    · simp only [Sum.elim_inr]
      rw [a₂, hΨ.2, a₂']
  · obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hl).1.2 p
    · simp only [Sum.elim_inl]
      rw [b₁, hΨ.1, b₁']
    · simp only [Sum.elim_inr]
      rw [b₂, hΨ.2, b₂']
  · rintro v ⟨u, p⟩
    obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 hs).1.2 p
    · exact (congrArg Ψ (c₁ v u q)).trans ((hΨ.1 _).trans (c₁' v u q).symm)
    · exact (congrArg Ψ (c₂ v u q)).trans ((hΨ.2 _).trans (c₂' v u q).symm)
  · rintro v ⟨u, p⟩
    obtain ⟨(q | q), rfl⟩ := (isDisjointUnion_iff.1 ht).1.2 p
    · exact (congrArg Ψ (d₁ v u q)).trans ((hΨ.1 _).trans (d₁' v u q).symm)
    · exact (congrArg Ψ (d₂ v u q)).trans ((hΨ.2 _).trans (d₂' v u q).symm)

/-- A representative whose target has a connected bounding 3-manifold is not the disjoint union
of two representatives whose targets both have a point in their bounding 3-manifolds: the
targets would be set side by side. -/
theorem not_connectedSpace_target_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B}
    {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z : CSig.TwoHom h h'} (p : f'.bounding.carrier)
    (q : g'.bounding.carrier)
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hd : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) :
    ¬ ConnectedSpace h'.bounding.carrier := by
  obtain ⟨-, ⟨n₁, n₂, hn, -⟩, -⟩ := hd
  have : Nonempty f'.bounding.carrier := ⟨p⟩
  have : Nonempty g'.bounding.carrier := ⟨q⟩
  exact not_connectedSpace_bounding_of_hom_isDisjointUnion hn

/-- The representative `z` is the disjoint union of `x` and `y` by the inclusions `i₁`, `i₂`
of their bounding 4-manifolds, for some inclusions of their bordisms and of the bounding
manifolds of their sources, of their targets and of the objects. -/
def IsTwoUnionAlong {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''}
    (x : CSig.TwoHom f f') (y : CSig.TwoHom g g') (z : CSig.TwoHom h h')
    (i₁ : x.bounding.carrier → z.bounding.carrier)
    (i₂ : y.bounding.carrier → z.bounding.carrier) : Prop :=
  ∃ s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂, x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂

/-- The disjoint union of two representatives is determined by them up to a unique
diffeomorphism.  If `z` and `z'` are both the disjoint union of `x` and `y`, by the inclusions
`i₁`, `i₂` and `i₁'`, `i₂'` of the bounding 4-manifolds, exactly one diffeomorphism from the
bounding 4-manifold of `z` onto that of `z'` is compatible with these inclusions. -/
theorem existsUnique_diffeomorph_of_twoHom_isDisjointUnion {f f' : CSig.Hom A B}
    {g g' : CSig.Hom A' B'} {h h' : CSig.Hom A'' B''} {x : CSig.TwoHom f f'}
    {y : CSig.TwoHom g g'} {z z' : CSig.TwoHom h h'}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {i₁' : x.bounding.carrier → z'.bounding.carrier}
    {i₂' : y.bounding.carrier → z'.bounding.carrier}
    (hd : IsTwoUnionAlong x y z i₁ i₂) (hd' : IsTwoUnionAlong x y z' i₁' i₂') :
    ∃! Φ : z.bounding.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))),
        (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯ z'.bounding.carrier,
      (∀ a, Φ (i₁ a) = i₁' a) ∧ ∀ b, Φ (i₂ b) = i₂' b := by
  obtain ⟨s₁, s₂, t₁, t₂, k₁, k₂, l₁, l₂, j₁, j₂, -, -, -, -, -, -, -, hi, -⟩ := hd
  obtain ⟨s₁', s₂', t₁', t₂', k₁', k₂', l₁', l₂', j₁', j₂', -, -, -, -, -, -, -, hi', -⟩ := hd'
  exact existsUnique_diffeomorph_of_isDisjointUnion hi hi'

/-- The 3-torus, a closed 3-manifold between empty surfaces over empty 1-manifolds, with the
4-manifold `S¹ × (S¹ × D²)`. -/
noncomputable def threeTorusRep : CSig.TwoHom (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty)
    (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty) :=
  SolidTorus.twoHom _ _

/-- The 3-torus with the 4-manifold `S¹ × (S¹ × D²)` is not the disjoint union of two copies of
itself, whatever the twelve inclusions. -/
theorem not_isDisjointUnion_threeTorus
    (s₁ s₂ t₁ t₂ : CSig.Obj.empty.bounding.carrier → CSig.Obj.empty.bounding.carrier)
    (k₁ k₂ l₁ l₂ : (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty).bounding.carrier →
      (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty).bounding.carrier)
    (j₁ j₂ : threeTorusRep.bordism.carrier → threeTorusRep.bordism.carrier)
    (i₁ i₂ : threeTorusRep.bounding.carrier → threeTorusRep.bounding.carrier) :
    ¬ threeTorusRep.IsDisjointUnion threeTorusRep threeTorusRep s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂
      i₁ i₂ := fun hd => by
  obtain ⟨w⟩ : Nonempty threeTorusRep.bounding.carrier :=
    SolidTorus.connectedSpace_bounding.toNonempty
  exact not_connectedSpace_bounding_of_twoHom_isDisjointUnion w w hd
    SolidTorus.connectedSpace_bounding

/-- A disjoint union of 1-morphisms over objects with points.  There are an object `A` whose
1-manifold is the circle, an object `B` and a 1-morphism `f` from `A` to `B` which is the
disjoint union of itself and of the 1-morphism without points, by the identity maps: in this
example the clauses on the bounding surfaces of the sources are not empty. -/
theorem exists_hom_isDisjointUnion_of_nonempty :
    ∃ (A B : CSig.Obj) (f : CSig.Hom A B), A.manifold = circle ∧
      ∀ s₂ t₂ j₂ k₂, f.IsDisjointUnion (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty) f
        id s₂ id t₂ id j₂ id k₂ := by
  obtain ⟨W, hW, f, -, -, -⟩ := SignatureSanity.exists_twoHom_cylinder_cylinder_circle
  have : IsEmpty (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty).closed.carrier :=
    inferInstanceAs (IsEmpty Empty)
  exact ⟨_, _, f, rfl, fun s₂ t₂ j₂ k₂ => hom_isDisjointUnion_of_isEmpty f _ s₂ t₂ j₂ k₂⟩

/-- A disjoint union over objects with points.  There are an object `A` whose 1-manifold is
the circle, an object `B`, two 1-morphisms from `A` to `B` and a representative `x` of a
2-morphism between these, the cylinder over the bounding surface of `A` having points in its
closed-up 3-manifold, which is the disjoint union of itself and of the representative without
points, by the identity maps: in this example the clauses on the collars of the bordism and on
the pieces of the closed-up 3-manifold are not empty. -/
theorem exists_twoHom_isDisjointUnion_of_nonempty :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (x : CSig.TwoHom f g),
      A.manifold = circle ∧ (range x.inclIn).Nonempty ∧
        ∀ s₂ t₂ k₂ l₂ j₂ i₂, x.IsDisjointUnion
          (CSig.TwoHom.empty (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty)
            (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty))
          x id s₂ id t₂ id k₂ id l₂ id j₂ id i₂ := by
  obtain ⟨W, hW, f, g, x, -, -, -, -, -, -, -, -, -, -, hin, -, -⟩ :=
    SignatureSanity.exists_twoHom_cylinder_cylinder_circle
  have : IsEmpty (CSig.TwoHom.empty (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty)
      (CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty)).closed.carrier :=
    inferInstanceAs (IsEmpty Empty)
  exact ⟨_, _, f, g, x, rfl, hin,
    fun s₂ t₂ k₂ l₂ j₂ i₂ => twoHom_isDisjointUnion_of_isEmpty x _ s₂ t₂ k₂ l₂ j₂ i₂⟩

/-- Any two representatives of 2-morphisms have a disjoint union, between the disjoint unions of
their sources and of their targets: the bordisms, the closed-up 3-manifolds and the bounding
4-manifolds side by side, with the collars of both. -/
theorem twoHom_isDisjointUnion_sum {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    (x : CSig.TwoHom f f') (y : CSig.TwoHom g g') :
    x.IsDisjointUnion y (x.sum y) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr
      Sum.inl Sum.inr Sum.inl Sum.inr := by
  refine ⟨⟨Sum.inl, Sum.inr, hom_isDisjointUnion_sum f g, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨Sum.inl, Sum.inr, hom_isDisjointUnion_sum f' g', fun _ _ => rfl, fun _ _ => rfl⟩,
    isDisjointUnion_inl_inr _ _, ?_, ?_, ?_, ?_, isDisjointUnion_inl_inr _ _,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rintro v u a (c | c) hc
    · obtain rfl : c = a :=
        (Prod.ext_iff.1 (A.bounding.injective_outCollar (Sum.inl_injective hc))).2
      rfl
    · exact absurd hc Sum.inr_ne_inl
  · rintro v u a (c | c) hc
    · exact absurd hc Sum.inl_ne_inr
    · obtain rfl : c = a :=
        (Prod.ext_iff.1 (A'.bounding.injective_outCollar (Sum.inr_injective hc))).2
      rfl
  · rintro v u b (c | c) hc
    · obtain rfl : c = b :=
        (Prod.ext_iff.1 (B.bounding.injective_outCollar (Sum.inl_injective hc))).2
      rfl
    · exact absurd hc Sum.inr_ne_inl
  · rintro v u b (c | c) hc
    · exact absurd hc Sum.inl_ne_inr
    · obtain rfl : c = b :=
        (Prod.ext_iff.1 (B'.bounding.injective_outCollar (Sum.inr_injective hc))).2
      rfl

/-- There is a disjoint union of two representatives which both have a non-empty boundary: both
lie between 1-morphisms over the circle, both reach the cylinder over the bounding surface of
their source, and the disjoint union lies over two circles. -/
theorem exists_twoHom_isDisjointUnion_of_nonempty_both :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (x : CSig.TwoHom f g),
      A.manifold = circle ∧ (range x.inclIn).Nonempty ∧ (range x.inclOut).Nonempty ∧
        ∃ (C D : CSig.Obj) (h h' : CSig.Hom C D) (z : CSig.TwoHom h h'),
          C.manifold = circle.sum circle ∧ ∃ i₁ i₂, IsTwoUnionAlong x x z i₁ i₂ := by
  obtain ⟨W, hW, f, g, x, -, -, -, -, -, -, -, -, -, -, hin, hout, -⟩ :=
    SignatureSanity.exists_twoHom_cylinder_cylinder_circle
  exact ⟨_, _, f, g, x, rfl, hin, hout, _, _, _, _, x.sum x, rfl, _, _, _, _, _, _, _, _, _, _,
    _, _, twoHom_isDisjointUnion_sum x x⟩

/-- In the disjoint union of a representative with itself the two bounding 4-manifolds cannot be
exchanged while the bordisms stay, when the bordism has a point. -/
theorem not_isDisjointUnion_twoHom_sum_swap {f f' : CSig.Hom A B} (x : CSig.TwoHom f f')
    [Nonempty x.bordism.carrier] :
    ¬ x.IsDisjointUnion x (x.sum x) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl
      Sum.inr Sum.inl Sum.inr Sum.inr Sum.inl := fun hd =>
  Nonempty.elim ‹Nonempty x.bordism.carrier› fun p =>
    Sum.inl_ne_inr (hd.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk 0) p)

/-- The boundary of the second piece is tied to the union as that of the first is: in the
disjoint union of `x` and of two copies of `y` the bounding 4-manifolds of the two copies cannot
be exchanged while their bordisms stay, when the bordism of `y` has a point. -/
theorem not_isDisjointUnion_twoHom_sum_swap_right {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
    (x : CSig.TwoHom f f') (y : CSig.TwoHom g g') [Nonempty y.bordism.carrier] :
    ¬ x.IsDisjointUnion (y.sum y) (x.sum (y.sum y)) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl
      Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl (Sum.inr ∘ Sum.swap) := fun hd =>
  Nonempty.elim ‹Nonempty y.bordism.carrier› fun p =>
    Sum.inl_ne_inr
      (Sum.inr_injective (hd.2.2.2.2.2.2.2.2.2.1 (Manifold.halfLineMk 0) (Sum.inl p)))

/-- An object with a changed collar of its bounding surface is another object: cutting that
collar down in the disjoint union of two objects does not give their disjoint union. -/
theorem not_isDisjointUnion_shrinkCollar (A E : CSig.Obj) [Nonempty A.manifold.carrier]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ A.IsDisjointUnion E ((A.sum E).shrinkCollar hδ) Sum.inl Sum.inr := by
  rintro ⟨-, ι₁, ι₂, h, -, h₁, -⟩
  obtain rfl := eq_of_heq h
  obtain ⟨x⟩ := ‹Nonempty A.manifold.carrier›
  exact (A.sum E).shrinkCollar_bounding_ne hδ (Sum.inl x) (h₁ (Manifold.halfLineMk δ) x)

/-- Between the two disjoint unions of two bounding surfaces the map which exchanges the summands
is `Sum.swap`, and no other map does. -/
theorem isSummandSwap_iff {P Q : Type} (Φ : P ⊕ Q → Q ⊕ P) :
    IsSummandSwap Sum.inl Sum.inr Sum.inl Sum.inr Φ ↔ Φ = Sum.swap := by
  refine ⟨fun ⟨h₁, h₂⟩ => funext ?_, fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩⟩
  rintro (p | q)
  · exact h₁ p
  · exact h₂ q

/-- The identity does not exchange the bounding surfaces in the disjoint union of an object with
points and of itself. -/
theorem not_isSummandSwap_id (A : CSig.Obj) [Nonempty A.manifold.carrier] :
    ¬ IsSummandSwap (Sum.inl : A.bounding.carrier → (A.sum A).bounding.carrier) Sum.inr Sum.inl
      Sum.inr id := fun h => by
  obtain ⟨x⟩ := ‹Nonempty A.manifold.carrier›
  exact Sum.inl_ne_inr (h.1 (A.bounding.outEnd x))

/-- Between two disjoint unions of the same two objects in the two orders, the map which exchanges
the summands is a diffeomorphism. -/
theorem exists_diffeomorph_of_isSummandSwap {A A' C C' : CSig.Obj}
    {s₁ : A.bounding.carrier → C.bounding.carrier} {s₂ : A'.bounding.carrier → C.bounding.carrier}
    {t₁ : A'.bounding.carrier → C'.bounding.carrier}
    {t₂ : A.bounding.carrier → C'.bounding.carrier} (h : A.IsDisjointUnion A' C s₁ s₂)
    (h' : A'.IsDisjointUnion A C' t₁ t₂) {Φ : C.bounding.carrier → C'.bounding.carrier}
    (hΦ : IsSummandSwap s₁ s₂ t₁ t₂ Φ) :
    ∃ e : C.bounding.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C'.bounding.carrier, ⇑e = Φ := by
  obtain ⟨e, ⟨h₁, h₂⟩, -⟩ :=
    existsUnique_diffeomorph_of_isDisjointUnion h.1 (isDisjointUnion_symm h'.1)
  refine ⟨e, funext fun x => ?_⟩
  obtain ⟨(a | b), rfl⟩ := (isDisjointUnion_iff.1 h.1).1.2 x
  · exact (h₁ a).trans (hΦ.1 a).symm
  · exact (h₂ b).trans (hΦ.2 b).symm

/-- Between the two disjoint unions of three bounding surfaces the map which matches the three
summands is the reassociation, and no other map does. -/
theorem isSummandMatch_iff {P Q R : Type} (Φ : (P ⊕ Q) ⊕ R → P ⊕ (Q ⊕ R)) :
    IsSummandMatch (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr Sum.inl
        (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) Φ ↔ Φ = Equiv.sumAssoc P Q R := by
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => funext ?_,
    fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  rintro ((p | q) | r)
  · exact h₁ p
  · exact h₂ q
  · exact h₃ r

/-- The map which matches the summands of `(A ⊔ B) ⊔ C` and of `A ⊔ (B ⊔ C)` is a bijection of
the bounding surfaces: no summand is sent into another. -/
theorem bijective_of_isSummandMatch (A B C : CSig.Obj)
    {Φ : ((A.sum B).sum C).bounding.carrier → (A.sum (B.sum C)).bounding.carrier}
    (hΦ : IsSummandMatch (fun p => Sum.inl (Sum.inl p)) (fun q => Sum.inl (Sum.inr q))
      Sum.inr Sum.inl (fun q => Sum.inr (Sum.inl q)) (fun r => Sum.inr (Sum.inr r)) Φ) :
    Bijective Φ := by
  rw [(isSummandMatch_iff Φ).1 hΦ]
  exact (Equiv.sumAssoc _ _ _).bijective

/-- The empty 1-morphism between two objects without points. -/
noncomputable abbrev emptyHom : CSig.Hom CSig.Obj.empty CSig.Obj.empty :=
  CSig.Hom.empty CSig.Obj.empty CSig.Obj.empty

/-- The class of two disjoint 3-tori with two disjoint copies of `S¹ × (S¹ × D²)` is the disjoint
union of the class of the 3-torus with `S¹ × (S¹ × D²)` and of itself. -/
theorem isDisjointUnion_mk_twoHomSum :
    (CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom)).IsDisjointUnion
      (CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom))
      (CSig.TwoClass.mk (SolidTorus.twoHomSum emptyHom emptyHom))
      id id id id id id id id :=
  ⟨_, _, _, rfl, rfl, rfl, _, _, _, _, isDisjointUnion_twoHomSum id id id id id id id id⟩

/-- Two representatives of one 2-morphism have homeomorphic bordisms: whatever the bounding
4-manifolds, the 3-manifold is part of the class. -/
theorem nonempty_homeomorph_of_mk_eq {f g : CSig.Hom A B} {x y : CSig.TwoHom f g}
    (h : CSig.TwoClass.mk x = CSig.TwoClass.mk y) :
    Nonempty (x.bordism.carrier ≃ₜ y.bordism.carrier) := by
  obtain ⟨ψ, -⟩ :=
    TwoBordism.Class.mk_eq_mk_iff.1 (congrArg CSig.TwoClass.bordismClass h)
  exact ⟨ψ.toHomeomorph⟩

/-- The class of two disjoint 3-tori is not the disjoint union of the class of one 3-torus and
of a class without points: both summands count, up to the equivalence of representatives. -/
theorem not_isDisjointUnion_mk_twoHomSum_empty :
    ¬ (CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom)).IsDisjointUnion
      (CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom))
      (CSig.TwoClass.mk (SolidTorus.twoHomSum emptyHom emptyHom))
      id id id id id id id id := by
  rintro ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, -, -, hj, -⟩
  obtain ⟨ex⟩ := nonempty_homeomorph_of_mk_eq hx
  obtain ⟨ey⟩ := nonempty_homeomorph_of_mk_eq hy
  obtain ⟨ez⟩ := nonempty_homeomorph_of_mk_eq hz
  have : IsEmpty y.bordism.carrier :=
    have : IsEmpty (CSig.TwoHom.empty emptyHom emptyHom).bordism.carrier :=
      CSig.TwoHom.isEmpty_bordism _
    Function.isEmpty ey
  obtain ⟨-, hl, -⟩ := isDisjointUnion_iff_of_isEmpty.1 hj
  have hT : ConnectedSpace SolidTorus.ThreeTorus := inferInstance
  have hc : ConnectedSpace (SolidTorus.twoHom emptyHom emptyHom).bordism.carrier := hT
  have hx' : ConnectedSpace x.bordism.carrier :=
    ex.symm.surjective.connectedSpace ex.symm.continuous
  have hsurj : Surjective j₁ := (isDisjointUnion_iff_of_isEmpty.1 hj).1.2
  have hz' : ConnectedSpace z.bordism.carrier := hsurj.connectedSpace hl.contMDiff.continuous
  have hsum : ConnectedSpace (SolidTorus.twoHomSum emptyHom emptyHom).bordism.carrier :=
    ez.surjective.connectedSpace ez.continuous
  have hne : Nonempty SolidTorus.ThreeTorus := hT.toNonempty
  exact not_connectedSpace_of_isDisjointUnion
    (isDisjointUnion_inl_inr SolidTorus.threeTorusOrientation SolidTorus.threeTorusOrientation)
    hsum

/-- A product read through two maps: if one 1-morphism is the product over an object both
through the identity and through a map `Φ`, then `Φ` keeps every connected component of the
bounding surface. -/
theorem apply_mem_connectedComponent_of_isProductOver {A : CSig.Obj} {h : CSig.Hom A A}
    {Φ : A.bounding.carrier → A.bounding.carrier} (h₁ : h.IsProductOver id)
    (h₂ : h.IsProductOver Φ) (p : A.bounding.carrier) : Φ p ∈ connectedComponent p := by
  obtain ⟨-, -, e, -, -, e₀, e₁, -⟩ := h₁
  obtain ⟨-, -, e', -, -, e₀', e₁', -⟩ := h₂
  have hg₀ : e.symm (e' (0, p)) = (0, p) := e.symm_apply_eq.2 (by rw [e₀', e₀])
  have hg₁ : e.symm (e' (1, p)) = (1, Φ p) := e.symm_apply_eq.2 (by rw [e₁', e₁]; rfl)
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hc : IsPreconnected (range fun u : Set.Icc (0 : ℝ) 1 => (e.symm (e' (u, p))).2) :=
    isPreconnected_range (continuous_snd.comp (e.symm.continuous.comp
      (e'.continuous.comp (Continuous.prodMk_left p))))
  exact hc.subset_connectedComponent ⟨0, by simp [hg₀]⟩ ⟨1, by simp [hg₁]⟩

end Cells

/-! ### The laws on a small symmetric monoidal bicategory

The double delooping of `ℤ/4` (`CategoryTheory.Bicategory.DeloopFour.sym p m y`) has one object,
one 1-cell and a 2-cell for each element of `ℤ/4`; its pentagonator and outer 2-unitors are `p`,
its middle 2-unitor is `m`, its hexagonators are `2p + y` and `y`.  Read on the cells without
points it shows which cells each law reaches. -/

section Laws

open CategoryTheory.Bicategory (DeloopFour.sym DeloopFour.val)

/-- Signature weight zero of the structure cells reaches the pentagonator, the middle 2-unitor
and the hexagonators: if a class `c` has nonzero weight and every 2-cell other than the zero
cell is read as `c`, the structure cells have weight zero exactly when these three vanish. -/
theorem hasZeroWeightCells_deloop_iff (p m y : ZMod 4)
    (c : CSig.TwoClass emptyHom emptyHom) (hc : ¬ c.HasZeroSignature) :
    CSig.HasZeroWeightCells (DeloopFour.sym p m y) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
      (fun η => if DeloopFour.val η = 0 then CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)
        else c) ↔ p = 0 ∧ m = 0 ∧ y = 0 := by
  have h0 : (CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)).HasZeroSignature :=
    ⟨_, rfl, fun U _ => Manifold.isSignature_zero_of_isEmpty (by simp)⟩
  have hz : ∀ {n : ZMod 4}, (if n = 0 then CSig.TwoClass.mk
      (CSig.TwoHom.empty emptyHom emptyHom) else c).HasZeroSignature ↔ n = 0 := fun {n} => by
    by_cases hn : n = 0 <;> simp [hn, hc, h0]
  constructor
  · intro h
    exact ⟨hz.1 (h.2.2.2.2.1 DeloopFour.pt DeloopFour.pt DeloopFour.pt DeloopFour.pt),
      hz.1 (h.2.2.2.2.2.2.2.2.2.1 DeloopFour.pt DeloopFour.pt).2.1,
      hz.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.1 DeloopFour.pt DeloopFour.pt DeloopFour.pt).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun a b => hz.2 (by rfl),
      fun f f' g g' => hz.2 (by rfl),
      fun f g h => hz.2 (by rfl),
      fun a b c => ⟨hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun a b c d => hz.2 (by rfl),
      fun f => hz.2 (by rfl),
      fun a => ⟨hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun f => hz.2 (by rfl),
      fun a => ⟨hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun a b => ⟨hz.2 (by rfl), hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun f g => hz.2 (by rfl),
      fun a b => ⟨hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun a b c => ⟨hz.2 (by rfl), hz.2 (by rfl)⟩,
      fun a b => hz.2 (by rfl)⟩

/-- Signature weight zero reaches the units of the adjoint equivalences of the associator and of the
two unitors, each separately: in the bicategory of words in letters, weight on the 2-cell from the
empty word to the letter of one of the three is seen. -/
theorem not_hasZeroWeightCells_unit (c : CSig.TwoClass emptyHom emptyHom)
    (hc : ¬ c.HasZeroSignature) (x : ChaoticSymmetric.Letter)
    (hx : x = .a ∨ x = .l ∨ x = .r) :
    ¬ CSig.HasZeroWeightCells ChaoticSymmetric.lettersSymMonBicat (fun _ => CSig.Obj.empty)
      (fun _ => emptyHom)
      (fun {_ _ f g} _ => if FreeMonoid.toList (ChaoticSymmetric.elt f) = [] ∧
          FreeMonoid.toList (ChaoticSymmetric.elt g) = [x]
        then c else CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)) := by
  intro h
  let pt : ChaoticSymmetric.lettersSymMonBicat.carrier :=
    MonoidalSingleObj.star (ChaoticMonoid (FreeMonoid ChaoticSymmetric.Letter))
  obtain ⟨-, -, -, hA, -, -, hL, -, hR, -⟩ := h
  rcases hx with rfl | rfl | rfl
  · have h' := (hA pt pt pt).1
    dsimp only at h'
    rw [if_pos ⟨rfl, rfl⟩] at h'
    exact hc h'
  · have h' := (hL pt).1
    dsimp only at h'
    rw [if_pos ⟨rfl, rfl⟩] at h'
    exact hc h'
  · have h' := (hR pt).1
    dsimp only at h'
    rw [if_pos ⟨rfl, rfl⟩] at h'
    exact hc h'

/-- The tensor product is described on 2-cells too: the 3-torus is not the disjoint union of two
3-tori, so it cannot be the tensor square of itself. -/
theorem not_isTensorUnion_threeTorus :
    ¬ CSig.IsTensorUnion (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
      (fun _ => CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom)) (fun _ _ => id)
      (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) := by
  intro h
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, -, -, hj, -⟩ :=
    h.2 (f := 𝟙 DeloopFour.pt) (f' := 𝟙 DeloopFour.pt) (g := 𝟙 DeloopFour.pt)
      (g' := 𝟙 DeloopFour.pt) (DeloopFour.isoOf 0).hom (DeloopFour.isoOf 0).hom
  obtain ⟨ex⟩ := nonempty_homeomorph_of_mk_eq hx
  obtain ⟨ey⟩ := nonempty_homeomorph_of_mk_eq hy
  obtain ⟨ez⟩ := nonempty_homeomorph_of_mk_eq hz
  have hT : ConnectedSpace SolidTorus.ThreeTorus := inferInstance
  have : Nonempty x.bordism.carrier := hT.toNonempty.map ex.symm
  have : Nonempty y.bordism.carrier := hT.toNonempty.map ey.symm
  have : ConnectedSpace (SolidTorus.twoHom emptyHom emptyHom).bordism.carrier := hT
  have hz' : ConnectedSpace z.bordism.carrier :=
    ez.symm.surjective.connectedSpace ez.symm.continuous
  exact not_connectedSpace_of_isDisjointUnion hj hz'

/-- The cells without points are a tensor product by disjoint unions. -/
theorem isTensorUnion_empty :
    CSig.IsTensorUnion (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
      (fun _ => CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)) (fun _ _ => id)
      (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) := by
  have := CSig.Obj.isEmpty_bounding CSig.Obj.empty
  have := emptyHom.isEmpty_bounding
  have := emptyHom.isEmpty_bordism
  have := CSig.TwoHom.isEmpty_bordism (CSig.TwoHom.empty emptyHom emptyHom)
  have : IsEmpty (CSig.TwoHom.empty emptyHom emptyHom).closed.carrier :=
    inferInstanceAs (IsEmpty Empty)
  refine ⟨fun f g => hom_isDisjointUnion_of_isEmpty_closed .., fun η θ =>
    ⟨_, _, _, rfl, rfl, rfl, id, id, id, id, twoHom_isDisjointUnion_of_isEmpty ..⟩⟩

/-- A product over a surface without points has no points, so the solid torus is not one. -/
theorem not_isProductOver_solidTorus
    (Φ : CSig.Obj.empty.bounding.carrier → CSig.Obj.empty.bounding.carrier) :
    ¬ (SolidTorus.hom CSig.Obj.empty CSig.Obj.empty).IsProductOver Φ := by
  rintro ⟨-, -, e, -⟩
  have hA := CSig.Obj.isEmpty_bounding CSig.Obj.empty
  have : ConnectedSpace (SolidTorus.hom CSig.Obj.empty CSig.Obj.empty).bounding.carrier :=
    SolidTorus.connectedSpace_solidTorus
  obtain ⟨q⟩ := this.toNonempty
  exact hA.elim (e.symm q).2

/-- The components of the associator, the unitors and the symmetry are products: on the cells
without points they can be, and the solid torus cannot. -/
theorem hasProductCells_empty_and_not_solidTorus :
    CSig.HasProductCells (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
        (fun _ _ => id) (fun _ _ => id) ∧
      ¬ CSig.HasProductCells (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty)
        (fun _ => SolidTorus.hom CSig.Obj.empty CSig.Obj.empty) (fun _ _ => id)
        (fun _ _ => id) := by
  have hA := CSig.Obj.isEmpty_bounding CSig.Obj.empty
  have hM := emptyHom.isEmpty_bounding
  have hS := emptyHom.isEmpty_bordism
  constructor
  · have hp : ∀ Φ, emptyHom.IsProductOver Φ := fun Φ =>
      ⟨id, { toEquiv := Equiv.equivOfIsEmpty _ _
             contMDiff_toFun := fun x => isEmptyElim x.2
             contMDiff_invFun := fun x => isEmptyElim x },
        { toEquiv := Equiv.equivOfIsEmpty _ _
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology },
        ⟨fun x => isEmptyElim x.2, fun _ x => isEmptyElim x, fun _ x => isEmptyElim x⟩,
        fun q => isEmptyElim q.2, fun q => isEmptyElim q, fun q => isEmptyElim q,
        fun _ y => isEmptyElim y⟩
    have hΦ : ∀ {Φ : CSig.Obj.empty.bounding.carrier → CSig.Obj.empty.bounding.carrier}
        (p : CSig.Obj.empty.bounding.carrier), Φ p = p := fun p => isEmptyElim p
    exact ⟨fun a b c => ⟨⟨id, ⟨fun p => isEmptyElim p, fun p => isEmptyElim p,
        fun p => isEmptyElim p⟩, hp _⟩, id, ⟨fun p => isEmptyElim p, fun p => isEmptyElim p,
        fun p => isEmptyElim p⟩, hp _⟩,
      fun a => ⟨⟨id, fun p => isEmptyElim p, hp _⟩, hp _⟩,
      fun a => ⟨⟨id, fun p => isEmptyElim p, hp _⟩, hp _⟩,
      fun a b => ⟨⟨id, ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩, hp _⟩, id,
        ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩, hp _⟩⟩
  · exact fun h => not_isProductOver_solidTorus _ (h.2.1 DeloopFour.pt).2

/-- The laws of `B` on the bounding manifolds of its tensor products, of its structure 1-cells and
of its structure 2-cells. -/
def ObeysLaws (B : Bordism.ComponentwiseSignatureBordismBicategory) : Prop :=
  (∀ a b : B.carrier, (B.obj a).IsDisjointUnion (B.obj b) (B.obj (B.monoidal.tensorObj a b))
    (B.boundSumInl a b) (B.boundSumInr a b)) ∧
  CSig.IsTensorUnion B.toSymMonBicat B.obj B.hom B.hom₂ B.boundSumInl B.boundSumInr
    B.cells.sumInl B.cells.sumInr B.boundTensorInl B.boundTensorInr ∧
  CSig.HasProductCells B.toSymMonBicat B.obj B.hom B.boundSumInl B.boundSumInr ∧
  CSig.HasZeroWeightCells B.toSymMonBicat B.obj B.hom B.hom₂

/-- The law on tensor products, if every 2-cell of the double delooping is read as `c`. -/
def IsTensorSquare (c : CSig.TwoClass emptyHom emptyHom) : Prop :=
  CSig.IsTensorUnion (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
    (fun _ => c) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id)
    (fun _ _ => id)

/-- The law on structure 1-cells, if every 1-cell of the double delooping is read as `h`. -/
def IsProductCell (h : CSig.Hom CSig.Obj.empty CSig.Obj.empty) : Prop :=
  CSig.HasProductCells (DeloopFour.sym 0 0 0) (fun _ => CSig.Obj.empty) (fun _ => h)
    (fun _ _ => id) (fun _ _ => id)

/-- **What the laws on tensor products exclude**: a bounding surface with its collar cut down, two
disjoint 3-tori as the union of one 3-torus and of nothing, and a 3-torus as its own tensor
square. -/
theorem tensor_laws :
    (∀ B, ObeysLaws B) ∧
    (∀ (A E : CSig.Obj) [Nonempty A.manifold.carrier] {δ : ℝ} (hδ : 0 < δ),
      ¬ A.IsDisjointUnion E ((A.sum E).shrinkCollar hδ) Sum.inl Sum.inr) ∧
    ¬ (CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom)).IsDisjointUnion
      (CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom))
      (CSig.TwoClass.mk (SolidTorus.twoHomSum emptyHom emptyHom)) id id id id id id id id ∧
    IsTensorSquare (CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)) ∧
    ¬ IsTensorSquare (CSig.TwoClass.mk (SolidTorus.twoHom emptyHom emptyHom)) :=
  ⟨fun B => ⟨B.obj_tensor, B.isTensorUnion, B.productCells, B.zeroWeightCells⟩,
    fun A E _ _ hδ => not_isDisjointUnion_shrinkCollar A E hδ,
    not_isDisjointUnion_mk_twoHomSum_empty, isTensorUnion_empty, not_isTensorUnion_threeTorus⟩

/-- **What the laws on structure 1-cells fix**: the exchange of two summands and the reassociation
of three are the usual maps, and an associator, unitor or symmetry can be the empty 1-morphism but
not a solid torus. -/
theorem product_laws :
    (∀ B, ObeysLaws B) ∧
    (∀ {P Q : Type} (Φ : P ⊕ Q → Q ⊕ P),
      IsSummandSwap Sum.inl Sum.inr Sum.inl Sum.inr Φ ↔ Φ = Sum.swap) ∧
    (∀ {P Q R : Type} (Φ : (P ⊕ Q) ⊕ R → P ⊕ (Q ⊕ R)),
      IsSummandMatch (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr Sum.inl (Sum.inr ∘ Sum.inl)
        (Sum.inr ∘ Sum.inr) Φ ↔ Φ = Equiv.sumAssoc P Q R) ∧
    IsProductCell emptyHom ∧ ¬ IsProductCell (SolidTorus.hom CSig.Obj.empty CSig.Obj.empty) :=
  ⟨tensor_laws.1, isSummandSwap_iff, isSummandMatch_iff, hasProductCells_empty_and_not_solidTorus⟩

/-- The law on structure 1-cells, if in the bicategory of words in letters the letter `x` is read
as `h`, all other words as the 1-morphism without points. -/
def IsProductLetter (x : ChaoticSymmetric.Letter) (h : CSig.Hom CSig.Obj.empty CSig.Obj.empty) :
    Prop :=
  CSig.HasProductCells ChaoticSymmetric.lettersSymMonBicat (fun _ => CSig.Obj.empty)
    (fun f => if FreeMonoid.toList (ChaoticSymmetric.elt f) = [x] then h else emptyHom)
    (fun _ _ => id) (fun _ _ => id)

/-- **Each structure 1-cell is a product**: the associator, the left unitor, the right unitor or the
symmetry alone cannot be a solid torus. -/
theorem product_letter_laws :
    (∀ B, ObeysLaws B) ∧
    ∀ x : ChaoticSymmetric.Letter, x = .a ∨ x = .l ∨ x = .r ∨ x = .chi →
      ¬ IsProductLetter x (SolidTorus.hom CSig.Obj.empty CSig.Obj.empty) := by
  refine ⟨tensor_laws.1, ?_⟩
  rintro x hx ⟨hA, hL, hR, hB⟩
  let pt : ChaoticSymmetric.lettersSymMonBicat.carrier :=
    MonoidalSingleObj.star (ChaoticMonoid (FreeMonoid ChaoticSymmetric.Letter))
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨Φ, -, h⟩ := (hA pt pt pt).1
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Φ h
  · obtain ⟨Φ, -, h⟩ := (hL pt).1
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Φ h
  · have h := (hR pt).2
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus _ h
  · obtain ⟨Φ, -, h⟩ := (hB pt pt).1
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Φ h

/-- The law on structure 1-cells, if in the bicategory of words whose inverse structure 1-cells are
letters the letter `x` is read as `h`, all other words as the 1-morphism without points. -/
def IsProductInverse (x : ChaoticSymmetric.Letter) (h : CSig.Hom CSig.Obj.empty CSig.Obj.empty) :
    Prop :=
  CSig.HasProductCells ChaoticSymmetric.inverseLettersSymMonBicat (fun _ => CSig.Obj.empty)
    (fun f => if FreeMonoid.toList (ChaoticSymmetric.elt f) = [x] then h else emptyHom)
    (fun _ _ => id) (fun _ _ => id)

/-- **The other halves of the four equivalences are products too**: the inverse associator, the
inverse of either unitor or the inverse symmetry alone cannot be a solid torus. -/
theorem product_inverse_laws :
    (∀ B, ObeysLaws B) ∧
    ∀ x : ChaoticSymmetric.Letter, x = .a ∨ x = .l ∨ x = .r ∨ x = .chi →
      ¬ IsProductInverse x (SolidTorus.hom CSig.Obj.empty CSig.Obj.empty) := by
  refine ⟨tensor_laws.1, ?_⟩
  rintro x hx ⟨hA, hL, hR, hB⟩
  let pt : ChaoticSymmetric.inverseLettersSymMonBicat.carrier :=
    MonoidalSingleObj.star (ChaoticMonoid (FreeMonoid ChaoticSymmetric.Letter))
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨Ψ, -, h⟩ := (hA pt pt pt).2
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Ψ h
  · have h := (hL pt).2
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus _ h
  · obtain ⟨Φ, -, h⟩ := (hR pt).1
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Φ h
  · obtain ⟨Ψ, -, h⟩ := (hB pt pt).2
    dsimp only at h
    rw [if_pos (by rfl)] at h
    exact not_isProductOver_solidTorus Ψ h

/-- The law on structure 2-cells, if every 2-cell of the double delooping but the zero cell is read
as `c`. -/
def IsWeightless (p m y : ZMod 4) (c : CSig.TwoClass emptyHom emptyHom) : Prop :=
  CSig.HasZeroWeightCells (DeloopFour.sym p m y) (fun _ => CSig.Obj.empty) (fun _ => emptyHom)
    (fun η => if DeloopFour.val η = 0 then CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom)
      else c)

/-- The law on structure 2-cells, if in the bicategory of words in letters the 2-cells from the
empty word to the letter `x` are read as `c`, all others as the class without points. -/
def IsWeightlessUnit (x : ChaoticSymmetric.Letter) (c : CSig.TwoClass emptyHom emptyHom) : Prop :=
  CSig.HasZeroWeightCells ChaoticSymmetric.lettersSymMonBicat (fun _ => CSig.Obj.empty)
    (fun _ => emptyHom)
    (fun {_ _ f g} _ => if FreeMonoid.toList (ChaoticSymmetric.elt f) = [] ∧
        FreeMonoid.toList (ChaoticSymmetric.elt g) = [x]
      then c else CSig.TwoClass.mk (CSig.TwoHom.empty emptyHom emptyHom))

/-- **What the law on structure 2-cells excludes**: nonzero weight on the pentagonator, the middle
2-unitor or a hexagonator, and on the unit of the adjoint equivalence of the associator or of a
unitor. -/
theorem weight_laws :
    (∀ B, ObeysLaws B) ∧ ∀ c : CSig.TwoClass emptyHom emptyHom, ¬ c.HasZeroSignature →
      (∀ p m y : ZMod 4, IsWeightless p m y c ↔ p = 0 ∧ m = 0 ∧ y = 0) ∧
      ∀ x : ChaoticSymmetric.Letter, x = .a ∨ x = .l ∨ x = .r → ¬ IsWeightlessUnit x c :=
  ⟨tensor_laws.1, fun c hc => ⟨fun p m y => hasZeroWeightCells_deloop_iff p m y c hc,
    fun x hx => not_hasZeroWeightCells_unit c hc x hx⟩⟩

end Laws

/-! ### The componentwise-signature bordism bicategory -/

section Bundle

open Bordism

/-- **The bicategory is built by gluing**, given two facts on bordism groups: every class of
3-dimensional bordisms carries a bounding 4-manifold of signature zero (the third group vanishes),
and signatures determine bounding 4-manifolds up to bordism (the fourth is detected by the
signature).  The surface of an identity is the cylinder, and that of a composite is the glued
surface. -/
theorem exists_comp_eq_glue_of_bordismGroups
    (hzero : ∀ {X Y : CSig.Obj} (F G : CSig.Hom X Y) (K : TwoBordism.Class F.bordism G.bordism),
      ∃ c : CSig.TwoClass F G, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ X Y : CSig.Obj, BordismPresentation.Signature.WeightsDetermine X Y) :
    ∃ B : ComponentwiseSignatureBordismBicategory,
      (∀ a : B.carrier, (B.hom (𝟙 a)).bordism = cylinder (B.obj a).manifold) ∧
        ∀ {a b c : B.carrier} (f : a ⟶ b) (g : b ⟶ c),
          (B.hom (f ≫ g)).bordism = glue (B.hom f).bordism (B.hom g).bordism := by
  open BordismPresentation.Signature in
  obtain ⟨G⟩ := FurtherTheory.SignatureBicategory.nonempty_gluingData_of_zero hzero
  have hL : IsLocal := ⟨hdet, stackedLocality, horizontalLocality⟩
  obtain ⟨T⟩ := nonempty_companionData G.operations
  exact ⟨bordismBicategory (G.isClosedFamilies (hO := G.operationLaws hL isNeutral isZeroGluing)
    (G.isClosedCompanion T (G.isClosedMonoidal hL isNeutral isZeroGluing))
    (G.sumLaws hL isNeutral) hL isNeutral), fun _ => rfl, fun _ _ => rfl⟩

/-- **The description determines the bicategory up to equivalence**, given the same two facts: one
bicategory `D` receives from every componentwise-signature bordism bicategory a pseudofunctor which
is bijective on objects, on 1-cells and on 2-cells.  So the choices of gluings do not matter. -/
theorem exists_pseudofunctor_bijective_of_bordismGroups
    (hzero : ∀ {X Y : CSig.Obj} (F G : CSig.Hom X Y) (K : TwoBordism.Class F.bordism G.bordism),
      ∃ c : CSig.TwoClass F G, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ X Y : CSig.Obj, BordismPresentation.Signature.WeightsDetermine X Y) :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D),
      ∀ B : ComponentwiseSignatureBordismBicategory, ∃ F : B.carrier ⥤ᵖ D,
        Bijective F.obj ∧ (∀ a b : B.carrier, Bijective fun f : a ⟶ b => F.map f) ∧
          ∀ (a b : B.carrier) (f g : a ⟶ b), Bijective fun η : f ⟶ g => F.map₂ η :=
  FurtherTheory.SignatureBicategory.exists_pseudofunctor_bijective hzero hdet

/-- **The description agrees with the glued bicategory**, given the same two facts: for one fixed
system of gluings there is the bicategory `B₀` whose surfaces and bounding manifolds are composed by
these gluings, and every componentwise-signature bordism bicategory `B` has a pseudofunctor to `B₀`
which keeps each 1-manifold, each surface and each class of 3-dimensional bordisms with its bounding
manifold.  As these correspond bijectively to the cells of both, it is an equivalence. -/
theorem exists_glued_and_pseudofunctor_of_bordismGroups
    (hzero : ∀ {X Y : CSig.Obj} (F G : CSig.Hom X Y) (K : TwoBordism.Class F.bordism G.bordism),
      ∃ c : CSig.TwoClass F G, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ X Y : CSig.Obj, BordismPresentation.Signature.WeightsDetermine X Y) :
    ∃ B₀ : ComponentwiseSignatureBordismBicategory,
      (∀ {a b c : B₀.carrier} (f : a ⟶ b) (g : b ⟶ c),
        (B₀.hom (f ≫ g)).bordism = glue (B₀.hom f).bordism (B₀.hom g).bordism) ∧
      ∀ B : ComponentwiseSignatureBordismBicategory, ∃ F : B.carrier ⥤ᵖ B₀.carrier,
        (∀ a : B.carrier, B₀.obj (F.obj a) = B.obj a) ∧
        (∀ {a b : B.carrier} (f : a ⟶ b), HEq (B₀.hom (F.map f)) (B.hom f)) ∧
        ∀ {a b : B.carrier} {f g : a ⟶ b} (η : f ⟶ g), HEq (B₀.hom₂ (F.map₂ η)) (B.hom₂ η) := by
  open BordismPresentation.Signature in
  obtain ⟨G⟩ := FurtherTheory.SignatureBicategory.nonempty_gluingData_of_zero hzero
  have hL : IsLocal := ⟨hdet, stackedLocality, horizontalLocality⟩
  obtain ⟨T⟩ := nonempty_companionData G.operations
  exact ⟨bordismBicategory (G.isClosedFamilies (hO := G.operationLaws hL isNeutral isZeroGluing)
    (G.isClosedCompanion T (G.isClosedMonoidal hL isNeutral isZeroGluing))
    (G.sumLaws hL isNeutral) hL isNeutral), fun _ _ => rfl, fun B =>
      ⟨FurtherTheory.SignatureBicategory.toSigBicat B.bicategoryCells G hL, fun _ => rfl,
        fun _ => HEq.rfl, fun _ => HEq.rfl⟩⟩

variable (B : ComponentwiseSignatureBordismBicategory)

/-- Every closed oriented 1-manifold with a componentwise bounding surface is the object of
exactly one object, every surface with a bounding 3-manifold is the 1-morphism of exactly one
1-cell, and every class of 3-dimensional bordisms with bounding 4-manifolds is the 2-morphism
of exactly one 2-cell. -/
theorem existsUnique_cells (X : CSig.Obj) {a b : B.toSymMonBicat.carrier}
    (S : CSig.Hom (B.obj a) (B.obj b)) {f g : a ⟶ b}
    (κ : CSig.TwoClass (B.hom f) (B.hom g)) :
    (∃! a, B.obj a = X) ∧ (∃! f : a ⟶ b, B.hom f = S) ∧ ∃! η : f ⟶ g, B.hom₂ η = κ :=
  ⟨B.obj.bijective.existsUnique X, B.hom.bijective.existsUnique S,
    B.hom₂.bijective.existsUnique κ⟩

/-- **Forgetting the bounding manifolds loses no 1-manifold and no surface**: every closed
oriented 1-manifold is the 1-manifold of an object, and every oriented surface between the
1-manifolds of two objects is the surface of a 1-cell between them. -/
theorem exists_cells_over (M : ClosedOrientedManifold 1) {a b : B.toSymMonBicat.carrier}
    (S : BordismB (B.obj a).manifold (B.obj b).manifold) :
    (∃ c : B.toSymMonBicat.carrier, (B.obj c).manifold = M) ∧
      ∃ f : a ⟶ b, (B.hom f).bordism = S := by
  obtain ⟨X, rfl⟩ := CSig.Obj.exists_manifold_eq M
  obtain ⟨F, rfl⟩ := CSig.exists_hom (B.obj a) (B.obj b) S
  exact ⟨⟨B.obj.symm X, by rw [Equiv.apply_symm_apply]⟩,
    ⟨B.hom.symm F, by rw [Equiv.apply_symm_apply]⟩⟩

/-- **Forgetting the bounding manifolds** is a pseudofunctor to the bicategory of closed oriented
1-manifolds, oriented surfaces and classes of 3-dimensional bordisms in which every composite is
the glued one: the compositions agree with gluing up to coherent isomorphism. -/
theorem exists_forget :
    ∃ F : B.carrier ⥤ᵖ Oriented.CobBicat 1, (∀ a, F.obj a = (B.obj a).manifold) ∧
      (∀ {a b : B.carrier} (f : a ⟶ b), HEq (F.map f) (B.hom f).bordism) ∧
      ∀ {a b : B.carrier} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (B.hom₂ η).bordismClass :=
  ⟨FurtherTheory.toCobBicat B.cells.toBicategoryCells, fun _ => rfl, fun _ => HEq.rfl,
    fun _ => HEq.rfl⟩

/-- The unit object has no points, and its bounding surface has no points. -/
theorem isEmpty_unit :
    IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier ∧
      IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier := by
  have h : IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier := by
    rw [B.cells.obj_unit]
    exact inferInstanceAs (IsEmpty Empty)
  exact ⟨h, CSig.Obj.isEmpty_bounding _⟩

/-- The 1-manifold of `a ⊗ b` is the disjoint union of the 1-manifolds of `a` and of `b`. -/
theorem manifold_tensor (a b : B.toSymMonBicat.carrier) :
    (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).manifold =
      (B.obj a).manifold.sum (B.obj b).manifold :=
  B.cells.obj_tensor a b

/-- The bounding surface of `a ⊗ b` is the disjoint union of the bounding surfaces of `a` and
of `b`: the two inclusions make an orientation-preserving diffeomorphism from Mathlib's
disjoint union. -/
theorem obj_tensor_sum (a b : B.toSymMonBicat.carrier) :
    Bijective (Sum.elim (B.boundSumInl a b) (B.boundSumInr a b)) ∧
      IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞
        (Sum.elim (B.boundSumInl a b) (B.boundSumInr a b)) ∧
      ((B.obj a).bounding.orientation.sum (B.obj b).bounding.orientation).Preserves
        (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.orientation
        (Sum.elim (B.boundSumInl a b) (B.boundSumInr a b)) :=
  isDisjointUnion_iff.1 (B.obj_tensor a b).1

/-- The boundary of the bounding surface of `a ⊗ b` is made of the boundaries of the bounding
surfaces of `a` and of `b`. -/
theorem range_outEnd_tensor (a b : B.toSymMonBicat.carrier) :
    range (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.outEnd =
      range (B.boundSumInl a b ∘ (B.obj a).bounding.outEnd) ∪
        range (B.boundSumInr a b ∘ (B.obj b).bounding.outEnd) :=
  range_outEnd_of_isDisjointUnion (B.cells.obj_tensor a b) (B.obj_tensor a b)

/-- The bounding surface of the tensor product of two objects which both have a point is not
connected. -/
theorem not_connectedSpace_bounding_tensor (a b : B.toSymMonBicat.carrier)
    [Nonempty (B.obj a).manifold.carrier] [Nonempty (B.obj b).manifold.carrier] :
    ¬ ConnectedSpace (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier :=
  not_connectedSpace_bounding_of_isDisjointUnion (B.obj_tensor a b)

/-- The circle with the disc is an object other than the unit object, and the bounding surface
of its tensor square is not connected: two circles are bounded by two discs and not by an
annulus. -/
theorem exists_circle_disc :
    ∃ a : B.toSymMonBicat.carrier, (B.obj a).manifold = circle ∧ HEq (B.obj a).bounding disc ∧
      a ≠ B.toSymMonBicat.monoidal.tensorUnit.unit ∧
      ¬ ConnectedSpace (B.obj (B.toSymMonBicat.monoidal.tensorObj a a)).bounding.carrier := by
  have hc := connectedSpace_circle
  have hd := connectedSpace_disc
  let X : CSig.Obj := ⟨circle, disc,
    fun w => ⟨(1 : Circle), by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩,
    fun x y _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩
  have hX : B.obj (B.obj.symm X) = X := B.obj.apply_symm_apply X
  have hne : Nonempty (B.obj (B.obj.symm X)).manifold.carrier := by
    rw [hX]
    exact ⟨(1 : Circle)⟩
  refine ⟨B.obj.symm X, by rw [hX], by rw [hX], ?_, not_connectedSpace_bounding_tensor B _ _⟩
  intro h
  have := (isEmpty_unit B).1
  rw [← h] at this
  exact isEmptyElim (Classical.arbitrary (B.obj (B.obj.symm X)).manifold.carrier)

/-- The surface of `f ⊗ g` is the disjoint union of the surfaces of `f` and of `g`. -/
theorem bordism_tensorHom {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism
      ((B.hom f).bordism.sum (B.hom g).bordism) :=
  (B.cells.hom_tensor f g).1

/-- The bounding 3-manifold of `f ⊗ g` is the disjoint union of the bounding 3-manifolds of `f`
and of `g`: the two inclusions make an orientation-preserving diffeomorphism from Mathlib's
disjoint union. -/
theorem hom_tensor_sum {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    Bijective (Sum.elim (B.boundTensorInl f g) (B.boundTensorInr f g)) ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (Sum.elim (B.boundTensorInl f g) (B.boundTensorInr f g)) ∧
      ((B.hom f).bounding.orientation.sum (B.hom g).bounding.orientation).Preserves
        (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bounding.orientation
        (Sum.elim (B.boundTensorInl f g) (B.boundTensorInr f g)) :=
  isDisjointUnion_iff.1 (B.isTensorUnion.1 f g).2.2.1

/-- The bounding 3-manifold of the tensor product of two 1-cells whose bounding 3-manifolds both
have a point is not connected. -/
theorem not_connectedSpace_bounding_tensorHom {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a')
    (g : b ⟶ b') [Nonempty (B.hom f).bounding.carrier] [Nonempty (B.hom g).bounding.carrier] :
    ¬ ConnectedSpace (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bounding.carrier :=
  not_connectedSpace_bounding_of_hom_isDisjointUnion (B.isTensorUnion.1 f g)

/-- Composition glues the bounding 3-manifolds along the bounding surface of the middle object:
the bounding 3-manifolds of `f` and of `g` cover that of `f ≫ g`, each point of the bounding
surface of the middle object gives a point where they meet, and they meet nowhere else. -/
theorem bounding_comp {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : b ⟶ c) :
    range (B.bicategoryCells.boundInl f g) ∪ range (B.bicategoryCells.boundInr f g) = univ ∧
      (∀ y : (B.obj b).bounding.carrier,
        B.bicategoryCells.boundInl f g ((B.hom f).collarOut (Manifold.halfLineMk 0, y)) =
          B.bicategoryCells.boundInr f g ((B.hom g).collarIn (Manifold.halfLineMk 0, y))) ∧
      (IsEmpty (B.obj b).bounding.carrier →
        Disjoint (range (B.bicategoryCells.boundInl f g))
          (range (B.bicategoryCells.boundInr f g))) := by
  obtain ⟨-, -, ⟨hcov, hmeet⟩, -⟩ := (B.bicategoryCells.isGluing f g).2.1
  refine ⟨hcov, fun y => (hmeet _ _).2 ⟨y, rfl, rfl⟩, fun he => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨y, -⟩ := (hmeet p q).1 hq.symm
  exact he.elim y

/-- If the middle object has a point and the bounding 3-manifolds of `f` and of `g` are
connected, then so is the bounding 3-manifold of `f ≫ g`: the two are glued, not set side by
side. -/
theorem connectedSpace_bounding_comp {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : b ⟶ c)
    [Nonempty (B.obj b).manifold.carrier] [ConnectedSpace (B.hom f).bounding.carrier]
    [ConnectedSpace (B.hom g).bounding.carrier] :
    ConnectedSpace (B.hom (f ≫ g)).bounding.carrier := by
  obtain ⟨⟨hc1, hc2⟩, -, ⟨hcov, -⟩, -⟩ := (B.bicategoryCells.isGluing f g).2.1
  obtain ⟨x⟩ := ‹Nonempty (B.obj b).manifold.carrier›
  have hy := (bounding_comp B f g).2.1 ((B.obj b).bounding.outEnd x)
  have hne : (range (B.bicategoryCells.boundInl f g) ∩
      range (B.bicategoryCells.boundInr f g)).Nonempty :=
    ⟨_, mem_range_self _, ⟨_, hy.symm⟩⟩
  have hu := IsConnected.union hne (isConnected_range hc1) (isConnected_range hc2)
  rw [hcov] at hu
  exact connectedSpace_iff_univ.2 hu

/-- The bounding 3-manifold of `f ≫ g` is determined by gluing: continuous maps out of those of
`f` and of `g` which agree along the bounding surface of the middle object give exactly one map
out of it, and this map is continuous. -/
theorem existsUnique_desc_bounding_comp {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b)
    (g : b ⟶ c) {Y : Type} [TopologicalSpace Y] (u : (B.hom f).bounding.carrier → Y)
    (v : (B.hom g).bounding.carrier → Y) (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ y : (B.obj b).bounding.carrier,
      u ((B.hom f).collarOut (Manifold.halfLineMk 0, y)) =
        v ((B.hom g).collarIn (Manifold.halfLineMk 0, y))) :
    ∃! w : (B.hom (f ≫ g)).bounding.carrier → Y, Continuous w ∧
      w ∘ B.bicategoryCells.boundInl f g = u ∧ w ∘ B.bicategoryCells.boundInr f g = v := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩, -⟩ := (B.bicategoryCells.isGluing f g).2.1
  set k₁ := B.bicategoryCells.boundInl f g
  set k₂ := B.bicategoryCells.boundInr f g
  have := (B.hom f).bounding.compactSpace
  have := (B.hom g).bounding.compactSpace
  have := (B.hom (f ≫ g)).bounding.t2Space
  let k : C((B.hom f).bounding.carrier ⊕ (B.hom g).bounding.carrier,
      (B.hom (f ≫ g)).bounding.carrier) := ⟨Sum.elim k₁ k₂, hc1.sumElim hc2⟩
  have hq : Topology.IsQuotientMap k :=
    Topology.IsQuotientMap.of_surjective_continuous
      (range_eq_univ.1 (by rw [ContinuousMap.coe_mk, Sum.elim_range, hcov])) k.continuous
  have hfac : Function.FactorsThrough (Sum.elim u v) k := by
    rintro (p | p) (q | q) h
    · rw [hi1 h]
    · obtain ⟨y, rfl, rfl⟩ := (hmeet p q).1 h
      exact huv y
    · obtain ⟨y, rfl, rfl⟩ := (hmeet q p).1 h.symm
      exact (huv y).symm
    · rw [hi2 h]
  let w := hq.lift ⟨Sum.elim u v, hu.sumElim hv⟩ hfac
  have hw : ∀ z, w (Sum.elim k₁ k₂ z) = Sum.elim u v z := fun z =>
    congrArg (fun F : C(_, Y) => F z) (hq.lift_comp ⟨Sum.elim u v, hu.sumElim hv⟩ hfac)
  refine ⟨w, ⟨w.continuous, funext fun p => hw (Sum.inl p), funext fun q => hw (Sum.inr q)⟩,
    fun w' hw' => funext fun z => ?_⟩
  obtain ⟨s | s, rfl⟩ := hq.surjective z
  · exact (congrFun hw'.2.1 s).trans (hw (Sum.inl s)).symm
  · exact (congrFun hw'.2.2 s).trans (hw (Sum.inr s)).symm

/-- In a gluing of two manifolds along a piece they meet exactly in that piece. -/
theorem range_inter_range_of_isPieceGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {X Y Z : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y] [TopologicalSpace Z]
    [ChartedSpace H Z] [IsManifold I 1 Z] {c₁ : EuclideanHalfSpace 1 × F → X}
    {c₂ : EuclideanHalfSpace 1 × F → Y} {oX : Manifold.Orientation I X}
    {oY : Manifold.Orientation I Y} {oZ : Manifold.Orientation I Z} {i : X → Z} {j : Y → Z}
    (h : IsPieceGluing I J c₁ c₂ oX oY oZ i j) :
    range i ∩ range j = range fun q => i (c₁ (Manifold.halfLineMk 0, q)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
    obtain ⟨s, rfl, -⟩ := (h.2.2.1.2 p q).1 hq.symm
    exact ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨mem_range_self _, _, ((h.2.2.1.2 _ _).2 ⟨s, rfl, rfl⟩).symm⟩

/-- **Vertical composition glues the bounding 4-manifolds.**  The composite of `η` and `θ` has a
representative whose bounding 4-manifold is covered by those of representatives of `η` and of `θ`,
and the two meet exactly in the bounding 3-manifold of the middle 1-cell. -/
theorem bounding_vcomp {a b : B.toSymMonBicat.carrier} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    ∃ (x : CSig.TwoHom (B.hom f) (B.hom g)) (y : CSig.TwoHom (B.hom g) (B.hom h))
      (z : CSig.TwoHom (B.hom f) (B.hom h)) (i : x.bounding.carrier → z.bounding.carrier)
      (j : y.bounding.carrier → z.bounding.carrier),
      (CSig.TwoClass.mk x = B.hom₂ η ∧ CSig.TwoClass.mk y = B.hom₂ θ ∧
        CSig.TwoClass.mk z = B.hom₂ (η ≫ θ)) ∧ (Injective i ∧ Injective j) ∧
      range i ∪ range j = univ ∧
      range i ∩ range j = range (i ∘ x.boundaryIncl ∘ x.inclTarget) := by
  obtain ⟨x, y, z, hx, hy, hz, -, -, i, j, -, -, -, h, -⟩ := B.bicategoryCells.isVComp η θ
  exact ⟨x, y, z, i, j, ⟨hx, hy, hz⟩, h.2.1, h.2.2.1.1, range_inter_range_of_isPieceGluing h⟩

/-- **Horizontal composition glues the bounding 4-manifolds**, along the product of the segment and
the bounding surface of the middle object. -/
theorem bounding_hcomp {a b c : B.toSymMonBicat.carrier} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ∃ (x : CSig.TwoHom (B.hom f) (B.hom f')) (y : CSig.TwoHom (B.hom g) (B.hom g'))
      (z : CSig.TwoHom (B.hom (f ≫ g)) (B.hom (f' ≫ g')))
      (i : x.bounding.carrier → z.bounding.carrier) (j : y.bounding.carrier → z.bounding.carrier),
      (CSig.TwoClass.mk x = B.hom₂ η ∧ CSig.TwoClass.mk y = B.hom₂ θ ∧
        CSig.TwoClass.mk z = B.hom₂ ((η ▷ g) ≫ (f' ◁ θ))) ∧ (Injective i ∧ Injective j) ∧
      range i ∪ range j = univ ∧
      range i ∩ range j = range (i ∘ x.boundaryIncl ∘ x.inclOut) := by
  obtain ⟨x, y, z, hx, hy, hz, -, -, i, j, -, h, -⟩ := B.bicategoryCells.isHComp η θ
  exact ⟨x, y, z, i, j, ⟨hx, hy, hz⟩, h.2.1, h.2.2.1.1, range_inter_range_of_isPieceGluing h⟩

/-- The surface of `f` lies in the boundary of the bounding 3-manifold of a composite `f ≫ g`
as it lies in the boundary of the bounding 3-manifold of `f`. -/
theorem boundaryIncl_comp_inl {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : b ⟶ c)
    (p : (B.hom f).bordism.carrier) :
    (B.hom (f ≫ g)).boundaryIncl ((B.hom (f ≫ g)).inclBordism (B.cells.inl f g p)) =
      B.bicategoryCells.boundInl f g ((B.hom f).boundaryIncl ((B.hom f).inclBordism p)) :=
  (B.bicategoryCells.isGluing f g).2.2.2.1 p

/-- The surface of `g` lies in the boundary of the bounding 3-manifold of a composite `f ≫ g`
as it lies in the boundary of the bounding 3-manifold of `g`. -/
theorem boundaryIncl_comp_inr {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : b ⟶ c)
    (q : (B.hom g).bordism.carrier) :
    (B.hom (f ≫ g)).boundaryIncl ((B.hom (f ≫ g)).inclBordism (B.cells.inr f g q)) =
      B.bicategoryCells.boundInr f g ((B.hom g).boundaryIncl ((B.hom g).inclBordism q)) :=
  (B.bicategoryCells.isGluing f g).2.2.2.2.1 q

/-- The bounding 3-manifold of an identity 1-cell is the product `[0, 1] × F` over the bounding
surface `F` of the object, and the identity 2-cells have signature weight zero and the class
of the cylinder. -/
theorem hom_id_hom₂_id {a b : B.toSymMonBicat.carrier} (f : a ⟶ b) :
    (B.hom (𝟙 a)).IsProductOver id ∧ (B.hom₂ (𝟙 f)).HasZeroSignature ∧
      (B.hom₂ (𝟙 f)).bordismClass = TwoBordism.Class.id (B.hom f).bordism :=
  ⟨B.bicategoryCells.hom_id a, B.bicategoryCells.hom₂_id f, B.cells.hom₂_id f⟩

/-- Exactly one map from the bounding surface of `a ⊗ b` to that of `b ⊗ a` exchanges the
bounding surfaces of `a` and of `b`. -/
theorem existsUnique_swap (a b : B.toSymMonBicat.carrier) :
    ∃! Φ : (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier →
        (B.obj (B.toSymMonBicat.monoidal.tensorObj b a)).bounding.carrier,
      (∀ p, Φ (B.boundSumInl a b p) = B.boundSumInr b a p) ∧
        ∀ q, Φ (B.boundSumInr a b q) = B.boundSumInl b a q :=
  existsUnique_desc_of_isDisjointUnion (B.obj_tensor a b).1 (B.boundSumInr b a)
    (B.boundSumInl b a)

/-- The bounding 3-manifold of the symmetry of `a` and `b` is the product over the bounding
surface of `a ⊗ b`, read at the outgoing end through the map which exchanges the bounding
surfaces of `a` and of `b`. -/
theorem hom_braiding_swap (a b : B.toSymMonBicat.carrier)
    (Φ : (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier →
      (B.obj (B.toSymMonBicat.monoidal.tensorObj b a)).bounding.carrier)
    (h1 : ∀ p, Φ (B.boundSumInl a b p) = B.boundSumInr b a p)
    (h2 : ∀ q, Φ (B.boundSumInr a b q) = B.boundSumInl b a q) :
    (B.hom (B.toSymMonBicat.symmetric.braiding.bApp a b)).IsProductOver Φ := by
  obtain ⟨Ψ, ⟨hΨ1, hΨ2⟩, hΨ⟩ := (B.productCells.2.2.2 a b).1
  rwa [(existsUnique_swap B a b).unique ⟨h1, h2⟩ ⟨hΨ1, hΨ2⟩]

/-- The bounding surface of `1 ⊗ a` is the bounding surface of `a`, and the bounding 3-manifold
of the inverse of the left unitor at `a` is the product read through this identification. -/
theorem hom_leftUnitor_inv (a : B.toSymMonBicat.carrier) :
    Bijective (B.boundSumInr B.toSymMonBicat.monoidal.tensorUnit.unit a) ∧
      (B.hom (B.toSymMonBicat.monoidal.tensorUnit.leftUnitor.inv.app a)).IsProductOver
        (B.boundSumInr B.toSymMonBicat.monoidal.tensorUnit.unit a) := by
  have := (isEmpty_unit B).2
  exact ⟨(isDisjointUnion_iff_of_isEmpty.1
    (isDisjointUnion_symm (B.obj_tensor B.toSymMonBicat.monoidal.tensorUnit.unit a).1)).1,
    (B.productCells.2.1 a).2⟩

/-- The class `κ` has a representative which is the disjoint union of the representatives `x`
and `y`: its 3-dimensional bordism and its bounding 4-manifold are the disjoint unions of
theirs, by orientation-preserving diffeomorphisms from Mathlib's disjoint unions. -/
def HasSumRep {X Y X' Y' X'' Y'' : CSig.Obj} {f f' : CSig.Hom X Y} {g g' : CSig.Hom X' Y'}
    {h h' : CSig.Hom X'' Y''} (x : CSig.TwoHom f f') (y : CSig.TwoHom g g')
    (κ : CSig.TwoClass h h') : Prop :=
  ∃ (z : CSig.TwoHom h h') (j₁ : x.bordism.carrier → z.bordism.carrier)
    (j₂ : y.bordism.carrier → z.bordism.carrier) (i₁ : x.bounding.carrier → z.bounding.carrier)
    (i₂ : y.bounding.carrier → z.bounding.carrier),
    CSig.TwoClass.mk z = κ ∧
    (Bijective (Sum.elim j₁ j₂) ∧
      (x.bordism.orientation.sum y.bordism.orientation).Preserves z.bordism.orientation
        (Sum.elim j₁ j₂)) ∧
    Bijective (Sum.elim i₁ i₂) ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
        ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ (Sum.elim i₁ i₂) ∧
      (x.bounding.orientation.sum y.bounding.orientation).Preserves z.bounding.orientation
        (Sum.elim i₁ i₂)

/-- The tensor product of two 2-cells has a representative which is the disjoint union of a
representative of each: its bordism is the disjoint union of their bordisms and its bounding
4-manifold is the disjoint union of their bounding 4-manifolds. -/
theorem hom₂_tensor_sum {a a' b b' : B.toSymMonBicat.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ∃ (x : CSig.TwoHom (B.hom f) (B.hom f')) (y : CSig.TwoHom (B.hom g) (B.hom g')),
      CSig.TwoClass.mk x = B.hom₂ η ∧ CSig.TwoClass.mk y = B.hom₂ θ ∧
      HasSumRep x y
        (B.hom₂ (B.toSymMonBicat.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g')))) := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hd⟩ := B.isTensorUnion.2 η θ
  have h1 := isDisjointUnion_iff.1 hd.2.2.1
  exact ⟨x, y, hx, hy, z, j₁, j₂, i₁, i₂, hz, ⟨h1.1, h1.2.2⟩,
    isDisjointUnion_iff.1 hd.2.2.2.2.2.2.2.1⟩

/-- The 2-cell `η` has a representative whose bounding 4-manifold has no points. -/
def HasEmptyRep {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∃ x, CSig.TwoClass.mk x = B.hom₂ η ∧ IsEmpty x.bounding.carrier

/-- The tensor product of two 2-cells neither of which has a representative with an empty
bounding 4-manifold has a representative whose bounding 4-manifold is not connected: the
bounding 4-manifolds of the two 2-cells are set side by side, and not joined. -/
theorem not_connectedSpace_bounding_tensor₂ {a a' b b' : B.toSymMonBicat.carrier}
    {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g')
    (hη : ¬ HasEmptyRep B η) (hθ : ¬ HasEmptyRep B θ) :
    ∃ z, CSig.TwoClass.mk z =
        B.hom₂ (B.toSymMonBicat.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) ∧
      ¬ ConnectedSpace z.bounding.carrier := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hd⟩ := B.isTensorUnion.2 η θ
  obtain ⟨p⟩ : Nonempty x.bounding.carrier := not_isEmpty_iff.1 fun h => hη ⟨x, hx, h⟩
  obtain ⟨q⟩ : Nonempty y.bounding.carrier := not_isEmpty_iff.1 fun h => hθ ⟨y, hy, h⟩
  exact ⟨z, hz, not_connectedSpace_bounding_of_twoHom_isDisjointUnion p q hd⟩

/-- The map `Φ` carries the three summands of the bounding surface of `(a ⊗ b) ⊗ c` to the
corresponding summands of the bounding surface of `a ⊗ (b ⊗ c)`. -/
def MatchesSummands (a b c : B.toSymMonBicat.carrier)
    (Φ : (B.obj (B.toSymMonBicat.monoidal.tensorObj
        (B.toSymMonBicat.monoidal.tensorObj a b) c)).bounding.carrier →
      (B.obj (B.toSymMonBicat.monoidal.tensorObj a
        (B.toSymMonBicat.monoidal.tensorObj b c))).bounding.carrier) : Prop :=
  (∀ p, Φ (B.boundSumInl _ c (B.boundSumInl a b p)) = B.boundSumInl a _ p) ∧
  (∀ q, Φ (B.boundSumInl _ c (B.boundSumInr a b q)) = B.boundSumInr a _ (B.boundSumInl b c q)) ∧
  ∀ r, Φ (B.boundSumInr _ c r) = B.boundSumInr a _ (B.boundSumInr b c r)

/-- The map `Ψ` carries the three summands of the bounding surface of `a ⊗ (b ⊗ c)` to the
corresponding summands of the bounding surface of `(a ⊗ b) ⊗ c`. -/
def MatchesSummandsInv (a b c : B.toSymMonBicat.carrier)
    (Ψ : (B.obj (B.toSymMonBicat.monoidal.tensorObj a
        (B.toSymMonBicat.monoidal.tensorObj b c))).bounding.carrier →
      (B.obj (B.toSymMonBicat.monoidal.tensorObj
        (B.toSymMonBicat.monoidal.tensorObj a b) c)).bounding.carrier) : Prop :=
  (∀ p, Ψ (B.boundSumInl a _ p) = B.boundSumInl _ c (B.boundSumInl a b p)) ∧
  (∀ q, Ψ (B.boundSumInr a _ (B.boundSumInl b c q)) = B.boundSumInl _ c (B.boundSumInr a b q)) ∧
  ∀ r, Ψ (B.boundSumInr a _ (B.boundSumInr b c r)) = B.boundSumInr _ c r

/-- Every point of the bounding surface of `x ⊗ y` lies in the bounding surface of `x` or in
that of `y`. -/
theorem exists_boundSum_eq {x y : B.toSymMonBicat.carrier}
    (w : (B.obj (B.toSymMonBicat.monoidal.tensorObj x y)).bounding.carrier) :
    (∃ p, B.boundSumInl x y p = w) ∨ ∃ q, B.boundSumInr x y q = w := by
  obtain ⟨s, hs⟩ := (isDisjointUnion_iff.1 (B.obj_tensor x y).1).1.2 w
  rcases s with p | q
  · exact Or.inl ⟨p, hs⟩
  · exact Or.inr ⟨q, hs⟩

/-- A map which matches the three summands of the bounding surface of `(a ⊗ b) ⊗ c` with those
of `a ⊗ (b ⊗ c)` is a bijection. -/
theorem bijective_of_matchesSummands (a b c : B.toSymMonBicat.carrier) {Φ}
    (hΦ : MatchesSummands B a b c Φ) : Bijective Φ := by
  obtain ⟨h1, h2, h3⟩ := hΦ
  obtain ⟨-, Ψ, hm, -⟩ := B.productCells.1 a b c
  obtain ⟨k1, k2, k3⟩ : MatchesSummandsInv B a b c Ψ := hm
  refine ⟨LeftInverse.injective (g := Ψ) fun w => ?_,
    RightInverse.surjective (g := Ψ) fun w => ?_⟩
  · rcases exists_boundSum_eq B w with ⟨u, rfl⟩ | ⟨r, rfl⟩
    · rcases exists_boundSum_eq B u with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [h1, k1]
      · rw [h2, k2]
    · rw [h3, k3]
  · rcases exists_boundSum_eq B w with ⟨p, rfl⟩ | ⟨u, rfl⟩
    · rw [k1, h1]
    · rcases exists_boundSum_eq B u with ⟨q, rfl⟩ | ⟨r, rfl⟩
      · rw [k2, h2]
      · rw [k3, h3]

/-- The bounding 3-manifold of the associator of three objects is the product over the bounding
surface of `(a ⊗ b) ⊗ c`, read at the outgoing end through a map onto the bounding surface of
`a ⊗ (b ⊗ c)` which matches the three summands. -/
theorem hom_assoc_matchesSummands (a b c : B.toSymMonBicat.carrier) :
    ∃ Φ, MatchesSummands B a b c Φ ∧
      (B.hom (B.toSymMonBicat.monoidal.assocApp a b c)).IsProductOver Φ := by
  obtain ⟨⟨Φ, hm, hΦ⟩, -⟩ := B.productCells.1 a b c
  exact ⟨Φ, hm, hΦ⟩

/-- The bounding 3-manifold of the inverse associator of three objects is the product over the
bounding surface of `a ⊗ (b ⊗ c)`, read at the outgoing end through a map onto the bounding
surface of `(a ⊗ b) ⊗ c` which matches the three summands. -/
theorem hom_assocInv_matchesSummands (a b c : B.toSymMonBicat.carrier) :
    ∃ Ψ, MatchesSummandsInv B a b c Ψ ∧
      (B.hom (B.toSymMonBicat.monoidal.assocInvApp a b c)).IsProductOver Ψ := by
  obtain ⟨-, Ψ, hm, hΨ⟩ := B.productCells.1 a b c
  exact ⟨Ψ, hm, hΨ⟩

/-- A 2-cell of signature weight zero has a representative whose bounding 4-manifold, as a
whole, has signature zero. -/
theorem exists_isSignature_of_hasZeroSignature {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {η : f ⟶ g} (h : (B.hom₂ η).HasZeroSignature) :
    ∃ x, CSig.TwoClass.mk x = B.hom₂ η ∧
      Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0 := by
  obtain ⟨x, hx, h0⟩ := h
  exact ⟨x, hx, h0 ⊤ isClosed_univ⟩

/-- The 2-cell `η` has a representative whose bounding 4-manifold, taken as a whole, has
signature zero. -/
def HasZeroRep {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∃ x, CSig.TwoClass.mk x = B.hom₂ η ∧
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) 0

/-- A 2-cell of signature weight zero has a representative whose bounding 4-manifold, as a
whole, has signature zero. -/
theorem hasZeroRep_of_hasZeroSignature {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {η : f ⟶ g} (h : (B.hom₂ η).HasZeroSignature) : HasZeroRep B η :=
  exists_isSignature_of_hasZeroSignature B h

/-- The comparison 2-cells of the tensor product, `𝟙 ⊗ 𝟙 ⟶ 𝟙` and
`(f ≫ f') ⊗ (g ≫ g') ⟶ (f ⊗ g) ≫ (f' ⊗ g')`, have representatives whose bounding 4-manifolds
have signature zero. -/
theorem hasZeroRep_tensor_cells {a a' a'' b b' b'' : B.toSymMonBicat.carrier}
    (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    HasZeroRep B (B.toSymMonBicat.monoidal.tensorIdIso a b).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.1 a b),
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.1 f f' g g')⟩

/-- The pentagonator and the three 2-unitors have representatives whose bounding 4-manifolds
have signature zero. -/
theorem hasZeroRep_pentagonator_twoUnitors (a b c d : B.toSymMonBicat.carrier) :
    HasZeroRep B (B.toSymMonBicat.monoidal.pentagonator.app a b c d).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.twoUnitors.leftApp a b).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.twoUnitors.middleApp a b).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.twoUnitors.rightApp a b).hom :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.1 a b c d),
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.1 a b).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.1 a b).2.1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.1 a b).2.2⟩

/-- The two hexagonators and the syllepsis have representatives whose bounding 4-manifolds have
signature zero. -/
theorem hasZeroRep_hexagonators_syllepsis (a b c : B.toSymMonBicat.carrier) :
    HasZeroRep B (B.toSymMonBicat.symmetric.hexagonators.hexR a b c).hom ∧
      HasZeroRep B (B.toSymMonBicat.symmetric.hexagonators.hexS a b c).hom ∧
      HasZeroRep B (B.toSymMonBicat.symmetric.syllepsis.app a b).hom :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.2.2.1 a b c).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.2.2.1 a b c).2,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.2.2.2 a b)⟩

/-- The naturality 2-cells of the associator, of the two unitors and of the symmetry have
representatives whose bounding 4-manifolds have signature zero. -/
theorem hasZeroRep_naturality_cells {a a' b b' c c' : B.toSymMonBicat.carrier}
    (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    HasZeroRep B (B.toSymMonBicat.monoidal.assocNat f g h).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.lNat f).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.rNat f).hom ∧
      HasZeroRep B (B.toSymMonBicat.symmetric.braiding.bNat f g).hom :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.1 f g h),
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.1 f),
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.1 f),
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.1 f g)⟩

/-- The units and counits of the adjoint equivalences of the associator and of the symmetry
have representatives whose bounding 4-manifolds have signature zero. -/
theorem hasZeroRep_assoc_braiding_units (a b c : B.toSymMonBicat.carrier) :
    HasZeroRep B (B.toSymMonBicat.monoidal.assocUnitIso a b c).hom ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.assocCounitIso a b c).hom ∧
      HasZeroRep B (B.toSymMonBicat.symmetric.braiding.unit.hom.as.app (a, b)) ∧
      HasZeroRep B (B.toSymMonBicat.symmetric.braiding.bCounitIso a b).hom :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.1 a b c).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.1 a b c).2,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.2.1 a b).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.2.2.2.1 a b).2⟩

/-- The unit and the counit of the adjoint equivalence of the left unitor have representatives
whose bounding 4-manifolds have signature zero. -/
theorem hasZeroRep_leftUnitor_units (a : B.toSymMonBicat.carrier) :
    HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.leftUnitor.unit.hom.as.app a) ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.leftUnitor.counit.hom.as.app a) :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.1 a).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.1 a).2⟩

/-- The unit and the counit of the adjoint equivalence of the right unitor have representatives
whose bounding 4-manifolds have signature zero. -/
theorem hasZeroRep_rightUnitor_units (a : B.toSymMonBicat.carrier) :
    HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.rightUnitor.unit.hom.as.app a) ∧
      HasZeroRep B (B.toSymMonBicat.monoidal.tensorUnit.rightUnitor.counit.hom.as.app a) :=
  ⟨hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.1 a).1,
    hasZeroRep_of_hasZeroSignature B (B.zeroWeightCells.2.2.2.2.2.2.2.2.1 a).2⟩

/-- The symmetry is not an identity: for an object with points, the symmetry of the object
with itself is a 1-cell other than the identity of its square, as its bounding 3-manifold
joins each summand at one end to the other summand at the other end. -/
theorem braiding_ne_id (a : B.toSymMonBicat.carrier) [Nonempty (B.obj a).manifold.carrier] :
    B.toSymMonBicat.symmetric.braiding.bApp a a ≠
      𝟙 (B.toSymMonBicat.monoidal.tensorObj a a) := by
  intro h
  obtain ⟨Φ, ⟨h₁, -⟩, hΦ⟩ := (B.productCells.2.2.2 a a).1
  rw [h] at hΦ
  obtain ⟨x⟩ := ‹Nonempty (B.obj a).manifold.carrier›
  have hd := (B.obj_tensor a a).1
  have hmem := apply_mem_connectedComponent_of_isProductOver
    (B.bicategoryCells.hom_id _) hΦ (B.boundSumInl a a ((B.obj a).bounding.outEnd x))
  rw [h₁] at hmem
  have ho : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      [ChartedSpace (EuclideanHalfSpace (1 + 1)) Y]
      [ChartedSpace (EuclideanHalfSpace (1 + 1)) Z] {j : Y → Z},
      IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ j → IsOpen (range j) :=
    fun hj => IsLocalDiffeomorph.isOpen_range hj
  have hcl : IsClopen (range (B.boundSumInl a a)) :=
    ⟨by rw [← isOpen_compl_iff, hd.2.1.compl_eq]; exact ho hd.2.2.2.1, ho hd.2.2.1.1⟩
  exact disjoint_left.1 hd.2.1.disjoint
    (hcl.connectedComponent_subset (mem_range_self _) hmem) (mem_range_self _)

/-- The endomorphisms of the unit object are not trivial: the torus with the solid torus is an
endomorphism which differs from the identity, from its square and from its tensor square, as
composites and tensor products of closed surfaces are disjoint unions. -/
theorem exists_endo_unit :
    ∃ t : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ B.toSymMonBicat.monoidal.tensorUnit.unit,
      ConnectedSpace (B.hom t).bounding.carrier ∧ t ≠ 𝟙 _ ∧
      ¬ ConnectedSpace (B.hom (t ≫ t)).bounding.carrier ∧ t ≫ t ≠ t ∧
      ¬ ConnectedSpace (B.hom (B.toSymMonBicat.monoidal.tensorHom t t)).bounding.carrier := by
  obtain ⟨hM, hF⟩ := isEmpty_unit B
  refine ⟨B.hom.symm (SolidTorus.hom _ _), ?_⟩
  set t := B.hom.symm (SolidTorus.hom (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)
    (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)) with ht
  have hcon : ConnectedSpace (B.hom t).bounding.carrier := by
    rw [ht, Equiv.apply_symm_apply]
    exact SolidTorus.connectedSpace_solidTorus
  have hne : Nonempty (B.hom t).bounding.carrier := hcon.toNonempty
  have hsq : ¬ ConnectedSpace (B.hom (t ≫ t)).bounding.carrier := by
    intro hc
    obtain ⟨hu, -, hdis⟩ := bounding_comp B t t
    obtain ⟨⟨hc₁, hc₂⟩, -⟩ := (B.bicategoryCells.isGluing t t).2.1
    have := (B.hom t).bounding.compactSpace
    have := (B.hom (t ≫ t)).bounding.t2Space
    have hclop : IsClopen (range (B.bicategoryCells.boundInl t t)) := by
      refine ⟨(isCompact_range hc₁).isClosed, ?_⟩
      rw [eq_compl_iff_isCompl.2 ⟨hdis hF, codisjoint_iff.2 hu⟩]
      exact (isCompact_range hc₂).isClosed.isOpen_compl
    rcases isClopen_iff.1 hclop with h0 | h1
    · exact (range_nonempty _).ne_empty h0
    · obtain ⟨q⟩ := hne
      exact disjoint_left.1 (hdis hF) (h1 ▸ mem_univ (B.bicategoryCells.boundInr t t q))
        (mem_range_self q)
  refine ⟨hcon, fun h => ?_, hsq, fun h => hsq (by rw [h]; exact hcon),
    not_connectedSpace_bounding_tensorHom B t t⟩
  obtain ⟨-, -, e, -⟩ := B.bicategoryCells.hom_id B.toSymMonBicat.monoidal.tensorUnit.unit
  obtain ⟨q⟩ := hne
  rw [h] at q
  exact hF.elim (e.symm q).2

/-- There is a 2-cell on the identity of the unit object which is not the identity: the 3-torus
with a bounding 4-manifold.  The 2-cells are 3-manifolds, not only their boundaries. -/
theorem exists_twoCell_ne_id :
    ∃ η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
        𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit, η ≠ 𝟙 _ := by
  obtain ⟨hM, hF⟩ := isEmpty_unit B
  let u := B.toSymMonBicat.monoidal.tensorUnit.unit
  have hemp : IsEmpty (B.hom (𝟙 u)).closed.carrier := by
    obtain ⟨-, -, e, -⟩ := B.bicategoryCells.hom_id u
    have : IsEmpty (B.hom (𝟙 u)).bounding.carrier := ⟨fun w => hF.elim (e.symm w).2⟩
    exact ⟨fun p => isEmptyElim ((B.hom (𝟙 u)).boundaryIncl p)⟩
  refine ⟨B.hom₂.symm (CSig.TwoClass.mk (SolidTorus.twoHom _ _)), fun h => ?_⟩
  have h1 := congrArg (fun η => (B.hom₂ η).bordismClass) h
  simp only [Equiv.apply_symm_apply] at h1
  rw [B.cells.hom₂_id] at h1
  obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h1
  have hT : ConnectedSpace SolidTorus.ThreeTorus := inferInstance
  obtain ⟨p⟩ := hT.toNonempty
  exact ((B.hom (𝟙 u)).isEmpty_bordism).elim (ψ p).2

/-- The 2-cells are finer than classes of 3-dimensional bordisms: real projective three-space
bounds connected 4-manifolds of signatures `1` and `-1`, so there are two different 2-cells on
the identity of the unit object with the same class of bordisms, and neither has signature
weight zero.  The classes do not forget the bounding 4-manifold. -/
theorem exists_twoCells_of_bordismClass_eq :
    ∃ η η' : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
        𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit,
      (B.hom₂ η).bordismClass = (B.hom₂ η').bordismClass ∧ η ≠ η' ∧
        ¬ (B.hom₂ η).HasZeroSignature ∧ ¬ (B.hom₂ η').HasZeroSignature := by
  obtain ⟨hM, hF⟩ := isEmpty_unit B
  let u := B.toSymMonBicat.monoidal.tensorUnit.unit
  have hemp : IsEmpty (B.hom (𝟙 u)).closed.carrier := by
    obtain ⟨-, -, e, -⟩ := B.bicategoryCells.hom_id u
    have : IsEmpty (B.hom (𝟙 u)).bounding.carrier := ⟨fun w => hF.elim (e.symm w).2⟩
    exact ⟨fun p => isEmptyElim ((B.hom (𝟙 u)).boundaryIncl p)⟩
  obtain ⟨o, W, W', hW, hW', hs, hs'⟩ := SignatureQuadric.exists_bounding
  have hP : ConnectedSpace SignatureQuadric.Projective :=
    inferInstanceAs (ConnectedSpace Skein.RP3.Space)
  have hcw : ∀ V : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective o,
      ConnectedSpace V.carrier →
      IsComponentwise fun p => V.collar (Manifold.halfLineMk 0, p) := fun V _ =>
    ⟨fun w => ⟨hP.toNonempty.some, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ _⟩,
      fun x y _ => by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ _⟩
  let x : CSig.TwoHom (B.hom (𝟙 u)) (B.hom (𝟙 u)) :=
    CSig.TwoHom.ofClosed _ _ SignatureQuadric.Projective o W (hcw W hW)
  let y : CSig.TwoHom (B.hom (𝟙 u)) (B.hom (𝟙 u)) :=
    CSig.TwoHom.ofClosed _ _ SignatureQuadric.Projective o W' (hcw W' hW')
  have htop : ∀ (V : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective o) (n t : ℤ),
      (∀ r, Manifold.IsSignature 1 V.orientation r ↔ r = n) →
      (Manifold.IsSignature 1 (V.orientation.restrictOpens ⊤) t ↔ t = n) := fun V n t hV => by
    refine ⟨fun h => (hV t).1 (h.map_diffeomorph
      (Manifold.diffeomorphOpensTop ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) V.carrier ∞).symm
      (V.orientation.restrictOpens_preserves ⊤) rfl), ?_⟩
    rintro rfl
    exact ((hV t).2 rfl).map_diffeomorph _ V.orientation.preserves_diffeomorphOpensTop rfl
  have hnz : ∀ z : CSig.TwoHom (B.hom (𝟙 u)) (B.hom (𝟙 u)),
      ¬ Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens ⊤) 0 →
      ¬ (CSig.TwoClass.mk z).HasZeroSignature := fun z hz h =>
    hz ((CSig.TwoClass.hasZeroSignature_mk_iff z).1 h ⊤ isClosed_univ)
  refine ⟨B.hom₂.symm (CSig.TwoClass.mk x), B.hom₂.symm (CSig.TwoClass.mk y), ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    rfl
  · intro h
    have h1 := B.hom₂.symm.injective h
    have h2 := (CSig.TwoClass.isSignature_iff_of_mk_eq_mk h1).1 ((htop W 1 1 hs).2 rfl)
    exact absurd ((htop W' (-1) 1 hs').1 h2) (by decide)
  · rw [Equiv.apply_symm_apply]
    exact hnz x fun h => absurd ((htop W 1 0 hs).1 h) (by decide)
  · rw [Equiv.apply_symm_apply]
    exact hnz y fun h => absurd ((htop W' (-1) 0 hs').1 h) (by decide)

end Bundle

end BordismB.SignatureBicategorySanity
