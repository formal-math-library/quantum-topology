/-
Disjoint unions of the objects and of the 1-morphisms of the componentwise-signature bordism
bicategory.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.Bordism.TwoClosed

/-!
# Disjoint unions of cells with bounding manifolds

Two objects of the componentwise-signature bordism bicategory have a disjoint union: the
disjoint union of their 1-manifolds, bounded by the disjoint union of their bounding surfaces.
Two 1-morphisms have one as well, over the disjoint unions of their ends: its surface, its
closed-up surface and its bounding 3-manifold are those of the two, side by side, with the
collars of both.

## Main definitions

* `BordismB.CSig.Obj.sum A B`: the disjoint union of two objects.
* `BordismB.CSig.Hom.sum f g`: the disjoint union of two 1-morphisms, from `A.sum A'` to
  `B.sum B'`.

## Main results

* `BordismB.CSig.IsClosedUpSurface.sum`: closing up commutes with disjoint unions.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Relabel

variable {m : ℕ} {M' : ClosedOrientedManifold m}

/-- A disjoint union with relabelled incoming end, reversed, is the disjoint union of the
reversed bordisms with the same relabelling of the outgoing end. -/
theorem reverse_relabelIn_sum {M₁ N₁ M₂ N₂ : ClosedOrientedManifold m} (W : BordismB M₁ N₁)
    (W' : BordismB M₂ N₂) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M₁.sum M₂).carrier)
    (hf : M'.orientation.Preserves (M₁.sum M₂).orientation f)
    (hf' : (M₁.sum M₂).orientation.Preserves M'.orientation f.symm) :
    ((W.sum W').relabelIn f hf).reverse = (W.reverse.sum W'.reverse).relabelOut f.symm hf' := by
  simp only [BordismB.reverse, BordismB.relabelIn, BordismB.relabelOut, BordismB.sum]
  congr 1
  exact Manifold.Orientation.neg_sum _ _

end Relabel

namespace CSig

open ClosedOrientedManifold (empty)

/-- The diffeomorphism from the 1-manifold without points to two copies of it. -/
def emptyDiffeomorph : (empty 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ ((empty 1).sum (empty 1)).carrier :=
  (ClosedOrientedManifold.emptySum (empty 1)).symm

/-- The map between manifolds without points preserves the orientations. -/
theorem preserves_emptyDiffeomorph :
    (empty 1).orientation.Preserves ((empty 1).sum (empty 1)).orientation emptyDiffeomorph :=
  Manifold.Orientation.preserves_of_isEmpty _ _ _

/-- The inverse of the map between manifolds without points preserves the orientations. -/
theorem preserves_emptyDiffeomorph_symm :
    ((empty 1).sum (empty 1)).orientation.Preserves (empty 1).orientation emptyDiffeomorph.symm :=
  haveI : IsEmpty ((empty 1).sum (empty 1)).carrier := inferInstanceAs (IsEmpty (Empty ⊕ Empty))
  Manifold.Orientation.preserves_of_isEmpty _ _ _

/-- The disjoint union of two objects: the disjoint union of the 1-manifolds, with the disjoint
union of the bounding surfaces, a surface each of whose components contains exactly one
component of the boundary. -/
def Obj.sum (A B : Obj) : Obj where
  manifold := A.manifold.sum B.manifold
  bounding :=
    (A.bounding.sum B.bounding).relabelIn emptyDiffeomorph preserves_emptyDiffeomorph
  componentwise := by
    have h : IsComponentwise (Sum.map A.bounding.outEnd B.bounding.outEnd) :=
      A.componentwise.sumMap B.componentwise
    refine (congrArg IsComponentwise (funext fun p => ?_)).mp h
    cases p <;> rfl

/-- The disjoint union of two closed oriented surfaces, as a bordism between manifolds without
points. -/
def closedSum (C C' : BordismB (empty 1) (empty 1)) : BordismB (empty 1) (empty 1) :=
  ((C.sum C').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph).relabelOut
    emptyDiffeomorph.symm preserves_emptyDiffeomorph_symm

/-- Closing up commutes with disjoint unions. -/
theorem IsClosedUpSurface.sum {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold 1}
    {F₀ : BordismB (empty 1) Y₀} {S : BordismB Y₀ Y₁} {F₁ : BordismB (empty 1) Y₁}
    {C : BordismB (empty 1) (empty 1)} {iIn : F₀.carrier → C.carrier}
    {iS : S.carrier → C.carrier} {iOut : F₁.reverse.carrier → C.carrier}
    {F₀' : BordismB (empty 1) Y₀'} {S' : BordismB Y₀' Y₁'} {F₁' : BordismB (empty 1) Y₁'}
    {C' : BordismB (empty 1) (empty 1)} {iIn' : F₀'.carrier → C'.carrier}
    {iS' : S'.carrier → C'.carrier} {iOut' : F₁'.reverse.carrier → C'.carrier}
    (h : IsClosedUpSurface F₀ S F₁ C iIn iS iOut)
    (h' : IsClosedUpSurface F₀' S' F₁' C' iIn' iS' iOut') :
    IsClosedUpSurface ((F₀.sum F₀').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph)
      (S.sum S') ((F₁.sum F₁').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph)
      (closedSum C C') (Sum.map iIn iIn') (Sum.map iS iS') (Sum.map iOut iOut') := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, hI, hS⟩ := h
  obtain ⟨G', a₁', a₂', c', h₁', h₂', hI', hS'⟩ := h'
  refine ⟨(G.sum G').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph, Sum.map a₁ a₁',
    Sum.map a₂ a₂', Sum.map c c',
    (h₁.sum h₁').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph, ?_, ?_, ?_⟩
  · have h₃ := (((h₂.sum h₂').relabelIn emptyDiffeomorph
      preserves_emptyDiffeomorph).relabelOut emptyDiffeomorph.symm
        preserves_emptyDiffeomorph_symm)
    have key : ∀ {W W' : BordismB (Y₁.sum Y₁') (empty 1)}, W = W' →
        ∀ (j : W.carrier → (closedSum C C').carrier) (j' : W'.carrier → (closedSum C C').carrier),
          HEq j j' →
          IsGluing ((G.sum G').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph) W
            (closedSum C C') (Sum.map c c') j →
          IsGluing ((G.sum G').relabelIn emptyDiffeomorph preserves_emptyDiffeomorph) W'
            (closedSum C C') (Sum.map c c') j' := by
      rintro W _ rfl j j' hj hW
      obtain rfl := eq_of_heq hj
      exact hW
    exact key (reverse_relabelIn_sum F₁ F₁' emptyDiffeomorph preserves_emptyDiffeomorph
      preserves_emptyDiffeomorph_symm).symm _ _ HEq.rfl h₃
  · rw [hI, hI']
    exact (Sum.map_comp_map c c' a₁ a₁').symm
  · rw [hS, hS']
    exact (Sum.map_comp_map c c' a₂ a₂').symm

/-- The boundary of a bordism with corners whose source and sides have no points consists of
the points of the collar of its target at half-line coordinate `0`. -/
theorem boundary_eq_targetCollar {S T : BordismB (empty 1) (empty 1)} [IsEmpty S.carrier]
    (W : TwoBordism S T) :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier = W.targetCollar '' {p | p.1.1 0 = 0} := by
  have := isEmpty_cylinder_carrier (empty 1)
  rw [W.boundary_eq]
  have h1 : W.sourceCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  have h2 : W.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  have h3 : W.outCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h1, h2, h3, empty_union, union_empty, union_empty]

/-- The disjoint union of bounding 3-manifolds of two closed surfaces, a bounding 3-manifold of
their disjoint union with the disjoint union of the two collars. -/
def boundingSum {C C' : BordismB (empty 1) (empty 1)}
    (W : TwoBordism (emptyBordism (empty 1) (empty 1)) C)
    (W' : TwoBordism (emptyBordism (empty 1) (empty 1)) C') :
    TwoBordism (emptyBordism (empty 1) (empty 1)) (closedSum C C') :=
  haveI := isEmpty_cylinder_carrier (empty 1)
  { carrier := W.carrier ⊕ W'.carrier
    orientation := W.orientation.sum W'.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := Manifold.sumCollar W.targetCollar W'.targetCollar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar :=
      Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_targetCollar
        W'.isLocalDiffeomorph_targetCollar
    injective_targetCollar :=
      Manifold.injective_sumCollar W.injective_targetCollar W'.injective_targetCollar
    reverses_targetCollar :=
      Manifold.Orientation.reverses_sumCollar W.reverses_targetCollar W'.reverses_targetCollar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [ModelWithCorners.boundary_disjointUnion, boundary_eq_targetCollar W,
        boundary_eq_targetCollar W']
      refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (union_eq_self_of_subset_left ?_).symm
        (union_eq_self_of_subset_left ?_).symm)
      · refine Eq.trans ?_ (union_eq_self_of_subset_right ?_).symm
        · exact (Manifold.image_sumCollar W.targetCollar W'.targetCollar
            {t : EuclideanHalfSpace 1 | t.1 0 = 0}).symm
        · rintro _ ⟨p, -, rfl⟩
          exact isEmptyElim p.2
      · rintro _ ⟨p, -, rfl⟩
        exact isEmptyElim p.2
      · rintro _ ⟨p, -, rfl⟩
        exact isEmptyElim p.2 }

variable {A B A' B' : Obj}

/-- The disjoint union of two 1-morphisms, from the disjoint union of their sources to that of
their targets: the surfaces, the closed-up surfaces and the bounding 3-manifolds side by side,
with the collars of both. -/
def Hom.sum (f : Hom A B) (g : Hom A' B') : Hom (A.sum A') (B.sum B') where
  bordism := f.bordism.sum g.bordism
  closed := closedSum f.closed g.closed
  inclIn := Sum.map f.inclIn g.inclIn
  inclBordism := Sum.map f.inclBordism g.inclBordism
  inclOut := Sum.map f.inclOut g.inclOut
  isClosedUp := f.isClosedUp.sum g.isClosedUp
  bounding := boundingSum f.bounding g.bounding
  componentwise := by
    refine (congrArg IsComponentwise (funext fun p => ?_)).mp
      (f.componentwise.sumMap g.componentwise)
    cases p <;> rfl

end CSig

end BordismB
