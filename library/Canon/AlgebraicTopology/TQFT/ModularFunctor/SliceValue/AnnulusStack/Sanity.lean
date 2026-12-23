import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue.AnnulusStack
import Canon.Lemmas.ExtendedSurface.CrossingVanishing

open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

/-- The lagrangian of `A^n` is all of `H₁(A^n; ℝ)`, as for `H₁(A) ⊕ ⋯ ⊕ H₁(A)` (`L_A = H₁(A)`).
Catalogue: qt-con-the-n-fold-disjoint-union-a-n-of-the-standard-extended-annul. -/
theorem AnnulusStack.lagrangian_eq_top {A : StandardSurface 2} {ι : Type}
    (S : AnnulusStack A ι) : S.surface.lagrangian = ⊤ :=
  top_le_iff.mp (S.surface.maximal_isotropic.2 (fun x _ y _ => by simp [S.form_eq_zero]) le_top)

/-- `A⁰ = ∅`: with no copies the surface is empty.
Catalogue: qt-con-the-n-fold-disjoint-union-a-n-of-the-standard-extended-annul. -/
theorem AnnulusStack.isEmpty_carrier {A : StandardSurface 2} {ι : Type} [IsEmpty ι]
    (S : AnnulusStack A ι) : IsEmpty S.surface.carrier :=
  ⟨fun x => isEmptyElim (S.split x).1⟩

/-- `A^n` has `2n` boundary circles.
Catalogue: qt-con-the-n-fold-disjoint-union-a-n-of-the-standard-extended-annul. -/
theorem AnnulusStack.card_boundaryIndex {A : StandardSurface 2} {n : ℕ}
    (S : AnnulusStack A (Fin n)) : Nat.card S.surface.boundaryIndex = 2 * n := by
  rw [← Nat.card_congr S.numbering, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]

/-- Copy `i` of `A^n_l` is `(A, (aᵢ, âᵢ))`: circle `j` of copy `i` has the label of circle `j` of
`A_{aᵢâᵢ}`.
Catalogue: qt-con-the-labeled-annulus-stack-a-n-l-for-a-sequence-of-labels-l. -/
theorem AnnulusStack.labeled_label_numbering {A : StandardSurface 2} {ι : Type}
    (S : AnnulusStack A ι) (l : ι → L) (i : ι) (j : Fin 2) :
    (S.labeled l).label (S.numbering (i, j)) =
      (A.labeled ![l i, dual (l i)]).label (A.numbering j) := by
  simp [AnnulusStack.labeled, StandardSurface.labeled]

/-- `A^n_{(1, …, 1)}` is labeled `1` on every circle (`1̂ = 1`).
Catalogue: qt-con-the-labeled-annulus-stack-a-n-l-for-a-sequence-of-labels-l. -/
theorem AnnulusStack.labeled_one_label {A : StandardSurface 2} {ι : Type}
    (S : AnnulusStack A ι) (k : S.surface.boundaryIndex) :
    (S.labeled fun _ => (one : L)).label k = one := by
  have h : ∀ j : Fin 2, ![(one : L), dual one] j = one := by
    simp [Fin.forall_fin_two, dual_one]
  exact h _

namespace SliceValueSanity

open scoped Classical in
/-- The empty simplicial complex as a PL 2-manifold on `Empty`. -/
def emptyPL : PLManifold 2 Empty :=
  haveI : IsEmpty ↥(⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
    ⟨fun x => by have := x.2; simp [Geometry.SimplicialComplex.space_bot] at this⟩
  PLManifold.mk 0 ⊥ (by
    unfold Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary
    refine ⟨by simp [Geometry.SimplicialComplex.faces_bot], fun v hv => ?_⟩
    exact absurd hv (by
      simp [Geometry.SimplicialComplex.mem_vertices, Geometry.SimplicialComplex.faces_bot]))
    Homeomorph.empty

open scoped Classical in
/-- The zero orientation of the empty complex (it has no faces to orient). -/
def emptyOrientation : emptyPL.complex.Orientation 2 :=
  ⟨fun _ => 0, fun _ _ => rfl,
    fun f hf => by
      simp only [emptyPL, Geometry.SimplicialComplex.IsOrderedFace,
        Geometry.SimplicialComplex.faces_bot] at hf
      exact ((Set.mem_empty_iff_false _).1 hf.2).elim,
    fun _ _ => by simp,
    fun _ _ _ _ _ _ _ => by simp⟩

open scoped Classical in
/-- The empty extended surface: no points, no boundary circles, zero form, `L = ⊤ = 0`. -/
def emptyExtendedSurface : ExtendedSurface where
  carrier := Empty
  pl := emptyPL
  orientation := emptyOrientation
  boundaryIndex := Empty
  param i := i.elim
  param_injective i := i.elim
  param_isPLMap i := i.elim
  param_disjoint i := i.elim
  param_orientation i := i.elim
  iUnion_range_param := by ext x; exact (x : Empty).elim
  form := 0
  form_isAlt := fun _ => by simp
  form_isPLIntersectionForm :=
    haveI : IsEmpty (PLIntersection.DualEdge emptyPL) := ⟨fun f => by
      have h := f.2.1
      simp only [emptyPL, Geometry.SimplicialComplex.faces_bot] at h
      exact (Set.mem_empty_iff_false _).1 h⟩
    PLIntersection.isPLIntersectionForm_zero _ _
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => by simp, fun _ _ _ => le_top⟩

/-- `A⁰ = ∅` over any standard annulus `A`: the annulus stack with no copies (`ι = Empty`) on the
empty extended surface. The binder `A` cannot be discharged (no `StandardSurface 2` is
constructed here), so this is not a witness; it is the term that becomes the degenerate one once a
standard surface is available. -/
def annulusStackEmpty (A : StandardSurface 2) : AnnulusStack A Empty :=
  haveI : IsEmpty emptyExtendedSurface.carrier := ⟨fun x => (x : Empty).elim⟩
  haveI : IsEmpty (Σ _ : Empty, A.carrier) := ⟨fun p => p.1.elim⟩
  { surface := emptyExtendedSurface
    split := Homeomorph.empty
    numbering := ⟨fun p => p.1.elim, fun k => (k : Empty).elim, fun p => p.1.elim,
      fun k => (k : Empty).elim⟩
    split_param := fun i => i.elim
    isOrientationPreserving_copy := fun i => i.elim
    form_eq_zero := rfl }

/-- `A⁰` has no boundary circle (`2 · 0 = 0`). -/
theorem isEmpty_annulusStackEmpty_boundaryIndex (A : StandardSurface 2) :
    IsEmpty (annulusStackEmpty A).surface.boundaryIndex :=
  ⟨fun k => (k : Empty).elim⟩

end SliceValueSanity

end ModularFunctor
