/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Transport
import Canon.Lemmas.HQFT.StateSum.Cylinder.Union
import Canon.Lemmas.HQFT.StateSum.Existence.UnionIsoCol
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The matrices of disjoint unions

The laws of fillings of disjoint unions collected in `HQFT.StateSum.UnionLaws` are that the
values of fillings and of collars of disjoint unions are Kronecker products.  With the laws of
transport they make the matrices of X-homeomorphisms and X-cobordisms multiplicative, compatible
with exchanging and rebracketing the pieces and with dropping an empty one, and trivial on empty
X-surfaces.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

section Kronecker

variable {K : Type*} [CommSemiring K] {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b]

/-- The Kronecker product of powers is the power of the Kronecker product. -/
theorem kronecker_pow (A : Matrix a a K) (B : Matrix b b K) (j : ℕ) :
    (A ⊗ₖ B) ^ j = (A ^ j) ⊗ₖ (B ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_succ, pow_succ, ih, mul_kronecker_mul]

end Kronecker


variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

open Classical in
/-- The laws of fillings of disjoint unions: two fillings give one of the disjoint union with the
Kronecker product as value, and so does the collar of a union of marks. -/
structure UnionLaws : Prop where
  value_union : ∀ {W₁ W₂ W : XCobordism.{u} X x 2} (D : W₁.DisjointUnion W₂ W)
    {a₁ : Mark x W₁.xBase₀} {b₁ : Mark x W₁.xBase₁} {a₂ : Mark x W₂.xBase₀}
    {b₂ : Mark x W₂.xBase₁} (Z₁ : Filling W₁ a₁ b₁) (Z₂ : Filling W₂ a₂ b₂),
    ∃ Z : Filling W (a₁.union D.base₀ a₂) (b₁.union D.base₁ b₂),
      (Z.value φ R).submatrix (b₁.unionColEquiv D.base₁ b₂ φ R).symm
          (a₁.unionColEquiv D.base₀ a₂ φ R).symm = Z₁.value φ R ⊗ₖ Z₂.value φ R
  collarValue_union : ∀ {M N L : XManifold.{u} X x 2} (D : M.DisjointUnion N L) (a : Mark x M)
    (b : Mark x N),
    ((a.union D b).collarValue φ R).submatrix (a.unionColEquiv D b φ R).symm
        (a.unionColEquiv D b φ R).symm = a.collarValue φ R ⊗ₖ b.collarValue φ R

/-- An empty X-surface has one colouring. -/
theorem Mark.nonempty_unique_col {M : XManifold.{u} X x 2} (hM : IsEmpty M.M) (m : Mark x M) :
    Nonempty (Unique (m.Col φ R)) :=
  haveI := m.isEmpty_vertices
  haveI : IsEmpty m.T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => isEmptyElim e.1.1⟩
  haveI : IsEmpty m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨fun t => isEmptyElim t.1.1⟩
  ⟨{ default := ⟨isEmptyElim, isEmptyElim⟩
     uniq := fun _ => Mark.col_ext isEmptyElim isEmptyElim }⟩

/-- Two marks of an empty X-surface are isomorphic over the identity. -/
def Mark.isoOfIsEmpty {M : XManifold.{u} X x 2} [IsEmpty M.M] (m m' : Mark x M) :
    Mark.Iso (XManifold.XHomeomorph.refl M) m m' :=
  haveI := m.isEmpty_vertices
  haveI := m'.isEmpty_vertices
  { e := Equiv.equivOfIsEmpty _ _
    lt := fun u => isEmptyElim u
    mem_iff := fun _ => iff_of_false
      (fun h => isEmptyElim (m'.T.nonempty_of_mem _ h).choose)
      fun h => isEmptyElim (m.T.nonempty_of_mem _ h).choose
    apply := fun y => isEmptyElim (m.T.toHomeomorph y)
    path := fun v => isEmptyElim v }

open Classical in
/-- The collar of a mark of an empty X-surface has value one. -/
theorem Mark.collarValue_eq_one {M : XManifold.{u} X x 2} (hM : IsEmpty M.M) (m : Mark x M) :
    m.collarValue φ R = 1 := by
  have hv := m.isEmpty_vertices
  have := (m.nonempty_unique_col φ R hM).some
  have : IsEmpty (PreAbstractSimplicialComplex.CollarVertex (Fin m.T.numVertices)
      (Fin m.T.numVertices)) := ⟨fun v => by
    cases v with
    | bottom a => exact hv.false a
    | top a => exact hv.false a
    | centre s => exact hv.false s.2.choose⟩
  have : IsEmpty m.collarComplex.OrdEdge := ⟨fun e => isEmptyElim e.1.1⟩
  have : IsEmpty m.collarComplex.OrdTriangle := ⟨fun e => isEmptyElim e.1.1⟩
  have : IsEmpty m.collarComplex.OrdTetrahedron := ⟨fun e => isEmptyElim e.1.1⟩
  have hn : m.T.numVertices + m.T.complex.faces.ncard = 0 := by
    rw [Nat.add_eq_zero_iff]
    exact ⟨(Fintype.card_fin _).symm.trans (Fintype.card_eq_zero_iff.2 hv), (Set.ncard_eq_zero).2 (Set.eq_empty_of_forall_notMem
      fun s hs => hv.false (m.T.nonempty_of_mem s hs).choose)⟩
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, Mark.collarValue, hn]
  simp [_root_.StateSum.positionalSum, finprod_of_isEmpty, finsum_unique]

namespace TransportLaws

variable {φ R} (L : TransportLaws.{u} φ R) {M N P : XManifold.{u} X x 2}
include L

/-- Between isomorphic marks an X-homeomorphism acts by the projection and the renaming. -/
theorem actMatrix_of_iso {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') :
    actMatrix φ R f m m' = (m.idem φ R).submatrix (i.colEquiv φ R).symm id := by
  rw [L.actMatrix_eq i, L.cylMatrix_self, ← L.idem_natural i, submatrix_submatrix]
  refine congrArg (fun r => (m'.idem φ R).submatrix r _) ?_
  exact (funext fun c => ((i.colEquiv φ R).apply_symm_apply c).symm)

/-- The identity acts between a mark and itself by the projection. -/
theorem actMatrix_refl (m : Mark x M) :
    actMatrix φ R (XManifold.XHomeomorph.refl M) m m = m.idem φ R := by
  rw [L.actMatrix_of_iso (Mark.Iso.refl m), Mark.Iso.colEquiv_refl]
  rfl

/-- Isomorphic marks differ by the renaming, also in front of the projection. -/
theorem actMatrix_refl_of_iso {m m' : Mark x M}
    (i : Mark.Iso (XManifold.XHomeomorph.refl M) m m') :
    actMatrix φ R (XManifold.XHomeomorph.refl M) m m' =
      (actMatrix φ R (XManifold.XHomeomorph.refl M) m m).submatrix (i.colEquiv φ R).symm id := by
  rw [L.actMatrix_refl, L.actMatrix_of_iso i]

variable (U : UnionLaws.{u} φ R)
include U

omit L in
/-- The projection of a union of marks is the Kronecker product of the projections. -/
theorem idem_union {Q : XManifold.{u} X x 2} (D : M.DisjointUnion N Q) (a : Mark x M)
    (b : Mark x N) :
    ((a.union D b).idem φ R).submatrix (a.unionColEquiv D b φ R).symm
        (a.unionColEquiv D b φ R).symm = a.idem φ R ⊗ₖ b.idem φ R := by
  classical
  rw [Mark.idem, Mark.idem, Mark.idem, ← kronecker_pow, ← U.collarValue_union D a b]
  exact map_pow (Matrix.reindexAlgEquiv k k (a.unionColEquiv D b φ R))
    ((a.union D b).collarValue φ R) 5

/-- The matrices of a disjoint union of X-cobordisms are Kronecker products. -/
theorem cobMatrix_union {W₁ W₂ W : XCobordism.{u} X x 2} (D : W₁.DisjointUnion W₂ W)
    (a₁ : Mark x W₁.xBase₀) (b₁ : Mark x W₁.xBase₁) (a₂ : Mark x W₂.xBase₀)
    (b₂ : Mark x W₂.xBase₁) :
    (cobMatrix φ R W (a₁.union D.base₀ a₂) (b₁.union D.base₁ b₂)).submatrix
        (b₁.unionColEquiv D.base₁ b₂ φ R).symm (a₁.unionColEquiv D.base₀ a₂ φ R).symm =
      cobMatrix φ R W₁ a₁ b₁ ⊗ₖ cobMatrix φ R W₂ a₂ b₂ := by
  classical
  obtain ⟨Z₁⟩ := L.nonempty W₁ a₁ b₁
  obtain ⟨Z₂⟩ := L.nonempty W₂ a₂ b₂
  obtain ⟨Z, hZ⟩ := U.value_union D Z₁ Z₂
  rw [L.cobMatrix_eq Z, L.cobMatrix_eq Z₁, L.cobMatrix_eq Z₂, mul_kronecker_mul,
    mul_kronecker_mul, ← hZ, ← TransportLaws.idem_union U D.base₁, ← TransportLaws.idem_union U D.base₀,
    submatrix_mul_equiv, submatrix_mul_equiv]

/-- The matrices of cylinders over a disjoint union are Kronecker products. -/
theorem cylMatrix_union {Q : XManifold.{u} X x 2} (D : M.DisjointUnion N Q) (a a' : Mark x M)
    (b b' : Mark x N) :
    (cylMatrix φ R (a.union D b) (a'.union D b')).submatrix (a'.unionColEquiv D b' φ R).symm
        (a.unionColEquiv D b φ R).symm = cylMatrix φ R a a' ⊗ₖ cylMatrix φ R b b' :=
  L.cobMatrix_union U D.cylinder a a' b b'

/-- On a disjoint union X-homeomorphisms act by Kronecker products. -/
theorem actMatrix_union {Q M' N' Q' : XManifold.{u} X x 2} (D : M.DisjointUnion N Q)
    (D' : M'.DisjointUnion N' Q') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : Q.XHomeomorph Q') (hi : ∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a))
    (hj : ∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b)) (a : Mark x M) (b : Mark x N)
    (a' : Mark x M') (b' : Mark x N') :
    (actMatrix φ R h (a.union D b) (a'.union D' b')).submatrix
        (a'.unionColEquiv D' b' φ R).symm (a.unionColEquiv D b φ R).symm =
      actMatrix φ R f a a' ⊗ₖ actMatrix φ R g b b' := by
  classical
  rw [L.actMatrix_eq ((Mark.pushIso f a).union h hi hj (Mark.pushIso g b)), actMatrix, actMatrix,
    submatrix_submatrix, Function.id_comp]
  refine Eq.trans ?_ ((kroneckerMap_submatrix_submatrix _ (cylMatrix φ R (a.push f) a')
    (cylMatrix φ R (b.push g) b') id ((Mark.pushIso f a).colEquiv φ R) id
    ((Mark.pushIso g b).colEquiv φ R)).symm)
  rw [← L.cylMatrix_union U D', submatrix_submatrix, Prod.map_id, Function.comp_id]
  refine congrArg (fun r => (cylMatrix φ R _ _).submatrix _ r) (funext fun q => ?_)
  refine ((a.push f).unionColEquiv D' (b.push g) φ R).injective ?_
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
    Mark.Iso.unionColEquiv_union]
  have hq := (a.unionColEquiv D b φ R).apply_symm_apply q
  rw [Mark.unionColEquiv_apply] at hq
  exact congrArg (Prod.map ((Mark.pushIso f a).colEquiv φ R) ((Mark.pushIso g b).colEquiv φ R)) hq

omit U in
/-- Exchanging the pieces of a union exchanges the colours. -/
theorem actMatrix_swap {Q : XManifold.{u} X x 2} (D : M.DisjointUnion N Q)
    (D' : N.DisjointUnion M Q) (hi : ∀ b, D'.i b = D.j b) (hj : ∀ a, D'.j a = D.i a)
    (a : Mark x M) (b : Mark x N) :
    actMatrix φ R (XManifold.XHomeomorph.refl Q) (a.union D b) (b.union D' a) =
      (actMatrix φ R (XManifold.XHomeomorph.refl Q) (a.union D b) (a.union D b)).submatrix
        (fun c => (a.unionColEquiv D b φ R).symm (b.unionColEquiv D' a φ R c).swap) id := by
  rw [L.actMatrix_refl_of_iso (Mark.unionSwap D D' a b hi hj)]
  refine congrArg (fun r => Matrix.submatrix _ r id) (funext fun c => ?_)
  obtain ⟨c, rfl⟩ := ((Mark.unionSwap D D' a b hi hj).colEquiv φ R).surjective c
  rw [Equiv.symm_apply_apply, Mark.unionColEquiv_unionSwap, Prod.swap_swap,
    Equiv.symm_apply_apply]

omit U in
/-- Changing the brackets of a union changes the brackets of the colours. -/
theorem actMatrix_assoc {MN NP Q : XManifold.{u} X x 2} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P Q) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP Q)
    (h₁ : ∀ a, D₂.i (D₁.i a) = E₂.i a) (h₂ : ∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b))
    (h₃ : ∀ c, D₂.j c = E₂.j (E₁.j c)) (a : Mark x M) (b : Mark x N) (c : Mark x P) :
    actMatrix φ R (XManifold.XHomeomorph.refl Q) ((a.union D₁ b).union D₂ c)
        (a.union E₂ (b.union E₁ c)) =
      (actMatrix φ R (XManifold.XHomeomorph.refl Q) ((a.union D₁ b).union D₂ c)
          ((a.union D₁ b).union D₂ c)).submatrix
        (fun q => ((a.union D₁ b).unionColEquiv D₂ c φ R).symm
          ((a.unionColEquiv D₁ b φ R).symm ((a.unionColEquiv E₂ (b.union E₁ c) φ R q).1,
            (b.unionColEquiv E₁ c φ R (a.unionColEquiv E₂ (b.union E₁ c) φ R q).2).1),
            (b.unionColEquiv E₁ c φ R (a.unionColEquiv E₂ (b.union E₁ c) φ R q).2).2)) id := by
  rw [L.actMatrix_refl_of_iso (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c)]
  refine congrArg (fun r => Matrix.submatrix _ r id) (funext fun q => ?_)
  obtain ⟨q, rfl⟩ :=
    ((Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c).colEquiv φ R).surjective q
  obtain ⟨e₁, e₂, e₃⟩ := Mark.unionColEquiv_unionAssoc (φ := φ) (R := R) D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c q
  simp only [Mark.unionColEquiv_apply, Equiv.symm_apply_apply]
  rw [e₁, e₂, e₃]
  symm
  rw [Equiv.symm_apply_eq, Mark.unionColEquiv_apply, Prod.mk.injEq, Equiv.symm_apply_eq,
    Mark.unionColEquiv_apply]
  exact ⟨rfl, rfl⟩

omit U in
/-- An empty piece may be dropped. -/
theorem actMatrix_union_empty {Q : XManifold.{u} X x 2} (D : M.DisjointUnion N Q)
    (hN : IsEmpty N.M) (e : M.XHomeomorph Q) (he : ∀ a, e.toDiffeomorph a = D.i a)
    (a : Mark x M) (b : Mark x N) :
    actMatrix φ R e a (a.union D b) =
      (actMatrix φ R (XManifold.XHomeomorph.refl M) a a).submatrix
        (fun c => (a.unionColEquiv D b φ R c).1) id := by
  rw [L.actMatrix_of_iso (Mark.unionEmpty D e he a b), L.actMatrix_refl]
  refine congrArg (fun r => Matrix.submatrix _ r id) (funext fun c => ?_)
  obtain ⟨c, rfl⟩ := ((Mark.unionEmpty D e he a b).colEquiv φ R).surjective c
  rw [Equiv.symm_apply_apply]
  exact (Mark.unionFst_unionEmpty (φ := φ) (R := R) D e he a b c).symm

omit U in
/-- On an empty X-surface the identity acts by one. -/
theorem actMatrix_empty (hM : IsEmpty M.M) (m m' : Mark x M) (i : m'.Col φ R) (j : m.Col φ R) :
    actMatrix φ R (XManifold.XHomeomorph.refl M) m m' i j = 1 := by
  classical
  have := (m.nonempty_unique_col φ R hM).some
  rw [L.actMatrix_of_iso (Mark.isoOfIsEmpty m m'), Mark.idem, m.collarValue_eq_one φ R hM,
    one_pow, submatrix_apply, Subsingleton.elim ((_ : m'.Col φ R ≃ m.Col φ R) i) (id j),
    one_apply_eq]

end TransportLaws

end HQFT.StateSum

end
