/-
The state sum of Douglas and Reutter of a graph.
-/
import Canon.DouglasReutter.Invariant
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.CraneYetter.NoTriangles
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.DouglasReutter.StateSumIndependence

/-!
# State sums of graphs

On a triangulation whose simplices have at most two vertices a state is a choice of a simple
object at every edge, and the 10j action is an empty product.  So the state sum is the product
of the weights of the vertices and of one sum over the chosen simple objects for every edge.

## Main results

* `DouglasReutter.nonempty_skeleton_semistrictMonoidal`: every semistrict monoidal 2-category has a simplicial
  skeleton.
* `DouglasReutter.isStateSum_iff_of_card_le_two`: the state sum of a graph with `v` vertices and
  `e` edges is `dim(C) ^ (-v) * (∑ 1 / d(X)) ^ e`, the sum over the objects `X` of the skeleton.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- A simplicial skeleton exists: one simple object is chosen in each class of simple objects
under equivalence, and one 1-morphism in each class of simple 1-morphisms under isomorphism. -/
theorem nonempty_skeleton_semistrictMonoidal (M : SemistrictMonoidal B) : Nonempty (Skeleton M) := by
  classical
  let R : {X : B // IsSimple X} → {X : B // IsSimple X} → Prop :=
    fun X Y => Nonempty (Bicategory.Equivalence X.1 Y.1)
  have hR : _root_.Equivalence R :=
    equivalence_nonempty_equivalence fun X : {X : B // IsSimple X} => X.1
  refine ⟨{
    obj := Set.range fun q : Quot R => (q.out).1
    hom := fun A X Y => {f | A ∈ Set.range (fun q : Quot R => (q.out).1) ∧
      X ∈ Set.range (fun q : Quot R => (q.out).1) ∧
      Y ∈ Set.range (fun q : Quot R => (q.out).1) ∧ Simple f ∧
      (Quotient.mk (isIsomorphicSetoid _) f).out = f}
    isSimple_of_mem := ?_
    simple_of_mem := fun hf => hf.2.2.2.1
    mem_obj_of_mem_hom := fun hf => ⟨hf.1, hf.2.1, hf.2.2.1⟩
    existsUnique_obj := ?_
    existsUnique_hom := ?_ }⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro A hA
    refine ⟨(Quot.mk R ⟨A, hA⟩).out.1, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · exact hR.symm (hR.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk R ⟨A, hA⟩))))
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      exact congrArg (fun p : Quot R => p.out.1)
        ((Quot.out_eq q).symm.trans (Quot.sound hq).symm)
  · intro A X Y f hA hX hY hf
    have he : Nonempty (f ≅ (Quotient.mk (isIsomorphicSetoid _) f).out) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid _) f)).symm
    refine ⟨_, ⟨⟨hA, hX, hY, Simple.of_iso he.some.symm, ?_⟩, he⟩, ?_⟩
    · rw [Quotient.out_eq]
    · rintro g ⟨⟨_, _, _, _, hg⟩, hfg⟩
      rw [← hg]
      exact congrArg Quotient.out (Quotient.sound hfg).symm

variable {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [IsAlgClosed k] {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P}
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- On a triangulation whose simplices have at most two vertices the sum over the states is
`dim(C) ^ (-v) * (∑ 1 / d(X)) ^ e`, for `v` vertices and `e` edges: the states are the functions
from the edges to the objects of the skeleton, and there are no tetrahedra. -/
theorem stateSumWith_eq_of_card_le_two (ω : Skeleton M) (oT : T.Orientation 4)
    (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hT : ∀ s ∈ T.faces, s.card ≤ 2) :
    stateSumWith h S ω oT e e' = ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
      (∑ᶠ A : ω.obj, (h.simpleDim S ⟨A.1, ω.isSimple_of_mem A.2⟩)⁻¹) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  classical
  have := CraneYetter.isEmpty_ordTriangle_of_card_le_two
    (K := T.complex.toPreAbstractSimplicialComplex) hT
  have := StateSum.isEmpty_ordTetrahedron_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  have := CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have := (ω.finite_obj h).to_subtype
  let φ : (T.complex.toPreAbstractSimplicialComplex.OrdEdge → ω.obj) ≃
      {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω} :=
    { toFun := fun o => ⟨⟨fun a => (o a).1, fun t => isEmptyElim t,
        fun a => ω.isSimple_of_mem (o a).2, fun t => isEmptyElim t⟩,
        fun a => (o a).2, fun t => isEmptyElim t⟩
      invFun := fun Γ a => ⟨Γ.1.obj a, Γ.2.1 a⟩
      left_inv := fun o => rfl
      right_inv := by
        rintro ⟨⟨obj, hom, h1, h2⟩, hΓ⟩
        obtain rfl : hom = fun t => isEmptyElim t := funext fun t => isEmptyElim t
        rfl }
  rw [stateSumWith, ← finsum_comp_equiv φ,
    ← CraneYetter.finsum_finprod_comp_eq_pow, mul_finsum]
  refine finsum_congr fun o => ?_
  rw [State.action, finsum_unique,
    finprod_of_isEmpty (α := T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex),
    finprod_of_isEmpty (α := T.complex.toPreAbstractSimplicialComplex.OrdTriangle), mul_one,
    mul_one]
  rfl

/-- **The state sum of a graph.** For a spherical pivotal structure, a triangulation whose
simplices have at most two vertices, with `v` vertices and `e` edges, has the state sum
`dim(C) ^ (-v) * (∑ 1 / d(X)) ^ e` and no other, the sum over the objects `X` of the skeleton. -/
theorem isStateSum_iff_of_card_le_two [CharZero k] (ω : Skeleton M) (oT : T.Orientation 4)
    (hT : ∀ s ∈ T.faces, s.card ≤ 2) (hS : S.IsSpherical) (z : k) :
    IsStateSum h S ω oT z ↔ z = ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
      (∑ᶠ A : ω.obj, (h.simpleDim S ⟨A.1, ω.isSimple_of_mem A.2⟩)⁻¹) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  constructor
  · rintro ⟨_, _, rfl⟩
    exact stateSumWith_eq_of_card_le_two ω oT _ _ hT
  · rintro rfl
    exact ⟨hS, fun t => absurd ((hT t.1 t.2.1).trans_lt (by norm_num)) t.2.2.not_lt,
      (stateSumWith_eq_of_card_le_two ω oT _ _ hT).symm⟩

/-- For every simplicial skeleton the quotients `dim X / d(X)` over its objects add up to the
dimension of the 2-category. -/
theorem Skeleton.finsum_objDim_div_simpleDim [CharZero k] (ω : Skeleton M) :
    ∑ᶠ A : ω.obj, h.objDim S A.1 / h.simpleDim S ⟨A.1, ω.isSimple_of_mem A.2⟩ =
      Bicategory.dim B k := by
  have := (ω.finite_obj h).to_subtype
  let _ := Fintype.ofFinite ω.obj
  rw [finsum_eq_sum_of_fintype]
  refine h.sum_objDim_div_simpleDim S (fun A : ω.obj => ⟨A.1, ω.isSimple_of_mem A.2⟩) ?_ ?_
  · intro A A' he
    obtain ⟨_, -, huniq⟩ := ω.existsUnique_obj A.1 (ω.isSimple_of_mem A.2)
    exact Subtype.ext ((huniq A.1 ⟨A.2, ⟨Bicategory.Equivalence.id _⟩⟩).trans
      (huniq A'.1 ⟨A'.2, he⟩).symm)
  · intro Y
    obtain ⟨A, hA, -⟩ := ω.existsUnique_obj Y.1 Y.2
    exact ⟨⟨A, hA.1⟩, hA.2⟩

end DouglasReutter
