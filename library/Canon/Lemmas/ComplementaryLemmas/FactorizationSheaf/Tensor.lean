import Canon.AlgebraicGeometry.RanSpace.FactorizationSheaf
import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.Section
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Factorization algebras at unions of disjoint sets

The module of a factorization algebra at a union of disjoint finite sets of points is the tensor
product of its modules at these sets.

## Main definitions and results

* `ComplementaryLemmas.factorizationAlgebras.value A R T`: the module at a finite set `T`;
* `ComplementaryLemmas.factorizationAlgebras.isTensorOf_value`: the module at a disjoint union.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- A map to a nerve sends a degenerate edge to an identity. -/
theorem app_σ_eq_mk₁ {Y : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (φ : Y ⟶ nerve C)
    (y : Y _⦋0⦌) : φ.app _ (Y.σ 0 y) = ComposableArrows.mk₁ (𝟙 (nerveEquiv (φ.app _ y))) :=
  (NatTrans.naturality_apply φ _ y).trans
    ((congrArg ((nerve C).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
      (nerve.σ_zero_nerveEquiv_symm _))

/-- The identity keeps finite sets. -/
theorem mem_map_id {P : CommAlgCat.{u} k ⥤ Type u} {S : CommAlgCat.{u} k}
    (T : (finiteSubsets P).obj S) (b : P.obj S) :
    b ∈ ((finiteSubsets P).map (𝟙 S) T).1 ↔ b ∈ T.1 := by
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The reduced quotient of `π₀ R`, over which points are defined. -/
def reducedAlgebra (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((toAnimated k ≫ animatedAlgebras.reducedPiZero k).app _ R)

namespace disjointPoints

variable (R : (DGAlgebra k) _⦋0⦌)

/-- A tuple of disjoint sets of points over `(π₀ R)_red`, as a point over `R`. -/
def vertex (x : DisjointSubsets X) (hx : x.algebra = reducedAlgebra R) :
    (disjointPoints X : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(nerveEquiv.symm x, R), nerveEquiv.injective hx⟩

/-- A map of tuples of disjoint sets over one algebra, as an edge. -/
def edge {x y : DisjointSubsets X} (hx : x.algebra = reducedAlgebra R)
    (hy : y.algebra = reducedAlgebra R) (f : x ⟶ y)
    (hf : f.onAlgebra = eqToHom (hx.trans hy.symm)) :
    SSet.Edge (vertex R x hx) (vertex R y hy) :=
  SSet.Edge.mk ⟨((nerve.edgeMk f).edge, (DGAlgebra k).σ 0 R), by
      refine Eq.trans ?_ (app_σ_eq_mk₁ (toAnimated k ≫ animatedAlgebras.reducedPiZero k) R).symm
      refine ComposableArrows.ext₁ hx hy (hf.trans ?_)
      exact ((eqToHom_trans _ _).symm.trans (congrArg (eqToHom hx ≫ ·) (Category.id_comp _).symm))⟩
    (Subtype.ext (Prod.ext (nerve.edgeMk f).src_eq (SSet.Edge.id R).src_eq))
    (Subtype.ext (Prod.ext (nerve.edgeMk f).tgt_eq (SSet.Edge.id R).tgt_eq))

end disjointPoints

variable [Algebra ℚ k]

namespace factorizationAlgebras

variable (A : (factorizationAlgebras X : SSet.{u + 1}) _⦋0⦌)

/-- The tuples of modules of a factorization algebra. -/
def family : (disjointPoints X : SSet.{u + 1}) ⟶ moduleFamily k :=
  (homVertexEquiv _ _).symm A.1.1

/-- They lie over the algebras and the numbers of sets. -/
theorem family_proj : family A ≫ moduleFamilyProj k = disjointPoints.proj X :=
  homVertexEquiv_symm_comp A

/-- All maps of tuples of sets give coCartesian edges. -/
theorem isCoCartesianEdge_family (e : (disjointPoints X : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((family A).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 A.2.2 e

/-- The modules at a point are modules over its algebra. -/
theorem family_toAlgebra : family A ≫ moduleFamilyToAlgebra k = (disjointPoints X).ι ≫ snd _ _ := by
  have h := family_proj A =≫ fst _ _
  rwa [moduleFamilyProj, Category.assoc, lift_fst, disjointPoints.proj, Category.assoc,
    lift_fst] at h

/-- There are as many modules as sets. -/
theorem family_toNFin : family A ≫ moduleFamilyToNFin k =
    (disjointPoints X).ι ≫ fst _ _ ≫ DisjointSubsets.toNFin X := by
  have h := family_proj A =≫ snd _ _
  rwa [moduleFamilyProj, Category.assoc, lift_snd, disjointPoints.proj, Category.assoc,
    lift_snd] at h

variable (R : (DGAlgebra k) _⦋0⦌)

/-- The tuple of modules of a factorization algebra at a tuple of sets. -/
def tupleValue (x : DisjointSubsets X) (hx : x.algebra = reducedAlgebra R) :
    (Mod R : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(family A).app _ (disjointPoints.vertex R x hx), (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app (family_toAlgebra A) _) _)⟩

/-- The module of a factorization algebra at a finite set. -/
abbrev value (T : (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra R)) :
    (Mod R : SSet.{u + 1}) _⦋0⦌ :=
  tupleValue A R ((DisjointSubsets.single X).obj ⟨_, T⟩) rfl

/-- An edge over a degenerate edge lies in the fibre. -/
theorem edge_mem_fibre {E B : SSet.{u}} (p : E ⟶ B) (s : B _⦋0⦌) {e : E _⦋1⦌}
    (h : p.app _ e = B.σ 0 s) : e ∈ (fibre p s).obj (op ⦋1⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, h.symm⟩

/-- A map of tuples of sets over one algebra gives a coCartesian edge of tuples of modules. -/
theorem exists_edge {x y : DisjointSubsets X} (hx : x.algebra = reducedAlgebra R)
    (hy : y.algebra = reducedAlgebra R) (f : x ⟶ y)
    (hf : f.onAlgebra = eqToHom (hx.trans hy.symm)) :
    ∃ e : SSet.Edge (tupleValue A R x hx) (tupleValue A R y hy),
      IsCoCartesianEdge (modProj R) e.edge ∧
        (modProj R).app _ e.edge = (nerve.edgeMk f.onIndex).edge := by
  let e := disjointPoints.edge R hx hy f hf
  let e' := e.map (family A)
  have he' : e'.edge ∈ (Mod R).obj (op ⦋1⦌) := edge_mem_fibre _ R
    (ConcreteCategory.congr_hom (NatTrans.congr_app (family_toAlgebra A) _) e.edge)
  refine ⟨SSet.Edge.mk ⟨e'.edge, he'⟩ (Subtype.ext e'.src_eq) (Subtype.ext e'.tgt_eq),
    IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod R) (isCoCartesianEdge_family A e.edge), ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (family_toNFin A) _) e.edge).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The module at a disjoint union of finite sets is the tensor product of the modules at the
sets. -/
theorem isTensorOf_value {n : ℕ}
    (T : Fin n → (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra R))
    (hT : ∀ i j, i ≠ j → ∀ a ∈ (T i).1, ∀ b ∈ (T j).1,
      ClassicalLanglands.LiesOffGraphs (fun _ : PUnit.{1} => a.left) (𝟙 _) b.left)
    (U : (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra R))
    (hU : U.1 = ⋃ i, (T i).1) :
    IsTensorOf (modProj R) (fun i => value A R (T i)) (value A R U) := by
  let x : DisjointSubsets X := ⟨reducedAlgebra R, FinPtd.of n, T, fun {i j} h {a b} ha hb =>
    hT i j h a ha b hb⟩
  refine ⟨tupleValue A R x rfl, fun i => ?_, ?_⟩
  · exact exists_edge A R (x := x) (y := (DisjointSubsets.single X).obj ⟨_, T i⟩) rfl rfl
      ⟨𝟙 _, FinPtd.rho.{u + 1} n i, fun j b => by
        refine ⟨fun hb => ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _)),
          (mem_map_id _ b).2 hb⟩, fun ⟨l, hl, hb⟩ => ?_⟩
        obtain rfl : l = i := by_contra fun h => by cases (if_neg h).symm.trans hl
        exact (mem_map_id _ b).1 hb⟩ rfl
  · exact exists_edge A R (x := x) (y := (DisjointSubsets.single X).obj ⟨_, U⟩) rfl rfl
      ⟨𝟙 _, FinPtd.fold.{u + 1} n, fun j b => by
        exact ((Set.ext_iff.1 hU b).trans Set.mem_iUnion).trans (exists_congr fun i =>
          ⟨fun hb => ⟨congrArg some (Subsingleton.elim _ _), (mem_map_id _ b).2 hb⟩,
            fun h => (mem_map_id _ b).1 h.2⟩)⟩ rfl

end factorizationAlgebras

end ComplementaryLemmas
