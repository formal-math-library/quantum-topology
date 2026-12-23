import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.PathConnected

/-!
# Singular homology of pairs

The singular homology of pairs of spaces, with integer coefficients, as a homology pretheory in
the sense of Eilenberg and Steenrod. The homology of a pair `(X, A)` is that of the quotient of
the singular chains of `X` by those of `A`, and the boundary is the connecting map of the short
exact sequence of chains. For the closed interval and its two ends the boundary from degree one
to degree zero is not zero.

## Main definitions

* `ComplementaryLemmas.SingularPretheory.pairSequence`: the chains of `A`, of `X` and of `(X, A)`.
* `ComplementaryLemmas.SingularPretheory.singular`: the pretheory.

## Main results

* `ComplementaryLemmas.SingularPretheory.singular_δ_app_ne_zero`: the boundary from degree one to degree
  zero is not zero on a pair whose space is path connected and whose subspace is not.
-/

open CategoryTheory Limits AlgebraicTopology

namespace ComplementaryLemmas.SingularPretheory

/-- The singular chains of a space, with integer coefficients. -/
noncomputable abbrev chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- The singular chains of a pair `(X, A)`: the chains of `X` modulo those of `A`. -/
noncomputable abbrev relativeChains : TopPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  MorphismProperty.Arrow.forget _ _ _ ⋙ chains.mapArrow ⋙ coker _

/-- The chains of `A`, of `X` and of the pair `(X, A)`, as a short complex. -/
noncomputable def pairSequence :
    TopPair.{0} ⥤ ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) where
  obj P := ShortComplex.mk (chains.map P.map) (cokernel.π _) (cokernel.condition _)
  map {P Q} f :=
    { τ₁ := chains.map (TopPair.Hom.snd f)
      τ₂ := chains.map (TopPair.Hom.fst f)
      τ₃ := relativeChains.map f
      comm₁₂ := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg chains.map (TopPair.Hom.w f)
      comm₂₃ := ((coker.π _).naturality (chains.mapArrow.map f.hom)) }
  map_id P := by
    ext1
    · exact chains.map_id _
    · exact chains.map_id _
    · exact relativeChains.map_id P
  map_comp f g := by
    ext1
    · exact chains.map_comp _ _
    · exact chains.map_comp _ _
    · exact relativeChains.map_comp f g

/-- The chains of a subspace are chains of the space, so the sequence of a pair is short
exact. -/
theorem shortExact (P : TopPair.{0}) : (pairSequence.obj P).ShortExact := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  have : Mono (pairSequence.obj P).f := inferInstanceAs (Mono (chains.map P.map))
  have : Epi (pairSequence.obj P).g := inferInstanceAs (Epi (cokernel.π (chains.map P.map)))
  exact ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩

/-- The empty space has no chains. -/
theorem isZero_chains_of_isEmpty (X : TopCat.{0}) [IsEmpty X] : IsZero (chains.obj X) := by
  have e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) X
  have h : IsZero (∐ fun _ : X => ModuleCat.of ℤ ℤ) :=
    (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)
  refine IsZero.of_iso ?_ e
  rw [IsZero.iff_id_eq_zero]
  ext n : 1
  exact h.eq_of_src _ _

/-- The chains of a space are those of its pair with the empty subspace. -/
noncomputable def chainsIso : chains ≅ TopPair.incl ⋙ relativeChains :=
  NatIso.ofComponents
    (fun X => @asIso _ _ _ _ (cokernel.π (chains.map (TopPair.ofTopCat X).map))
      (cokernel.π_of_zero ((isZero_chains_of_isEmpty (TopCat.of PEmpty)).eq_of_src _ _)))
    fun f => (coker.π _).naturality (chains.mapArrow.map (TopPair.incl.map f).hom)

/-- Singular homology of pairs, with integer coefficients. -/
noncomputable def singular :
    TopPair.HomologyPretheory.{0} (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) where
  Hₚ i := relativeChains ⋙ HomologicalComplex.homologyFunctor _ _ i
  H i := (singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)
  iso i := Functor.isoWhiskerRight chainsIso (HomologicalComplex.homologyFunctor _ _ i)
  δ i j :=
    if h : (ComplexShape.down ℕ).Rel i j then
      { app P := (shortExact P).δ i j h
        naturality P Q f := (HomologicalComplex.HomologySequence.δ_naturality
          (pairSequence.map f) (shortExact P) (shortExact Q) i j h).symm }
    else 0
  shape_δ _ _ h := dif_neg h

/-- The boundary of the pretheory is the connecting map of the sequence of a pair. -/
theorem singular_δ_app (P : TopPair.{0}) (i j : ℕ) (h : (ComplexShape.down ℕ).Rel i j) :
    (singular.δ i j).app P = (shortExact P).δ i j h :=
  congrArg (fun t : singular.Hₚ i ⟶ TopPair.proj₂ ⋙ singular.H j => t.app P) (dif_pos h)

open Simplicial

/-- The class of a vertex in the homology of a simplicial set in degree zero. -/
noncomputable def vertexClass (X : SSet.{0}) (x : X _⦋0⦌) :
    ModuleCat.of ℤ ℤ ⟶ X.homology (ModuleCat.of ℤ ℤ) 0 :=
  (X.chainComplex _).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex _).homologyπ 0

/-- A map of simplicial sets takes the class of a vertex to the class of its image. -/
theorem vertexClass_map {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    vertexClass X x ≫ SSet.homologyMap f _ 0 = vertexClass Y (f.app _ x) := by
  simp [vertexClass]

/-- Two vertices of a connected simplicial set have the same class. -/
theorem vertexClass_eq (X : SSet.{0}) [X.IsConnected] (x y : X _⦋0⦌) :
    vertexClass X x = vertexClass X y := by
  rw [← cancel_mono (X.homology₀ε _)]
  simp [vertexClass]

/-- Two vertices with the same class lie in the same component. -/
theorem mk_eq_of_vertexClass_eq (X : SSet.{0}) {x y : X _⦋0⦌}
    (h : vertexClass X x = vertexClass X y) : SSet.π₀.mk x = SSet.π₀.mk y := by
  classical
  by_contra hxy
  have key := congrArg (fun t => t ≫ (X.homology₀Iso (ModuleCat.of ℤ ℤ)).hom ≫
    Sigma.desc fun c => if c = SSet.π₀.mk x then 𝟙 (ModuleCat.of ℤ ℤ) else 0) h
  simp only [vertexClass, Category.assoc,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc, Sigma.ι_desc, if_true,
    if_neg (Ne.symm hxy)] at key
  exact one_ne_zero (congrArg (fun t => t.hom (1 : ℤ)) key)

/-- If two points of `A` lie in different path components, and `X` is path connected, then no map
from `A` to `X` is injective on homology in degree zero. -/
theorem not_mono_homologyMap {A X : TopCat.{0}} [PathConnectedSpace X] (f : A ⟶ X) {a b : A}
    (h : ¬ Joined a b) :
    ¬ Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map f) := by
  intro hf
  refine h ?_
  have key : vertexClass (TopCat.toSSet.obj A) (TopCat.toSSetObj₀Equiv.symm a) =
      vertexClass (TopCat.toSSet.obj A) (TopCat.toSSetObj₀Equiv.symm b) := by
    have : Mono (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) 0) := hf
    rw [← cancel_mono (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) 0),
      vertexClass_map, vertexClass_map]
    exact vertexClass_eq _ _ _
  exact Quotient.exact (s := pathSetoid A)
    (congrArg TopCat.zerothHomotopyEquiv.symm (mk_eq_of_vertexClass_eq _ key))

/-- The boundary from degree one to degree zero is not zero on a pair `(X, A)` with `X` path
connected and `A` not. -/
theorem singular_δ_app_ne_zero (P : TopPair.{0}) [PathConnectedSpace P.fst] {a b : P.snd}
    (h : ¬ Joined a b) : (singular.δ 1 0).app P ≠ 0 := by
  intro h0
  rw [singular_δ_app P 1 0 rfl] at h0
  refine not_mono_homologyMap P.map h ?_
  exact ((shortExact P).homology_exact₁ 1 0 rfl).mono_g h0

/-- The pair of the closed interval and its two ends. -/
abbrev intervalPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of unitInterval) {0, 1}

/-- The boundary from degree one to degree zero is not zero on the interval and its ends. -/
theorem singular_δ_app_intervalPair_ne_zero : (singular.δ 1 0).app intervalPair ≠ 0 := by
  have : PathConnectedSpace intervalPair.fst :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have : Finite ({0, 1} : Set unitInterval) := Set.toFinite _
  refine singular_δ_app_ne_zero _ (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) fun h => ?_
  have h' := pathComponent_subset_component (⟨0, by simp⟩ : ({0, 1} : Set unitInterval)) h
  rw [connectedComponent_eq_singleton] at h'
  simpa using congrArg (fun t : ({0, 1} : Set unitInterval) => (t.1 : ℝ)) h'

end ComplementaryLemmas.SingularPretheory
