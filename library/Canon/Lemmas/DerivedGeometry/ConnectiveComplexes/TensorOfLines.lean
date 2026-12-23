import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.TensorOfComplexes
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# The tensor product of connective complexes with one generator

The connective part of `Vect` is full, so a coCartesian edge of `Vect` between connective tuples is
coCartesian there.  The multilinear map that multiplies coefficients makes the complex free on one
generator of degree `e 1 + … + e n` the tensor product of those free on one generator of degree
`e 1, …, e n`.

## Main results

* `DerivedGeometry.exists_edge_connectiveVect`: coCartesian edges of the connective part.
* `DerivedGeometry.isTensorOf_connectiveVect`: the tensor product.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A coCartesian edge of `Vect` between connective tuples is a coCartesian edge of the connective
part. -/
theorem exists_edge_connectiveVect {x y : (connectiveVect k : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge x.1 y.1) (he : IsCoCartesianEdge (vectProj k) e.edge) :
    ∃ e' : SSet.Edge x y, IsCoCartesianEdge (connectiveVectProj k) e'.edge ∧
      (connectiveVectProj k).app _ e'.edge = (vectProj k).app _ e.edge :=
  ⟨SSet.Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
      ((vertex_mem_fullSubcomplex_iff _).1 x.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    isCoCartesianEdge_fullSubcomplex_ι_comp (vectProj k) _ _ he, rfl⟩

/-- The complex free on one generator of degree `e`. -/
noncomputable abbrev lineModule (e : ℤ) : SemifreeModule (groundSemifree k).1.obj :=
  SemifreeModule.free _ fun _ : PUnit.{u + 1} => e

/-- In the connective part of `Vect` the tensor product of complexes free on one generator each is
free on one generator, whose degree is the sum of theirs. -/
theorem isTensorOf_connectiveVect [Algebra ℚ k] {n : ℕ} {e : Fin n → ℤ}
    {x : Fin n → (connectiveVect k : SSet.{u + 1}) _⦋0⦌}
    {t : (connectiveVect k : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ a, (x a).1 = (moduleObject (groundSemifree k) (lineModule (e a))).1)
    (ht : t.1 = (moduleObject (groundSemifree k) (lineModule (∑ a, e a))).1) :
    IsTensorOf (connectiveVectProj k) x t := by
  let R := groundSemifree k
  let X : SemifreeOperators R.1 := ⟨FinPtd.of n, fun a => lineModule (e a)⟩
  let T : SemifreeModule R.1.obj := lineModule (∑ a, e a)
  have hdeg : ∀ (j : Fin 1) (i : Gens X.obj (Koszul.fibre (FinPtd.fold.{u} n) j)),
      ∑ a ∈ Koszul.fibre (FinPtd.fold.{u} n) j, (genTuple i a).degree = ∑ a, e a := fun j i => by
    refine Finset.sum_congr (fibre_fold.{u} n j) fun a _ => ?_
    rw [genTuple_of_mem i (by rw [fibre_fold]; exact Finset.mem_univ a)]
    rfl
  let F : X ⟶ oneOperators R T := freeHom (fun _ _ => rfl) (FinPtd.fold.{u} n)
    (fun _ _ => (T.gen PUnit.unit).val) (fun j i => hdeg j i ▸ T.gen_mem PUnit.unit)
    fun _ _ => T.d_gen_of_differential_eq_zero (fun _ => rfl) PUnit.unit
  let b : ∀ j, ((oneOperators R T).obj j).basis ≃ Gens X.obj (Koszul.fibre F.1.indexHom j) :=
    fun _ => ⟨fun _ _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, hf, hf'⟩ := exists_edge_of_gens F b fun j i =>
    DGModule.Homog.ext (hdeg j _) (freeHom_gen (X := X) (Y := oneOperators R T) _ _ _ _ _ j _)
  have hw : ∀ a, ∀ i < 0, (X.obj a).toDGModule.HomologyVanishes i := fun a => by
    have h := (vertex_mem_fullSubcomplex_iff _).1 (x a).2
    rw [hx] at h
    exact h (0 : Fin 1)
  let w : (connectiveVect k : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(constantForms R).app _ (nerveEquiv.symm X), (vertex_mem_fullSubcomplex_iff _).2 hw⟩
  refine ⟨w, fun a => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_tupleProjection_gensEquiv X a
    obtain ⟨g, hg, hg'⟩ := exists_edge_of_gens _ b hb
    obtain ⟨g', h₁, h₂⟩ := exists_edge_connectiveVect (x := w) (y := x a)
      (g.ofEq rfl (hx a).symm) hg
    exact ⟨g', h₁, h₂.trans hg'⟩
  · obtain ⟨f', h₁, h₂⟩ := exists_edge_connectiveVect (x := w) (y := t) (f.ofEq rfl ht.symm) hf
    exact ⟨f', h₁, h₂.trans hf'⟩

end DerivedGeometry
