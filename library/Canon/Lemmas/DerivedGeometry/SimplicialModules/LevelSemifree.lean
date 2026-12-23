import Canon.Lemmas.Algebra.SimplicialModules.Semifree
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelHom
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# The simplicial modules at positions are semifree at every level

At every level the generators are a basis with ranks that the differential lowers, also over the
rings of another tuple that map bijectively to those of the tuple.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isLevelwiseSemifree_moduleAt`.
* `DerivedGeometry.SimplicialModuleTuple.isLevelwiseSemifree_restrictAt`, with `restrictBasis`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The generators of a semifree module have ranks that the differential lowers and are
eigenvectors of the sign. -/
theorem SemifreeModule.exists_rank_basis {A : DGAlgCat.{u} k} (M : SemifreeModule A) :
    ∃ (ι : Type u) (b : Module.Basis ι A.carrier M.toDGModule.carrier) (rank : ι → ℕ), ∀ i,
      M.toDGModule.d (b i) ∈ Submodule.span A.carrier (b '' {j | rank j < rank i}) ∧
        (M.toDGModule.signMap (b i) = b i ∨ M.toDGModule.signMap (b i) = -b i) := by
  let b : Module.Basis M.basis A.carrier M.toDGModule.carrier :=
    (Finsupp.basisSingleOne : Module.Basis M.basis A.carrier (M.basis →₀ A.carrier))
  refine ⟨M.basis, b, M.rank, fun i => ⟨?_, ?_⟩⟩
  · have e : M.toDGModule.d (b i) = M.differential i := by
      change SemifreeModule.extendD A M.differential (Finsupp.single i 1) = _
      have h₁ : A.d (1 : A.carrier) = 0 := by
        have h := A.d_mul (1 : A.carrier) (SetLike.GradedOne.one_mem (A := A.deg))
        rw [one_mul, mul_one, Int.negOnePow_zero, Units.val_one, one_smul, one_mul] at h
        exact left_eq_add.1 h
      rw [SemifreeModule.extendD_single, h₁, Finsupp.single_zero, zero_add,
        Twist.twist_apply (SetLike.GradedOne.one_mem (A := A.deg)), Int.negOnePow_zero, Units.val_one,
        one_smul, one_smul]
    rw [e]
    refine b.mem_span_image.2 fun j hj => M.rank_lt i j ?_
    exact Finsupp.mem_support_iff.1 hj
  · rw [show b i = (M.gen i).val from rfl, M.toDGModule.signMap_of_mem (M.gen i).mem]
    rcases Int.even_or_odd (M.gen i).degree with h | h
    · exact Or.inl (by rw [Int.negOnePow_even _ h, Units.val_one, one_smul])
    · exact Or.inr (by rw [Int.negOnePow_odd _ h, Units.val_neg, Units.val_one, neg_one_smul])

namespace SimplicialModuleTuple

variable {X Y : SimplicialModuleTuple k}

/-- The bases of the levels at a position. -/
theorem exists_levelBasis (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card) (n : SimplexCategoryᵒᵖ) :
    ∃ (ι : Type u) (e : Module.Basis ι (Y.obj.obj n).alg.obj.carrier
      ((Y.obj.obj n).obj (Y.positionAt b n)).carrier) (rank : ι → ℕ), ∀ i,
      ((Y.obj.obj n).obj (Y.positionAt b n)).d (e i) ∈
          Submodule.span (Y.obj.obj n).alg.obj.carrier (e '' {j | rank j < rank i}) ∧
        (((Y.obj.obj n).obj (Y.positionAt b n)).signMap (e i) = e i ∨
          ((Y.obj.obj n).obj (Y.positionAt b n)).signMap (e i) = -e i) := by
  obtain ⟨P, hP⟩ := Y.property.2.2 n (Y.positionAt b n)
  rw [hP]
  exact P.exists_rank_basis

/-- The positions are semifree at every level. -/
theorem isLevelwiseSemifree_moduleAt (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) :
    IsLevelwiseSemifree (X.differentialAt a) (X.signAt a) :=
  ⟨X.differentialAt_comp_self a, X.signAt_comp_self a, X.signAt_comp_differentialAt a,
    X.exists_levelBasis a⟩

section RestrictBasis

variable (h : X ⟶ Y) {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} {n : SimplexCategoryᵒᵖ}
  (hh : Function.Bijective ((ringMap h).app n)) {ι : Type u}
  (e : Module.Basis ι (Y.obj.obj n).alg.obj.carrier
    ((Y.obj.obj n).obj (Y.positionAt b n)).carrier)

/-- A basis of a level, as one over a ring that maps bijectively to that of the level. -/
noncomputable def restrictBasis :
    Module.Basis ι (X.simplicialRing.obj n) ((restrictAt h b).obj n) :=
  let f : X.simplicialRing.obj n ≃+* Y.simplicialRing.obj n :=
    RingEquiv.ofBijective ((ringMap h).app n).hom hh
  let g : (restrictAt h b).obj n ≃+ ((Y.obj.obj n).obj (Y.positionAt b n)).carrier :=
    AddEquiv.refl _
  .ofRepr
    { (g.trans e.repr.toAddEquiv).trans (Finsupp.mapRange.addEquiv f.symm.toAddEquiv) with
      map_smul' := fun r x => by
        ext i
        let r' : (Y.obj.obj n).alg.obj.carrier := f r
        change f.symm (e.repr (r' • g x) i) = r * f.symm (e.repr (g x) i)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact (map_mul f.symm (f r) _).trans (congrArg (· * _) (f.symm_apply_apply r)) }

theorem restrictBasis_apply (i : ι) : restrictBasis h hh e i = e i := by
  refine (restrictBasis h hh e).repr.symm_apply_eq.2 ?_
  ext j
  change _ = (RingEquiv.ofBijective _ hh).symm (e.repr (e i) j)
  rw [e.repr_self]
  rcases eq_or_ne j i with rfl | hji
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact (map_one (RingEquiv.ofBijective _ hh).symm).symm
  · rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]
    exact (map_zero (RingEquiv.ofBijective _ hh).symm).symm

end RestrictBasis

/-- A position is semifree over rings that map bijectively to its own. -/
theorem isLevelwiseSemifree_restrictAt (h : X ⟶ Y)
    (hh : ∀ n, Function.Bijective ((ringMap h).app n))
    (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card) :
    IsLevelwiseSemifree (restrictDifferential h b) (restrictSign h b) := by
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · rw [← Functor.map_comp, Y.differentialAt_comp_self b, Functor.map_zero]
  · rw [← Functor.map_comp, Y.signAt_comp_self b, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← Functor.map_comp, Y.signAt_comp_differentialAt b, Functor.map_neg]
  · obtain ⟨ι, e, rank, he⟩ := Y.exists_levelBasis b n
    let e' := restrictBasis h (hh n) e
    have hc : ∀ i, e' i = e i := restrictBasis_apply h (hh n) e
    refine ⟨ι, e', rank, fun i => ⟨?_, ?_⟩⟩
    · rw [hc, e'.mem_span_image]
      intro j hj
      refine e.mem_span_image.1 (he i).1 (Finsupp.mem_support_iff.2 fun h0 => ?_)
      refine Finsupp.mem_support_iff.1 hj ?_
      change (RingEquiv.ofBijective _ (hh n)).symm (e.repr _ j) = 0
      exact (congrArg _ h0).trans (map_zero _)
    · rw [hc]
      exact (he i).2

end SimplicialModuleTuple

end DerivedGeometry
