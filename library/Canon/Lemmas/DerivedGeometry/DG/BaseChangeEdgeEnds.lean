import Canon.DerivedGeometry.DG.ModuleObjects

/-!
# The ends and the shadows of a base change edge

The edge of the family of modules that changes the base of a tuple along a map of algebras starts
at the tuple, ends at the tuple of base changes, lies over the edge of the map, and does not move
the positions.  A vertex of the family is the vertex of its tuple.

## Main results

* `DerivedGeometry.δ_baseChangeEdge`: the ends of a base change edge.
* `DerivedGeometry.moduleFamilyToAlgebra_baseChangeEdge`: its edge of algebras.
* `DerivedGeometry.moduleFamilyToNFin_baseChangeEdge`: its positions.
* `DerivedGeometry.tupleVertex_tupleOf`: a vertex is the vertex of its tuple.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An edge of the family given by a map of tuples goes between the vertices of the tuples. -/
theorem δ_mk₁_moduleTuples {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) :
    (moduleFamily k).δ 1 ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) = tupleVertex X ∧
      (moduleFamily k).δ 0 ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) = tupleVertex Y :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 1
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 0
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- A vertex of the family of modules is the vertex of its tuple. -/
theorem tupleVertex_tupleOf (v : (moduleFamily k) _⦋0⦌) : tupleVertex (tupleOf v) = v := by
  obtain ⟨f, hf⟩ : ∃ f : (show (moduleTuples k).Obj from
        tupleOf ((moduleFamily k).δ 1 ((moduleFamily k).σ 0 v))) ⟶
      (show (moduleTuples k).Obj from tupleOf ((moduleFamily k).δ 0 ((moduleFamily k).σ 0 v))),
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (moduleFamily k).σ 0 v :=
    ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from
        (moduleFamily k).σ 0 v)).symm⟩
  have h1 : (moduleFamily k).δ 1 ((moduleFamily k).σ 0 v) = v :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  have h2 := (δ_mk₁_moduleTuples f).1
  rw [hf] at h2
  exact (congrArg (fun x => tupleVertex (tupleOf x)) h1).symm.trans (h2.symm.trans h1)

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (n : ℕ)
  (M : Fin n → SemifreeModule R.1.obj)

/-- The base change edge goes from the tuple to the tuple of base changes. -/
theorem δ_baseChangeEdge :
    (moduleFamily k).δ 1 (baseChangeEdge φ n M) = tupleVertex ⟨R, FinPtd.of n, M⟩ ∧
      (moduleFamily k).δ 0 (baseChangeEdge φ n M) =
        tupleVertex ⟨S, FinPtd.of n, fun a => (M a).baseChange φ.hom⟩ :=
  δ_mk₁_moduleTuples (baseChangeHom φ n M)

/-- The base change edge lies over the edge of the map of algebras. -/
theorem moduleFamilyToAlgebra_baseChangeEdge :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (baseChangeEdge φ n M) = (algebraEdge φ).edge := by
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j <;> refine (Category.comp_id _).trans ?_ <;> ext d σ <;>
      first
      | rfl
      | exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
          (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The base change edge does not move the positions. -/
theorem moduleFamilyToNFin_baseChangeEdge :
    (moduleFamilyToNFin k).app (op ⦋1⦌) (baseChangeEdge φ n M) =
      (NFin.{u + 1}).σ 0 (NFin.pt n) := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

end DerivedGeometry
