import Canon.Lemmas.AGS.GraphPresentation.Spanning

/-!
# Maps out of the presented graph algebra

## Main results

* `AGS.GraphPresentation.existsUnique_lift`: a map out of the presented graph algebra is a family of
  matrices that obeys the relations.
* `AGS.GraphPresentation.exists_algHom_iff`: the same for an algebra isomorphic to it.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra
open scoped Kronecker Matrix

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} {g m : ℕ} {A : Type*} [Ring A]
  [Algebra ℂ A]

/-- **Maps out of the presented graph algebra** are the families of matrices that obey its
relations. -/
theorem existsUnique_lift {X : Loop g m → ∀ I, Matrix (n I) (n I) A}
    (h : ∀ {I J S T}, Relation D X I J S T → S = T)
    (h1 : ∀ p I, (∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) → X p I = 1) :
    ∃! f : Presented D g m →ₐ[ℂ] A, ∀ p I, (generator D p I).map f = X p I := by
  let φ : FreeAlgebra ℂ (Loop g m × Σ I, n I × n I) →ₐ[ℂ] A :=
    FreeAlgebra.lift ℂ fun q => X q.1 q.2.1 q.2.2.1 q.2.2.2
  have hφ : ∀ p I, (freeMatrix p I).map φ = X p I := fun p I => by
    ext a b
    exact FreeAlgebra.lift_ι_apply _ _
  have hrel : ∀ ⦃x y⦄, Rel D x y → φ x = φ y := fun x y hxy => by
    cases hxy with
    | entry hST x y =>
      exact congrFun (congrFun (h ((relation_iff_exists_map φ hφ).2 ⟨_, _, hST, rfl, rfl⟩)) x) y
    | @unit p I hI a b =>
      refine (congrFun (congrFun (hφ p I) a) b).trans ?_
      rw [h1 p I hI, Matrix.one_apply, Matrix.one_apply, apply_ite φ, map_one, map_zero]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨φ, hrel⟩, fun p I => ?_, fun f hf => ?_⟩
  · ext a b
    exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ φ hrel _).trans (congrFun (congrFun (hφ p I) a) b)
  · refine RingQuot.ringQuot_ext' ℂ _ _ (FreeAlgebra.hom_ext (funext fun ⟨p, I, a, b⟩ => ?_))
    exact (congrFun (congrFun (hf p I) a) b).trans
      ((RingQuot.liftAlgHom_mkAlgHom_apply ℂ φ hrel _).trans
        (congrFun (congrFun (hφ p I) a) b)).symm

/-- For an algebra `L` that is isomorphic to the presented one, matrices `X` with entries in an
algebra are the images of the matrices `M` of the loops under a homomorphism exactly if they obey
the relations. -/
theorem exists_algHom_iff {L : Type*} [Ring L] [Algebra ℂ L] (e : Presented D g m ≃ₐ[ℂ] L)
    {M : Loop g m → ∀ I, Matrix (n I) (n I) L} (he : ∀ p I, (generator D p I).map e = M p I)
    {X : Loop g m → ∀ I, Matrix (n I) (n I) A} :
    (∃ f : L →ₐ[ℂ] A, ∀ p I, (M p I).map f = X p I) ↔
      (∀ I J S T, Relation D X I J S T → S = T) ∧
        ∀ p I, (∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) → X p I = 1 := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · have h : ∀ p I, (generator D p I).map (f.comp e.toAlgHom) = X p I := fun p I => by
      rw [← hf, ← he]
      rfl
    refine ⟨fun I J S T hST => ?_, fun p I hI => ?_⟩
    · obtain ⟨S', T', h', rfl, rfl⟩ := (relation_iff_exists_map (f.comp e.toAlgHom) h).1 hST
      rw [relation_generator h']
    · rw [← h, generator_eq_one p hI]
      ext a b
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply, apply_ite (f.comp e.toAlgHom),
        map_one, map_zero]
  · obtain ⟨f, hf, -⟩ := existsUnique_lift (fun {I J S T} => h.1 I J S T) h.2
    refine ⟨f.comp e.symm.toAlgHom, fun p I => ?_⟩
    rw [← hf, ← he]
    ext a b
    exact congrArg f (e.symm_apply_apply _)

end AGS.GraphPresentation
