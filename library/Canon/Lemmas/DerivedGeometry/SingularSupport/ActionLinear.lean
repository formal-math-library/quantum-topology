import Canon.DerivedGeometry.DG.SingularSupport

/-!
# Linearity of composition for the action on graded maps

Composition with a class of degree zero, on either side, is linear over the ring of functions on
the singularities.

* `DerivedGeometry.DG.TotalHom.postcomp_smul`, `DerivedGeometry.DG.TotalHom.precomp_smul`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG.TotalHom

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F F' G G' : SemifreeModule R.obj}

theorem postcomp_of (g : homHomology G.toDGModule G'.toDGModule 0) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    postcomp g (DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y) =
      DirectSum.of _ n (homComp (add_zero n) g y) :=
  DirectSum.toAddMonoid_of _ n y

theorem precomp_of (f : homHomology F'.toDGModule F.toDGModule 0) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    precomp f (DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y) =
      DirectSum.of _ n (homComp (zero_add n) y f) :=
  DirectSum.toAddMonoid_of _ n y

variable [Fact (IsSemifree R)]

/-- An additive map between total modules is linear over the ring of functions on the
singularities as soon as it is compatible with the zeroth homology and the classes. -/
theorem map_smul_of_generators (T : TotalHom F G →+ TotalHom F' G')
    (h₀ : ∀ (a : CommDGAlgCat.zeroHomology R) (n : ℤ)
      (y : homHomology F.toDGModule G.toDGModule n),
      T (a • DirectSum.of _ n y) = a • T (DirectSum.of _ n y))
    (h₁ : ∀ (ξ : DegreeTwoClass R) (n : ℤ) (y : homHomology F.toDGModule G.toDGModule n),
      T (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ •
          DirectSum.of _ n y) =
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ •
          T (DirectSum.of _ n y))
    (s : SingularityRing R) (x : TotalHom F G) : T (s • x) = s • T x := by
  induction s using SymmetricAlgebra.induction generalizing x with
  | algebraMap a =>
    change T (singularityAction F G (algebraMap _ _ a) x) =
      singularityAction F' G' (algebraMap _ _ a) (T x)
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    induction x using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | of n y => exact h₀ a n y
  | ι ξ =>
    induction x using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | of n y => exact h₁ ξ n y
  | mul s t hs ht => rw [mul_smul, hs, ht, mul_smul]
  | add s t hs ht => rw [add_smul, map_add, hs, ht, add_smul]

theorem postcomp_smul (g : homHomology G.toDGModule G'.toDGModule 0) (s : SingularityRing R)
    (x : TotalHom F G) : postcomp g (s • x) = s • postcomp g x := by
  refine map_smul_of_generators (postcomp g) (fun a n y => ?_) (fun ξ n y => ?_) s x
  · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    rw [← DirectSum.of_smul, postcomp_of, postcomp_of, ← DirectSum.of_smul]
    refine congrArg _ ?_
    rw [smul_homHomology, smul_homHomology]
    exact (homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n) g _ y).trans
      ((congrArg (fun t => homComp (add_zero n) t y) (scalarCycle_comm a g)).trans
        (homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n) _ g y).symm)
  · rw [ι_smul_of, postcomp_of, postcomp_of, ι_smul_of]
    exact congrArg _ (homComp_assoc _ _ _ _ _ _ _)

theorem precomp_smul (f : homHomology F'.toDGModule F.toDGModule 0) (s : SingularityRing R)
    (x : TotalHom F G) : precomp f (s • x) = s • precomp f x := by
  refine map_smul_of_generators (precomp f) (fun a n y => ?_) (fun ξ n y => ?_) s x
  · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    rw [← DirectSum.of_smul, precomp_of, precomp_of, ← DirectSum.of_smul]
    refine congrArg _ ?_
    rw [smul_homHomology, smul_homHomology]
    exact (homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n) _ y f).symm
  · rw [ι_smul_of, precomp_of, precomp_of, ι_smul_of]
    refine congrArg _ ?_
    exact (homComp_assoc (zero_add (-2)) (show (-2 : ℤ) + n = n - 2 by omega)
        (show (-2 : ℤ) + n = n - 2 by omega) (zero_add (n - 2)) y (contractAtiyah F ξ) f).symm.trans
      ((congrArg (homComp _ y)
          (contractAtiyah_natural (zero_add (-2)) (add_zero (-2)) ξ f)).trans
        (homComp_assoc (add_zero (-2)) (zero_add n) (show (-2 : ℤ) + n = n - 2 by omega)
          (show (-2 : ℤ) + n = n - 2 by omega) y f (contractAtiyah F' ξ)))

end DerivedGeometry.DG.TotalHom
