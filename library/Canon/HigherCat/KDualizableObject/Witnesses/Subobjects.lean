import Canon.HigherCat.Duals.Sanity
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.Lemmas.HigherCat.GammaMono
import Canon.Lemmas.HigherCat.SegalVertexLift
import Canon.Lemmas.HigherCat.SignGamma

/-!
# Symmetric monoidal subobjects for the tests of dualizable objects

Examples and a counterexample of symmetric monoidal subobjects of functors from Segal's
category `Γ`, for the tests of `HigherCat.IsKDualizableObject`.

* The finite-dimensional vector spaces are a subobject of the vector spaces.
* The `Γ`-set of the integers modulo 3 up to sign receives a map from the integers modulo 3,
  a symmetric monoidal n-fold Segal space with duals, that reaches its nonzero object; but
  no symmetric monoidal subobject of it contains that object.

## Main statements

* `HigherCat.mono_fdVectIncl`: the subobject.
* `HigherCat.exists_isSymmetricMonoidal_hasDuals_signGamma_one` and
  `HigherCat.not_exists_mono_isSymmetricMonoidal_signGamma_one`: the counterexample.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The inclusion of the finite-dimensional vector spaces into all vector spaces over a field
is a monomorphism of functors from Segal's category: the finite-dimensional vector spaces are
a symmetric monoidal subcategory of the vector spaces. -/
theorem mono_fdVectIncl (K : Type u) [Field K] : Mono (fdVectIncl K) := by
  rw [mono_iff_injective_app]
  intro m k l
  exact isoNerveMap_app_app_injective (TensorFamily.finiteDimensional K (m : ℕ)).ι
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h) (op (k.unop 0)) l

/-- The quotient map from Segal's `Γ`-set of the integers modulo 3 to its quotient up to
sign. -/
def signGammaSet.proj : gammaOfMonoid (ZMod 3) ⟶ signGammaSet where
  app _ := ↾signGammaSet.mk
  naturality _ _ _ := rfl

/-- The quotient map from the `Γ`-object of the integers modulo 3, a symmetric monoidal
n-fold Segal space with duals, to the `Γ`-object up to sign. -/
def signGamma.proj (n : ℕ) : monoidGamma n (ZMod 3) ⟶ signGamma n :=
  Functor.whiskerRight signGammaSet.proj (SimplicialObject.const Type ⋙ Functor.const _)

/-- The nonzero object of the `Γ`-object up to sign is the image of an object under a natural
transformation from a symmetric monoidal n-fold Segal space with duals, the integers
modulo 3. -/
theorem exists_isSymmetricMonoidal_hasDuals_signGamma_one (n : ℕ) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (F : D ⟶ signGamma n)
      (d : (D.obj (1 : ℕ)).Obj), IsSymmetricMonoidal D ∧ HasDuals D ∧
        IsEquivalentObj ((signGamma n).obj (1 : ℕ))
          (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) (signGamma.one n) :=
  ⟨monoidGamma n (ZMod 3), signGamma.proj n, fun _ => 1, isSymmetricMonoidal_monoidGamma n _,
    (hasDuals_monoidGamma_iff_forall_isAddUnit (ZMod 3) n).2 fun x => AddGroup.isAddUnit x,
    IsEquivalentObj.refl _ _⟩

/-- The nonzero object of the `Γ`-object up to sign is not equivalent to an object of any
symmetric monoidal n-fold Segal space that maps to it by a monomorphism: such a subobject
would have an object with three nonzero components at `⟨3⟩`, whose images at `⟨2⟩` would be
determined by their components. -/
theorem not_exists_mono_isSymmetricMonoidal_signGamma_one (n : ℕ) :
    ¬ ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (ι : D ⟶ signGamma n)
      (d : (D.obj (1 : ℕ)).Obj), Mono ι ∧ IsSymmetricMonoidal D ∧
        IsEquivalentObj ((signGamma n).obj (1 : ℕ))
          (((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) (signGamma.one n) := by
  rintro ⟨D, ι, d, hmono, hD, he⟩
  have hd : ((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d = signGamma.one n :=
    (isEquivalentObj_const_discrete_iff n (signGammaSet.obj (1 : ℕ)) _ _).1 he
  let φ : ∀ m : ℕ, ((D.obj m).obj (op (zeroIndex n))) _⦋0⦌ → signGammaSet.obj m := fun m t =>
    ((ι.app m).app (op (zeroIndex n))).app (op ⦋0⦌) t
  have hφinj : ∀ m : ℕ, Function.Injective (φ m) := fun m =>
    (mono_iff_injective_app ι).1 hmono m (op (zeroIndex n)) (op ⦋0⦌)
  have hφnat : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
      (t : ((D.obj m).obj (op (zeroIndex n))) _⦋0⦌),
      φ m' (((D.map f).app (op (zeroIndex n))).app (op ⦋0⦌) t) = signGammaSet.map f (φ m t) :=
    fun f t => congrArg (fun s => (s.app (op (zeroIndex n))).app (op ⦋0⦌) t) (ι.naturality f)
  have hφπ : ∀ (m : ℕ) (t t' : ((D.obj m).obj (op (zeroIndex n))) _⦋0⦌),
      SSet.π₀.mk t = SSet.π₀.mk t' → φ m t = φ m t' := fun m t t' h =>
    congrArg (discreteHomEquiv ((ι.app m).app (op (zeroIndex n)))) h
  obtain ⟨t, ht⟩ := hD.exists_vertex_segal 3 (op (zeroIndex n)) fun _ => d
  refine signGammaSet.false_of_segal (φ 3 t) (fun β h => ?_) fun f g h => ?_
  · rw [← hφnat, hφπ 1 _ _ (ht β)] at h
    exact (by decide : (1 : ZMod 3) ≠ 0) (hd ▸ h : signGammaSet.IsZero (signGamma.one n))
  · rw [← hφnat, ← hφnat]
    refine hφπ 2 _ _ (hD.π₀_mk_eq_of_segal 2 (op (zeroIndex n)) fun β => hφinj 1 ?_)
    rw [hφnat, hφnat, hφnat, hφnat]
    exact h β

end HigherCat
