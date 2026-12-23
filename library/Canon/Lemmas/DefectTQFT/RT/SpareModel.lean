/-
A small model of a modular category with countably many copies of every object.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.SmallModel

/-!
# Small models with spare copies

A modular category with morphisms in the universe of the scalars is equivalent to one with objects
one universe higher, in which every object has countably many copies.  So finitely many objects of
the large category have distinct objects over them in the small one, up to isomorphism, whether
or not some of them are isomorphic.

## Main results

* `TensorCat.exists_spare_monoidal_model`: for fusion categories.
* `TensorCat.exists_spare_modular_model`: for modular categories.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type v} [Field k]

/-- A fusion category has a small model with spare copies: every finite set of its objects has a
section up to isomorphism which is injective on the set. -/
theorem exists_spare_monoidal_model (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] :
    ∃ (K : Type (v + 1)) (_ : Category.{v} K) (_ : Preadditive K) (_ : Linear k K)
      (_ : MonoidalCategory K) (F : K ⥤ C) (_ : F.Monoidal),
      F.IsEquivalence ∧ IsTensorFunctor k F ∧
        ∀ T : Set C, T.Finite → ∃ s : C → K, (∀ c, Nonempty (F.obj (s c) ≅ c)) ∧ T.InjOn s := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S, hS, hall⟩ := IsMultifusion.finite_simples (k := k) (C := C)
  obtain ⟨φ, hφ⟩ : ∃ φ : ULift.{v + 1} (ℕ × Σ m : ℕ, Fin m → Fin n) → C,
      ∀ (i m : ℕ) (j : Fin m → Fin n), φ ⟨(i, ⟨m, j⟩)⟩ = ⨁ fun l => S (j l) :=
    ⟨fun j => ⨁ fun l : Fin j.down.2.1 => S (j.down.2.2 l), fun _ _ _ => rfl⟩
  have hobj : ∀ X : C, ∃ a : Σ m : ℕ, Fin m → Fin n, ∀ i, Nonempty (φ ⟨(i, a)⟩ ≅ X) := fun X => by
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    choose j hj using fun i => hall (T i) (hT i)
    exact ⟨⟨m, j⟩, fun i => ⟨eqToIso (hφ i m j) ≪≫
      (biproduct.mapIso fun l => (hj l).some).symm ≪≫
        (biproduct.uniqueUpToIso T hb).symm ≪≫ e.symm⟩⟩
  choose a ha using hobj
  have heq : (inducedFunctor φ).IsEquivalence :=
    { faithful := inferInstance, full := inferInstance
      essSurj := ⟨fun X => ⟨⟨(0, a X)⟩, ha X 0⟩⟩ }
  let _ : MonoidalCategory (InducedCategory C φ) :=
    Monoidal.transport (inducedFunctor φ).asEquivalence.symm
  let hM : (inducedFunctor φ).Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported
      (inducedFunctor φ).asEquivalence.symm).inverse.Monoidal)
  refine ⟨InducedCategory C φ, inferInstance, inferInstance, inferInstance, inferInstance,
    inducedFunctor φ, hM, heq, IsTensorFunctor.of_isEquivalence _, fun T hT => ?_⟩
  classical
  obtain ⟨N, f, hf⟩ : ∃ (N : ℕ) (f : T → Fin N), Function.Injective f :=
    have := hT.fintype
    ⟨_, Fintype.equivFin T, (Fintype.equivFin T).injective⟩
  refine ⟨fun c => ⟨(if h : c ∈ T then (f ⟨c, h⟩ : ℕ) else 0, a c)⟩, fun c => ha c _,
    fun c hc d hd h => ?_⟩
  have e := congrArg (fun x : InducedCategory C φ => x.down.1) h
  simp only [dif_pos hc, dif_pos hd] at e
  exact congrArg Subtype.val (hf (Fin.ext e))

/-- **A modular category has a small modular model with spare copies.** -/
theorem exists_spare_modular_model {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsModular k θ) :
    ∃ (K : Type (v + 1)) (_ : Category.{v} K) (_ : Preadditive K) (_ : Linear k K)
      (_ : MonoidalCategory K) (_ : MonoidalPreadditive K) (_ : MonoidalLinear k K)
      (_ : BraidedCategory K) (_ : RigidCategory K) (θK : 𝟭 K ≅ 𝟭 K) (F : K ⥤ C)
      (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧ PreservesTwist F θK θ ∧
        IsModular k θK ∧
          ∀ T : Set C, T.Finite → ∃ s : C → K, (∀ c, Nonempty (F.obj (s c) ≅ c)) ∧ T.InjOn s := by
  have : IsFusion k C := hθ.1.1
  obtain ⟨K, iK, iP, iL, iM, F, hFM, hFE, hFt, hsec⟩ := exists_spare_monoidal_model (k := k) C
  have hK : IsFusion k K :=
    (show IsTensorEquivalent k K C from ⟨F, hFM, hFt, hFE⟩).symm.isFusion
  obtain ⟨hR⟩ := hK.toIsMultifusion.toIsMultitensor.rigid
  have hPA := IsMultitensor.monoidalPreadditiveB (k := k) (C := K)
  have hLA := IsMultitensor.monoidalLinear (k := k) (C := K)
  let _ : BraidedCategory K := BraidedCategory.ofFullyFaithful F
  let _ : F.Braided := braidedOfFullyFaithful F
  have : F.Additive := hFt.1
  have : F.Linear k := hFt.2.1
  have hp : PreservesTwist F (pullbackTwist F θ) θ := map_pullbackTwist_app F θ
  exact ⟨K, iK, iP, iL, iM, hPA, hLA, inferInstance, hR, pullbackTwist F θ, F, inferInstance,
    inferInstance, inferInstance, hFE, hp, (isModular_iff_of_preservesTwist k F hp).2 hθ, hsec⟩

end TensorCat
