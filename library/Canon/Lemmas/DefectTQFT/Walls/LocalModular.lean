import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.Condensation.LagrangianCriterion
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# Local modules over a phase algebra form a modular category

* `DefectTQFT.Walls.isModular_of_hasTrivialMugerCenter`: in characteristic zero a ribbon fusion
  category with trivial Müger centre is modular.
* `DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular`: and a modular category has trivial Müger
  centre.
* `DefectTQFT.Walls.nonempty_rightRigid_localMod`, `DefectTQFT.Walls.isModular_twistIso`: the local
  modules over a condensable algebra with trivial twist of a modular category have duals and are
  modular for the twist of the underlying objects.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

namespace DefectTQFT.Walls

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- A modular category over an algebraically closed field has trivial Müger centre. -/
theorem hasTrivialMugerCenter_of_isModular (h : IsModular k θ) : HasTrivialMugerCenter C :=
  have := h.1.1
  ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h).2

variable [CharZero k]

/-- In characteristic zero a ribbon fusion category with trivial Müger centre is modular. -/
theorem isModular_of_hasTrivialMugerCenter [IsFusion k C] (hθ : IsRibbon θ)
    (hM : HasTrivialMugerCenter C) : IsModular k θ := by
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ ⟨inferInstance, hθ⟩
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mpr ⟨?_, hM⟩
  rw [← hθ.globalDim_eq_premodularDim k]
  exact globalDim_ne_zero_of_charZero k C

variable [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- The local modules over a condensable algebra of a modular category have right duals. -/
theorem nonempty_rightRigid_localMod (h : IsModular k θ) (hA : IsCondensable k A) :
    Nonempty (RightRigidCategory (LocalMod A)) := by
  have := h.1.1
  have := LocalMod.isFusion_of_isNondegenerate k (hasTrivialMugerCenter_of_isModular h) hA
  obtain ⟨hrig⟩ := IsMultitensor.rigid (k := k) (C := LocalMod A)
  exact ⟨hrig.toRightRigidCategory⟩

/-- The local modules over a condensable algebra with trivial twist of a modular category are
modular, for any right duals. -/
theorem isModular_twistIso [RightRigidCategory (LocalMod A)] (h : IsModular k θ)
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    IsModular k (LocalMod.twistIso (A := A) h.1.2.1 hθA) :=
  have := h.1.1
  have hM := hasTrivialMugerCenter_of_isModular h
  have := LocalMod.isFusion_of_isNondegenerate k hM hA
  isModular_of_hasTrivialMugerCenter (LocalMod.isRibbon_twistIso hA h.1.2 hθA)
    (LocalMod.hasTrivialMugerCenter k hM hA)

end DefectTQFT.Walls
