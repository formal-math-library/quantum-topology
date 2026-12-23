import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

namespace SplitGrothendieckWidening

open CategoryTheory Limits

universe v u

variable (C : Type u) [Category.{v} C]

def nonzero : ObjectProperty C := fun X => ¬ IsZero X

variable {C} [Preadditive C] [HasBinaryBiproducts C]

instance hasBinaryBiproducts_nonzero : HasBinaryBiproducts (nonzero C).FullSubcategory where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total
    { pt := ⟨X.obj ⊞ Y.obj, fun h => X.property ((biprod_isZero_iff X.obj Y.obj).1 h).1⟩
      fst := ObjectProperty.homMk biprod.fst
      snd := ObjectProperty.homMk biprod.snd
      inl := ObjectProperty.homMk biprod.inl
      inr := ObjectProperty.homMk biprod.inr
      inl_fst := by ext; simp
      inl_snd := by ext; simp
      inr_fst := by ext; simp
      inr_snd := by ext; simp }
    (ObjectProperty.hom_ext _ biprod.total)

omit [HasBinaryBiproducts C] in
theorem not_hasFiniteBiproducts_nonzero :
    ¬ HasZeroObject (nonzero C).FullSubcategory ∧
      ¬ HasFiniteBiproducts (nonzero C).FullSubcategory := by
  have h : ¬ HasZeroObject (nonzero C).FullSubcategory := by
    intro hZ
    obtain ⟨Z, hZ⟩ := hZ.zero
    have h0 : 𝟙 Z.obj = 0 := by
      simpa using congrArg (nonzero C).ι.map (hZ.eq_of_src (𝟙 Z) 0)
    exact Z.property ((IsZero.iff_id_eq_zero Z.obj).2 h0)
  exact ⟨h, fun _ => h inferInstance⟩

def ratObj : (nonzero (FGModuleCat.{0} ℚ)).FullSubcategory :=
  ⟨FGModuleCat.of ℚ ℚ, fun h => by
    have h1 := ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 h) (1 : ℚ)
    simp only [ConcreteCategory.id_apply] at h1
    exact one_ne_zero h1⟩

theorem nonzero_rat_witness :
    (¬ HasZeroObject (nonzero (FGModuleCat.{0} ℚ)).FullSubcategory ∧
      ¬ HasFiniteBiproducts (nonzero (FGModuleCat.{0} ℚ)).FullSubcategory) ∧
      SplitGrothendieckGroup.of ratObj ≠ 0 := by
  refine ⟨not_hasFiniteBiproducts_nonzero, ?_⟩
  have hb : ∀ N P : FGModuleCat.{0} ℚ, Module.finrank ℚ (N ⊞ P : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ N + Module.finrank ℚ P := by
    intro N P
    have := preservesBinaryBiproducts_of_preservesBiproducts
      (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
    have : Module.Finite ℚ ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj N) :=
      inferInstanceAs (Module.Finite ℚ N)
    have : Module.Finite ℚ ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj P) :=
      inferInstanceAs (Module.Finite ℚ P)
    have e := ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mapBiprod N P ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
    exact e.finrank_eq.trans (Module.finrank_prod ..)
  have := preservesBinaryBiproducts_of_preservesBiproducts (nonzero (FGModuleCat.{0} ℚ)).ι
  let f := SplitGrothendieckGroup.lift (C := (nonzero (FGModuleCat.{0} ℚ)).FullSubcategory)
    (fun X => (Module.finrank ℚ X.obj : ℤ)) (fun M N P e => by
      have e' : M.obj ≅ N.obj ⊞ P.obj :=
        (nonzero _).ι.mapIso e ≪≫ (nonzero _).ι.mapBiprod N P
      rw [(FGModuleCat.isoToLinearEquiv e').finrank_eq, hb]
      push_cast
      rfl)
  intro h
  have h1 := congrArg f h
  rw [SplitGrothendieckGroup.lift_of, map_zero] at h1
  simp only [ratObj, Nat.cast_eq_zero] at h1
  exact one_ne_zero ((Module.finrank_self ℚ).symm.trans h1)

section Additive

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem additive_of_eq_add {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
    {M N P : D} (e : M ≅ N ⊞ P) :
    SplitGrothendieckGroup.of M = SplitGrothendieckGroup.of N + SplitGrothendieckGroup.of P := by
  have h : FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈
      SplitGrothendieckGroup.relations D :=
    AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩
  have h' := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h'
  exact h'

end Additive

end SplitGrothendieckWidening
