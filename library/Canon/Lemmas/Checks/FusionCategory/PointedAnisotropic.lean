/-
Completely anisotropic pointed categories are those of anisotropic quadratic forms.
-/
import Canon.Lemmas.BraidRep.ShiftCentral
import Canon.Lemmas.TensorCat.CondensableHom
import Canon.Lemmas.TensorCat.CyclicAlgebraComm
import Canon.Lemmas.TensorCat.CyclicAlgebraConnected
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.PreMetricGroupCategory

/-!
# Completely anisotropic pointed categories

The completely anisotropic categories that come from quadratic forms, after Etingof, Gelaki,
Nikshych and Ostrik, Section 8.27: the pointed braided category `C(G, q)` of a finite abelian
group `G` with a quadratic form `q` is completely anisotropic exactly when `q` is anisotropic,
that is, when `q g = 1` holds for `g = 1` only.

* `iso_unit_of_braiding_eq_id`: a completely anisotropic category has no boson, an invertible
  object other than the unit object that braids trivially with itself.
* `braiding_eq_id_of_hom_ne_zero`: an invertible object that maps to a connected étale algebra
  is a boson or the unit object.
* `isCompletelyAnisotropic_iff`: the criterion for `C(G, q)`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj TensorCat

universe w v u x

namespace Checks.PointedAnisotropic

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- In a completely anisotropic category an invertible object that braids trivially with itself
is the unit object: a power of prime order of another one would generate a connected étale
algebra. -/
theorem iso_unit_of_braiding_eq_id [CharZero k] [IsFusion k C] (hC : IsCompletelyAnisotropic k C)
    {z : C} (hz : IsInvertible z) (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) : Nonempty (z ≅ 𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  by_contra hne
  obtain ⟨y, l, hl, hy, hy1, ⟨e⟩, hyβ⟩ :=
    exists_prime_order_boson k hz (not_nonempty_iff.1 hne) hβ
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, (Nat.succ_pred_prime hl).symm⟩
  have hφ := BraidRep.whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id y hyβ (m + 1) e.hom
  let _ := CyclicAlgebra.monObj y m e.hom hφ
  obtain ⟨i, -⟩ := hC (CyclicAlgebra.obj y m)
    ⟨CyclicAlgebra.isCommMonObj y m e.hom hyβ hφ,
      CyclicAlgebra.isSeparableAlgebra y m e.hom k hφ (Nat.cast_ne_zero.2 m.succ_ne_zero),
      CyclicAlgebra.finrank_unit_hom_obj k y m hl e hy1⟩
  have hs := hy.simple k
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hm : 1 < m + 1 := hl.one_lt
  let j : Fin (m + 1) := ⟨1, hm⟩
  let f : y ⟶ 𝟙_ C := (ρ_ y).inv ≫ CyclicAlgebra.incl y m j ≫ i.hom
  by_cases hf : f = 0
  · refine id_nonzero y ?_
    have h1 : CyclicAlgebra.incl y m j = 0 :=
      (cancel_mono i.hom).1 (((cancel_epi (ρ_ y).inv).1 (hf.trans comp_zero.symm)).trans
        zero_comp.symm)
    have h2 := CyclicAlgebra.incl_proj_self y m j
    rw [h1, zero_comp] at h2
    have h3 : 𝟙 (y ⊗ 𝟙_ C) = 0 := h2.symm
    rw [← (ρ_ y).inv_hom_id, ← Category.id_comp (ρ_ y).hom, h3, zero_comp, comp_zero]
  · have := isIso_of_hom_simple hf
    exact hy1.false (asIso f)

omit [IsAlgClosed k] [MonoidalCategory C] [BraidedCategory C] in
variable (k) in
include k in
/-- A non-zero morphism to a simple object of a semisimple category has a section. -/
theorem isSplitEpi_of_ne_zero [IsLocallyFinite k C] [IsSemisimple C] {X Y : C} [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) : IsSplitEpi f := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := epi_of_nonzero_to_simple hf
  exact IsSemisimple.isSplitEpi_of_epi f

/-- An invertible object with a non-zero morphism to a connected étale algebra braids trivially
with itself: the multiplication by the morphism is an isomorphism, so its square is not zero. -/
theorem braiding_eq_id_of_hom_ne_zero [IsFusion k C] {A : C} [MonObj A] (hA : IsCondensable k A)
    {z : C} (hz : IsInvertible z) {f : z ⟶ A} (hf : f ≠ 0) : (β_ z z).hom = 𝟙 (z ⊗ z) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := hA.1
  obtain ⟨hfa, hss⟩ := RightMod.isFiniteAbelian_and_isSemisimple k hA
  have := RightMod.simple_regular (A := A) hA.2.2
  let F : RightMod.free A z ⟶ RightMod.regular A := RightMod.freeDesc (RightMod.regular A) f
  have hF : F ≠ 0 := fun h => hf <| by
    have h' : f ▷ A ≫ μ[A] = 0 := congrArg Subtype.val h
    exact (RightMod.unit_whiskerRight_act (RightMod.regular A) f).symm.trans
      ((congrArg (FreeMod.unit A z ≫ ·) h').trans comp_zero)
  have := isSplitEpi_of_ne_zero k hF
  let s : A ⟶ z ⊗ A := (section_ F).1
  have hs : s ≫ f ▷ A ≫ μ[A] = 𝟙 A := congrArg Subtype.val (IsSplitEpi.id F)
  have : IsSplitMono s := IsSplitMono.mk' ⟨f ▷ A ≫ μ[A], hs⟩
  have : IsIso s := isIso_of_mono_of_FPdim_eq k s (by
    rw [FrobeniusPerron.FPdim_tensor k, (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k z).1 hz,
      _root_.one_mul])
  have hg : IsIso (f ▷ A ≫ μ[A]) := by
    rw [← IsIso.inv_eq_of_hom_inv_id hs]
    infer_instance
  have hcomm : (β_ z z).hom ≫ z ◁ f ≫ f ▷ A ≫ μ[A] = z ◁ f ≫ f ▷ A ≫ μ[A] := by
    rw [← tensorHom_def'_assoc, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  have := hz.simple k
  have := mono_of_nonzero_from_simple hf
  have : Mono (z ◁ f) := by
    obtain ⟨y, p, -, -⟩ := hz
    have := Functor.preservesMonomorphisms_of_adjunction (tensorLeftAdjunction z y)
    exact inferInstanceAs (Mono ((tensorLeft z).map f))
  rwa [← Category.assoc, cancel_mono, ← Category.id_comp (z ◁ f), ← Category.assoc, cancel_mono,
    Category.comp_id] at hcomm

/-- A connected étale algebra that receives non-zero morphisms from no simple object but the unit
object is the unit object. -/
theorem isIso_one_of_hom_eq_zero [IsFusion k C] {A : C} [MonObj A] (hA : IsCondensable k A)
    (h : ∀ (z : C) (f : z ⟶ A), Simple z → f ≠ 0 → Nonempty (z ≅ 𝟙_ C)) : IsIso η[A] := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hη : η[A] ≠ 0 := fun h0 => by
    have h1 : 𝟙 A = 0 := by
      rw [← (λ_ A).inv_hom_id, ← MonObj.one_mul, h0]
      simp
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun a b => by
      rw [← Category.comp_id a, h1, ← Category.comp_id b, h1, comp_zero, comp_zero]⟩
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hA.2.2)
  have := mono_of_nonzero_from_simple hη
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  refine isIso_of_mono_of_FPdim_eq k η[A] ?_
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k A,
    Finset.sum_eq_single (SimpleClass.unit k C) (fun a _ ha => ?_)
      (fun h => absurd (Finset.mem_univ _) h), FrobeniusPerron.FPdim_eq_of_iso e,
    (Linear.homCongr k e (Iso.refl A)).finrank_eq, hA.2.2, Nat.cast_one, _root_.one_mul]
  have : Subsingleton (a.out ⟶ A) := subsingleton_of_forall_eq 0 fun f => by
    by_contra hf
    obtain ⟨i⟩ := h a.out f inferInstance hf
    exact ha (SimpleClass.eq_of_nonempty_out_iso ⟨i ≪≫ e.symm⟩)
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]

/-- A pointed braided fusion category over an algebraically closed field of characteristic zero is
completely anisotropic exactly when it has no boson. -/
theorem isCompletelyAnisotropic_iff_of_isPointed [CharZero k] [IsFusion k C] (hP : IsPointed C) :
    IsCompletelyAnisotropic k C ↔
      ∀ z : C, Simple z → (β_ z z).hom = 𝟙 (z ⊗ z) → Nonempty (z ≅ 𝟙_ C) := by
  refine ⟨fun h z hz hβ => iso_unit_of_braiding_eq_id h (hP z hz) hβ, fun h A _ hA => ?_⟩
  have := isIso_one_of_hom_eq_zero hA fun z f hz hf =>
    h z hz (braiding_eq_id_of_hom_ne_zero hA (hP z hz) hf)
  have : IsMonHom η[A] := (default : Mon.trivial C ⟶ Mon.mk A).isMonHom_hom
  exact ⟨(asIso η[A]).symm, inferInstanceAs (IsMonHom (asIso η[A]).inv)⟩

/-- **Anisotropic quadratic forms.** The category `C(G, q)` over an algebraically closed field of
characteristic zero is completely anisotropic exactly when `q` is anisotropic. -/
theorem isCompletelyAnisotropic_iff [CharZero k] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {G : Type x} [CommGroup G] {q : G → kˣ} (hC : IsPreMetricGroupCategory k θ q) :
    IsCompletelyAnisotropic k C ↔ ∀ g, q g = 1 → g = 1 := by
  obtain ⟨hP, hpt, X, hs, hu, hm, hβ, -⟩ := hC
  have := hP.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_unit_iso_of_simple_family hu hm (IsFusion.simple_unit k C)
  rw [isCompletelyAnisotropic_iff_of_isPointed hpt]
  refine ⟨fun h g hg => ?_, fun h z hz hzβ => ?_⟩
  · obtain ⟨i⟩ := h (X g) (hs g) (by rw [hβ, hg, Units.val_one, one_smul])
    exact eq_of_iso_of_simple_family hs hu ⟨i ≪≫ e⟩
  · obtain ⟨g, ⟨i⟩, -⟩ := hu z hz
    have := hs (g * g)
    have : Simple (X g ⊗ X g) := Simple.of_iso (hm g g).some
    have h1 := braiding_self_eq_smul_of_iso i ((one_smul k (𝟙 (z ⊗ z))).symm ▸ hzβ)
    rw [hβ] at h1
    obtain rfl := h g (Units.ext (smul_id_injective_of_simple _ h1))
    exact ⟨i ≪≫ e.symm⟩

end Checks.PointedAnisotropic
