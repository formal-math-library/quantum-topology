/-
Tests for the graded tensor product of modules and for finite dimensional graded vector spaces.
-/
import Canon.GradedObject.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite dimensional graded vector spaces: tests

* `isFiniteDimensional_iff`: a graded vector space is finite dimensional if and only if every
  homogeneous part is finite dimensional and all but finitely many of them are zero.
* `iSup_range_ιTensorObj`: the part of degree `j` of a graded tensor product is spanned by the
  images of the tensor products `X i₁ ⊗ Y i₂` with `i₁ + i₂ = j`.
* `isFiniteDimensional_tensorUnit`, `isFiniteDimensional_tensorObj`, `isFiniteDimensional_of_iso`:
  the unit of the graded tensor product is finite dimensional, and so are a tensor product of
  finite dimensional graded vector spaces and a graded vector space isomorphic to a finite
  dimensional one; so these form a full monoidal subcategory (`isMonoidal_isFiniteDimensional`).
* an example, with parts of dimensions `1`, `2`, `1` in the degrees `-1`, `0`, `1`, and two graded
  vector spaces that are not finite dimensional: `ℚ` in every degree, and a space of infinite
  dimension in degree `0`.
-/

namespace CategoryTheory.GradedObject

universe u

open Limits MonoidalCategory

open scoped DirectSum TensorProduct

section Defs

variable {I : Type} [DecidableEq I] {k : Type u} [Field k]

/-- A graded vector space is finite dimensional if and only if every homogeneous part is finite
dimensional and all but finitely many homogeneous parts are zero. -/
theorem isFiniteDimensional_iff (X : GradedObject I (ModuleCat.{u} k)) :
    isFiniteDimensional I k X ↔
      (∀ i, Module.Finite k (X i)) ∧ {i | Nontrivial (X i)}.Finite := by
  classical
  constructor
  · intro h
    have h' : Module.Finite k (⨁ i, X i) := h
    refine ⟨fun i => ?_, ?_⟩
    · refine Module.Finite.of_surjective (DirectSum.component k I (fun i => X i) i) fun x => ?_
      exact ⟨DirectSum.lof k I (fun i => X i) i x,
        DirectSum.component.lof_self k (M := fun i => X i) i x⟩
    · obtain ⟨s, hs⟩ := h'.fg_top
      refine Set.Finite.subset
        (s.finite_toSet.biUnion fun x _ => (DFinsupp.support x).finite_toSet) fun i hi => ?_
      simp only [Set.mem_iUnion, Finset.mem_coe, DFinsupp.mem_support_toFun, exists_prop]
      by_contra hcon
      push Not at hcon
      have hzero : DirectSum.component k I (fun i => X i) i = 0 := by
        apply LinearMap.ext_on_range (v := fun x : s => (x : ⨁ i, X i))
        · simpa using hs
        · rintro ⟨x, hx⟩
          exact hcon x hx
      have : Subsingleton (X i) := by
        refine ⟨fun a b => ?_⟩
        have ha := DirectSum.component.lof_self k (M := fun i => X i) i a
        have hb := DirectSum.component.lof_self k (M := fun i => X i) i b
        rw [hzero] at ha hb
        rw [← ha, ← hb]
        rfl
      exact not_nontrivial (X i) hi
  · rintro ⟨hfin, hsupp⟩
    show Module.Finite k (⨁ i, X i)
    refine ⟨?_⟩
    have htop : (⊤ : Submodule k (⨁ i, X i)) =
        ⨆ i ∈ hsupp.toFinset, LinearMap.range (DirectSum.lof k I (fun i => X i) i) := by
      refine le_antisymm ?_ le_top
      rw [← DFinsupp.iSup_range_lsingle]
      refine iSup_le fun i => ?_
      by_cases hi : Nontrivial (X i)
      · exact le_biSup (fun i => LinearMap.range (DirectSum.lof k I (fun i => X i) i))
          (by simpa using hi)
      · rw [not_nontrivial_iff_subsingleton] at hi
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
        exact zero_mem _
    rw [htop]
    refine Submodule.fg_biSup _ _ fun i _ => ?_
    rw [LinearMap.range_eq_map]
    exact (hfin i).fg_top.map _

/-- A graded vector space isomorphic to a finite dimensional one is finite dimensional. -/
theorem isFiniteDimensional_of_iso {X Y : GradedObject I (ModuleCat.{u} k)} (e : X ≅ Y)
    (hX : isFiniteDimensional I k X) : isFiniteDimensional I k Y := by
  rw [isFiniteDimensional_iff] at hX ⊢
  have he : ∀ i, X i ≃ₗ[k] Y i := fun i => ((eval i).mapIso e).toLinearEquiv
  refine ⟨fun i => ?_, ?_⟩
  · have := hX.1 i
    exact Module.Finite.equiv (he i)
  · refine hX.2.subset fun i hi => ?_
    exact (he i).toEquiv.nontrivial_congr.mpr hi

end Defs

section Monoidal

variable {I : Type} [AddMonoid I] [DecidableEq I] {k : Type u} [Field k]

/-- The homogeneous part of degree `j` of a graded tensor product is spanned by the images of the
tensor products of the homogeneous parts of degrees `i₁` and `i₂` with `i₁ + i₂ = j`. -/
theorem iSup_range_ιTensorObj (X Y : GradedObject I (ModuleCat.{u} k)) (j : I) :
    ⨆ p : {p : I × I // p.1 + p.2 = j},
      LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 j p.2).hom = ⊤ := by
  set N : Submodule k ((X ⊗ Y : GradedObject I (ModuleCat.{u} k)) j) :=
    ⨆ p : {p : I × I // p.1 + p.2 = j},
      LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 j p.2).hom with hN
  have h : ModuleCat.ofHom N.mkQ = 0 := by
    refine Monoidal.tensorObj_ext _ _ fun i₁ i₂ hi => ?_
    ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Limits.comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (le_iSup (fun p : {p : I × I // p.1 + p.2 = j} =>
      LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 j p.2).hom) ⟨(i₁, i₂), hi⟩)
      ⟨x, rfl⟩
  have h' : N.mkQ = 0 := by
    have := congrArg ModuleCat.Hom.hom h
    simpa using this
  rw [← Submodule.ker_mkQ N, h', LinearMap.ker_zero]

private theorem fg_iSup_of_finite_ne_bot {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (N : ι → Submodule R M) (h : ∀ i, (N i).FG) (hfin : {i | N i ≠ ⊥}.Finite) :
    (⨆ i, N i).FG := by
  classical
  have : ⨆ i, N i = ⨆ i ∈ hfin.toFinset, N i := by
    refine le_antisymm (iSup_le fun i => ?_) (iSup₂_le fun i _ => le_iSup N i)
    by_cases hi : N i = ⊥
    · rw [hi]; exact bot_le
    · exact le_biSup N (by simpa using hi)
  rw [this]
  exact Submodule.fg_biSup _ _ fun i _ => h i

omit [DecidableEq I] in
private theorem range_ιTensorObj_eq_bot (X Y : GradedObject I (ModuleCat.{u} k))
    (i₁ i₂ j : I) (h : i₁ + i₂ = j) (hne : ¬ (Nontrivial (X i₁) ∧ Nontrivial (Y i₂))) :
    LinearMap.range (Monoidal.ιTensorObj X Y i₁ i₂ j h).hom = ⊥ := by
  have hsub : Subsingleton (TensorProduct k (X i₁) (Y i₂)) := by
    rw [not_and_or, not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton] at hne
    refine ⟨fun a b => ?_⟩
    have hz : ∀ c : TensorProduct k (X i₁) (Y i₂), c = 0 := by
      intro c
      induction c using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
        rcases hne with hne | hne
        · rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
        · rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hz a, hz b]
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  have hx : x = 0 := hsub.elim (α := TensorProduct k (X i₁) (Y i₂)) x 0
  rw [hx, map_zero]
  exact zero_mem _

/-- The graded tensor product of two finite dimensional graded vector spaces is finite
dimensional. -/
theorem isFiniteDimensional_tensorObj {X Y : GradedObject I (ModuleCat.{u} k)}
    (hX : isFiniteDimensional I k X) (hY : isFiniteDimensional I k Y) :
    isFiniteDimensional I k (X ⊗ Y) := by
  classical
  rw [isFiniteDimensional_iff] at hX hY ⊢
  obtain ⟨hXf, hXs⟩ := hX
  obtain ⟨hYf, hYs⟩ := hY
  have hfin : ∀ j : I, {p : {p : I × I // p.1 + p.2 = j} |
      LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 j p.2).hom ≠ ⊥}.Finite := by
    intro j
    refine Set.Finite.subset
      (Set.Finite.preimage (Subtype.val_injective.injOn) (hXs.prod hYs)) fun p hp => ?_
    by_contra hcon
    exact hp (range_ιTensorObj_eq_bot X Y _ _ j p.2 (by simpa using hcon))
  refine ⟨fun j => ⟨?_⟩, ?_⟩
  · rw [← iSup_range_ιTensorObj X Y j]
    refine fg_iSup_of_finite_ne_bot _ (fun p => ?_) (hfin j)
    rw [LinearMap.range_eq_map]
    have : Module.Finite k (TensorProduct k (X p.1.1) (Y p.1.2)) := by
      have := hXf p.1.1
      have := hYf p.1.2
      infer_instance
    exact (Module.Finite.fg_top (R := k) (M := TensorProduct k (X p.1.1) (Y p.1.2))).map _
  · refine Set.Finite.subset ((hXs.prod hYs).image fun p : I × I => p.1 + p.2) fun j hj => ?_
    by_contra hcon
    have hbot : ∀ p : {p : I × I // p.1 + p.2 = j},
        LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 j p.2).hom = ⊥ := by
      intro p
      refine range_ιTensorObj_eq_bot X Y _ _ j p.2 fun hp => hcon ?_
      exact ⟨p.1, ⟨hp.1, hp.2⟩, p.2⟩
    have htop := iSup_range_ιTensorObj X Y j
    simp only [hbot, iSup_bot] at htop
    have : Subsingleton ((X ⊗ Y : GradedObject I (ModuleCat.{u} k)) j) := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule k ((X ⊗ Y : GradedObject I (ModuleCat.{u} k)) j)) := by
        rw [htop]; trivial
      have hb : b ∈ (⊥ : Submodule k ((X ⊗ Y : GradedObject I (ModuleCat.{u} k)) j)) := by
        rw [htop]; trivial
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]
    exact not_nontrivial _ hj

/-- The homogeneous parts of the unit of the graded tensor product in the degrees other than `0`
are zero. -/
theorem subsingleton_tensorUnit_apply (i : I) (hi : i ≠ 0) :
    Subsingleton ((𝟙_ (GradedObject I (ModuleCat.{u} k))) i) := by
  have hinit := Monoidal.isInitialTensorUnitApply (C := ModuleCat.{u} k) i hi
  refine ⟨fun a b => ?_⟩
  have h0 : (𝟙 ((𝟙_ (GradedObject I (ModuleCat.{u} k))) i)) = 0 := hinit.hom_ext _ _
  have ha : a = 0 := by
    have := congrArg (fun f => f.hom a) h0
    simpa using this
  have hb : b = 0 := by
    have := congrArg (fun f => f.hom b) h0
    simpa using this
  rw [ha, hb]

/-- The unit of the graded tensor product, the field in degree `0`, is finite dimensional. -/
theorem isFiniteDimensional_tensorUnit :
    isFiniteDimensional I k (𝟙_ (GradedObject I (ModuleCat.{u} k))) := by
  classical
  rw [isFiniteDimensional_iff]
  refine ⟨fun i => ?_, (Set.finite_singleton 0).subset fun i hi => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      have : Module.Finite k (𝟙_ (ModuleCat.{u} k)) := Module.Finite.self k
      exact Module.Finite.equiv
        (Monoidal.tensorUnit₀ (I := I) (C := ModuleCat.{u} k)).toLinearEquiv.symm
    · have := subsingleton_tensorUnit_apply (k := k) i hi
      exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  · by_contra hcon
    have := subsingleton_tensorUnit_apply (k := k) i hcon
    exact not_nontrivial _ hi

/-- The finite dimensional graded vector spaces form a full monoidal subcategory of the graded
vector spaces. -/
theorem isMonoidal_isFiniteDimensional : (isFiniteDimensional I k).IsMonoidal where
  prop_unit := isFiniteDimensional_tensorUnit
  prop_tensor _ _ h₁ h₂ := isFiniteDimensional_tensorObj h₁ h₂

end Monoidal

section Examples

/-- An example: the graded rational vector space with parts of dimensions `1`, `2`, `1` in the
degrees `-1`, `0`, `1` and zero in the other degrees is finite dimensional. -/
theorem isFiniteDimensional_example :
    isFiniteDimensional ℤ ℚ fun i => ModuleCat.of ℚ (Fin (2 - i.natAbs) → ℚ) := by
  rw [isFiniteDimensional_iff]
  refine ⟨fun i => ?_, (Set.toFinite ({-1, 0, 1} : Set ℤ)).subset fun i hi => ?_⟩
  · exact inferInstanceAs (Module.Finite ℚ (Fin (2 - i.natAbs) → ℚ))
  · by_contra hcon
    have h2 : 2 - i.natAbs = 0 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
      omega
    have : Subsingleton (Fin (2 - i.natAbs) → ℚ) := by
      rw [h2]; infer_instance
    exact not_nontrivial (Fin (2 - i.natAbs) → ℚ) hi

/-- The graded vector space with `ℚ` in every degree is not finite dimensional, although all its
homogeneous parts are. -/
theorem not_isFiniteDimensional_const :
    ¬ isFiniteDimensional ℤ ℚ fun _ => ModuleCat.of ℚ ℚ := by
  rw [isFiniteDimensional_iff]
  rintro ⟨-, h⟩
  refine Set.infinite_univ (α := ℤ) (h.subset fun i _ => ?_)
  exact inferInstanceAs (Nontrivial ℚ)

/-- The graded vector space with the space of finitely supported sequences in degree `0` and zero
in the other degrees is not finite dimensional, although only one homogeneous part is not zero. -/
theorem not_isFiniteDimensional_finsupp :
    ¬ isFiniteDimensional ℤ ℚ fun i => ModuleCat.of ℚ ({_n : ℕ // i = 0} →₀ ℚ) := by
  rw [isFiniteDimensional_iff]
  rintro ⟨h, -⟩
  have h0 : Module.Finite ℚ ({_n : ℕ // (0 : ℤ) = 0} →₀ ℚ) := h 0
  have hfin : Finite {_n : ℕ // (0 : ℤ) = 0} :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ))
  have : Infinite {_n : ℕ // (0 : ℤ) = 0} :=
    Infinite.of_injective (fun n => ⟨n, rfl⟩) fun a b h => by simpa using h
  exact not_finite {_n : ℕ // (0 : ℤ) = 0}

end Examples

end CategoryTheory.GradedObject
