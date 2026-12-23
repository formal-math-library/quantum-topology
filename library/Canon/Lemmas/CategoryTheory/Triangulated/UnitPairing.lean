import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pairing with a generator

In a triangulated category linear over a field, composition followed by a functional `ρ` on the
endomorphisms of `U` pairs the maps `U ⟶ V` with the maps `V ⟶ U`. If the pairing is perfect for
the shifts of `U`, it is perfect on every triangulated class they generate.

## Main results

* `CategoryTheory.Pretriangulated.bijective_homPairing_middle`: two out of three.
* `CategoryTheory.Pretriangulated.bijective_homPairing_of_generated`: dévissage.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated ZeroObject

universe v u t

namespace CategoryTheory.Pretriangulated

variable {k : Type t} [Field k] {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear k D]
  {U : D} (ρ : Module.Dual k (U ⟶ U))

/-- Composition followed by a functional. -/
def homPairing (V : D) : (U ⟶ V) →ₗ[k] Module.Dual k (V ⟶ U) :=
  (Linear.comp U V U).compr₂ ρ

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
@[simp]
theorem homPairing_apply {V : D} (x : U ⟶ V) (y : V ⟶ U) : homPairing ρ V x y = ρ (x ≫ y) := rfl

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Perfectness depends only on the isomorphism class. -/
theorem bijective_homPairing_of_iso {V W : D} (e : V ≅ W)
    (h : Function.Bijective (homPairing ρ V)) : Function.Bijective (homPairing ρ W) := by
  convert ((Linear.homCongr k e (Iso.refl U)).symm.dualMap.bijective.comp h).comp
    (Linear.homCongr k (Iso.refl U) e).symm.bijective using 1
  refine funext fun x => LinearMap.ext fun y => ?_
  simp [Linear.homCongr]

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- A functional killing the maps annihilated by `f` factors through precomposition with `f`. -/
theorem exists_eq_precomp {A B : D} (f : A ⟶ B) (φ : Module.Dual k (B ⟶ U))
    (h : ∀ w : B ⟶ U, f ≫ w = 0 → φ w = 0) :
    ∃ ψ : Module.Dual k (A ⟶ U), ∀ w, φ w = ψ (f ≫ w) := by
  obtain ⟨ψ, hψ⟩ : φ ∈ LinearMap.range (Linear.leftComp k U f).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun w hw => h w hw
  exact ⟨ψ, fun w => (LinearMap.congr_fun hψ w).symm⟩

/-- The pairing is perfect for the middle term of a triangle if it is for the outer terms and
their neighbours. -/
theorem bijective_homPairing_middle (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : Function.Bijective (homPairing ρ T.obj₁))
    (h₃ : Function.Bijective (homPairing ρ T.obj₃))
    (h₁' : Function.Bijective (homPairing ρ (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃' : Function.Bijective (homPairing ρ (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (homPairing ρ T.obj₂) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ => ?_⟩
  · -- `x` comes from the first term, and that from the shifted third
    obtain ⟨a, rfl⟩ := T.coyoneda_exact₂ hT x <| h₃.1 <| by
      rw [map_zero]
      exact LinearMap.ext fun z => by simpa using LinearMap.congr_fun hx (T.mor₂ ≫ z)
    let w₀ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have hw₀ : w₀ ≫ T.mor₁ = 0 :=
      comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
    obtain ⟨ψ, hψ⟩ := exists_eq_precomp w₀ (homPairing ρ T.obj₁ a) fun w hw => by
      obtain ⟨y, rfl⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang _ hT) w hw
      exact (congrArg ρ (Category.assoc a T.mor₁ y).symm).trans (LinearMap.congr_fun hx y)
    obtain ⟨b, rfl⟩ := h₃'.2 ψ
    have hab : a = b ≫ w₀ := h₁.1 <| LinearMap.ext fun w => by simp [hψ w]
    rw [hab, Category.assoc, hw₀, comp_zero]
  · -- correct by the third term, then by the first
    obtain ⟨c, hc⟩ := h₃.2 (φ.comp (Linear.leftComp k U T.mor₂))
    obtain ⟨x, rfl⟩ := T.coyoneda_exact₃ hT c <| h₁'.1 <| by
      rw [map_zero]
      refine LinearMap.ext fun w => ?_
      have h := LinearMap.congr_fun hc (T.mor₃ ≫ w)
      simp only [homPairing_apply, LinearMap.comp_apply, Linear.leftComp_apply] at h
      rw [← Category.assoc T.mor₂, comp_distTriang_mor_zero₂₃ _ hT, zero_comp, map_zero] at h
      simpa using h
    obtain ⟨ψ, hψ⟩ := exists_eq_precomp T.mor₁ (φ - homPairing ρ T.obj₂ x) fun y hy => by
      obtain ⟨z, rfl⟩ := T.yoneda_exact₂ hT y hy
      have h := LinearMap.congr_fun hc z
      simp only [homPairing_apply, LinearMap.comp_apply, Linear.leftComp_apply,
        Category.assoc] at h
      simp [← h]
    obtain ⟨a, rfl⟩ := h₁.2 ψ
    refine ⟨x + a ≫ T.mor₁, LinearMap.ext fun y => ?_⟩
    have h := hψ y
    simp only [LinearMap.sub_apply, homPairing_apply] at h
    simp [← h]

/-- The pairing is perfect on all objects if it is perfect on the shifts of `U` and `U` generates
the category. -/
theorem bijective_homPairing_of_generated
    (hgen : ∀ (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
      P U → ∀ N, P N)
    (hU : ∀ m : ℤ, Function.Bijective (homPairing ρ (U⟦m⟧))) (V : D) :
    Function.Bijective (homPairing ρ V) := by
  let P : ObjectProperty D := fun V => ∀ m : ℤ, Function.Bijective (homPairing ρ (V⟦m⟧))
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e h m => bijective_homPairing_of_iso ρ ((shiftFunctor D m).mapIso e) (h m)⟩
  have : P.ContainsZero := ⟨⟨0, isZero_zero D, fun m => by
    have h0 : IsZero ((0 : D)⟦m⟧) := (shiftFunctor D m).map_isZero (isZero_zero D)
    exact ⟨fun _ _ _ => h0.eq_of_tgt _ _, fun φ => ⟨0, LinearMap.ext fun y => by
      simp [h0.eq_of_src y 0]⟩⟩⟩⟩
  have : P.IsStableUnderShift ℤ := ⟨fun a => ⟨fun V h m =>
    bijective_homPairing_of_iso ρ ((shiftFunctorAdd D a m).app V) (h (a + m))⟩⟩
  have : P.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk'
    fun T hT h₁ h₃ m => bijective_homPairing_middle ρ _ (T.shift_distinguished hT m) (h₁ m) (h₃ m)
      (bijective_homPairing_of_iso ρ ((shiftFunctorAdd D m 1).app _) (h₁ (m + 1)))
      (bijective_homPairing_of_iso ρ ((shiftFunctorAdd D m (-1)).app _) (h₃ (m + -1)))
  have : P.IsTriangulated := {}
  exact bijective_homPairing_of_iso ρ ((shiftFunctorZero D ℤ).app V) (hgen P hU V 0)

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- The pairing by the scalar of an endomorphism is perfect on the shifts of `U` when `U` has only
scalar endomorphisms and no maps into its other shifts. -/
theorem bijective_homPairing_shift (hρ : ρ (𝟙 U) = 1)
    (hend : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U)
    (hzero : ∀ m : ℤ, m ≠ 0 → Subsingleton (U ⟶ U⟦m⟧)) (m : ℤ) :
    Function.Bijective (homPairing ρ (U⟦m⟧)) := by
  obtain rfl | hm := eq_or_ne m 0
  · suffices h : Function.Bijective (homPairing ρ U) from
      bijective_homPairing_of_iso ρ ((shiftFunctorZero D ℤ).app U).symm h
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ => ⟨φ (𝟙 U) • 𝟙 U, ?_⟩⟩
    · obtain ⟨c, rfl⟩ := hend x
      have h := LinearMap.congr_fun hx (𝟙 U)
      simp [hρ] at h
      simp [h]
    · refine LinearMap.ext fun y => ?_
      obtain ⟨c, rfl⟩ := hend y
      simp [hρ, mul_comm]
  · have := hzero m hm
    have := hzero (-m) (by omega)
    have : Subsingleton (U⟦m⟧ ⟶ U) :=
      let e := ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D (-m))).homEquiv (X := U⟦m⟧)
        (Y := U)).trans (((shiftFunctorCompIsoId D m (-m) (by omega)).app U).homCongr
          (Iso.refl (U⟦-m⟧)))
      have : Subsingleton ((𝟭 D).obj U ⟶ U⟦-m⟧) := ‹Subsingleton (U ⟶ U⟦-m⟧)›
      e.injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, LinearMap.ext fun y => by
      simp [Subsingleton.elim y 0]⟩⟩

end CategoryTheory.Pretriangulated
