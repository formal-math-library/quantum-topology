import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Functions on a product with a proper variety

If a quasi-compact quasi-separated scheme `X` over a field has only constant functions, every
function on `X × T` is pulled back from `T`. This applies to a proper integral `X` over an
algebraically closed field, in particular to an abelian variety, so connections on a family of
bundles over `T` form a torsor under invariant forms with coefficients in functions of `T`.

## Main results

* `AlgebraicGeometry.bijective_appTop_of_universallyClosed`: only constant functions.
* `AlgebraicGeometry.bijective_appTop_snd`: functions on the product.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- An integral scheme proper over an algebraically closed field has only constant functions. -/
theorem bijective_appTop_of_universallyClosed [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [UniversallyClosed s] [LocallyOfFiniteType s] [IsIntegral X] :
    Function.Bijective s.appTop := by
  let _ := (isField_of_universallyClosed k s).toField
  have hfin := finite_appTop_of_universallyClosed k s
  let := s.appTop.hom.toAlgebra
  let φ : k →+* Γ(X, ⊤) := s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hiso : Function.Bijective (Scheme.ΓSpecIso (.of k)).inv :=
    ConcreteCategory.bijective_of_isIso _
  suffices h : Function.Bijective φ by
    refine (Function.Bijective.of_comp_iff _ hiso).1 ?_
    exact h
  let := φ.toAlgebra
  have hφ : φ.Finite := hfin.comp (RingHom.Finite.of_surjective _ hiso.2)
  have : Module.Finite k Γ(X, ⊤) := RingHom.finite_algebraMap.1 hφ
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

variable {X T P : Scheme.{u}} {s : X ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)} {fst : P ⟶ X}
  {snd : P ⟶ T}

/-- If `X` has only constant functions, functions on `X × T` come from `T`. -/
theorem bijective_appTop_snd [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace T]
    [QuasiSeparatedSpace T] [Flat t] (H : IsPullback fst snd s t)
    (hs : Function.Bijective s.appTop) : Function.Bijective snd.appTop := by
  have : IsIso s.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hs
  have hflat : (s.appLE ⊤ ⊤ le_top).hom.Flat := by
    rw [show s.appLE ⊤ ⊤ le_top = s.appTop from Scheme.Hom.appLE_eq_app _]
    exact .of_bijective hs
  have hiso := isIso_pushoutSection_of_isCompact_of_flat_right_of_ringHomFlat H
    (US := ⊤) (UT := ⊤) (UX := ⊤) le_top le_top (UY := ⊤) (by simp) (isAffineOpen_top _)
    isCompact_univ isQuasiSeparated_univ isCompact_univ isQuasiSeparated_univ hflat
  have hpo := (isIso_pushoutSection_iff H le_top le_top (by simp)).1 hiso
  have e : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (h : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤),
      f.appLE ⊤ ⊤ h = f.appTop := fun f h => Scheme.Hom.appLE_eq_app _
  have : IsIso (s.appLE ⊤ ⊤ le_top) := (e s _).symm ▸ inferInstance
  have := hpo.isIso_inr_of_isIso
  rw [← e snd (by simp)]
  exact ConcreteCategory.bijective_of_isIso _

end AlgebraicGeometry

end
