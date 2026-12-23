/-
The distinguished character of a finite-dimensional Hopf algebra and the distinguished invertible
object of its category of representations.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Hopf.Modulus
import Canon.Lemmas.Hopf.CharRep
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# The distinguished character as an invertible object

Etingof, Gelaki, Nikshych and Ostrik read the distinguished character of a finite-dimensional Hopf
algebra off a left integral and show that its representation is the distinguished invertible object,
whose left dual is the socle of the projective cover of the trivial representation.

## Main statement

* `Checks.DistinguishedCharacter.isDistinguishedCharacter_iff`: a character is distinguished exactly
  when its representation is the distinguished invertible object.
* `Checks.DistinguishedCharacter.isDistinguishedCharacter_counit_iff`: it is trivial exactly when
  the left integrals are the right integrals.
-/

universe u

open CategoryTheory MonoidalCategory Hopf Hopf.FDRep

namespace Checks.DistinguishedCharacter

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- On the antipode of a left integral an element acts by the value of the distinguished character
at the inverse antipode of the element. -/
theorem mul_antipode_leftIntegral {α : H →ₐ[k] k} {Λ : H} (hα : ∀ h : H, Λ * h = α h • Λ) (h : H) :
    h * HopfAlgebra.antipode k Λ =
      α ((antipodeEquiv (k := k)).symm h) • HopfAlgebra.antipode k Λ := by
  have h1 := (antipodeEquiv (k := k) (A := H)).apply_symm_apply h
  calc h * HopfAlgebra.antipode k Λ
      = HopfAlgebra.antipode k ((antipodeEquiv (k := k)).symm h) * HopfAlgebra.antipode k Λ :=
        congrArg (· * HopfAlgebra.antipode k Λ) h1.symm
    _ = _ := by rw [← HopfAlgebra.antipode_mul_antidistrib, hα, map_smul]

/-- The representation of the distinguished character is the distinguished invertible object. -/
theorem isDistinguishedInvertibleObject_ofChar {α : H →ₐ[k] k}
    (hα : IsDistinguishedCharacter k α) : IsDistinguishedInvertibleObject (ofChar α) := by
  let := Hopf.FDRep.abelian k H
  have := Hopf.FDRep.isFiniteTensorCategory k H
  have : Simple (𝟙_ (Hopf.FDRep k H)) := simple_unit
  obtain ⟨Λ, h0, hΛ, hΛα⟩ := hα
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ (Hopf.FDRep k H))
  have := hp.projective
  have hpe := hp.epi
  have : Injective P := IsFiniteTensorCategory.injective_of_projective k P
  have : IsArtinianObject P :=
    (IsFiniteAbelian.isFiniteLengthObject (k := k) P).isArtinianObject
  have hP0 : ¬ Limits.IsZero P := fun h => by
    rw [h.eq_of_src p 0] at hpe
    exact Simple.not_isZero (𝟙_ (Hopf.FDRep k H)) (Limits.IsZero.of_epi_zero P _)
  obtain ⟨Y, i, hY, hi, hsoc⟩ :=
    exists_simple_mono_forall_factor_of_injective hP0 (hp.isUnit_or_isNilpotent k)
  obtain ⟨v, hv⟩ : ∃ v : P.V, p.1 v = (1 : k) := by
    have h1 : p.1 ≠ 0 := fun h => by
      have h2 : p = 0 := hom_ext h
      rw [h2] at hpe
      exact Simple.not_isZero (𝟙_ (Hopf.FDRep k H)) (Limits.IsZero.of_epi_zero P _)
    obtain ⟨u, hu⟩ : ∃ u, p.1 u ≠ 0 := by
      by_contra! h
      exact h1 (LinearMap.ext h)
    exact ⟨(p.1 u : k)⁻¹ • u, (map_smul p.1 _ _).trans (inv_mul_cancel₀ (G₀ := k) hu)⟩
  let e : regular k H ⟶ 𝟙_ (Hopf.FDRep k H) := (homRegularEquiv _).symm (1 : k)
  have he : ∀ x : H, e.1 (regularEquiv k H x) = Coalgebra.counit (R := k) x := fun x => by
    have h1 := e.2.apply x (regularEquiv k H 1)
    rw [regular_ρ_apply, mul_one] at h1
    have h2 : e.1 (regularEquiv k H 1) = (1 : k) :=
      (homRegularEquiv (𝟙_ (Hopf.FDRep k H))).apply_symm_apply (1 : k)
    rw [h1, h2]
    exact mul_one (Coalgebra.counit (R := k) x)
  have : Epi e := ⟨fun g h hgh => hom_ext (LinearMap.ext fun (c : k) => by
    have h1 := LinearMap.congr_fun (congrArg Subtype.val hgh) (regularEquiv k H (algebraMap k H c))
    have h2 : e.1 (regularEquiv k H (algebraMap k H c)) = c := by
      rw [he]
      exact Bialgebra.counit_algebraMap c
    exact (congrArg g.1 h2).symm.trans (h1.trans (congrArg h.1 h2)))⟩
  obtain ⟨s, hs⟩ := Projective.factors p e
  let w : P.V := P.ρ (HopfAlgebra.antipode k Λ) v
  have hw : s.1 w = regularEquiv k H (HopfAlgebra.antipode k Λ) := by
    obtain ⟨b, hb⟩ := (regularEquiv k H).surjective (s.1 v)
    have h1 : Coalgebra.counit (R := k) b = 1 := by
      rw [← he, hb]
      exact (LinearMap.congr_fun (congrArg Subtype.val hs) v).trans hv
    rw [s.2.apply, ← hb, regular_ρ_apply, rightIntegral_antipode hΛ, h1, one_smul]
  have hw0 : w ≠ 0 := fun h => by
    rw [h, map_zero, eq_comm, LinearEquiv.map_eq_zero_iff] at hw
    exact h0 ((antipode_bijective k H).1 (hw.trans (map_zero _).symm))
  let j : inverseDual (ofChar α) ⟶ P :=
    ⟨LinearMap.toSpanSingleton k P.V w ∘ₗ Module.Dual.eval k k 1,
      mem_intertwiners fun a => LinearMap.ext fun (φ : Module.Dual k k) => by
      have h1 : P.ρ a w = α ((antipodeEquiv (k := k)).symm a) • w := by
        have h2 := congrArg (fun x => P.ρ x v) (mul_antipode_leftIntegral hΛα a)
        simp only [map_mul, map_smul] at h2
        exact h2
      change φ (α ((antipodeEquiv (k := k)).symm a) * 1) • w = P.ρ a (φ 1 • w)
      rw [map_smul, h1, ← smul_eq_mul, map_smul, smul_smul, smul_eq_mul, mul_comm]⟩
  have hD : Simple (inverseDual (ofChar α)) := by
    refine (simple_iff _).2 ⟨inferInstanceAs (Nontrivial (Module.Dual k k)), fun W _ => ?_⟩
    have := is_simple_module_of_finrank_eq_one (A := k)
      ((Subspace.dual_finrank_eq (K := k) (V := k)).trans (Module.finrank_self k))
    exact eq_bot_or_eq_top (α := Submodule k (Module.Dual k k)) W
  have hj : Mono j := mono_of_injective j <| by
    refine (injective_iff_map_eq_zero j.1).2 fun (φ : Module.Dual k k) (h : φ 1 • w = 0) => ?_
    exact LinearMap.ext_ring ((smul_eq_zero.1 h).resolve_right hw0)
  obtain ⟨f, hf⟩ := hsoc _ j hD hj
  have : IsIso f := isIso_of_simple f fun h => by
    rw [h, Limits.zero_comp] at hf
    exact Simple.not_isZero _ (Limits.IsZero.of_mono_eq_zero j hf.symm)
  let : ExactPairing (inverseDual (ofChar α)) (ofChar α) :=
    ((rigidCategory (k := k) (A := H)).toLeftRigidCategory.leftDual (ofChar α)).exact
  refine ⟨P, p, hp, inverseDual (ofChar α), this, j, hD, hj, fun S m hS hm => ?_⟩
  obtain ⟨g, hg⟩ := hsoc S m hS hm
  exact ⟨g ≫ inv f, by rw [← hf, Category.assoc, IsIso.inv_hom_id_assoc, hg]⟩

/-- A character of a finite-dimensional Hopf algebra is distinguished exactly when its
representation is the distinguished invertible object. -/
theorem isDistinguishedCharacter_iff (β : H →ₐ[k] k) :
    IsDistinguishedCharacter k β ↔ IsDistinguishedInvertibleObject (ofChar β) := by
  refine ⟨isDistinguishedInvertibleObject_ofChar, fun h => ?_⟩
  obtain ⟨Λ, h0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨α, hα⟩ := exists_algHom_leftIntegral_mul h0 hΛ
  have h1 : IsDistinguishedCharacter k α := ⟨Λ, h0, hΛ, hα⟩
  let := Hopf.FDRep.abelian k H
  have := Hopf.FDRep.isFiniteTensorCategory k H
  exact nonempty_iso_ofChar_iff.1
    ((isDistinguishedInvertibleObject_ofChar h1).nonempty_iso k h) ▸ h1

/-- The counit is the distinguished character exactly when the left integrals are the right
integrals. -/
theorem isDistinguishedCharacter_counit_iff :
    IsDistinguishedCharacter k (Bialgebra.counitAlgHom k H) ↔
      ∀ Λ : H, IsLeftIntegral k Λ ↔ IsRightIntegral k Λ := by
  constructor
  · rintro ⟨Λ, h0, hΛ, hα⟩ x
    exact ⟨rightIntegral_of_leftIntegral h0 hΛ hα, leftIntegral_of_rightIntegral h0 hΛ hα⟩
  · intro h
    obtain ⟨Λ, h0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
    exact ⟨Λ, h0, hΛ, (h Λ).1 hΛ⟩

end Checks.DistinguishedCharacter
