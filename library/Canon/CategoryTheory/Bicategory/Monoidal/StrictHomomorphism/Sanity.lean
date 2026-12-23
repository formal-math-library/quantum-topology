/-
Tests for strict symmetric monoidal homomorphisms: the identity of every symmetric monoidal
bicategory and the homomorphisms between the double deloopings of `ℤ/4`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic.Sanity
import Canon.Lemmas.Bicategory.DeloopFourStrict

namespace CategoryTheory.Bicategory.StrictHomomorphismSanity

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A homomorphism is strict exactly when its cells, taken without the axioms, are strict. -/
theorem isStrict_iff_cells (H : SymmetricMonoidalHomomorphism M M') :
    H.IsStrict ↔ SymmetricMonoidalHomomorphismData.IsStrict (Sm := M.symmetric)
      (Sm' := M'.symmetric) H.toSyllepticMonoidalHomomorphismData :=
  ⟨fun h => ⟨h.mapId_eq, h.mapComp_eq, h.tensor_obj, h.χ_app, h.χ_naturality, h.unit_obj,
    h.ι_hom, h.u_eq, h.ω_eq, h.γ_eq, h.δ_eq⟩,
   fun h => ⟨h.mapId_eq, h.mapComp_eq, h.tensor_obj, h.χ_app, h.χ_naturality, h.unit_obj,
    h.ι_hom, h.u_eq, h.ω_eq, h.γ_eq, h.δ_eq⟩⟩

/-- Every symmetric monoidal bicategory has a strict symmetric monoidal endomorphism over the
identity homomorphism, with identity components of `χ` and `ι`. -/
theorem exists_isStrict_id :
    ∃ H : SymmetricMonoidalHomomorphism M M,
      H.toPseudofunctor = Pseudofunctor.id M ∧ H.IsStrict := by
  obtain ⟨H, hH⟩ :=
    SymmetricHomomorphismSanity.exists_symmetricMonoidalHomomorphism_symId (M := M)
  refine ⟨H, congrArg (fun K => K.toPseudofunctor) hH, ?_⟩
  rw [isStrict_iff_cells]
  rw [hH]
  exact SymBicatId.law_symId_isStrict

/-- A strict homomorphism preserves tensor products and the unit of objects on the nose, has
identity unit and composition constraints and an identity `ι`. -/
theorem IsStrict.preserves (H : SymmetricMonoidalHomomorphism M M') (h : H.IsStrict) :
    (∀ A B, M'.monoidal.tensorObj (H.obj A) (H.obj B) = H.obj (M.monoidal.tensorObj A B)) ∧
      (∀ a, ∃ e, H.mapId a = eqToIso e) ∧
      ∃ e : M'.monoidal.tensorUnit.unit = H.obj M.monoidal.tensorUnit.unit,
        H.ι.hom = eqToHom e :=
  ⟨h.tensor_obj, h.mapId_eq, h.unit_obj, h.ι_hom⟩

open DeloopFour SymmetricHomomorphismSanity in
/-- Between double deloopings of `ℤ/4` the homomorphism `deloopHom` is strict exactly when the
four cells `ω = kp - p'`, `γ = g`, `δ = ω - km + m' - g`, `u = ky - y' + ω` vanish. -/
theorem deloopHom_isStrict_iff (p m y p' m' y' k g : ZMod 4) :
    (deloopHom p m y p' m' y' k g).IsStrict ↔
      k * p - p' = 0 ∧ g = 0 ∧ k * p - p' - k * m + m' - g = 0 ∧
        k * y - y' + (k * p - p') = 0 :=
  (isStrict_iff_cells _).trans
    (syllepticData_isStrict_iff p m y p' m' y' k _ g _ _ (by revert p y p' y' k; decide))

open DeloopFour SymmetricHomomorphismSanity in
/-- The homomorphism on the identity of the double delooping of `ℤ/4` with `γ = 1`, `δ = -1`
satisfies every axiom, has a strict underlying homomorphism, and is not strict. -/
theorem not_isStrict_deloopHom : ¬ (deloopHom 0 0 0 0 0 0 1 1).IsStrict := fun h =>
  absurd ((deloopHom_isStrict_iff 0 0 0 0 0 0 1 1).1 h).2.1 (by decide)

open DeloopFour SymmetricHomomorphismSanity in
/-- A homomorphism whose cells `γ`, `δ`, `u` are zero and whose `ω` is `1` satisfies every axiom
and is not strict. -/
theorem not_isStrict_deloopHom_assoc : ¬ (deloopHom 1 1 0 0 0 1 1 0).IsStrict := fun h =>
  absurd ((deloopHom_isStrict_iff 1 1 0 0 0 1 1 0).1 h).1 (by decide)

open DeloopFour SymmetricHomomorphismSanity in
/-- A homomorphism whose cells `ω`, `δ`, `u` are zero and whose `γ` is `1` satisfies every axiom
and is not strict. -/
theorem not_isStrict_deloopHom_unitor : ¬ (deloopHom 0 0 0 0 1 0 1 1).IsStrict := fun h =>
  absurd ((deloopHom_isStrict_iff 0 0 0 0 1 0 1 1).1 h).2.1 (by decide)

open DeloopFour SymmetricHomomorphismSanity in
/-- A homomorphism whose cells `ω`, `γ`, `δ` are zero and whose `u` is `1` satisfies every axiom
and is not strict. -/
theorem not_isStrict_deloopHom_braiding : ¬ (deloopHom 0 0 1 0 0 0 1 0).IsStrict := fun h =>
  absurd ((deloopHom_isStrict_iff 0 0 1 0 0 0 1 0).1 h).2.2.2 (by decide)

end CategoryTheory.Bicategory.StrictHomomorphismSanity
