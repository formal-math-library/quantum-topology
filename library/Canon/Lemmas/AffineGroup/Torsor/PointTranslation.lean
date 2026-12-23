/-
Torsors that agree over an open part, with points that differ by a point of the group.
-/
import Canon.Lemmas.AffineGroup.Torsor.FibreProduct
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation

/-!
# Torsors with points over a part of the base

Two torsors over a fibre product of rings agree over the first ring and have points over the second
one.  Functions on the first torsor come from functions on the other one if the two points differ by
a point of the group over the second ring.

## Main results

* `HopfAlgebra.AffineTorsor.exists_apply_eq_of_translation`: these functions.
-/

open TensorProduct WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B₁ B₂ B₃ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing B₃]
  [Algebra k B₃]

/-- **Torsors that agree over a part of the base**, with points over the other part that differ by a
point of the group. -/
theorem exists_apply_eq_of_translation {φ₁ : B →ₐ[k] B₁} {φ₂ : B →ₐ[k] B₂} {ψ₁ : B₁ →ₐ[k] B₃}
    {ψ₂ : B₂ →ₐ[k] B₃} (hψ : ∀ b, ψ₁ (φ₁ b) = ψ₂ (φ₂ b))
    (hB : ∀ x y, ψ₁ x = ψ₂ y → ∃ b, φ₁ b = x ∧ φ₂ b = y) {P₀ P : AffineTorsor k H B}
    {Q : AffineTorsor k H B₁} (f₀ : Hom φ₁ P₀ Q) (f : Hom φ₁ P Q) {p₀ : P₀.A →ₐ[k] B₂}
    {p : P.A →ₐ[k] B₂} (hp : ∀ b, p (algebraMap B P.A b) = φ₂ b) {g : WithConv (H →ₐ[k] B₂)}
    {q : Q.A →ₐ[k] B₃} (hq : ∀ b, q (algebraMap B₁ Q.A b) = ψ₁ b)
    (hqf : q.comp f.toAlgHom = ψ₂.comp p) (hqf₀ : q.comp f₀.toAlgHom =
      P₀.isAlgebraCoaction.act (ψ₂.comp p₀) (toConv (ψ₂.comp g.ofConv))) (a : P₀.A) :
    ∃ a', f.toAlgHom a' = f₀.toAlgHom a := by
  -- the second torsor over the second ring, which has a section
  let U := P.baseChange φ₂
  let u : Hom φ₂ P U := P.baseChangeHom φ₂
  obtain ⟨s₀, ⟨hs, hs'⟩, -⟩ := u.existsUnique_algHom p (AlgHom.id k B₂) hp
  let s : U.A →ₐ[B₂] B₂ := { s₀ with commutes' := DFunLike.congr_fun hs' }
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section U s
  -- and over the overlap
  let W := U.baseChange ψ₂
  let w : Hom ψ₂ U W := U.baseChangeHom ψ₂
  obtain ⟨e, he, -⟩ := f.existsUnique_extend (χ := ψ₁) (χ' := ψ₂.comp φ₂) (fun b ↦ (hψ b).symm)
    (w.comp u fun _ ↦ rfl)
  have hw : w.toAlgHom.comp U.baseMap = W.baseMap.comp ψ₂ := AlgHom.ext w.map_algebraMap
  have h1 : e.toAlgHom = Q.isAlgebraCoaction.act (W.baseMap.comp q)
      (toConv (w.toAlgHom.comp φ.toAlgHom)) := by
    have h : w.toAlgHom.comp u.toAlgHom = (Q.isAlgebraCoaction.act (W.baseMap.comp q)
        (toConv (w.toAlgHom.comp φ.toAlgHom))).comp f.toAlgHom := by
      have h3 : U.isAlgebraCoaction.act (U.baseMap.comp s₀) (toConv φ.toAlgHom) =
        AlgHom.id k U.A := hφ
      rw [P.isAlgebraCoaction.act_comp_of_isEquivariant Q.isAlgebraCoaction f.isEquivariant,
        AlgHom.comp_assoc, hqf, ← hs, ← AlgHom.comp_assoc, ← hw, AlgHom.comp_assoc,
        ← AlgHom.comp_assoc U.baseMap, ← ofConv_toConv φ.toAlgHom, ← P.isAlgebraCoaction.comp_act,
        ← P.isAlgebraCoaction.act_comp_of_isEquivariant U.isAlgebraCoaction u.isEquivariant, h3,
        AlgHom.id_comp]
    refine f.algHom_ext (fun a ↦ ?_) fun b ↦ ?_
    · exact (DFunLike.congr_fun he a).trans (DFunLike.congr_fun h a)
    · rw [e.map_algebraMap, Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver,
        AlgHom.comp_apply, hq]
      rfl
  let Y := P₀.isAlgebraCoaction.act (U.baseMap.comp p₀)
    (toConv (U.baseMap.comp g.ofConv) * toConv φ.toAlgHom)
  have h2 : e.toAlgHom.comp f₀.toAlgHom = w.toAlgHom.comp Y := by
    rw [h1, P₀.isAlgebraCoaction.act_comp_of_isEquivariant Q.isAlgebraCoaction f₀.isEquivariant,
      AlgHom.comp_assoc, hqf₀, P₀.isAlgebraCoaction.comp_act, P₀.isAlgebraCoaction.act_act,
      P₀.isAlgebraCoaction.comp_act, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← hw,
      AlgHom.comp_assoc, AlgHom.comp_assoc, AlgHom.comp_convMul_distrib]
  obtain ⟨a', ha', -⟩ := exists_apply_eq_and hψ hB f u e w (fun a ↦ DFunLike.congr_fun he a)
    (DFunLike.congr_fun h2 a)
  exact ⟨a', ha'⟩

end HopfAlgebra.AffineTorsor
