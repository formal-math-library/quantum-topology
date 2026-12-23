/-
The maps of universal representation and character rings given by a homomorphism of groups:
evaluation at representations, traces, identity and composition.
-/
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Mathlib.Analysis.Complex.Basic

/-!
# Restriction and the universal character ring

The map of universal representation rings given by a homomorphism of groups `f : Γ → Γ'` is dual
to the restriction of representations along `f`: evaluating its value at a representation `ρ` of
`Γ'` is evaluating at `ρ ∘ f`.  On the universal character rings it carries the trace of `γ` to
the trace of `f γ`, and it is compatible with identities and composition.
-/

namespace CharacterVariety

variable (k : Type*) [CommRing k] {Γ Γ' Γ'' : Type*} [Group Γ] [Group Γ'] [Group Γ'']

namespace RepRing

/-- Evaluating at a representation `ρ` of `Γ'`, after the map given by a homomorphism
`f : Γ →* Γ'`, is evaluating at the restriction `ρ ∘ f`. -/
theorem liftHom_comp_map {B : Type*} [CommRing B] [Algebra k B] (f : Γ →* Γ')
    (ρ : Γ' →* Matrix.SpecialLinearGroup (Fin 2) B) :
    (liftHom ρ).comp (map k f) = liftHom (ρ.comp f) := by
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  have h : (univMatrix k Γ γ).map ((liftHom ρ).comp (map k f))
      = ((univMatrix k Γ γ).map (map k f)).map (liftHom ρ) := by
    ext i j
    rfl
  rw [h, map_map_univMatrix, map_liftHom_univMatrix, map_liftHom_univMatrix]
  rfl

/-- The value at `ρ` of the image of `x` under the map given by `f` is the value of `x` at the
restriction `ρ ∘ f`. -/
theorem liftHom_map_apply {B : Type*} [CommRing B] [Algebra k B] (f : Γ →* Γ')
    (ρ : Γ' →* Matrix.SpecialLinearGroup (Fin 2) B) (x : RepRing k Γ) :
    liftHom ρ (map k f x) = liftHom (ρ.comp f) x :=
  congrArg (fun φ : RepRing k Γ →ₐ[k] B => φ x) (liftHom_comp_map k f ρ)

end RepRing

namespace CharRing

/-- The map given by `f` carries the universal trace of `γ` to the universal trace of `f γ`. -/
theorem map_tr (f : Γ →* Γ') (γ : Γ) : map k f (tr k Γ γ) = tr k Γ' (f γ) := by
  apply Subtype.ext
  show RepRing.map k f (RepRing.univMatrix k Γ γ).trace = (RepRing.univMatrix k Γ' (f γ)).trace
  rw [← RepRing.map_map_univMatrix]
  simp [Matrix.trace]

/-- The map of universal character rings given by the identity homomorphism is the identity. -/
theorem map_id : map k (MonoidHom.id Γ) = AlgHom.id k (CharRing k Γ) := by
  ext x
  rw [coe_map, RepRing.map_id]
  rfl

/-- The map of universal character rings given by a composite of homomorphisms is the composite of
the maps given by the homomorphisms. -/
theorem map_comp (g : Γ' →* Γ'') (f : Γ →* Γ') :
    map k (g.comp f) = (map k g).comp (map k f) := by
  ext x
  rw [coe_map, RepRing.map_comp]
  rfl

end CharRing

end CharacterVariety
