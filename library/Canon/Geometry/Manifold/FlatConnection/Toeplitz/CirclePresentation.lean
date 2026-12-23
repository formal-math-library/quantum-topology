import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RepresentationTheory.Irreducible


noncomputable section

namespace FlatConnection

open Matrix

variable (g : ℕ)

def surfaceCircleRelators : Set (FreeGroup (Option (Fin g × Fin 2))) :=
  (Set.range fun x : Fin g × Fin 2 => FreeGroup.of none * FreeGroup.of (some x) *
      (FreeGroup.of none)⁻¹ * (FreeGroup.of (some x))⁻¹) ∪
    {FreeGroup.map some (FreeGroup.mk (surfaceWord g))}

abbrev surfaceCircleGroup : Type := PresentedGroup (surfaceCircleRelators g)

variable {g} {G : Type*} [Group G]

theorem mem_circleProductVariety_iff (ρ : Option (Fin g × Fin 2) → G) :
    ρ ∈ circleProductVariety g G ↔ ∀ r ∈ surfaceCircleRelators g, FreeGroup.lift ρ r = 1 := by
  have hw : FreeGroup.lift ρ (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) =
      FreeGroup.lift (ρ ∘ some) (FreeGroup.mk (surfaceWord g)) := by
    rw [← FreeGroup.lift_unique (f := ρ ∘ some) ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
          Function.comp_apply])]
    rfl
  have hc : ∀ x : Fin g × Fin 2,
      FreeGroup.lift ρ (FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
        (FreeGroup.of (some x))⁻¹) = 1 ↔ Commute (ρ none) (ρ (some x)) := by
    intro x
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    rfl
  constructor
  · rintro ⟨h1, h2⟩ r (⟨x, rfl⟩ | hr)
    · exact (hc x).mpr (h2 x)
    · rw [Set.mem_singleton_iff.mp hr, hw]
      have h1' : ConjClasses.mk (FreeGroup.lift (ρ ∘ some) (FreeGroup.mk (surfaceWord g))) =
          ConjClasses.mk 1 := h1
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h1'
      exact h1'
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · have h1 := h _ (Or.inr rfl)
      rw [hw] at h1
      change ConjClasses.mk _ = ConjClasses.mk 1
      rw [h1]
    · exact (hc x).mp (h _ (Or.inl ⟨x, rfl⟩))

variable (g G)

def homEquivCircleProductVariety : (surfaceCircleGroup g →* G) ≃ circleProductVariety g G where
  toFun φ := ⟨φ ∘ PresentedGroup.of, (mem_circleProductVariety_iff _).mpr fun r hr => by
    rw [← FreeGroup.lift_unique (f := φ ∘ PresentedGroup.of)
      (φ.comp (PresentedGroup.mk _)) (fun _ => rfl), MonoidHom.comp_apply,
      PresentedGroup.one_of_mem hr, map_one]⟩
  invFun ρ := PresentedGroup.toGroup ((mem_circleProductVariety_iff ρ.1).mp ρ.2)
  left_inv φ := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of _
  right_inv ρ := Subtype.ext (funext fun _ => PresentedGroup.toGroup.of _)

variable {g G}

theorem homEquivCircleProductVariety_apply (φ : surfaceCircleGroup g →* G)
    (o : Option (Fin g × Fin 2)) :
    (homEquivCircleProductVariety g G φ).1 o = φ (PresentedGroup.of o) :=
  rfl

theorem homEquivCircleProductVariety_conj (k : ConjAct G) (φ : surfaceCircleGroup g →* G) :
    homEquivCircleProductVariety g G ((MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp φ) =
      k • homEquivCircleProductVariety g G φ := by
  refine Subtype.ext (funext fun o => ?_)
  simp only [SubMulAction.val_smul, Pi.smul_apply, ConjAct.smul_def]
  rfl

theorem isIrreducible_iff_rep_irreducible {n : ℕ}
    (φ : surfaceCircleGroup g →* specialUnitaryGroup (Fin n) ℂ) :
    IsIrreducible (homEquivCircleProductVariety g _ φ).1 ↔
      Representation.IsIrreducible
        ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
          ((specialUnitaryGroup (Fin n) ℂ).subtype.comp φ)) := by
  set R : Representation ℂ (surfaceCircleGroup g) (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
      ((specialUnitaryGroup (Fin n) ℂ).subtype.comp φ) with hR
  have hof : ∀ o v, R (PresentedGroup.of o) v =
      ((homEquivCircleProductVariety g _ φ).1 o : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := by
    intro o v
    simp [hR, homEquivCircleProductVariety_apply]
  have hmem : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ o, ∀ v ∈ W, ((homEquivCircleProductVariety g _ φ).1 o : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈
        W) → ∀ w : FreeGroup (Option (Fin g × Fin 2)), ∀ v ∈ W,
          R (PresentedGroup.mk _ w) v ∈ W := by
    intro W hW w
    induction w using FreeGroup.induction_on with
    | C1 => intro v hv; simpa using hv
    | of x =>
      intro v hv
      have h := hW x v hv
      rw [← hof] at h
      exact h
    | inv_of x hx =>
      intro v hv
      have hinj : Function.Injective ((R (PresentedGroup.mk _ (FreeGroup.of x))).restrict hx) :=
        fun a b hab => by
          have h := congrArg (fun u : W => R (PresentedGroup.mk _ (FreeGroup.of x))⁻¹ u) hab
          simp only [LinearMap.coe_restrict_apply] at h
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
            map_one] at h
          exact Subtype.ext h
      obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨v, hv⟩
      have hu' : R (PresentedGroup.mk _ (FreeGroup.of x)) u = v := congrArg Subtype.val hu
      rw [map_inv, ← hu', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      exact u.2
    | mul a b ha hb =>
      intro v hv
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact ha _ (hb v hv)
  constructor
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun he => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }
    · exact bot_ne_top (congrArg Subrepresentation.toSubmodule he)
    · rcases h σ.toSubmodule fun x v hv => by
          rw [← hof]; exact σ.apply_mem_toSubmodule _ hv with h' | h'
      · exact Or.inl (Subrepresentation.toSubmodule_injective h')
      · exact Or.inr (Subrepresentation.toSubmodule_injective h')
  · intro h
    refine ⟨Nat.pos_of_ne_zero fun hn => ?_, fun W hW => ?_⟩
    · subst hn
      obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
      exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · have hall : ∀ p : surfaceCircleGroup g, ∀ v ∈ W, R p v ∈ W := fun p => by
        obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ p
        exact hmem W hW w
      rcases h.eq_bot_or_eq_top ⟨W, fun p v hv => hall p v hv⟩ with h' | h'
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h')
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h')

end FlatConnection
