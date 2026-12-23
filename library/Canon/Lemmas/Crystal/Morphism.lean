import Canon.Crystal.Abstract

/-!
# Isomorphisms of crystals are invertible morphisms

A morphism of crystals in Kashiwara's sense is a map `ψ` of the sets with `0` that keeps `0`, keeps
`wt`, `ε_i` and `φ_i` where it is not `0`, and commutes with `ẽ_i` and `f̃_i` where both sides are
not `0`.  A bijection is an isomorphism of crystals exactly when it and its inverse are morphisms.

## Main definitions

* `AbstractCrystal.IsMorphism`: morphisms of crystals.

## Main results

* `AbstractCrystal.isIso_iff_isMorphism`
-/

namespace AbstractCrystal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B₁ B₂ : Type*}

/-- The map `ψ` from `B₁ ∪ {0}` to `B₂ ∪ {0}` is a **morphism of crystals**: it sends `0` to `0`,
commutes with `wt`, `ε_i` and `φ_i` at the `b` with `ψ b ≠ 0`, and with `ẽ_i` and `f̃_i` at the `b`
for which `ψ b` and `ψ (ẽ_i b)`, or `ψ b` and `ψ (f̃_i b)`, are not `0`.

See more: lauda-vazirani-crystals p.23 -/
structure IsMorphism (C₁ : AbstractCrystal α h B₁) (C₂ : AbstractCrystal α h B₂)
    (ψ : Option B₁ → Option B₂) : Prop where
  /-- Zero goes to zero. -/
  map_none : ψ none = none
  /-- Weights are kept. -/
  wt : ∀ b b', ψ (some b) = some b' → C₂.wt b' = C₁.wt b
  /-- The numbers `ε_i` are kept. -/
  ε : ∀ i b b', ψ (some b) = some b' → C₂.ε i b' = C₁.ε i b
  /-- The numbers `φ_i` are kept. -/
  φ : ∀ i b b', ψ (some b) = some b' → C₂.φ i b' = C₁.φ i b
  /-- The map commutes with `ẽ_i`. -/
  e : ∀ i b b' c, ψ (some b) = some b' → ψ (C₁.e i b) = some c → C₂.e i b' = some c
  /-- The map commutes with `f̃_i`. -/
  f : ∀ i b b' c, ψ (some b) = some b' → ψ (C₁.f i b) = some c → C₂.f i b' = some c

/-- **An isomorphism of crystals is a bijection that is a morphism in both directions.** -/
theorem isIso_iff_isMorphism {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂}
    {ψ : B₁ ≃ B₂} : C₁.IsIso C₂ ψ ↔
      C₁.IsMorphism C₂ (Option.map ψ) ∧ C₂.IsMorphism C₁ (Option.map ψ.symm) := by
  constructor
  · rintro ⟨hwt, hε, hφ, he, hf⟩
    have key : ∀ {b b'}, Option.map ψ.symm (some b) = some b' → b = ψ b' := fun {b b'} h => by
      rw [← Option.some_inj.1 h, ψ.apply_symm_apply]
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro b _ ⟨⟩; exact hwt b
    · rintro i b _ ⟨⟩; exact hε i b
    · rintro i b _ ⟨⟩; exact hφ i b
    · rintro i b _ c ⟨⟩ h; rw [he, h]
    · rintro i b _ c ⟨⟩ h; rw [hf, h]
    · intro b b' h; rw [key h, hwt]
    · intro i b b' h; rw [key h, hε]
    · intro i b b' h; rw [key h, hφ]
    · intro i b b' c h h'
      rwa [key h, he, Option.map_map, ψ.symm_comp_self, Option.map_id] at h'
    · intro i b b' c h h'
      rwa [key h, hf, Option.map_map, ψ.symm_comp_self, Option.map_id] at h'
  · rintro ⟨h, h'⟩
    have inv : ∀ b, Option.map ψ.symm (some (ψ b)) = some b := fun b => by simp
    refine ⟨fun b => h.wt b _ rfl, fun i b => h.ε i b _ rfl, fun i b => h.φ i b _ rfl,
      fun i b => ?_, fun i b => ?_⟩
    · refine Option.ext fun c => ⟨fun hc => ?_, fun hc => h.e i b _ c rfl hc⟩
      rw [h'.e i (ψ b) b (ψ.symm c) (inv b) (by rw [hc]; rfl)]
      simp
    · refine Option.ext fun c => ⟨fun hc => ?_, fun hc => h.f i b _ c rfl hc⟩
      rw [h'.f i (ψ b) b (ψ.symm c) (inv b) (by rw [hc]; rfl)]
      simp

end AbstractCrystal
