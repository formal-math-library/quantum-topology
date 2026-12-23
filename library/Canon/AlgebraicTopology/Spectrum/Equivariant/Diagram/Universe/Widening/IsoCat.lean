import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe

open CategoryTheory CoordinateFree GInnerProductSpace Module

noncomputable section

namespace IsoCatWidening

/-- The sign line of `ℤ`: `ℝ`, the generator acting by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev zsign : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := zpowersHom _ (LinearIsometryEquiv.neg ℝ),
    continuous_act := fun _ => continuous_of_discreteTopology }

/-- The trivial line of `ℤ`: `ℝ` with the trivial action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev trivZ : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := 1, continuous_act := fun _ => continuous_const }

/-- The collection `{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev 𝒱Z : Set (GInnerProductSpace.{0, 0} (Multiplicative ℤ)) := {zsign, trivZ}

/-- `ℝ^σ` in `I_G^{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev iS : GIsoCat 𝒱Z := ⟨zsign, Set.mem_insert _ _⟩

/-- `ℝ` in `I_G^{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev iT : GIsoCat 𝒱Z := ⟨trivZ, Set.mem_insert_of_mem _ rfl⟩

/-- The arrow `id : ℝ → ℝ^σ` of `I_G^{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
abbrev idArrow : iT ⟶ iS := show ℝ ≃ₗᵢ[ℝ] ℝ from LinearIsometryEquiv.refl ℝ ℝ

/-- The source's standing assumption fails: the discrete group `ℤ` is not compact (a compact
discrete space is finite).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The generator of `ℤ` acts on the sign line by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem zsign_act_ofAdd_one (x : zsign) : zsign.act (Multiplicative.ofAdd 1) x = -x := by
  change (LinearIsometryEquiv.neg ℝ ^ (1 : ℤ)) x = -x
  rw [zpow_one]
  rfl

/-- The source's other assumption fails: `{ℝ^σ, ℝ}` has no zero-dimensional member, so it is the
carrier of no cofinal subcollection of any `ℤ`-universe `U : Type`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem carrier_ne_𝒱Z {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse (Multiplicative ℤ) U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0}) :
    𝒲.carrier ≠ 𝒱Z := by
  intro h
  obtain ⟨Z, hZ, h0⟩ := 𝒲.exists_zero
  rw [h] at hZ
  rcases hZ with rfl | rfl <;>
  · change finrank ℝ ℝ = 0 at h0
    exact one_ne_zero ((Module.finrank_self ℝ).symm.trans h0)

/-- `{ℝ^σ, ℝ}` is the `V(U)` of no `ℤ`-universe `U : Type` (`V(U)` is cofinal in itself).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem reps_ne_𝒱Z {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse (Multiplicative ℤ) U) : 𝒰.reps ≠ 𝒱Z :=
  carrier_ne_𝒱Z 𝒰 𝒰.repsCofinal

/-- The declaration at the named instance: in `I_G^{ℝ^σ, ℝ}` the generator of `ℤ` sends the arrow
`id : ℝ → ℝ^σ` to `-id` under conjugation, so it moves that arrow.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem smul_idArrow :
    (show ℝ ≃ₗᵢ[ℝ] ℝ from Multiplicative.ofAdd (1 : ℤ) • idArrow) 1 = -1 ∧
      Multiplicative.ofAdd (1 : ℤ) • idArrow ≠ idArrow := by
  have h1 : (show ℝ ≃ₗᵢ[ℝ] ℝ from Multiplicative.ofAdd (1 : ℤ) • idArrow) 1 = -1 :=
    zsign_act_ofAdd_one 1
  refine ⟨h1, fun h => ?_⟩
  rw [h] at h1
  change (1 : ℝ) = -1 at h1
  norm_num at h1

/-- The facts together: `I_G^𝒱` over the non-compact group `ℤ`, for a `𝒱` that is no
`V(U)`, with an arrow moved by the action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1 (Chapter II, §2).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem widening_witness : ¬ CompactSpace (Multiplicative ℤ) ∧
    (∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (𝒰 : GUniverse (Multiplicative ℤ) U), 𝒰.reps ≠ 𝒱Z) ∧
    Multiplicative.ofAdd (1 : ℤ) • idArrow ≠ idArrow :=
  ⟨not_compactSpace_int, fun 𝒰 => reps_ne_𝒱Z 𝒰, smul_idArrow.2⟩

end IsoCatWidening
