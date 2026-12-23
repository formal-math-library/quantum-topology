import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe

open CategoryTheory CoordinateFree GInnerProductSpace Module

noncomputable section

namespace ThomCatWidening

/-- The sign line of `ℤ`: `ℝ`, the generator acting by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev zsign : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := zpowersHom _ (LinearIsometryEquiv.neg ℝ),
    continuous_act := fun _ => continuous_of_discreteTopology }

/-- The trivial line of `ℤ`: `ℝ` with the trivial action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev trivZ : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := 1, continuous_act := fun _ => continuous_const }

/-- The collection `{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev 𝒱Z : Set (GInnerProductSpace.{0, 0} (Multiplicative ℤ)) := {zsign, trivZ}

/-- `ℝ^σ` in `J_G^{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev jS : GThomCat 𝒱Z := ⟨zsign, Set.mem_insert _ _⟩

/-- `ℝ` in `J_G^{ℝ^σ, ℝ}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev jT : GThomCat 𝒱Z := ⟨trivZ, Set.mem_insert_of_mem _ rfl⟩

/-- The point `(id, 0)` of `J(ℝ, ℝ^σ)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
abbrev thomId : jT ⟶ jS :=
  OnePoint.some ⟨(ContinuousLinearMap.id ℝ ℝ, 0), fun _ => rfl, fun _ => inner_zero_right _⟩

/-- The source's standing assumption fails: the discrete group `ℤ` is not compact (a compact
discrete space is finite).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The generator of `ℤ` acts on the sign line by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem zsign_act_ofAdd_one (x : zsign) : zsign.act (Multiplicative.ofAdd 1) x = -x := by
  change (LinearIsometryEquiv.neg ℝ ^ (1 : ℤ)) x = -x
  rw [zpow_one]
  rfl

/-- The source's other assumption fails: `{ℝ^σ, ℝ}` is the `V(U)` of no `ℤ`-universe `U` in `Type`:
`V(U)`
is cofinal in itself, so it has a zero-dimensional member, and `{ℝ^σ, ℝ}` has none.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem reps_ne_𝒱Z {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse (Multiplicative ℤ) U) : 𝒰.reps ≠ 𝒱Z := by
  intro h
  obtain ⟨Z, hZ, h0⟩ := 𝒰.repsCofinal.exists_zero
  change Z ∈ 𝒰.reps at hZ
  rw [h] at hZ
  rcases hZ with rfl | rfl <;>
  · change finrank ℝ ℝ = 0 at h0
    exact one_ne_zero ((Module.finrank_self ℝ).symm.trans h0)

/-- The declaration at the named instance: in `J_G^{ℝ^σ, ℝ}` the generator of `ℤ` sends the point
`(id, 0)` of `J(ℝ, ℝ^σ)` to `(-id, 0)`, so it moves that point.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem smul_thomId_ne : Multiplicative.ofAdd (1 : ℤ) • thomId ≠ thomId := by
  intro h
  have h1 := congrArg (fun p : OrthogonalComplementBundle ℝ ℝ => p.1.1 1) (OnePoint.coe_injective h)
  change zsign.act (Multiplicative.ofAdd 1) (1 : ℝ) = 1 at h1
  rw [zsign_act_ofAdd_one] at h1
  norm_num at h1

/-- The facts together: `J_G^𝒱` over the non-compact group `ℤ`, for a `𝒱` that is the
`V(U)` of no `ℤ`-universe `U` in `Type`, with a point of an arrow space moved by the action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.1 (Chapter II, §4).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem widening_witness : ¬ CompactSpace (Multiplicative ℤ) ∧
    (∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (𝒰 : GUniverse (Multiplicative ℤ) U), 𝒰.reps ≠ 𝒱Z) ∧
    Multiplicative.ofAdd (1 : ℤ) • thomId ≠ thomId :=
  ⟨not_compactSpace_int, fun 𝒰 => reps_ne_𝒱Z 𝒰, smul_thomId_ne⟩

end ThomCatWidening
