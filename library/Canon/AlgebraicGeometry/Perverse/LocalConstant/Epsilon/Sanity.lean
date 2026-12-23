import Canon.AlgebraicGeometry.Perverse.LocalConstant.Epsilon
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation

universe u

open Module IsLocalRing LocalGaloisGroup

noncomputable section

namespace LocalConstantEpsilonSanity

open ComplementaryLemmas.LocalTrait

/-- The trivial `G`-module `W`. -/
abbrev trivRep (E : Type u) [Field E] (G : Type*) [Group G] (W : Type u) [AddCommGroup W]
    [Module E W] [Module.Finite E W] : FDRep E G :=
  FDRep.of (Representation.trivial E G W)

theorem det_trivRep (E : Type u) [Field E] {G : Type*} [Group G] (W : Type u) [AddCommGroup W]
    [Module E W] [Module.Finite E W] (g : G) : LinearMap.det ((trivRep E G W).ρ g) = 1 :=
  map_one (LinearMap.det : Module.End E W →* E)

section Reciprocity

variable {R K Ks : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field Ks] [Algebra K Ks] [Algebra R Ks]
  [IsScalarTower R K Ks] [IsSepClosure K Ks] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] {E : Type u} [Field E]
  (i : IsDiscreteValuationRing.LocalReciprocityMap R K Ks)

/-- `det(V)(x) = det(V.ρ σ)` for any `σ` lifting `i_K(x)`. -/
theorem detCharacter_apply (V : FDRep E (Field.absoluteGaloisGroupOf K Ks)) (hV) (x : Kˣ)
    (σ : Field.absoluteGaloisGroupOf K Ks)
    (hσ : (QuotientGroup.mk σ : TopologicalAbelianization _) = i.toMonoidHom x) :
    (i.detCharacter V hV x : E) = LinearMap.det (V.ρ σ) := by
  rw [IsDiscreteValuationRing.LocalReciprocityMap.detCharacter, MonoidHom.comp_apply, ← hσ,
    QuotientGroup.lift_mk, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply]

theorem detCharacter_trivRep (W : Type u) [AddCommGroup W] [Module E W] [Module.Finite E W]
    (hV) (x : Kˣ) : i.detCharacter (trivRep E _ W) hV x = 1 := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (i.toMonoidHom x)
  exact Units.ext ((detCharacter_apply i _ hV x σ hσ).trans (det_trivRep E W σ))

/-- `δ(V) = (-1)^{dim V} det(V.ρ σ)` for `σ ∈ G_K` lifting `i_K(π)`: `det(V)` is evaluated at
`π`, not `π⁻¹`, through the reciprocity map. -/
theorem localDeterminant_eq_of_lift (V : FDRep E (Field.absoluteGaloisGroupOf K Ks)) (hV)
    (π : R) (hπ : Irreducible π) (σ : Field.absoluteGaloisGroupOf K Ks)
    (hσ : (QuotientGroup.mk σ : TopologicalAbelianization _) = i.toMonoidHom (Units.mk0
      (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero))) :
    (i.localDeterminant V hV π hπ : E) = (-1) ^ finrank E V * LinearMap.det (V.ρ σ) := by
  rw [IsDiscreteValuationRing.LocalReciprocityMap.localDeterminant, Units.val_mul,
    detCharacter_apply i V hV _ σ hσ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- `δ` of the trivial line `E` is `-1`. -/
theorem localDeterminant_trivRep (hV) (π : R) (hπ : Irreducible π) :
    i.localDeterminant (trivRep E _ E) hV π hπ = -1 := by
  rw [IsDiscreteValuationRing.LocalReciprocityMap.localDeterminant, detCharacter_trivRep,
    mul_one, show finrank E (trivRep E (Field.absoluteGaloisGroupOf K Ks) E) = 1 from
      Module.finrank_self E, pow_one]

/-- `δ` of the zero module is `1`. -/
theorem localDeterminant_zero (hV) (π : R) (hπ : Irreducible π) :
    i.localDeterminant (trivRep E _ (Fin 0 → E)) hV π hπ = 1 := by
  rw [IsDiscreteValuationRing.LocalReciprocityMap.localDeterminant, detCharacter_trivRep,
    mul_one, show finrank E (trivRep E (Field.absoluteGaloisGroupOf K Ks) (Fin 0 → E)) = 0 from
      finrank_fin_fun E, pow_zero]

/-- `σ(V) ∈ {±1}`: `σ(V)² = 1`. -/
theorem localSign_sq (V : FDRep E (Field.absoluteGaloisGroupOf K Ks)) (hV) :
    i.localSign V hV ^ 2 = 1 := by
  rw [IsDiscreteValuationRing.LocalReciprocityMap.localSign, ← map_pow, neg_one_sq, map_one]

/-- `σ` of the trivial line `E` is `1` (no `(-1)^{dim V}` sign). -/
theorem localSign_trivRep (hV) : i.localSign (trivRep E _ E) hV = 1 :=
  detCharacter_trivRep i E hV (-1)

/-- Changing `π` to `-π` multiplies `δ(V)` by `σ(V)`. -/
theorem localDeterminant_neg (V : FDRep E (Field.absoluteGaloisGroupOf K Ks)) (hV) (π : R)
    (hπ : Irreducible π) :
    i.localDeterminant V hV (-π) (Associated.irreducible ⟨-1, by simp⟩ hπ) =
      i.localDeterminant V hV π hπ * i.localSign V hV := by
  simp only [IsDiscreteValuationRing.LocalReciprocityMap.localDeterminant,
    IsDiscreteValuationRing.LocalReciprocityMap.localSign, mul_assoc, ← map_mul]
  congr 3
  ext
  simp only [Units.val_mk0, map_neg, Units.val_neg, mul_neg_one]

end Reciprocity

section Epsilon

variable {𝒢 : LocalGaloisGroup.{u}} {E : Type u} [Field E] [TopologicalSpace E] {R Kt : Type u}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [Finite (IsLocalRing.ResidueField R)] [CharP R 𝒢.p] [Field Kt] [Algebra R Kt]
  [IsFractionRing R Kt]

theorem trivRep_isSmooth (𝒢 : LocalGaloisGroup.{u}) (E : Type u) [Field E] :
    𝒢.IsSmoothOnWildInertia (MonoidHom.id _) (trivRep E 𝒢.G E).ρ :=
  ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩

/-- With `ε(T, K, dπ) = (-1)^{r(K⁰_η̄) - r(K⁰_t̄)}`, the local constant of a sheaf `K⁰` with trivial
action, `ε₀` of the trivial line is `-1`: `ε₀(V)` sees the stalk `(j_! V)_t = 0` (for `j_* V`, with
the stalk `V^I` of rank `1`, it would be `1`). -/
theorem localConstantZeroOfUniformizer_stalk (hE : (𝒢.p : E) ≠ 0) (π : R) (hπ : Irreducible π)
    (hω : KaehlerDifferential.D ℤ Kt (algebraMap R Kt π) ≠ 0) :
    localConstantZeroOfUniformizer (fun τ : 𝒢.Triplet R Kt E =>
        (-1) ^ ((τ.complex.X 0).rank + (τ.complex.X 0).rankAt))
      (trivRep E 𝒢.G E) hE (trivRep_isSmooth 𝒢 E) (isContinuousLinear_trivial E 𝒢.G E)
      π hπ hω = -1 := by
  have h : (TraitSheaf.jShriek (trivRep E 𝒢.G E) hE (trivRep_isSmooth 𝒢 E)
    (isContinuousLinear_trivial E 𝒢.G E)).rankAt = 0 := finrank_fin_fun E
  have h' : (TraitSheaf.jShriek (trivRep E 𝒢.G E) hE (trivRep_isSmooth 𝒢 E)
    (isContinuousLinear_trivial E 𝒢.G E)).rank = 1 := Module.finrank_self E
  simp only [localConstantZeroOfUniformizer, localConstantZero, TraitComplex.single, ↓reduceIte,
    h, h', add_zero, pow_one]

open Classical in
/-- With `ε(T, K, ω) = -1` exactly when `ω = dπ`, `ε₀(V) = -1`: `ε₀(V)` is taken at `ω = dπ`. -/
theorem localConstantZeroOfUniformizer_form (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0) (hV)
    (hc) (π : R) (hπ : Irreducible π) (hω : KaehlerDifferential.D ℤ Kt (algebraMap R Kt π) ≠ 0) :
    localConstantZeroOfUniformizer (fun τ : 𝒢.Triplet R Kt E =>
      if τ.form = KaehlerDifferential.D ℤ Kt (algebraMap R Kt π) then -1 else 1)
      V hE hV hc π hπ hω = -1 :=
  if_pos rfl

end Epsilon

end LocalConstantEpsilonSanity
