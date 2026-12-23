import Canon.AlgebraicTopology.Chromatic.LubinTate

noncomputable section

open CategoryTheory FormalGroup

namespace HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate

/-- `𝔾ₘ` is preserved by every base change. -/
theorem gm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ :=
  FormalGroup.ext (by
    rw [FormalGroup.map_toPowerSeries, 𝔾ₘ_toPowerSeries, 𝔾ₘ_toPowerSeries, map_add, map_add,
      map_mul, MvPowerSeries.map_X, MvPowerSeries.map_X])

/-- Two formal group laws with the same underlying law are equal. -/
theorem fgl_ext {R : Type*} [CommRing R] {F G : FGL R} (h : F.toFormalGroup = G.toFormalGroup) :
    F = G := by
  cases F; cases G; subst h; rfl

/-- `[m]_{𝔾ₘ}(x) = (1 + x)^m - 1`. -/
theorem nSeries_gm {R : Type*} [CommRing R] (m : ℕ) :
    (𝔾ₘ : FormalGroup R).nSeries m = (1 + PowerSeries.X) ^ m - 1 := by
  induction m with
  | zero => simp [nSeries]
  | succ m ih =>
    have h0 : PowerSeries.constantCoeff ((𝔾ₘ : FormalGroup R).nSeries m) = 0 := by
      rw [ih, map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, _root_.add_zero,
        one_pow, sub_self]
    have ha : MvPowerSeries.HasSubst ![(𝔾ₘ : FormalGroup R).nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact h0
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst ![(𝔾ₘ : FormalGroup R).nSeries m, PowerSeries.X]
      (𝔾ₘ : FormalGroup R).toPowerSeries = _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha,
      MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih]
    ring

/-- `𝔾̂ₘ` over `𝔽₂` has height `1`: `[2](x) = x²`. -/
theorem gm_hasHeight_one_zmod_two : (𝔾ₘ : FormalGroup (ZMod 2)).HasHeight 2 1 := by
  have h : (𝔾ₘ : FormalGroup (ZMod 2)).nSeries 2 = PowerSeries.X ^ 2 := by
    rw [nSeries_gm]
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    linear_combination (PowerSeries.X : PowerSeries (ZMod 2)) * h2
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [h, PowerSeries.coeff_X_pow, if_neg (by omega)]
  · rw [h, pow_one, PowerSeries.coeff_X_pow_self]
    exact isUnit_one

/-- The object `(𝔽₂, 𝔾̂ₘ)` of Hopkins–Lurie's `FG`: the multiplicative formal group law
`x + y + xy` over `𝔽₂`, of height `1`; its Lubin–Tate spectrum is `KU₂^∧`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
def gmTwo : FGPair.{0} := ⟨ZMod 2, ⟨𝔾ₘ⟩⟩

/-- The object `(ℤ, 𝔾̂ₘ)` of `FG`: the multiplicative formal group law over `ℤ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
def gmInt : FGPair.{0} := ⟨ℤ, ⟨𝔾ₘ⟩⟩

/-- `(𝔽₂, 𝔾̂ₘ)` lies in `FG^pf`: `𝔽₂` is a perfect field of characteristic `2` and `𝔾̂ₘ` has
height `1`.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
theorem gmTwo_perfectFiniteHeight : FGPair.perfectFiniteHeight gmTwo :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨Field.toIsField (ZMod 2), 2, inferInstance, inferInstanceAs (CharP (ZMod 2) 2),
    inferInstanceAs (PerfectRing (ZMod 2) 2), 1, gm_hasHeight_one_zmod_two⟩

/-- The reduction morphism `(ℤ, 𝔾̂ₘ) → (𝔽₂, 𝔾̂ₘ)` of Hopkins–Lurie's `FG`: the ring map
`ℤ → 𝔽₂` and the identification `(ℤ → 𝔽₂)^*𝔾̂ₘ = 𝔾̂ₘ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.7.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
def reduction : FGPair.Hom gmInt gmTwo where
  ringHom := Int.castRingHom (ZMod 2)
  iso := eqToHom (fgl_ext (gm_map _))

/-- The reduction morphism is not an isomorphism of `FG`: its ring map `ℤ → 𝔽₂` is not
injective. -/
theorem reduction_ringHom_not_injective : ¬ Function.Injective reduction.ringHom := by
  intro h
  have h2 : reduction.ringHom 2 = reduction.ringHom 0 := by
    rw [map_zero]; rfl
  exact two_ne_zero (α := ℤ) (h h2)

/-- The zero multiplicative cohomology theory, `Aⁿ(X, Y) = 0`: the only kind of
`MultiplicativeCohomologyTheory` the library can build (no nonzero theory such as `H*(-; ℤ)` or
`KU`). -/
def zeroMCT : MultiplicativeCohomologyTheory.{0} where
  A _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{1})
  δ _ := { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  excision _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  additive _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul _ _ _ _ _ := 0
  one _ := 0
  one_mul _ _ _ _ := rfl
  mul_one _ _ _ _ := rfl
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  mul_comm _ _ _ _ _ _ _ _ := rfl
  map_mul := by intros; rfl
  map_one _ := rfl

/-- The zero theory cannot be the `E` of a Lubin–Tate spectrum: `π₀` of it is the zero ring, which
is not local. Every multiplicative cohomology theory in the library is of this kind. -/
theorem not_isLocalRing_zeroMCT : ¬ IsLocalRing (zeroMCT.coeff 0) := fun h ↦
  haveI : Subsingleton (zeroMCT.coeff 0) := inferInstanceAs (Subsingleton PUnit)
  not_nontrivial _ h.toNontrivial

end HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate
