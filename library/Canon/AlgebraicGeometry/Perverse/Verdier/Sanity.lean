import Canon.AlgebraicGeometry.Perverse.Verdier

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace CategoryTheory.Triangulated

namespace FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] [HasTerminal C] {D : C → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] [∀ X, MonoidalCategory (D X)] [∀ X, MonoidalClosed (D X)]
  (F : FourFunctorFormalism C D)

/-- `RHom(ℚ_Y, L) ≅ Rγ_* L`: derived Hom out of the constant sheaf is derived global sections
`RΓ(Y, L)`, not compactly supported ones.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_derivedHom_unit_iso (X : C) (L : D X) :
    Nonempty (((F.derivedHom X).obj (op (𝟙_ (D X)))).obj L ≅
      (F.pushforward (terminal.from X)).obj L) :=
  ⟨(F.pushforward (terminal.from X)).mapIso (unitNatIso.app L).symm⟩

/-- `H^0 RHom(K, L) = Hom(K, L)`: if `γ^*ℚ_pt ≅ ℚ_Y`, maps `ℚ_pt ⟶ RHom(K, L)` in `D_pt` are
the maps `K ⟶ L` in `D_Y`.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_unit_hom_derivedHom_equiv (X : C)
    (e : (F.pullback (terminal.from X)).obj (𝟙_ (D (⊤_ C))) ≅ 𝟙_ (D X)) (K L : D X) :
    Nonempty ((𝟙_ (D (⊤_ C)) ⟶ ((F.derivedHom X).obj (op K)).obj L) ≃ (K ⟶ L)) :=
  ⟨((F.adjPullback (terminal.from X)).homEquiv _ _).symm.trans (e.homFromEquiv.trans
    (((ihom.adjunction K).homEquiv _ _).symm.trans (ρ_ K).homFromEquiv))⟩

/-- `Ext^0(K, L) = Hom(K, L)`, if `γ^*ℚ_pt ≅ ℚ_Y`.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_extFunctor_zero_equiv (X : C)
    (e : (F.pullback (terminal.from X)).obj (𝟙_ (D (⊤_ C))) ≅ 𝟙_ (D X)) (K L : D X) :
    Nonempty (((F.extFunctor X 0).obj (op K)).obj L ≃ (K ⟶ L)) :=
  ⟨((shiftFunctorZero (D (⊤_ C)) ℤ).app _).homToEquiv.trans
    (F.nonempty_unit_hom_derivedHom_equiv X e K L).some⟩

/-- `Ext^i(ℚ_Y, L) = H^i(Y, L)`: maps `ℚ_pt ⟶ (Rγ_* L)[i]`, in cohomological degree `i`.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_extFunctor_unit_equiv (X : C) (i : ℤ) (L : D X) :
    Nonempty (((F.extFunctor X i).obj (op (𝟙_ (D X)))).obj L ≃
      (𝟙_ (D (⊤_ C)) ⟶ ((F.pushforward (terminal.from X)).obj L)⟦i⟧)) :=
  ⟨((shiftFunctor (D (⊤_ C)) i).mapIso
    ((F.pushforward (terminal.from X)).mapIso (unitNatIso.app L).symm)).homToEquiv⟩

omit [∀ X, MonoidalClosed (D X)] in
/-- The dualizing complex of the point is the constant sheaf: `ω_pt ≅ ℚ_pt`.
Catalogue: rt-con-dualizing-complex. -/
theorem nonempty_dualizingComplex_terminal_iso :
    Nonempty (F.dualizingComplex (⊤_ C) ≅ 𝟙_ (D (⊤_ C))) := by
  have h : terminal.from (⊤_ C) = 𝟙 _ := terminal.hom_ext _ _
  unfold dualizingComplex
  rw [h]
  exact ⟨(F.pullbackShriekId _).app _⟩

omit [∀ X, MonoidalClosed (D X)] in
/-- `ω_X ≅ f^! ω_Y` for every `f : X → Y`.
Catalogue: rt-con-dualizing-complex. -/
theorem nonempty_dualizingComplex_iso_pullbackShriek {X Y : C} (f : X ⟶ Y) :
    Nonempty (F.dualizingComplex X ≅ (F.pullbackShriek f).obj (F.dualizingComplex Y)) := by
  have h : terminal.from X = f ≫ terminal.from Y := terminal.hom_ext _ _
  unfold dualizingComplex
  rw [h]
  exact ⟨(F.pullbackShriekComp f (terminal.from Y)).app _⟩

omit [∀ X, MonoidalClosed (D X)] in
/-- `ω_Y ≅ ℚ_Y[2n]` for a nonsingular `n`-fold `Y`, i.e. once Poincaré duality
`γ^! ≅ γ^*[2n]` holds and `γ^*ℚ_pt ≅ ℚ_Y`.
Catalogue: rt-con-dualizing-complex. -/
theorem nonempty_dualizingComplex_iso_shift_unit (X : C) (n : ℤ)
    (P : F.pullbackShriek (terminal.from X) ≅
      F.pullback (terminal.from X) ⋙ shiftFunctor (D X) (2 * n))
    (e : (F.pullback (terminal.from X)).obj (𝟙_ (D (⊤_ C))) ≅ 𝟙_ (D X)) :
    Nonempty (F.dualizingComplex X ≅ (𝟙_ (D X))⟦2 * n⟧) :=
  ⟨P.app _ ≪≫ (shiftFunctor (D X) (2 * n)).mapIso e⟩

/-- `ω_Y = ℚ_Y^∨`: the Verdier dual of the constant sheaf is the dualizing complex.
Catalogue: rt-con-verdier-duality-functor. -/
theorem nonempty_verdierDual_unit_iso (X : C) :
    Nonempty ((F.verdierDual X).obj (op (𝟙_ (D X))) ≅ F.dualizingComplex X) :=
  ⟨(unitNatIso.app _).symm⟩

/-- `Hom(M, D K) ≃ Hom(γ_!(K ⊗ M), ℚ_pt)`: `D` represents the dual of the compactly supported
pairing, the defining property of the Betti `SheafDualityData.VerdierDuality`.
Catalogue: rt-con-verdier-duality-functor. -/
theorem nonempty_hom_verdierDual_equiv (X : C) (K M : D X) :
    Nonempty ((M ⟶ (F.verdierDual X).obj (op K)) ≃
      ((F.pushforwardProper (terminal.from X)).obj (K ⊗ M) ⟶ 𝟙_ (D (⊤_ C)))) :=
  ⟨((ihom.adjunction K).homEquiv _ _).symm.trans
    ((F.adjShriek (terminal.from X)).homEquiv _ _).symm⟩

/-- On the point, Verdier duality is linear duality: `D K ≅ ℛHom(K, ℚ_pt)`.
Catalogue: rt-con-verdier-duality-functor. -/
theorem nonempty_verdierDual_terminal_iso (K : D (⊤_ C)) :
    Nonempty ((F.verdierDual (⊤_ C)).obj (op K) ≅ (ihom K).obj (𝟙_ (D (⊤_ C)))) :=
  ⟨(ihom K).mapIso (F.nonempty_dualizingComplex_terminal_iso).some⟩

end FourFunctorFormalism

namespace TStructure

variable {E : Type u₂} [Category.{v₂} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [IsTriangulated E]
  [MonoidalCategory E] [MonoidalClosed E] (t : TStructure E)

/-- `ℰxt^i(ℚ_Y, L) = H^i(L)`.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_internalExt_unit_iso (i : ℤ) (L : E) :
    Nonempty (((t.internalExt i).obj (Opposite.op (𝟙_ E))).obj L ≅ (t.homology i).obj L) :=
  ⟨(t.homology i).mapIso (unitNatIso.app L).symm⟩

/-- `ℰxt^0(ℚ_Y, L) ≅ L` for `L` in the heart (a sheaf, for the standard t-structure).
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_internalExt_zero_unit_iso_of_heart (L : E) (hL : t.heart L) :
    Nonempty ((((t.internalExt 0).obj (Opposite.op (𝟙_ E))).obj L).obj ≅ L) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hL
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctor E (0 : ℤ)).mapIso (unitNatIso.app L).symm ≪≫
      (shiftFunctorZero E ℤ).app L) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app L)) ≪≫ (asIso ((t.truncGEπ 0).app L)).symm⟩

/-- Cohomological grading: `ℰxt^1(ℚ_Y, L[-1]) ≅ L` for `L` in the heart.
Catalogue: rt-con-derived-hom-functor. -/
theorem nonempty_internalExt_one_unit_shift_iso_of_heart (L : E) (hL : t.heart L) :
    Nonempty ((((t.internalExt 1).obj (Opposite.op (𝟙_ E))).obj (L⟦(-1 : ℤ)⟧)).obj ≅ L) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hL
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctor E (1 : ℤ)).mapIso
      (unitNatIso.app (L⟦(-1 : ℤ)⟧)).symm ≪≫
        (shiftFunctorCompIsoId E (-1 : ℤ) 1 (by omega)).app L) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app L)) ≪≫ (asIso ((t.truncGEπ 0).app L)).symm⟩

end TStructure

end CategoryTheory.Triangulated
