import Canon.AlgebraicTopology.Spectrum.SModule.PowerTorsion
import Canon.AlgebraicTopology.Spectrum.SModule.Localization.Sanity

universe v u
open CategoryTheory Limits MonoidalCategory
open CategoryTheory.Pretriangulated.Sanity

namespace CategoryTheory.Pretriangulated.PowerTorsion

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCoproductsOfShape ℕ C] in
private theorem isZero_tensor_left {A : C} (hA : IsZero A) (B : C) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hA.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.zero_whiskerRight]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCoproductsOfShape ℕ C] in
private theorem isZero_tensor_right (A : C) {B : C} (hB : IsZero B) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hB.eq_of_src (𝟙 B) 0,
    MonoidalPreadditive.whiskerLeft_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem telescope_isZero_of_eq_zero (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1))
    (hf : ∀ i, f i = 0) : IsZero (telescope X f) := by
  have hs : telescopeShift X f = 0 := Sigma.hom_ext _ _ fun i => by
    simp only [telescopeShift, Sigma.ι_desc, hf, Limits.zero_comp, Limits.comp_zero]
  have : IsIso (𝟙 (∐ X) - telescopeShift X f) := by rw [hs, sub_zero]; infer_instance
  exact Triangle.isZero₃_of_isIso₁ _ (cofiber_distinguished _) this

omit [HasZeroObject C] [Pretriangulated C] [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C] in
private theorem localizationSeq_const_zero (d : ℤ) (i : ℕ) :
    (localizationSeq (fun _ => (⟨d, 0⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i).2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show homotopyMul _ _ = 0
    rw [homotopyMul, ih, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl

/-- `M[1/0] = 0`: the telescope along multiplication by zero vanishes. -/
private theorem homotopyLocalization_const_zero_isZero (d : ℤ) (M : C) :
    IsZero (homotopyLocalization (fun _ => (⟨d, 0⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) M) := by
  unfold homotopyLocalization telescopeLocalization
  exact telescope_isZero_of_eq_zero _ _ fun i => by
    rw [localizationStageMap, localizationSeq_const_zero, Functor.map_zero, Limits.comp_zero,
      MonoidalPreadditive.zero_whiskerRight]

/-- `0[X⁻¹] = 0`. -/
private theorem homotopyLocalization_isZero_of_isZero (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C)
    {M : C} (hM : IsZero M) : IsZero (homotopyLocalization X M) := by
  unfold homotopyLocalization telescopeLocalization
  exact telescope_isZero_of_eq_zero _ _ fun i => (isZero_tensor_right _ hM).eq_of_tgt _ _

omit [MonoidalPreadditive C] in
private theorem powerTorsionCofiberTriangle_distinguished {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    (M : C) : powerTorsionCofiberTriangle x M ∈ distTriang C :=
  (distinguished_cocone_triangle _).choose_spec.choose_spec.choose_spec

omit [MonoidalPreadditive C] in
private theorem homotopyLocalCohomologyTriangle_distinguished {d : ℤ}
    (x : unitSphere C d ⟶ 𝟙_ C) (M : C) : homotopyLocalCohomologyTriangle x M ∈ distTriang C :=
  (distinguished_cocone_triangle₁ _).choose_spec.choose_spec.choose_spec

/-- `Γ_x 0 = 0`. -/
private theorem homotopyLocalCohomology_isZero_of_isZero {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    {M : C} (hM : IsZero M) : IsZero (homotopyLocalCohomology x M) :=
  (Triangle.isZero₁_iff _ (homotopyLocalCohomologyTriangle_distinguished x M)).2
    ⟨hM.eq_of_tgt _ _, (homotopyLocalization_isZero_of_isZero _ hM).eq_of_src _ _⟩

/-- Degenerate case: inverting a unit changes nothing, so `M/x^∞ = 0` for a unit `x ∈ π_d(R)`
(`S/1^∞ = 0`). Catches `M/x^∞` taken as the fibre of `M → M/x` or as `M[1/x]` itself.
Catalogue: ht-def-x-power-torsion-cofiber-of-a-module-spectrum. -/
theorem powerTorsionCofiber_isZero_of_isIso {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) [IsIso x]
    (M : C) : IsZero (powerTorsionCofiber x M) := by
  have := homotopyLocalizationMap_isIso (fun _ => (⟨d, x⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C))
    (fun _ => ‹IsIso x›) M
  exact Triangle.isZero₃_of_isIso₁ _ (powerTorsionCofiberTriangle_distinguished x M) this

/-- Degenerate case: every class is `0`-power torsion, `M/0^∞ ≅ ΣM` (as `hocolim Σ^{-nd} M/0^n`
gives). Catches `M/x^∞` replaced by the finite quotient `M/x` (`M/0 ≅ M ∨ Σ^{d+1} M`) and a
cofibre taken of a map other than `M → M[1/x]`.
Catalogue: ht-def-x-power-torsion-cofiber-of-a-module-spectrum. -/
theorem powerTorsionCofiber_zero_iso (d : ℤ) (M : C) :
    Nonempty (powerTorsionCofiber (0 : unitSphere C d ⟶ 𝟙_ C) M ≅ M⟦(1 : ℤ)⟧) := by
  have : IsIso (powerTorsionCofiberTriangle (0 : unitSphere C d ⟶ 𝟙_ C) M).mor₃ :=
    (Triangle.isZero₂_iff_isIso₃ _ (powerTorsionCofiberTriangle_distinguished _ M)).1
      (homotopyLocalization_const_zero_isZero d M)
  exact ⟨@asIso _ _ _ _ (powerTorsionCofiberTriangle (0 : unitSphere C d ⟶ 𝟙_ C) M).mor₃ this⟩

/-- `R/(x^∞, y^∞) = 0` when `x` is a unit. Catches a construction ignoring `x`.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on. -/
theorem powerTorsionCofiberPair_isZero_of_isIso_left {d e : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    [IsIso x] (y : unitSphere C e ⟶ 𝟙_ C) : IsZero (powerTorsionCofiberPair x y) :=
  isZero_tensor_left (powerTorsionCofiber_isZero_of_isIso x _) _

/-- `R/(x^∞, y^∞) = 0` when `y` is a unit. Catches a construction ignoring `y` (e.g.
`R/x^∞ ∧_R R/x^∞`) and a sum `R/x^∞ ∨ R/y^∞` in place of the smash product.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on. -/
theorem powerTorsionCofiberPair_isZero_of_isIso_right {d e : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    (y : unitSphere C e ⟶ 𝟙_ C) [IsIso y] : IsZero (powerTorsionCofiberPair x y) :=
  isZero_tensor_right _ (powerTorsionCofiber_isZero_of_isIso y _)

/-- `R/(0^∞, 0^∞) ≅ ΣR ∧_R ΣR`. Catches a construction that keeps only one factor.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on. -/
theorem powerTorsionCofiberPair_zero_iso (d e : ℤ) :
    Nonempty (powerTorsionCofiberPair (0 : unitSphere C d ⟶ 𝟙_ C) (0 : unitSphere C e ⟶ 𝟙_ C) ≅
      (𝟙_ C)⟦(1 : ℤ)⟧ ⊗ (𝟙_ C)⟦(1 : ℤ)⟧) := by
  obtain ⟨a⟩ := powerTorsionCofiber_zero_iso d (𝟙_ C)
  obtain ⟨b⟩ := powerTorsionCofiber_zero_iso e (𝟙_ C)
  exact ⟨tensorIso a b⟩

/-- `R/(x^∞, y^∞, z^∞) = 0` when `x` is a unit.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on-2. -/
theorem powerTorsionCofiberTriple_isZero_of_isIso_left {d e f : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    [IsIso x] (y : unitSphere C e ⟶ 𝟙_ C) (z : unitSphere C f ⟶ 𝟙_ C) :
    IsZero (powerTorsionCofiberTriple x y z) :=
  isZero_tensor_left (powerTorsionCofiberPair_isZero_of_isIso_left x y) _

/-- `R/(x^∞, y^∞, z^∞) = 0` when `y` is a unit.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on-2. -/
theorem powerTorsionCofiberTriple_isZero_of_isIso_middle {d e f : ℤ}
    (x : unitSphere C d ⟶ 𝟙_ C) (y : unitSphere C e ⟶ 𝟙_ C) [IsIso y]
    (z : unitSphere C f ⟶ 𝟙_ C) : IsZero (powerTorsionCofiberTriple x y z) :=
  isZero_tensor_left (powerTorsionCofiberPair_isZero_of_isIso_right x y) _

/-- `R/(x^∞, y^∞, z^∞) = 0` when `z` is a unit. Catches a construction ignoring `z` (e.g.
`R/(x^∞, y^∞) ∧_R R/y^∞`).
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on-2. -/
theorem powerTorsionCofiberTriple_isZero_of_isIso_right {d e f : ℤ}
    (x : unitSphere C d ⟶ 𝟙_ C) (y : unitSphere C e ⟶ 𝟙_ C) (z : unitSphere C f ⟶ 𝟙_ C)
    [IsIso z] : IsZero (powerTorsionCofiberTriple x y z) :=
  isZero_tensor_right _ (powerTorsionCofiber_isZero_of_isIso z _)

/-- `R/(0^∞, 0^∞, 0^∞) ≅ (ΣR ∧_R ΣR) ∧_R ΣR`.
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on-2. -/
theorem powerTorsionCofiberTriple_zero_iso (d e f : ℤ) :
    Nonempty (powerTorsionCofiberTriple (0 : unitSphere C d ⟶ 𝟙_ C)
      (0 : unitSphere C e ⟶ 𝟙_ C) (0 : unitSphere C f ⟶ 𝟙_ C) ≅
      ((𝟙_ C)⟦(1 : ℤ)⟧ ⊗ (𝟙_ C)⟦(1 : ℤ)⟧) ⊗ (𝟙_ C)⟦(1 : ℤ)⟧) := by
  obtain ⟨a⟩ := powerTorsionCofiberPair_zero_iso (C := C) d e
  obtain ⟨b⟩ := powerTorsionCofiber_zero_iso f (𝟙_ C)
  exact ⟨tensorIso a b⟩

/-- Degenerate case: `Γ_x M = 0` for a unit `x` (nothing is `x`-power torsion). Catches `Γ_x M`
taken as the fibre of `M → M/x`.
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomology_isZero_of_isIso {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) [IsIso x]
    (M : C) : IsZero (homotopyLocalCohomology x M) := by
  have := homotopyLocalizationMap_isIso (fun _ => (⟨d, x⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C))
    (fun _ => ‹IsIso x›) M
  exact (Triangle.isZero₁_iff_isIso₂ _ (homotopyLocalCohomologyTriangle_distinguished x M)).2 this

/-- Degenerate case: everything is `0`-power torsion, `Γ_0 M ≅ M`. Catches `Γ_x M` taken as the
cofibre `M/x^∞` (which is `ΣM` here) and as the fibre of `M → M/x` (which is `Σ^d M` here).
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomology_zero_iso (d : ℤ) (M : C) :
    Nonempty (homotopyLocalCohomology (0 : unitSphere C d ⟶ 𝟙_ C) M ≅ M) := by
  have : IsIso (homotopyLocalCohomologyTriangle (0 : unitSphere C d ⟶ 𝟙_ C) M).mor₁ :=
    (Triangle.isZero₃_iff_isIso₁ _ (homotopyLocalCohomologyTriangle_distinguished _ M)).1
      (homotopyLocalization_const_zero_isZero d M)
  exact ⟨@asIso _ _ _ _ (homotopyLocalCohomologyTriangle (0 : unitSphere C d ⟶ 𝟙_ C) M).mor₁ this⟩

omit [MonoidalPreadditive C] in
/-- The fibre and the cofibre of `M → M[1/x]` differ by one suspension: `ΣΓ_x M ≅ M/x^∞`.
Catches a fibre and a cofibre taken of different maps.
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem shift_homotopyLocalCohomology_iso {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (M : C) :
    Nonempty ((homotopyLocalCohomology x M)⟦(1 : ℤ)⟧ ≅ powerTorsionCofiber x M) := by
  obtain ⟨e, -⟩ := exists_iso_of_arrow_iso _ _
    (rot_of_distTriang _ (homotopyLocalCohomologyTriangle_distinguished x M))
    (powerTorsionCofiberTriangle_distinguished x M) (Iso.refl _)
  exact ⟨Triangle.π₃.mapIso e⟩

/-- `Γ_(x,y) M = 0` when `y` is a unit. Catches `Γ_(x,y) M` ignoring `y` (e.g. `Γ_x Γ_x M`).
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomologyPair_isZero_of_isIso_right {d e : ℤ}
    (x : unitSphere C d ⟶ 𝟙_ C) (y : unitSphere C e ⟶ 𝟙_ C) [IsIso y] (M : C) :
    IsZero (homotopyLocalCohomologyPair x y M) :=
  homotopyLocalCohomology_isZero_of_isZero x (homotopyLocalCohomology_isZero_of_isIso y M)

/-- `Γ_(0,0) M ≅ M`. Catches `Γ_(x,y) M` built as `Γ_x M ∧_R Γ_y M` or from cofibres.
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomologyPair_zero_iso (d e : ℤ) (M : C) :
    Nonempty (homotopyLocalCohomologyPair (0 : unitSphere C d ⟶ 𝟙_ C)
      (0 : unitSphere C e ⟶ 𝟙_ C) M ≅ M) := by
  obtain ⟨a⟩ := homotopyLocalCohomology_zero_iso e M
  obtain ⟨b⟩ := homotopyLocalCohomology_zero_iso d
    (homotopyLocalCohomology (0 : unitSphere C e ⟶ 𝟙_ C) M)
  exact ⟨b ≪≫ a⟩

/-- `Γ_(x,y,z) M = 0` when `z` is a unit. Catches `Γ_(x,y,z) M` ignoring `z`.
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomologyTriple_isZero_of_isIso_right {d e f : ℤ}
    (x : unitSphere C d ⟶ 𝟙_ C) (y : unitSphere C e ⟶ 𝟙_ C) (z : unitSphere C f ⟶ 𝟙_ C)
    [IsIso z] (M : C) : IsZero (homotopyLocalCohomologyTriple x y z M) :=
  homotopyLocalCohomology_isZero_of_isZero x
    (homotopyLocalCohomology_isZero_of_isZero y (homotopyLocalCohomology_isZero_of_isIso z M))

/-- `Γ_(0,0,0) M ≅ M`.
Catalogue: ht-con-local-cohomology-spectrum. -/
theorem homotopyLocalCohomologyTriple_zero_iso (d e f : ℤ) (M : C) :
    Nonempty (homotopyLocalCohomologyTriple (0 : unitSphere C d ⟶ 𝟙_ C)
      (0 : unitSphere C e ⟶ 𝟙_ C) (0 : unitSphere C f ⟶ 𝟙_ C) M ≅ M) := by
  obtain ⟨a⟩ := homotopyLocalCohomologyPair_zero_iso e f M
  obtain ⟨b⟩ := homotopyLocalCohomology_zero_iso d
    (homotopyLocalCohomologyPair (0 : unitSphere C e ⟶ 𝟙_ C) (0 : unitSphere C f ⟶ 𝟙_ C) M)
  exact ⟨b ≪≫ a⟩

end CategoryTheory.Pretriangulated.PowerTorsion
