import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Modular
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Rigid
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

namespace VerlindeAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [Finite (SimpleClass C)]

omit [MonoidalCategory C] [Linear ℂ C] [Finite (SimpleClass C)] in
/-- Two simple classes are equal exactly when their representatives are isomorphic.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem _root_.CategoryTheory.SimpleClass.eq_iff_nonempty_iso (a b : SimpleClass C) :
    a = b ↔ Nonempty (a.1.out ≅ b.1.out) :=
  ⟨fun h => h ▸ ⟨Iso.refl _⟩, fun h => Subtype.ext (Quotient.out_equiv_out.mp h)⟩

section Schur

variable [Limits.HasKernels C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]

omit [MonoidalCategory C] [Finite (SimpleClass C)] in
open scoped Classical in
/-- Schur's lemma over `ℂ` on simple classes: `dim Hom(a, b) = δ_{ab}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_out (a b : SimpleClass C) :
    Module.finrank ℂ (a.1.out ⟶ b.1.out) = if a = b then 1 else 0 := by
  have := a.2
  have := b.2
  by_cases h : a = b
  · rw [if_pos h]
    exact (finrank_hom_simple_simple_eq_one_iff ℂ _ _).2 ((SimpleClass.eq_iff_nonempty_iso a b).1 h)
  · rw [if_neg h]
    exact (finrank_hom_simple_simple_eq_zero_iff ℂ _ _).2
      (not_nonempty_iff.1 fun h' => h ((SimpleClass.eq_iff_nonempty_iso a b).2 h'))

variable [Simple (𝟙_ C)]

omit [Finite (SimpleClass C)] in
open scoped Classical in
/-- The vacuum fuses trivially on the left: `N^c_{1b} = δ_{cb}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem fusionCoeff_unit_left (b c : SimpleClass C) :
    fusionCoeff ℂ SimpleClass.unit b c = if c = b then 1 else 0 := by
  obtain ⟨e⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)
  exact (Linear.homCongr ℂ (Iso.refl c.1.out)
    (whiskerRightIso e b.1.out ≪≫ λ_ b.1.out)).finrank_eq.trans (finrank_hom_out c b)

omit [Finite (SimpleClass C)] in
open scoped Classical in
/-- The vacuum fuses trivially on the right: `N^c_{a1} = δ_{ca}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem fusionCoeff_unit_right (a c : SimpleClass C) :
    fusionCoeff ℂ a SimpleClass.unit c = if c = a then 1 else 0 := by
  obtain ⟨e⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)
  exact (Linear.homCongr ℂ (Iso.refl c.1.out)
    (whiskerLeftIso a.1.out e ≪≫ ρ_ a.1.out)).finrank_eq.trans (finrank_hom_out c a)

omit [Finite (SimpleClass C)] in
open scoped Classical in
/-- The vacuum is its own antiparticle in the form of the involution: `N^1_{1b} = δ_{b1}`,
with `N^1_{ab} = dim Hom(𝟙, a ⊗ b)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_unit_hom_unit_tensor (b : SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ (SimpleClass.unit : SimpleClass C).1.out ⊗ b.1.out) =
      if SimpleClass.unit = b then 1 else 0 := by
  obtain ⟨e⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)
  exact (Linear.homCongr ℂ e.symm
    (whiskerRightIso e b.1.out ≪≫ λ_ b.1.out)).finrank_eq.trans
      (finrank_hom_out SimpleClass.unit b)

end Schur

end VerlindeAlgebra

namespace VerlindeAlgebra

section Biproduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- Hom spaces into a finite biproduct add up: `dim Hom(d, ⨁ f) = ∑_j dim Hom(d, f j)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_biproduct [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (d : C) {J : Type}
    [Fintype J] (f : J → C) [Limits.HasBiproduct f] :
    Module.finrank ℂ (d ⟶ ⨁ f) = ∑ j, Module.finrank ℂ (d ⟶ f j) := by
  let e : (d ⟶ ⨁ f) ≃ₗ[ℂ] (∀ j, d ⟶ f j) :=
    { toFun := fun g j => g ≫ Limits.biproduct.π f j
      invFun := fun h => Limits.biproduct.lift h
      map_add' := fun g h => by funext j; simp [Preadditive.add_comp]
      map_smul' := fun c g => by funext j; simp
      left_inv := fun g => by ext j; simp
      right_inv := fun h => by funext j; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- Hom spaces out of a finite biproduct add up: `dim Hom(⨁ f, d) = ∑_j dim Hom(f j, d)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_biproduct_hom [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (d : C) {J : Type}
    [Fintype J] (f : J → C) [Limits.HasBiproduct f] :
    Module.finrank ℂ (⨁ f ⟶ d) = ∑ j, Module.finrank ℂ (f j ⟶ d) := by
  let e : (⨁ f ⟶ d) ≃ₗ[ℂ] (∀ j, f j ⟶ d) :=
    { toFun := fun g j => Limits.biproduct.ι f j ≫ g
      invFun := fun h => Limits.biproduct.desc h
      map_add' := fun g h => by funext j; simp
      map_smul' := fun c g => by funext j; simp
      left_inv := fun g => by ext j; simp
      right_inv := fun h => by funext j; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end Biproduct

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFusionCategory ℂ C] in
/-- Every simple object is isomorphic to the representative of a simple class.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem exists_iso_out (S : C) [Simple S] : ∃ s : SimpleClass C, Nonempty (S ≅ s.1.out) :=
  ⟨⟨_root_.Quotient.mk _ S,
      Simple.of_iso (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) S))⟩,
    ⟨(Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) S)).symm⟩⟩

/-- The decomposition of `X ⊗ c` in a fusion category:
`dim Hom(d, X ⊗ c) = ∑_e dim Hom(e, X) N^d_{ec}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_tensor_right [Fintype (SimpleClass C)] (X : C) (c d : SimpleClass C) :
    Module.finrank ℂ (d.1.out ⟶ X ⊗ c.1.out) =
      ∑ e, Module.finrank ℂ (e.1.out ⟶ X) * fusionCoeff ℂ e c d := by
  classical
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := ℂ) X
  have hS' : ∀ i, ∃ s : SimpleClass C, Nonempty (S i ≅ s.1.out) := fun i =>
    have := hS i
    exists_iso_out (S i)
  choose s hs using hS'
  have h1 : Module.finrank ℂ (d.1.out ⟶ X ⊗ c.1.out) =
      ∑ i, Module.finrank ℂ (d.1.out ⟶ S i ⊗ c.1.out) :=
    (Linear.homCongr ℂ (Iso.refl _)
      (whiskerRightIso φ _ ≪≫ rightDistributor S c.1.out)).finrank_eq.trans
        (finrank_hom_biproduct _ _)
  have h2 : ∀ e : SimpleClass C, Module.finrank ℂ (e.1.out ⟶ X) =
      ∑ i, Module.finrank ℂ (e.1.out ⟶ S i) := fun e =>
    (Linear.homCongr ℂ (Iso.refl _) φ).finrank_eq.trans (finrank_hom_biproduct _ _)
  have h3 : ∀ i, Module.finrank ℂ (d.1.out ⟶ S i ⊗ c.1.out) = fusionCoeff ℂ (s i) c d :=
    fun i => (Linear.homCongr ℂ (Iso.refl _) (whiskerRightIso (hs i).some c.1.out)).finrank_eq
  have h4 : ∀ i (e : SimpleClass C), Module.finrank ℂ (e.1.out ⟶ S i) =
      if e = s i then 1 else 0 := fun i e =>
    (Linear.homCongr ℂ (Iso.refl _) (hs i).some).finrank_eq.trans (finrank_hom_out e (s i))
  rw [h1]
  simp only [h2, h3, h4, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The decomposition of `a ⊗ X` in a fusion category:
`dim Hom(d, a ⊗ X) = ∑_f N^d_{af} dim Hom(f, X)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_tensor_left [Fintype (SimpleClass C)] (X : C) (a d : SimpleClass C) :
    Module.finrank ℂ (d.1.out ⟶ a.1.out ⊗ X) =
      ∑ f, fusionCoeff ℂ a f d * Module.finrank ℂ (f.1.out ⟶ X) := by
  classical
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := ℂ) X
  have hS' : ∀ i, ∃ s : SimpleClass C, Nonempty (S i ≅ s.1.out) := fun i =>
    have := hS i
    exists_iso_out (S i)
  choose s hs using hS'
  have h1 : Module.finrank ℂ (d.1.out ⟶ a.1.out ⊗ X) =
      ∑ i, Module.finrank ℂ (d.1.out ⟶ a.1.out ⊗ S i) :=
    (Linear.homCongr ℂ (Iso.refl _)
      (whiskerLeftIso a.1.out φ ≪≫ leftDistributor a.1.out S)).finrank_eq.trans
        (finrank_hom_biproduct _ _)
  have h2 : ∀ f : SimpleClass C, Module.finrank ℂ (f.1.out ⟶ X) =
      ∑ i, Module.finrank ℂ (f.1.out ⟶ S i) := fun f =>
    (Linear.homCongr ℂ (Iso.refl _) φ).finrank_eq.trans (finrank_hom_biproduct _ _)
  have h3 : ∀ i, Module.finrank ℂ (d.1.out ⟶ a.1.out ⊗ S i) = fusionCoeff ℂ a (s i) d :=
    fun i => (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso a.1.out (hs i).some)).finrank_eq
  have h4 : ∀ i (f : SimpleClass C), Module.finrank ℂ (f.1.out ⟶ S i) =
      if f = s i then 1 else 0 := fun i f =>
    (Linear.homCongr ℂ (Iso.refl _) (hs i).some).finrank_eq.trans (finrank_hom_out f (s i))
  rw [h1]
  simp only [h2, h3, h4, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Associativity of fusion in a fusion category over `ℂ`:
`∑_e N^e_{ab} N^d_{ec} = ∑_f N^d_{af} N^f_{bc}` (both sides count `dim Hom(d, a ⊗ b ⊗ c)`).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem sum_fusionCoeff_mul_fusionCoeff [Fintype (SimpleClass C)] (a b c d : SimpleClass C) :
    ∑ e, fusionCoeff ℂ a b e * fusionCoeff ℂ e c d =
      ∑ f, fusionCoeff ℂ a f d * fusionCoeff ℂ b c f := by
  have h := finrank_hom_tensor_left (b.1.out ⊗ c.1.out) a d
  have h' := finrank_hom_tensor_right (a.1.out ⊗ b.1.out) c d
  have hα := (Linear.homCongr ℂ (Iso.refl d.1.out) (α_ a.1.out b.1.out c.1.out)).finrank_eq
  exact h'.symm.trans (hα.trans h)

omit [RigidCategory C] [IsFusionCategory ℂ C] in
/-- `dim Hom(Y' ⊗ X, Z) = dim Hom(X, Y ⊗ Z)` for an exact pairing `(Y, Y')`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_tensorLeftHomEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    Module.finrank ℂ (Y' ⊗ X ⟶ Z) = Module.finrank ℂ (X ⟶ Y ⊗ Z) :=
  LinearEquiv.finrank_eq
    { tensorLeftHomEquiv X Y Y' Z with
      map_add' := fun f g => by simp [tensorLeftHomEquiv]
      map_smul' := fun c f => by simp [tensorLeftHomEquiv] }

omit [RigidCategory C] [IsFusionCategory ℂ C] in
/-- `dim Hom(X ⊗ Y, Z) = dim Hom(X, Z ⊗ Y')` for an exact pairing `(Y, Y')`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_tensorRightHomEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    Module.finrank ℂ (X ⊗ Y ⟶ Z) = Module.finrank ℂ (X ⟶ Z ⊗ Y') :=
  LinearEquiv.finrank_eq
    { tensorRightHomEquiv X Y Y' Z with
      map_add' := fun f g => by simp [tensorRightHomEquiv]
      map_smul' := fun c f => by simp [tensorRightHomEquiv] }

/-- In a fusion category over `ℂ` an object with one-dimensional endomorphisms is simple.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem simple_of_finrank_end_eq_one (D : C) (hD : Module.finrank ℂ (D ⟶ D) = 1) :
    Simple D := by
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := ℂ) D
  have hsum : Module.finrank ℂ (⨁ S ⟶ ⨁ S) = ∑ j, Module.finrank ℂ (⨁ S ⟶ S j) :=
    finrank_hom_biproduct _ _
  have hpos : ∀ j, 1 ≤ Module.finrank ℂ (⨁ S ⟶ S j) := fun j => by
    have := hS j
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    have hz : Limits.biproduct.π S j = 0 := by
      have := Module.finrank_zero_iff.1 h0
      exact Subsingleton.elim _ _
    have h1 : Limits.biproduct.ι S j ≫ Limits.biproduct.π S j = 𝟙 (S j) :=
      Limits.biproduct.ι_π_self S j
    rw [hz, Limits.comp_zero] at h1
    exact id_nonzero (S j) h1.symm
  have hD' : Module.finrank ℂ (⨁ S ⟶ ⨁ S) = 1 :=
    ((Linear.homCongr ℂ φ φ).finrank_eq).symm.trans hD
  have hn : n = 1 := by
    have hle : n ≤ 1 := by
      calc n = ∑ _j : Fin n, 1 := by simp
        _ ≤ ∑ j, Module.finrank ℂ (⨁ S ⟶ S j) := Finset.sum_le_sum fun j _ => hpos j
        _ = 1 := hsum.symm.trans hD'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
    · subst h
      rw [hsum] at hD'
      simp at hD'
    · exact h
  subst hn
  have := hS default
  exact Simple.of_iso (φ ≪≫ Limits.biproductUniqueIso S)

/-- The right dual of a simple object of a fusion category over `ℂ` is simple.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem simple_rightDual (a : C) [Simple a] : Simple aᘁ := by
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  refine simple_of_finrank_end_eq_one _ ?_
  have h1 := finrank_tensorRightHomEquiv aᘁ a aᘁ (𝟙_ C)
  have h2 := finrank_tensorLeftHomEquiv a a aᘁ (𝟙_ C)
  have h3 := (Linear.homCongr ℂ (Iso.refl aᘁ) (λ_ aᘁ)).finrank_eq
  have h4 := (Linear.homCongr ℂ (Iso.refl a) (ρ_ a)).finrank_eq
  rw [← finrank_endomorphism_simple_eq_one ℂ a]
  rw [← h3, ← h1, h2, h4]

omit [IsFusionCategory ℂ C] in
/-- `N^1_{ab} = dim Hom(𝟙, a ⊗ b) = dim Hom(aᘁ, b)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_unit_hom_tensor (a b : C) :
    Module.finrank ℂ (𝟙_ C ⟶ a ⊗ b) = Module.finrank ℂ (aᘁ ⟶ b) :=
  (finrank_tensorLeftHomEquiv (𝟙_ C) a aᘁ b).symm.trans
    (Linear.homCongr ℂ (ρ_ aᘁ) (Iso.refl b)).finrank_eq

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFusionCategory ℂ C] in
/-- The dual class of a class is the class of the dual of its representative.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem dualClass_eq_mk (q : _root_.Quotient (isIsomorphicSetoid C)) :
    dualClass q = _root_.Quotient.mk _ (q.outᘁ) := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusionCategory ℂ C] in
/-- `ā = b` exactly when `aᘁ ≅ b`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem dualClass_eq_iff (a b : SimpleClass C) :
    dualClass a.1 = b.1 ↔ Nonempty (a.1.outᘁ ≅ b.1.out) := by
  rw [dualClass_eq_mk]
  constructor
  · intro h
    exact _root_.Quotient.exact (h.trans (_root_.Quotient.out_eq b.1).symm)
  · intro h
    exact (_root_.Quotient.sound h).trans (_root_.Quotient.out_eq b.1)

/-- In a fusion category over `ℂ` the dual class `ā` of a simple class is a simple class.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem exists_dualClass (a : SimpleClass C) : ∃ a' : SimpleClass C, dualClass a.1 = a'.1 := by
  have := a.2
  have := simple_rightDual a.1.out
  exact ⟨⟨_, Simple.of_iso (Nonempty.some
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (a.1.outᘁ)))⟩, dualClass_eq_mk a.1⟩

open scoped Classical in
/-- `N^1_{ab} = δ_{b ā}` in a fusion category over `ℂ`, with `N^1_{ab} = dim Hom(𝟙, a ⊗ b)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_unit_hom_out_tensor (a b : SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ a.1.out ⊗ b.1.out) = if dualClass a.1 = b.1 then 1 else 0 := by
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have := a.2
  have := b.2
  have := simple_rightDual a.1.out
  rw [finrank_unit_hom_tensor]
  by_cases h : dualClass a.1 = b.1
  · rw [if_pos h]
    exact (finrank_hom_simple_simple_eq_one_iff ℂ _ _).2 ((dualClass_eq_iff a b).1 h)
  · rw [if_neg h]
    exact (finrank_hom_simple_simple_eq_zero_iff ℂ _ _).2
      (not_nonempty_iff.1 fun h' => h ((dualClass_eq_iff a b).2 h'))

omit [IsFusionCategory ℂ C] in
/-- Taking right duals preserves hom dimensions: `dim Hom(Yᘁ, Xᘁ) = dim Hom(X, Y)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_rightDual (X Y : C) :
    Module.finrank ℂ (Yᘁ ⟶ Xᘁ) = Module.finrank ℂ (X ⟶ Y) := by
  have h1 := finrank_tensorRightHomEquiv Yᘁ X Xᘁ (𝟙_ C)
  have h2 := finrank_tensorLeftHomEquiv X Y Yᘁ (𝟙_ C)
  have h3 := (Linear.homCongr ℂ (Iso.refl Yᘁ) (λ_ Xᘁ)).finrank_eq
  have h4 := (Linear.homCongr ℂ (Iso.refl X) (ρ_ Y)).finrank_eq
  rw [← h3, ← h1, h2, h4]

/-- In a fusion category over `ℂ`, `dim Hom(X, s) = dim Hom(s, X)` for simple `s`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem finrank_hom_simple_comm (X s : C) [Simple s] :
    Module.finrank ℂ (X ⟶ s) = Module.finrank ℂ (s ⟶ X) := by
  classical
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := ℂ) X
  rw [(Linear.homCongr ℂ φ (Iso.refl s)).finrank_eq, (Linear.homCongr ℂ (Iso.refl s) φ).finrank_eq,
    finrank_biproduct_hom, finrank_hom_biproduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hS i
  rw [finrank_hom_simple_simple ℂ, finrank_hom_simple_simple ℂ]
  exact if_congr ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩ rfl rfl

/-- The duality of fusion in a fusion category over `ℂ`: `N^d_{ab} = N^{d̄}_{b̄ ā}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem fusionCoeff_dual (a b d a' b' d' : SimpleClass C) (ha : dualClass a.1 = a'.1)
    (hb : dualClass b.1 = b'.1) (hd : dualClass d.1 = d'.1) :
    fusionCoeff ℂ a b d = fusionCoeff ℂ b' a' d' := by
  have := d.2
  obtain ⟨ea⟩ := (dualClass_eq_iff a a').1 ha
  obtain ⟨eb⟩ := (dualClass_eq_iff b b').1 hb
  obtain ⟨ed⟩ := (dualClass_eq_iff d d').1 hd
  calc fusionCoeff ℂ a b d = Module.finrank ℂ (a.1.out ⊗ b.1.out ⟶ d.1.out) :=
        (finrank_hom_simple_comm _ _).symm
    _ = Module.finrank ℂ (d.1.outᘁ ⟶ (a.1.out ⊗ b.1.out)ᘁ) := (finrank_hom_rightDual _ _).symm
    _ = fusionCoeff ℂ b' a' d' :=
        (Linear.homCongr ℂ ed (rightDualTensorIso _ _ ≪≫ tensorIso eb ea)).finrank_eq

/-- In a fusion category over `ℂ` the dual-class map `a ↦ ā` on simple classes is injective.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem dual_injective (bar : SimpleClass C → SimpleClass C)
    (hbar : ∀ a, dualClass a.1 = (bar a).1) : Function.Injective bar := by
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  intro a a' h
  obtain ⟨e1⟩ := (dualClass_eq_iff a (bar a)).1 (hbar a)
  obtain ⟨e2⟩ := (dualClass_eq_iff a' (bar a')).1 (hbar a')
  rw [h] at e1
  have := a.2
  have := a'.2
  have := simple_rightDual a'.1.out
  have h1 : Module.finrank ℂ (a'.1.out ⟶ a.1.out) = 1 := by
    rw [← finrank_hom_rightDual, (Linear.homCongr ℂ (e1 ≪≫ e2.symm) (Iso.refl _)).finrank_eq]
    exact finrank_endomorphism_simple_eq_one ℂ _
  exact ((SimpleClass.eq_iff_nonempty_iso a' a).2
    ((finrank_hom_simple_simple_eq_one_iff ℂ _ _).1 h1)).symm

section Dagger

variable [DaggerCategory C]

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsFusionCategory ℂ C] in
/-- In an abelian dagger category the adjoint of a zero morphism is zero.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem dagger_zero {X Y : C} : (0 : X ⟶ Y)† = 0 := by
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := C)
  calc (0 : X ⟶ Y)† = ((0 : X ⟶ Z) ≫ (0 : Z ⟶ Y))† := by rw [Limits.comp_zero]
    _ = (0 : Z ⟶ Y)† ≫ (0 : X ⟶ Z)† := DaggerCategory.dagger_comp _ _
    _ = 0 := by rw [hZ.eq_of_src ((0 : X ⟶ Z)†) 0, Limits.comp_zero]

/-- Under Kitaev's duality axiom (a label `ā` with `ξ ∈ V_1^{aā}`, `η ∈ V_1^{āa}`), `ā̄ = a` on
simple classes of a fusion category over `ℂ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.4, Eq. (220), pdf p. 84.

Catalogue: qt-def-verlinde-algebra-fusion-ring-algebra. -/
theorem dualClass_dualClass (hD : DualityAxiom C) (a a' : SimpleClass C)
    (h : dualClass a.1 = a'.1) : dualClass a'.1 = a.1 := by
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  obtain ⟨ā, ξ, η, hne⟩ := hD a
  have hξ : ξ ≠ 0 := by
    rintro rfl
    apply hne
    simp
  have hη : η ≠ 0 := by
    rintro rfl
    apply hne
    simp [dagger_zero]
  have h1 : dualClass a.1 = ā.1 := by
    by_contra hc
    have h0 := finrank_unit_hom_out_tensor a ā
    rw [if_neg hc] at h0
    have := Module.finrank_zero_iff.1 h0
    exact hξ (Subsingleton.elim _ _)
  have h2 : dualClass ā.1 = a.1 := by
    by_contra hc
    have h0 := finrank_unit_hom_out_tensor ā a
    rw [if_neg hc] at h0
    have := Module.finrank_zero_iff.1 h0
    exact hη (Subsingleton.elim _ _)
  have ha' : a' = ā := Subtype.ext (h.symm.trans h1)
  subst ha'
  exact h2

end Dagger

variable [Finite (SimpleClass C)]

variable [Simple (𝟙_ C)]

end VerlindeAlgebra

end MonoidalCategory

end CategoryTheory
