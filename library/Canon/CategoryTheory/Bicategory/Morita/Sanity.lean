import Canon.CategoryTheory.Bicategory.Morita
import Canon.Lemmas.CategoryTheory.Monoidal.RelationCoreflection
import Canon.Lemmas.Morita.ToBimod
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

universe w v u

open CategoryTheory Limits Bicategory MonObj ComonObj

namespace CategoryTheory.MoritaSanity

attribute [local instance] Bimod.monBicategory

section Morita

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- The identity Morita context `(A, A, ε = ρ, η = ρ⁻¹)` on an algebra `A`, the
regular bimodule with the identity adjunction.
Catalogue: qt-def-morita-context. -/
noncomputable def reflContext (A : Mon C) : MoritaContext A A where
  M := 𝟙 A
  N := 𝟙 A
  adj := Bicategory.Adjunction.id A
  isIso_unit := Iso.isIso_inv _
  isIso_counit := Iso.isIso_hom _

/-- A Morita context is an adjoint equivalence of `Alg₂`, i.e. gives a Mathlib
`Bicategory.Equivalence` from `B` to `A` with `hom = M` and `inv = N`.
Catalogue: qt-def-morita-context. -/
theorem moritaContext_exists_equivalence {A B : Mon C} (e : MoritaContext A B) :
    ∃ E : Bicategory.Equivalence B A, E.hom = e.M ∧ E.inv = e.N :=
  ⟨⟨e.M, e.N, asIso e.adj.unit, asIso e.adj.counit,
    Iso.ext e.adj.left_triangle⟩, rfl, rfl⟩

/-- Test, converse: every Mathlib adjoint equivalence `B ≌ A` of `Alg₂` is a Morita context
between `A` and `B` with `M = hom` and `N = inv` (unit and counit of the equivalence, triangle
identities from `left_triangle_hom`, `right_triangle_hom`).
Catalogue: qt-def-morita-context. -/
theorem equivalence_exists_moritaContext {A B : Mon C} (E : Bicategory.Equivalence B A) :
    ∃ e : MoritaContext A B, e.M = E.hom ∧ e.N = E.inv :=
  ⟨{ M := E.hom, N := E.inv,
     adj := ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩ }, rfl, rfl⟩

/-- Degenerate: every algebra `A` has a Morita context with itself, the identity context
(regular bimodule `A`, identity adjunction).
Catalogue: qt-def-morita-context. -/
theorem moritaContext_nonempty_refl (A : Mon C) : Nonempty (MoritaContext A A) :=
  ⟨reflContext A⟩

/-- Characterisation: the bimodule `M` of a Morita context is invertible in `Alg₂`, so it is a
1-cell of the underlying 2-groupoid `K(Alg₂)` (Canon's `equivalenceClass`).
Catalogue: qt-def-morita-context. -/
theorem moritaContext_M_mem_equivalenceClass {A B : Mon C} (e : MoritaContext A B) :
    (equivalenceClass (Mon C)).mem e.M :=
  ⟨e.N, ⟨asIso e.adj.unit⟩, ⟨asIso e.adj.counit⟩⟩

/-- Characterisation: for a morphism `(f, g)` of Morita contexts, `g ⊗ f : N ⊗_B M ⟶ N' ⊗_B M'`
is invertible, being `ε ≫ ε'⁻¹` by the counit square.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem hom_isIso_counitSquare {A B : Mon C} {e e' : MoritaContext A B} (h : e.Hom e') :
    IsIso (h.g ▷ e.M ≫ e'.N ◁ h.f) := by
  have hc : h.g ▷ e.M ≫ e'.N ◁ h.f = e.adj.counit ≫ inv e'.adj.counit := by
    rw [← h.comp_counit]; simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hc]; infer_instance

/-- Characterisation: for a morphism `(f, g)` of Morita contexts, `f ⊗ g : M ⊗_A N ⟶ M' ⊗_A N'`
is invertible, being `η⁻¹ ≫ η'` by the unit square.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem hom_isIso_unitSquare {A B : Mon C} {e e' : MoritaContext A B} (h : e.Hom e') :
    IsIso (h.f ▷ e.N ≫ e'.M ◁ h.g) := by
  have hu : h.f ▷ e.N ≫ e'.M ◁ h.g = inv e.adj.unit ≫ e'.adj.unit := by
    rw [← h.unit_comp]; simp only [IsIso.inv_hom_id_assoc]
  rw [hu]; infer_instance

/-- Degenerate: `(𝟙, 𝟙)` is a morphism from a Morita context to itself.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem hom_nonempty_refl {A B : Mon C} (e : MoritaContext A B) : Nonempty (e.Hom e) :=
  ⟨⟨𝟙 _, 𝟙 _, by simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id],
    by simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]⟩⟩

/-- Non-instance: in a morphism `(f, g)` from the identity Morita context of `A` to itself,
`g = 1` forces `f = 1`, since the unit square reads `f ⊗ g = 1`. So a pair `(c, 1)` with `c ≠ 1`,
such as `(-1, 1)` or `(2, 1)`, is not a morphism of Morita contexts. Catches a notion of morphism
without the compatibility with unit and counit.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem hom_reflContext_f_eq_id (A : Mon C) (h : (reflContext A).Hom (reflContext A))
    (hg : h.g = 𝟙 (reflContext A).N) : h.f = 𝟙 (reflContext A).M := by
  have h1 := h.unit_comp
  rw [hg, whiskerLeft_id, Category.comp_id] at h1
  have h2 : h.f ▷ (reflContext A).N = 𝟙 _ := by
    have h3 := congrArg (fun x => inv (reflContext A).adj.unit ≫ x) h1
    simpa only [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id] using h3
  have h4 : h.f ▷ (reflContext A).N ≫ (ρ_ (reflContext A).M).hom =
      (ρ_ (reflContext A).M).hom ≫ h.f := rightUnitor_naturality h.f
  rw [h2] at h4
  have h5 : (ρ_ (reflContext A).M).hom ≫ h.f = (ρ_ (reflContext A).M).hom ≫ 𝟙 _ :=
    h4.symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact (cancel_epi (ρ_ (reflContext A).M).hom).1 h5

end Morita

section Core

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- Characterisation: every object of `K(D)` is a fully dualizable object of `D`.
Catalogue: qt-not-k-the-core-of-fully-dualizable-objects. -/
theorem fullyDualizableCore_isFullyDualizable (x : M.FullyDualizableCore) :
    M.IsFullyDualizable (x.as.as : {y : B // M.IsFullyDualizable y}).1 :=
  (x.as.as : {y : B // M.IsFullyDualizable y}).2

/-- Characterisation: every 1-cell of `K(D)` is an equivalence of `D`, with a quasi-inverse `g`
and invertible 2-cells `𝟙 ≅ f ≫ g`, `g ≫ f ≅ 𝟙`.
Catalogue: qt-not-k-the-core-of-fully-dualizable-objects. -/
theorem fullyDualizableCore_hom_isEquivalence {x y : M.FullyDualizableCore} (f : x ⟶ y) :
    ∃ g : (y.as.as : {z : B // M.IsFullyDualizable z}).1 ⟶
        (x.as.as : {z : B // M.IsFullyDualizable z}).1,
      Nonempty (𝟙 _ ≅ f.of.1.hom ≫ g) ∧ Nonempty (g ≫ f.of.1.hom ≅ 𝟙 _) := by
  obtain ⟨g, ⟨e₁⟩, ⟨e₂⟩⟩ := f.of.2
  exact ⟨g.hom,
    ⟨⟨InducedBicategory.Hom₂.hom e₁.hom, InducedBicategory.Hom₂.hom e₁.inv,
      congrArg InducedBicategory.Hom₂.hom e₁.hom_inv_id,
      congrArg InducedBicategory.Hom₂.hom e₁.inv_hom_id⟩⟩,
    ⟨⟨InducedBicategory.Hom₂.hom e₂.hom, InducedBicategory.Hom₂.hom e₂.inv,
      congrArg InducedBicategory.Hom₂.hom e₂.hom_inv_id,
      congrArg InducedBicategory.Hom₂.hom e₂.inv_hom_id⟩⟩⟩

/-- Characterisation, converse: every equivalence `x ≌ y` of `D` between fully dualizable
objects is a 1-cell of `K(D)` with the same underlying 1-cell.
Catalogue: qt-not-k-the-core-of-fully-dualizable-objects. -/
theorem fullyDualizableCore_hom_of_equivalence {x y : B} (hx : M.IsFullyDualizable x)
    (hy : M.IsFullyDualizable y) (E : Bicategory.Equivalence x y) :
    ∃ F : (⟨⟨(⟨x, hx⟩ : {z : B // M.IsFullyDualizable z})⟩⟩ : M.FullyDualizableCore) ⟶
        ⟨⟨(⟨y, hy⟩ : {z : B // M.IsFullyDualizable z})⟩⟩,
      F.of.1.hom = E.hom :=
  ⟨⟨⟨InducedBicategory.mkHom E.hom, InducedBicategory.mkHom E.inv,
    ⟨InducedBicategory.isoMk E.unit⟩, ⟨InducedBicategory.isoMk E.counit⟩⟩⟩, rfl⟩

end Core

section Scalar

variable {K : Type u} [Field K]

/-- The scalar `-1` on the regular bimodule of a `K`-algebra `A`, an endomorphism of the
1-cell `𝟙 A` of `Alg₂` (it commutes with both actions since `K` is central).
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def negOne (A : Mon (ModuleCat.{u} K)) : (𝟙 A : A ⟶ A) ⟶ 𝟙 A where
  hom := (-1 : K) • 𝟙 (𝟙 A : A ⟶ A).X
  left_act_hom := by
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  right_act_hom := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

@[simp]
theorem negOne_hom (A : Mon (ModuleCat.{u} K)) :
    (negOne A).hom = (-1 : K) • 𝟙 (𝟙 A : A ⟶ A).X :=
  rfl

/-- `(-1) ⊗ (-1) = 1` on `A ⊗_A A`, the whiskered composite in `Alg₂`.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem negOne_whisker (A : Mon (ModuleCat.{u} K)) :
    negOne A ▷ (𝟙 A : A ⟶ A) ≫ (𝟙 A : A ⟶ A) ◁ negOne A = 𝟙 ((𝟙 A : A ⟶ A) ≫ 𝟙 A) := by
  have hR : MonoidalCategoryStruct.whiskerRight (negOne A).hom (𝟙 A : A ⟶ A).X =
      (-1 : K) • 𝟙 _ := by
    rw [negOne_hom, MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight]
  have hL : MonoidalCategoryStruct.whiskerLeft (𝟙 A : A ⟶ A).X (negOne A).hom =
      (-1 : K) • 𝟙 _ := by
    rw [negOne_hom, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  have hR' : MonoidalCategoryStruct.whiskerRight ((-1 : K) • 𝟙 (𝟙 A : A ⟶ A).X)
      (𝟙 A : A ⟶ A).X = (-1 : K) • 𝟙 _ := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight]
  have hL' : MonoidalCategoryStruct.whiskerLeft (𝟙 A : A ⟶ A).X
      ((-1 : K) • 𝟙 (𝟙 A : A ⟶ A).X) = (-1 : K) • 𝟙 _ := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  have hN : MonoidalCategoryStruct.whiskerRight (-𝟙 (𝟙 A : A ⟶ A).X) (𝟙 A : A ⟶ A).X =
      -𝟙 _ := by
    rw [← neg_one_smul K, MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
      neg_one_smul]
  have hN' : MonoidalCategoryStruct.whiskerLeft (𝟙 A : A ⟶ A).X (-𝟙 (𝟙 A : A ⟶ A).X) =
      -𝟙 _ := by
    rw [← neg_one_smul K, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      neg_one_smul]
  change Bimod.whiskerRight (negOne A) (𝟙 A) ≫ Bimod.whiskerLeft (𝟙 A) (negOne A) = 𝟙 _
  apply Bimod.hom_ext
  apply coequalizer.hom_ext
  dsimp only [Bimod.comp_hom', Bimod.id_hom', Bimod.whiskerRight_hom, Bimod.whiskerLeft_hom,
    Bimod.tensorBimod, Bimod.TensorBimod.X, coequalizer.π]
  try simp only [ι_colimMap_assoc, ι_colimMap, parallelPairHom_app_one, Category.comp_id]
  try simp only [hR, hL, hR', hL', Linear.smul_comp, Category.id_comp, Category.comp_id,
    smul_smul, neg_one_mul, neg_neg, one_smul]
  try simp
  first
  | done
  | simp only [hR, hL, hR', hL', hN, hN', Preadditive.neg_comp, Preadditive.comp_neg,
      Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul, neg_one_mul, neg_neg,
      one_smul]

/-- The automorphism `(f, g) = (-1, -1)` of the identity Morita context of a `K`-algebra
`A`: both squares of (2.4) hold since `f ⊗ g = g ⊗ f = (-1)(-1) = 1`.
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def negOneHom (A : Mon (ModuleCat.{u} K)) :
    (reflContext A).Hom (reflContext A) where
  f := negOne A
  g := negOne A
  unit_comp := by
    dsimp only [reflContext]
    rw [negOne_whisker, Category.comp_id]
  comp_counit := by
    dsimp only [reflContext]
    rw [negOne_whisker, Category.id_comp]

end Scalar

section Matrix

/-- The matrix algebra `M₂(ℂ)` as a monoid object of `ModuleCat ℂ` (Mathlib's
`MonModuleEquivalenceAlgebra.inverse`), HSV's standing example of a semisimple algebra (2.12).
Catalogue: qt-def-morita-context. -/
noncomputable def matMon : Mon (ModuleCat.{0} ℂ) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of ℂ (Matrix (Fin 2) (Fin 2) ℂ))

/-- The Morita context `(M₂(ℂ), M₂(ℂ), ε = id, η = id)` between `M₂(ℂ)` and itself, HSV's
(2.17)–(2.18) with `r = 1`, `ε₁ = η₁ = 1`: the regular bimodule
with the identity adjunction of `Alg₂`.
Catalogue: qt-def-morita-context. -/
noncomputable def matReflContext : MoritaContext matMon matMon :=
  reflContext matMon

/-- The non-identity automorphism `(f, g) = (-1, -1)` of the Morita context `matReflContext` of
`M₂(ℂ)`, an isomorphism of Morita contexts (a 2-cell of `Frob`).
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def matNegOneHom : matReflContext.Hom matReflContext :=
  negOneHom matMon

/-- Non-degeneracy: the morphism `matNegOneHom` is not the identity morphism of Morita contexts
(`f = -1 ≠ 1` on `M₂(ℂ)`, evaluated at the identity matrix).
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem matNegOneHom_f_ne_id : matNegOneHom.f ≠ 𝟙 matReflContext.M := by
  intro h
  have h1 : ((-1 : ℂ) • 𝟙 matMon.X : matMon.X ⟶ matMon.X).hom (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (𝟙 matMon.X : matMon.X ⟶ matMon.X).hom (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    congrArg (fun φ : matReflContext.M ⟶ matReflContext.M =>
      (Bimod.Hom.hom φ).hom (1 : Matrix (Fin 2) (Fin 2) ℂ)) h
  rw [ModuleCat.hom_smul, ModuleCat.hom_id] at h1
  have h3 : (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := h1
  rw [neg_one_smul] at h3
  have h4 := congrFun (congrFun h3 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at h4
  norm_num at h4

/-- Non-instance: the pair `(-1, 1)` is not a morphism of the identity Morita context of `M₂(ℂ)`
(whereas `(-1, -1)` is, `matNegOneHom`): the unit and counit squares fail, `(-1) ⊗ 1 ≠ 1`.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem not_exists_hom_negOne_id :
    ¬ ∃ h : matReflContext.Hom matReflContext,
      h.f = negOne matMon ∧ h.g = 𝟙 matReflContext.N := by
  rintro ⟨h, hf, hg⟩
  exact matNegOneHom_f_ne_id
    ((show matNegOneHom.f = h.f from hf.symm).trans (hom_reflContext_f_eq_id matMon h hg))

end Matrix

section Coreflection

/-- Exclusion: a coreflection that is not an equivalence is no Morita context. In the poset of
relations on `Bool`, monoidal under composition, the column `{(x, true)}` and the row
`{(true, y)}` are adjoint bimodules between equality and the chaotic preorder, and the unit
`Bool × Bool ⊆ column ○ row` is invertible; they underlie no Morita context, the counit
`row ○ column = {(true, true)} ⊆ Δ` being a proper inclusion. -/
theorem not_exists_moritaContext_column_row :
    ¬ ∃ e : MoritaContext (Canon.RelQuantale.discrete Bool) (Canon.RelQuantale.chaotic Bool),
      e.M = Canon.RelQuantale.column true ∧ e.N = Canon.RelQuantale.row true := by
  rintro ⟨⟨M, N, adj⟩, hM, hN⟩
  subst hM hN
  exact Bool.false_ne_true
    (Canon.RelQuantale.eq_of_iso_row_comp_column true (asIso adj.counit) false)

end Coreflection

section Algebras

open scoped TensorProduct

/-- Link with `Morita.Context`, the Morita contexts between two algebras over a commutative ring
given by two bimodules and two pairings. Such a context `c` gives the Morita context
`c.toMoritaContext` between the monoid objects of the two algebras among the `k`-modules: its
counit sends the class of `n ⊗ m` to the pairing `ε (n ⊗ m)` of `c`, and the inverse of its unit
sends the class of `m ⊗ n` to `η⁻¹ (m ⊗ n)`. -/
theorem toMoritaContext_counit_unit (k : Type) [CommRing k] (A B : Morita.Alg2 k)
    (c : Morita.Context A B) (m : c.M.carrier) (n : c.N.carrier) :
    c.toMoritaContext.adj.counit.hom
          (Morita.bimodπ c.toMoritaContext.N c.toMoritaContext.M (n ⊗ₜ[k] m)) =
        c.counit.hom (Morita.Bimodule.tmul c.N.str c.M.str n m) ∧
      (inv c.toMoritaContext.adj.unit).hom
          (Morita.bimodπ c.toMoritaContext.M c.toMoritaContext.N (m ⊗ₜ[k] n)) =
        c.unit.inv (Morita.Bimodule.tmul c.M.str c.N.str m n) := by
  refine ⟨Morita.Context.bimodCounit_hom_bimodπ c n m, ?_⟩
  have h : inv c.toMoritaContext.adj.unit = (Morita.Context.bimodUnit c).inv :=
    IsIso.Iso.inv_hom (Morita.Context.bimodUnit c)
  rw [h]
  exact Morita.Context.bimodUnit_inv_bimodπ c m n

/-- Link with `Morita.Context.Hom`, the morphisms `(f, g)` of Morita contexts between two
algebras: such a morphism is a morphism of the Morita contexts of monoid objects, with the same
two maps. -/
theorem toMoritaContextHom_apply (k : Type) [CommRing k] (A B : Morita.Alg2 k)
    (c c' : Morita.Context A B) (p : Morita.Context.Hom c c') (m : c.M.carrier)
    (n : c.N.carrier) :
    p.toMoritaContextHom.f.hom m = p.f m ∧ p.toMoritaContextHom.g.hom n = p.g n :=
  ⟨rfl, rfl⟩

/-- Conversely every morphism between the Morita contexts of monoid objects given by two Morita
contexts `c` and `c'` between algebras comes from exactly one morphism from `c` to `c'`: over the
`k`-modules the morphisms of this file are those of `Morita.Context.Hom`. -/
theorem existsUnique_toMoritaContextHom (k : Type) [CommRing k] (A B : Morita.Alg2 k)
    (c c' : Morita.Context A B) (q : c.toMoritaContext.Hom c'.toMoritaContext) :
    ∃! p : Morita.Context.Hom c c', p.toMoritaContextHom = q :=
  (Morita.Context.homEquiv c c').bijective.existsUnique q

end Algebras

end CategoryTheory.MoritaSanity
