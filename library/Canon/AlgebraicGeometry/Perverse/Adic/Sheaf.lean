import Canon.AlgebraicGeometry.Perverse.Lisse
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
/-!
# Constructible adic sheaves

A constructible `I`-adic sheaf on a scheme `X` is a projective system of étale constructible
sheaves, whose `n`-th member is the quotient of the next one by a power of `I`
(`AlgebraicGeometry.Scheme.ConstructibleAdicSheaf`). When the coefficients are the integers of an
extension of the `ℓ`-adic numbers, inverting the `ℓ`-isogenies gives the constructible sheaves with
coefficients in this extension.

The file also has the extension of scalars for both kinds of sheaves, and the constructible sheaves
with coefficients in an algebraic closure of the `ℓ`-adic numbers.
-/

universe w v₁ u₁ u

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]

/-- `t : F ⟶ G` exhibits `G` as `F ⊗_R R/𝔞 = F/𝔞F`: `t` kills `a • 𝟙` for every `a ∈ 𝔞`, and
every morphism out of `F` killing all of these factors uniquely through `t`.
See more: Deligne, La conjecture de Weil II, §1.1.1 b).
Catalogue: rt-def-adic-constructible-sheaf-2. -/
def Sheaf.IsQuotientByIdeal {F G : Sheaf J (ModuleCat.{w} R)} (𝔞 : Ideal R) (t : F ⟶ G) :
    Prop :=
  (∀ a ∈ 𝔞, ObjectProperty.homMk (a • 𝟙 F.obj) ≫ t = 0) ∧
    ∀ ⦃H : Sheaf J (ModuleCat.{w} R)⦄ (g : F ⟶ H),
      (∀ a ∈ 𝔞, ObjectProperty.homMk (a • 𝟙 F.obj) ≫ g = 0) → ∃! h : G ⟶ H, t ≫ h = g

variable (J) in
/-- The `I`-adic projective systems `(Fₙ)` of sheaves of `R`-modules: each transition map
`F_{n+1} ⟶ Fₙ` exhibits `Fₙ` as `F_{n+1} ⊗_R R/I^{n+1}` (so `Fₙ`, the level `F ⊗ R/I^{n+1}`, is
killed by `I^{n+1}`).
See more: Deligne, La conjecture de Weil II, §1.1.1 b).
Catalogue: rt-def-adic-constructible-sheaf-2. -/
def idealAdicSystems (I : Ideal R) : ObjectProperty (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{w} R)) :=
  fun F => ∀ n : ℕ, Sheaf.IsQuotientByIdeal (I ^ (n + 1)) (F.map (homOfLE n.le_succ).op)

/-- The `ℓ`-isogenies of a preadditive category: `f : X ⟶ Y` with some `g : Y ⟶ X` and `k` such
that `f ≫ g = ℓ^k • 𝟙` and `g ≫ f = ℓ^k • 𝟙` (the morphisms whose kernel and cokernel are torsion,
for noetherian objects).
See more: Deligne, La conjecture de Weil II, §1.1.1 c).
Catalogue: rt-def-adic-constructible-sheaf-e-coefficients. -/
def MorphismProperty.isogenies (C : Type u₁) [Category.{v₁} C] [Preadditive C] (ℓ : ℕ) :
    MorphismProperty C :=
  fun X Y f => ∃ (g : Y ⟶ X) (k : ℕ), f ≫ g = ℓ ^ k • 𝟙 X ∧ g ≫ f = ℓ ^ k • 𝟙 Y

section Plumbing

variable {S : Type w} [CommRing S]

omit [CommRing R] in
/-- On a sheaf of `S`-modules, precomposing with `b • 𝟙` is scalar multiplication by
`b`.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-con-extension-scalars-functor-f-e-constructible-sheaves. -/
theorem Sheaf.homMk_smul_id_comp {F G : Sheaf J (ModuleCat.{w} S)} (b : S) (g : F ⟶ G) :
    ObjectProperty.homMk (b • 𝟙 F.obj) ≫ g = b • g :=
  ObjectProperty.hom_ext _ (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Linear.smul_comp, Category.id_comp]; rfl)

variable (f : R →+* S) [HasWeakSheafify J (ModuleCat.{w} S)]
  [J.HasSheafCompose (ModuleCat.restrictScalars.{w} f)]

/-- Restriction of scalars on sheaves of modules is additive.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-con-extension-scalars-functor-f-e-constructible-sheaves. -/
instance : (sheafCompose J (ModuleCat.restrictScalars.{w} f)).Additive where
  map_add {_ _} _ _ := ObjectProperty.hom_ext _ (by ext; rfl)

/-- Extension of scalars `F ↦ F ⊗_R S` on sheaves (sheafified) is additive, as a left
adjoint of restriction of scalars.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-con-extension-scalars-functor-f-e-constructible-sheaves. -/
instance : (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{w, w, w} f)).Additive :=
  (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{w, w, w} f)).left_adjoint_additive

end Plumbing

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {R : Type u} [CommRing R]

variable (X : Scheme.{u}) in
/-- The constructible `I`-adic systems on `X_et`: `I`-adic systems of sheaves of `R`-modules whose
every level `F ⊗ R/I^{n+1}` is étale constructible.
See more: Deligne, La conjecture de Weil II, §1.1.1 b).
Catalogue: rt-def-adic-constructible-sheaf-2. -/
def constructibleAdicSystems (I : Ideal R) :
    ObjectProperty (ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
  fun F => idealAdicSystems _ I F ∧ ∀ n : ℕ, IsEtaleConstructible (F.obj (op n))

variable (X : Scheme.{u}) in
/-- The category of constructible `I`-adic sheaves on `X`: the full subcategory of projective
systems on `constructibleAdicSystems X I` (morphisms are compatible families `Fₙ ⟶ Gₙ`).
See more: Deligne, La conjecture de Weil II, §1.1.1 b).
Catalogue: rt-def-adic-constructible-sheaf-2. -/
abbrev ConstructibleAdicSheaf (I : Ideal R) :=
  (constructibleAdicSystems X I).FullSubcategory

/-- Deligne's `R`-constructible sheaves on `X` (`R` local): constructible `𝔪_R`-adic sheaves.
See more: Deligne, La conjecture de Weil II, §1.1.1 b).
Catalogue: rt-def-adic-constructible-sheaf-2. -/
abbrev RConstructibleSheaf (X : Scheme.{u}) (A : Type u) [CommRing A] [IsLocalRing A] :=
  ConstructibleAdicSheaf X (IsLocalRing.maximalIdeal A)

variable (X : Scheme.{u}) in
/-- The `E`-constructible sheaves (`R = 𝒪_E`): the constructible `I`-adic sheaves localised at the
`ℓ`-isogenies, i.e. modulo the torsion sheaves; `MorphismProperty.Q` is `F ↦ F ⊗_R E`.
See more: Deligne, La conjecture de Weil II, §1.1.1 c).
Catalogue: rt-def-adic-constructible-sheaf-e-coefficients. -/
abbrev EConstructibleSheaf (I : Ideal R) (ℓ : ℕ) :=
  (MorphismProperty.isogenies (ConstructibleAdicSheaf X I) ℓ).Localization

/-- Extension of scalars `F ↦ F ⊗_R S` along `f : R →+* S` (`𝒪_E → 𝒪_F` for `E ⊂ F`): levelwise,
`Fₙ ⊗_R S` sheafified, a constructible `IS`-adic sheaf (`- ⊗_R S` is left adjoint to restriction
of scalars, so it takes `Fₙ₊₁ ⟶ Fₙ₊₁/I^{n+1}` to a quotient by `(IS)^{n+1}`). The hypothesis `hf`
is that `- ⊗_R S` keeps sheaves on `X_et` étale constructible (true for every `f`). Its proof by
adjunctions needs two statements Mathlib lacks: that `MorphismProperty.Over.pullback Etale ⊤ i`
is continuous for the small étale topologies (`i_*` of an étale sheaf is a sheaf), and that
`(Over.forget V).op` has pointwise right Kan extensions of `ModuleCat.{u}`-valued presheaves.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-con-extension-scalars-functor-f-e-constructible-sheaves. -/
def ConstructibleAdicSheaf.extendScalars {X : Scheme.{u}} (I : Ideal R) {S : Type u} [CommRing S]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} S)] (f : R →+* S)
    (hf : ∀ F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R), IsEtaleConstructible F →
      IsEtaleConstructible ((Sheaf.composeAndSheafify _ (ModuleCat.extendScalars f)).obj F)) :
    ConstructibleAdicSheaf X I ⥤ ConstructibleAdicSheaf X (I.map f) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj
      (Sheaf.composeAndSheafify _ (ModuleCat.extendScalars f))) fun F => by
    let L := Sheaf.composeAndSheafify X.smallEtaleTopology (ModuleCat.extendScalars.{u, u, u} f)
    let adj := Sheaf.adjunction X.smallEtaleTopology
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f)
    have map_smul : ∀ (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (a : R),
        L.map (ObjectProperty.homMk (a • 𝟙 G.obj)) = ObjectProperty.homMk (f a • 𝟙 _) := by
      intro G a
      apply (adj.homEquiv _ _).injective
      rw [← Category.comp_id (L.map _), adj.homEquiv_naturality_left, adj.homEquiv_unit,
        adj.homEquiv_unit, CategoryTheory.Functor.map_id]
      apply ObjectProperty.hom_ext
      ext U x
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.homMk_hom, Linear.smul_comp, Category.id_comp, NatTrans.app_smul,
        ModuleCat.hom_smul, LinearMap.smul_apply, sheafCompose_map_hom]
      rfl
    have quot : ∀ {G H : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} {𝔞 : Ideal R}
        {t : G ⟶ H}, Sheaf.IsQuotientByIdeal 𝔞 t → Sheaf.IsQuotientByIdeal (𝔞.map f) (L.map t) := by
      intro G H 𝔞 t ht
      have key : ∀ {K : Sheaf X.smallEtaleTopology (ModuleCat.{u} S)} (g : L.obj G ⟶ K) (a : R),
          adj.homEquiv _ _ (f a • g) =
            ObjectProperty.homMk (a • 𝟙 G.obj) ≫ adj.homEquiv _ _ g := by
        intro K g a
        rw [← Sheaf.homMk_smul_id_comp, ← map_smul, adj.homEquiv_naturality_left]
      have ann : ∀ {K : Sheaf X.smallEtaleTopology (ModuleCat.{u} S)} (g : L.obj G ⟶ K),
          (∀ a ∈ 𝔞, f a • g = 0) →
            ∀ b ∈ 𝔞.map f, ObjectProperty.homMk (b • 𝟙 (L.obj G).obj) ≫ g = 0 := by
        intro K g hg b hb
        rw [Sheaf.homMk_smul_id_comp]
        refine Submodule.span_induction (p := fun b _ => b • g = 0) ?_ (zero_smul _ _)
          (fun x y _ _ hx hy => by rw [add_smul, hx, hy, add_zero])
          (fun s x _ hx => by rw [smul_eq_mul, mul_smul, hx, smul_zero]) hb
        rintro _ ⟨a, ha, rfl⟩
        exact hg a ha
      refine ⟨ann _ fun a ha => ?_, fun K g hg => ?_⟩
      · rw [← Sheaf.homMk_smul_id_comp, ← map_smul, ← L.map_comp, ht.1 a ha, Functor.map_zero]
      · have hg' : ∀ a ∈ 𝔞, ObjectProperty.homMk (a • 𝟙 G.obj) ≫ adj.homEquiv _ _ g = 0 := by
          intro a ha
          rw [← key, ← Sheaf.homMk_smul_id_comp, hg _ (Ideal.mem_map_of_mem f ha),
            Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
        obtain ⟨h, hh, hu⟩ := ht.2 _ hg'
        refine ⟨(adj.homEquiv _ _).symm h, ?_, fun k hk => ?_⟩
        · dsimp only
          rw [← adj.homEquiv_naturality_left_symm, hh, Equiv.symm_apply_apply]
        · rw [Equiv.eq_symm_apply]
          exact hu _ (by dsimp only; rw [← adj.homEquiv_naturality_left, hk])
    exact ⟨fun n => by rw [← Ideal.map_pow]; exact quot (F.property.1 n),
      fun n => hf _ (F.property.2 n)⟩

/-- Extension of scalars of `E`-sheaves, `F ↦ F ⊗_E F'` (`R = 𝒪_E → S = 𝒪_{F'}`): the descent of
`ConstructibleAdicSheaf.extendScalars` through the localisation at the `ℓ`-isogenies (it is
additive, levelwise, so it maps `ℓ`-isogenies to `ℓ`-isogenies). The hypothesis `hf` is that of
`ConstructibleAdicSheaf.extendScalars`.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-con-extension-scalars-functor-f-e-constructible-sheaves. -/
def EConstructibleSheaf.extendScalars {X : Scheme.{u}} (I : Ideal R) (ℓ : ℕ) {S : Type u}
    [CommRing S] [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} S)] (f : R →+* S)
    (hf : ∀ F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R), IsEtaleConstructible F →
      IsEtaleConstructible ((Sheaf.composeAndSheafify _ (ModuleCat.extendScalars f)).obj F)) :
    EConstructibleSheaf X I ℓ ⥤ EConstructibleSheaf X (I.map f) ℓ :=
  haveI : (ConstructibleAdicSheaf.extendScalars I f hf).Additive :=
    ⟨fun {_ _} _ _ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      (Sheaf.composeAndSheafify X.smallEtaleTopology
        (ModuleCat.extendScalars.{u, u, u} f)).map_add))⟩
  Localization.Construction.lift
    (ConstructibleAdicSheaf.extendScalars I f hf ⋙ MorphismProperty.Q _)
    fun _ _ _ ⟨g, k, h₁, h₂⟩ => Localization.inverts (MorphismProperty.Q _)
      (MorphismProperty.isogenies _ ℓ) _
      ⟨(ConstructibleAdicSheaf.extendScalars I f hf).map g, k,
        by rw [← Functor.map_comp, h₁, Functor.map_nsmul, CategoryTheory.Functor.map_id],
        by rw [← Functor.map_comp, h₂, Functor.map_nsmul, CategoryTheory.Functor.map_id]⟩

/-- A `Q̄_ℓ`-constructible sheaf on `X`, as in (1.1.1 d) (γ): a finite extension `E ⊂ Q̄_ℓ` of
`Q_ℓ` and an `E`-constructible sheaf, over `𝒪_E` (the integral closure of `Z_ℓ` in `E`) with
the ideal of definition `ℓ𝒪_E`. By Weil II (1.1.5), ⸢faisceau⸣ unqualified means this.
See more: Deligne, La conjecture de Weil II, §1.1.1 d).
Catalogue: rt-def-adic-constructible-sheaf. -/
structure QlbarConstructibleSheaf (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The field of definition `E ⊂ Q̄_ℓ`. -/
  field : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  /-- `E` is a finite extension of `Q_ℓ`. -/
  finiteDimensional : FiniteDimensional ℚ_[ℓ] field
  /-- The `E`-constructible sheaf. -/
  sheaf : EConstructibleSheaf X (Ideal.span {(ℓ : integralClosure ℤ_[ℓ] field)}) ℓ

end AlgebraicGeometry.Scheme
