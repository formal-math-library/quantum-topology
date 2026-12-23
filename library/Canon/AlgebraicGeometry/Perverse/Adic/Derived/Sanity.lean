import Canon.AlgebraicGeometry.Perverse.Adic.Derived
import Canon.Lemmas.ComplementaryLemmas.FilteredImage.Exact
import Canon.Lemmas.ComplementaryLemmas.FilteredImage.ExtendScalars
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe w v₁ u₁ u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.TowerPseudoLimit

/-- For the constant tower with identity transitions, a morphism of the 2-limit is determined by
its level-`0` component (so the 2-limit is equivalent to the category itself, not a product).
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem hom_ext_of_app_zero {D : Type u₁} [Category.{v₁} D]
    {K L : TowerPseudoLimit (C := fun _ : ℕ => D) fun _ => 𝟭 D} {f g : K ⟶ L}
    (h : f.app 0 = g.app 0) : f = g := by
  refine Hom.ext (funext fun n => ?_)
  induction n with
  | zero => exact h
  | succ n ih =>
    have hf := f.comm n
    rw [ih, ← g.comm n] at hf
    exact (cancel_mono (L.iso n).hom).1 hf

variable {C : ℕ → Type u₁} [∀ n, Category.{v₁} (C n)] [∀ n, Preadditive (C n)]
  {F : ∀ n, C (n + 1) ⥤ C n} [∀ n, (F n).Additive]

/-- For `ℓ = 1` the `ℓ`-isogenies are exactly the isomorphisms (no torsion is inverted).
Catalogue: rt-con-category-d-b-c. -/
theorem isogenies_one_iff {K L : TowerPseudoLimit F} (f : K ⟶ L) :
    MorphismProperty.isogenies (TowerPseudoLimit F) 1 f ↔ IsIso f := by
  constructor
  · rintro ⟨g, k, h₁, h₂⟩
    rw [one_pow, one_smul] at h₁ h₂
    exact ⟨g, h₁, h₂⟩
  · intro hf
    exact ⟨inv f, 0, by rw [IsIso.hom_inv_id, pow_zero, one_smul],
      by rw [IsIso.inv_hom_id, pow_zero, one_smul]⟩

/-- Multiplication by `ℓ` becomes invertible after localising at the `ℓ`-isogenies (`⊗ E`).
Catalogue: rt-con-category-d-b-c. -/
theorem isIso_Q_map_smulId (ℓ : ℕ) (K : TowerPseudoLimit F) :
    IsIso ((MorphismProperty.isogenies (TowerPseudoLimit F) ℓ).Q.map (ℓ • 𝟙 K)) :=
  Localization.inverts _ (MorphismProperty.isogenies _ ℓ) _
    ⟨𝟙 K, 1, by rw [Category.comp_id, pow_one], by rw [Category.id_comp, pow_one]⟩

/-- The `Hom ⊗ ℤ[1/ℓ]` formula, kernel half: two morphisms of the 2-limit that agree after
multiplication by `ℓ^k` agree after localising at the `ℓ`-isogenies (so `Hom(K, L) → Hom_E(K, L)`
kills `ℓ`-power torsion). Catalogue: rt-con-category-d-b-c. -/
theorem Q_map_eq_of_pow_smul_eq (ℓ k : ℕ) {K L : TowerPseudoLimit F} {f g : K ⟶ L}
    (h : ℓ ^ k • f = ℓ ^ k • g) :
    (MorphismProperty.isogenies (TowerPseudoLimit F) ℓ).Q.map f =
      (MorphismProperty.isogenies (TowerPseudoLimit F) ℓ).Q.map g := by
  have : IsIso ((MorphismProperty.isogenies (TowerPseudoLimit F) ℓ).Q.map (ℓ ^ k • 𝟙 K)) :=
    Localization.inverts _ (MorphismProperty.isogenies _ ℓ) _
      ⟨𝟙 K, k, Category.comp_id _, Category.id_comp _⟩
  rw [← cancel_epi ((MorphismProperty.isogenies (TowerPseudoLimit F) ℓ).Q.map (ℓ ^ k • 𝟙 K)),
    ← Functor.map_comp, ← Functor.map_comp, Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    Category.id_comp, Category.id_comp, h]

end CategoryTheory.TowerPseudoLimit

namespace AlgebraicGeometry.Scheme

/-- For `R = ℤ`, `I = (ℓ)`, the level-`n` coefficient ring `ℤ/ℓ^{n+1}` has `ℓ^{n+1}`
elements (level `0` is `𝔽_ℓ`). Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem card_adicCoeff_int (ℓ n : ℕ) :
    Nat.card (adicCoeff (Ideal.span {(ℓ : ℤ)}) n) = ℓ ^ (n + 1) := by
  rw [adicCoeff, Ideal.span_singleton_pow, ← Nat.cast_pow,
    Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]

namespace AdicDerivedReduction

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {I : Ideal R}
  [∀ n, HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))]

/-- The derived reductions are determined up to isomorphism by the law (left derived functor).
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem nonempty_functor_iso (ρ ρ' : AdicDerivedReduction X I) (n : ℕ) :
    Nonempty (ρ.functor n ≅ ρ'.functor n) := by
  have := ρ.isLeftDerivedFunctor n
  have := ρ'.isLeftDerivedFunctor n
  exact ⟨Functor.leftDerivedUnique _ _ (ρ.counit n) (ρ'.counit n)
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))⟩

variable (ρ : AdicDerivedReduction X I)

/-- For `K ∈ D^b_c(X, R)`, the cohomology sheaves of `K ⊗^L R/I` vanish outside a finite range.
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem exists_isZero_homology_levelZero (K : ρ.BoundedConstructibleDerivedCategory) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (K.obj.obj 0)) := by
  obtain ⟨-, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property
  refine ⟨a, b, fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha)
  · exact DerivedCategory.isZero_of_isLE _ b i hi (hX := hb)

/-- The aisles increase with `n`: `K ⊗^L R/I ∈ D^{≤n}` implies `∈ D^{≤n+1}`.
Catalogue: rt-con-truncation-functor. -/
theorem aisleLE_le_succ (n : ℤ) : ρ.aisleLE n ≤ ρ.aisleLE (n + 1) := by
  intro K hK
  have : DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) n := hK
  show DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) (n + 1)
  exact DerivedCategory.TStructure.t.isLE_of_le _ n (n + 1)

/-- The aisle in homological form: `K ∈ aisleLE n` iff the cohomology sheaves of `K ⊗^L R/I`
vanish above `n`. Catalogue: rt-con-truncation-functor. -/
theorem mem_aisleLE_iff (n : ℤ) (K : ρ.BoundedConstructibleDerivedCategory) :
    ρ.aisleLE n K ↔
      ∀ i : ℤ, n < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj (K.obj.obj 0)) :=
  DerivedCategory.isLE_iff _ n

/-- The `Hom ⊗_R E` formula of `D^b_c(X, E)`, kernel half: morphisms of `D^b_c(X, R)` that agree
after multiplication by `ℓ^k` have the same image in `D^b_c(X, E)`, and `ℓ • 𝟙` becomes
invertible there. Catalogue: rt-con-category-d-b-c. -/
theorem toE_map_eq_of_pow_smul_eq (ℓ k : ℕ) {K L : ρ.BoundedConstructibleDerivedCategory}
    {f g : K ⟶ L} (h : ℓ ^ k • f = ℓ ^ k • g) :
    (MorphismProperty.Q _ : _ ⥤ ρ.EBoundedConstructibleDerivedCategory ℓ).map f =
        (MorphismProperty.Q _ : _ ⥤ ρ.EBoundedConstructibleDerivedCategory ℓ).map g ∧
      IsIso ((MorphismProperty.Q _ : _ ⥤ ρ.EBoundedConstructibleDerivedCategory ℓ).map
        (ℓ • 𝟙 K)) := by
  have hk : IsIso ((MorphismProperty.Q _ : _ ⥤ ρ.EBoundedConstructibleDerivedCategory ℓ).map
      (ℓ ^ k • 𝟙 K)) :=
    Localization.inverts _ (MorphismProperty.isogenies _ ℓ) _
      ⟨𝟙 K, k, Category.comp_id _, Category.id_comp _⟩
  refine ⟨?_, Localization.inverts _ (MorphismProperty.isogenies _ ℓ) _
    ⟨𝟙 K, 1, by rw [Category.comp_id, pow_one], by rw [Category.id_comp, pow_one]⟩⟩
  rw [← cancel_epi ((MorphismProperty.Q _ : _ ⥤ ρ.EBoundedConstructibleDerivedCategory ℓ).map
      (ℓ ^ k • 𝟙 K)), ← Functor.map_comp, ← Functor.map_comp, Preadditive.nsmul_comp,
    Preadditive.nsmul_comp, Category.id_comp, Category.id_comp, h]

/-- `τ≤n K` lies in the aisle. Catalogue: rt-con-truncation-functor. -/
theorem aisleLE_truncLE (n : ℤ) [Coreflective (ρ.aisleLE n).ι]
    (K : ρ.BoundedConstructibleDerivedCategory) : ρ.aisleLE n ((ρ.truncLE n).obj K) :=
  ((coreflector (ρ.aisleLE n).ι).obj K).property

/-- On the aisle, `τ≤n K ⟶ K` is an isomorphism. Catalogue: rt-con-truncation-functor. -/
theorem isIso_truncLE_counit (n : ℤ) [Coreflective (ρ.aisleLE n).ι]
    (K : ρ.BoundedConstructibleDerivedCategory) (hK : ρ.aisleLE n K) :
    IsIso ((coreflectorAdjunction (ρ.aisleLE n).ι).counit.app K) :=
  Functor.essImage.counit_isIso ((ρ.aisleLE n).ι.obj_mem_essImage ⟨K, hK⟩)

/-- For `K ∈ DF^b_c(X, R)` and every `p`, the cohomology of `Gr^p(K ⊗^L R/I)` vanishes outside a
finite range. Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem exists_isZero_homology_gr (φ : FilteredReduction X I)
    (K : φ.BoundedConstructibleDerivedCategory) (p : ℤ) : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((FilteredDerivedCategory.gr p).obj (K.obj.obj 0))) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property.2 p
  refine ⟨a, b, fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha)
  · exact DerivedCategory.isZero_of_isLE _ b i hi (hX := hb)

/-- The filtered reductions are determined up to isomorphism by the law (left derived functor).
Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem nonempty_filteredFunctor_iso {R : Type u} [CommRing R] {X : Scheme.{u}} {I : Ideal R}
    (φ φ' : FilteredReduction X I) (n : ℕ) : Nonempty (φ.functor n ≅ φ'.functor n) := by
  have := φ.isLeftDerivedFunctor n
  have := φ'.isLeftDerivedFunctor n
  exact ⟨Functor.leftDerivedUnique _ _ (φ.counit n) (φ'.counit n)
    (CochainComplex.Filtered.quasiIso _)⟩

/-- If `Gr^p` commutes with the reductions, then `Gr^p` of an object of `DF^b_c(X, R)` is an object
of `D^b_c(X, R)`. Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem exists_gr_boundedConstructible (φ : FilteredReduction X I) (p : ℤ)
    (e : ∀ n, φ.functor n ⋙ FilteredDerivedCategory.gr p ≅
      FilteredDerivedCategory.gr p ⋙ ρ.functor n) (K : φ.BoundedConstructibleDerivedCategory) :
    ∃ L : ρ.BoundedConstructibleDerivedCategory, ∀ n,
      Nonempty (L.obj.obj n ≅ (FilteredDerivedCategory.gr p).obj (K.obj.obj n)) :=
  ⟨⟨⟨fun n => (FilteredDerivedCategory.gr p).obj (K.obj.obj n), fun n =>
      (e n).symm.app _ ≪≫ (FilteredDerivedCategory.gr p).mapIso (K.obj.iso n)⟩,
    fun n => K.property.1 n p, K.property.2 p⟩, fun _ => ⟨Iso.refl _⟩⟩

end AdicDerivedReduction

/-- `Gr^p` on `DFA` restricts to `Gr^p` of filtered complexes followed by `Q`.
Catalogue: rt-con-associated-graded-functor. -/
theorem _root_.FilteredDerivedCategory.Q_comp_gr {A : Type u₁} [Category.{v₁} A] [Abelian A]
    [HasDerivedCategory.{w} A] (p : ℤ) :
    (CochainComplex.Filtered.quasiIso A).Q ⋙ FilteredDerivedCategory.gr p =
      ObjectProperty.ι _ ⋙ CochainComplex.gr p ⋙ DerivedCategory.Q :=
  Localization.Construction.fac _ _

variable {X : Scheme.{0}} {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) n, HasDerivedCategory.{w}
    (Sheaf X.smallEtaleTopology
      (ModuleCat.{0} (adicCoeff (Ideal.span {(ℓ : integralClosure ℤ_[ℓ] E)}) n)))]
  {ρ : ∀ E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]),
    AdicDerivedReduction X (Ideal.span {(ℓ : integralClosure ℤ_[ℓ] E)})}

/-- The field of definition of a `Q̄_ℓ`-complex has positive finite degree `[E : Q_ℓ]`.
Catalogue: rt-con-bounded-constructible-derived-category-adic-sheaves. -/
theorem QlbarBoundedConstructibleComplex.finrank_field_pos
    (K : QlbarBoundedConstructibleComplex X ℓ ρ) : 0 < Module.finrank ℚ_[ℓ] K.field := by
  have := K.finiteDimensional
  exact Module.finrank_pos

/-- Every object of `D^b_c(X, E)`, `E` finite over `Q_ℓ`, is a `Q̄_ℓ`-complex with field `E`.
Catalogue: rt-con-bounded-constructible-derived-category-adic-sheaves. -/
theorem QlbarBoundedConstructibleComplex.exists_field_eq
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
    (K : (ρ E).EBoundedConstructibleDerivedCategory ℓ) :
    ∃ M : QlbarBoundedConstructibleComplex X ℓ ρ, M.field = E :=
  ⟨⟨E, inferInstance, K⟩, rfl⟩

end AlgebraicGeometry.Scheme

namespace CategoryTheory.TowerPseudoLimit

section Adic

open AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- `S ⊗_R R ≅ S`, extension of scalars of the regular module. -/
def extendScalarsSelfIso :
    (ModuleCat.extendScalars.{u, u, u} f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
  letI := f.toAlgebra
  LinearEquiv.toModuleIso (TensorProduct.AlgebraTensorModule.rid R S S)

/-- Extension of scalars is additive (a left adjoint). -/
instance : (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive

variable (I : Ideal R)

/-- The tower `ModuleCat (R/I^{n+2}) ⥤ ModuleCat (R/I^{n+1})` of extensions of scalars. -/
abbrev adicModuleTower (n : ℕ) :
    ModuleCat.{u} (Scheme.adicCoeff I (n + 1)) ⥤ ModuleCat.{u} (Scheme.adicCoeff I n) :=
  ModuleCat.extendScalars.{u, u, u} (Scheme.adicTransition I n)

/-- The `I`-adic system `(R/I^{n+1})ₙ` of `R`, an object of the 2-limit. -/
def adicRegularSystem :
    TowerPseudoLimit (C := fun n => ModuleCat.{u} (Scheme.adicCoeff I n)) (adicModuleTower I) where
  obj n := ModuleCat.of _ (Scheme.adicCoeff I n)
  iso _ := extendScalarsSelfIso _

/-- Multiplication by `a` on the `I`-adic system. -/
def adicRegularSystemMul (a : ℕ) :
    TowerPseudoLimit.Hom (adicRegularSystem I) (adicRegularSystem I) where
  app _ := a • 𝟙 _
  comm _ := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end Adic

/-- The `3`-adic integers `ℤ₃ = (ℤ/3^{n+1})ₙ`, an object of the 2-limit of the tower of module
categories `ModuleCat (ℤ/3^{n+2}) ⥤ ModuleCat (ℤ/3^{n+1})` (extension of scalars), with
transition isomorphisms `ℤ/3^{n+1} ⊗ ℤ/3^{n+2} ≅ ℤ/3^{n+1}`: Deligne's `ℤ_ℓ`, `ℓ = 3`.
See more: Deligne, Weil II, §1.1.1–1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def zlAdicSystem : TowerPseudoLimit
    (C := fun n => ModuleCat.{0} (AlgebraicGeometry.Scheme.adicCoeff (Ideal.span {(3 : ℤ)}) n))
    (adicModuleTower (Ideal.span {(3 : ℤ)})) :=
  adicRegularSystem _

/-- Multiplication by `ℓ = 3` on `ℤ₃`, a morphism of the 2-limit (an `ℓ`-isogeny).
See more: Deligne, Weil II, §1.1.2–(1.1.3), pp. 148–150.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def zlAdicSystemMulEll : TowerPseudoLimit.Hom zlAdicSystem zlAdicSystem :=
  adicRegularSystemMul _ 3

end CategoryTheory.TowerPseudoLimit

namespace AlgebraicGeometry.EmptyEtale

open Scheme

open ZeroObject

instance isEmpty_empty : IsEmpty (Scheme.empty.{u}) := ⟨fun x => PEmpty.elim x⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The empty sieve covers every object of the small étale site of `∅`. -/
theorem bot_mem_smallEtaleTopology (U : Scheme.empty.{u}.Etale) :
    ⊥ ∈ Scheme.empty.smallEtaleTopology U := by
  refine (Scheme.mem_smallGrothendieckTopology (P := @Etale) _ _).2 ?_
  have : IsEmpty U.left := ⟨fun x => PEmpty.elim (U.hom x : Scheme.empty.{u})⟩
  refine ⟨Scheme.Cover.mkOfCovers PEmpty.{u + 1} (fun _ => U.left) (fun e => e.elim)
    (fun x => isEmptyElim x) (fun e => e.elim), ⟨fun e => e.elim, fun e => e.elim⟩,
    fun e => e.elim, ?_⟩
  rintro _ _ ⟨i⟩
  exact i.elim

variable {Λ : Type u} [CommRing Λ]

/-- Every étale sheaf of modules on `∅` is zero. -/
theorem isZero_sheaf (F : Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact (Sheaf.isTerminalOfBotCover F U.unop (bot_mem_smallEtaleTopology _)).isZero.eq_of_tgt _ _

/-- Every map of filtered complexes of étale sheaves on `∅` is an isomorphism. -/
theorem isIso_filtered {K L : CochainComplex.Filtered
    (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ))} (f : K ⟶ L) : IsIso f := by
  have h (M : CochainComplex (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
      IsZero M := by
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    exact (isZero_sheaf _).eq_of_src _ _
  have (i : (WithBot (WithTop ℤ))ᵒᵖ) : IsIso (f.hom.app i) :=
    isIso_of_source_target_iso_zero _ (h _).isoZero (h _).isoZero
  have : IsIso ((CochainComplex.IsFiniteFiltration _).ι.map f) := NatIso.isIso_of_isIso_app f.hom
  exact isIso_of_reflects_iso f (CochainComplex.IsFiniteFiltration _).ι

/-- The derived categories of étale sheaves on `∅` (standard construction). -/
instance (Λ : Type u) [CommRing Λ] :
    HasDerivedCategory (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  HasDerivedCategory.standard _

/-- Every object of `D(∅_et, Λ)` is zero. -/
theorem isZero_derived
    [HasDerivedCategory.{w} (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ))]
    (K : DerivedCategory (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ))) :
    IsZero K := by
  have : IsIso (0 : K ⟶ 0) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    exact isIso_of_source_target_iso_zero _ (isZero_sheaf (Λ := Λ) _).isoZero
      (isZero_sheaf (Λ := Λ) _).isoZero
  exact (isZero_zero _).of_iso (asIso (0 : K ⟶ 0))

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The (zero) derived reductions on `∅`, for any `R` and `I`. -/
def adicDerivedReductionOf : AdicDerivedReduction Scheme.empty.{u} I where
  functor _ := (Functor.const _).obj 0
  counit _ :=
    { app := fun _ => (isZero_derived _).from_ _
      naturality := fun _ _ _ => (isZero_derived _).eq_of_tgt _ _ }
  isLeftDerivedFunctor _ := ⟨⟨⟨IsTerminal.ofUniqueHom
    (fun _ => CostructuredArrow.homMk
      { app := fun _ => (isZero_derived _).from_ _
        naturality := fun _ _ _ => (isZero_derived _).eq_of_tgt _ _ }
      (by ext; exact (isZero_derived _).eq_of_tgt _ _))
    (fun _ _ => by ext; exact (isZero_derived _).eq_of_tgt _ _)⟩⟩⟩
  additive _ := ⟨fun {_ _ _ _} => (isZero_derived _).eq_of_src _ _⟩

/-- The empty stratification of `∅`. -/
def stratification : Scheme.EtaleStratification Scheme.empty.{u} where
  ι := PEmpty
  finite := inferInstance
  stratum e := e.elim
  incl e := e.elim
  isImmersion e := e.elim
  pairwise_disjoint e := e.elim
  iUnion_eq := Set.eq_univ_of_forall fun x => PEmpty.elim x

/-- Every étale sheaf on `∅` is constructible (empty stratification). -/
theorem isEtaleConstructible (F : Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ)) :
    Scheme.IsEtaleConstructible F :=
  ⟨stratification, fun e => e.elim⟩

variable {I} in
/-- The zero object of `D^b_c(∅, R)`. -/
def zeroBoundedObj (ρ : AdicDerivedReduction Scheme.empty.{u} I) :
    ρ.BoundedConstructibleDerivedCategory :=
  ⟨{ obj := fun _ => 0, iso := fun _ => (isZero_derived _).iso (isZero_derived _) }, by
    refine ⟨fun _ => ⟨0, ?_⟩, ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, fun _ => isEtaleConstructible _⟩
    all_goals first
      | apply Triangulated.TStructure.isLE_of_isZero; apply isZero_derived
      | apply Triangulated.TStructure.isGE_of_isZero; apply isZero_derived⟩

/-- Every functor of filtered complexes of étale sheaves on `∅` preserves filtered
quasi-isomorphisms, which are isomorphisms. -/
theorem isInvertedBy_filtered {D : Type v₁} [Category.{u₁} D] (F : CochainComplex.Filtered
    (Sheaf Scheme.empty.{u}.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤ D) :
    (CochainComplex.Filtered.quasiIso _).IsInvertedBy F := fun _ _ f _ => by
  have := isIso_filtered f
  infer_instance

/-- The filtered reductions on `∅`. -/
def filteredReductionOf : AdicDerivedReduction.FilteredReduction Scheme.empty.{u} I where
  functor _ := Localization.lift (ComplementaryLemmas.filteredImage _ ⋙ _) (isInvertedBy_filtered _)
    (CochainComplex.Filtered.quasiIso _).Q
  counit _ := (Localization.fac _ (isInvertedBy_filtered _)
    (CochainComplex.Filtered.quasiIso _).Q).hom
  isLeftDerivedFunctor _ := Functor.isLeftDerivedFunctor_of_inverts
    (CochainComplex.Filtered.quasiIso _) _ (Localization.fac _ (isInvertedBy_filtered _)
      (CochainComplex.Filtered.quasiIso _).Q)

section Degenerate

variable {I} (ρ : AdicDerivedReduction Scheme.empty.{u} I)

/-- Degenerate case: every object of the 2-limit over `∅` lies in `D^b_c(∅, R)`.
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem mem_boundedConstructibleObjects (K : ρ.Limit) : ρ.boundedConstructibleObjects K := by
  refine ⟨fun _ => ⟨0, ?_⟩, ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, fun _ => isEtaleConstructible _⟩
  all_goals first
    | apply Triangulated.TStructure.isLE_of_isZero; apply isZero_derived
    | apply Triangulated.TStructure.isGE_of_isZero; apply isZero_derived

/-- Every object of `D^b_c(∅, R)` is zero (its identity is levelwise zero). -/
theorem isZero_boundedObj (K : ρ.BoundedConstructibleDerivedCategory) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  exact ρ.boundedConstructibleObjects.ι.map_injective
    (TowerPseudoLimit.Hom.ext (funext fun _ => (isZero_derived _).eq_of_src _ _))

/-- Degenerate case: all objects of `D^b_c(∅, R)` are isomorphic.
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem nonempty_iso_boundedObj (K L : ρ.BoundedConstructibleDerivedCategory) :
    Nonempty (K ≅ L) :=
  ⟨(isZero_boundedObj ρ K).iso (isZero_boundedObj ρ L)⟩

/-- Degenerate case: on `∅` every object of `D^b_c(∅, R)` lies in every aisle.
Catalogue: rt-con-truncation-functor. -/
theorem mem_aisleLE (n : ℤ) (K : ρ.BoundedConstructibleDerivedCategory) : ρ.aisleLE n K := by
  show DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) n
  apply Triangulated.TStructure.isLE_of_isZero
  apply isZero_derived

/-- Degenerate case: on `∅`, `τ≤n ≅ 𝟭`. Catalogue: rt-con-truncation-functor. -/
theorem nonempty_truncLE_iso (n : ℤ) [Coreflective (ρ.aisleLE n).ι] :
    Nonempty (ρ.truncLE n ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (fun K => (isZero_boundedObj ρ _).iso (isZero_boundedObj ρ K))
    fun _ => (isZero_boundedObj ρ _).eq_of_src _ _⟩

/-- Degenerate case: every object of the 2-limit of the `DF(∅, R/I^{n+1})` lies in
`DF^b_c(∅, R)`. Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem mem_filtered_boundedConstructibleObjects
    (φ : AdicDerivedReduction.FilteredReduction Scheme.empty.{u} I) :
    ∀ K, φ.boundedConstructibleObjects K := by
  intro K
  refine ⟨fun _ _ => ⟨0, ?_⟩, fun _ => ⟨⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩, fun _ => isEtaleConstructible _⟩⟩
  all_goals first
    | apply Triangulated.TStructure.isLE_of_isZero; apply isZero_derived
    | apply Triangulated.TStructure.isGE_of_isZero; apply isZero_derived

end Degenerate

/-- Degenerate witness: the derived reductions of `D(∅_et, ℤ/3^{n+1})` (every object zero). -/
def reduction : AdicDerivedReduction Scheme.empty.{0} (Ideal.span {(3 : ℤ)}) :=
  adicDerivedReductionOf _

/-- The derived categories of the étale `𝒪_E/3^{n+1}`-sheaves on `∅`, supplied
explicitly (the `Q̄_3` binder block below then needs no instance search through `𝒪_E`). -/
instance hasDerivedCategory_qlbar (E : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]))
    (n : ℕ) : HasDerivedCategory (Sheaf Scheme.empty.{0}.smallEtaleTopology
      (ModuleCat.{0} (adicCoeff (Ideal.span {((3 : ℕ) : integralClosure ℤ_[3] E)}) n))) :=
  HasDerivedCategory.standard _

/-- Degenerate witness: the zero `Q̄_3`-complex on `∅` (field `Q_3`, zero reductions). -/
def qlbar : @QlbarBoundedConstructibleComplex Scheme.empty.{0} 3 _
    (fun E n => hasDerivedCategory_qlbar E n) (fun _ => adicDerivedReductionOf _) where
  field := ⊥
  finiteDimensional :=
    Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; exact one_pos)
  obj := MorphismProperty.Q _ |>.obj (zeroBoundedObj _)

/-- Degenerate witness: the filtered reductions on `∅`. -/
def filtered : AdicDerivedReduction.FilteredReduction Scheme.empty.{0} (Ideal.span {(3 : ℤ)}) :=
  filteredReductionOf _

end AlgebraicGeometry.EmptyEtale

namespace AlgebraicGeometry.AdicF5

open Scheme

section General

variable (X : Scheme.{u}) {S T : Type u} [CommRing S] [CommRing T]

/-- Extension of scalars along a bijective ring map (an exact functor) sends
quasi-isomorphisms of complexes of étale sheaves to isomorphisms of the derived category. -/
theorem inverts_quasiIso (f : S →+* T) (hf : Function.Bijective f)
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} T))] :
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).IsInvertedBy
      ((Sheaf.composeAndSheafify X.smallEtaleTopology
        (ModuleCat.extendScalars.{u, u, u} f)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) := by
  have := ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars X f hf
  have : (Sheaf.composeAndSheafify X.smallEtaleTopology
      (ModuleCat.extendScalars.{u, u, u} f)).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  intro K L φ hφ
  have : QuasiIso φ := hφ
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _
    (HomologicalComplex.mem_quasiIso_iff _ |>.2 inferInstance)

end General

/-- A functor out of a derived category is additive if its composite with `Q` is
(`Q` is the quotient to the homotopy category, full and essentially surjective, followed by the
localisation `Qh`, which has a calculus of fractions). -/
theorem additive_of_Q_comp {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A]
    [Category B] [Preadditive B] (G : DerivedCategory A ⥤ B)
    [(DerivedCategory.Q ⋙ G).Additive] : G.Additive := by
  rw [Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.subcategoryAcyclic A).trW]
  have : (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙ G).Additive :=
    Functor.additive_of_iso (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A) G).symm
  exact Functor.additive_of_full_essSurj_comp (HomotopyCategory.quotient _ _) _

section Reduction

variable (X : Scheme.{u}) {R : Type u} [CommRing R] (I : Ideal R)
  [∀ n, HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))]
  (hI : ∀ n, Function.Bijective (adicTransition I n))

/-- When every transition `R/I^{n+2} → R/I^{n+1}` is bijective, the reductions
`- ⊗^L R/I^{n+1}` are the functors induced by (exact) extension of scalars on the derived
categories. See more: Deligne, Weil II, §1.1.2, p. 148. -/
def reductionOfBijective : AdicDerivedReduction X I where
  functor n := Localization.lift _ (inverts_quasiIso X _ (hI n)) DerivedCategory.Q
  counit n := (Localization.fac _ (inverts_quasiIso X _ (hI n)) DerivedCategory.Q).hom
  isLeftDerivedFunctor n := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso _ _) _ (Localization.fac _ (inverts_quasiIso X _ (hI n)) _)
  additive n := by
    have : (DerivedCategory.Q ⋙
        Localization.lift _ (inverts_quasiIso X _ (hI n)) DerivedCategory.Q).Additive :=
      Functor.additive_of_iso (Localization.fac _ (inverts_quasiIso X _ (hI n)) _).symm
    exact additive_of_Q_comp _

end Reduction

section FilteredReduction

variable (X : Scheme.{u}) {R : Type u} [CommRing R] (I : Ideal R)

/-- Extension of scalars of étale sheaves along `R/I^{n+2} → R/I^{n+1}`. -/
abbrev sheafExt (n : ℕ) :=
  Sheaf.composeAndSheafify X.smallEtaleTopology
    (ModuleCat.extendScalars.{u, u, u} (adicTransition I n))

variable (hI : ∀ n, Function.Bijective (adicTransition I n))

/-- When every transition `R/I^{n+2} → R/I^{n+1}` is bijective, the filtered reductions are
induced by the exact extension of scalars. See more: Deligne, Weil II, §1.1.2 d), p. 149. -/
def filteredReductionOfBijective : AdicDerivedReduction.FilteredReduction X I where
  functor n :=
    have := ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars X _ (hI n)
    have := ComplementaryLemmas.FilteredImage.additive_extendScalars X (adicTransition I n)
    ComplementaryLemmas.FilteredImage.derived (sheafExt X I n)
  counit n :=
    have := ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars X _ (hI n)
    have := ComplementaryLemmas.FilteredImage.additive_extendScalars X (adicTransition I n)
    (ComplementaryLemmas.FilteredImage.derivedFac (sheafExt X I n)).hom
  isLeftDerivedFunctor n :=
    have := ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars X _ (hI n)
    have := ComplementaryLemmas.FilteredImage.additive_extendScalars X (adicTransition I n)
    ComplementaryLemmas.FilteredImage.isLeftDerivedFunctor_derived (sheafExt X I n)

variable [∀ n, HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (adicCoeff I n)))]

/-- The reduction `reductionOfBijective`, restricted to complexes. -/
def redFac (n : ℕ) :
    DerivedCategory.Q ⋙ (reductionOfBijective X I hI).functor n ≅
      (sheafExt X I n).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

end FilteredReduction

section Concrete

/-- If `I^{n+1} ≤ I^{n+2}` for all `n`, every transition `R/I^{n+2} → R/I^{n+1}` is
bijective. -/
theorem bijective_adicTransition_of_le {R : Type u} [CommRing R] (I : Ideal R)
    (h : ∀ n : ℕ, I ^ (n + 1) ≤ I ^ (n + 2)) (n : ℕ) :
    Function.Bijective (adicTransition I n) := by
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [adicTransition, Ideal.Quotient.factor_mk] at hab
    rw [Ideal.Quotient.eq] at hab ⊢
    exact h n hab
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.factor_mk _ _⟩

/-- The ideal `(3)` of `ℤ/3` is zero. -/
theorem span_three_eq_bot : Ideal.span {(3 : ZMod 3)} = ⊥ :=
  Ideal.span_singleton_eq_bot.2 (by decide)

/-- For `R = ℤ/3`, `I = (3)`, every transition is bijective (`R/I^{n+1} = 𝔽₃`). -/
theorem bijective_adicTransition_three (n : ℕ) :
    Function.Bijective (adicTransition (Ideal.span {(3 : ZMod 3)}) n) :=
  bijective_adicTransition_of_le _ (fun n => by
    simp only [span_three_eq_bot, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, Submodule.bot_pow, OfNat.ofNat_ne_zero, Std.le_refl]) n

/-- The derived categories of étale sheaves of modules on `Spec 𝔽₅`. -/
instance hasDerivedCategory_specF5 (Λ : Type) [CommRing Λ] :
    HasDerivedCategory
      (Sheaf (Spec (CommRingCat.of (ZMod 5))).smallEtaleTopology (ModuleCat.{0} Λ)) :=
  HasDerivedCategory.standard _

/-- The reductions `- ⊗^L R/I^{n+1} : D(X_et, R/I^{n+2}) ⥤ D(X_et, R/I^{n+1})` for
`X = Spec 𝔽₅`, `R = ℤ/3`, `I = (3)` (Deligne's torsion coefficients, `ℓ = 3 ≠ p = 5`; every level
is `𝔽₃`, so `D^b_c(X, R) = D^b_c(X, 𝔽₃)`): the functors induced on derived categories by the
exact extension of scalars, with the left-derived-functor law proved. Degenerate (`I = ⊥`,
identity reductions).
See more: Deligne, Weil II, §1.1.2, p. 148.
Catalogue: rt-con-bounded-constructible-derived-category. -/
def reductionSpecF5 :
    AdicDerivedReduction (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) :=
  reductionOfBijective _ _ bijective_adicTransition_three

/-- The filtered reductions `DF(X, R/I^{n+2}) ⥤ DF(X, R/I^{n+1})` for `X = Spec 𝔽₅`, `R = ℤ/3`,
`I = (3)`: levelwise extension of scalars of finitely filtered complexes. Degenerate (`I = ⊥`).
See more: Deligne, Weil II, §1.1.2 d), p. 149.
Catalogue: rt-con-derived-category-filtered-complexes. -/
def filteredReductionSpecF5 : AdicDerivedReduction.FilteredReduction
    (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) :=
  filteredReductionOfBijective _ _ bijective_adicTransition_three

end Concrete

end AlgebraicGeometry.AdicF5

namespace AlgebraicGeometry.AdicF5

/-- `3 = 0` in every quotient ring of `ℤ/3`. -/
theorem natCast_three_eq_zero_quotient (J : Ideal (ZMod 3)) : ((3 : ℕ) : ZMod 3 ⧸ J) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk J) 3, ZMod.natCast_self, map_zero]

/-- If `(k : Λ) = 0`, then `k • 𝟙 F = 0` for every sheaf of `Λ`-modules `F`. -/
theorem nsmul_id_sheaf_eq_zero {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {Λ : Type w} [CommRing Λ] (k : ℕ) (hk : (k : Λ) = 0) (F : Sheaf J (ModuleCat.{w} Λ)) :
    k • 𝟙 F = 0 := by
  refine (sheafToPresheaf J _).map_injective ?_
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  rw [NatTrans.app_nsmul, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_nsmul,
    ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul Λ, hk, zero_smul]

/-- If `(k : Λ) = 0`, then `k • 𝟙 M = 0` for every `M ∈ D(X_et, Λ)`. -/
theorem nsmul_id_derived_eq_zero (X : Scheme.{u}) {Λ : Type u} [CommRing Λ]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] (k : ℕ)
    (hk : (k : Λ) = 0) (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    k • 𝟙 M = 0 := by
  let e := DerivedCategory.Q.objObjPreimageIso M
  have h : k • 𝟙 (DerivedCategory.Q.objPreimage M) = 0 := by
    ext i : 1
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f, HomologicalComplex.zero_f,
      nsmul_id_sheaf_eq_zero _ k hk]
  calc k • 𝟙 M = e.inv ≫ (k • 𝟙 (DerivedCategory.Q.obj _)) ≫ e.hom := by
        rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, e.inv_hom_id]
    _ = 0 := by
        rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero, zero_comp,
          comp_zero]

/-- A localisation of a preadditive category at a class containing every zero endomorphism has
at most one morphism between any two objects: any two parallel morphisms are equal (every
morphism is the image of `0`). -/
theorem subsingleton_hom_localization {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    (W : MorphismProperty C) (hW : ∀ X : C, W (0 : X ⟶ X)) {X Y : W.Localization}
    (f g : X ⟶ Y) : f = g := by
  have key (X : C) : W.Q.map (0 : X ⟶ X) = 𝟙 _ := by
    have := Localization.inverts W.Q W _ (hW X)
    rw [← cancel_epi (W.Q.map (0 : X ⟶ X)), ← Functor.map_comp, zero_comp, Category.comp_id]
  let P : MorphismProperty W.Localization := fun X Y g => g = W.Q.map (0 : X.as.obj ⟶ Y.as.obj)
  have : P.IsStableUnderComposition := ⟨fun {X Y Z} f g (hf : f = _) (hg : g = _) => by
    show f ≫ g = W.Q.map (0 : X.as.obj ⟶ Z.as.obj)
    rw [hf, hg]
    exact (W.Q.map_comp (0 : X.as.obj ⟶ Y.as.obj) (0 : Y.as.obj ⟶ Z.as.obj)).symm.trans
      (congrArg W.Q.map zero_comp)⟩
  have hP : P = ⊤ := Localization.Construction.morphismProperty_eq_top' P
    (fun X Y f => show W.Q.map f = W.Q.map (0 : X ⟶ Y) by
      rw [← Category.id_comp (W.Q.map f), ← key, ← Functor.map_comp, zero_comp])
    (fun X Y e (he : e.hom = _) => show e.inv = W.Q.map (0 : Y.as.obj ⟶ X.as.obj) by
      have h : e.hom ≫ W.Q.map (0 : Y.as.obj ⟶ X.as.obj) = 𝟙 X := by
        rw [he]
        exact (W.Q.map_comp (0 : X.as.obj ⟶ Y.as.obj) (0 : Y.as.obj ⟶ X.as.obj)).symm.trans
          ((congrArg W.Q.map zero_comp).trans (key _))
      have h₁ : e.inv = e.inv ≫ e.hom ≫ W.Q.map (0 : Y.as.obj ⟶ X.as.obj) := by
        rw [h]
        exact (Category.comp_id _).symm
      have h₂ : e.inv ≫ e.hom ≫ W.Q.map (0 : Y.as.obj ⟶ X.as.obj) = W.Q.map 0 := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ W.Q.map (0 : Y.as.obj ⟶ X.as.obj)) e.inv_hom_id).trans
            (Category.id_comp _))
      exact h₁.trans h₂)
  have hall {X Y : W.Localization} (f : X ⟶ Y) : P f := by
    rw [hP]; exact MorphismProperty.top_apply f
  exact (hall f).trans (hall g).symm

/-- A localisation of a preadditive category at a class containing every zero endomorphism has
only zero objects. -/
theorem isZero_localization {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    (W : MorphismProperty C) (hW : ∀ X : C, W (0 : X ⟶ X)) (X : W.Localization) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨W.Q.map (0 : X.as.obj ⟶ Y.as.obj)⟩,
      fun _ => subsingleton_hom_localization W hW _ _⟩⟩,
    fun Y => ⟨⟨⟨W.Q.map (0 : Y.as.obj ⟶ X.as.obj)⟩,
      fun _ => subsingleton_hom_localization W hW _ _⟩⟩⟩

/-- A full subcategory `P` is coreflective as soon as every `X` has a universal arrow
`Y X ⟶ X` from an object of `P` (composition with it is bijective on maps out of `P`). -/
@[instance_reducible]
def coreflectiveOfBijective {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty C)
    (Y : C → C) (hY : ∀ X, P (Y X)) (f : ∀ X, Y X ⟶ X)
    (h : ∀ X Z, P Z → Function.Bijective fun g : Z ⟶ Y X => g ≫ f X) : Coreflective P.ι :=
  let e : ∀ (A : P.FullSubcategory) (X : C), (P.ι.obj A ⟶ X) ≃ (A ⟶ ⟨Y X, hY X⟩) :=
    fun A X => (Equiv.ofBijective _ (h X A.obj A.property)).symm.trans
      (P.fullyFaithfulι.homEquiv (X := A) (Y := ⟨Y X, hY X⟩)).symm
  have he : ∀ A' A X (u : A' ⟶ A) (g : P.ι.obj A ⟶ X),
      e A' X (P.ι.map u ≫ g) = u ≫ e A X g := by
    intro A' A X u g
    refine (e A' X).symm.injective ?_
    simp only [e, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.ofBijective_apply]
    have key : ∀ (Z : C) (hZ : P Z) (x : Z ⟶ X),
        (Equiv.ofBijective _ (h X Z hZ)).symm x ≫ f X = x :=
      fun Z hZ x => (Equiv.ofBijective _ (h X Z hZ)).apply_symm_apply x
    rw [Equiv.apply_symm_apply, Functor.FullyFaithful.homEquiv_apply, Functor.map_comp,
      Category.assoc, key _ A'.property]
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ f X)
      (P.fullyFaithfulι.map_preimage _)).trans (key _ A.property g)).symm
  { R := Adjunction.rightAdjointOfEquiv e he
    adj := Adjunction.adjunctionOfEquivRight e he }

section TExact

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  (G : A ⥤ B) [G.Additive] [G.Faithful] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact faithful functor preserves and reflects exactness of a complex at `i`. -/
theorem exactAt_mapHomologicalComplex_iff (K : CochainComplex A ℤ) (i : ℤ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt i ↔ K.ExactAt i :=
  ShortComplex.exact_map_iff_of_faithful (K.sc i) G

variable [HasDerivedCategory A] [HasDerivedCategory B] {G}
  {Φ : DerivedCategory A ⥤ DerivedCategory B}
  (e : DerivedCategory.Q ⋙ Φ ≅ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

include e in
/-- A functor on derived categories induced by an exact faithful functor preserves and reflects
`D^{≤n}`. -/
theorem isLE_obj_iff (X : DerivedCategory A) (n : ℤ) :
    DerivedCategory.TStructure.t.IsLE (Φ.obj X) n ↔ DerivedCategory.TStructure.t.IsLE X n := by
  have e₁ := Φ.mapIso (DerivedCategory.Q.objObjPreimageIso X).symm ≪≫
    e.app (DerivedCategory.Q.objPreimage X)
  have e₂ := DerivedCategory.Q.objObjPreimageIso X
  have key : CochainComplex.IsLE ((G.mapHomologicalComplex _).obj
      (DerivedCategory.Q.objPreimage X)) n ↔ (DerivedCategory.Q.objPreimage X).IsLE n := by
    simp only [CochainComplex.isLE_iff, exactAt_mapHomologicalComplex_iff]
  constructor
  · intro h
    have := DerivedCategory.TStructure.t.isLE_of_iso e₁ n
    have := (DerivedCategory.isLE_Q_obj_iff _ n).2
      (key.1 ((DerivedCategory.isLE_Q_obj_iff _ n).1 this))
    exact DerivedCategory.TStructure.t.isLE_of_iso e₂ n
  · intro h
    have := DerivedCategory.TStructure.t.isLE_of_iso e₂.symm n
    have : DerivedCategory.TStructure.t.IsLE ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).obj (DerivedCategory.Q.objPreimage X)) n :=
      (DerivedCategory.isLE_Q_obj_iff _ n).2 (key.2 ((DerivedCategory.isLE_Q_obj_iff _ n).1 this))
    exact DerivedCategory.TStructure.t.isLE_of_iso e₁.symm n

include e in
/-- A functor on derived categories induced by an exact faithful functor preserves and reflects
`D^{≥n}`. -/
theorem isGE_obj_iff (X : DerivedCategory A) (n : ℤ) :
    DerivedCategory.TStructure.t.IsGE (Φ.obj X) n ↔ DerivedCategory.TStructure.t.IsGE X n := by
  have e₁ := Φ.mapIso (DerivedCategory.Q.objObjPreimageIso X).symm ≪≫
    e.app (DerivedCategory.Q.objPreimage X)
  have e₂ := DerivedCategory.Q.objObjPreimageIso X
  have key : CochainComplex.IsGE ((G.mapHomologicalComplex _).obj
      (DerivedCategory.Q.objPreimage X)) n ↔ (DerivedCategory.Q.objPreimage X).IsGE n := by
    simp only [CochainComplex.isGE_iff, exactAt_mapHomologicalComplex_iff]
  constructor
  · intro h
    have := DerivedCategory.TStructure.t.isGE_of_iso e₁ n
    have := (DerivedCategory.isGE_Q_obj_iff _ n).2
      (key.1 ((DerivedCategory.isGE_Q_obj_iff _ n).1 this))
    exact DerivedCategory.TStructure.t.isGE_of_iso e₂ n
  · intro h
    have := DerivedCategory.TStructure.t.isGE_of_iso e₂.symm n
    have : DerivedCategory.TStructure.t.IsGE ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).obj (DerivedCategory.Q.objPreimage X)) n :=
      (DerivedCategory.isGE_Q_obj_iff _ n).2 (key.2 ((DerivedCategory.isGE_Q_obj_iff _ n).1 this))
    exact DerivedCategory.TStructure.t.isGE_of_iso e₁.symm n

end TExact

/-- `Hⁱ(τ≤n X) ⟶ Hⁱ(X)` is an isomorphism for `i ≤ n` (homology sequence of the triangle
`τ≤n X ⟶ X ⟶ τ>n X`, whose third term has no cohomology in degrees `≤ n`). -/
theorem isIso_homology_truncLEι {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (X : DerivedCategory A) (n i : ℤ) (hi : i ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGT_distinguished n X
  have h₃ (j : ℤ) (hj : j < n + 1) : IsZero ((DerivedCategory.homologyFunctor A j).obj
      ((DerivedCategory.TStructure.t.truncGT n).obj X)) :=
    DerivedCategory.isZero_of_isGE _ (n + 1) j hj
  have : Epi ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
      ((h₃ i (by omega)).eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i (by omega)).2
      ((h₃ (i - 1) (by omega)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

set_option backward.isDefEq.respectTransparency.types false in
/-- Étale constructibility is invariant under isomorphism of sheaves (precompose the inverse-image
datum with the isomorphism). -/
theorem isEtaleConstructible_of_iso {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (e : F ≅ F')
    (hF : Scheme.IsEtaleConstructible F) : Scheme.IsEtaleConstructible F' := by
  obtain ⟨S, hS⟩ := hF
  refine ⟨S, fun t => ?_⟩
  obtain ⟨G, η, hη, hG⟩ := hS t
  refine ⟨G, e.inv.hom ≫ η, fun H => ?_, hG⟩
  have : (fun g : G ⟶ H => (e.inv.hom ≫ η) ≫ Functor.whiskerLeft _ g.hom) =
      (fun x => e.inv.hom ≫ x) ∘ fun g : G ⟶ H => η ≫ Functor.whiskerLeft _ g.hom := by
    funext g
    simp only [Function.comp_apply, Category.assoc]
  rw [this]
  refine Function.Bijective.comp ?_ (hη H)
  exact ⟨fun a b h => (cancel_epi ((sheafToPresheaf _ _).mapIso e).inv).1 h,
    fun b => ⟨e.hom.hom ≫ b, ((sheafToPresheaf _ _).mapIso e).inv_hom_id_assoc b⟩⟩

section MapDerived

variable (n : ℕ)

/-- At `Spec 𝔽₅`, `sheafExt` (extension of scalars along a ring isomorphism) is an
equivalence. -/
instance isEquivalence_sheafExtSpecF5 :
    (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n).IsEquivalence :=
  ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars _ _ (bijective_adicTransition_three n)

/-- At `Spec 𝔽₅`, `sheafExt` is additive. -/
instance additive_sheafExtSpecF5 :
    (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n).Additive :=
  ComplementaryLemmas.FilteredImage.additive_extendScalars _ _

/-- The reduction `reductionSpecF5.functor n` is Mathlib's `Functor.mapDerivedCategory` of
the exact equivalence `sheafExt`: both are left derived functors of `sheafExt` (the second through
`mapDerivedCategoryFactors`), so `Functor.leftDerivedUnique` identifies them. -/
def functorIsoMapDerivedCategory :
    reductionSpecF5.functor n ≅
      (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n
        ).mapDerivedCategory :=
  have := reductionSpecF5.isLeftDerivedFunctor n
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n
      ).mapDerivedCategoryFactors
  Functor.leftDerivedUnique _ _ (reductionSpecF5.counit n)
    (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n
      ).mapDerivedCategoryFactors.hom (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

end MapDerived

section TruncF5

open DerivedCategory.TStructure (t)

set_option quotPrecheck false in
/-- The derived category of level `k` at `X = Spec 𝔽₅`, `R = ℤ/3`, `I = (3)`. -/
local notation "D₅" k => DerivedCategory (Sheaf (Spec (CommRingCat.of (ZMod 5))).smallEtaleTopology
  (ModuleCat.{0} (Scheme.adicCoeff (Ideal.span {(3 : ZMod 3)}) k)))

variable (k : ℕ)

/-- The reductions at `Spec 𝔽₅` preserve and reflect `D^{≤m}`. -/
theorem isLE_functor_obj_iff_specF5 (X : D₅ (k + 1)) (m : ℤ) :
    t.IsLE ((reductionSpecF5.functor k).obj X) m ↔ t.IsLE X m :=
  isLE_obj_iff (redFac _ _ bijective_adicTransition_three k) X m

/-- `mapDerivedCategory` of `sheafExt` preserves and reflects `D^{≥m}`. -/
theorem isGE_mapDerivedCategory_obj_iff_specF5 (X : D₅ (k + 1)) (m : ℤ) :
    t.IsGE ((sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) k
      ).mapDerivedCategory.obj X) m ↔ t.IsGE X m :=
  isGE_obj_iff (Functor.mapDerivedCategoryFactors _) X m

/-- The reduction of `τ≤n X` lies in `D^{≤n}`. -/
instance isLE_functor_obj_truncLE_specF5 (n : ℤ) (X : D₅ (k + 1)) :
    t.IsLE ((reductionSpecF5.functor k).obj ((t.truncLE n).obj X)) n :=
  (isLE_functor_obj_iff_specF5 k _ n).2 inferInstance

/-- The reductions at `Spec 𝔽₅` commute with `τ≤n`: the comparison
`ρ(τ≤n X) ⟶ τ≤n(ρ X)` is an isomorphism (through `mapDerivedCategory`, a triangulated functor
that sends the triangle `τ≤n X ⟶ X ⟶ τ>n X` to one with third term in `D^{≥n+1}`). -/
theorem isIso_liftTruncLE_specF5 (n : ℤ) (X : D₅ (k + 1)) :
    IsIso (t.liftTruncLE ((reductionSpecF5.functor k).map ((t.truncLEι n).app X)) n) := by
  have hΨ : IsIso ((t.truncLE n).map ((sheafExt (Spec (CommRingCat.of (ZMod 5)))
      (Ideal.span {(3 : ZMod 3)}) k).mapDerivedCategory.map ((t.truncLEι n).app X))) :=
    t.isIso₁_truncLE_map_of_isGE _ (Functor.map_distinguished _ _
      (t.triangleLEGT_distinguished n X)) n (n + 1) rfl
      ((isGE_mapDerivedCategory_obj_iff_specF5 k _ _).2
        (show t.IsGE ((t.truncGT n).obj X) (n + 1) from inferInstance))
  have hF : IsIso ((t.truncLE n).map
      ((reductionSpecF5.functor k).map ((t.truncLEι n).app X))) := by
    rw [← NatIso.naturality_2 (functorIsoMapDerivedCategory k), Functor.map_comp,
      Functor.map_comp]
    infer_instance
  have : t.liftTruncLE ((reductionSpecF5.functor k).map ((t.truncLEι n).app X)) n =
      inv ((t.truncLEι n).app _) ≫
        (t.truncLE n).map ((reductionSpecF5.functor k).map ((t.truncLEι n).app X)) := by
    apply t.to_truncLE_obj_ext
    rw [t.liftTruncLE_ι, Category.assoc, (t.truncLEι n).naturality, IsIso.inv_hom_id_assoc]
    rfl
  rw [this]
  infer_instance

variable (n : ℤ)

/-- The transition isomorphisms of the levelwise truncation `τ≤n` of a system. -/
def truncLimitIso (K : reductionSpecF5.Limit) :
    (reductionSpecF5.functor k).obj ((t.truncLE n).obj (K.obj (k + 1))) ≅
      (t.truncLE n).obj (K.obj k) :=
  @asIso _ _ _ _ _ (isIso_liftTruncLE_specF5 k n _) ≪≫ (t.truncLE n).mapIso (K.iso k)

/-- The transition isomorphisms of `(τ≤n Kₖ)ₖ` are compatible with `τ≤n Kₖ ⟶ Kₖ`. -/
@[reassoc]
theorem truncLimitIso_hom_ι (K : reductionSpecF5.Limit) :
    (truncLimitIso k n K).hom ≫ (t.truncLEι n).app (K.obj k) =
      (reductionSpecF5.functor k).map ((t.truncLEι n).app (K.obj (k + 1))) ≫ (K.iso k).hom := by
  simp only [truncLimitIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [(t.truncLEι n).naturality, t.liftTruncLE_ι_assoc]
  rfl

/-- The levelwise truncation `(τ≤n Kₖ)ₖ` of a system, an object of the 2-limit. -/
def truncLimit (K : reductionSpecF5.Limit) : reductionSpecF5.Limit where
  obj k := (t.truncLE n).obj (K.obj k)
  iso k := truncLimitIso k n K

/-- The levelwise counit `τ≤n Kₖ ⟶ Kₖ`. -/
def truncLimitι (K : reductionSpecF5.Limit) : truncLimit n K ⟶ K :=
  TowerPseudoLimit.Hom.mk (fun k => (t.truncLEι n).app (K.obj k)) fun k =>
    (truncLimitIso_hom_ι k n K).symm

/-- A map from a system whose levels all lie in `D^{≤n}` lifts through `τ≤n`. -/
def truncLimitLift {Z K : reductionSpecF5.Limit} (hZ : ∀ k, t.IsLE (Z.obj k) n) (h : Z ⟶ K) :
    Z ⟶ truncLimit n K :=
  TowerPseudoLimit.Hom.mk (fun k => haveI := hZ k; t.liftTruncLE (h.app k) n) fun k => by
    have := hZ k
    have : t.IsLE ((reductionSpecF5.functor k).obj (Z.obj (k + 1))) n :=
      t.isLE_of_iso (Z.iso k).symm n
    have key : (reductionSpecF5.functor k).map (t.liftTruncLE (h.app (k + 1)) n) ≫
        (truncLimitIso k n K).hom = (Z.iso k).hom ≫ t.liftTruncLE (h.app k) n := by
      refine t.to_truncLE_obj_ext ?_
      rw [Category.assoc, truncLimitIso_hom_ι, ← Functor.map_comp_assoc, t.liftTruncLE_ι,
        Category.assoc, t.liftTruncLE_ι]
      exact h.comm k
    exact key

/-- The lift of `truncLimitLift` composed with the counit is the original map. -/
@[reassoc (attr := simp)]
theorem truncLimitLift_ι {Z K : reductionSpecF5.Limit} (hZ : ∀ k, t.IsLE (Z.obj k) n)
    (h : Z ⟶ K) : truncLimitLift n hZ h ≫ truncLimitι n K = h :=
  TowerPseudoLimit.Hom.ext (funext fun k => haveI := hZ k; t.liftTruncLE_ι (h.app k) n)

/-- An object of the aisle has every level in `D^{≤n}` (the reductions reflect it). -/
theorem isLE_obj_of_aisleLE (Z : reductionSpecF5.BoundedConstructibleDerivedCategory)
    (hZ : reductionSpecF5.aisleLE n Z) (k : ℕ) : t.IsLE (Z.obj.obj k) n := by
  induction k with
  | zero => exact hZ
  | succ k ih =>
    have := t.isLE_of_iso (Z.obj.iso k).symm n
    exact (isLE_functor_obj_iff_specF5 k _ n).1 this

/-- `(τ≤n Kₖ)ₖ` lies in `D^b_c(Spec 𝔽₅, ℤ/3)`: every level is in `D^{≤n}`, level `0` is
bounded, and `Hⁱ(τ≤n K₀)` is `Hⁱ(K₀)` for `i ≤ n` and a zero sheaf isomorphic to `Hⁱ(K₀)` for
`i ≫ 0` otherwise, constructible in both cases. -/
theorem boundedConstructibleObjects_truncLimit
    (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    reductionSpecF5.boundedConstructibleObjects (truncLimit n K.obj) := by
  obtain ⟨-, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := K.property
  refine ⟨fun k => ⟨n, (inferInstance : t.IsLE ((t.truncLE n).obj (K.obj.obj k)) n)⟩,
    ⟨⟨a, ?_⟩, ⟨n, (inferInstance : t.IsLE ((t.truncLE n).obj (K.obj.obj 0)) n)⟩⟩, fun i => ?_⟩
  · exact (inferInstance : t.IsGE ((t.truncLE n).obj (K.obj.obj 0)) a)
  · by_cases hi : i ≤ n
    · have := isIso_homology_truncLEι (K.obj.obj 0) n i hi
      exact isEtaleConstructible_of_iso
        (asIso ((DerivedCategory.homologyFunctor _ i).map ((t.truncLEι n).app _))).symm (hc i)
    · refine isEtaleConstructible_of_iso (IsZero.iso ?_ ?_) (hc (max i (b + 1)))
      · exact DerivedCategory.isZero_of_isLE _ b _ (by omega)
      · exact DerivedCategory.isZero_of_isLE ((t.truncLE n).obj (K.obj.obj 0)) n i (by omega)

/-- `τ≤n` exists on `D^b_c(Spec 𝔽₅, ℤ/3)`: the levelwise truncation `(τ≤n Kₖ)ₖ` is the coreflection
of `K` onto `aisleLE n` (maps from the aisle into `K` lift uniquely through `τ≤n Kₖ ⟶ Kₖ`,
levelwise by `liftTruncLE`). This discharges the hypothesis of `truncLE` at a non-empty scheme.
Catalogue: rt-con-truncation-functor. -/
instance coreflective_aisleLE_specF5 : Coreflective (reductionSpecF5.aisleLE n).ι :=
  coreflectiveOfBijective _
    (fun K => ⟨truncLimit n K.obj, boundedConstructibleObjects_truncLimit n K⟩)
    (fun K => (inferInstance : t.IsLE ((t.truncLE n).obj (K.obj.obj 0)) n))
    (fun K => ObjectProperty.homMk (truncLimitι n K.obj)) fun K Z hZ => by
      have hZk := isLE_obj_of_aisleLE n Z hZ
      refine ⟨fun g g' h => ?_, fun h => ?_⟩
      · refine ObjectProperty.hom_ext _ (TowerPseudoLimit.Hom.ext (funext fun k => ?_))
        have hk := congrArg (fun f => f.hom.app k) h
        have := hZk k
        exact t.to_truncLE_obj_ext hk
      · exact ⟨ObjectProperty.homMk (truncLimitLift n hZk h.hom),
          ObjectProperty.hom_ext _ (truncLimitLift_ι n hZk h.hom)⟩

/-- The counit of `τ≤n` at `Spec 𝔽₅` is the levelwise `τ≤n Kₖ ⟶ Kₖ`. -/
theorem truncLE_counit_app_hom_specF5 (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    ((coreflectorAdjunction (reductionSpecF5.aisleLE n).ι).counit.app K).hom =
      truncLimitι n K.obj := by
  change 𝟙 _ ≫ truncLimitι n K.obj = _
  exact Category.id_comp _

end TruncF5

/-- On `Spec 𝔽₅` with `R = ℤ/3`, `I = (3)`, the cohomology sheaves of `K ⊗^L R/I` vanish outside a
finite range for every `K ∈ D^b_c(X, R)`. Catalogue: rt-con-bounded-constructible-derived-category.
-/
theorem exists_isZero_homology_levelZero_specF5
    (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (K.obj.obj 0)) := by
  obtain ⟨-, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property
  refine ⟨a, b, fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha)
  · exact DerivedCategory.isZero_of_isLE _ b i hi (hX := hb)

/-- `R = ℤ/3` is `3`-torsion, so `3 • 𝟙 K = 0` for every `K ∈ D^b_c(Spec 𝔽₅, ℤ/3)`
(levelwise, every coefficient ring `R/I^{n+1}` has `3 = 0`).
Catalogue: rt-con-category-d-b-c. -/
theorem three_nsmul_id_boundedObj (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    3 • 𝟙 K = 0 := by
  refine reductionSpecF5.boundedConstructibleObjects.ι.map_injective ?_
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  exact TowerPseudoLimit.Hom.ext (funext fun n =>
    nsmul_id_derived_eq_zero _ 3 (natCast_three_eq_zero_quotient _) _)

/-- `D^b_c(X, E)` at `ρ = reductionSpecF5` (`R = ℤ/3`, `I = (3)`) and `ℓ = 3` is zero:
`E = R[1/3] = 0`, since `3 • 𝟙 = 0` is a `3`-isogeny and becomes invertible.
Catalogue: rt-con-category-d-b-c. -/
theorem isZero_eBoundedConstructibleDerivedCategory_three
    (K : reductionSpecF5.EBoundedConstructibleDerivedCategory 3) : IsZero K :=
  isZero_localization _ (fun K => ⟨𝟙 K, 1,
    by rw [zero_comp, pow_one, three_nsmul_id_boundedObj],
    by rw [comp_zero, pow_one, three_nsmul_id_boundedObj]⟩) K

/-- `D^b_c(X, E)` at `ρ = reductionSpecF5` and `ℓ = 1` is `D^b_c(X, R)` itself: the `1`-isogenies
are isomorphisms, so the localisation functor is an equivalence.
Catalogue: rt-con-category-d-b-c. -/
theorem isEquivalence_Q_eBoundedConstructibleDerivedCategory_one :
    (MorphismProperty.Q _ :
      _ ⥤ reductionSpecF5.EBoundedConstructibleDerivedCategory 1).IsEquivalence := by
  have hW : MorphismProperty.isogenies reductionSpecF5.BoundedConstructibleDerivedCategory 1 ≤
      MorphismProperty.isomorphisms _ := by
    rintro _ _ f ⟨g, k, h₁, h₂⟩
    rw [one_pow, one_smul] at h₁ h₂
    exact ⟨g, h₁, h₂⟩
  have := Functor.IsLocalization.for_id _ hW
  exact Functor.isEquivalence_of_iso
    (Localization.compUniqFunctor (𝟭 _) (MorphismProperty.Q _) (MorphismProperty.isogenies _ 1))

/-- The aisle on `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`) in homological form: `K ∈ aisleLE n` iff the
cohomology sheaves of `K ⊗^L R/I` vanish above `n`. Catalogue: rt-con-truncation-functor. -/
theorem mem_aisleLE_iff_specF5 (n : ℤ) (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    reductionSpecF5.aisleLE n K ↔
      ∀ i : ℤ, n < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj (K.obj.obj 0)) :=
  DerivedCategory.isLE_iff _ n

/-- The aisles on `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`) increase with `n`.
Catalogue: rt-con-truncation-functor. -/
theorem aisleLE_le_succ_specF5 (n : ℤ) :
    reductionSpecF5.aisleLE n ≤ reductionSpecF5.aisleLE (n + 1) := by
  intro K hK
  have : DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) n := hK
  show DerivedCategory.TStructure.t.IsLE (K.obj.obj 0) (n + 1)
  exact DerivedCategory.TStructure.t.isLE_of_le _ n (n + 1)

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), for `K ∈ DF^b_c(X, R)` and every `p`, the cohomology of
`Gr^p(K ⊗^L R/I)` vanishes outside a finite range.
Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem exists_isZero_homology_gr_specF5
    (K : filteredReductionSpecF5.BoundedConstructibleDerivedCategory) (p : ℤ) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((FilteredDerivedCategory.gr p).obj (K.obj.obj 0))) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property.2 p
  refine ⟨a, b, fun i hi => ?_⟩
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha)
  · exact DerivedCategory.isZero_of_isLE _ b i hi (hX := hb)

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), `Gr^p` commutes with the reductions.
Catalogue: rt-con-derived-category-filtered-complexes. -/
def grIsoSpecF5 (n : ℕ) (p : ℤ) :
    filteredReductionSpecF5.functor n ⋙ FilteredDerivedCategory.gr p ≅
      FilteredDerivedCategory.gr p ⋙ reductionSpecF5.functor n :=
  ComplementaryLemmas.FilteredImage.derivedGrIso
      (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n) p ≪≫
    Functor.isoWhiskerLeft _ (functorIsoMapDerivedCategory n).symm

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), each `Gr^p` of an object of `DF^b_c(X, R)` is an object
of `D^b_c(X, R)`. Catalogue: rt-con-derived-category-filtered-complexes. -/
theorem exists_gr_boundedConstructible_specF5
    (K : filteredReductionSpecF5.BoundedConstructibleDerivedCategory) (p : ℤ) :
    ∃ L : reductionSpecF5.BoundedConstructibleDerivedCategory, ∀ n,
      Nonempty (L.obj.obj n ≅ (FilteredDerivedCategory.gr p).obj (K.obj.obj n)) :=
  Scheme.AdicDerivedReduction.exists_gr_boundedConstructible _ _ p (fun n => grIsoSpecF5 n p) K

/-- The derived reductions at the fixed parameter `X = Spec 𝔽₅`, `R = ℤ/3`, `I = (3)` are unique up
to isomorphism: every reduction datum `ρ'` has `ρ'.functor n ≅ reductionSpecF5.functor n` (both are
left derived functors of `sheafExt`). Not vacuous: `reductionSpecF5` inhabits the type.
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem nonempty_functor_iso_reductionSpecF5
    (ρ' : Scheme.AdicDerivedReduction (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}))
    (n : ℕ) : Nonempty (ρ'.functor n ≅ reductionSpecF5.functor n) := by
  have := ρ'.isLeftDerivedFunctor n
  have := reductionSpecF5.isLeftDerivedFunctor n
  exact ⟨Functor.leftDerivedUnique _ _ (ρ'.counit n) (reductionSpecF5.counit n)
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))⟩

/-- At `X = Spec 𝔽₅`, `R = ℤ/3`, `I = (3)` the reduction `- ⊗^L R/I^{n+1}` is Mathlib's
`Functor.mapDerivedCategory` of the exact equivalence `sheafExt` (an independent construction of
the functor induced on derived categories): the law `IsLeftDerivedFunctor` pins it.
Catalogue: rt-con-bounded-constructible-derived-category. -/
theorem nonempty_functor_iso_mapDerivedCategory_specF5 (n : ℕ) :
    Nonempty (reductionSpecF5.functor n ≅
      (sheafExt (Spec (CommRingCat.of (ZMod 5))) (Ideal.span {(3 : ZMod 3)}) n
        ).mapDerivedCategory) :=
  ⟨functorIsoMapDerivedCategory n⟩

section TruncF5Vetted

open DerivedCategory.TStructure (t)

variable (n : ℤ)

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), `τ≤n K` lies in the aisle.
Catalogue: rt-con-truncation-functor. -/
theorem aisleLE_truncLE_specF5 (K : reductionSpecF5.BoundedConstructibleDerivedCategory) :
    reductionSpecF5.aisleLE n ((reductionSpecF5.truncLE n).obj K) :=
  (inferInstance : t.IsLE ((t.truncLE n).obj (K.obj.obj 0)) n)

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), `τ≤n K ⟶ K` is an isomorphism for `K` in the aisle.
Catalogue: rt-con-truncation-functor. -/
theorem isIso_truncLE_counit_specF5 (K : reductionSpecF5.BoundedConstructibleDerivedCategory)
    (hK : reductionSpecF5.aisleLE n K) :
    IsIso ((coreflectorAdjunction (reductionSpecF5.aisleLE n).ι).counit.app K) :=
  Functor.essImage.counit_isIso ((reductionSpecF5.aisleLE n).ι.obj_mem_essImage ⟨K, hK⟩)

/-- On `Spec 𝔽₅` (`R = ℤ/3`, `I = (3)`), the counit `τ≤n K ⟶ K` induces `Hⁱ((τ≤n K)₀) ≅ Hⁱ(K₀)`
for every `i ≤ n` (with `aisleLE_truncLE_specF5`: `τ≤n` keeps the cohomology of `K ⊗^L R/I` in
degrees `≤ n` and kills it above). Catalogue: rt-con-truncation-functor. -/
theorem isIso_homology_truncLE_counit_specF5
    (K : reductionSpecF5.BoundedConstructibleDerivedCategory) (i : ℤ) (hi : i ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map
      (((coreflectorAdjunction (reductionSpecF5.aisleLE n).ι).counit.app K).hom.app 0)) := by
  rw [truncLE_counit_app_hom_specF5]
  exact isIso_homology_truncLEι _ n i hi

end TruncF5Vetted

end AlgebraicGeometry.AdicF5

namespace AlgebraicGeometry.EmptyEtale

/-- On `∅` every object of `D^b_c(∅, ℤ₃)` is in the aisle, so the inclusion of the aisle is
coreflective (the coreflection is the identity). Catalogue: rt-con-truncation-functor. -/
instance coreflective_aisleLE (n : ℤ) : Coreflective (reduction.aisleLE n).ι :=
  AdicF5.coreflectiveOfBijective _ id (mem_aisleLE reduction n) (fun K => 𝟙 K)
    fun _ _ _ => ⟨fun a b hab => (Category.comp_id a).symm.trans (hab.trans (Category.comp_id b)),
      fun b => ⟨b, Category.comp_id b⟩⟩

/-- Degenerate case: on `∅`, `τ≤n ≅ 𝟭` through its counit (every
object lies in the aisle). Catalogue: rt-con-truncation-functor. -/
theorem nonempty_truncLE_iso_reduction (n : ℤ) : Nonempty (reduction.truncLE n ≅ 𝟭 _) := by
  have h (K : reduction.BoundedConstructibleDerivedCategory) :
      IsIso ((coreflectorAdjunction (reduction.aisleLE n).ι).counit.app K) :=
    Functor.essImage.counit_isIso ((reduction.aisleLE n).ι.obj_mem_essImage ⟨K, mem_aisleLE _ n K⟩)
  exact ⟨NatIso.ofComponents
    (fun K => @asIso _ _ _ _ ((coreflectorAdjunction _).counit.app K) (h K)) fun f =>
      (coreflectorAdjunction (reduction.aisleLE n).ι).counit.naturality f⟩

end AlgebraicGeometry.EmptyEtale

