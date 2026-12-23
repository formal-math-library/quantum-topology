import Canon.AlgebraicTopology.Spectrum.Symmetric.Homology.Ordinary
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

namespace SSet.SymmetricSpectrum.OrdinaryHomology.Sanity

open CategoryTheory MonoidalCategory Opposite Limits Pretriangulated TensorProduct
  SSet.SymmetricSpectrum ComplementaryLemmas ComplementaryLemmas.MultiplicativeTheory

/-- Every sign acts trivially on a map of `𝔽₂`-vector spaces. -/
theorem units_smul_eq {X Y : ModuleCat.{0} (ZMod 2)} (u : ℤˣ) (f : X ⟶ Y) : u • f = f := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ _
  · rw [Units.neg_smul, one_smul]
    ext x
    change -(f.hom x) = f.hom x
    exact ZModModule.neg_eq_self (f.hom x)

variable (A : Type) [Ring A] [Algebra (ZMod 2) A]

/-- `Hom(𝔽₂, A) ≃+ A`, `f ↦ f 1` (the model's `π₀ HA ≅ A`). -/
noncomputable def evalOne : (𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ ModuleCat.of (ZMod 2) A) ≃+ A where
  toFun f := f 1
  invFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) A a)
  left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul (ZMod 2) (f 1 : A)))
  right_inv a := one_smul (ZMod 2) a
  map_add' _ _ := rfl

/-- The collapsed multiplicative theory on `𝔽₂`-vector spaces, with the ring object `A`.
Every sphere is the unit, so the theory is not ordinary. -/
noncomputable abbrev toy : MultiplicativeTheory (ModuleCat.{0} (ZMod 2)) A where
  sphere _ := 𝟙_ _
  sphereZero := Iso.refl _
  sphereAdd _ _ := λ_ _
  sphereAdd_zero_left _ := by
    simp only [Iso.refl_hom, id_whiskerRight, eqToHom_refl, Category.id_comp, Category.comp_id]
  sphereAdd_zero_right _ := by
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, eqToHom_refl, Category.id_comp,
      Category.comp_id, unitors_equal]
  sphereAdd_assoc _ _ _ := by
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  sphereAdd_comm _ _ := by
    rw [units_smul_eq, eqToHom_refl, Category.comp_id, braiding_tensorUnit_left]
    monoidal
  coeffSpectrum := ModuleCat.of (ZMod 2) A
  μ := ModuleCat.ofHom (LinearMap.mul' (ZMod 2) A)
  ι := ModuleCat.ofHom (Algebra.linearMap (ZMod 2) A)
  μ_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c =>
    mul_assoc (G := A) a b c
  ι_μ := ModuleCat.MonoidalCategory.tensor_ext fun r a =>
    (Algebra.smul_def (R := ZMod 2) (A := A) r a).symm
  μ_ι := ModuleCat.MonoidalCategory.tensor_ext fun a r =>
    (Algebra.commutes (R := ZMod 2) (A := A) r a).symm.trans
      (Algebra.smul_def (R := ZMod 2) (A := A) r a).symm
  coeff := evalOne A
  coeff_one := map_one (algebraMap (ZMod 2) A)
  coeff_mul _ _ := rfl

/-- The class of `a ∈ A` in `Hₖ(𝕊, A)` of the model. -/
noncomputable def hClass (a : A) (k : ℤ) : (toy A).homology (𝟙_ _) k :=
  (evalOne A).symm a ≫ (ρ_ (ModuleCat.of (ZMod 2) A)).inv

/-- The class of `b ∈ A` in `Hᵏ(𝕊, A)` of the model. -/
noncomputable def cClass (b : A) (k : ℤ) : (toy A).cohomology (𝟙_ _) k :=
  (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom ≫ (evalOne A).symm b

/-- Agreement: the Hurewicz homomorphism is Mathlib's whiskering of the natural transformation
`X ≅ 𝕊 ∧ X → HA ∧ X` (left unitor, then the unit `ι` smashed with `X`) by `πₖ = [Sᵏ, −]`.
Catalogue: ht-def-hurewicz-homomorphism-3. -/
theorem hurewicz_eq_whiskerRight {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) (k : ℤ) :
    S.hurewicz k = Functor.whiskerRight ((leftUnitorNatIso T).inv ≫ (tensoringLeft T).map S.ι)
      (preadditiveCoyoneda.obj (op (S.sphere k))) :=
  rfl

/-- Characterisation: in every setting, `h` sends the generator `S⁰ ≅ 𝕊` of `π₀ 𝕊` to the class
`[1] ∈ H₀(𝕊, A)` of the unit of `A = π₀ HA`.
Catalogue: ht-def-hurewicz-homomorphism-3. -/
theorem hurewicz_sphereZero {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) :
    ((S.hurewicz 0).app (𝟙_ T)).hom S.sphereZero.hom = S.homologyClass 1 := by
  have h1 : S.coeff.symm 1 = S.sphereZero.hom ≫ S.ι := by
    rw [← S.coeff_one, AddEquiv.symm_apply_apply]
  rw [hurewicz_app_hom_apply, homologyClass, h1, Category.assoc, rightUnitor_inv_naturality,
    unitors_inv_equal]

/-- In the model with `A = 𝔽₂`, `h` sends the generator `id : Sᵏ → 𝕊` of `πₖ 𝕊` to the
class `1 ⊗ 1 ≠ 0` of `Hₖ(𝕊, 𝔽₂) = 𝔽₂ ⊗ 𝔽₂`, in every degree.
Catalogue: ht-def-hurewicz-homomorphism-3. -/
theorem hurewicz_toy_one (k : ℤ) :
    ModuleCat.Hom.hom (A := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (B := ModuleCat.of (ZMod 2) (ZMod 2) ⊗ 𝟙_ (ModuleCat.{0} (ZMod 2)))
      ((((toy (ZMod 2)).hurewicz k).app (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        (𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2))))) (1 : ZMod 2) =
      (1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2) :=
  rfl

/-- Characterisation: the relation `a · ⟨f, x⟩ = ⟨f, a · x⟩` of p. 281 in every setting, for the
left action of `A` on `Hₖ(X, A)` (the coefficient of `x` multiplies on the left).
Catalogue: ht-con-kronecker-pairing-4. -/
theorem kroneckerPairing_homologyActLeft {T : Type*} [Category T] [Preadditive T]
    [MonoidalCategory T] [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) (X : T) (k : ℤ) (f : S.cohomology X k) (a : B)
    (x : S.homology X k) :
    S.kroneckerPairing X k (f ⊗ₜ S.homologyActLeft a x) = a * S.kroneckerPairing X k (f ⊗ₜ x) :=
  (S.kroneckerAdjoint X k f).2 a x

/-- Characterisation (degree-0 value on `𝕊`): in the model, `⟨[b], [a]⟩ = a · b` for the classes
`[b] ∈ Hᵏ(𝕊, A)` and `[a] ∈ Hₖ(𝕊, A)`, in every degree: the homology coefficient multiplies on
the left, which fixes the factor order for a noncommutative `A`.
Catalogue: ht-con-kronecker-pairing-4. -/
theorem kroneckerPairing_toy_unit (a b : A) (k : ℤ) :
    (toy A).kroneckerPairing (𝟙_ _) k (cClass A b k ⊗ₜ hClass A a k) = a * b :=
  (by rw [one_smul, one_smul] : ((1 : ZMod 2) • a) * ((1 : ZMod 2) • b) = a * b)

end SSet.SymmetricSpectrum.OrdinaryHomology.Sanity

namespace CategoryTheory.Pretriangulated.OrdinaryHomologySanity

open CategoryTheory MonoidalCategory Opposite Limits Pretriangulated TensorProduct
  SSet.SymmetricSpectrum ComplementaryLemmas ComplementaryLemmas.MultiplicativeTheory

variable {C : Type*} [Category C] [Preadditive C]

attribute [local instance] HasDerivedCategory.standard

/-- The trivial group `0` is a zero object of `Ab`, hence so is its image under a functor
preserving zero morphisms. -/
theorem isZero_map_punit (H : AddCommGrpCat.{0} ⥤ C) [H.PreservesZeroMorphisms] :
    IsZero (H.obj (AddCommGrpCat.of PUnit)) :=
  haveI : Subsingleton (AddCommGrpCat.of PUnit) := inferInstanceAs (Subsingleton PUnit)
  H.map_isZero (AddCommGrpCat.isZero_of_subsingleton _)

/-- In `D(Ab)`, `Hom(X[0]⟦1⟧, Y[0]) = 0`, since `X[0]⟦1⟧` sits in degree `-1` and `Y[0]`
in degree `0`. -/
theorem subsingleton_hom_shift_singleFunctor (X Y : AddCommGrpCat.{0}) :
    Subsingleton (((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj X)⟦(1 : ℤ)⟧ ⟶
      (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj Y) := by
  let K := (CochainComplex.singleFunctor AddCommGrpCat.{0} 0).obj X
  let L := (CochainComplex.singleFunctor AddCommGrpCat.{0} 0).obj Y
  have : (K⟦(1 : ℤ)⟧).IsStrictlyLE (-1) := K.isStrictlyLE_shift 0 1 (-1) (by norm_num)
  have := DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE (K⟦(1 : ℤ)⟧) L
    (-1) 0 (by norm_num)
  let e₁ : ((DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj X)⟦(1 : ℤ)⟧ ≅
      DerivedCategory.Q.obj (K⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app X) ≪≫
      ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app K).symm
  let e₂ : (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj Y ≅ DerivedCategory.Q.obj L :=
    (DerivedCategory.singleFunctorIsoCompQ AddCommGrpCat.{0} 0).app Y
  exact (e₁.homCongr e₂).subsingleton

/-- The first map of `ℤ/2 --2--> ℤ/4 → ℤ/2` sends `1` to `2`. -/
theorem modTwo_f_one :
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f (1 : ZMod 2) =
      (2 : ZMod (2 ^ 2)) := by
  have h : ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f ((1 : ℤ) : ZMod 2) =
      ((2 : ℕ) : ZMod (2 ^ 2)) := by
    change ZMod.lift 2 ⟨zmultiplesHom _ ((2 : ℕ) : ZMod (2 ^ 2)), _⟩ ((1 : ℤ) : ZMod 2) = _
    rw [ZMod.lift_coe]
    simp only [zmultiplesHom_apply, one_zsmul]
  simp only [Int.cast_one, Nat.cast_ofNat] at h
  exact h

/-- The mod-`2` coefficient sequence `0 → ℤ/2 --2--> ℤ/4 → ℤ/2 → 0` is short exact. -/
theorem modTwo_shortExact : (AddCommGrpCat.modBocksteinExtension 2).ShortExact := by
  let f : ZMod 2 → ZMod 4 := fun x =>
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f x
  let g : ZMod 4 → ZMod 2 := fun y =>
    ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).g y
  have hf1 : f 1 = 2 := modTwo_f_one
  have hf0 : f 0 = 0 :=
    map_zero (ConcreteCategory.hom (AddCommGrpCat.modBocksteinExtension 2).f)
  have hg : ∀ y, g y = ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2) y := fun _ => rfl
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.ab_exact_iff]
    have key : ∀ y : ZMod 4, g y = 0 → ∃ x, f x = y := by
      intro y hy
      rw [hg] at hy
      fin_cases y
      · exact ⟨0, hf0⟩
      · exact absurd hy (by decide)
      · exact ⟨1, hf1⟩
      · exact absurd hy (by decide)
    exact key
  · rw [AddCommGrpCat.mono_iff_injective]
    have key : Function.Injective f := by
      intro a b hab
      have h02 : (0 : ZMod 4) ≠ 2 := by decide
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (hf0.symm.trans (hab.trans hf1)) h02
      · exact absurd (hf0.symm.trans (hab.symm.trans hf1)) h02
      · rfl
    exact key
  · rw [AddCommGrpCat.epi_iff_surjective]
    exact ZMod.castHom_surjective (dvd_pow_self 2 two_ne_zero)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The extension `0 → ℤ --id--> ℤ` (the case `A = 0`). -/
def trivialExtension : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (0 : AddCommGrpCat.of PUnit ⟶ AddCommGrpCat.of ℤ) (𝟙 _) zero_comp

/-- The sequence `ℤ → 0 → 0` (not an extension: its first map is not injective). -/
def collapseSequence : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit)
    (0 : AddCommGrpCat.of PUnit ⟶ AddCommGrpCat.of PUnit) zero_comp

/-- Characterisation: the Bockstein morphism is unique (Schwede's ⸢the unique morphism⸣).
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem IsBocksteinMorphism.unique {H : AddCommGrpCat.{0} ⥤ C} {s : ShortComplex AddCommGrpCat.{0}}
    {δ δ' : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧} (h : IsBocksteinMorphism H s δ)
    (h' : IsBocksteinMorphism H s δ') : δ' = δ :=
  (h δ').2 ((h' δ').1 rfl)

/-- Agreement: a Bockstein morphism `δ` is the morphism of a `BocksteinMorphism` (module
`Postnikov`): `HA → HB → HC --δ--> ΣHA` is distinguished.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem IsBocksteinMorphism.nonempty_bocksteinMorphism {H : AddCommGrpCat.{0} ⥤ C}
    {s : ShortComplex AddCommGrpCat.{0}} {δ : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧}
    (h : IsBocksteinMorphism H s δ) : ∃ β : BocksteinMorphism H s, β.δ = δ :=
  ⟨⟨δ, (h δ).1 rfl⟩, rfl⟩

/-- Agreement (converse): when `BocksteinMorphism H s` (module `Postnikov`) has at most one
value, the morphism `β.δ` of its value `β` is a Bockstein morphism.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem isBocksteinMorphism_of_subsingleton {H : AddCommGrpCat.{0} ⥤ C}
    {s : ShortComplex AddCommGrpCat.{0}} [Subsingleton (BocksteinMorphism H s)]
    (β : BocksteinMorphism H s) : IsBocksteinMorphism H s β.δ := by
  intro δ'
  refine ⟨fun h => h ▸ β.distinguished, fun h => ?_⟩
  exact congrArg BocksteinMorphism.δ (Subsingleton.elim (⟨δ', h⟩ : BocksteinMorphism H s) β)

/-- Characterisation: a morphism completing `Hi`, `Hj` to a distinguished triangle is a
Bockstein morphism when `Hom((HA)⟦1⟧, HC) = 0`: two completions differ by an automorphism
`φ = 1 + ψ ∘ δ` of `HC` with `ψ : (HA)⟦1⟧ → HC` (TR3 and exactness), hence `φ = 1`.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem isBocksteinMorphism_of_subsingleton_hom (H : AddCommGrpCat.{0} ⥤ C)
    (s : ShortComplex AddCommGrpCat.{0}) [Subsingleton ((H.obj s.X₁)⟦(1 : ℤ)⟧ ⟶ H.obj s.X₃)]
    {δ : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (H.map s.f) (H.map s.g) δ ∈ distTriang C) :
    IsBocksteinMorphism H s δ := by
  intro δ'
  refine ⟨fun h => h ▸ hδ, fun h' => ?_⟩
  obtain ⟨c, hc₂, hc₃⟩ : ∃ c : H.obj s.X₃ ⟶ H.obj s.X₃, H.map s.g ≫ c = H.map s.g ∧
      δ = c ≫ δ' := by
    obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism _ _ hδ h' (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact ⟨c, hc₂.trans (Category.id_comp _), (Category.comp_id δ).symm.trans
      ((congrArg (δ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id (H.obj s.X₁)).symm).trans hc₃)⟩
  have key : ∀ g' : H.obj s.X₃ ⟶ H.obj s.X₃, H.map s.g ≫ g' = 0 →
      ∃ ψ : (H.obj s.X₁)⟦(1 : ℤ)⟧ ⟶ H.obj s.X₃, g' = δ ≫ ψ :=
    fun g' hg' => Triangle.yoneda_exact₃ _ hδ g' hg'
  obtain ⟨ψ, hψ⟩ := key (c - 𝟙 _) (by rw [Preadditive.comp_sub, hc₂, Category.comp_id, sub_self])
  have hc : c = 𝟙 _ := by
    rw [← sub_eq_zero, hψ, Subsingleton.elim ψ 0, comp_zero]
  rw [hc₃, hc, Category.id_comp]

/-- Test (degenerate case `A = 0`): for the extension `0 → ℤ --id--> ℤ` the Bockstein morphism
is `0 : Hℤ → (H0)⟦1⟧`.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem isBocksteinMorphism_trivialExtension (H : AddCommGrpCat.{0} ⥤ C)
    [H.PreservesZeroMorphisms] : IsBocksteinMorphism H trivialExtension 0 := by
  have h0 := isZero_map_punit H
  have h1 : IsZero ((H.obj trivialExtension.X₁)⟦(1 : ℤ)⟧) := (shiftFunctor C (1 : ℤ)).map_isZero h0
  intro δ'
  refine ⟨fun h => ?_, fun _ => h1.eq_of_tgt _ _⟩
  subst h
  refine isomorphic_distinguished _ (contractible_distinguished₁ (H.obj (AddCommGrpCat.of ℤ))) _
    (Triangle.isoMk _ _ h0.isoZero (Iso.refl _) (Iso.refl _) (h0.eq_of_src _ _) ?_ ?_)
  · exact (Category.comp_id _).trans ((H.map_id _).trans (Category.comp_id _).symm)
  · exact ((shiftFunctor C (1 : ℤ)).map_isZero (isZero_zero C)).eq_of_tgt _ _

/-- Non-instance: for `ℤ → 0 → 0` no `δ` is a Bockstein morphism when `Hℤ ≠ 0`: the triangle
`Hℤ → 0 → 0 → (Hℤ)⟦1⟧` is never distinguished, its middle map being an isomorphism.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem not_isBocksteinMorphism_collapseSequence (H : AddCommGrpCat.{0} ⥤ C)
    [H.PreservesZeroMorphisms] (hH : ¬ IsZero (H.obj (AddCommGrpCat.of ℤ)))
    (δ : H.obj collapseSequence.X₃ ⟶ (H.obj collapseSequence.X₁)⟦(1 : ℤ)⟧) :
    ¬ IsBocksteinMorphism H collapseSequence δ := by
  intro h
  have hT := (h δ).1 rfl
  have h0 := isZero_map_punit H
  have : IsIso (H.map collapseSequence.g) := ⟨⟨0, h0.eq_of_src _ _, h0.eq_of_src _ _⟩⟩
  exact hH ((Triangle.isZero₁_iff_isIso₂ _ hT).2 this)

/-- Characterisation: in `D(Ab)` (the homotopy category of `Hℤ`-modules) with the
Eilenberg–MacLane functor `A ↦ A[0]`, the connecting morphism `singleδ` of an extension
`0 → A → B → C → 0` is its Bockstein morphism (Lemma 5.27 at `n = 0` in this model).
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem isBocksteinMorphism_singleδ {s : ShortComplex AddCommGrpCat.{0}} (hS : s.ShortExact) :
    IsBocksteinMorphism (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0) s hS.singleδ := by
  have := subsingleton_hom_shift_singleFunctor s.X₁ s.X₃
  exact isBocksteinMorphism_of_subsingleton_hom _ s hS.singleTriangle_distinguished

/-- In `D(Ab)` with `H = A ↦ A[0]`, the Bockstein morphism of the extension
`ℤ/2 --2--> ℤ/4 → ℤ/2` is the connecting morphism `H(ℤ/2) → H(ℤ/2)⟦1⟧` of its distinguished
triangle, the classical mod-`2` Bockstein.
Catalogue: ht-def-bockstein-homomorphism-3. -/
theorem isBocksteinMorphism_modTwoBockstein :
    IsBocksteinMorphism (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0)
      (AddCommGrpCat.modBocksteinExtension 2) modTwo_shortExact.singleδ :=
  isBocksteinMorphism_singleδ modTwo_shortExact

end CategoryTheory.Pretriangulated.OrdinaryHomologySanity

