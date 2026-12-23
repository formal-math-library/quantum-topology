import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic.Widening.ExampleDiagonal
import Canon.Models.VectInd
import Mathlib.CategoryTheory.Abelian.FunctorCategory

namespace CategoryTheory.MultiBasicRationalDiagonal

open MonoidalCategory Limits ZeroObject Canon.Models.VectInd

section Product

variable {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- The componentwise additive group structure on the morphisms `(f₁, f₂)` of `C × D`: a
product of preadditive categories is preadditive. -/
scoped instance prodPreadditive : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.hom_ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.hom_ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

/-- The componentwise `R`-module structure on the morphisms of `C × D`: a product of `R`-linear
categories is `R`-linear. -/
scoped instance prodLinear (R : Type*) [Semiring R] [Linear R C] [Linear R D] :
    Linear R (C × D) where
  homModule X Y := inferInstanceAs (Module R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.hom_ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.hom_ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

/-- The zero morphism of `C × D` has zero components. -/
theorem zero_eq_pair (X Y : C × D) : (0 : X ⟶ Y) = ((0 : X.1 ⟶ Y.1), (0 : X.2 ⟶ Y.2)) := rfl

/-- The sum of two morphisms of `C × D` is taken componentwise. -/
theorem add_eq_pair {X Y : C × D} (f g : X ⟶ Y) : f + g = (f.1 + g.1, f.2 + g.2) := rfl

variable [MonoidalCategory C] [MonoidalCategory D]

/-- The componentwise tensor product of `C × D` is additive in each variable when those of `C`
and `D` are. -/
scoped instance prodMonoidalPreadditive [MonoidalPreadditive C] [MonoidalPreadditive D] :
    MonoidalPreadditive (C × D) where
  whiskerLeft_zero := Prod.hom_ext MonoidalPreadditive.whiskerLeft_zero
    MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Prod.hom_ext MonoidalPreadditive.zero_whiskerRight
    MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := Prod.hom_ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
    (MonoidalPreadditive.whiskerLeft_add f.2 g.2)
  add_whiskerRight f g := Prod.hom_ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
    (MonoidalPreadditive.add_whiskerRight f.2 g.2)

/-- The componentwise tensor product of `C × D` is `R`-linear in each variable when those of `C`
and `D` are. -/
scoped instance prodMonoidalLinear (R : Type*) [Semiring R] [Linear R C] [Linear R D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear R C] [MonoidalLinear R D] :
    MonoidalLinear R (C × D) where
  whiskerLeft_smul X _ _ r f := Prod.hom_ext (MonoidalLinear.whiskerLeft_smul X.1 r f.1)
    (MonoidalLinear.whiskerLeft_smul X.2 r f.2)
  smul_whiskerRight r _ _ f X := Prod.hom_ext (MonoidalLinear.smul_whiskerRight r f.1 X.1)
    (MonoidalLinear.smul_whiskerRight r f.2 X.2)

/-- Exact pairings in `C` and in `D` give an exact pairing of pairs in `C × D`: the
coevaluation and the evaluation are taken componentwise, and so are the two zigzag laws. -/
scoped instance prodExactPairing (X Y : C × D) [ExactPairing X.1 Y.1] [ExactPairing X.2 Y.2] :
    ExactPairing X Y where
  coevaluation' := (η_ X.1 Y.1, η_ X.2 Y.2)
  evaluation' := (ε_ X.1 Y.1, ε_ X.2 Y.2)
  coevaluation_evaluation' := Prod.hom_ext (ExactPairing.coevaluation_evaluation X.1 Y.1)
    (ExactPairing.coevaluation_evaluation X.2 Y.2)
  evaluation_coevaluation' := Prod.hom_ext (ExactPairing.evaluation_coevaluation X.1 Y.1)
    (ExactPairing.evaluation_coevaluation X.2 Y.2)

/-- A product of rigid monoidal categories is rigid: the right dual of `(X₁, X₂)` is
`(X₁ᘁ, X₂ᘁ)` and its left dual is `(ᘁX₁, ᘁX₂)`. -/
scoped instance prodRigid [RigidCategory C] [RigidCategory D] : RigidCategory (C × D) where
  rightDual X := ⟨((X.1)ᘁ, (X.2)ᘁ)⟩
  leftDual X := ⟨(ᘁ(X.1), ᘁ(X.2))⟩

end Product

section Pairs

variable {C : Type*} [Category C]

/-- A pair `(X₁, X₂)` read as the functor on the two-point discrete category `{true, false}`
sending `true` to `X₁` and `false` to `X₂`; a pair of morphisms as a natural transformation. -/
def pairFunctor : C × C ⥤ (Discrete Bool ⥤ C) where
  obj X := Discrete.functor fun b => cond b X.1 X.2
  map f := Discrete.natTrans fun b => match b with
    | ⟨true⟩ => f.1
    | ⟨false⟩ => f.2
  map_id X := by
    ext ⟨b⟩
    cases b <;> rfl
  map_comp f g := by
    ext ⟨b⟩
    cases b <;> rfl

/-- Reading pairs as functors on two points is faithful. -/
instance pairFunctor_faithful : (pairFunctor (C := C)).Faithful where
  map_injective h := Prod.hom_ext (congr_app h ⟨true⟩) (congr_app h ⟨false⟩)

/-- Reading pairs as functors on two points is full: a natural transformation is its two
components. -/
instance pairFunctor_full : (pairFunctor (C := C)).Full where
  map_surjective {X Y} α := ⟨(α.app ⟨true⟩, α.app ⟨false⟩), by
    ext ⟨b⟩
    cases b <;> rfl⟩

/-- Every functor `G` on two points is, up to isomorphism, the pair `(G true, G false)`. -/
instance pairFunctor_essSurj : (pairFunctor (C := C)).EssSurj where
  mem_essImage G := ⟨(G.obj ⟨true⟩, G.obj ⟨false⟩), ⟨Discrete.natIso fun b => match b with
    | ⟨true⟩ => Iso.refl _
    | ⟨false⟩ => Iso.refl _⟩⟩

/-- `C × C` is equivalent to the category of functors on two points. -/
instance pairFunctor_isEquivalence : (pairFunctor (C := C)).IsEquivalence where

/-- The diagonal followed by `pairFunctor` is the constant functor on two points. -/
def diagCompPairIso : Functor.diag C ⋙ pairFunctor ≅ Functor.const (Discrete Bool) :=
  NatIso.ofComponents (fun X => Discrete.natIso fun b => match b with
    | ⟨true⟩ => Iso.refl _
    | ⟨false⟩ => Iso.refl _) (by
      intro X Y f
      ext ⟨b⟩
      cases b <;> simp [pairFunctor])

/-- The diagonal `V ↦ (V, V)` preserves finite limits: after the equivalence with functors on two
points it is the constant functor, which preserves all limits. -/
theorem diag_preservesFiniteLimits : PreservesFiniteLimits (Functor.diag C) :=
  ⟨fun J _ _ =>
    have : PreservesLimitsOfShape J (Functor.diag C ⋙ pairFunctor) :=
      preservesLimitsOfShape_of_natIso diagCompPairIso.symm
    preservesLimitsOfShape_of_reflects_of_preserves (Functor.diag C) pairFunctor⟩

/-- The diagonal `V ↦ (V, V)` preserves finite colimits, by the same argument. -/
theorem diag_preservesFiniteColimits : PreservesFiniteColimits (Functor.diag C) :=
  ⟨fun J _ _ =>
    have : PreservesColimitsOfShape J (Functor.diag C ⋙ pairFunctor) :=
      preservesColimitsOfShape_of_natIso diagCompPairIso.symm
    preservesColimitsOfShape_of_reflects_of_preserves (Functor.diag C) pairFunctor⟩

end Pairs

/-- The category `FinVect × FinVect` is abelian, through its equivalence with functors on two
points valued in the abelian category `FinVect`; its additive structure is the componentwise
one. -/
noncomputable scoped instance ratPairAbelian : Abelian (FinVect × FinVect) :=
  have : HasFiniteProducts (FinVect × FinVect) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence pairFunctor⟩
  abelianOfEquivalence pairFunctor

section Diagonal

variable {C : Type*} [Category C] [Preadditive C]

/-- The diagonal `V ↦ (V, V)` is additive: `(f + g, f + g) = (f, f) + (g, g)`. -/
theorem diag_additive : (Functor.diag C).Additive := ⟨rfl⟩

/-- The diagonal `V ↦ (V, V)` is `R`-linear: `(r • f, r • f) = r • (f, f)`. -/
theorem diag_linear (R : Type*) [Semiring R] [Linear R C] : (Functor.diag C).Linear R :=
  ⟨fun _ _ => rfl⟩

omit [Preadditive C] in
/-- The diagonal `V ↦ (V, V)` is faithful: `f` is the first component of `(f, f)`. -/
theorem diag_faithful : (Functor.diag C).Faithful := ⟨fun h => (Prod.hom_ext_iff.1 h).1⟩

/-- Every object `(Y₁, Y₂)` of `C × C` is a subobject of the image `(Y₁ ⊞ Y₂, Y₁ ⊞ Y₂)` of the
biproduct `Y₁ ⊞ Y₂`, by the two inclusions; so the diagonal is dominant. -/
theorem diag_isDominant [HasBinaryBiproducts C] : (Functor.diag C).IsDominant := fun Y _ =>
  ⟨Y.1 ⊞ Y.2, ((biprod.inl, biprod.inr) : Y ⟶ (Y.1 ⊞ Y.2, Y.1 ⊞ Y.2)),
    MultiBasicDiagonalExample.mono_of_components _
      (inferInstanceAs (Mono (biprod.inl : Y.1 ⟶ Y.1 ⊞ Y.2)))
      (inferInstanceAs (Mono (biprod.inr : Y.2 ⟶ Y.1 ⊞ Y.2)))⟩

/-- The functor `V ↦ (V, 0)` is additive. -/
theorem sectL_zero_additive [HasZeroObject C] : (Prod.sectL C (0 : C)).Additive :=
  ⟨fun {_ _ _ _} => Prod.hom_ext rfl ((isZero_zero C).eq_of_src _ _)⟩

omit [Preadditive C] in
/-- The functor `V ↦ (V, 0)` is faithful: `f` is the first component of `(f, 𝟙 0)`. -/
theorem sectL_zero_faithful [HasZeroObject C] : (Prod.sectL C (0 : C)).Faithful :=
  ⟨fun h => (Prod.hom_ext_iff.1 h).1⟩

end Diagonal

section Rational

/-- The line `ℚ` sits in the second slot: `(0, ℚ)` is a simple object of `FinVect × FinVect`. -/
theorem simple_zero_line : Simple ((0, FinVect.L) : FinVect × FinVect) := by
  convert MultiBasicDiagonalExample.simple_right (C := FinVect) FinVect.L using 1

/-- The line `ℚ` sits in the first slot: `(ℚ, 0)` is a simple object of `FinVect × FinVect`. -/
theorem simple_line_zero : Simple ((FinVect.L, 0) : FinVect × FinVect) := by
  convert MultiBasicDiagonalExample.simple_left (C := FinVect) FinVect.L using 1

/-- The source of the diagonal is a multi-fusion category: the library's model `FinVect`. -/
theorem finVect_isMultifusion : IsMultifusionCategory ℚ FinVect := inferInstance

/-- The diagonal `FinVect ⥤ FinVect × FinVect` is monoidal for the componentwise tensor product
(Mathlib's structure, with identity comparison maps). -/
theorem rat_diag_monoidal : Nonempty (Functor.diag FinVect).Monoidal := ⟨inferInstance⟩

/-- The target `FinVect × FinVect` is rigid, with tensor product additive and `ℚ`-linear in each
variable. -/
theorem rat_prod_rigid_linear : Nonempty (RigidCategory (FinVect × FinVect)) ∧
    MonoidalPreadditive (FinVect × FinVect) ∧ MonoidalLinear ℚ (FinVect × FinVect) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance⟩

/-- In the target, the right dual of `(ℚ, 0)` has first component the right dual of the line
and second component the right dual of `0`. -/
theorem rat_prod_rightDual_line_zero :
    ((FinVect.L, 0) : FinVect × FinVect)ᘁ = ((FinVect.L)ᘁ, (0 : FinVect)ᘁ) := rfl

/-- The target `FinVect × FinVect` has finite-dimensional spaces of morphisms: `Hom((X₁, X₂),
(Y₁, Y₂)) = Hom(X₁, Y₁) × Hom(X₂, Y₂)`. -/
theorem rat_prod_finiteDimensional_hom (X Y : FinVect × FinVect) : FiniteDimensional ℚ (X ⟶ Y) :=
  have := IsMultifusionCategory.finiteDimensional_hom (k := ℚ) X.1 Y.1
  have := IsMultifusionCategory.finiteDimensional_hom (k := ℚ) X.2 Y.2
  inferInstanceAs (FiniteDimensional ℚ ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

/-- A nonzero rational vector space receives a monomorphism from the line `ℚ`, which is nonzero. -/
theorem exists_mono_line {Z : FinVect} (hZ : ¬ IsZero Z) :
    ∃ g : FinVect.L ⟶ Z, Mono g ∧ g ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : Z.V, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hZ ((IsZero.iff_id_eq_zero Z).2 (LinearMap.ext h))
  refine ⟨FinVect.pick x, FinVect.mono_of_injective _ fun v w h => FinVect.L_ext
    (smul_left_injective ℚ hx (by simpa only [Fin.isValue, FinVect.pick_apply] using h)), ?_⟩
  intro h0
  exact hx (by simpa only [Fin.isValue, FinVect.pick_apply, Finsupp.single_eq_same, one_smul,
    LinearMap.zero_apply] using LinearMap.congr_fun h0 (Finsupp.single 0 1))

/-- Every simple object of `FinVect × FinVect` is isomorphic to `(ℚ, 0)` or to `(0, ℚ)`: these
two are representatives of the simple objects, so the target has exactly two of them up to
isomorphism. -/
theorem rat_prod_simple_classification (Y : FinVect × FinVect) [Simple Y] :
    Nonempty (Y ≅ (FinVect.L, 0)) ∨ Nonempty (Y ≅ (0, FinVect.L)) := by
  by_cases h₁ : IsZero Y.1
  · by_cases h₂ : IsZero Y.2
    · exact absurd ((IsZero.iff_id_eq_zero Y).2 (Prod.hom_ext (h₁.eq_of_src _ _)
        (h₂.eq_of_src _ _))) (Simple.not_isZero Y)
    · obtain ⟨g, hg, hg0⟩ := exists_mono_line h₂
      let f : ((0, FinVect.L) : FinVect × FinVect) ⟶ Y := (0, g)
      have : Mono f := MultiBasicDiagonalExample.mono_of_components f
        ⟨fun _ _ _ => (isZero_zero FinVect).eq_of_tgt _ _⟩ hg
      have : IsIso f := isIso_of_mono_of_nonzero fun h0 => hg0 (Prod.hom_ext_iff.1 h0).2
      exact Or.inr ⟨(asIso f).symm⟩
  · obtain ⟨g, hg, hg0⟩ := exists_mono_line h₁
    let f : ((FinVect.L, 0) : FinVect × FinVect) ⟶ Y := (g, 0)
    have : Mono f := MultiBasicDiagonalExample.mono_of_components f hg
      ⟨fun _ _ _ => (isZero_zero FinVect).eq_of_tgt _ _⟩
    have : IsIso f := isIso_of_mono_of_nonzero fun h0 => hg0 (Prod.hom_ext_iff.1 h0).1
    exact Or.inl ⟨(asIso f).symm⟩

/-- The two simple objects `(ℚ, 0)` and `(0, ℚ)` of the target are not isomorphic. -/
theorem rat_line_zero_not_iso_zero_line :
    IsEmpty (((FinVect.L, 0) : FinVect × FinVect) ≅ (0, FinVect.L)) :=
  ⟨fun e => Simple.not_isZero FinVect.L
    ((isZero_zero FinVect).of_iso ((Prod.snd _ _).mapIso e).symm)⟩

/-- The first component of a finite sum of morphisms of `FinVect × FinVect` is the sum of the
first components. -/
theorem fst_sum {ι : Type*} {X Y : FinVect × FinVect} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst (X.1 ⟶ Y.1) (X.2 ⟶ Y.2)) f s

/-- The second component of a finite sum of morphisms of `FinVect × FinVect` is the sum of the
second components. -/
theorem snd_sum {ι : Type*} {X Y : FinVect × FinVect} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd (X.1 ⟶ Y.1) (X.2 ⟶ Y.2)) f s

/-- The family of simple objects into which `(X₁, X₂)` splits: `X₁.n` copies of `(ℚ, 0)` and
`X₂.n` copies of `(0, ℚ)`. -/
noncomputable def pairLines (X : FinVect × FinVect) : Fin X.1.n ⊕ Fin X.2.n → FinVect × FinVect :=
  Sum.elim (fun _ => (FinVect.L, 0)) (fun _ => (0, FinVect.L))

/-- `(X₁, X₂)` as the biproduct of `X₁.n` copies of `(ℚ, 0)` and `X₂.n` copies of `(0, ℚ)`,
built from the coordinate splittings of `X₁` and of `X₂`. -/
noncomputable def pairBicone (X : FinVect × FinVect) : Limits.Bicone (pairLines X) where
  pt := X
  π j := match j with
    | .inl i => ((FinVect.bicone X.1).π i, 0)
    | .inr i => (0, (FinVect.bicone X.2).π i)
  ι j := match j with
    | .inl i => ((FinVect.bicone X.1).ι i, 0)
    | .inr i => (0, (FinVect.bicone X.2).ι i)
  ι_π j j' := by
    rcases j with i | i <;> rcases j' with i' | i'
    · by_cases h : i = i'
      · subst h
        rw [dif_pos rfl, eqToHom_refl]
        refine Prod.hom_ext ?_ ((isZero_zero FinVect).eq_of_src _ _)
        have e := (FinVect.bicone X.1).ι_π i i
        rw [dif_pos rfl, eqToHom_refl] at e
        exact e
      · rw [dif_neg (by simpa using h)]
        refine Prod.hom_ext ?_ ((isZero_zero FinVect).eq_of_src _ _)
        have e := (FinVect.bicone X.1).ι_π i i'
        rw [dif_neg h] at e
        exact e
    · rw [dif_neg (by simp)]
      exact Prod.hom_ext ((isZero_zero FinVect).eq_of_tgt _ _)
        ((isZero_zero FinVect).eq_of_src _ _)
    · rw [dif_neg (by simp)]
      exact Prod.hom_ext ((isZero_zero FinVect).eq_of_src _ _)
        ((isZero_zero FinVect).eq_of_tgt _ _)
    · by_cases h : i = i'
      · subst h
        rw [dif_pos rfl, eqToHom_refl]
        refine Prod.hom_ext ((isZero_zero FinVect).eq_of_src _ _) ?_
        have e := (FinVect.bicone X.2).ι_π i i
        rw [dif_pos rfl, eqToHom_refl] at e
        exact e
      · rw [dif_neg (by simpa using h)]
        refine Prod.hom_ext ((isZero_zero FinVect).eq_of_src _ _) ?_
        have e := (FinVect.bicone X.2).ι_π i i'
        rw [dif_neg h] at e
        exact e

/-- The splitting `pairBicone X` is total: the sum of its idempotents is the identity. -/
theorem pairBicone_total (X : FinVect × FinVect) :
    ∑ j, (pairBicone X).π j ≫ (pairBicone X).ι j = 𝟙 X := by
  have e₁ : ∀ f g : (pairBicone X).pt ⟶ (pairBicone X).pt, (f + g).1 = f.1 + g.1 :=
    fun _ _ => rfl
  have e₂ : ∀ f g : (pairBicone X).pt ⟶ (pairBicone X).pt, (f + g).2 = f.2 + g.2 :=
    fun _ _ => rfl
  rw [Fintype.sum_sum_type]
  refine Prod.hom_ext ?_ ?_
  · rw [e₁, fst_sum, fst_sum]
    have hz : ∑ i : Fin X.2.n,
        ((pairBicone X).π (Sum.inr i) ≫ (pairBicone X).ι (Sum.inr i)).1 = 0 :=
      Finset.sum_eq_zero fun _ _ => zero_comp
    rw [hz, add_zero]
    exact FinVect.bicone_total X.1
  · rw [e₂, snd_sum, snd_sum]
    have hz : ∑ i : Fin X.1.n,
        ((pairBicone X).π (Sum.inl i) ≫ (pairBicone X).ι (Sum.inl i)).2 = 0 :=
      Finset.sum_eq_zero fun _ _ => zero_comp
    rw [hz, zero_add]
    exact FinVect.bicone_total X.2

/-- The target `FinVect × FinVect` is a multi-fusion category: finite-dimensional spaces of
morphisms, every object a finite biproduct of the simple objects `(ℚ, 0)` and `(0, ℚ)`, and
these two represent every simple object. -/
theorem rat_prod_isMultifusion : IsMultifusionCategory ℚ (FinVect × FinVect) where
  finiteDimensional_hom := rat_prod_finiteDimensional_hom
  exists_iso_biproduct_simple X := by
    have : HasFiniteBiproducts (FinVect × FinVect) := Abelian.hasFiniteBiproducts
    refine ⟨X.1.n + X.2.n, pairLines X ∘ finSumFinEquiv.symm, fun i => ?_, ⟨?_⟩⟩
    · simp only [Function.comp_apply]
      generalize finSumFinEquiv.symm i = j
      rcases j with a | a
      exacts [simple_line_zero, simple_zero_line]
    · exact biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (pairBicone_total X)) ≪≫
        biproduct.whiskerEquiv (g := pairLines X ∘ finSumFinEquiv.symm) finSumFinEquiv
          (fun j => eqToIso (by simp))
  exists_simple_representatives := by
    refine ⟨2, ![(FinVect.L, 0), (0, FinVect.L)], fun Y hY => ?_⟩
    rcases rat_prod_simple_classification Y with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- The diagonal of rational vector spaces is exact: it preserves finite limits and finite
colimits. -/
theorem rat_diag_exact : PreservesFiniteLimits (Functor.diag FinVect) ∧
    PreservesFiniteColimits (Functor.diag FinVect) :=
  ⟨diag_preservesFiniteLimits, diag_preservesFiniteColimits⟩

/-- The diagonal of rational vector spaces is additive, `ℚ`-linear and faithful. -/
theorem rat_diag_additive_linear_faithful :
    (Functor.diag FinVect).Additive ∧ (Functor.diag FinVect).Linear ℚ ∧
      (Functor.diag FinVect).Faithful :=
  ⟨diag_additive, diag_linear ℚ, diag_faithful⟩

/-- The diagonal of rational vector spaces is dominant: every simple object of
`FinVect × FinVect` is a subobject of some `(V, V)`. -/
theorem rat_diag_isDominant : (Functor.diag FinVect).IsDominant :=
  have : HasFiniteBiproducts FinVect := Abelian.hasFiniteBiproducts
  diag_isDominant

/-- The diagonal of rational vector spaces is not essentially surjective: the simple object
`(ℚ, 0)` is isomorphic to no `(V, V)`. -/
theorem rat_diag_not_essSurj : ¬ (Functor.diag FinVect).EssSurj := by
  intro h
  exact (MultiBasicDiagonalExample.not_iso_diag_left FinVect.L
    ((Functor.diag FinVect).objPreimage (FinVect.L, 0))).false
      ((Functor.diag FinVect).objObjPreimageIso (FinVect.L, 0))

/-- Near miss: `V ↦ (V, 0)` on rational vector spaces is additive and faithful but not dominant:
the simple object `(0, ℚ)` is a subobject of no `(V, 0)`, since a monomorphism `ℚ ⟶ 0` would
make the line zero. -/
theorem rat_sectL_zero_not_isDominant :
    (Prod.sectL FinVect (0 : FinVect)).Additive ∧ (Prod.sectL FinVect (0 : FinVect)).Faithful ∧
      ¬ (Prod.sectL FinVect (0 : FinVect)).IsDominant := by
  refine ⟨sectL_zero_additive, sectL_zero_faithful, fun h => ?_⟩
  obtain ⟨V, f, hf⟩ := h (0, FinVect.L) simple_zero_line
  have : Mono f.2 := MultiBasicDiagonalExample.mono_snd_of_mono f
  exact Simple.not_isZero FinVect.L (IsZero.of_mono f.2 (isZero_zero FinVect))

/-- The diagonal `V ↦ (V, V)` from the fusion category of finite-dimensional rational vector
spaces to the multi-fusion category of pairs of them is a tensor functor (monoidal, additive,
`ℚ`-linear, faithful, exact) and is dominant, without being an equivalence. -/
theorem rat_diag_dominant_tensor_functor :
    IsMultifusionCategory ℚ FinVect ∧ IsMultifusionCategory ℚ (FinVect × FinVect) ∧
      Nonempty (Functor.diag FinVect).Monoidal ∧ (Functor.diag FinVect).Additive ∧
      (Functor.diag FinVect).Linear ℚ ∧ (Functor.diag FinVect).Faithful ∧
      PreservesFiniteLimits (Functor.diag FinVect) ∧
      PreservesFiniteColimits (Functor.diag FinVect) ∧
      (Functor.diag FinVect).IsDominant ∧ ¬ (Functor.diag FinVect).EssSurj :=
  ⟨finVect_isMultifusion, rat_prod_isMultifusion, rat_diag_monoidal, diag_additive,
    diag_linear ℚ, diag_faithful, diag_preservesFiniteLimits, diag_preservesFiniteColimits,
    rat_diag_isDominant, rat_diag_not_essSurj⟩

end Rational

end CategoryTheory.MultiBasicRationalDiagonal
