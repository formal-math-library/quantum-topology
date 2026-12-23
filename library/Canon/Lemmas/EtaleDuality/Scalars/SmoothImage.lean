import Canon.Lemmas.EtaleDuality.Coefficients.DirectImage
import Canon.Lemmas.EtaleDuality.Engine.GeometricPoint
import Canon.Lemmas.EtaleDuality.Recollement
import Canon.Lemmas.GeometricCanonicalBasis.SingleTriangle

/-!
# Smooth base change for sheaves that a power of a prime kills

Let `j` be an open immersion of noetherian schemes over an algebraically closed field in which `ℓ`
is invertible, and `L` a sheaf of modules on the open subscheme that a power of `ℓ` kills. The
inverse image of the derived direct image of `L` under a smooth morphism is the direct image of its
restriction to the preimage of the open subscheme. Restriction of scalars and dévissage reduce this
to sheaves of vector spaces over the field with `ℓ` elements.

## Main results

* `EtaleDuality.prop_of_pow_smul_eq_zero`: dévissage for the objects that a power of a number kills.
* `EtaleDuality.EtaleComplex.isIso_unit_of_restrictScalars`: complexes that are direct images from
  an open subscheme after restriction of scalars.
* `EtaleDuality.EtaleComplex.isIso_unit_pull_push`: smooth base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

section Devissage

variable {C : Type*} [Category* C] [Abelian C] {c m : ℕ}

/-- A property of objects that is closed under extensions holds for the objects that a power of `c`
kills, if it holds for those that `c` kills. -/
theorem prop_of_pow_smul_eq_zero (P : ObjectProperty C) [P.IsClosedUnderExtensions]
    (h : ∀ {L}, c • 𝟙 L = 0 → P L) {L : C} (hL : c ^ m • 𝟙 L = 0) : P L := by
  induction m generalizing L with
  | zero => exact h (by rw [← one_smul ℕ (𝟙 L), ← pow_zero c, hL, smul_zero])
  | succ m ih =>
    let f : L ⟶ L := c • 𝟙 L
    refine P.prop_X₂_of_shortExact (S := .mk (kernel.ι (cokernel.π f)) (cokernel.π f)
      (kernel.condition _)) { exact := ShortComplex.exact_kernel _ } (ih ?_) (h ?_)
    · have hf : Abelian.factorThruImage f ≫ kernel.ι (cokernel.π f) = f := Abelian.image.fac f
      refine (cancel_epi (Abelian.factorThruImage f)).1
        ((cancel_mono (kernel.ι (cokernel.π f))).1 ?_)
      rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, hf, comp_zero,
        zero_comp, ← hL, pow_succ, mul_smul]
    · refine (cancel_epi (cokernel.π f)).1 ?_
      rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← cokernel.condition f,
        Preadditive.nsmul_comp, Category.id_comp]

variable {C' C'' D : Type*} [HasDerivedCategory C] [Category* C'] [Abelian C']
  [HasDerivedCategory C'] [Category* C''] [Abelian C''] [HasDerivedCategory C''] [Category* D]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (F : C' ⥤ C) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (G : C'' ⥤ C) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (T : Plus C ⥤ D) [T.CommShift ℤ] [T.IsTriangulated]
  (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- Let all objects of `C` that `c` kills come from `C'`. If a triangulated property holds for all
complexes that come from `C'`, then it holds for the objects of `C''` that a power of `c` kills. -/
theorem prop_mapDerivedPlus_single (hF : ∀ {L : C}, c • 𝟙 L = 0 → F.essImage L)
    (h : ∀ K : Plus C', P (T.obj (F.mapDerivedPlus.obj K))) {L : C''} (hL : c ^ m • 𝟙 L = 0)
    (n : ℤ) : P (T.obj (G.mapDerivedPlus.obj ((Plus.singleFunctor C'' n).obj L))) := by
  have hP : ((P.inverseImage T).inverseImage (Plus.singleFunctor C 0)) (G.obj L) := by
    refine prop_of_pow_smul_eq_zero _ (fun hM ↦ ?_) (c := c) (m := m) ?_
    · obtain ⟨N, ⟨i⟩⟩ := hF hM
      exact P.prop_of_iso (T.mapIso ((mapDerivedPlusSingleIso F 0).app N ≪≫
        (Plus.singleFunctor C 0).mapIso i)) (h _)
    · rw [← G.map_id, ← G.map_nsmul, hL, G.map_zero]
  exact (P.inverseImage T).prop_of_iso
    (((Plus.singleFunctors C).shiftIso (-n) n 0 (neg_add_cancel n)).app (G.obj L) ≪≫
      ((mapDerivedPlusSingleIso G n).app L).symm) ((P.inverseImage T).le_shift (-n) _ hP)

end Devissage

namespace EtaleComplex

section Restriction

variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

/-- A complex is zero, if it is zero after restriction of scalars. -/
theorem isZero_of_restrictScalars {K : EtaleComplex B X}
    (h : IsZero ((EtaleSheaf.restrictScalars X φ).mapDerivedPlus.obj K)) : IsZero K := by
  rw [plus_isZero_iff] at h ⊢
  intro n
  let e := (mapDerivedCategoryHomologyIso (EtaleSheaf.restrictScalars X φ) n).app (Plus.ι.obj K)
  refine (IsZero.iff_id_eq_zero _).2 ((EtaleSheaf.restrictScalars X φ).map_injective ?_)
  exact ((h n).of_iso e.symm).eq_of_src _ _

/-- A complex is a direct image from an open subscheme, if it is one after restriction of scalars.
-/
theorem isIso_unit_of_restrictScalars (j : Y ⟶ X) [IsOpenImmersion j] {K : EtaleComplex B X}
    (h : (push A j).essImage ((EtaleSheaf.restrictScalars X φ).mapDerivedPlus.obj K)) :
    IsIso ((pullPushAdj B j).unit.app K) := by
  let ρ := (EtaleSheaf.restrictScalars X φ).mapDerivedPlus
  obtain ⟨C, b, c, hT⟩ := distinguished_cocone_triangle ((pullPushAdj B j).unit.app K)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_restrictScalars φ ?_)
  have h₁ : IsZero ((pull B j).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull B j).map_distinguished _ hT)).2
      (inferInstanceAs (IsIso ((pull B j).map ((pullPushAdj B j).unit.app K))))
  obtain ⟨i⟩ := nonempty_restrictScalars_push_iso φ j
  obtain ⟨i'⟩ := nonempty_restrictScalars_pull_iso φ j
  have h₂ : (push A j).essImage (ρ.obj C) :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ (ρ.map_distinguished _ hT) h ⟨_, ⟨i.app _⟩⟩
  have h₃ : IsIso ((pullPushAdj A j).unit.app (ρ.obj C)) :=
    (Adjunction.isIso_unit_app_iff_mem_essImage _).2 h₂
  exact ((push A j).map_isZero (((EtaleSheaf.restrictScalars Y φ).mapDerivedPlus.map_isZero
    h₁).of_iso (i'.app C))).of_iso (@asIso _ _ _ _ _ h₃)

/-- The étale sheaves of modules that a number `c` kills are sheaves of modules over `A ⧸ c`. -/
theorem essImage_restrictScalars_natCast {c : ℕ} {L : EtaleSheaf A X} (hL : c • 𝟙 L = 0) :
    (EtaleSheaf.restrictScalars X (Ideal.Quotient.mk (Ideal.span {(c : A)}))).essImage L :=
  EtaleSheaf.essImage_restrictScalars ((Nat.cast_smul_eq_nsmul A c _).trans hL)

end Restriction

section Smooth

variable {X Y X' Y' : Scheme.{u}} {j : Y ⟶ X} {g : X' ⟶ X} {j' : Y' ⟶ X'} {A B : Type u}
  [CommRing A]

/-- An inverse image of a derived direct image is a direct image from an open subscheme, if it is
one after restriction of scalars. -/
theorem isIso_unit_pull_push_of_restrictScalars [CommRing B] [IsOpenImmersion j'] (φ : A →+* B)
    {K : EtaleComplex B Y} (h : (push A j').essImage
      ((push A j ⋙ pull A g).obj ((EtaleSheaf.restrictScalars Y φ).mapDerivedPlus.obj K))) :
    IsIso ((pullPushAdj B j').unit.app ((pull B g).obj ((push B j).obj K))) := by
  obtain ⟨a⟩ := nonempty_restrictScalars_push_iso φ j
  obtain ⟨b⟩ := nonempty_restrictScalars_pull_iso φ g
  exact isIso_unit_of_restrictScalars φ j' (ObjectProperty.prop_of_iso _
    ((pull A g).mapIso (a.app K) ≪≫ b.app ((push B j).obj K)) h)

/-- Smooth base change for complexes of vector spaces over a finite field, as complexes of modules.
-/
theorem essImage_pull_push_restrictScalars {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) [IsNoetherian X] [IsNoetherian X'] (s : X ⟶ Spec (.of k))
    [IsOpenImmersion j] [Smooth g] {g' : Y' ⟶ Y} (sq : IsPullback g' j' j g) [Field B] [Finite B]
    [Algebra (ZMod ℓ) B] (φ : A →+* B) (K : EtaleComplex B Y) : (push A j').essImage
      ((push A j ⋙ pull A g).obj ((EtaleSheaf.restrictScalars Y φ).mapDerivedPlus.obj K)) := by
  have : IsNoetherian Y := isNoetherian_of_finiteType j
  have := isIso_baseChange_smooth hℓ s sq K
  obtain ⟨a⟩ := nonempty_restrictScalars_push_iso φ j
  obtain ⟨b⟩ := nonempty_restrictScalars_pull_iso φ g
  obtain ⟨c⟩ := nonempty_restrictScalars_push_iso φ j'
  exact ⟨_, ⟨c.app ((pull B g').obj K) ≪≫ (EtaleSheaf.restrictScalars X' φ).mapDerivedPlus.mapIso
    (asIso ((baseChange sq.w).app K)).symm ≪≫ (b.app ((push B j).obj K)).symm ≪≫
      (pull A g).mapIso (a.app K).symm⟩⟩

end Smooth

/-- The inverse image of a derived direct image from an open subscheme, under a smooth morphism, is
the direct image of its restriction. -/
theorem isIso_unit_pull_push {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) {X Y X' Y' : Scheme.{0}} [IsNoetherian X] [IsNoetherian X']
    (s : X ⟶ Spec (.of k)) {j : Y ⟶ X} [IsOpenImmersion j] {g : X' ⟶ X} [Smooth g] {j' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} (sq : IsPullback g' j' j g) {R : Type} [CommRing R] {L : EtaleSheaf R Y} {m : ℕ}
    (hL : (ℓ : R) ^ m • 𝟙 L = 0) (n : ℤ) : IsIso ((pullPushAdj R j').unit.app
      ((pull R g).obj ((push R j).obj ((Plus.singleFunctor _ n).obj L)))) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq ‹_›
  let I : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  let e : ℤ ⧸ I ≃+* ZMod ℓ := Int.quotientSpanNatEquivZMod ℓ
  have : Finite (ℤ ⧸ I) := .of_equiv _ e.symm.toEquiv
  let : Algebra (ZMod ℓ) (ℤ ⧸ I) := e.symm.toRingHom.toAlgebra
  refine isIso_unit_pull_push_of_restrictScalars (Int.castRingHom R) (prop_mapDerivedPlus_single
    (EtaleSheaf.restrictScalars Y (Ideal.Quotient.mk I)) (EtaleSheaf.restrictScalars Y _)
    (push ℤ j ⋙ pull ℤ g) _ essImage_restrictScalars_natCast
    (essImage_pull_push_restrictScalars hℓ s sq _) (c := ℓ) (m := m) ?_ n)
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hL

end EtaleComplex

end EtaleDuality
