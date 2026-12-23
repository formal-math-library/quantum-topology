import Canon.CategoryTheory.Enriched.DGQuasiIso
import Canon.CategoryTheory.Enriched.DifferentialGraded.Sanity
import Canon.Lemmas.CategoryTheory.Enriched.DualNumberDG
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Tests for quasi-isomorphisms of a differential graded category

General properties (inverse up to boundaries, two out of three, invariance under boundaries), the
differential graded category of the dual numbers `k[ε]` with `d ε = c`, where the
quasi-isomorphisms are the scalars invertible modulo `c`, the differential graded category of
chain complexes, where they are the homotopy equivalences, and the comparison with
`ChainDGCategory.quasiIso`.
-/

namespace CategoryTheory

namespace EnrichedDGCategory

namespace QuasiIsoSanity

universe w v u

section General

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- A morphism `f` of `Z⁰C` is a quasi-isomorphism exactly when some morphism `g` of `Z⁰C` is
inverse to it up to boundaries: `g ∘ f - 1` and `f ∘ g - 1` are boundaries of elements of
degree `1`. -/
theorem quasiIso_iff_exists_inverse_up_to_boundary {X Y : ZeroCycles k C} (f : X ⟶ Y) :
    quasiIso k C f ↔ ∃ g : Y ⟶ X,
      (∃ z : (hom (k := k) X.as X.as).X 1,
        ((hom (k := k) X.as X.as).d 1 0).hom z = Subtype.val (f ≫ g) - Subtype.val (𝟙 X)) ∧
      ∃ w : (hom (k := k) Y.as Y.as).X 1,
        ((hom (k := k) Y.as Y.as).d 1 0).hom w = Subtype.val (g ≫ f) - Subtype.val (𝟙 Y) :=
  isIso_homotopyCategory_map_iff f

/-- An isomorphism of `Z⁰C` is a quasi-isomorphism. -/
theorem quasiIso_of_isIso {X Y : ZeroCycles k C} (f : X ⟶ Y) [IsIso f] : quasiIso k C f :=
  Functor.map_isIso (Quotient.functor (homotopyRel k C)) f

/-- The identities are quasi-isomorphisms. -/
theorem quasiIso_id (X : ZeroCycles k C) : quasiIso k C (𝟙 X) :=
  quasiIso_of_isIso (𝟙 X)

/-- Quasi-isomorphisms contain the identities, are closed under composition, and satisfy two out
of three: if `f ≫ g` and one of `f`, `g` are quasi-isomorphisms, then so is the other. -/
theorem quasiIso_hasTwoOutOfThreeProperty : (quasiIso k C).HasTwoOutOfThreeProperty :=
  inferInstanceAs ((MorphismProperty.isomorphisms _).inverseImage
    (Quotient.functor (homotopyRel k C))).HasTwoOutOfThreeProperty

/-- Being a quasi-isomorphism depends only on the class modulo boundaries. -/
theorem quasiIso_iff_of_boundary {X Y : ZeroCycles k C} (f g : X ⟶ Y)
    (z : (hom (k := k) X.as Y.as).X 1)
    (hz : ((hom (k := k) X.as Y.as).d 1 0).hom z = Subtype.val f - Subtype.val g) :
    quasiIso k C f ↔ quasiIso k C g := by
  have h : (Quotient.functor (homotopyRel k C)).map f =
      (Quotient.functor (homotopyRel k C)).map g :=
    Quotient.sound _ ⟨z, hz⟩
  unfold quasiIso
  rw [h]

/-- If the identities of `X` and `Y` are boundaries, then every morphism `X ⟶ Y` of `Z⁰C` is a
quasi-isomorphism: both objects are zero in `H⁰C`. -/
theorem quasiIso_of_id_boundary {X Y : ZeroCycles k C}
    (hX : ∃ z : (hom (k := k) X.as X.as).X 1,
      ((hom (k := k) X.as X.as).d 1 0).hom z = Subtype.val (𝟙 X))
    (hY : ∃ w : (hom (k := k) Y.as Y.as).X 1,
      ((hom (k := k) Y.as Y.as).d 1 0).hom w = Subtype.val (𝟙 Y)) (f : X ⟶ Y) :
    quasiIso k C f := by
  obtain ⟨z, hz⟩ := hX
  obtain ⟨w, hw⟩ := hY
  refine (quasiIso_iff_exists_inverse_up_to_boundary f).2 ⟨⟨0, zero_mem _⟩, ⟨-z, ?_⟩, ⟨-w, ?_⟩⟩
  · rw [map_neg, hz]
    exact (zero_sub _).symm.trans (congrArg (· - Subtype.val (𝟙 X))
      (LinearMap.map_zero₂ (comp (k := k) 0 0 0 rfl) (Subtype.val f)).symm)
  · rw [map_neg, hw]
    exact (zero_sub _).symm.trans (congrArg (· - Subtype.val (𝟙 Y))
      (map_zero (comp (k := k) 0 0 0 rfl (Subtype.val f))).symm)

end General

section DualNumber

variable {k : Type u} [CommRing k]

/-- The example: the dual numbers `k[ε]` as a differential graded category with the one object
`DualNumberObj.pt`. Its morphisms of degree `n` are the dual numbers `a + b ε` with `a = 0`
unless `n = 0` and `b = 0` unless `n = 1`. -/
theorem dualNumber_hom_X (c : k) (n : ℤ) :
    (hom (k := k) (DualNumberObj.pt (c := c)) DualNumberObj.pt).X n =
      ModuleCat.of k (dualNumberDeg k n) ∧
    ∀ x : DualNumber k, x ∈ dualNumberDeg k n ↔ (n ≠ 0 → x.fst = 0) ∧ (n ≠ 1 → x.snd = 0) :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The differential of the example is `a + b ε ↦ c b`, so that `d ε = c`. -/
theorem dualNumber_d_apply (c : k) (n : ℤ) (x : dualNumberDeg k (n + 1)) :
    Subtype.val (((hom (k := k) (DualNumberObj.pt (c := c)) DualNumberObj.pt).d (n + 1) n).hom x) =
      TrivSqZeroExt.inl (c * (Subtype.val x).snd) :=
  (dualNumberDif_apply c rfl x).trans
    (TrivSqZeroExt.ext (fst_dualNumberD c _) (snd_dualNumberD c _))

/-- The composition of the example is the product of dual numbers, and its identity is `1`. -/
theorem dualNumber_comp_apply (c : k) (p q : ℤ) (g : dualNumberDeg k p) (f : dualNumberDeg k q) :
    Subtype.val (comp (k := k) (X := DualNumberObj.pt (c := c)) (Y := DualNumberObj.pt)
      (Z := DualNumberObj.pt) p q (p + q) rfl g f) = Subtype.val g * Subtype.val f ∧
    Subtype.val (id (k := k) (DualNumberObj.pt (c := c))) = (1 : DualNumber k) :=
  ⟨rfl, rfl⟩

/-- The endomorphisms of the object of the example in `Z⁰` are the scalars: `dualNumberZ c a` is
the scalar `a`, every endomorphism is of this form, and they compose by multiplication. -/
theorem dualNumberZ_spec (c : k) :
    (∀ a, ((Subtype.val (dualNumberZ c a) : dualNumberDeg k 0) : DualNumber k) =
      TrivSqZeroExt.inl a) ∧
    (∀ f : dualNumberPt c ⟶ dualNumberPt c, ∃! a, f = dualNumberZ c a) ∧
    ∀ a b, dualNumberZ c a ≫ dualNumberZ c b = dualNumberZ c (b * a) :=
  ⟨fun _ ↦ rfl, fun f ↦ (exists_eq_dualNumberZ c f).elim fun a ha ↦
    ⟨a, ha, fun _ hb ↦ dualNumberZ_injective c (hb.symm.trans ha)⟩, dualNumberZ_comp c⟩

/-- In the differential graded category of the dual numbers `k[ε]` with `d ε = c`, two scalars
have the same class in `H⁰` exactly when they differ by a multiple of `c`. -/
theorem homotopyCategory_map_dualNumberZ_eq_iff (c a b : k) :
    (Quotient.functor (homotopyRel k (DualNumberObj c))).map (dualNumberZ c a) =
        (Quotient.functor (homotopyRel k (DualNumberObj c))).map (dualNumberZ c b) ↔
      ∃ z, c * z = a - b :=
  (Quotient.functor_map_eq_iff _ _ _).trans (homotopyRel_dualNumberZ_iff c a b)

/-- For the dual numbers `k[ε]` with `d ε = c`, the scalar `a` is a quasi-isomorphism exactly
when it is invertible modulo `c`. -/
theorem quasiIso_dualNumberZ_iff (c a : k) :
    quasiIso k (DualNumberObj c) (dualNumberZ c a) ↔ ∃ b z, a * b = 1 + c * z :=
  isIso_map_dualNumberZ_iff c a

/-- With the zero differential, the quasi-isomorphisms are the isomorphisms: the units. -/
theorem quasiIso_dualNumberZ_zero_iff (a : k) :
    quasiIso k (DualNumberObj (0 : k)) (dualNumberZ 0 a) ↔ IsUnit a := by
  rw [quasiIso_dualNumberZ_iff]
  constructor
  · rintro ⟨b, z, h⟩
    exact IsUnit.of_mul_eq_one b (by rw [h, zero_mul, add_zero])
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    exact ⟨b, 0, by rw [hb, zero_mul, add_zero]⟩

/-- When `d ε = 1` the dual numbers are acyclic and every scalar is a quasi-isomorphism. -/
theorem quasiIso_dualNumberZ_one (a : k) : quasiIso k (DualNumberObj (1 : k)) (dualNumberZ 1 a) :=
  (quasiIso_dualNumberZ_iff 1 a).2 ⟨0, -1, by ring⟩

/-- Over the field `ℚ`, with `d ε = 1`: the zero endomorphism is a quasi-isomorphism that is not
an isomorphism of `Z⁰`. -/
theorem quasiIso_zero_and_not_isIso :
    quasiIso ℚ (DualNumberObj (1 : ℚ)) (dualNumberZ 1 0) ∧ ¬ IsIso (dualNumberZ (1 : ℚ) 0) :=
  ⟨quasiIso_dualNumberZ_one 0, fun h ↦ not_isUnit_zero ((isIso_dualNumberZ_iff 1 0).1 h)⟩

/-- Over the field `ℚ`, with the zero differential: the zero endomorphism is not a
quasi-isomorphism. -/
theorem not_quasiIso_zero : ¬ quasiIso ℚ (DualNumberObj (0 : ℚ)) (dualNumberZ 0 0) := fun h ↦
  not_isUnit_zero ((quasiIso_dualNumberZ_zero_iff 0).1 h)

/-- Over `ℤ`, with the zero differential: `2` is not a quasi-isomorphism, although its class is
cancellable on both sides. -/
theorem not_quasiIso_two : ¬ quasiIso ℤ (DualNumberObj (0 : ℤ)) (dualNumberZ 0 2) := fun h ↦ by
  have h2 := (quasiIso_dualNumberZ_zero_iff (2 : ℤ)).1 h
  rw [Int.isUnit_iff] at h2
  omega

/-- Over `ℤ`, with `d ε = 5`: `2` is a quasi-isomorphism, with inverse `3` up to the boundary
`5 = d ε`; it is not an isomorphism of `Z⁰`. -/
theorem quasiIso_two_mod_five_and_not_isIso :
    quasiIso ℤ (DualNumberObj (5 : ℤ)) (dualNumberZ 5 2) ∧ ¬ IsIso (dualNumberZ (5 : ℤ) 2) := by
  refine ⟨(quasiIso_dualNumberZ_iff 5 2).2 ⟨3, 1, by norm_num⟩, fun h ↦ ?_⟩
  have h2 := (isIso_dualNumberZ_iff (5 : ℤ) 2).1 h
  rw [Int.isUnit_iff] at h2
  omega

/-- Over `ℤ`, with `d ε = 5`: the scalar `5`, which is a boundary, is not a
quasi-isomorphism. -/
theorem not_quasiIso_five_mod_five :
    ¬ quasiIso ℤ (DualNumberObj (5 : ℤ)) (dualNumberZ 5 5) := fun h ↦ by
  obtain ⟨b, z, hz⟩ := (quasiIso_dualNumberZ_iff (5 : ℤ) 5).1 h
  omega

end DualNumber

section ChainComplexes

open DifferentialGradedSanity ChainComplex CochainComplex.HomComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- In the differential graded category of chain complexes in a preadditive category `A`
(`DifferentialGradedSanity.chDG`), a chain map is a quasi-isomorphism exactly when its class in
Mathlib's homotopy category of `A` is invertible, that is, when it is a homotopy equivalence. -/
theorem quasiIso_chToC0_iff {M N : ChainComplex A ℤ} (φ : M ⟶ N) :
    quasiIso ℤ (ChainComplex A ℤ) (chToC0 φ) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        ((cochainComplexEquivalence A).functor.map φ)) := by
  have hid : ∀ P : ChainComplex A ℤ,
      (Quotient.functor (homotopyRel ℤ (ChainComplex A ℤ))).map (chToC0 (𝟙 P)) = 𝟙 _ := fun P ↦ by
    rw [← Functor.map_id]
    exact congrArg _ (Subtype.ext (by
      change Cochain.ofHom ((cochainComplexEquivalence A).functor.map (𝟙 P)) =
        Cochain.ofHom (𝟙 _)
      rw [Functor.map_id]))
  constructor
  · intro (h : IsIso _)
    obtain ⟨g, hg⟩ := (Quotient.functor (homotopyRel ℤ (ChainComplex A ℤ))).map_surjective
      (inv ((Quotient.functor (homotopyRel ℤ (ChainComplex A ℤ))).map (chToC0 φ)))
    obtain ⟨ψ, rfl⟩ := (chToC0_bijective N M).2 g
    refine ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
      ((cochainComplexEquivalence A).functor.map ψ), ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_id, ← Functor.map_id,
        ← chDG_homotopyCategory_map_eq_iff, chToC0_comp, Functor.map_comp, hg, IsIso.hom_inv_id,
        hid]
    · rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_id, ← Functor.map_id,
        ← chDG_homotopyCategory_map_eq_iff, chToC0_comp, Functor.map_comp, hg, IsIso.inv_hom_id,
        hid]
  · intro h
    obtain ⟨ψ', hψ'⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
      (inv ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        ((cochainComplexEquivalence A).functor.map φ)))
    obtain ⟨ψ, rfl⟩ := (cochainComplexEquivalence A).functor.map_surjective ψ'
    refine ⟨(Quotient.functor (homotopyRel ℤ (ChainComplex A ℤ))).map (chToC0 ψ), ?_, ?_⟩
    · rw [← Functor.map_comp, ← chToC0_comp, ← hid, chDG_homotopyCategory_map_eq_iff,
        Functor.map_comp, Functor.map_comp, hψ', IsIso.hom_inv_id, Functor.map_id, Functor.map_id]
    · rw [← Functor.map_comp, ← chToC0_comp, ← hid, chDG_homotopyCategory_map_eq_iff,
        Functor.map_comp, Functor.map_comp, hψ', IsIso.inv_hom_id, Functor.map_id, Functor.map_id]

end ChainComplexes

section ChainDG

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- A morphism of a `ChainDGCategory` is closed of degree `0` (`ChainDGCategory.closedDegZero`)
exactly when it underlies a morphism of `Z⁰` of its morphism complexes. -/
theorem closedDegZero_iff_exists_underlying {X Y : C} (f : X ⟶ Y) :
    ChainDGCategory.closedDegZero C f ↔
      ∃ g : ZeroCycles.mk (k := R) (C := ChainDGCategory.Enriched C) X ⟶ .mk Y,
        ((Subtype.val g : ChainDGCategory.homDeg X Y 0) : X ⟶ Y) = f := by
  constructor
  · intro hf
    exact ⟨(ChainDGCategory.toUnderlying C).map (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f, hf⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g', rfl⟩ := (ChainDGCategory.toUnderlying_map_bijective (C := C) ⟨X⟩ ⟨Y⟩).2 g
    exact g'.property

/-- The quasi-isomorphisms of a `ChainDGCategory` (`ChainDGCategory.quasiIso`) are the
quasi-isomorphisms of the differential graded category of its morphism complexes. -/
theorem quasiIso_toUnderlying_map_iff {X Y : ChainDGCategory.ZeroCycleCategory C} (f : X ⟶ Y) :
    quasiIso R (ChainDGCategory.Enriched C) ((ChainDGCategory.toUnderlying C).map f) ↔
      ChainDGCategory.quasiIso C f :=
  ChainDGCategory.isIso_map_toUnderlying_map_iff f

end ChainDG

end QuasiIsoSanity

end EnrichedDGCategory

end CategoryTheory
