/-
Tests for the fusion coefficients `N_{jk}^i`.
-/
import Canon.CategoryTheory.Abelian.CompositionMultiplicity.Sanity
import Canon.CategoryTheory.Abelian.FusionCoefficient
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecG.CompositionMultiplicity
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the fusion coefficients

* `N_{jk}^i` is the multiplicity of `X_i` in every Jordan–Hölder series of `X_j ⊗ X_k`; the
  stated defaults.
* Values: tensor products that are simple, products with the unit object.
* Properties: invariance under isomorphism of the family, symmetry in a braided category, and
  for a system of representatives of the simple objects: finitely many non-zero coefficients
  for given lower indices, their sum is the length of `X_j ⊗ X_k`, and they are the structure
  constants of the Grothendieck ring, `[X_j] [X_k] = ∑ N_{jk}^i [X_i]`.
* The source's setting: multitensor categories, where every tensor product has a series.
* Examples: graded vector spaces of a finite group, with `N_{gh}^f = 1` for `f = g h` and `0`
  otherwise, not symmetric in the lower indices for the symmetric group on three letters;
  finite-dimensional vector spaces, with coefficients greater than one for families that are
  not simple; abelian groups, with a tensor product that is not semisimple.
* Link: in a multifusion category over an algebraically closed field, `N_{jk}^i` is the
  dimension of the space of morphisms from `X_i` to `X_j ⊗ X_k`, the fusion multiplicity
  `TensorCat.fusionCoeff`.
-/

namespace CategoryTheory.Abelian

open Limits MonoidalCategory TensorCat

universe w w' v u

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {I : Type w} (X : I → C)

/-! ### Independence of the series, and the defaults -/

/-- Property. The fusion coefficient does not depend on the series chosen: `N_{jk}^i` is the
number of quotients isomorphic to `X_i` in every Jordan–Hölder series of `X_j ⊗ X_k`. -/
theorem fusionCoeff_eq_seriesMultiplicity (i j l : I)
    {s : RelSeries (simpleQuotient (X j ⊗ X l))} (hs : IsJordanHolderSeries s) :
    fusionCoeff X i j l = seriesMultiplicity s (X i) :=
  compositionMultiplicity_eq hs (X i)

/-- Value (the stated default). `N_{jk}^i = 0` when `X_j ⊗ X_k` has no Jordan–Hölder
series. -/
theorem fusionCoeff_eq_zero_of_not_exists (i j l : I)
    (h : ¬ ∃ s : RelSeries (simpleQuotient (X j ⊗ X l)), IsJordanHolderSeries s) :
    fusionCoeff X i j l = 0 :=
  compositionMultiplicity_of_not_exists h (X i)

/-- Value (the stated default). `N_{jk}^i = 0` when `X_i` is not simple. -/
theorem fusionCoeff_eq_zero_of_not_simple (i j l : I) (h : ¬ Simple (X i)) :
    fusionCoeff X i j l = 0 :=
  compositionMultiplicity_eq_zero_of_not_simple _ h

/-! ### Values -/

open Classical in
/-- Value. When `X_j ⊗ X_k` is isomorphic to a simple object `S`, the coefficient `N_{jk}^i` is
`1` if `S` is isomorphic to `X_i` and `0` otherwise. -/
theorem fusionCoeff_of_iso_simple (i j l : I) {S : C} [Simple S] (e : X j ⊗ X l ≅ S) :
    fusionCoeff X i j l = if Nonempty (S ≅ X i) then 1 else 0 :=
  compositionMultiplicity_of_iso_simple e (X i)

/-- Value. When `X_j` is isomorphic to the unit object, `N_{jk}^i` is the multiplicity
`[X_k : X_i]`. -/
theorem fusionCoeff_of_iso_unit_left (i j l : I) (e : X j ≅ 𝟙_ C) :
    fusionCoeff X i j l = compositionMultiplicity (X l) (X i) :=
  compositionMultiplicity_congr (whiskerRightIso e (X l) ≪≫ λ_ (X l)) (Iso.refl (X i))

/-- Value. When `X_k` is isomorphic to the unit object, `N_{jk}^i` is the multiplicity
`[X_j : X_i]`. -/
theorem fusionCoeff_of_iso_unit_right (i j l : I) (e : X l ≅ 𝟙_ C) :
    fusionCoeff X i j l = compositionMultiplicity (X j) (X i) :=
  compositionMultiplicity_congr (whiskerLeftIso (X j) e ≪≫ ρ_ (X j)) (Iso.refl (X i))

/-- Value. Products with the unit object: in a family of pairwise non-isomorphic simple
objects with `X_o` isomorphic to the unit object, `N_{ok}^i = δ_{ik}`. -/
theorem fusionCoeff_unit_left [DecidableEq I] [∀ i, Simple (X i)]
    (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) {o : I} (e : X o ≅ 𝟙_ C) (i l : I) :
    fusionCoeff X i o l = if i = l then 1 else 0 := by
  classical
  rw [fusionCoeff_of_iso_simple X i o l (whiskerRightIso e (X l) ≪≫ λ_ (X l))]
  exact if_congr ⟨fun h => (hinj l i h).symm, fun h => h ▸ ⟨Iso.refl _⟩⟩ rfl rfl

/-- Value. Products with the unit object: in a family of pairwise non-isomorphic simple
objects with `X_o` isomorphic to the unit object, `N_{jo}^i = δ_{ij}`. -/
theorem fusionCoeff_unit_right [DecidableEq I] [∀ i, Simple (X i)]
    (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) {o : I} (e : X o ≅ 𝟙_ C) (i j : I) :
    fusionCoeff X i j o = if i = j then 1 else 0 := by
  classical
  rw [fusionCoeff_of_iso_simple X i j o (whiskerLeftIso (X j) e ≪≫ ρ_ (X j))]
  exact if_congr ⟨fun h => (hinj j i h).symm, fun h => h ▸ ⟨Iso.refl _⟩⟩ rfl rfl

/-! ### Properties -/

/-- Property. The coefficients depend on the family only up to isomorphism: another choice of
representatives `Y`, indexed by a set `J`, with `X_i ≅ Y_{σ i}`, has the same coefficients. -/
theorem fusionCoeff_congr {J : Type w'} (Y : J → C) (σ : I → J) (e : ∀ i, X i ≅ Y (σ i))
    (i j l : I) : fusionCoeff X i j l = fusionCoeff Y (σ i) (σ j) (σ l) :=
  compositionMultiplicity_congr (tensorIso (e j) (e l)) (e i)

/-- Property. In a braided category the coefficients are symmetric in the lower indices:
`N_{jk}^i = N_{kj}^i`. -/
theorem fusionCoeff_comm [BraidedCategory C] (i j l : I) :
    fusionCoeff X i j l = fusionCoeff X i l j :=
  compositionMultiplicity_congr (β_ (X j) (X l)) (Iso.refl (X i))

/-- Property. In a family of pairwise non-isomorphic objects, for given lower indices `j`, `k`
only finitely many coefficients `N_{jk}^i` are non-zero. -/
theorem finite_support_fusionCoeff (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) (j l : I) :
    (Function.support fun i => fusionCoeff X i j l).Finite :=
  finite_support_compositionMultiplicity X hinj (X j ⊗ X l)

/-- Property. For a family that contains exactly one object of each isomorphism class of
simple objects, every quotient of a Jordan–Hölder series of `X_j ⊗ X_k` is counted by exactly
one coefficient: the `N_{jk}^i` add up to the number of steps of the series. -/
theorem finsum_fusionCoeff (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) (j l : I)
    {s : RelSeries (simpleQuotient (X j ⊗ X l))} (hs : IsJordanHolderSeries s) :
    ∑ᶠ i, fusionCoeff X i j l = s.length :=
  finsum_compositionMultiplicity X hinj hsurj hs

/-- Property. A function `d` on objects with values in a ring that is additive on short exact
sequences and multiplicative on tensor products, such as a dimension, satisfies
`d(X_j) d(X_k) = ∑ N_{jk}^i d(X_i)` for a family that contains exactly one object of each
isomorphism class of simple objects. -/
theorem map_mul_map_eq_finsum {R : Type w'} [Ring R] (d : C → R)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → d S.X₂ = d S.X₁ + d S.X₃)
    (hmul : ∀ Y Z : C, d (Y ⊗ Z) = d Y * d Z) (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) (j l : I)
    (h : ∃ s : RelSeries (simpleQuotient (X j ⊗ X l)), IsJordanHolderSeries s) :
    d (X j) * d (X l) = ∑ᶠ i, fusionCoeff X i j l • d (X i) := by
  rw [← hmul]
  exact map_eq_finsum_compositionMultiplicity_nsmul X d hadd hinj hsurj h

/-- Property. The fusion coefficients are the structure constants of the Grothendieck ring in
the classes of the simple objects: `[X_j] [X_k] = ∑ N_{jk}^i [X_i]` for a family that contains
exactly one object of each isomorphism class of simple objects. -/
theorem mk_mul_mk_eq_finsum (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) (j l : I)
    (h : ∃ s : RelSeries (simpleQuotient (X j ⊗ X l)), IsJordanHolderSeries s) :
    (GrothendieckRing.mk (X j) * GrothendieckRing.mk (X l) : GrothendieckRing C) =
      ∑ᶠ i, fusionCoeff X i j l • GrothendieckRing.mk (X i) :=
  map_mul_map_eq_finsum X GrothendieckRing.mk (fun _ hS => GrothendieckRing.mk_shortExact hS)
    GrothendieckRing.mk_tensor hinj hsurj j l h

end General

/-! ### Multitensor categories: the setting of the source -/

section Multitensor

variable (k : Type w') [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {I : Type w} (X : I → C)

include k

/-- Property. In a multitensor category every object, so every tensor product `X_j ⊗ X_k`, has
a Jordan–Hölder series: the default value of the coefficients is not taken. -/
theorem multitensor_exists_isJordanHolderSeries (Y : C) :
    ∃ s : RelSeries (simpleQuotient Y), IsJordanHolderSeries s :=
  (exists_isJordanHolderSeries_iff_hasFiniteLength Y).2 (IsLocallyFinite.hasFiniteLength k Y)

/-- Property (the notion of the source). In a multitensor category with a system `X` of
representatives of the isomorphism classes of simple objects, `X_j ⊗ X_k` has a Jordan–Hölder
series, and for every such series `N_{jk}^i` is its number of quotients isomorphic to `X_i`. -/
theorem multitensor_fusionCoeff (i j l : I) :
    (∃ s : RelSeries (simpleQuotient (X j ⊗ X l)), IsJordanHolderSeries s) ∧
      ∀ s : RelSeries (simpleQuotient (X j ⊗ X l)), IsJordanHolderSeries s →
        fusionCoeff X i j l = Nat.card {n : Fin s.length //
          ∃ h : s n.castSucc ≤ s n.succ,
            Nonempty (cokernel (Subobject.ofLE (s n.castSucc) (s n.succ) h) ≅ X i)} :=
  ⟨multitensor_exists_isJordanHolderSeries k _, fun _ hs =>
    fusionCoeff_eq_seriesMultiplicity X i j l hs⟩

/-- Property. In a multitensor category with a system `X` of representatives of the isomorphism
classes of simple objects, the fusion coefficients are the structure constants of the
Grothendieck ring: `[X_j] [X_k] = ∑ N_{jk}^i [X_i]`. -/
theorem multitensor_mk_mul_mk_eq_finsum [∀ i, Simple (X i)]
    (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) (j l : I) :
    (GrothendieckRing.mk (X j) * GrothendieckRing.mk (X l) : GrothendieckRing C) =
      ∑ᶠ i, fusionCoeff X i j l • GrothendieckRing.mk (X i) :=
  mk_mul_mk_eq_finsum X hinj hsurj j l (multitensor_exists_isJordanHolderSeries k _)

end Multitensor

/-! ### Link with the fusion multiplicities of semisimple categories -/

section Semisimple

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [IsMultifusion k C] {I : Type w} (X : I → C)

/-- Link. In a multifusion category over an algebraically closed field, the fusion coefficient
`N_{jk}^i` of a family with `X_i` simple is the dimension of the space of morphisms from `X_i`
to `X_j ⊗ X_k`, that is the fusion multiplicity `TensorCat.fusionCoeff` of `X_j`, `X_k` and
`X_i`. -/
theorem tensorCat_fusionCoeff_eq (i j l : I) [Simple (X i)] :
    TensorCat.fusionCoeff k (X j) (X l) (X i) = fusionCoeff X i j l := by
  classical
  have hfin : ∀ Y Z : C, Module.Finite k (Y ⟶ Z) := IsLocallyFinite.finite_hom
  have hend : Module.finrank k (X i ⟶ X i) = 1 := finrank_endomorphism_simple_eq_one k (X i)
  have hiso : ∀ Y Z : C, Nonempty (Y ≅ Z) →
      Module.finrank k (X i ⟶ Y) = Module.finrank k (X i ⟶ Z) := by
    rintro Y Z ⟨e⟩
    exact (Linear.homCongr k (Iso.refl (X i)) e).finrank_eq
  have hbiprod : ∀ Y Z : C, Module.finrank k (X i ⟶ Y ⊞ Z) =
      Module.finrank k (X i ⟶ Y) + Module.finrank k (X i ⟶ Z) := by
    intro Y Z
    let e : (X i ⟶ Y ⊞ Z) ≃ₗ[k] (X i ⟶ Y) × (X i ⟶ Z) :=
      { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun p => biprod.lift p.1 p.2
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp
        left_inv := fun f => by
          apply biprod.hom_ext <;> simp
        right_inv := fun p => by simp }
    rw [e.finrank_eq, Module.finrank_prod]
  refine eq_compositionMultiplicity_of_additive (X i) (fun Y => Module.finrank k (X i ⟶ Y))
    (fun Y hY => ?_) (fun S hS => ?_) (fun S hS => ?_)
    (multitensor_exists_isJordanHolderSeries k (X j ⊗ X l))
  · have : Subsingleton (X i ⟶ Y) := ⟨fun f g => hY.eq_of_tgt f g⟩
    exact Module.finrank_zero_of_subsingleton
  · exact Semisimple.map_shortExact_of_map_biprod
      (fun Y => IsSemisimple.isSemisimpleObject Y) _ hiso hbiprod S hS
  · rw [finrank_hom_simple_of_finrank_end (X i) S hend]
    exact if_congr ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩ rfl rfl

end Semisimple

/-! ### Graded vector spaces of a finite group -/

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. For a finite group `G` the graded vector spaces `Vec_G^ω` form a multitensor
category, and the one-dimensional objects `δ_g` are a system of representatives of the
isomorphism classes of its simple objects. -/
theorem vecG_single_representatives :
    IsMultitensor k (VecG k ω) ∧ (∀ g : G, Simple (VecG.single k ω g)) ∧
      (∀ g h : G, Nonempty (VecG.single k ω g ≅ VecG.single k ω h) → g = h) ∧
        ∀ S : VecG k ω, Simple S → ∃ g : G, Nonempty (S ≅ VecG.single k ω g) := by
  refine ⟨inferInstance, fun g => inferInstance, fun g h => VecG.single_iso_iff.1, fun S hS => ?_⟩
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple S
  exact ⟨S.deg i, ⟨(asIso (VecG.incl S i)).symm⟩⟩

/-- Example. The fusion coefficients of the graded vector spaces of a finite group `G`, for the
system `δ_g` of representatives: `N_{gh}^f = 1` when `f = g h`, and `0` otherwise. -/
theorem fusionCoeff_vecG [DecidableEq G] (f g h : G) :
    letI := IsLocallyFinite.toAbelian k (VecG k ω)
    fusionCoeff (VecG.single k ω) f g h = if f = g * h then 1 else 0 :=
  (VecG.compositionMultiplicity_single_tensor_single k ω f g h).trans
    (if_congr eq_comm rfl rfl)

/-- Example. The lower indices are not interchangeable: for the graded vector spaces of the
symmetric group on three letters and the transpositions `a = (0 1)`, `b = (1 2)`,
`N_{ab}^{ab} = 1` and `N_{ba}^{ab} = 0`. -/
theorem fusionCoeff_vecG_perm_three :
    letI := IsLocallyFinite.toAbelian ℚ
      (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
    fusionCoeff (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 1 2) = 1 ∧
      fusionCoeff (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 1 2) (Equiv.swap 0 1) = 0 := by
  constructor
  · rw [fusionCoeff_vecG, if_pos rfl]
  · rw [fusionCoeff_vecG, if_neg (by decide)]

end VecG

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Example. In the category of finite-dimensional vector spaces, for a family `X` of spaces
with `X_i` of dimension one, `N_{jk}^i = dim X_j · dim X_k`: all quotients of a Jordan–Hölder
series of `X_j ⊗ X_k` are counted. -/
theorem fusionCoeff_fgModuleCat {I : Type w} (X : I → FGModuleCat.{u} k) (i j l : I)
    (hi : Module.finrank k (X i) = 1) :
    fusionCoeff X i j l = Module.finrank k (X j) * Module.finrank k (X l) := by
  obtain ⟨e⟩ : Nonempty (X i ≅ FGModuleCat.of k k) :=
    (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).2 (hi.trans (Module.finrank_self k).symm)
  rw [fusionCoeff, compositionMultiplicity_congr (Iso.refl _) e,
    compositionMultiplicity_fgModuleCat, fgModuleCat_finrank_tensorObj]

/-- Example. The one-dimensional space is a system of representatives of the simple
finite-dimensional vector spaces, and its only fusion coefficient is `1`. -/
theorem fusionCoeff_fgModuleCat_unit :
    fusionCoeff (fun _ : Unit => FGModuleCat.of k k) () () () = 1 := by
  rw [fusionCoeff_fgModuleCat k _ _ _ _ (Module.finrank_self k), Module.finrank_self, mul_one]

end Vec

/-! ### Abelian groups: a tensor product that is not semisimple -/

/-- Example. A tensor product that is not semisimple: in the category of abelian groups, for
the family `X = (ℤ/2, ℤ/4, ℤ)`, `N_{12}^0 = [ℤ/4 ⊗ ℤ : ℤ/2] = 2`. The coefficient counts the
quotients of a Jordan–Hölder series of `ℤ/4 ⊗ ℤ ≅ ℤ/4`, which is not a direct sum of two
copies of `ℤ/2`. -/
theorem fusionCoeff_zmod_four :
    fusionCoeff (![ModuleCat.of ℤ (ZMod 2), ModuleCat.of ℤ (ZMod 4), 𝟙_ (ModuleCat.{0} ℤ)] :
      Fin 3 → ModuleCat.{0} ℤ) 0 1 2 = 2 :=
  (fusionCoeff_of_iso_unit_right _ 0 1 2 (Iso.refl _)).trans compositionMultiplicity_zmod_four

end CategoryTheory.Abelian
