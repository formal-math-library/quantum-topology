import Canon.CategoryTheory.Monoidal.TensorCategory.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.Examples.GroupoidGraded
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.RepresentationTheory.FDRep
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Canon.Lemmas.Categorification.BasedRingDuality
import Canon.Lemmas.Categorification.VecGroupRing
import Canon.TensorCat.CategorificationEquivalence
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity

universe w v u u' v'

namespace CategoryTheory.TensorCategoryGrothendieckSanity

open MonoidalCategory Limits VecGroupRing

section JordanHolder

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The quotient `B / A` is `B` when `A = ⊥`. -/
noncomputable def cokernelOfLEIso {X : C} (A B : Subobject X) (h : A ≤ B) (hA : A = ⊥) :
    cokernel (Subobject.ofLE A B h) ≅ (B : C) := by
  subst hA
  exact cokernelIsoOfEq (((isZero_zero C).of_iso Subobject.botCoeIsoZero).eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget

/-- The subobject `⊤` of `X` is `X`. -/
noncomputable def topIso {X : C} (B : Subobject X) (hB : B = ⊤) : (B : C) ≅ X := by
  subst hB
  exact asIso (⊤ : Subobject X).arrow

/-- A step with simple quotient is strict. -/
theorem ne_of_simple {X : C} {A B : Subobject X} (h : A ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B h))) : A ≠ B := by
  rintro rfl
  have : Epi (Subobject.ofLE A A h) := by rw [Subobject.ofLE_refl]; infer_instance
  exact @Simple.not_isZero _ _ _ _ hs (isZero_cokernel_of_epi _)

/-- The series `0 ⊂ X` of a simple object. -/
noncomputable def singleSeries (X : C) [Simple X] : JordanHolderSeries X where
  length := 1
  toFun := ![⊥, ⊤]
  step i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change ∃ h : (⊥ : Subobject X) ≤ ⊤, Simple (cokernel (Subobject.ofLE ⊥ ⊤ h))
    exact ⟨bot_le, Simple.of_iso (cokernelOfLEIso ⊥ ⊤ bot_le rfl ≪≫ topIso ⊤ rfl)⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- Every Jordan–Hölder series of a simple object has length `1`. -/
theorem length_eq_one_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) :
    s.length = 1 := by
  rcases s with ⟨⟨n, f, step⟩, hh, hl⟩
  change f 0 = ⊥ at hh
  change f (Fin.last n) = ⊤ at hl
  have hlt : ∀ i : Fin n, f i.castSucc < f i.succ := fun i => by
    obtain ⟨h, hs⟩ := step i
    exact lt_of_le_of_ne h (ne_of_simple h hs)
  change n = 1
  match n, f, hlt, hh, hl with
  | 0, f, _, hh, hl => exact absurd (hh.symm.trans hl) bot_ne_top
  | 1, _, _, _, _ => rfl
  | m + 2, f, hlt, hh, _ =>
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hlt ⟨0, by omega⟩
    have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hlt ⟨1, by omega⟩
    have h1 : f ⟨1, by omega⟩ = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (ne_of_gt (lt_of_eq_of_lt hh.symm h01))
    exact absurd (h1 ▸ h12) not_top_lt

/-- Every factor of a series of a simple object `X` is `X`. -/
theorem factor_iso_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) (i : Fin s.length) :
    Nonempty (s.factor i ≅ X) := by
  have hl := length_eq_one_of_simple s
  have hc : i.castSucc = 0 :=
    Fin.ext (by simp only [Fin.val_castSucc, Fin.coe_ofNat_eq_mod, Nat.zero_mod]; omega)
  have hs : i.succ = Fin.last s.length :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
  exact ⟨cokernelOfLEIso _ _ _ (hc ▸ s.head_eq_bot) ≪≫ topIso _ (hs ▸ s.last_eq_top)⟩

/-- The basis element `[S] ∈ Gr(C)` of a simple object. -/
abbrev basisClass (S : C) [Simple S] : simpleIsoClasses C :=
  ⟨_root_.Quotient.mk _ S, S, ‹_›, rfl⟩

/-- The class of a simple object `S` in `Gr(C)` is the basis element `[S]`. -/
theorem of_simple (S : C) [Simple S] :
    SimpleGrothendieckGroup.of S = Finsupp.single (basisClass S) 1 := by
  have hn : Nonempty (JordanHolderSeries S) := ⟨singleSeries S⟩
  rw [SimpleGrothendieckGroup.of, dif_pos hn, JordanHolderSeries.grothendieckClass]
  have h : ∀ i : Fin hn.some.length,
      (Finsupp.single ⟨_root_.Quotient.mk _ (hn.some.factor i), hn.some.factor i,
        Exists.snd (hn.some.step i), rfl⟩ 1 : SimpleGrothendieckGroup C) =
      Finsupp.single (basisClass S) 1 := fun i =>
    congrArg (fun x => Finsupp.single x (1 : ℤ))
      (Subtype.ext (_root_.Quotient.sound (factor_iso_of_simple hn.some i)))
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    length_eq_one_of_simple, one_smul]

/-- The class of a zero object is `0`. -/
theorem of_isZero {X : C} (hX : IsZero X) : SimpleGrothendieckGroup.of X = 0 := by
  have := Subobject.subsingleton_of_isZero hX
  have hn : Nonempty (JordanHolderSeries X) :=
    ⟨⟨RelSeries.singleton _ ⊥, rfl, Subsingleton.elim _ _⟩⟩
  rw [SimpleGrothendieckGroup.of, dif_pos hn, JordanHolderSeries.grothendieckClass]
  have hl : hn.some.length = 0 := by
    by_contra h
    obtain ⟨_, hs⟩ := hn.some.step ⟨0, by omega⟩
    exact ne_of_simple _ hs (Subsingleton.elim _ _)
  have : IsEmpty (Fin hn.some.length) := by rw [hl]; infer_instance
  exact Finset.sum_of_isEmpty _

end JordanHolder

section FusionRule

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- Characterisation: when `X_i ⊗ X_j` is simple, the fusion product `X_i X_j` is the basis
element `[X_i ⊗ X_j]` (left factor `X_i`, right factor `X_j`).
Catalogue: qt-con-fusion-rules-of-a-multiring-category. -/
theorem fusionMul_single_of_simple (i j : simpleIsoClasses C) [Simple (i.1.out ⊗ j.1.out)] :
    SimpleGrothendieckGroup.fusionMul (Finsupp.single i 1) (Finsupp.single j 1) =
      Finsupp.single (basisClass (i.1.out ⊗ j.1.out)) 1 := by
  simp only [SimpleGrothendieckGroup.fusionMul, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_zsmul]
  exact of_simple _

/-- Characterisation: for a simple unit, `[𝟙] X = X` for every simple `X`.
Catalogue: qt-con-fusion-rules-of-a-multiring-category. -/
theorem fusionMul_unit [Simple (𝟙_ C)] (S : C) [Simple S] :
    SimpleGrothendieckGroup.fusionMul (Finsupp.single (basisClass (𝟙_ C)) 1)
      (Finsupp.single (basisClass S) 1) = Finsupp.single (basisClass S) 1 := by
  obtain ⟨e₁⟩ : Nonempty ((basisClass (𝟙_ C)).1.out ≅ 𝟙_ C) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)
  obtain ⟨e₂⟩ : Nonempty ((basisClass S).1.out ≅ S) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid C) S
  have e := tensorIso e₁ e₂ ≪≫ λ_ S
  have hne : Nonempty ((basisClass (𝟙_ C)).1.out ⊗ (basisClass S).1.out ≅ S) := ⟨e⟩
  have : Simple ((basisClass (𝟙_ C)).1.out ⊗ (basisClass S).1.out) := Simple.of_iso e
  rw [fusionMul_single_of_simple]
  exact congrArg (fun x => Finsupp.single x (1 : ℤ)) (Subtype.ext (_root_.Quotient.sound hne))

/-- Degenerate: `X_i X_j = 0` when `X_i ⊗ X_j = 0` (e.g. `1_i 1_j`, `i ≠ j`, in a multiring
category).
Catalogue: qt-con-fusion-rules-of-a-multiring-category. -/
theorem fusionMul_eq_zero (i j : simpleIsoClasses C) (h : IsZero (i.1.out ⊗ j.1.out)) :
    SimpleGrothendieckGroup.fusionMul (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
  simp only [SimpleGrothendieckGroup.fusionMul, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_zsmul]
  exact of_isZero h

end FusionRule

section Categorification

variable {ι A : Type*} [Ring A] {R : BasedRing ι A} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsMultifusionCategory k D]

/-- Characterisation: two categorifications of the same based ring are Grothendieck equivalent
(`K₀(C) ≅ K₀(D)` matching simple classes onto simple classes).
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem isGrothendieckEquivalent_of_categorification (c : R.Categorification k C)
    (d : R.Categorification k D) : IsGrothendieckEquivalent C D := by
  refine ⟨c.ringEquiv.symm.trans d.ringEquiv, fun i => ⟨d.basisEquiv (c.basisEquiv.symm i), ?_⟩,
    fun j => ⟨c.basisEquiv (d.basisEquiv.symm j), ?_⟩⟩
  · have h := c.ringEquiv_basis (c.basisEquiv.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [RingEquiv.trans_apply, ← h, RingEquiv.symm_apply_apply, d.ringEquiv_basis]
  · have h := d.ringEquiv_basis (d.basisEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [RingEquiv.symm_trans_apply, ← h, RingEquiv.symm_apply_apply, RingEquiv.symm_symm,
      c.ringEquiv_basis]

/-- Characterisation: the basis element `1` of a unital based ring corresponds to a simple object
whose class is `[𝟙] = 1`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem cls_basisEquiv_of_basis_eq_one (c : R.Categorification k C) {i₀ : ι}
    (h : R.basis i₀ = 1) : GrothendieckRing.cls (c.basisEquiv i₀).1.out = 1 := by
  rw [← c.ringEquiv_basis, h, map_one]

end Categorification

section VecG

attribute [local instance] Abelian.hasFiniteBiproducts

open Classical

variable {H : Type} [Group H] [Fintype H]

variable (H) in
/-- `Vec_H` categorifies the based ring `ℤH`: `K₀(Vec_H) ≅ ℤH` by the graded dimension, and the
basis element `h` goes to the class of the simple object `δ_h`. -/
noncomputable def vecGCategorification : (groupRingBasedRing H).Categorification ℚ (VecG H) where
  ringEquiv := grothendieckRingEquivVecG
  basisEquiv := Equiv.ofBijective _ simpleClassOf_bijective
  ringEquiv_basis h := by
    rw [grothendieckRingEquivVecG, RingEquiv.symm_apply_eq]
    change _ = gdimK0 _
    rw [gdimK0_cls, Equiv.ofBijective_apply]
    exact ((gdim_eq_of_iso (Classical.choice (_root_.Quotient.mk_out
      (s := isIsomorphicSetoid (VecG H)) (Groupoid.simple ℚ (deg h))))).trans (gdim_simple h)).symm
  basisEquiv_dual g := by
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
    exact nonempty_iso_rightDual_simpleClassOf g

/-- Inhabitant: `Vec_{ℤ/3}` categorifies `ℤ[ℤ/3]`, whose involution exchanges the two basis
elements other than `1`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem nonempty_categorification_vecZ3 :
    Nonempty ((groupRingBasedRing (Multiplicative (ZMod 3))).Categorification ℚ
      (VecG (Multiplicative (ZMod 3)))) :=
  ⟨vecGCategorification _⟩

/-- Inhabitant: `Vec_{ℤ/2}` over `ℚ` (`ℤ/2`-graded finite-dimensional `ℚ`-vector spaces with the
convolution tensor product: the multi-fusion category of the one-object groupoid of `ℤ/2`, two
simple objects `δ_1`, `δ_g`) categorifies the based ring `ℤ[ℤ/2]` with basis `{1, g}` and
`g* = g⁻¹`: the graded dimension identifies `K₀(Vec_{ℤ/2})` with `ℤ[ℤ/2]`, and each basis element
`h` goes to the class of `δ_h` (EGNO §4.10: the categorifications of `ℤG` are the `Vec_G^ω`; this
is `ω = 1`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.10.1.
Catalogue: qt-def-categorification-of-a-based-ring. -/
noncomputable def vecZ2Categorification :
    (groupRingBasedRing (Multiplicative (ZMod 2))).Categorification ℚ
      (VecG (Multiplicative (ZMod 2))) :=
  vecGCategorification _

/-- Degenerate: the one-point case. `Vec` graded by the trivial group (one simple object,
`Vec_ℚ`) categorifies the group ring `ℤ[1] ≅ ℤ` with basis `{1}`: `K₀ ≅ ℤ` by dimension, and the
one basis element goes to the class of the one simple object.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem nonempty_categorification_punit :
    Nonempty ((groupRingBasedRing PUnit).Categorification ℚ (VecG PUnit)) :=
  ⟨vecGCategorification PUnit⟩

end VecG

section FPIndex

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- `x + 1 = 1 ↔ x = 0` in `ℕ∞`. -/
theorem enat_add_one_eq_one_iff (x : ℕ∞) : x + 1 = 1 ↔ x = 0 := by
  induction x using ENat.recTopCoe with
  | top => simp only [top_add, ENat.top_ne_one, ENat.top_ne_zero]
  | coe n => exact_mod_cast (by omega : n + 1 = 1 ↔ n = 0)

/-- Degenerate: the indices start at `1`, `O_0(C) = ∅`.
Catalogue: qt-not-o-i-c-simple-objects-of-a-fixed-frobenius-perron-dimension. -/
theorem simpleClassesOfFrobeniusPerronIndex_zero :
    simpleClassesOfFrobeniusPerronIndex (C := C) 0 = ∅ := by
  ext L
  simp only [simpleClassesOfFrobeniusPerronIndex, CharP.cast_eq_zero, add_eq_zero,
    Set.encard_eq_zero, one_ne_zero, and_false, Set.ofPred_false, Set.mem_empty_iff_false]

/-- Characterisation: `O_1(C)` consists of the simples of minimal Frobenius–Perron dimension.
Catalogue: qt-not-o-i-c-simple-objects-of-a-fixed-frobenius-perron-dimension. -/
theorem mem_simpleClassesOfFrobeniusPerronIndex_one_iff (L : SimpleClass C) :
    L ∈ simpleClassesOfFrobeniusPerronIndex (C := C) 1 ↔
      ∀ L' : SimpleClass C, frobeniusPerronDimSimple L ≤ frobeniusPerronDimSimple L' := by
  change _ + 1 = ((1 : ℕ) : ℕ∞) ↔ _
  rw [Nat.cast_one, enat_add_one_eq_one_iff, Set.encard_eq_zero]
  constructor
  · intro h L'
    by_contra hlt
    have hm : frobeniusPerronDimSimple L' ∈ Set.range (frobeniusPerronDimSimple (C := C)) ∩
        Set.Iio (frobeniusPerronDimSimple L) := ⟨⟨L', rfl⟩, not_le.mp hlt⟩
    rw [h] at hm
    simp only [Set.mem_empty_iff_false] at hm
  · intro h
    ext d
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨L', rfl⟩
    exact not_lt.mpr (h L')

/-- Characterisation: distinct dimensions, not simple objects, are counted: if `FPdim L'` is the
next dimension above `FPdim L ∈ O_i`, then `L' ∈ O_{i+1}`, however many simples share `FPdim L`.
Catalogue: qt-not-o-i-c-simple-objects-of-a-fixed-frobenius-perron-dimension. -/
theorem mem_simpleClassesOfFrobeniusPerronIndex_succ {L L' : SimpleClass C} {i : ℕ}
    (hL : L ∈ simpleClassesOfFrobeniusPerronIndex (C := C) i)
    (hlt : frobeniusPerronDimSimple L < frobeniusPerronDimSimple L')
    (hgap : ∀ L'' : SimpleClass C, frobeniusPerronDimSimple L'' < frobeniusPerronDimSimple L' →
      frobeniusPerronDimSimple L'' ≤ frobeniusPerronDimSimple L) :
    L' ∈ simpleClassesOfFrobeniusPerronIndex (C := C) (i + 1) := by
  change _ + 1 = ((i + 1 : ℕ) : ℕ∞)
  change _ + 1 = ((i : ℕ) : ℕ∞) at hL
  have hS : Set.range (frobeniusPerronDimSimple (C := C)) ∩
      Set.Iio (frobeniusPerronDimSimple L') = insert (frobeniusPerronDimSimple L)
        (Set.range (frobeniusPerronDimSimple (C := C)) ∩ Set.Iio (frobeniusPerronDimSimple L)) := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨L'', rfl⟩, h⟩
      rcases (hgap L'' h).lt_or_eq with h' | h'
      · exact Or.inr ⟨⟨L'', rfl⟩, h'⟩
      · exact Or.inl h'
    · rintro (rfl | ⟨⟨L'', rfl⟩, h⟩)
      · exact ⟨⟨L, rfl⟩, hlt⟩
      · exact ⟨⟨L'', rfl⟩, h.trans hlt⟩
  have hnot : frobeniusPerronDimSimple L ∉ Set.range (frobeniusPerronDimSimple (C := C)) ∩
      Set.Iio (frobeniusPerronDimSimple L) := fun h => lt_irrefl _ (Set.mem_Iio.mp h.2)
  rw [hS, Set.encard_insert_of_notMem hnot, hL, Nat.cast_add, Nat.cast_one]

end FPIndex

section Chevalley

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]

/-- Characterisation (pointed): in a pointed category the tensor product of two simple objects is
invertible.
Catalogue: qt-def-pointed-tensor-category. -/
theorem invertible_tensor_of_isPointed (hD : IsPointed D) (X Y : D) [Simple X] [Simple Y] :
    invertibleObjects D (X ⊗ Y) :=
  ObjectProperty.prop_tensor (P₁ := invertibleObjects D) (P₂ := invertibleObjects D) (hD X ‹_›)
    (hD Y ‹_›)

end Chevalley

section Groupoid

variable (X : Type u)

/-- Every object of the product groupoid has exactly one endomorphism, its identity.
Catalogue: qt-def-product-groupoid. -/
theorem unique_endo_codiscrete (x : Codiscrete X) : Nonempty (Unique (x ⟶ x)) := ⟨inferInstance⟩

/-- Characterisation: the morphism set of `G(X)` is `X × X`, by (source, target); the inverse of
`x ⟶ y` is `y ⟶ x`.
Catalogue: qt-def-product-groupoid. -/
theorem total_codiscrete_equiv : Nonempty (Quiver.Total (Codiscrete X) ≃ X × X) ∧
    ∀ x y : Codiscrete X, Groupoid.inv (Codiscrete.iso x y).hom = (Codiscrete.iso y x).hom :=
  ⟨⟨{ toFun := fun g => (g.left.as, g.right.as)
      invFun := fun p => ⟨⟨p.1⟩, ⟨p.2⟩, ()⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩, fun _ _ => rfl⟩

/-- Characterisation: the category underlying the product groupoid is Mathlib's codiscrete
category (one morphism `x ⟶ y` for every pair), not another category on `Codiscrete X`.
Catalogue: qt-def-product-groupoid. -/
theorem groupoid_toCategory_codiscrete :
    (Codiscrete.groupoid X).toCategory = Codiscrete.instCategory X := rfl

end Groupoid

section GroupoidMonoidal

open Groupoid

variable {k : Type u} [Field k] {G : Type} [Groupoid.{0} G] [Finite G]
  [∀ x y : G, Finite (x ⟶ y)]

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
/-- A graded object zero in every degree is zero. -/
theorem isZero_of_forall_isZero_apply {X : Groupoid.GradedVec k G} (h : ∀ c, IsZero (X c)) :
    IsZero X :=
  (IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun c => (h c).eq_of_src _ _)

/-- `(V ⊗ W)_f = 0` when every summand `V_g ⊗ W_h` (`h ≫ g = f`) has a zero factor. -/
theorem isZero_tensor_apply {V W : Groupoid.GradedVec k G} {x z : G} (f : x ⟶ z)
    (h : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y), h ≫ g = f →
      IsZero (V ⟨y, z, g⟩) ∨ IsZero (W ⟨x, y, h⟩)) :
    IsZero ((V ⊗ W) ⟨x, z, f⟩) := by
  rw [Groupoid.tensorObj_def]
  refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun p => ?_)
  refine IsZero.eq_of_src ?_ _ _
  rcases h p.1.1 p.1.2.2 p.1.2.1 p.2 with h' | h'
  · exact isZero_tensor_of_left h' _
  · exact isZero_tensor_of_right _ h'

omit [Finite G] [∀ x y : G, Finite (x ⟶ y)] in
open Classical in
/-- `δ_a` is zero outside degree `a`. -/
theorem isZero_simple_apply {a c : Arrows G} (h : c ≠ a) : IsZero (Groupoid.simple k a c) :=
  (GradedObject.isInitialSingleObjApply a _ c h).isZero

open Classical in
/-- `1_x ⊗ V` vanishes in the degrees whose target is not `x`. -/
theorem isZero_unit_tensor_apply (x : G) (V : Groupoid.GradedVec k G) {a b : G} (f : a ⟶ b)
    (hb : b ≠ x) : IsZero ((Groupoid.simple k ⟨x, x, 𝟙 x⟩ ⊗ V) ⟨a, b, f⟩) :=
  isZero_tensor_apply f fun _ _ _ _ =>
    Or.inl (isZero_simple_apply fun he => hb (congrArg (fun t : Arrows G => t.2.1) he))

open Classical in
/-- `V ⊗ 1_y` vanishes in the degrees whose source is not `y`. -/
theorem isZero_tensor_unit_apply (y : G) (V : Groupoid.GradedVec k G) {a b : G} (f : a ⟶ b)
    (ha : a ≠ y) : IsZero ((V ⊗ Groupoid.simple k ⟨y, y, 𝟙 y⟩) ⟨a, b, f⟩) :=
  isZero_tensor_apply f fun _ _ _ _ =>
    Or.inr (isZero_simple_apply fun he => ha (congrArg (fun t : Arrows G => t.1) he))

open Classical in
/-- Characterisation: the component `C(G)_xy = 1_x ⊗ C(G) ⊗ 1_y` is graded by `Mor(y, x)`:
`(1_x ⊗ V ⊗ 1_y)_f = 0` for every `f : a ⟶ b` unless `a = y` and `b = x`.
Catalogue: qt-con-multitensor-category-associated-to-a-groupoid. -/
theorem isZero_component_apply (x y : G) (V : Groupoid.GradedVec k G) {a b : G} (f : a ⟶ b)
    (h : ¬(a = y ∧ b = x)) :
    IsZero ((Groupoid.simple k ⟨x, x, 𝟙 x⟩ ⊗ V ⊗ Groupoid.simple k ⟨y, y, 𝟙 y⟩) ⟨a, b, f⟩) := by
  by_cases hb : b = x
  · subst hb
    exact isZero_tensor_apply f fun _ _ _ _ =>
      Or.inr (isZero_tensor_unit_apply y V _ fun ha => h ⟨ha, rfl⟩)
  · exact isZero_unit_tensor_apply x _ f hb

open Classical in
/-- Degenerate: the summands `1_x` of the unit `𝟙 = ⊕ₓ 1_x` are orthogonal, `1_x ⊗ 1_y = 0` for
`x ≠ y`; so with two objects `C(G)` is multitensor and not tensor.
Catalogue: qt-con-multitensor-category-associated-to-a-groupoid. -/
theorem isZero_unit_tensor_unit {x y : G} (hxy : x ≠ y) :
    IsZero (Groupoid.simple k ⟨x, x, 𝟙 x⟩ ⊗ Groupoid.simple k ⟨y, y, 𝟙 y⟩) :=
  isZero_of_forall_isZero_apply fun ⟨_, _, f⟩ => isZero_tensor_apply f fun w _ _ _ => by
    by_cases hw : w = x
    · exact Or.inr (isZero_simple_apply fun he =>
        hxy (hw.symm.trans (congrArg (fun t : Arrows G => t.2.1) he)))
    · exact Or.inl (isZero_simple_apply fun he => hw (congrArg (fun t : Arrows G => t.1) he))

end GroupoidMonoidal

section SingleObj

variable {k : Type u} [Field k] (H : Type) [Group H] [Finite H]

open Classical in
/-- Characterisation (`Vec_H`): for the one-object groupoid of a finite group `H`, `C(G)` is a
tensor category: its unit is `δ_1`, which is simple.
Catalogue: qt-con-multitensor-category-associated-to-a-groupoid. -/
theorem simple_tensorUnit_singleObj : Simple (𝟙_ (Groupoid.GradedVec k (SingleObj H))) := by
  have h : (𝟙_ (Groupoid.GradedVec k (SingleObj H))) =
      Groupoid.simple k ⟨SingleObj.star H, SingleObj.star H, 𝟙 _⟩ := by
    rw [Groupoid.tensorUnit_def]
    funext c
    dsimp only [Groupoid.convolutionUnit, Groupoid.simple, GradedObject.single]
    by_cases hc : c = ⟨SingleObj.star H, SingleObj.star H, 𝟙 _⟩
    · rw [if_pos hc, if_pos ⟨SingleObj.star H, hc.symm⟩]
    · rw [if_neg hc, if_neg]
      rintro ⟨⟨⟩, hx⟩
      exact hc hx.symm
  rw [h]
  infer_instance

end SingleObj

namespace RepQuotientPrep

section Plumbing

variable {V : Type*} [Category* V] [MonoidalCategory V] {G : Type*} [Group G]

/-- The `G`-objects on which every element of `N` acts trivially. -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action V G) := fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- Helper (zig-zag): an endomorphism `f` of `B` with `η ≫ A ◁ f = η` is the identity. -/
theorem zigzag_right {A B : V} (η : 𝟙_ V ⟶ A ⊗ B) (ε : B ⊗ A ⟶ 𝟙_ V) (f : B ⟶ B)
    (hz : B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B = (ρ_ B).hom ≫ (λ_ B).inv)
    (hη : η ≫ A ◁ f = η) : f = 𝟙 B := by
  have key : (B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B) ≫ 𝟙_ V ◁ f =
      B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B := by
    simp only [Category.assoc, ← whisker_exchange]
    rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, hη]
  rw [hz, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc] at key
  have := (cancel_mono (λ_ B).inv).1 key
  rw [← cancel_epi (ρ_ B).hom, this, Category.comp_id]

/-- Helper (zig-zag): an endomorphism `f` of `A` with `η ≫ f ▷ B = η` is the identity. -/
theorem zigzag_left {A B : V} (η : 𝟙_ V ⟶ A ⊗ B) (ε : B ⊗ A ⟶ 𝟙_ V) (f : A ⟶ A)
    (hz : η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε = (λ_ A).hom ≫ (ρ_ A).inv)
    (hη : η ≫ f ▷ B = η) : f = 𝟙 A := by
  have key : (η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε) ≫ f ▷ 𝟙_ V =
      η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε := by
    simp only [Category.assoc, whisker_exchange, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, hη]
  rw [hz, Category.assoc, ← rightUnitor_inv_naturality, ← Category.assoc] at key
  have := (cancel_mono (ρ_ A).inv).1 key
  rw [← cancel_epi (λ_ A).hom, this, Category.comp_id]

/-- If `n` acts trivially on `X` and `X ⊣ Y`, it acts trivially on `Y`. -/
theorem ρ_eq_id_right {X Y : Action V G} [ExactPairing X Y] {n : G} (hX : X.ρ n = 𝟙 X.V) :
    Y.ρ n = 𝟙 Y.V := by
  have hz := congrArg Action.Hom.hom (ExactPairing.coevaluation_evaluation X Y)
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
    Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom] at hz
  refine zigzag_right (η_ X Y).hom (ε_ X Y).hom _ hz ?_
  have h := (η_ X Y).comm n
  rw [Action.tensor_ρ, hX, id_tensorHom] at h
  exact h.symm.trans (by simp)

/-- If `n` acts trivially on `Y` and `X ⊣ Y`, it acts trivially on `X`. -/
theorem ρ_eq_id_left {X Y : Action V G} [ExactPairing X Y] {n : G} (hY : Y.ρ n = 𝟙 Y.V) :
    X.ρ n = 𝟙 X.V := by
  have hz := congrArg Action.Hom.hom (ExactPairing.evaluation_coevaluation X Y)
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
    Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at hz
  refine zigzag_left (η_ X Y).hom (ε_ X Y).hom _ hz ?_
  have h := (η_ X Y).comm n
  rw [Action.tensor_ρ, hY, tensorHom_id] at h
  exact h.symm.trans (by simp)

/-- The permutation representation of `S₃` on `ℚ³` is not trivial on `A₃` (the 3-cycle
`finRotate 3 ∈ A₃` moves the basis vector `e₀` to `e₁`). -/
theorem permRep_not_trivialOn :
    ¬ trivialOn (V := FGModuleCat.{0} ℚ) (alternatingGroup (Fin 3))
      (FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))) := by
  intro h
  have hc : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have h1 := LinearMap.congr_fun (congrArg (fun f => ModuleCat.Hom.hom f.hom) (h _ hc))
    (show (FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))).V from
      MonoidAlgebra.single (0 : Fin 3) (1 : ℚ))
  change Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3)
    (MonoidAlgebra.single 0 1) = MonoidAlgebra.single 0 1 at h1
  rw [Representation.ofMulAction_single] at h1
  have h2 := (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h1
  exact absurd h2 (by decide)

end Plumbing

end RepQuotientPrep

section GroupoidAgreement

open Groupoid

variable {k : Type u} [Field k] {G : Type} [Groupoid.{0} G] [Finite G]
  [∀ x y : G, Finite (x ⟶ y)]

/-- Agreement: the monoidal structure `convolutionMonoidalCategory` on `C(G)` is EGNO's: the
tensor product in degree `f : x ⟶ z` is `⊕_{g ∘ h = f} V_g ⊗ W_h` over composable pairs (`h`
first), and the unit is `1 = ⊕ₓ 1_x`, one-dimensional in each degree `id_x` and zero elsewhere.
Catalogue: qt-con-multitensor-category-associated-to-a-groupoid. -/
theorem convolutionMonoidalCategory_agreement (V W : GradedVec k G) {x z : G} (f : x ⟶ z) :
    (convolutionMonoidalCategory (k := k) (G := G)).tensorObj V W ⟨x, z, f⟩ =
      (∐ fun p : {p : Σ y : G, (x ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = f} =>
        V ⟨_, _, p.1.2.2⟩ ⊗ W ⟨_, _, p.1.2.1⟩) ∧
    (∀ y : G, (convolutionMonoidalCategory (k := k) (G := G)).tensorUnit ⟨y, y, 𝟙 y⟩ =
      𝟙_ (FGModuleCat.{u} k)) ∧
    ∀ a : Arrows G, a ∉ Set.range (fun y : G => (⟨y, y, 𝟙 y⟩ : Arrows G)) →
      (convolutionMonoidalCategory (k := k) (G := G)).tensorUnit a = ⊥_ (FGModuleCat.{u} k) := by
  refine ⟨rfl, fun y => ?_, fun a ha => ?_⟩
  · change (convolutionUnit : GradedVec k G) _ = _
    unfold convolutionUnit
    rw [if_pos ⟨y, rfl⟩]
  · change (convolutionUnit : GradedVec k G) _ = _
    unfold convolutionUnit
    rw [if_neg ha]

end GroupoidAgreement

section GrothendieckRingAgreement

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- Agreement: `GrothendieckRing C = RingQuot (grothendieckRel C)` is EGNO's `Gr(C)`: every
element comes from `ℤ[iso classes]`, the classes are additive on short exact sequences, the
product of classes is the class of the tensor product (formula (4.7)), and the unit is `[𝟙]`.
Catalogue: qt-def-grothendieck-ring-2. -/
theorem grothendieckRel_agreement :
    Function.Surjective (RingQuot.mkRingHom (grothendieckRel C)) ∧
    (∀ S : ShortComplex C, S.ShortExact →
      GrothendieckRing.cls S.X₂ = GrothendieckRing.cls S.X₁ + GrothendieckRing.cls S.X₃) ∧
    (∀ X Y : C,
      GrothendieckRing.cls (X ⊗ Y) = GrothendieckRing.cls X * GrothendieckRing.cls Y) ∧
    GrothendieckRing.cls (𝟙_ C) = 1 := by
  refine ⟨RingQuot.mkRingHom_surjective _, fun S hS => ?_, fun X Y => ?_, ?_⟩
  · have := RingQuot.mkRingHom_rel (r := grothendieckRel C)
      (x := MonoidAlgebra.of ℤ _ (toSkeleton S.X₂))
      (y := MonoidAlgebra.of ℤ _ (toSkeleton S.X₁) + MonoidAlgebra.of ℤ _ (toSkeleton S.X₃))
      ⟨S, hS, rfl, rfl⟩
    rw [map_add] at this
    exact this
  · simp only [GrothendieckRing.cls, Skeleton.toSkeleton_tensorObj, map_mul]
  · simp only [GrothendieckRing.cls, ← Skeleton.one_eq, map_one]

end GrothendieckRingAgreement

section PointedAgreement

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

/-- Agreement: `IsPointed D` is EGNO's Remark 4.12.5, every simple object is invertible, i.e. has
some `Y` with `X ⊗ Y ≅ 𝟙 ≅ Y ⊗ X`.
Catalogue: qt-def-pointed-tensor-category. -/
theorem isPointed_agreement :
    (IsPointed D ↔
      ∀ X : D, Simple X → ∃ Y : D, Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D)) ∧
    (IsPointed D ↔ ∀ X : D, Simple X → invertibleObjects D X) :=
  ⟨Iff.rfl, Iff.rfl⟩

end PointedAgreement

end CategoryTheory.TensorCategoryGrothendieckSanity

namespace CategoryTheory.TensorCategoryGrothendieckSanity

open VecGroupRing

section SemisimpleCategorification

variable {ι A : Type*} [Ring A] {R : BasedRing ι A} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]

/-- Characterisation: the simple class matched with a basis element is determined by the ring
isomorphism alone: two categorifications with the same `ringEquiv` have the same `basisEquiv`
(distinct basis elements go to distinct classes, since the basis is injective).
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem basisEquiv_eq_of_ringEquiv_eq (c c' : R.Categorification k C)
    (h : c.ringEquiv = c'.ringEquiv) : c.basisEquiv = c'.basisEquiv := by
  refine Equiv.ext fun i => ?_
  obtain ⟨j, hj⟩ := c.basisEquiv.surjective (c'.basisEquiv i)
  have h1 : c.ringEquiv (R.basis j) = c.ringEquiv (R.basis i) := by
    rw [c.ringEquiv_basis j, hj, h, c'.ringEquiv_basis]
  rw [← hj, R.basis.injective (c.ringEquiv.injective h1)]

/-- Characterisation: on a categorified category, non-isomorphic simple objects have distinct
classes in `K₀(C)`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem cls_injective_of_categorification (c : R.Categorification k C) (L L' : SimpleClass C)
    (h : GrothendieckRing.cls L.1.out = GrothendieckRing.cls L'.1.out) : L = L' := by
  obtain ⟨i, rfl⟩ := c.basisEquiv.surjective L
  obtain ⟨j, rfl⟩ := c.basisEquiv.surjective L'
  rw [← c.ringEquiv_basis, ← c.ringEquiv_basis] at h
  rw [R.basis.injective (c.ringEquiv.injective h)]

end SemisimpleCategorification

/-- Inhabitant: `Vec_{ℤ/2}` over `ℚ` is a categorification of `ℤ[ℤ/2]` under the
definition (which requires finite-dimensional Homs), and its two simple classes `δ_1`, `δ_g`
are distinct simple classes.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem nonempty_categorification_vecZ2_semisimple :
    Nonempty ((groupRingBasedRing (Multiplicative (ZMod 2))).Categorification ℚ
      (VecG (Multiplicative (ZMod 2)))) ∧
    simpleClassOf (Multiplicative.ofAdd (0 : ZMod 2)) ≠
      simpleClassOf (Multiplicative.ofAdd (1 : ZMod 2)) :=
  ⟨⟨vecZ2Categorification⟩, fun h => absurd (simpleClassOf_bijective.1 h) (by decide)⟩

end CategoryTheory.TensorCategoryGrothendieckSanity

namespace CategoryTheory.TensorCategoryGrothendieckSanity

open MonoidalCategory Limits VecGroupRing

section MultifusionCategorification

variable {ι A : Type*} [Ring A] {R : BasedRing ι A} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]

/-- Agreement: a categorification amounts to a ring isomorphism `R ≅ K₀(C)` that carries the
basis onto the classes of the simple objects, as the matching of duals follows.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem nonempty_categorification_iff :
    Nonempty (R.Categorification k C) ↔
      ∃ (e : A ≃+* GrothendieckRing C) (b : ι ≃ SimpleClass C),
        ∀ i, e (R.basis i) = GrothendieckRing.cls (b i).1.out :=
  ⟨fun ⟨c⟩ => ⟨c.ringEquiv, c.basisEquiv, c.ringEquiv_basis⟩,
    fun ⟨e, b, h⟩ => ⟨⟨e, b, h, nonempty_iso_rightDual_of_ringEquiv (k := k) R e b h⟩⟩⟩

/-- Characterisation: a categorification is determined by its isomorphism of rings.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem eq_of_ringEquiv_eq (c c' : R.Categorification k C) (h : c.ringEquiv = c'.ringEquiv) :
    c = c' := by
  have hb := basisEquiv_eq_of_ringEquiv_eq c c' h
  cases c; cases c'
  subst h hb
  rfl

/-- Characterisation: a based ring with a categorification has finite rank, since a multifusion
category has finitely many simple classes.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem finite_index_of_categorification (c : R.Categorification k C) : Finite ι := by
  obtain ⟨n, S, hS⟩ := IsMultifusionCategory.exists_simple_representatives (k := k) (C := C)
  choose idx hidx using fun L : SimpleClass C => hS L.1.out L.2
  refine Finite.of_injective (fun i => idx (c.basisEquiv i)) fun i j hij => c.basisEquiv.injective ?_
  refine Subtype.ext (_root_.Quotient.out_equiv_out.1 ?_)
  exact (hidx (c.basisEquiv i)).elim fun e => (hidx (c.basisEquiv j)).elim fun e' =>
    ⟨e ≪≫ eqToIso (congrArg S hij) ≪≫ e'.symm⟩

/-- Characterisation: the isomorphism turns the involution of the based ring into duality,
`φ(b_{i*}) = [Xᵢᘁ]`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem ringEquiv_basis_dual (c : R.Categorification k C) (i : ι) :
    c.ringEquiv (R.basis (R.dual i)) = GrothendieckRing.cls ((c.basisEquiv i).1.out)ᘁ := by
  rw [c.ringEquiv_basis]
  refine congrArg (fun x => RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ (Skeleton C) x)) ?_
  exact _root_.Quotient.sound (c.basisEquiv_dual i)

end MultifusionCategorification

section BasisAndSimpleClasses

variable {ι A : Type*} [Ring A] {R : BasedRing ι A} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]

/-- Characterisation: the basis is carried onto the simple classes. The class of every simple
object is the image of the basis element matched with it.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem ringEquiv_basis_symm (c : R.Categorification k C) (L : SimpleClass C) :
    c.ringEquiv (R.basis (c.basisEquiv.symm L)) = GrothendieckRing.cls L.1.out := by
  rw [c.ringEquiv_basis, Equiv.apply_symm_apply]

/-- Characterisation: the product of two basis elements goes to the class of the tensor product
of the matched simple objects, `φ(bᵢ bⱼ) = [Xᵢ ⊗ Xⱼ]`, so the structure constants of `R` are
the fusion multiplicities of `C`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem ringEquiv_basis_mul (c : R.Categorification k C) (i j : ι) :
    c.ringEquiv (R.basis i * R.basis j) =
      GrothendieckRing.cls ((c.basisEquiv i).1.out ⊗ (c.basisEquiv j).1.out) := by
  rw [map_mul, c.ringEquiv_basis, c.ringEquiv_basis, grothendieckRel_agreement.2.2.1]

end BasisAndSimpleClasses

section VecGCategorification

open Classical

variable {H : Type} [Group H] [Fintype H]

/-- The graded dimension of the chosen representative of the simple class `[δ_h]`. -/
theorem gdimK0_cls_simpleClassOf (h : H) :
    gdimK0 (GrothendieckRing.cls (simpleClassOf h).1.out) = MonoidAlgebra.single h 1 := by
  rw [gdimK0_cls]
  exact (gdim_eq_of_iso (Classical.choice (_root_.Quotient.mk_out
    (s := isIsomorphicSetoid (VecG H)) (Groupoid.simple ℚ (deg h))))).trans (gdim_simple h)

variable {ι A : Type*} [Ring A] {R : BasedRing ι A}

/-- The group element `h` with `bᵢ ↦ [δ_h]` under a categorification on `Vec_H`. -/
noncomputable def degreeOfBasis (c : R.Categorification ℚ (VecG H)) : ι ≃ H :=
  c.basisEquiv.trans (Equiv.ofBijective _ simpleClassOf_bijective).symm

/-- Characterisation: whatever based ring `R` is categorified on `Vec_H`, the graded dimension
turns the ring isomorphism `R ≅ K₀(Vec_H)` into a ring isomorphism `R ≅ ℤH` that sends every
basis element of `R` to a group element.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem gdimK0_ringEquiv_basis (c : R.Categorification ℚ (VecG H)) (i : ι) :
    gdimK0 (c.ringEquiv (R.basis i)) = MonoidAlgebra.single (degreeOfBasis c i) 1 := by
  have h : c.basisEquiv i = simpleClassOf (degreeOfBasis c i) :=
    ((Equiv.ofBijective _ simpleClassOf_bijective).apply_symm_apply (c.basisEquiv i)).symm
  rw [c.ringEquiv_basis, h, gdimK0_cls_simpleClassOf]

/-- Characterisation: a categorification of a group ring `ℤG` on `Vec_H` forces `G ≅ H`. The
matching of the basis elements with the simple classes is a group isomorphism, because the ring
isomorphism is multiplicative and `[δ_g][δ_h] = [δ_{gh}]`. -/
noncomputable def mulEquivOfCategorification {G : Type} [Group G]
    (c : (groupRingBasedRing G).Categorification ℚ (VecG H)) : G ≃* H :=
  { degreeOfBasis c with
    map_mul' := fun g g' => by
      have h := gdimK0_ringEquiv_basis c (g * g')
      change gdimK0 (c.ringEquiv ((groupRingZPlusRing G).basis (g * g'))) = _ at h
      rw [← groupRingZPlusRing_basis_mul, map_mul, map_mul] at h
      change gdimK0 (c.ringEquiv ((groupRingBasedRing G).basis g)) *
        gdimK0 (c.ringEquiv ((groupRingBasedRing G).basis g')) = _ at h
      rw [gdimK0_ringEquiv_basis, gdimK0_ringEquiv_basis, MonoidAlgebra.single_mul_single,
        mul_one] at h
      exact ((MonoidAlgebra.single_left_inj one_ne_zero).1 h).symm }

/-- Value: in `Vec_{ℤ/3}` the involution exchanges the simple objects of degrees `1` and `2`: the
categorification sends `g*` to a simple object that is not isomorphic to the one of `g`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem not_iso_basisEquiv_dual_zmod3
    (c : (groupRingBasedRing (Multiplicative (ZMod 3))).Categorification ℚ
      (VecG (Multiplicative (ZMod 3)))) :
    ¬ Nonempty ((c.basisEquiv ((groupRingBasedRing (Multiplicative (ZMod 3))).dual
      (Multiplicative.ofAdd 1))).1.out ≅ (c.basisEquiv (Multiplicative.ofAdd 1)).1.out) :=
  fun h => absurd (c.basisEquiv.injective (Subtype.ext (_root_.Quotient.out_equiv_out.1 h)))
    (by decide)

/-- Non-example: `Vec_{ℤ/2}` does not categorify `ℤ[ℤ/3]`: there are three basis elements and
only two simple classes.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem isEmpty_categorification_zmod3_vecZ2 :
    IsEmpty ((groupRingBasedRing (Multiplicative (ZMod 3))).Categorification ℚ
      (VecG (Multiplicative (ZMod 2)))) :=
  ⟨fun c => absurd (Fintype.card_congr (degreeOfBasis c)) (by decide)⟩

/-- Non-example: `Vec_{ℤ/2 × ℤ/2}` does not categorify `ℤ[ℤ/4]`, although both sides have four
basis elements and the two rings are isomorphic as abelian groups by a map matching the bases:
the generator of `ℤ/4` does not square to `1`, and every simple class of `Vec_{ℤ/2 × ℤ/2}`
does. The isomorphism has to respect products.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem isEmpty_categorification_zmod4_vecKlein :
    IsEmpty ((groupRingBasedRing (Multiplicative (ZMod 4))).Categorification ℚ
      (VecG (Multiplicative (ZMod 2 × ZMod 2)))) :=
  ⟨fun c => by
    have h := map_mul (mulEquivOfCategorification c) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)
    have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1 := by decide
    rw [h2, ← map_one (mulEquivOfCategorification c)] at h
    exact absurd ((mulEquivOfCategorification c).injective h) (by decide)⟩

/-- Non-example: a ring isomorphism that moves the basis off the simple classes is not a
categorification. The automorphism `g ↦ -g` of `ℤ[ℤ/2]` followed by the graded dimension
isomorphism is a ring isomorphism `ℤ[ℤ/2] ≅ K₀(Vec_{ℤ/2})` sending `g` to `-[δ_g]`; it is the
ring isomorphism of no categorification.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem ringEquiv_ne_twist
    (c : (groupRingBasedRing (Multiplicative (ZMod 2))).Categorification ℚ
      (VecG (Multiplicative (ZMod 2)))) :
    c.ringEquiv ≠ (twistRingEquiv signChar).trans grothendieckRingEquivVecG := fun h => by
  have h1 := gdimK0_ringEquiv_basis c (Multiplicative.ofAdd (1 : ZMod 2))
  rw [h] at h1
  change gdimK0 (grothendieckRingEquivVecG
    (twistHom signChar (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1))) = _ at h1
  rw [gdimK0_grothendieckRingEquivVecG, twistHom_single, MonoidAlgebra.single_inj] at h1
  rcases h1 with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact absurd h2 (by decide)
  · exact one_ne_zero h2

/-- Inhabitant: the untwisted graded dimension isomorphism is the ring isomorphism of the
categorification `vecZ2Categorification`, and it differs from the twisted one, so
`ringEquiv_ne_twist` tells apart two ring isomorphisms `ℤ[ℤ/2] ≅ K₀(Vec_{ℤ/2})`.
Catalogue: qt-def-categorification-of-a-based-ring. -/
theorem ringEquiv_vecZ2Categorification :
    vecZ2Categorification.ringEquiv = grothendieckRingEquivVecG ∧
      (twistRingEquiv signChar).trans grothendieckRingEquivVecG ≠ grothendieckRingEquivVecG :=
  ⟨rfl, fun h => ringEquiv_ne_twist vecZ2Categorification h.symm⟩

end VecGCategorification

section BundledLink

universe x

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusionCategory k C]

/-- Link with `TensorCat.Categorification`: a categorification of a based ring gives one of the
same ring and basis in the bundled sense, on the same category, the two Grothendieck rings being
the same quotient of the ring of isomorphism classes. -/
theorem exists_categorification_of_categorification (S : BundledBasedRing.{x})
    (R : BasedRing S.Index S.carrier) (hb : R.basis = S.basis) (c : R.Categorification k C) :
    ∃ 𝒞 : TensorCat.Categorification.{w, x, v, u} k S, 𝒞.carrier = C ∧
      ∃ φ : S.carrier ≃+* TensorCat.GrothendieckRing C, HEq 𝒞.iso φ ∧
        ∀ i, φ (S.basis i) = TensorCat.GrothendieckRing.mk (c.basisEquiv i).1.out := by
  let e : GrothendieckRing C ≃+* TensorCat.GrothendieckRing C := RingEquiv.refl _
  have hφ : ∀ i, (c.ringEquiv.trans e) (S.basis i) =
      TensorCat.GrothendieckRing.mk (c.basisEquiv i).1.out := fun i => by
    rw [RingEquiv.trans_apply, ← hb, c.ringEquiv_basis]
    rfl
  refine ⟨{ carrier := C
            isMultifusion := isMultifusionCategory_iff_isMultifusion.1 ‹_›
            iso := c.ringEquiv.trans e
            map_basis := ?_ }, rfl, _, HEq.rfl, hφ⟩
  unfold IsBasedRingIso
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, (c.basisEquiv i).2, hφ i⟩
  · rintro ⟨X, hX, rfl⟩
    let L : SimpleClass C := ⟨⟦X⟧, Simple.of_iso (Classical.choice
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X))⟩
    refine ⟨_, ⟨c.basisEquiv.symm L, rfl⟩, (hφ _).trans ?_⟩
    rw [Equiv.apply_symm_apply]
    exact TensorCat.GrothendieckRing.mk_eq_of_iso (Classical.choice
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X))

end BundledLink

end CategoryTheory.TensorCategoryGrothendieckSanity
