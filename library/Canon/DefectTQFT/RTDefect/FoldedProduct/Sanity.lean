import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.RTDefect.FoldedCategory.Sanity
import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPair
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.DiagonalSwap
import Canon.Lemmas.DefectTQFT.RTDefect.LabelDimension
import Canon.Lemmas.DefectTQFT.RTDefect.NonSemisimpleRibbon
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.DefectTQFT.RTDefect.VectorPairs
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique
import Canon.Lemmas.FurtherTheory.DefectTQFT.ZeroRegion
import Canon.Lemmas.FurtherTheory.RTDefect.CliffordAlgebra
import Canon.Lemmas.FurtherTheory.RTDefect.NaturalLines
import Canon.Lemmas.FurtherTheory.RTDefect.ReflectAlgebra
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PointedBalance
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.RevBraided
import Canon.PrTensor.Central
import Canon.TensorCat.Deligne.Sanity

/-!
# Tests for folded products and surface labels

* A folded product exists exactly for two semisimple linear braided categories with duals, a twist
  and scalar endomorphisms of the simple objects.  Neither the duals nor the twist are extra data:
  every braided linear category with a monoidal Deligne product of pairs that is braided for the
  reversed braiding of `D` carries them.  Two folded products are equivalent as braided categories,
  compatibly with the pairs and the twists, and the equivalence carries the labels of one to labels
  of the other.
* It is the category `C ⊠ D^rev` of formal sums of pairs, up to ribbon equivalence.  A Witt
  trivialisation of `C` and `D` is a ribbon equivalence of it with a Drinfeld centre, and folding a
  modular category with itself gives its Drinfeld centre.
* Over an algebraically closed field a folded product of modular categories is modular.  Its simple
  objects are the products of simple objects, with the twist `θ_X / θ'_Y` and the dimension
  `dim X dim Y`: for two semions the twists are `1`, `1`, `i` and `-i`, and for the semion and the
  vector spaces, in the two orders, `1`, `i` and `1`, `-i`.
* No folded product has a factor that is not semisimple, has no duals or has simple objects with
  other endomorphisms than scalars, and an automorphism that is no twist has none, even if the two
  automorphisms cancel.
* The labels are the Δ-separable symmetric Frobenius algebras of the folded product.  With the
  vector spaces as second category they are those of the first category, as in the source.  The
  unit, an algebra `A ⊠ 𝟙` of the first category, the pairs of numbers, and the group algebra of the
  lines graded by `ℤ/3` are labels; the unit with a rescaled comultiplication and the matrices with
  a twisted trace are not.  The pairing of the group algebra is symmetric for the twist of the
  product, not for its inverse and not for the identity.
* A label has `ε ∘ η = dim A`, which is not zero for a haploid label between modular categories, and
  in a ribbon folded product two labels tensor to a label.  The surface through which all lines of a
  modular category pass has a haploid commutative label.
* The Clifford algebra of super vector spaces, haploid and Δ-separable of dimension zero, is no
  label, and for the parity as twist it is one.
-/

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Functor.LaxMonoidal
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open FurtherTheory.RTDefect (foldedCategory NaturalLines ComplexLine)

variable {k : Type v} [Field k]

section Existence

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A folded product exists exactly for semisimple linear braided categories with duals, a twist
and scalar endomorphisms of the simple objects. -/
theorem nonempty_foldedProduct_iff :
    Nonempty (FoldedProduct k θ θ') ↔
      ((∃ _ : MonoidalPreadditive C, MonoidalLinear k C) ∧ Nonempty (RightRigidCategory C) ∧
          IsSplitSemisimple k C ∧ IsTwist θ) ∧
        (∃ _ : MonoidalPreadditive D, MonoidalLinear k D) ∧ Nonempty (RightRigidCategory D) ∧
          IsSplitSemisimple k D ∧ IsTwist θ' := by
  constructor
  · rintro ⟨P⟩
    exact ⟨⟨⟨P.monoidalPreadditive_left, P.monoidalLinear_left⟩,
        P.nonempty_rightRigidCategory_left, P.isSplitSemisimple_left, P.isTwist_left⟩,
      ⟨P.monoidalPreadditive_right, P.monoidalLinear_right⟩,
      P.nonempty_rightRigidCategory_right, P.isSplitSemisimple_right, P.isTwist_right⟩
  · rintro ⟨⟨⟨_, _⟩, ⟨_⟩, hC, h⟩, ⟨_, _⟩, ⟨_⟩, hD, h'⟩
    exact ⟨constructedFoldedProduct h h' hC hD⟩

end Existence

section Data

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E]

/-- Duals and the twist are no extra data: a braided linear category with a monoidal functor of
pairs that exhibits it as the Deligne product, braided for the reversed braiding of `D`, is a folded
product. -/
theorem exists_foldedProduct_pairing (T : C × D ⥤ E) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : letI := reverseBraiding D; IsProdBraided T) (hC : IsSplitSemisimple k C)
    (hD : IsSplitSemisimple k D) (h : IsTwist θ) (h' : IsTwist θ') :
    ∃ P : FoldedProduct k θ θ',
      P.toLinearMonoidalCat = { carrier := E } ∧ HEq P.pairing T := by
  have := hT.hasFiniteBiproducts
  have hr (Z : E) : Nonempty (HasRightDual Z) := by
    obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := hT.exists_biproduct Z
    refine nonempty_hasRightDual_of_decomposition (Z := fun i => T.obj (X i, Y i)) (fun i => ?_)
      (fun i => b.ι i ≫ e.hom) (fun i => e.inv ≫ b.π i) (fun i => ?_) (fun i j hij => ?_) ?_
    · let _ : ExactPairing (C := C × D) (X i, Y i) (((X i)ᘁ : C), ((Y i)ᘁ : D)) :=
        prodExactPairing (X i) ((X i)ᘁ : C) (Y i) ((Y i)ᘁ : D)
      exact ⟨{ rightDual := T.obj (((X i)ᘁ : C), ((Y i)ᘁ : D))
               exact := Functor.Monoidal.mapExactPairing T (X i, Y i) _ }⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, b.ι_π, dif_pos rfl]
      rfl
    · rw [Category.assoc, Iso.hom_inv_id_assoc, b.ι_π, dif_neg hij]
    · have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom :=
        fun i => by simp only [Category.assoc]
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        Limits.IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]
  let _ : RightRigidCategory E := { rightDual := fun Z => (hr Z).some }
  let T' : C × RevBraided D ⥤ E := T
  let _ : T'.Monoidal := ‹T.Monoidal›
  have hT' : IsDeligneProduct k T' := hT
  have hb' : IsProdBraided T' := hb
  obtain ⟨t, ht⟩ := hT.exists_isProdTwist θ θ'.symm
  have hr' : IsTwist (RevBraided.twist θ') := h'.symm_reverseBraiding (C := D)
  exact ⟨{
    carrier := E
    isSplitSemisimple_left := hC
    isSplitSemisimple_right := hD
    pairing := T
    twist := t
    isTwist := isTwist_of_isDeligneProduct h hr' hT' hb' ht
    isDeligneProduct := hT
    isProdBraided := hb
    isProdTwist := ht }, rfl, HEq.rfl⟩

end Data

section Construction

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A folded product of two ribbon categories is ribbon equivalent to the category `C ⊠ D^rev` of
formal sums of pairs. -/
theorem FoldedProduct.isRibbonEquivalent_foldedCategory (P : FoldedProduct k θ θ')
    (h : IsRibbon θ) (h' : IsRibbon θ') :
    IsRibbonEquivalent k (foldedCategory k h h').twist P.twist :=
  (FurtherTheory.RTDefect.isRibbonEquivalent_iff h h').2
    ⟨P.pairing, P.pairingMonoidal, P.isDeligneProduct, P.isProdBraided, P.isProdTwist⟩

/-- A Witt trivialisation of `C` and `D` by a spherical fusion category is a ribbon equivalence of
a folded product with the Drinfeld centre of that category. -/
theorem FoldedProduct.isRibbonWittTrivialisation_iff (P : FoldedProduct k θ θ')
    (h : IsRibbon θ) (h' : IsRibbon θ') {S : Type u} [Category.{v} S] [Preadditive S]
    [Linear k S] [MonoidalCategory S] [RigidCategory S] [PivotalCategoryB S]
    [IsSphericalFusion k S] :
    IsRibbonWittTrivialisation k θ θ' S ↔
      ∃ (_ : Preadditive (DrinfeldCenter S)) (_ : Linear k (DrinfeldCenter S)),
        DrinfeldCenter.IsInherited k S ∧ IsRibbonEquivalent k P.twist
          (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality) := by
  rw [FurtherTheory.RTDefect.isRibbonWittTrivialisation_iff h h']
  exact exists₂_congr fun _ _ => and_congr_right fun _ =>
    ⟨(P.isRibbonEquivalent_foldedCategory h h').symm.trans,
      (P.isRibbonEquivalent_foldedCategory h h').trans⟩

end Construction

/-- Folding a modular category with itself gives its Drinfeld centre. -/
theorem FoldedProduct.isRibbonEquivalent_drinfeldCenter [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategoryB C] [IsSphericalFusion k C]
    (h : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality))
    (P : FoldedProduct k (pivotalTwist C pivotalIso pivotalIso_naturality)
      (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsRibbonEquivalent k P.twist
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
  (P.isRibbonEquivalent_foldedCategory h.1.2 h.1.2).symm.trans
    (FurtherTheory.RTDefect.isRibbonEquivalent_drinfeldCenter h)

section Modular

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- A folded product of two modular categories over an algebraically closed field is a modular
category with its twist, as `C ⊠ D^rev` is. -/
theorem FoldedProduct.isModular (P : FoldedProduct k θ θ') (hθ : IsModular k θ)
    (hθ' : IsModular k θ') : IsModular k P.twist := by
  have := hθ'.1.1
  have hD := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' hθ'.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp hθ'
  have hr : IsModular k (RevBraided.twist θ') :=
    (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _
      (RevBraided.isPremodular_twist_iff.2 hθ'.1)
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mpr
      ⟨by rw [RevBraided.premodularDim_twist]; exact hD.1,
        RevBraided.hasTrivialMugerCenter_iff.2 hD.2⟩
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  exact isModular_of_isDeligneProduct (T := T) hθ hr P.isDeligneProduct P.isProdBraided
    P.isProdTwist

end Modular

section Forced

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- No choice is made in the twist: an automorphism of the identity that is `θ ⊠ θ'⁻¹` on the
pairs is the twist. -/
theorem FoldedProduct.twist_unique (P : FoldedProduct k θ θ') (t : 𝟭 P.carrier ≅ 𝟭 P.carrier)
    (ht : IsProdTwist P.pairing θ θ'.symm t) : t = P.twist :=
  Iso.ext (NatTrans.ext (funext fun Z =>
    ht.map_app_of_iso P.isDeligneProduct P.isProdTwist (𝟭 P.carrier) P.pairing.rightUnitor Z))

/-- The folded product of two ribbon categories is ribbon for its twist. -/
theorem FoldedProduct.isRibbon [RightRigidCategory C] [RightRigidCategory D]
    (P : FoldedProduct k θ θ') (h : IsRibbon θ) (h' : IsRibbon θ') : IsRibbon P.twist := by
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  exact isRibbon_of_isDeligneProduct (T := T) h (RevBraided.isRibbon_twist_iff.2 h')
    P.isDeligneProduct P.isProdBraided P.isProdTwist

/-- Two folded products are equivalent as braided linear categories, compatibly with the pairings
and with the twists. -/
theorem FoldedProduct.exists_equivalence (P Q : FoldedProduct k θ θ') :
    ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided), F.IsEquivalence ∧
      Nonempty (P.pairing ⋙ F ≅ Q.pairing) ∧
      ∀ Z, F.map (P.twist.hom.app Z) = Q.twist.hom.app (F.obj Z) := by
  have := P.monoidalPreadditive_left
  have := P.monoidalPreadditive_right
  have := P.monoidalLinear_left
  have := P.monoidalLinear_right
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  let T' : C × RevBraided D ⥤ Q.carrier := Q.pairing
  have hP : IsDeligneProduct k T := P.isDeligneProduct
  have hQ : IsDeligneProduct k T' := Q.isDeligneProduct
  let _ : T'.Monoidal := Q.pairingMonoidal
  have hb : IsProdBraided T := P.isProdBraided
  have hb' : IsProdBraided T' := Q.isProdBraided
  obtain ⟨F, hF, _, _, hE, hi, ht⟩ := FurtherTheory.exists_braidedEquivalence_map_twist
    (D := RevBraided D) hP hb hQ hb'
  exact ⟨F, hF, hE, hi, fun Z => ht P.isProdTwist Q.isProdTwist Z⟩

end Forced

section Simple

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- The simple objects of a folded product of two pre-modular categories are the products of
simple objects `X` of `C` and `Y` of `D`, with the twist `θ_X / θ'_Y` and the dimension
`dim X dim Y`. -/
theorem FoldedProduct.finsum_simpleClass [IsAlgClosed k] {M : Type*} [AddCommMonoid M]
    (P : FoldedProduct k θ θ') (h : IsPremodular k θ) (h' : IsPremodular k θ') (F : k → k → M) :
    ∑ᶠ a : SimpleClass P.carrier,
        F (twistScalar k P.twist a.out) (ribbonScalarDim k P.twist a.out) =
      ∑ᶠ (x : SimpleClass C) (y : SimpleClass D),
        F (twistScalar k θ x.out * (twistScalar k θ' y.out)⁻¹)
          (ribbonScalarDim k θ x.out * ribbonScalarDim k θ' y.out) := by
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  have hT : IsDeligneProduct k T := P.isDeligneProduct
  have hb : IsProdBraided T := P.isProdBraided
  have ht : IsProdTwist T θ (RevBraided.twist θ') P.twist := P.isProdTwist
  have := h.1
  have := h'.1
  have : IsFusion k (RevBraided D) := this
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ := Fintype.ofFinite (SimpleClass C)
  let f := Fintype.ofFinite (SimpleClass D)
  let _ : Fintype (SimpleClass (RevBraided D)) := f
  refine (finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct hT hb ht F).trans ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RevBraided.twistScalar_twist, RevBraided.ribbonScalarDim_twist h'.2]
  rfl

end Simple

section Semion

open SemionTwists

/-- A folded product of two semions has four simple objects, of dimension `1` and with the twists
`1`, `1`, `i` and `-i`. -/
theorem FoldedProduct.finsum_simpleClass_semion {M : Type*} [AddCommMonoid M]
    (P : FoldedProduct ℂ theta theta) (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass P.carrier,
        F (twistScalar ℂ P.twist a.out) (ribbonScalarDim ℂ P.twist a.out) =
      F 1 1 + F 1 1 + F Complex.I 1 + F (-Complex.I) 1 :=
  (P.finsum_simpleClass isModular_theta.1 isModular_theta.1 F).trans
    ((FurtherTheory.RTDefect.finsum_foldedCategory isModular_theta.1 isModular_theta.1 F).symm.trans
      (FurtherTheory.RTDefect.finsum_foldedCategory_semion F))

/-- The braiding and the twist of the second category are inverted, not those of the first: a folded
product of the semion and the vector spaces has the twists `1` and `i`. -/
theorem FoldedProduct.finsum_simpleClass_semion_vect {M : Type*} [AddCommMonoid M]
    (P : FoldedProduct ℂ theta
      (VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ PUnit.{1} ℂˣ))) (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass P.carrier,
        F (twistScalar ℂ P.twist a.out) (ribbonScalarDim ℂ P.twist a.out) =
      F 1 1 + F Complex.I 1 :=
  (P.finsum_simpleClass isModular_theta.1 ⟨VecG.isFusion, VecG.isRibbon_twist _⟩ F).trans
    ((FurtherTheory.RTDefect.finsum_foldedCategory isModular_theta.1
      ⟨VecG.isFusion, VecG.isRibbon_twist _⟩ F).symm.trans
      (FurtherTheory.RTDefect.finsum_foldedCategory_vect F).1)

/-- In the other order the twists are `1` and `-i`. -/
theorem FoldedProduct.finsum_simpleClass_vect_semion {M : Type*} [AddCommMonoid M]
    (P : FoldedProduct ℂ
      (VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ PUnit.{1} ℂˣ)) theta) (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass P.carrier,
        F (twistScalar ℂ P.twist a.out) (ribbonScalarDim ℂ P.twist a.out) =
      F 1 1 + F (-Complex.I) 1 :=
  (P.finsum_simpleClass ⟨VecG.isFusion, VecG.isRibbon_twist _⟩ isModular_theta.1 F).trans
    ((FurtherTheory.RTDefect.finsum_foldedCategory ⟨VecG.isFusion, VecG.isRibbon_twist _⟩
      isModular_theta.1 F).symm.trans (FurtherTheory.RTDefect.finsum_foldedCategory_vect F).2)

end Semion

section Labels

open MonObj ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The unit of a folded product is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_unit (P : FoldedProduct k θ θ') :
    letI := P.pivotal
    IsDeltaSeparableSymmetric (𝟙_ P.carrier) :=
  isDeltaSeparableSymmetric_tensorUnit P.isTwist

/-- The unit labels a surface. -/
theorem exists_surfaceLabel_unit (P : FoldedProduct k θ θ') :
    ∃ A : SurfaceLabel P, A.obj = 𝟙_ P.carrier :=
  letI := P.pivotal
  ⟨{ obj := 𝟙_ P.carrier, isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_unit P }, rfl⟩

/-- The comultiplication of a label is a section of the multiplication. -/
theorem surfaceLabel_comul_mul {P : FoldedProduct k θ θ'} (A : SurfaceLabel P) :
    Δ[A.obj] ≫ μ[A.obj] = 𝟙 A.obj :=
  letI := P.pivotal
  A.isDeltaSeparableSymmetric.comul_mul

/-- The unit with the comultiplication multiplied and the counit divided by a scalar. -/
@[instance_reducible]
private def scaledUnit (P : FoldedProduct k θ θ') (a : kˣ) : FrobeniusObj (𝟙_ P.carrier) where
  comul := (a : k) • (λ_ (𝟙_ P.carrier)).inv
  counit := (↑a⁻¹ : k) • 𝟙 _
  counit_comul := by simp [smul_smul]
  comul_counit := by simp [smul_smul, unitors_inv_equal]
  comul_assoc := by simp [smul_smul, unitors_inv_equal]
  mul_comul := by simp [mul_def]; monoidal
  mul_comul' := by simp [mul_def]; monoidal

/-- With a scalar other than one this Frobenius structure on a non-zero unit labels no surface. -/
theorem scaledUnit_comul_mul_ne (P : FoldedProduct k θ θ') (a : kˣ) (ha : (a : k) ≠ 1)
    (h0 : 𝟙 (𝟙_ P.carrier) ≠ 0) :
    ¬ ∃ A : SurfaceLabel P,
      (⟨A.obj, A.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) = ⟨_, scaledUnit P a⟩ := by
  rintro ⟨⟨_, hA⟩, h⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h
  let _ := P.pivotal
  have h1 : (a : k) • (λ_ (𝟙_ P.carrier)).inv ≫ (λ_ (𝟙_ P.carrier)).hom = 𝟙 _ :=
    (Linear.smul_comp ..).symm.trans
      (@IsDeltaSeparableSymmetric.comul_mul _ _ _ _ P.pivotal _ (scaledUnit P a) hA)
  rw [Iso.inv_hom_id] at h1
  exact h0 ((smul_eq_zero.1 (show ((a : k) - 1) • 𝟙 (𝟙_ P.carrier) = 0 by
    rw [sub_smul, one_smul, h1, sub_self])).resolve_left (sub_ne_zero.2 ha))

/-- A label has `ε ∘ η = dim A`, the dimension being that of the twist of the product. -/
theorem surfaceLabel_one_counit {P : FoldedProduct k θ θ'} (A : SurfaceLabel P) :
    η[A.obj] ≫ ε[A.obj] = ribbonDim P.twist A.obj :=
  one_counit_eq_ribbonDim P.isTwist A.obj A.isDeltaSeparableSymmetric

/-- In a ribbon folded product two labels tensor to a label, with the product of `A ⊗ B` crossing
by the braiding. -/
theorem exists_surfaceLabel_tensor {P : FoldedProduct k θ θ'} (hP : IsRibbon P.twist)
    (A B : SurfaceLabel P) :
    ∃ T : SurfaceLabel P,
      (⟨T.obj, T.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
        ⟨A.obj ⊗ B.obj, tensorFrobenius A.obj B.obj⟩ :=
  ⟨{ obj := A.obj ⊗ B.obj
     frobenius := tensorFrobenius A.obj B.obj
     isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_tensor hP A.obj B.obj
       A.isDeltaSeparableSymmetric B.isDeltaSeparableSymmetric }, rfl⟩

end Labels

section Haploid

attribute [local instance] monoidalProdSwap

open MonObj ComonObj

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- Between modular categories a haploid label has a dimension other than zero. -/
theorem surfaceLabel_dim_ne_zero {P : FoldedProduct k θ θ'} (hθ : IsModular k θ)
    (hθ' : IsModular k θ') (A : SurfaceLabel P)
    (hA : Module.finrank k (𝟙_ P.carrier ⟶ A.obj) = 1) : ribbonDim P.twist A.obj ≠ 0 := by
  have := (P.isModular hθ hθ').1.1
  rw [← surfaceLabel_one_counit]
  exact Walls.unit_counit_ne_zero hA

/-- The surface between a modular category and itself through which all lines pass has a haploid
commutative label `A`: the morphisms `X ⊠ 𝟙 ⟶ (Y ⊠ 𝟙) ⊗ A` are the morphisms `X ⟶ Y`. -/
theorem exists_surfaceLabel_invisible [CharZero k] (hθ : IsModular k θ)
    (P : FoldedProduct k θ θ) :
    ∃ A : SurfaceLabel P, IsCondensable k A.obj ∧ ∀ X Y : C,
      Function.Bijective fun f : X ⟶ Y =>
        P.pairing.map (Prod.mkHom f (𝟙 (𝟙_ C))) ≫
          (ρ_ (P.pairing.obj (Y, 𝟙_ C))).inv ≫ P.pairing.obj (Y, 𝟙_ C) ◁ η[A.obj] := by
  have := hθ.1.1
  have := (P.isModular hθ hθ).1.1
  have := P.monoidalPreadditive_left
  have := P.monoidalLinear_left
  let T : C × RevBraided C ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  obtain ⟨A, F, hd, hc, -, hbij⟩ := exists_diagonalFrobenius k hθ.1.2 (P.isModular hθ hθ).1.2
    (T := CategoryTheory.Prod.swap _ _ ⋙ T)
    (isDeligneProduct_swap P.isDeligneProduct) (isProdBraided_swap P.isProdBraided)
    fun X Y => P.isProdTwist Y X
  exact ⟨{ obj := A, isDeltaSeparableSymmetric := hd }, hc, hbij⟩

end Haploid

section Transport

open scoped CategoryTheory.Obj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj PrTensor.sectLMonoidal

/-- The choice of a folded product does not matter: a braided equivalence carries its labels, with
their Frobenius structures, to labels of any other. -/
theorem exists_equivalence_surfaceLabel (P Q : FoldedProduct k θ θ') :
    ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided), F.IsEquivalence ∧
      ∀ A : SurfaceLabel P, ∃ B : SurfaceLabel Q,
        (⟨B.obj, B.frobenius⟩ : Σ X : Q.carrier, FrobeniusObj X) =
          ⟨F.obj A.obj, FrobeniusObj.map F A.obj⟩ := by
  obtain ⟨F, _, hE, -, ht⟩ := P.exists_equivalence Q
  exact ⟨F, ‹_›, hE, fun A => ⟨{
    obj := F.obj A.obj
    isDeltaSeparableSymmetric :=
      A.isDeltaSeparableSymmetric.image P.isTwist Q.isTwist F ht }, rfl⟩⟩

/-- The labels are the Δ-separable symmetric Frobenius algebras of the folded product. -/
theorem exists_equiv_symmetricFrobeniusAlgebra (P : FoldedProduct k θ θ') :
    letI := P.pivotal
    ∃ e : SurfaceLabel P ≃ SymmetricFrobeniusAlgebra P.carrier,
      ∀ A, (⟨(e A).obj, (e A).frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
        ⟨A.obj, A.frobenius⟩ :=
  letI := P.pivotal
  ⟨{ toFun := fun A => ⟨A.obj, A.isDeltaSeparableSymmetric⟩
     invFun := fun A => ⟨A.obj, A.isDeltaSeparableSymmetric⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- A Δ-separable symmetric Frobenius algebra `A` of the first category gives the label `A ⊠ 𝟙`. -/
theorem exists_surfaceLabel_left [RightRigidCategory C] (P : FoldedProduct k θ θ') (A : C)
    [FrobeniusObj A] (hA : letI := twistPivotal θ P.isTwist_left; IsDeltaSeparableSymmetric A) :
    ∃ B : SurfaceLabel P, B.obj = P.pairing.obj (A, 𝟙_ D) := by
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  have hb : IsProdBraided T := P.isProdBraided
  let F : C ⥤ P.carrier := Prod.sectL C (𝟙_ (RevBraided D)) ⋙ T
  let _ : F.Braided := { braided := PrTensorLemmas.braided_sectL hb }
  refine ⟨{
    obj := F.obj A
    isDeltaSeparableSymmetric :=
      hA.image P.isTwist_left P.isTwist F fun X => ?_ }, rfl⟩
  have e : θ'.inv.app (𝟙_ D) = 𝟙 (𝟙_ D) :=
    (cancel_epi (θ'.hom.app (𝟙_ D))).1 (by
      rw [Iso.hom_inv_id_app, P.isTwist_right.app_unit]
      exact (Category.comp_id _).symm)
  exact (congrArg (fun g => P.pairing.map (Prod.mkHom (θ.hom.app X) g)) e.symm).trans
    (P.isProdTwist X (𝟙_ D)).symm

end Transport

section OneTheory

open scoped CategoryTheory.Obj

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj PrTensor.sectLMonoidal

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- With the vector spaces as second category the labels are the Δ-separable symmetric Frobenius
algebras of the first: it is braided equivalent to the folded product. -/
theorem exists_equivalence_surfaceLabel_vec [Limits.HasFiniteBiproducts C]
    (P : FoldedProduct k θ (Iso.refl (𝟭 (FGModuleCat.{u} k)))) :
    ∃ (F : C ⥤ P.carrier) (_ : F.Braided), F.IsEquivalence ∧ ∀ (A : C) [FrobeniusObj A],
      (∃ B : SurfaceLabel P, (⟨B.obj, B.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
          ⟨F.obj A, FrobeniusObj.map F A⟩) ↔
        letI := twistPivotal θ P.isTwist_left
        IsDeltaSeparableSymmetric A := by
  let D := FGModuleCat.{u} k
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  have hb : IsProdBraided T := P.isProdBraided
  let F : C ⥤ P.carrier := Prod.sectL C (𝟙_ (RevBraided D)) ⋙ T
  let _ : F.Braided := { braided := PrTensorLemmas.braided_sectL hb }
  have hF : ∀ X, F.map (θ.hom.app X) = P.twist.hom.app (F.obj X) := fun X =>
    (P.isProdTwist X (𝟙_ D)).symm
  have hT : IsDeligneProduct k T := P.isDeligneProduct
  have hu := fgModuleCat_unit_end (k := k)
  have : F.Faithful := hT.faithful_prod'_const_comp (𝟭 C) (𝟙_ D) fun h =>
    zero_ne_one (α := k) (hu.1 (by rw [map_zero, map_one]; exact h.symm))
  have : F.Full := hT.full_prod'_const_comp (𝟭 C) (𝟙_ D) fun g =>
    (hu.2 g).imp fun _ ha => ha.symm.trans (Algebra.algebraMap_eq_smul_one _)
  have : F.EssSurj := ⟨fun Z => by
    obtain ⟨Y, hY⟩ := P.isDeligneProduct.swap.exists_iso_map_unit_fgModuleCat Z
    exact ⟨Y, hY⟩⟩
  refine ⟨F, ‹_›, { }, fun A _ => ?_⟩
  rw [← FurtherTheory.RTDefect.isDeltaSeparableSymmetric_image_iff P.isTwist_left P.isTwist F hF]
  constructor
  · rintro ⟨⟨_, hB⟩, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    exact hB
  · exact fun h => ⟨{ obj := F.obj A, isDeltaSeparableSymmetric := h }, rfl⟩

end OneTheory

section Clifford

open FurtherTheory.RTDefect (clifford cliffordFrobenius)
open SignAlgebra (oddParityTwist)
open scoped CategoryTheory.Obj

attribute [local instance] cliffordFrobenius FrobeniusObj.map Functor.obj.instComonObj

/-- The Clifford algebra of super vector spaces, haploid and Δ-separable of dimension zero, labels
no surface for the trivial twist, as it is not symmetric. -/
theorem not_exists_surfaceLabel_clifford
    (P : FoldedProduct ℂ (Iso.refl (𝟭 SVec.1)) (Iso.refl (𝟭 (FGModuleCat.{0} ℂ)))) :
    ∃ (F : SVec.1 ⥤ P.carrier) (_ : F.Braided), F.IsEquivalence ∧
      ¬ ∃ B : SurfaceLabel P, (⟨B.obj, B.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
        ⟨F.obj clifford, FrobeniusObj.map F clifford⟩ := by
  obtain ⟨F, _, hF, h⟩ := exists_equivalence_surfaceLabel_vec P
  exact ⟨F, ‹_›, hF, fun hB =>
    FurtherTheory.RTDefect.not_isDeltaSeparableSymmetric_clifford ((h clifford).1 hB)⟩

/-- It labels one for the parity as twist. -/
theorem exists_surfaceLabel_clifford
    (P : FoldedProduct ℂ oddParityTwist (Iso.refl (𝟭 (FGModuleCat.{0} ℂ)))) :
    ∃ (F : SVec.1 ⥤ P.carrier) (_ : F.Braided), F.IsEquivalence ∧
      ∃ B : SurfaceLabel P, (⟨B.obj, B.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
        ⟨F.obj clifford, FrobeniusObj.map F clifford⟩ := by
  obtain ⟨F, _, hF, h⟩ := exists_equivalence_surfaceLabel_vec P
  exact ⟨F, ‹_›, hF, (h clifford).2 FurtherTheory.RTDefect.isDeltaSeparableSymmetric_clifford⟩

end Clifford

section Vectors

/-- Vector spaces as the folded product of two copies of themselves. -/
private abbrev vecProduct : FoldedProduct ℚ (Iso.refl (𝟭 Vec)) (Iso.refl (𝟭 Vec)) where
  isSplitSemisimple_left := IsSplitSemisimple.fgModuleCat ℚ
  isSplitSemisimple_right := IsSplitSemisimple.fgModuleCat ℚ
  isTwist_left := (isRibbon_refl_of_symmetric (C := Vec)).1
  isTwist_right := (isRibbon_refl_of_symmetric (C := Vec)).1
  carrier := Vec
  pairing := tensor Vec
  twist := Iso.refl _
  isTwist := (isRibbon_refl_of_symmetric (C := Vec)).1
  isDeligneProduct := isDeligneProduct_tensor_vec
  isProdBraided := isProdBraided_tensor_vec
  isProdTwist X Y := ((tensor Vec).map_id (X, Y)).symm

/-- The pairs label a surface between the trivial theories. -/
theorem exists_surfaceLabel_pairs :
    ∃ A : SurfaceLabel vecProduct, A.obj = FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  ⟨{ obj := FGModuleCat.of ℚ (Fin 2 → ℚ)
     frobenius := SymmetricFrobeniusModels.pairs
     isDeltaSeparableSymmetric :=
      letI : PivotalCategoryB Vec :=
        twistPivotal (Iso.refl _) (isRibbon_refl_of_symmetric (C := Vec)).1
      letI := SymmetricFrobeniusModels.pairs
      let h := SymmetricFrobeniusModels.pairs_comul_mul_symmetric
      { comul_mul := h.1
        symmetric := by
          refine h.2.trans ?_
          simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal]
          exact congrArg (fun c => (λ_ _).inv ≫ c ▷ _ ≫ _)
            (SymmetricFrobeniusModels.coevaluation_twistPivotal
              (isRibbon_refl_of_symmetric (C := Vec)) _).symm } }, rfl⟩

/-- The Δ-separable matrices with a twisted trace label no surface, as they are not symmetric. -/
theorem not_exists_surfaceLabel_twistedMatrices :
    ¬ ∃ A : SurfaceLabel vecProduct,
      (⟨A.obj, A.frobenius⟩ : Σ X : Vec, FrobeniusObj X) =
        ⟨FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ),
          SymmetricFrobeniusModels.twistedMatrices⟩ := by
  rintro ⟨A, h⟩
  obtain ⟨obj, hA⟩ := A
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h
  let _ := SymmetricFrobeniusModels.twistedMatrices
  let _ : PivotalCategoryB Vec :=
    twistPivotal (Iso.refl _) (isRibbon_refl_of_symmetric (C := Vec)).1
  refine SymmetricFrobeniusModels.twistedMatrices_not_symmetric (hA.symmetric.trans ?_)
  simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal]
  exact congrArg (fun c => (λ_ _).inv ≫ c ▷ _ ≫ _)
    (SymmetricFrobeniusModels.coevaluation_twistPivotal
      (isRibbon_refl_of_symmetric (C := Vec)) _)

end Vectors

section Algebra

open DefectTQFT.RTDefect.GradedAlgebra

/-- A Δ-separable symmetric algebra of either category labels a surface through the pairing with
the unit of the other. -/
theorem exists_surfaceLabel_groupAlgebra :
    (∃ A : SurfaceLabel gradedProduct, A.obj = gradedProduct.pairing.obj (all, 𝟙_ Graded)) ∧
      ∃ A : SurfaceLabel gradedProduct, A.obj = gradedProduct.pairing.obj (𝟙_ Graded, all) :=
  ⟨⟨surface, rfl⟩, ⟨revSurface, rfl⟩⟩

end Algebra

section Twist

open DefectTQFT.RTDefect.GradedAlgebra MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] GradedAlgebra.frobenius FrobeniusObj.instTensorUnit
attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map pairRightRigid
attribute [local instance] TensorCat.matCompletionLinear pairBraided pairAlgebra
attribute [local instance] pairingBraided homDecEq

/-- The constructed product of the graded lines and their reverse. -/
private abbrev linesProduct : FoldedProduct (ZMod 7) gradedTwist gradedTwist where
  isSplitSemisimple_left := IsSplitSemisimple.vecG _
  isSplitSemisimple_right := IsSplitSemisimple.vecG _
  isTwist_left := VecG.isTwist_twist CyclicLift.cocycle
  isTwist_right := VecG.isTwist_twist CyclicLift.cocycle
  carrier := DeligneProduct (ZMod 7) Graded (RevBraided Graded)
  monoidalLinear := Mat_.monoidalLinear_envelope (ZMod 7)
  pairing := DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)
  pairingMonoidal := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
  twist := Mat_.twist (pairTwist gradedTwist gradedTwist)
  isTwist := isTwist_pairTwist (VecG.isTwist_twist CyclicLift.cocycle)
    (VecG.isTwist_twist CyclicLift.cocycle)
  isDeligneProduct := DeligneProduct.isDeligneProduct_box (ZMod 7) Graded (RevBraided Graded)
  isProdBraided := DeligneProduct.isProdBraided_box (ZMod 7) Graded (RevBraided Graded)
  isProdTwist := isProdTwist_pairTwist gradedTwist gradedTwist

/-- The group algebra with this very Frobenius structure is a label, for the twist `θ ⊠ θ⁻¹`. -/
theorem exists_surfaceLabel_lines :
    ∃ A : SurfaceLabel linesProduct,
      (⟨A.obj, A.frobenius⟩ : Σ X : linesProduct.carrier, FrobeniusObj X) =
        ⟨linesProduct.pairing.obj pairObj,
          @FrobeniusObj.map _ _ _ _ _ _ linesProduct.pairing
            (DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)) pairObj pairAlgebra⟩ :=
  ⟨surface, rfl⟩

/-- Its pairing is not symmetric for the inverse of the twist, nor without a twist. -/
theorem lines_pairing_not_symm (s : pairObj ⟶ pairObj)
    (hs : s = pairsTwist.inv.app pairObj ∨ s = 𝟙 pairObj) :
    letI F := DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)
    letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
    letI : FrobeniusObj (F.obj pairObj) := FrobeniusObj.map F pairObj
    (β_ (F.obj pairObj) (F.obj pairObj)).hom ≫ F.map s ▷ F.obj pairObj ≫ μ[F.obj pairObj] ≫
        ε[F.obj pairObj] ≠ μ[F.obj pairObj] ≫ ε[F.obj pairObj] := by
  have h3 : pairsTwist.inv.app pairObj =
      pairsTwist.hom.app pairObj ≫ pairsTwist.hom.app pairObj := by
    rw [← cancel_epi (pairsTwist.hom.app pairObj), Iso.hom_inv_id_app]
    refine Prod.ext (by decide) ?_
    exact @of_decide_eq_true _ (homDecEq (𝟙_ Graded) (𝟙_ Graded) _ _) (by decide)
  refine image_pairing_symm_ne s ?_
  rcases hs with rfl | rfl
  · rw [h3]; decide
  · decide

/-- The label is special: `ε ∘ η`, its dimension, is not zero. -/
theorem lines_one_counit_ne_zero :
    η[surface.obj] ≫ ε[surface.obj] ≠ 0 :=
  image_one_counit_ne_zero

end Twist

section Cubic

attribute [local instance] Pointed.fact_prime_seven

/-- The bicharacter `2 ^ (x y)` on `ℤ/3` in the universe of the objects. -/
private def cubic : Bicharacter (ULift.{1} (ZMod 3)) (ZMod 7) where
  toFun x y := Pointed.bicharThree.toFun x.down y.down
  map_add_left x y z := Pointed.bicharThree.map_add_left x.down y.down z.down
  map_add_right x y z := Pointed.bicharThree.map_add_right x.down y.down z.down

/-- The twist of the quadratic form. -/
private def cubicTwist : 𝟭 (Pointed cubic) ≅ 𝟭 (Pointed cubic) :=
  Pointed.autOfUnits fun x => cubic.toFun x x

/-- The quadratic form gives a twist. -/
private theorem isTwist_cubicTwist : IsTwist cubicTwist := fun X Y => Pointed.hom_ext (by
  rw [cubicTwist, Pointed.autOfUnits_quadratic_tensor]
  simp only [Pointed.scalar_comp, Pointed.scalar_tensorHom]
  ring)

/-- Two copies of the pointed category of `2 ^ (x y)` have a folded product. -/
theorem nonempty_foldedProduct_cubic :
    Nonempty (FoldedProduct (ZMod 7) cubicTwist cubicTwist) :=
  ⟨constructedFoldedProduct isTwist_cubicTwist isTwist_cubicTwist (IsSplitSemisimple.pointed _)
    (IsSplitSemisimple.pointed _)⟩

end Cubic

/-- The lines of the ordered integers, symmetric with duals and not semisimple, have no folded
product as the first category. -/
theorem isEmpty_foldedProduct_ofLE_left :
    IsEmpty (FoldedProduct ℚ (Iso.refl (𝟭 OrderedLines)) (Iso.refl (𝟭 UnitLine))) :=
  ⟨fun P => not_isSemisimple_orderedLines P.isSplitSemisimple_left.1⟩

/-- Nor as the second. -/
theorem isEmpty_foldedProduct_ofLE_right :
    IsEmpty (FoldedProduct ℚ (Iso.refl (𝟭 UnitLine)) (Iso.refl (𝟭 OrderedLines))) :=
  ⟨fun P => not_isSemisimple_orderedLines P.isSplitSemisimple_right.1⟩

/-- The scalar `2` on lines, which is no twist. -/
private def double : 𝟭 UnitLine ≅ 𝟭 UnitLine :=
  Pointed.autOfUnits fun _ => Units.mk0 2 two_ne_zero

/-- The scalar `2` on lines is no twist, so it has no folded product with itself, although
`2 ⊠ 2⁻¹` is the identity. -/
theorem isEmpty_foldedProduct_double : IsEmpty (FoldedProduct ℚ double double) := by
  refine ⟨fun P => ?_⟩
  have h := congrArg Pointed.scalar (P.isTwist_left.app_unit)
  simp [double] at h

/-- The lines with a degree in the natural numbers have no duals, and no folded product with the
zero category. -/
theorem isEmpty_foldedProduct_naturalLines :
    IsEmpty (FoldedProduct ℚ (Iso.refl (𝟭 NaturalLines))
      (Iso.refl (𝟭 FurtherTheory.ZeroRegion))) :=
  ⟨fun P => P.nonempty_rightRigidCategory_left.elim
    FurtherTheory.RTDefect.isEmpty_rightRigidCategory_naturalLines.false⟩

/-- The complex line, whose endomorphisms are more than the real scalars, has no folded product with
itself over the real numbers. -/
theorem isEmpty_foldedProduct_complexLine :
    IsEmpty (FoldedProduct ℝ (Iso.refl (𝟭 ComplexLine)) (Iso.refl (𝟭 ComplexLine))) :=
  ⟨fun P => FurtherTheory.RTDefect.not_isSplitSemisimple_complexLine P.isSplitSemisimple_left⟩

end DefectTQFT.RTDefect

end
