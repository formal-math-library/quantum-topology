import Canon.DefectTQFT.RTDefect.FoldedCategory
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.DefectTQFT.Walls.GaussObstruction
import Canon.Lemmas.DefectTQFT.Walls.SemionTwists
import Canon.Lemmas.DefectTQFT.Walls.TransparentWitt
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique
import Canon.Lemmas.FurtherTheory.RTDefect.SideAlgebra
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.VecG.TwistSum

/-!
# Tests for the folded category

* The pairs exhibit the folded category as the Deligne product of `C` and `D` with the braiding of
  `D` reversed and the twist `θ ⊠ θ'⁻¹`, and this determines it up to ribbon equivalence.
* Folding two modular categories gives a modular category, and folding a modular category with
  itself gives its Drinfeld centre.  A ribbon Witt trivialisation of `C` and `D` by a spherical
  fusion category is a ribbon equivalence of the folded category with the centre of that category.
* The simple objects of the folded category are the products of simple objects, with the twist
  `θ_X / θ'_Y` and the dimension `dim X dim Y`.  For two semions this is the double semion, with
  the twists `1`, `1`, `i` and `-i`; for the semion and the vector spaces, in the two orders, the
  twists are `1`, `i` and `1`, `-i`.
* An algebra `A` of the first category gives the algebra `A ⊠ 𝟙` of the folded category.
* The second twist matters: folding the semion with its other ribbon structure gives the centre of
  no spherical fusion category.
* The pivotal structure of a linear ribbon category is that of its twist.
-/

noncomputable section

universe v w u

namespace FurtherTheory.RTDefect

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

section Product

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- The pairs exhibit the folded category as the Deligne product of `C` and `D`, braided for the
reversed braiding of `D`, with the twist `θ ⊠ θ'⁻¹`. -/
theorem exists_pairing (h : IsRibbon θ) (h' : IsRibbon θ') :
    ∃ (T : C × RevBraided D ⥤ (foldedCategory k h h').Obj) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
        IsProdTwist T θ (RevBraided.twist θ') (foldedCategory k h h').twist :=
  ⟨pairing h h', inferInstance, isDeligneProduct_pairing h h', isProdBraided_pairing h h',
    isProdTwist_pairing h h'⟩

/-- The construction does not matter: a ribbon category is ribbon equivalent to the folded category
exactly if it is the Deligne product of `C` and `D` for these braidings and twists. -/
theorem isRibbonEquivalent_iff {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [BraidedCategory E]
    [RightRigidCategory E] {θE : 𝟭 E ≅ 𝟭 E} (h : IsRibbon θ) (h' : IsRibbon θ') :
    IsRibbonEquivalent k (foldedCategory k h h').twist θE ↔
      ∃ (T : C × RevBraided D ⥤ E) (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T ∧
        IsProdTwist T θ (RevBraided.twist θ') θE := by
  obtain ⟨T₀, _, hT₀, hb₀, ht₀⟩ := exists_pairing (k := k) h h'
  constructor
  · rintro ⟨-, -, F, hF, ⟨_, _, -⟩, _, hθ⟩
    exact ⟨T₀ ⋙ F, inferInstance, hT₀.comp_isEquivalence F,
      TensorCat.comp_braided_braiding T₀ F hb₀, fun X Y => by
        rw [Functor.comp_map, ← ht₀ X Y, hθ]
        rfl⟩
  · rintro ⟨T, _, hT, hb, ht⟩
    obtain ⟨F, hF, _, _, _, -, hθ⟩ := exists_braidedEquivalence_map_twist hT₀ hb₀ hT hb
    exact ⟨(foldedCategory k h h').isRibbon,
      isRibbon_of_isDeligneProduct h (RevBraided.isRibbon_twist_iff.2 h') hT hb ht, F, hF,
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance,
      hθ ht₀ ht⟩

/-- A Witt trivialisation of `C` and `D` by a spherical fusion category `S` is a ribbon equivalence
of the folded category with the Drinfeld centre of `S`. -/
theorem isRibbonWittTrivialisation_iff (h : IsRibbon θ) (h' : IsRibbon θ')
    {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
    [RigidCategory S] [PivotalCategoryB S] [IsSphericalFusion k S] :
    DefectTQFT.IsRibbonWittTrivialisation k θ θ' S ↔
    ∃ (_ : Preadditive (DrinfeldCenter S)) (_ : Linear k (DrinfeldCenter S)),
      DrinfeldCenter.IsInherited k S ∧ IsRibbonEquivalent k (foldedCategory k h h').twist
        (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  constructor
  · rintro ⟨_, P, L, T, hm, hI, hT, hb, ht⟩
    obtain rfl : P = DrinfeldCenter.instPreadditive := hI.preadditive_eq
    obtain rfl : L = DrinfeldCenter.instLinear k := hI.linear_eq
    exact ⟨_, _, hI, (isRibbonEquivalent_iff h h').2 ⟨T, hm, hT, hb, ht⟩⟩
  · rintro ⟨P, L, hI, hR⟩
    obtain rfl : P = DrinfeldCenter.instPreadditive := hI.preadditive_eq
    obtain rfl : L = DrinfeldCenter.instLinear k := hI.linear_eq
    obtain ⟨T, hm, hT, hb, ht⟩ := (isRibbonEquivalent_iff h h').1 hR
    exact ⟨‹_›, _, _, T, hm, hI, hT, hb, ht⟩

/-- A Δ-separable symmetric Frobenius algebra `A` of the first category gives the algebra `A ⊠ 𝟙`
of the folded category. -/
theorem exists_symmetricFrobeniusAlgebra (h : IsRibbon θ) (h' : IsRibbon θ') :
    letI := twistPivotal θ h.1
    ∀ A : DefectTQFT.SymmetricFrobeniusAlgebra C,
      ∃ B : DefectTQFT.SymmetricFrobeniusAlgebra (foldedCategory k h h').Obj,
        B.obj = (pairing h h').obj (A.obj, 𝟙_ _) :=
  letI := twistPivotal θ h.1
  fun A => ⟨sideAlgebra k h h' A.obj A.isDeltaSeparableSymmetric, rfl⟩

section Modular

variable [IsAlgClosed k]

/-- The folded category of two modular categories is modular. -/
theorem isModular_foldedCategory (h : IsModular k θ) (h' : IsModular k θ') :
    IsModular k (foldedCategory k h.1.2 h'.1.2).twist := by
  obtain ⟨T, _, hT, hb, ht⟩ := exists_pairing (k := k) h.1.2 h'.1.2
  have := h'.1.1
  have hD := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' h'.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h'
  have hr : IsModular k (RevBraided.twist θ') :=
    (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _
      (RevBraided.isPremodular_twist_iff.2 h'.1)
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mpr
      ⟨by rw [RevBraided.premodularDim_twist]; exact hD.1,
        RevBraided.hasTrivialMugerCenter_iff.2 hD.2⟩
  exact isModular_of_isDeligneProduct h hr hT hb ht

/-- The simple objects of the folded category of two pre-modular categories are the products of
simple objects `X` of `C` and `Y` of `D`, with the twist `θ_X / θ'_Y` and the dimension
`dim X dim Y`. -/
theorem finsum_foldedCategory {M : Type*} [AddCommMonoid M] (h : IsPremodular k θ)
    (h' : IsPremodular k θ') (F : k → k → M) :
    letI E := foldedCategory k h.2 h'.2
    ∑ᶠ a : SimpleClass E.Obj, F (twistScalar k E.twist a.out) (ribbonScalarDim k E.twist a.out) =
      ∑ᶠ (x : SimpleClass C) (y : SimpleClass D),
        F (twistScalar k θ x.out * (twistScalar k θ' y.out)⁻¹)
          (ribbonScalarDim k θ x.out * ribbonScalarDim k θ' y.out) := by
  obtain ⟨T, _, hT, hb, ht⟩ := exists_pairing (k := k) h.2 h'.2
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

end Modular

end Product

/-- Folding a modular category with itself gives its Drinfeld centre. -/
theorem isRibbonEquivalent_drinfeldCenter {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    [PivotalCategoryB C] [IsSphericalFusion k C]
    (h : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsRibbonEquivalent k (foldedCategory k h.1.2 h.1.2).twist
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
  have : IsSpherical C := IsSphericalFusion.toIsSpherical k
  let T := (DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
    tensor (DrinfeldCenter C)
  (isRibbonEquivalent_iff h.1.2 h.1.2).2
    ⟨T, (inferInstance : T.Monoidal),
      DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist h,
      DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided,
      DefectTQFT.Walls.isProdTwist_transparent h.1.2⟩

section Semion

open DefectTQFT.SemionTwists

/-- The simple objects of the semion have dimension `1` and twists `1` and `i`. -/
private theorem finsum_theta {M : Type*} [AddCommMonoid M] (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass Semion, F (twistScalar ℂ theta a.out) (ribbonScalarDim ℂ theta a.out) =
      F 1 1 + F Complex.I 1 := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  rw [VecG.finsum_simpleClass_twist VecG.semion F, huniv, Finset.sum_pair VecG.one_ne_genTwo,
    VecG.semion_braid, VecG.semion_braid, if_neg (fun h => VecG.one_ne_genTwo h.1),
    if_pos ⟨rfl, rfl⟩]
  simp [VecG.imagUnit]

/-- The folded category of two semions is modular. -/
theorem isModular_foldedCategory_semion :
    IsModular ℂ (foldedCategory ℂ isModular_theta.1.2 isModular_theta.1.2).twist :=
  isModular_foldedCategory isModular_theta isModular_theta

/-- The folded category of two semions is the double semion: four simple objects of dimension `1`,
with the twists `1`, `1`, `i` and `-i`. -/
theorem finsum_foldedCategory_semion {M : Type*} [AddCommMonoid M] (F : ℂ → ℂ → M) :
    letI E := foldedCategory ℂ isModular_theta.1.2 isModular_theta.1.2
    ∑ᶠ a : SimpleClass E.Obj, F (twistScalar ℂ E.twist a.out) (ribbonScalarDim ℂ E.twist a.out) =
      F 1 1 + F 1 1 + F Complex.I 1 + F (-Complex.I) 1 := by
  refine (finsum_foldedCategory isModular_theta.1 isModular_theta.1 F).trans ?_
  simp_rw [fun t d : ℂ => finsum_theta fun t' d' => F (t * t'⁻¹) (d * d')]
  refine (finsum_theta fun t d => F (t * 1⁻¹) (d * 1) + F (t * Complex.I⁻¹) (d * 1)).trans ?_
  rw [inv_one, mul_inv_cancel₀ Complex.I_ne_zero, Complex.inv_I]
  simp only [mul_one, one_mul]
  abel

/-- The twist of the vector spaces. -/
private abbrev vectTwist := VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ PUnit.{1} ℂˣ)

private theorem isPremodular_vectTwist : IsPremodular ℂ vectTwist :=
  ⟨VecG.isFusion, VecG.isRibbon_twist _⟩

/-- The vector spaces have one simple object, of dimension `1` and twist `1`. -/
private theorem finsum_vectTwist {M : Type*} [AddCommMonoid M] (F : ℂ → ℂ → M) :
    ∑ᶠ a : SimpleClass _, F (twistScalar ℂ vectTwist a.out) (ribbonScalarDim ℂ vectTwist a.out) =
      F 1 1 := by
  rw [VecG.finsum_simpleClass_twist, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- The second category is reversed, not the first: the folded category of the semion and the
vector spaces has the twists `1` and `i` of the semion, that of the vector spaces and the semion
the twists `1` and `-i`. -/
theorem finsum_foldedCategory_vect {M : Type*} [AddCommMonoid M] (F : ℂ → ℂ → M) :
    (letI E := foldedCategory ℂ isModular_theta.1.2
        (VecG.isRibbon_twist (1 : groupCohomology.mulAbelianCocycles₃ PUnit.{1} ℂˣ))
      ∑ᶠ a : SimpleClass E.Obj,
        F (twistScalar ℂ E.twist a.out) (ribbonScalarDim ℂ E.twist a.out)) =
      F 1 1 + F Complex.I 1 ∧
    (letI E := foldedCategory ℂ
        (VecG.isRibbon_twist (1 : groupCohomology.mulAbelianCocycles₃ PUnit.{1} ℂˣ))
        isModular_theta.1.2
      ∑ᶠ a : SimpleClass E.Obj,
        F (twistScalar ℂ E.twist a.out) (ribbonScalarDim ℂ E.twist a.out)) =
      F 1 1 + F (-Complex.I) 1 := by
  constructor
  · refine (finsum_foldedCategory isModular_theta.1 isPremodular_vectTwist F).trans ?_
    simp_rw [fun t d : ℂ => finsum_vectTwist fun t' d' => F (t * t'⁻¹) (d * d')]
    refine (finsum_theta fun t d => F (t * 1⁻¹) (d * 1)).trans ?_
    simp only [inv_one, mul_one]
  · refine (finsum_foldedCategory isPremodular_vectTwist isModular_theta.1 F).trans ?_
    simp_rw [fun t d : ℂ => finsum_theta fun t' d' => F (t * t'⁻¹) (d * d')]
    refine (finsum_vectTwist fun t d => F (t * 1⁻¹) (d * 1) + F (t * Complex.I⁻¹) (d * 1)).trans ?_
    simp only [inv_one, mul_one, one_mul, Complex.inv_I]

/-- Folding the semion with its other ribbon structure gives no Drinfeld centre of a spherical
fusion category. -/
theorem not_isRibbonEquivalent_drinfeldCenter (S : Type 1) [Category.{0} S] [Preadditive S]
    [Linear ℂ S] [MonoidalCategory S] [MonoidalPreadditive S] [MonoidalLinear ℂ S]
    [RigidCategory S] [PivotalCategoryB S] [IsSphericalFusion ℂ S] :
    ¬ IsRibbonEquivalent ℂ (foldedCategory ℂ isModular_theta.1.2 isModular_flipped.1.2).twist
      (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality) := fun h => by
  obtain ⟨T, hm, hT, hb, ht⟩ := (isRibbonEquivalent_iff _ _).1 h
  let G : Semion × Semion ⥤ DrinfeldCenter S := T
  let _ : G.Monoidal := hm
  exact gaussSum_mul_ne (DefectTQFT.Walls.gaussSum_mul_eq_of_center isModular_theta.1
    isModular_flipped.1 _ _ (DrinfeldCenter.isInherited ℂ S) G hT hb ht)

end Semion

/-- The pivotal structure of a linear ribbon category has its twist as its twist. -/
theorem pivotalTwist_eq_twist {k : Type u} [CommRing k] (E : LinearRibbonCat.{v, w} k) :
    pivotalTwist E.Obj pivotalIso pivotalIso_naturality = E.twist :=
  E.isRibbon.1.pivotalTwist_twistPivotal

end FurtherTheory.RTDefect

end
