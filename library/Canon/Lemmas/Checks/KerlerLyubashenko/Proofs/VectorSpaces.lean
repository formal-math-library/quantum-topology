/-
A Kerler–Lyubashenko functor of vector spaces that tells two trades apart.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.Kirby.KerlerLyubashenko.Proofs.Existence
import Canon.Lemmas.CategoryTheory.FiniteAbelianFGModuleCat
import Canon.Lemmas.Checks.KerlerLyubashenko.Proofs.TradeAxiom
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence
import Canon.Models.RibbonTargets
import Canon.TensorCat.Centralizer

/-!
# Without axiom (f) boundary and signature do not suffice

Where every object is a finite sum of units, as among finite-dimensional vector spaces, the end of
the category is the unit object.  For every nonzero scalar `a` the pair `(a, a⁻¹)` is then a
normalised pair of a two-sided integral and a two-sided cointegral.  Its Kerler–Lyubashenko functor
has the value `a` on a 2-handle on an unknot of framing zero and `a⁻¹` on a 1-handle, which have the
same front boundary and the same signature.  So for `a = 2` the functor does not factor through
cobordisms with signatures, and axiom `(f)`, which the pair fails, cannot be dropped.

## Main results

* `Checks.KerlerLyubashenko.counit_comp_one`: the end is the unit object.
* `Checks.KerlerLyubashenko.exists_closed_trades`: the two values.
* `Checks.KerlerLyubashenko.vectorSpaces_isUnimodular_and_hasTrivialMugerCenter`: vector spaces meet
  the other hypotheses of the theorems on factorizable categories.
* `Checks.KerlerLyubashenko.exists_vectorSpaces_trades`: vector spaces and the pair `(2, 1/2)`.
* `Checks.KerlerLyubashenko.not_forall_map_eq_of_boundary_of_signature`: for an arbitrary nonzero
  integral, boundary and signature do not determine the value.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Checks.KerlerLyubashenko

open Kirby HandlebodyCat

/-- Where every object is a finite sum of units, the end is the unit object: its unit is inverse to
its counit. -/
theorem counit_comp_one {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [RibbonCategory C] [Preadditive C] (E : RibbonCategory.LyubashenkoEnd C)
    (hC : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      ∑ s, a s ≫ b s = 𝟙 X) : E.counit ≫ E.one = 𝟙 E.obj := by
  refine E.hom_ext_action fun X => ?_
  obtain ⟨n, a, b, hab⟩ := hC X
  have h : ∀ s, E.action X ≫ a s = E.counit ▷ X ≫ (λ_ X).hom ≫ a s := fun s => by
    rw [← E.action_naturality, E.counit_action, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality]
  rw [comp_whiskerRight, Category.assoc, E.one_action, id_whiskerRight, Category.id_comp,
    ← Category.comp_id (E.action X), ← Category.comp_id (λ_ X).hom, ← hab]
  simp only [Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [reassoc_of% (h s)]

/-- Where every object is a finite sum of units, the pair `(a, a⁻¹)` on the end has a
Kerler–Lyubashenko functor with the values `a` and `a⁻¹` on two closed 2-handlebodies with the same
front boundary and the same signature. -/
theorem exists_closed_trades (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
    (hC : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      ∑ s, a s ≫ b s = 𝟙 X) (E : RibbonCategory.LyubashenkoEnd C) {a : k} (ha : a ≠ 0) :
    ∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided),
      IsKerlerLyubashenko J E (a • E.counit) (a⁻¹ • E.one) ∧
      ∃ W W' : 𝟙_ HandlebodyCat ⟶ 𝟙_ HandlebodyCat,
        Kirby.boundaryFunctor.map W = Kirby.boundaryFunctor.map W' ∧ signature W = signature W' ∧
          ε J ≫ J.map W ≫ η J = a • 𝟙 (𝟙_ C) ∧ ε J ≫ J.map W' ≫ η J = a⁻¹ • 𝟙 (𝟙_ C) := by
  have h1 := counit_comp_one E hC
  have hl : E.IsTwoSidedIntegral (a • E.counit) := by
    constructor
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, E.comul_counit,
        Linear.smul_comp, h1]
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, E.counit_comul,
        Linear.smul_comp, h1]
  have hL : E.IsTwoSidedCointegral (a⁻¹ • E.one) := by
    constructor
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, E.one_mul',
        Linear.comp_smul, h1, Iso.inv_hom_id]
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, E.mul_one',
        Linear.comp_smul, h1, Iso.inv_hom_id]
  have hLl : (a⁻¹ • E.one) ≫ (a • E.counit) = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, E.one_counit]
  obtain ⟨J, hB, hJ⟩ := exists_kerlerLyubashenko_of_isTwoSidedIntegral k hl hL hLl
  obtain ⟨hb, hs⟩ :=
    (signedBoundaryFunctor_map_eq_iff_boundarySignatureRel _ _).1 signedBoundary_map_closed
  obtain ⟨v, v'⟩ := map_closed hJ
  refine ⟨J, hB, hJ, _, _, hb, hs, v.trans ?_, v'.trans ?_⟩
  · rw [Linear.comp_smul, E.one_counit]
  · rw [Linear.smul_comp, E.one_counit]

/-- Finite-dimensional complex vector spaces meet the hypotheses of the theorems on factorizable
categories: they are unimodular, with trivial Müger centre. -/
theorem vectorSpaces_isUnimodular_and_hasTrivialMugerCenter :
    IsUnimodularCategory ℂ (FGModuleCat.{0} ℂ) ∧
      TensorCat.HasTrivialMugerCenter (FGModuleCat.{0} ℂ) := by
  have : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := TensorCat.fgModuleCat_simple_field
  have : Projective (𝟙_ (FGModuleCat.{0} ℂ)) := FGModuleCat.projective ℂ _
  refine ⟨⟨{
    toIsFiniteAbelian := FGModuleCat.isFiniteAbelian ℂ
    nonempty_hasLeftDual := fun X =>
      TensorCat.fgModuleCat_nonempty_rigidCategory.map fun r => r.toLeftRigidCategory.leftDual X
    nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }, inferInstance, 𝟙_ _, 𝟙 _,
      ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩, 𝟙 _, inferInstance,
      fun _ j _ _ => ⟨j, Category.comp_id j⟩, fun _ _ _ h => h _ (𝟙 _) inferInstance inferInstance⟩,
    fun X _ => ⟨_, TensorCat.fgModuleCatBasisBicone X,
      ⟨TensorCat.fgModuleCatBasisBiconeIsBilimit X⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Over vector spaces the pair `(2, 1/2)` separates two trades**: its Kerler–Lyubashenko functor
has the values `2` and `1/2` on two 2-handlebodies with the same front boundary and the same
signature.  So it does not factor through cobordisms with signatures. -/
theorem exists_vectorSpaces_trades :
    letI := RibbonTargets.ribbonOfSymmetric (FGModuleCat.{0} ℂ)
    ∀ E : RibbonCategory.LyubashenkoEnd (FGModuleCat.{0} ℂ),
      ∃ (J : HandlebodyCat ⥤ FGModuleCat.{0} ℂ) (_ : J.Braided),
        IsKerlerLyubashenko J E ((2 : ℂ) • E.counit) ((2 : ℂ)⁻¹ • E.one) ∧
        (∃ W W' : 𝟙_ HandlebodyCat ⟶ 𝟙_ HandlebodyCat,
          Kirby.boundaryFunctor.map W = Kirby.boundaryFunctor.map W' ∧ signature W = signature W' ∧
            ε J ≫ J.map W ≫ η J = (2 : ℂ) • 𝟙 _ ∧ ε J ≫ J.map W' ≫ η J = (2 : ℂ)⁻¹ • 𝟙 _) ∧
        ¬ ∃ J₃ : SignedCobordismCat ⥤ FGModuleCat.{0} ℂ,
          Nonempty (signedBoundaryFunctor ⋙ J₃ ≅ J) := by
  let := RibbonTargets.ribbonOfSymmetric (FGModuleCat.{0} ℂ)
  intro E
  have := vectorSpaces_isUnimodular_and_hasTrivialMugerCenter.1.finite
  have hC : ∀ X : FGModuleCat.{0} ℂ, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ (FGModuleCat.{0} ℂ)))
      (b : Fin n → (𝟙_ (FGModuleCat.{0} ℂ) ⟶ X)), ∑ s, a s ≫ b s = 𝟙 X := fun X =>
    ⟨_, (TensorCat.fgModuleCatBasisBicone X).π, (TensorCat.fgModuleCatBasisBicone X).ι,
      TensorCat.fgModuleCatBasisBicone_total X⟩
  obtain ⟨J, hB, hJ, W, W', hb, hs, v, v'⟩ :=
    exists_closed_trades ℂ hC E (two_ne_zero (α := ℂ))
  refine ⟨J, hB, hJ, ⟨W, W', hb, hs, v, v'⟩, fun ⟨J₃, ⟨i⟩⟩ => ?_⟩
  have h : J.map W = J.map W' := by
    rw [← cancel_epi (i.hom.app _), ← i.hom.naturality, ← i.hom.naturality, Functor.comp_map,
      Functor.comp_map, (signedBoundaryFunctor_map_eq_iff_boundarySignatureRel _ _).2 ⟨hb, hs⟩]
  rw [h, v'] at v
  have h1 : ((2 : ℂ)⁻¹ - 2) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = 0 := by rw [sub_smul, v, sub_self]
  have : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := TensorCat.fgModuleCat_simple_field
  rcases smul_eq_zero.1 h1 with h2 | h2
  · norm_num at h2
  · exact id_nonzero _ h2

/-- **Not every integral will do.** It is false that the Kerler–Lyubashenko functor of every nonzero
two-sided integral of a factorizable unimodular finite ribbon category takes equal values on
2-handlebodies with the same front boundary and the same signature. -/
theorem not_forall_map_eq_of_boundary_of_signature :
    ¬ ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Type 1) [Category.{0} C] [Abelian C]
      [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
      [RibbonCategory C], IsUnimodularCategory k C → TensorCat.HasTrivialMugerCenter C →
      ∀ (E : RibbonCategory.LyubashenkoEnd C) (l : E.obj ⟶ 𝟙_ C), E.IsTwoSidedIntegral l → l ≠ 0 →
      ∀ L : 𝟙_ C ⟶ E.obj, E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
      ∀ (J : HandlebodyCat ⥤ C) [J.Braided], IsKerlerLyubashenko J E l L →
      ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
        Kirby.boundaryFunctor.map W = Kirby.boundaryFunctor.map W' → signature W = signature W' →
          J.map W = J.map W' := by
  intro h
  let := RibbonTargets.ribbonOfSymmetric (FGModuleCat.{0} ℂ)
  obtain ⟨hC, hF⟩ := vectorSpaces_isUnimodular_and_hasTrivialMugerCenter
  have := hC.finite
  have hS : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := TensorCat.fgModuleCat_simple_field
  obtain ⟨E⟩ := RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian ℂ (FGModuleCat.{0} ℂ)
  obtain ⟨J, _, hJ, ⟨W, W', hb, hs, v, v'⟩, -⟩ := exists_vectorSpaces_trades E
  have hl : (2 : ℂ) • E.counit ≠ 0 := fun h0 => id_nonzero (𝟙_ (FGModuleCat.{0} ℂ)) <| by
    rw [← hJ.2.2.1, h0, Limits.comp_zero]
  rw [h ℂ (FGModuleCat.{0} ℂ) hC hF E _ hJ.1 hl _ hJ.2.1 hJ.2.2.1 J hJ W W' hb hs, v'] at v
  have h1 : ((2 : ℂ)⁻¹ - 2) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = 0 := by rw [sub_smul, v, sub_self]
  exact (smul_eq_zero.1 h1).elim (by norm_num) (id_nonzero _)

end Checks.KerlerLyubashenko
