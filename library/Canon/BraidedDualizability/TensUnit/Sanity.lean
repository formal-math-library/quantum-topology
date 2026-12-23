/-
Tests for the unit object of the Morita 3-category of tensor categories.
-/
import Canon.BraidedDualizability.TensUnit
import Canon.Lemmas.BraidedDualizability.FamilyDual.Products
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.BraidedDualizability.ZeroProducts
import Canon.Lemmas.PrTensor.Family
import Canon.Lemmas.PrTensor.Fusion
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.Presentation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the unit object of Tens

* Values: its objects are all vector spaces, its unit is the ground field, `k² ⊗ k³` has
  dimension six, every endomorphism of the unit is a scalar, and every object is a coproduct
  of copies of the unit.
* In every symmetric monoidal space presented as `Tens` it labels a unit object.
* It is cp-rigid, although its infinite-dimensional objects have no duals.
* The unit law: a braided tensor category and the families of vector spaces over any index
  type are their own products with it on either side, and conversely every product of such a
  braided category with it is equivalent to that category.
* Non-examples: neither the zero tensor category nor the pairs of vector spaces are units:
  the product of the unit object with either of them is not the unit object.
-/

namespace BraidedDualizability.TensUnitTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open FamilyDual (famTens famUnitLeft famUnitRight toFunctors)

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- The objects of the unit object are all vector spaces, and its tensor unit is the field. -/
theorem carrier_and_unit :
    (tensUnit k).carrier = ModuleCat.{u} k ∧
      HEq (𝟙_ (tensUnit k).carrier) (ModuleCat.of k k) :=
  ⟨rfl, HEq.rfl⟩

variable (k) in
/-- It is the tensor category underlying the unit object of `BrTens`. -/
theorem eq_toTensCat_vect : tensUnit k = (BrTensCat.vect k).toTensCat :=
  rfl

variable (k) in
/-- A plane tensored with a space has dimension six. -/
theorem finrank_tensor :
    Module.finrank k
      (show ModuleCat.{u} k from
        ((show (tensUnit k).carrier from ModuleCat.of k (Fin 2 → k)) ⊗
          (show (tensUnit k).carrier from ModuleCat.of k (Fin 3 → k)))) = 6 := by
  change Module.finrank k (TensorProduct k (Fin 2 → k) (Fin 3 → k)) = 6
  simp

/-- Every endomorphism of the unit is a scalar. -/
theorem end_unit (f : 𝟙_ (tensUnit k).carrier ⟶ 𝟙_ (tensUnit k).carrier) :
    ∃ c : k, f = c • 𝟙 _ := by
  have h (φ : k →ₗ[k] k) : φ = φ 1 • LinearMap.id := LinearMap.ext_ring (by simp)
  have h' (g : ModuleCat.of k k ⟶ ModuleCat.of k k) : ∃ c : k, g = c • 𝟙 _ :=
    ⟨g.hom (1 : k), ModuleCat.hom_ext (h g.hom)⟩
  exact h' f

/-- Every vector space is a direct sum of lines. -/
private theorem exists_lines (W : Type u) [AddCommGroup W] [Module k W] :
    ∃ (ι : Type u) (a : ι → k →ₗ[k] W),
      ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] (g : ι → k →ₗ[k] Y),
        ∃ d : W →ₗ[k] Y, (∀ i, d ∘ₗ a i = g i) ∧
          ∀ m : W →ₗ[k] Y, (∀ i, m ∘ₗ a i = g i) → m = d := by
  obtain ⟨ι, ⟨b⟩⟩ : ∃ ι : Type u, Nonempty (Module.Basis ι k W) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace k W⟩⟩
  refine ⟨ι, fun i => LinearMap.toSpanSingleton k W (b i), fun Y _ _ g =>
    ⟨b.constr k fun i => g i 1, fun i => ?_, fun m hm => ?_⟩⟩
  · exact LinearMap.ext_ring (by simp [Module.Basis.constr_basis])
  · exact b.ext fun i => by
      rw [Module.Basis.constr_basis, ← hm i]
      simp

/-- The direct sum of lines, in the category of vector spaces. -/
private theorem exists_lines_moduleCat (W : ModuleCat.{u} k) :
    ∃ (ι : Type u) (a : ι → (ModuleCat.of k k ⟶ W)),
      ∀ (Y : ModuleCat.{u} k) (g : ι → (ModuleCat.of k k ⟶ Y)),
        ∃ d : W ⟶ Y, (∀ i, a i ≫ d = g i) ∧
          ∀ m : W ⟶ Y, (∀ i, a i ≫ m = g i) → m = d := by
  obtain ⟨ι, a, ha⟩ := exists_lines (k := k) W
  refine ⟨ι, fun i => ModuleCat.ofHom (a i), fun Y g => ?_⟩
  obtain ⟨d, hd, hu⟩ := ha Y fun i => (g i).hom
  exact ⟨ModuleCat.ofHom d, fun i => ModuleCat.hom_ext (hd i), fun m hm =>
    ModuleCat.hom_ext (hu m.hom fun i => by
      have e := congrArg ModuleCat.Hom.hom (hm i)
      exact e)⟩

private theorem exists_cofan_moduleCat (W : ModuleCat.{u} k) :
    ∃ (ι : Type u) (c : Cofan fun _ : ι => ModuleCat.of k k),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ W) := by
  obtain ⟨ι, a, ha⟩ := exists_lines_moduleCat W
  choose d hd hu using ha
  exact ⟨ι, Cofan.mk W a,
    ⟨{ desc := fun s => d s.pt fun i => s.ι.app ⟨i⟩
       fac := fun s ⟨i⟩ => hd s.pt (fun i => s.ι.app ⟨i⟩) i
       uniq := fun s m hm => hu s.pt (fun i => s.ι.app ⟨i⟩) m fun i => hm ⟨i⟩ }⟩,
    ⟨Iso.refl W⟩⟩

/-- Every object is a coproduct of copies of the unit. -/
theorem exists_cofan_unit (V : (tensUnit k).carrier) :
    ∃ (ι : Type u) (c : Cofan fun _ : ι => 𝟙_ (tensUnit k).carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ V) :=
  exists_cofan_moduleCat (k := k) V

/-- A braided tensor category is its own product with the unit object, on either side, by
unit constraints. -/
theorem exists_unitProducts (A : BrTensCat k) :
    (∃ U : TensCat.Product A.toTensCat (tensUnit k) A.toTensCat,
        IsRightUnitProduct U.functor) ∧
      ∃ U : TensCat.Product (tensUnit k) A.toTensCat A.toTensCat,
        IsLeftUnitProduct U.functor := by
  obtain ⟨U, hU⟩ := exists_brRightUnitProduct A
  obtain ⟨V, hV⟩ := exists_brLeftUnitProduct A
  exact ⟨⟨{ functor := U.functor, monoidal := U.monoidal,
            isDeligneKellyProduct := U.isDeligneKellyProduct }, hU⟩,
    ⟨{ functor := V.functor, monoidal := V.monoidal,
       isDeligneKellyProduct := V.isDeligneKellyProduct }, hV⟩⟩

/-- Families of vector spaces are their own products with the unit object, on either side. -/
theorem nonempty_family_unitProducts (I : Type u) :
    Nonempty (TensCat.Product (famTens k I) (tensUnit k) (famTens k I)) ∧
      Nonempty (TensCat.Product (tensUnit k) (famTens k I) (famTens k I)) :=
  ⟨⟨famUnitRight k I⟩, ⟨famUnitLeft k I⟩⟩

/-- Whatever presents the product of a braided tensor category with the unit object is
equivalent to that category. -/
theorem nonempty_equivalence_of_product (A : BrTensCat k) {E : TensCat k}
    (T : TensCat.Product A.toTensCat (tensUnit k) E) : Nonempty (A.carrier ≌ E.carrier) := by
  obtain ⟨⟨U, -⟩, -⟩ := exists_unitProducts A
  obtain ⟨e, -⟩ := U.isDeligneKellyProduct.exists_equivalence k T.isDeligneKellyProduct
  exact ⟨e⟩

variable (k) in
/-- It is cp-rigid, although some of its objects, infinite-dimensional spaces, have no dual. -/
theorem isCpRigid_and_exists_isEmpty_hasRightDual :
    IsCpRigid k (tensUnit k).carrier ∧
      ∃ V : (tensUnit k).carrier, IsEmpty (HasRightDual V) := by
  have key (V Y : ModuleCat.{u} k) (ev : TensorProduct k Y V →ₗ[k] k)
      (t : TensorProduct k V Y) :
      ∃ S : Submodule k V, S.FG ∧ ∀ x : V,
        TensorProduct.rid k V (ev.lTensor V
          (TensorProduct.assoc k V Y V (TensorProduct.tmul k t x))) ∈ S := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun x => by simp⟩
    | tmul v y =>
      exact ⟨Submodule.span k {v}, Submodule.fg_span_singleton v, fun x => by
        rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
    | add s t hs ht =>
      obtain ⟨S, hS, hs⟩ := hs
      obtain ⟨T, hT, ht⟩ := ht
      exact ⟨S ⊔ T, hS.sup hT, fun x => by
        simpa only [TensorProduct.add_tmul, map_add] using
          Submodule.add_mem_sup (hs x) (ht x)⟩
  have finite (V Y : ModuleCat.{u} k) (p : ExactPairing V Y) : Module.Finite k V := by
    obtain ⟨S, hS, hx⟩ := key V Y p.evaluation'.hom (p.coevaluation'.hom (1 : k))
    have e : (p.coevaluation' ▷ V ≫ (α_ V Y V).hom ≫ V ◁ p.evaluation') ≫ (ρ_ V).hom =
        (λ_ V).hom := by
      rw [p.evaluation_coevaluation', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hS' : S = ⊤ := eq_top_iff.2 fun x _ => by
      have e₁ := congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⊗ V ⟶ V =>
        f.hom (TensorProduct.tmul k (1 : k) x)) e
      have e₂ : (λ_ V).hom.hom (TensorProduct.tmul k (1 : k) x) = x :=
        (TensorProduct.lid_tmul x (1 : k)).trans (one_smul k x)
      exact Eq.subst (motive := fun y : V => y ∈ S) (e₁.trans e₂) (hx x)
    exact ⟨hS' ▸ hS⟩
  have main : ∃ V : ModuleCat.{u} k, IsEmpty (HasRightDual V) :=
    ⟨ModuleCat.of k (ℕ →₀ k), ⟨fun h => by
      have : Module.Finite k (ℕ →₀ k) :=
        finite (ModuleCat.of k (ℕ →₀ k)) h.rightDual h.exact
      have : Finite ℕ :=
        Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
      exact not_finite ℕ⟩⟩
  exact ⟨PrTensorLemmas.isCpRigid_moduleCat k, main⟩

/-- In every space presented as `Tens` it labels a unit object. -/
theorem isUnitObj_obj {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u + 1} 3}
    (P : TensPresentation k A) : TensorCat.IsUnitObj A (P.obj (tensUnit k)) :=
  P.obj_vect

variable (k) in
/-- The unit object is not zero. -/
theorem exists_not_isZero : ∃ V : (tensUnit k).carrier, ¬ IsZero V :=
  ⟨𝟙_ _, fun h => PrTensorLemmas.id_moduleCat_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1 h)⟩

variable (k) in
/-- The zero tensor category is no unit: its product with the unit object is not the unit
object. -/
theorem isEmpty_product_zero :
    IsEmpty (TensCat.Product (tensUnit k) (PrTensorLemmas.zeroTensCat k) (tensUnit k)) :=
  ⟨fun T => by
    obtain ⟨V, hV⟩ := exists_not_isZero k
    exact hV (T.isDeligneKellyProduct.isZero_of_forall_isZero k isZero_zeroTensCat V)⟩

variable (k) in
/-- Families over two or more indices are no unit: their product with the unit object is not
the unit object. -/
theorem isEmpty_product_family {I : Type u} {i j : I} (h : i ≠ j) :
    IsEmpty (TensCat.Product (tensUnit k) (famTens k I) (tensUnit k)) :=
  ⟨fun T => by
    obtain ⟨e, -⟩ :=
      (famUnitLeft k I).isDeligneKellyProduct.exists_equivalence k T.isDeligneKellyProduct
    exact (PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k h).false
      ((toFunctors k I).symm.trans e)⟩

end BraidedDualizability.TensUnitTests
