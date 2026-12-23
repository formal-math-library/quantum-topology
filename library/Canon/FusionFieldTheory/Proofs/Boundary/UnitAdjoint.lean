/-
Units left over by counits of the evaluation.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.UnitCounitValue
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.FusionFieldTheory.Extension.CyclicHom
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Units and counits of the evaluation

Let `c` be left and right adjoint to the evaluation of `C` in a reading. The label of a counit of
`ev ⊣ c` is left adjoint to the label of some unit of `c ⊣ ev`, so its endomorphisms, as those of
the right adjoint of any unit, are zero or invertible.

* `FusionFieldTheory.Boundary.eq_zero_or_isIso_of_equiv`: endomorphisms of adjoints.
* `FusionFieldTheory.Boundary.isIso_of_eq_zero_or_isIso`: maps between such objects.
* `FusionFieldTheory.Boundary.exists_unit_adjunction`: **counits are left adjoint to units.**
-/

open CategoryTheory CategoryTheory.Limits Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

universe w w₁ v₁ u₁

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

/-- If the endomorphisms of an object are zero or invertible, so are those of another one with an
equivalence of endomorphisms that keeps and reflects the invertible ones, as conjugation does. -/
theorem eq_zero_or_isIso_of_equiv {H H' : Type*} [Category H] [Category H'] [HasZeroMorphisms H]
    [HasZeroMorphisms H'] {x : H} {y : H'} (e : (y ⟶ y) ≃ (x ⟶ x))
    (he : ∀ a, IsIso a ↔ IsIso (e a)) (h : ∀ a : x ⟶ x, a = 0 ∨ IsIso a) (a : y ⟶ y) :
    a = 0 ∨ IsIso a := by
  refine or_iff_not_imp_right.2 fun ha => ?_
  by_cases hz : IsIso (0 : y ⟶ y)
  · rw [← cancel_mono (0 : y ⟶ y), comp_zero, comp_zero]
  exact e.injective (((h _).resolve_right fun H => ha ((he a).2 H)).trans
    ((h _).resolve_right fun H => hz ((he 0).2 H)).symm)

/-- A non-zero morphism between objects whose endomorphisms are zero or invertible is invertible,
when monomorphisms split. -/
theorem isIso_of_eq_zero_or_isIso {H : Type*} [Category H] [Preadditive H] [HasKernels H]
    [SplitMonoCategory H] {x y : H} (hx : ∀ a : x ⟶ x, a = 0 ∨ IsIso a)
    (hy : ∀ a : y ⟶ y, a = 0 ∨ IsIso a) {σ : x ⟶ y} (hσ : σ ≠ 0) : IsIso σ := by
  have := SplitMonoCategory.isSplitMono_of_mono (kernel.ι σ)
  have hι : kernel.ι σ = 0 := by
    rcases hx (retraction (kernel.ι σ) ≫ kernel.ι σ) with h | h
    · simpa using congrArg (kernel.ι σ ≫ ·) h
    · refine absurd ((cancel_epi (retraction (kernel.ι σ) ≫ kernel.ι σ)).1 ?_) hσ
      rw [Category.assoc, kernel.condition, comp_zero, comp_zero]
  have : Mono σ := Preadditive.mono_of_cancel_zero σ fun g hg => by
    rw [← kernel.lift_ι σ g hg, hι, comp_zero]
  have := SplitMonoCategory.isSplitMono_of_mono σ
  rcases hy (retraction σ ≫ σ) with h | h
  · exact absurd (by simpa using congrArg (σ ≫ ·) h) hσ
  · have : IsSplitEpi σ := IsSplitEpi.mk' ⟨inv (retraction σ ≫ σ) ≫ retraction σ, by simp⟩
    exact isIso_of_mono_of_isSplitEpi σ

/-- A vector space which is not zero receives a non-zero map from the field. -/
theorem exists_ne_zero_from_unit {k : Type w} [Field k] (V : FGModuleCat.{w} k)
    (h : finrank k V ≠ 0) :
    ∃ g : MonoidalCategoryStruct.tensorUnit (FGModuleCat.{w} k) ⟶ V, g ≠ 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero h)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k V x), fun hg => hx ?_⟩
  exact (LinearMap.toSpanSingleton_apply_one k V x).symm.trans
    (LinearMap.congr_fun (congrArg (fun t => t.hom.hom) hg) (1 : k))

variable {k : Type w} [Field k] [PerfectField k] {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E) {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) [Simple (MonoidalCategoryStruct.tensorUnit C.carrier)]
  [IsSemisimple C.carrier] (hE : IsSeparable k E.carrier)
  (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (cQ : Composite c P.evaluation Q)

omit [Simple (MonoidalCategoryStruct.tensorUnit C.carrier)] in
include hE hs hC in
/-- **Counits are left adjoint to units.** The label of a counit of `ev ⊣ c` is left adjoint to
the label of the unit of some adjunction `c ⊣ ev`. -/
theorem exists_unit_adjunction (adj' : R.one P.evaluation ⊣ R.one c)
    {L : Q ⟶ regular (vect k)}
    (hL : adj'.counit = (R.comp cQ).hom ≫ R.two L ≫ (R.unit (vect k)).hom) :
    ∃ (adj : R.one c ⊣ R.one P.evaluation) (s : regular (vect k) ⟶ Q),
      R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom ∧
        Nonempty (Bicategory.Adjunction L s) := by
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  obtain ⟨N, A, hN⟩ :=
    (Separable.exists_adjunction hE FinTensorCat.isSeparable_vect P.evaluation).1
  obtain ⟨adj₁, adj₂, φ, ε', hφ, ⟨aε⟩, hcounit, hunit⟩ :=
    Dualizable.exists_adjunction_and_swap_of_adjunction R hE hs A (Or.inl hC)
  obtain ⟨j, hj⟩ := exists_iso_counit_moved adj' adj₁
  obtain ⟨adj₃, h₃⟩ :=
    (exists_adjunction_unit_comp_whiskerLeft_iff adj₂ (inv φ)).2 inferInstance
  let ψ : R.one c ≫ R.one P.evaluation ≅ R.one N ≫ R.one P.evaluation :=
    Bicategory.whiskerRightIso j (R.one P.evaluation) ≪≫
      Bicategory.whiskerLeftIso (R.one N) (asIso φ)
  obtain ⟨a, ha⟩ := R.exists_two ((R.comp cQ).inv ≫ ψ.hom ≫ (R.comp A.compFG).hom)
  obtain ⟨a', ha'⟩ := R.exists_two ((R.comp A.compFG).inv ≫ ψ.inv ≫ (R.comp cQ).hom)
  obtain ⟨i₁⟩ : Nonempty (a ≫ a' ≅ 𝟙 _) := R.two_eq_iff.1 (by
    simp [R.two_comp, R.two_id, ha, ha'])
  obtain ⟨i₂⟩ : Nonempty (a' ≫ a ≅ 𝟙 _) := R.two_eq_iff.1 (by
    simp [R.two_comp, R.two_id, ha, ha'])
  have hψ : adj'.counit = ψ.hom ≫ R.counitCell A.compFG A.counit := by
    rw [hj, hcounit]
    simp [ψ]
  obtain ⟨iL⟩ : Nonempty (L ≅ a ≫ A.counit) := R.two_eq_iff.1 (by
    rw [← cancel_epi (R.comp cQ).hom, ← cancel_mono (R.unit (vect k)).hom, Category.assoc,
      ← hL, hψ, R.two_comp, ha]
    simp [Dualizable.TCReading.counitCell])
  refine ⟨Canon.BicatAdjunction.ofIsoLeft adj₃ j.symm, ε' ≫ a', ?_,
    ⟨Canon.BicatAdjunction.ofIsoLeft ((Bicategory.adjunctionOfIso i₁.symm i₂).comp aε) iL.symm⟩⟩
  rw [R.two_comp, ha']
  simp [Canon.BicatAdjunction.ofIsoLeft, h₃, hunit, ψ, Dualizable.TCReading.unitCell]

end FusionFieldTheory.Boundary
