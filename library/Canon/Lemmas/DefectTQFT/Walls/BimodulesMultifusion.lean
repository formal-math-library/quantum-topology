/-
The bimodules over a pair form an indecomposable multifusion category.
-/
import Canon.Lemmas.Bimod.Biproducts
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.DefectTQFT.Walls.IndecomposableCriterion
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.DefectTQFT.Walls.UnitEndomorphisms
import Canon.Lemmas.TensorCat.ComponentFPdimBound
import Canon.Lemmas.TensorCat.ExactPairingRetract
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.TensorCat.UnitComponent

/-!
# Bimodules over two phase algebras form an indecomposable multifusion category

Every bimodule over two Δ-separable algebras is a retract of a free one, and the free functor is
monoidal: the bimodules are rigid and multifusion.  For haploid algebras in a non-degenerate
category the unit has no non-trivial central idempotent.

* `DefectTQFT.Walls.isMultifusion_bimodulesOverPair`,
  `DefectTQFT.Walls.isIndecomposableMultifusion_bimodulesOverPair`.
* `DefectTQFT.Walls.FPdimCat_component_mul`: the dimension of the component of a simple summand
  of the unit, times the dimensions of the two algebras, is the dimension of the ambient category.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Module CategoryTheory.Semisimple
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

section Idempotent

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C]

include k in
/-- The idempotent of a simple summand of the unit is that of one of the components. -/
theorem exists_idem_eq {U : C} (R : Retract U (𝟙_ C)) [Simple U] {n : ℕ}
    (c : Fin n → UnitComponent C) (hsum : ∑ j, (c j).idem = 𝟙 _) :
    ∃ a, (c a).idem = R.r ≫ R.i := by
  have he : (R.r ≫ R.i) ≫ (R.r ≫ R.i) = R.r ≫ R.i := by simp
  have hne : R.r ≫ R.i ≠ 0 := fun h => by
    have h' := congrArg (fun t => R.i ≫ t ≫ R.r) h
    simp only [Category.assoc, R.retract, Category.comp_id, zero_comp, comp_zero] at h'
    exact id_nonzero U h'
  by_contra hcon
  simp only [not_exists] at hcon
  refine hne ?_
  rw [← Category.id_comp (R.r ≫ R.i), ← hsum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ => ((c a).idem_comp_eq_zero_or_eq _ he).resolve_right ?_
  intro ha
  obtain ⟨l, hl⟩ := (IsLocallyFinite.bijective_algebraMap_end k U).2
    (R.i ≫ (c a).idem ≫ R.r)
  have hl' : R.i ≫ (c a).idem ≫ R.r = l • 𝟙 U := hl.symm.trans (Algebra.algebraMap_eq_smul_one l)
  have hmid : (R.r ≫ R.i) ≫ (c a).idem ≫ (R.r ≫ R.i) = l • (R.r ≫ R.i) := by
    have := congrArg (fun t => R.r ≫ t ≫ R.i) hl'
    simpa only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] using this
  rw [ha] at hmid
  rw [← unit_end_comm, ha] at hmid
  have hl1 : l = 1 := by
    have h2 := congrArg (fun t => (c a).idem ≫ t) hmid
    rw [(c a).idem_comp_idem, Linear.comp_smul, ha] at h2
    have h3 : (1 - l) • (c a).idem = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (c a).idem_ne_zero)).symm
  rw [hl1, one_smul] at hmid
  exact hcon a hmid

end Idempotent

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [Preadditive E] [MonoidalPreadditive E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (k : Type w) [Field k] [Linear k E] [MonoidalLinear k E] [IsFusion k E]

omit [BraidedCategory E] [Preadditive E] [MonoidalPreadditive E] [IsCommMonObj A]
  [IsCommMonObj B] in
/-- Idempotents of bimodules over the pair split. -/
theorem isIdempotentComplete_bimodulesOverPair :
    IsIdempotentComplete (BimodulesOverPair hA hB) := by
  exact (Bimod.isIdempotentComplete (A := Mon.mk A) (B := Mon.mk B))

omit [BraidedCategory E] [IsIdempotentComplete E] [MonoidalPreadditive E] [IsCommMonObj A]
  [IsCommMonObj B] [MonoidalLinear k E] in
include k in
/-- Every morphism of bimodules over the pair is von Neumann regular. -/
theorem regular_bimodulesOverPair {X Y : BimodulesOverPair hA hB} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  exact TensorCat.Bimod.exists_comp_comp_eq (A := Mon.mk A) (B := Mon.mk B)
    (isSeparableAlgebra_of_comul_mul hA) (isSeparableAlgebra_of_comul_mul hB)
    (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g)
    (show (BimodulesOverPair.bimod hA hB).obj X ⟶ (BimodulesOverPair.bimod hA hB).obj Y from f)

omit [IsIdempotentComplete E] [MonoidalPreadditive E] [MonoidalLinear k E] in
include k in
/-- Every bimodule over the pair is a retract of the free bimodule on its underlying object. -/
theorem exists_retract_freeFunctor (P : BimodulesOverPair hA hB) :
    ∃ (i : P ⟶ free hA hB ((under hA hB).obj P)) (r : free hA hB ((under hA hB).obj P) ⟶ P),
      i ≫ r = 𝟙 P := by
  let r := extend (hA := hA) (hB := hB) (𝟙 ((under hA hB).obj P))
  obtain ⟨g, hg⟩ := regular_bimodulesOverPair hA hB k r
  have : Epi ((under hA hB).map r) := epi_of_epi_fac (gen_extend (𝟙 ((under hA hB).obj P)))
  have : Epi r := (under hA hB).epi_of_epi_map this
  exact ⟨g, r, (cancel_epi r).1 (hg.trans (Category.comp_id r).symm)⟩

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
include k in
/-- The bimodules over the pair are rigid. -/
theorem nonempty_rigidCategory_bimodulesOverPair :
    Nonempty (RigidCategory (BimodulesOverPair hA hB)) := by
  let _ := IsMultitensor.rigidCategory k E
  have := isIdempotentComplete_bimodulesOverPair hA hB
  have hR : ∀ P : BimodulesOverPair hA hB, Nonempty (HasRightDual P) := by
    intro P
    obtain ⟨i, r, hir⟩ := exists_retract_freeFunctor hA hB k P
    let _ := Functor.Monoidal.mapExactPairing (freeFunctor hA hB) ((under hA hB).obj P)
      (((under hA hB).obj P)ᘁ)
    let _ : HasRightDual (free hA hB ((under hA hB).obj P)) :=
      ⟨free hA hB (((under hA hB).obj P)ᘁ)⟩
    exact HasRightDual.nonempty_of_retract i r hir
  have hL : ∀ P : BimodulesOverPair hA hB, Nonempty (HasLeftDual P) := by
    intro P
    obtain ⟨i, r, hir⟩ := exists_retract_freeFunctor hA hB k P
    let _ := Functor.Monoidal.mapExactPairing (freeFunctor hA hB) (ᘁ((under hA hB).obj P))
      ((under hA hB).obj P)
    let _ : HasLeftDual (free hA hB ((under hA hB).obj P)) :=
      ⟨free hA hB (ᘁ((under hA hB).obj P))⟩
    exact HasLeftDual.nonempty_of_retract i r hir
  exact ⟨{ rightDual := fun P => (hR P).some, leftDual := fun P => (hL P).some }⟩

/-- The bimodules over the pair form a multifusion category. -/
theorem isMultifusion_bimodulesOverPair : IsMultifusion k (BimodulesOverPair hA hB) := by
  have : HasFiniteBiproducts E := IsLocallyFinite.hasFiniteBiproducts k E
  have : HasFiniteBiproducts (BimodulesOverPair hA hB) := by
    exact (Bimod.hasFiniteBiproducts (A := Mon.mk A) (B := Mon.mk B))
  have := isIdempotentComplete_bimodulesOverPair hA hB
  have hfin : ∀ P Q : BimodulesOverPair hA hB, Module.Finite k (P ⟶ Q) := fun P Q =>
    haveI : Module.Finite k (((BimodulesOverPair.bimod hA hB).obj P).X ⟶
        ((BimodulesOverPair.bimod hA hB).obj Q).X) :=
      IsLocallyFinite.finite_hom _ _
    TensorCat.Bimod.finite_hom k (A := Mon.mk A) (B := Mon.mk B)
      ((BimodulesOverPair.bimod hA hB).obj P) ((BimodulesOverPair.bimod hA hB).obj Q)
  obtain ⟨n, G, hG⟩ := TensorCat.Bimod.exists_generators k (Mon.mk A) (Mon.mk B)
  exact SemisimpleAbelian.isMultifusion_of_regular k
    (fun f => regular_bimodulesOverPair hA hB k f) hfin G hG
    (nonempty_rigidCategory_bimodulesOverPair hA hB k)
    (BimodulesOverPair.monoidalPreadditive hA hB) (BimodulesOverPair.monoidalLinear hA hB k)

/-- Restriction to the generator is linear. -/
def genHomEquiv (X : E) (P : BimodulesOverPair hA hB) :
    (free hA hB X ⟶ P) ≃ₗ[k] (X ⟶ (under hA hB).obj P) where
  toFun f := gen hA hB X ≫ (under hA hB).map f
  invFun g := extend g
  left_inv f := extend_gen f
  right_inv g := gen_extend g
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _

omit [IsIdempotentComplete E] in
/-- A non-zero bimodule receives a non-zero morphism from the free bimodule on a simple
object. -/
theorem exists_finrank_free_out_ne_zero {P : BimodulesOverPair hA hB} (hP : ¬ IsZero P) :
    ∃ a : SimpleClass E, finrank k ((freeFunctor hA hB).obj a.out ⟶ P) ≠ 0 := by
  have := IsLocallyFinite.hasKernels k E
  obtain ⟨D⟩ := nonempty_decomposition_out k ((under hA hB).obj P)
  obtain ⟨j, hj⟩ : ∃ j, D.ι j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hP ((IsZero.iff_id_eq_zero P).2 (hom_ext_underlying ?_))
    rw [(under hA hB).map_id]
    refine (D.total.symm.trans ?_).trans (show (0 : (under hA hB).obj P ⟶ _) =
      (under hA hB).map (0 : P ⟶ P) from rfl)
    exact Finset.sum_eq_zero fun j _ => by rw [h, comp_zero]
  refine ⟨D.idx j, ?_⟩
  rw [(genHomEquiv hA hB k _ P).finrank_eq]
  have : Module.Finite k ((D.idx j).out ⟶ (under hA hB).obj P) := IsLocallyFinite.finite_hom _ _
  have : Nontrivial ((D.idx j).out ⟶ (under hA hB).obj P) := ⟨⟨_, 0, hj⟩⟩
  exact Module.finrank_pos.ne'

variable [IsAlgClosed k] [CharZero k]

/-- The unit of the bimodules over two haploid algebras of a non-degenerate category is not
zero. -/
theorem id_unit_bimodulesOverPair_ne_zero (hM : HasTrivialMugerCenter E)
    (h1A : finrank k (𝟙_ E ⟶ A) = 1) (h1B : finrank k (𝟙_ E ⟶ B) = 1) :
    𝟙 (𝟙_ (BimodulesOverPair hA hB)) ≠ 0 := by
  intro h
  have h0 : 𝟙 ((under hA hB).obj (𝟙_ _)) = 0 :=
    ((under hA hB).map_id _).symm.trans (congrArg (under hA hB).map h)
  have hd := finrank_unit_hom_centralUnit (k := k) hM A B
  have : Subsingleton (𝟙_ (DrinfeldCenter E) ⟶ centralUnit A B) := ⟨fun u v => by
    refine DrinfeldCenter.hom_ext ?_
    rw [← Category.comp_id ((DrinfeldCenter.forget E).map u),
      ← Category.comp_id ((DrinfeldCenter.forget E).map v)]
    exact (congrArg (_ ≫ ·) h0).trans (comp_zero.trans
      (comp_zero.symm.trans (congrArg (_ ≫ ·) h0).symm))⟩
  rw [finrank_zero_of_subsingleton, h1A, h1B] at hd
  exact absurd hd (by norm_num)

/-- The bimodules over two phase algebras of a non-degenerate category form an indecomposable
multifusion category. -/
theorem isIndecomposableMultifusion_bimodulesOverPair (hM : HasTrivialMugerCenter E)
    (h1A : finrank k (𝟙_ E ⟶ A) = 1) (h1B : finrank k (𝟙_ E ⟶ B) = 1) :
    IsIndecomposableMultifusion k (BimodulesOverPair hA hB) :=
  isIndecomposableMultifusion_of_central k (isMultifusion_bimodulesOverPair hA hB k)
    (id_unit_bimodulesOverPair_ne_zero hA hB k hM h1A h1B) fun f hff hf =>
      eq_zero_or_eq_id_of_central hM h1A h1B f hff fun X => hf (free hA hB X)

/-- The unit of the bimodules over two phase algebras has a simple summand. -/
theorem exists_simple_retract_unit (hM : HasTrivialMugerCenter E)
    (h1A : finrank k (𝟙_ E ⟶ A) = 1) (h1B : finrank k (𝟙_ E ⟶ B) = 1) :
    ∃ (U : BimodulesOverPair hA hB) (_ : Retract U (𝟙_ (BimodulesOverPair hA hB))), Simple U := by
  have := isMultifusion_bimodulesOverPair hA hB k
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := BimodulesOverPair hA hB)
  cases n with
  | zero =>
    exact absurd (hsum.symm.trans (Fin.sum_univ_zero _))
      (id_unit_bimodulesOverPair_ne_zero hA hB k hM h1A h1B)
  | succ m => exact ⟨_, (c 0).retract, (c 0).simple_obj k⟩

/-- **The dimension of a component.**  For a simple summand of the unit of the bimodules over two
phase algebras, the dimension of its component times those of the algebras is the dimension of
the ambient category. -/
theorem FPdimCat_component_mul (hM : HasTrivialMugerCenter E)
    (h1A : finrank k (𝟙_ E ⟶ A) = 1) (h1B : finrank k (𝟙_ E ⟶ B) = 1)
    [IsMultifusion k (BimodulesOverPair hA hB)] {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) [Simple U]
    [IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory] :
    FPdimCat k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory *
      (FPdim A * FPdim B) = FPdimCat k E := by
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := BimodulesOverPair hA hB)
  obtain ⟨a, ha⟩ := exists_idem_eq k R c hsum
  let S : Fin n → Σ X : BimodulesOverPair hA hB, Retract X (𝟙_ (BimodulesOverPair hA hB)) :=
    Function.update (fun j => ⟨(c j).obj, (c j).retract⟩) a ⟨U, R⟩
  have hR : ∀ j, (S j).2.r ≫ (S j).2.i = (c j).idem := fun j => by
    by_cases h : j = a
    · subst h
      rw [show S j = ⟨U, R⟩ from Function.update_self ..]
      exact ha.symm
    · rw [show S j = ⟨(c j).obj, (c j).retract⟩ from Function.update_of_ne h ..]
      exact (c j).π_comp_ι
  have : ∀ j, Simple (S j).1 := fun j => by
    by_cases h : j = a
    · subst h
      rw [show S j = ⟨U, R⟩ from Function.update_self ..]
      infer_instance
    · rw [show S j = ⟨(c j).obj, (c j).retract⟩ from Function.update_of_ne h ..]
      exact (c j).simple_obj k
  have := SimpleClass.finite_of_isFiniteAbelian k E
  let _ : Fintype (SimpleClass E) := Fintype.ofFinite _
  have hone : regularWeight k (freeFunctor hA hB) (𝟙_ (BimodulesOverPair hA hB)) =
      FPdim A * FPdim B := by
    rw [← FrobeniusPerron.FPdim_tensor k A B, regularWeight_eq_sum,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun a _ => by
      rw [(genHomEquiv hA hB k a.out _).finrank_eq, mul_comm]
      rfl
  have key : ∀ T : Σ X : BimodulesOverPair hA hB, Retract X (𝟙_ (BimodulesOverPair hA hB)),
      T = S a →
      ∀ (_ : IsFusion k
        (componentSubcategory (T.2.r ≫ T.2.i) (T.2.r ≫ T.2.i)).FullSubcategory),
      FPdimCat k (componentSubcategory (T.2.r ≫ T.2.i) (T.2.r ≫ T.2.i)).FullSubcategory *
        (FPdim A * FPdim B) = FPdimCat k E := by
    rintro _ rfl hT
    rw [← hone]
    exact FPdimCat_component_mul_regularWeight_unit k (freeFunctor hA hB)
      (fun P hP => exists_finrank_free_out_ne_zero hA hB k hP) (fun j => (S j).2)
      (fun b b' hb => by rw [hR, hR]; exact horth b b' hb) (by simp only [hR]; exact hsum)
      (fun f hff hf => eq_zero_or_eq_id_of_central hM h1A h1B f hff hf) a
  exact key ⟨U, R⟩ (by simp [S]) inferInstance

end DefectTQFT.Walls
