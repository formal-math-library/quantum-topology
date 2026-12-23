import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.Condensation.LocalModRev
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# The trace of the twist on tensor products with a local module

Let `C` be a fusion category with a ribbon structure `θ` and `A` a condensable algebra with
`θ_A = 𝟙`.

* `FurtherTheorems.Condensation.endScalar_ribbonTrace_twist_obj_eq_sum`: the trace of the twist is
  additive along additive functors from semisimple categories.
* `FurtherTheorems.Condensation.endScalar_ribbonTrace_twist_tensor_eq_zero`: the twist has trace zero
  on `R ⊗_A M` when `M` is local and the simple module `R` is not.
* `FurtherTheorems.Condensation.nonempty_free_tensor_iso`: for the free module on `X` this tensor
  product is `X ⊗ M`.
-/

universe w v' u' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace FurtherTheorems.Condensation

open TensorCat

section Free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [IsCommMonObj A] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A balanced morphism `f` from `P ⊗ N` to `Z` presents `Z` as `P ⊗_A N` if it has a section `s`
for which `f ≫ s` does not change the projection. -/
theorem nonempty_tensor_iso_of_balanced {P N : RightMod A} {Z : C} (f : P.X ⊗ N.X ⟶ Z)
    (hf : P.act ▷ N.X ≫ f = (α_ P.X A N.X).hom ≫ P.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f)
    (s : Z ⟶ P.X ⊗ N.X) (hs : s ≫ f = 𝟙 Z)
    (hπ : f ≫ s ≫ RightMod.tensorπ P N = RightMod.tensorπ P N) : Nonempty ((P ⊗ N).X ≅ Z) :=
  ⟨⟨RightMod.tensorDesc f hf, s ≫ RightMod.tensorπ P N, by
    rw [← cancel_epi (RightMod.tensorπ P N), RightMod.tensorπ_desc_assoc, hπ, Category.comp_id],
    by rw [Category.assoc, RightMod.tensorπ_desc, hs]⟩⟩

/-- The tensor product over `A` of the free module on `X` and a module `N` is, as an object,
`X ⊗ N`. -/
theorem nonempty_free_tensor_iso (X : C) (N : RightMod A) :
    Nonempty ((RightMod.free A X ⊗ N).X ≅ X ⊗ N.X) := by
  have key : ∀ (l : A ⊗ N.X ⟶ N.X) (Q : C) (π : (X ⊗ A) ⊗ N.X ⟶ Q),
      η[A] ▷ N.X ≫ l = (λ_ N.X).hom → μ[A] ▷ N.X ≫ l = (α_ A A N.X).hom ≫ A ◁ l ≫ l →
      FreeMod.act A X ▷ N.X ≫ π = (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ π →
      FreeMod.act A X ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ l =
          (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ (α_ X A N.X).hom ≫ X ◁ l ∧
        FreeMod.unit A X ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ l = 𝟙 (X ⊗ N.X) ∧
        ((α_ X A N.X).hom ≫ X ◁ l) ≫ FreeMod.unit A X ▷ N.X ≫ π = π := by
    intro l Q π h1 h2 hπ
    refine ⟨?_, ?_, ?_⟩
    · calc _ = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫ X ◁ (μ[A] ▷ N.X ≫ l) := by
            simp only [FreeMod.act]; monoidal
        _ = _ := by rw [h2]; monoidal
    · calc _ = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫ X ◁ (η[A] ▷ N.X ≫ l) := by
            simp only [FreeMod.unit]; monoidal
        _ = _ := by rw [h1]; monoidal
    · rw [Category.assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc, ← hπ,
        ← comp_whiskerRight_assoc, FreeMod.unit_whiskerRight_act, id_whiskerRight,
        Category.id_comp]
  obtain ⟨h1, h2, h3⟩ := key _ _ (RightMod.tensorπ (RightMod.free A X) N) (RightMod.lact_one N)
    (RightMod.lact_mul N) (RightMod.tensorπ_condition (RightMod.free A X) N)
  exact nonempty_tensor_iso_of_balanced (P := RightMod.free A X) _ h1 _ h2 h3

end Free

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

section Hom

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A simple local module has no morphism but zero to the tensor product over `A` of a simple
module that is not local and a local module. -/
theorem hom_tensor_eq_zero_of_not_isLocal [IsFusion k (RightMod A)] {P R M : RightMod A} [Simple P]
    [Simple R] (hP : RightMod.isLocal A P) (hR : ¬ RightMod.isLocal A R)
    (hM : RightMod.isLocal A M) (f : P ⟶ R ⊗ M) : f = 0 := by
  have := IsLocallyFinite.hasKernels k (RightMod A)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := RightMod A)
  by_contra hf
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k (R ⊗ M)) hf
  have h0 : tensorRightHomEquiv R M Mᘁ P r ≠ 0 := by
    intro h
    have hr0 : r = 0 := by
      rw [← (tensorRightHomEquiv R M Mᘁ P).symm_apply_apply r, h]
      simp [tensorRightHomEquiv]
    rw [hr0, comp_zero] at hr
    exact id_nonzero P hr.symm
  -- otherwise `R` is a retract of the local module `P ⊗_A M*`
  obtain ⟨s, hs⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k (P ⊗ Mᘁ)) h0
  exact hR (RightMod.isLocal_retract ⟨_, s, hs⟩
    (RightMod.isLocal_tensor hP (RightMod.isLocal_of_exactPairing_right M Mᘁ hM)))

end Hom

variable [IsFusion k C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of the twist is additive along an additive functor from a semisimple category. -/
theorem endScalar_ribbonTrace_twist_obj_eq_sum [IsAlgClosed k] {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [IsLocallyFinite k D] [IsSemisimple D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Additive] (X : D) :
    endScalar k (ribbonTrace θ (θ.hom.app (F.obj X))) =
      ∑ a : SimpleClass D, (Module.finrank k (a.out ⟶ X) : k) *
        endScalar k (ribbonTrace θ (θ.hom.app (F.obj a.out))) := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h := cyclic_id_eq_sum_simpleClass k
    (fun (X : D) (f : X ⟶ X) => endScalar k (ribbonTrace θ (F.map f ≫ θ.hom.app (F.obj X))))
    (fun X => by rw [F.map_zero, zero_comp, ribbonTrace_zero, endScalar_zero])
    (fun X f g => by rw [F.map_add, Preadditive.add_comp, ribbonTrace_add, endScalar_add hU])
    (fun X Y f g => by
      rw [F.map_comp, Category.assoc, ribbonTrace_comm, Category.assoc, F.map_comp, Category.assoc]
      exact congrArg (fun t => endScalar k (ribbonTrace θ (F.map g ≫ t)))
        (θ.hom.naturality (F.map f)).symm)
    X
  simpa only [F.map_id, Category.id_comp, nsmul_eq_mul] using h

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsCommMonObj A]

variable {k} in
/-- **The twist has trace zero on a simple module that is not local**: for the reverse braiding it
is the inverse twist. -/
theorem endScalar_ribbonTrace_twist_eq_zero (hA : IsCondensable k A) (hθ : IsRibbon θ)
    (hθA : θ.hom.app A = 𝟙 A) (M : RightMod A)
    (hM : ∀ f : M ⟶ M, ∃ c : k, f.1 = c • 𝟙 M.X) (hloc : ¬ RightMod.isLocal A M) :
    endScalar k (ribbonTrace θ (θ.hom.app M.X)) = 0 := by
  have hA' : IsCondensable k (RevBraided.of A) := ⟨inferInstance, hA.2.1, hA.2.2⟩
  have hθA' : (RevBraided.twist θ).hom.app (RevBraided.of A) = 𝟙 (RevBraided.of A) := by
    have h := Iso.hom_inv_id_app θ A
    rw [hθA] at h
    exact (Category.id_comp _).symm.trans h
  let N : RightMod (RevBraided.of A) := ⟨M.X, M.act, M.act_one, M.act_mul⟩
  have h := RightMod.endScalar_ribbonTrace_inv_app_eq_zero hA'
    (RevBraided.isRibbon_twist_iff.2 hθ).1 hθA' N (fun f => hM ⟨f.1, f.2⟩)
    (fun hl => hloc ((LocalMod.local_inv_iff M.act).1 hl))
  rwa [RevBraided.ribbonTrace_twist hθ] at h

/-- The twist has trace zero on the tensor product over `A` of a simple module that is not local
and a local module. -/
theorem endScalar_ribbonTrace_twist_tensor_eq_zero [IsAlgClosed k] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (hA : IsCondensable k A)
    (hθ : IsRibbon θ) (hθA : θ.hom.app A = 𝟙 A) {R M : RightMod A} [Simple R]
    (hR : ¬ RightMod.isLocal A R) (hM : RightMod.isLocal A M) :
    endScalar k (ribbonTrace θ (θ.hom.app (R ⊗ M).X)) = 0 := by
  have hF : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := SimpleClass.finite_of_isFiniteAbelian k (RightMod A)
  let _ := Fintype.ofFinite (SimpleClass (RightMod A))
  refine (endScalar_ribbonTrace_twist_obj_eq_sum k (RightMod.forget A) (R ⊗ M)).trans
    (Finset.sum_eq_zero fun P _ => ?_)
  by_cases hP : RightMod.isLocal A P.out
  · have : Subsingleton (P.out ⟶ R ⊗ M) := ⟨fun f g =>
      (hom_tensor_eq_zero_of_not_isLocal k hP hR hM f).trans
        (hom_tensor_eq_zero_of_not_isLocal k hP hR hM g).symm⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
  · refine mul_eq_zero_of_right _ (endScalar_ribbonTrace_twist_eq_zero hA hθ hθA P.out
      (fun f => ?_) hP)
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k P.out inferInstance f
    exact ⟨c, by rw [hc, RightMod.smul_val, RightMod.id_val]⟩

end FurtherTheorems.Condensation
