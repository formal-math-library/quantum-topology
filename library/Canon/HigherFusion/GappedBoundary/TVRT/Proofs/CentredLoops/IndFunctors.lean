import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Extension
import Canon.Lemmas.Export.Category.IndCompletionCompact
import Canon.Lemmas.HigherFusion.GappedBoundary.IndExtension
import Canon.Lemmas.PrTensor.IndSimple

/-!
# Linear functors of finite semisimple categories and their ind-completions

Over an algebraically closed field, linear functors between finite semisimple categories are the
same as the cocontinuous linear functors between the ind-completions that preserve compact objects.

## Main results

* `FurtherNotions.CentredLoops.exists_extension`: functors extend to the ind-completions.
* `FurtherNotions.CentredLoops.exists_restriction`: functors of the ind-completions restrict.
-/

open CategoryTheory CategoryTheory.Limits PrTensor BraidedDualizability
open BraidedDualizability.Invertible TensorCat

universe u

noncomputable section

namespace FurtherNotions.CentredLoops

section Transformations

variable {A : Type (u + 1)} [Category.{u} A] {A' : Type (u + 1)} [Category.{u} A']
  {N : Type (u + 1)} [Category.{u} N] {N' : Type (u + 1)} [Category.{u} N'] {I : A ⥤ N}
  {I' : A' ⥤ N'} {f f' : A ⥤ A'} {F F' : N ⥤ N'} (σ : f ⋙ I' ≅ I ⋙ F) (σ' : f' ⋙ I' ≅ I ⋙ F')

/-- Transformations of functors extend uniquely to the ind-completions. -/
theorem existsUnique_extend [PreservesFilteredColimitsOfSize.{u, u} F] (hI : IsIndCompletion I)
    (φ : f ⟶ f') : ∃! Φ : F ⟶ F', ∀ x, I'.map (φ.app x) ≫ σ'.hom.app x =
      σ.hom.app x ≫ Φ.app (I.obj x) := by
  obtain ⟨Φ, hΦ⟩ := HigherFusion.IndExtension.exists_natTrans hI (G := F) (H := F')
    (σ.inv ≫ Functor.whiskerRight φ I' ≫ σ'.hom)
  refine ⟨Φ, fun x => by simp [hΦ], fun Φ' h => HigherFusion.IndExtension.hom_ext hI fun x => ?_⟩
  rw [← cancel_epi (σ.hom.app x), ← h, hΦ]
  simp

/-- Transformations of functors restrict uniquely from the ind-completions. -/
theorem existsUnique_restrict (hI' : IsIndCompletion I') (Φ : F ⟶ F') :
    ∃! φ : f ⟶ f', ∀ x, I'.map (φ.app x) ≫ σ'.hom.app x = σ.hom.app x ≫ Φ.app (I.obj x) := by
  have := hI'.full
  have := hI'.faithful
  have h (x : A) : I'.map (I'.preimage (σ.hom.app x ≫ Φ.app (I.obj x) ≫ σ'.inv.app x)) =
      σ.hom.app x ≫ Φ.app (I.obj x) ≫ σ'.inv.app x := I'.map_preimage _
  refine ⟨{ app := fun x => I'.preimage (σ.hom.app x ≫ Φ.app (I.obj x) ≫ σ'.inv.app x)
            naturality := fun x y g => I'.map_injective ?_ }, fun x => by simp [h],
    fun φ h' => NatTrans.ext (funext fun x => I'.map_injective ?_)⟩
  · have h₁ := σ.hom.naturality g
    have h₂ := σ'.inv.naturality g
    dsimp at h₁ h₂
    rw [I'.map_comp, I'.map_comp, h, h, reassoc_of% h₁, Φ.naturality_assoc]
    simp [h₂]
  · rw [h, ← reassoc_of% h']
    simp

end Transformations

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  {n : ℕ} {S : Fin n → A}

omit [Linear k A] in
/-- A nonzero retract of an object with scalar endomorphisms is the object. -/
theorem comp_eq_id_of_hasScalarEnd [Linear k A] {x y : A} [Canon.HasScalarEnd_o k x] {p : x ⟶ y}
    {q : y ⟶ x} (h : q ≫ p = 𝟙 y) (h₀ : p ≫ q ≠ 0) : p ≫ q = 𝟙 x := by
  have e := Canon.endScalar_comp (k := k) (p ≫ q) (p ≫ q)
  rw [Category.assoc, reassoc_of% h, left_eq_mul₀ fun e => h₀ (by
    rw [Canon.endScalar_eq_iff.1 e, zero_smul]), Canon.endScalar_eq_iff, one_smul] at e
  exact e

/-- The members of a split family of a semisimple category are simple. -/
theorem simple_of_isSplitFamily [IsFiniteAbelian k A] [IsSemisimple A] (hS : IsSplitFamily k S)
    (i : Fin n) : Simple (S i) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst ha
  obtain ⟨N, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (S i)
  have := hS.hasScalarEnd i
  have h₁ : 𝟙 (S i) ≠ 0 := fun h => one_ne_zero (α := k)
    ((Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := S i)).1 (by simp [h]))
  have h₂ : 𝟙 (S i) = ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv :=
    calc 𝟙 (S i) = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by simp [IsBilimit.total hb]
      _ = _ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₂ ▸ h₁)
  have h₃ : (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j = 𝟙 (T j) := by simp
  have := hT j
  exact Simple.of_iso ⟨_, _, comp_eq_id_of_hasScalarEnd (k := k) h₃ hj, h₃⟩

/-- The images of a split family in the ind-completion are a split family of simple objects. -/
theorem isSplitSimpleFamily_obj [IsFiniteAbelian k A] [IsSemisimple A] {N : Type (u + 1)}
    [Category.{u} N] [Abelian N] [Linear k N] {I : A ⥤ N} [I.Additive] [I.Linear k]
    (hS : IsSplitFamily k S) (hI : IsIndCompletion I) :
    Canon.IsSplitSimpleFamily k fun i => I.obj (S i) := by
  have := hI.full
  have := hI.faithful
  have := IsLocallyFinite.hasKernels k A
  have hss : ∀ x : A, IsSemisimpleObject x := IsSemisimple.isSemisimpleObject
  have hcolim (Y : N) : ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ A) (c : Cocone (F ⋙ I)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
    obtain ⟨J, _, _, F, c, h⟩ := hI.exists_isColimit Y
    exact ⟨J, _, F, c, h⟩
  have hsimple := simple_of_isSplitFamily hS
  refine ⟨fun i => PrTensorLemmas.simple_obj_of_simple I hss hcolim (S i), fun i => ⟨?_⟩,
    fun i j hij f => ?_, fun X hX => ?_⟩
  · have := hS.hasScalarEnd i
    have h : (fun c : k => c • 𝟙 (I.obj (S i))) = (I.map ·) ∘ fun c : k => c • 𝟙 (S i) :=
      funext fun c => by simp
    exact h ▸ Function.Bijective.comp ⟨I.map_injective, I.map_surjective⟩
      (Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := S i))
  · obtain ⟨f, rfl⟩ := I.map_surjective f
    rw [hS.hom_eq_zero i j hij f, I.map_zero]
  · obtain ⟨x, hx, ⟨e⟩⟩ := PrTensorLemmas.exists_simple_iso_obj I hss hcolim X
    obtain ⟨m, σ, p, q, h⟩ := hS.decomp x
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ id_nonzero x)
    have := hsimple (σ j)
    have := isIso_of_hom_simple (f := p j) fun h => hj (by rw [h, zero_comp])
    exact ⟨σ j, ⟨I.mapIso (asIso (p j)).symm ≪≫ e.symm⟩⟩

variable (k A) in
/-- Idempotents split in a finite linear category. -/
theorem isIdempotentComplete_of_isFiniteAbelian [IsFiniteAbelian k A] : IsIdempotentComplete A := by
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  infer_instance

variable [IsFiniteAbelian k A] [IsSemisimple A] {A' : Type (u + 1)} [Category.{u} A']
  [Preadditive A'] [Linear k A'] [IsFiniteAbelian k A'] {N : Type (u + 1)} [Category.{u} N]
  [Preadditive N] [Linear k N] {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  {I : A ⥤ N} [I.Additive] [I.Linear k] {I' : A' ⥤ N'} [I'.Additive] [I'.Linear k]
  (hI : IsIndCompletion I) (hI' : IsIndCompletion I')

include hI hI'

/-- **Extension to the ind-completions.** A linear functor of finite semisimple categories extends
to a cocontinuous linear functor of the ind-completions that preserves compact objects. -/
theorem exists_extension [IsAlgClosed k] (f : A ⥤ A') [f.Additive] [f.Linear k] :
    ∃ F : N ⥤ N', PrTensor.IsCocontinuousLinear k F ∧ PreservesCompactObjects F ∧
      Nonempty (f ⋙ I' ≅ I ⋙ F) := by
  obtain ⟨iN, hN⟩ := Closure.exists_isIndFiniteSemisimple (k := k) (M := N)
    ⟨A, _, _, _, I, ‹_›, ‹_›, ‹_›, ‹_›, hI⟩
  let _ := iN.abelian
  have : HasFiniteColimits A' := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := A')
    infer_instance
  have := Closure.hasColimits_of_isIndCompletion hI'
  obtain ⟨n, S, hS⟩ := exists_isSplitFamily k (A := A)
  have hr := isSplitSimpleFamily_obj hS hI
  obtain ⟨F, hF, e⟩ := hr.exists_cocontinuousLinear fun i => I'.obj (f.obj (S i))
  have := hF.additive
  have := hF.linear
  obtain ⟨η, -⟩ := hS.exists_natIso (F := f ⋙ I') (G := I ⋙ F) fun i => (e i).some.symm
  have := isIdempotentComplete_of_isFiniteAbelian k A
  have := isIdempotentComplete_of_isFiniteAbelian k A'
  refine ⟨F, isCocontinuousLinear_iff.2 hF, fun X hX => ?_, ⟨η⟩⟩
  obtain ⟨x, ⟨e⟩⟩ := (Export.isFinitelyPresentable_iff_exists_iso_obj hI X).1 hX
  exact (Export.isFinitelyPresentable_iff_exists_iso_obj hI' _).2
    ⟨f.obj x, ⟨F.mapIso e ≪≫ (η.app x).symm⟩⟩

omit [IsFiniteAbelian k A] [IsSemisimple A] in
/-- **Restriction from the ind-completions.** A linear functor of the ind-completions that preserves
compact objects restricts to a linear functor. -/
theorem exists_restriction {F : N ⥤ N'} [F.Additive] [F.Linear k]
    (hF : PreservesCompactObjects F) :
    ∃ (f : A ⥤ A') (_ : f.Additive) (_ : f.Linear k), Nonempty (f ⋙ I' ≅ I ⋙ F) := by
  have := hI'.full
  have := hI'.faithful
  have := isIdempotentComplete_of_isFiniteAbelian k A'
  have h (x : A) : I'.essImage ((I ⋙ F).obj x) := by
    obtain ⟨y, ⟨e⟩⟩ := (Export.isFinitelyPresentable_iff_exists_iso_obj hI' _).1
      (hF _ (hI.isFinitelyPresentable_obj x))
    exact ⟨y, ⟨e.symm⟩⟩
  let f := Functor.essImage.liftFunctor (I ⋙ F) I' h
  let η : f ⋙ I' ≅ I ⋙ F := Functor.essImage.liftFunctorCompIso (I ⋙ F) I' h
  have := Functor.additive_of_iso η.symm
  have := Functor.linear_of_iso k η.symm
  exact ⟨f, Functor.additive_of_comp_faithful f I', ⟨fun a z => I'.map_injective
    (((f ⋙ I').map_smul z a).trans (I'.map_smul z (f.map a)).symm)⟩, ⟨η⟩⟩

end FurtherNotions.CentredLoops
