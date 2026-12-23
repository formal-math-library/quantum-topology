import Canon.Lemmas.CategoryTheory.Abelian.NoetherianInjective
import Mathlib.CategoryTheory.Preadditive.LiftToFinset

/-!
# Noetherian objects and coproducts

Let `C` be a Grothendieck abelian category in which the noetherian objects separate morphisms.  The
morphisms and the extensions from a noetherian object to a coproduct come from finite partial sums.
Conversely, an object is noetherian if its morphisms to coproducts of injective objects do.
-/

universe w w' v u

namespace CategoryTheory

open Limits Abelian CoproductsFromFiniteFiltered

variable {C : Type u} [Category.{v} C]

/-- The projection of a coproduct to a finite partial sum is the identity on its terms. -/
theorem Limits.Sigma.ι_comp_sum [Preadditive C] {J : Type*} [DecidableEq J] (Y : J → C)
    [HasCoproduct Y] (s : Finset J) {j : J} (hj : j ∈ s) :
    Sigma.ι Y j ≫ ∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i = Sigma.ι Y j := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun i _ h => ?_) fun h => absurd hj h,
    Sigma.ι_π_eq_id_assoc]
  rw [Sigma.ι_π_of_ne_assoc _ h.symm, zero_comp]

/-- The projection of a coproduct to a finite partial sum is the identity on this sum. -/
theorem Limits.CoproductsFromFiniteFiltered.ι_comp_sum [Preadditive C] [HasFiniteCoproducts C]
    {J : Type*} [DecidableEq J] (Y : J → C) [HasCoproduct Y] (S : Finset (Discrete J)) :
    (finiteSubcoproductsCocone Y).ι.app S ≫ ∑ i ∈ S.image Discrete.as, Sigma.π Y i ≫ Sigma.ι Y i =
      (finiteSubcoproductsCocone Y).ι.app S := by
  refine Sigma.hom_ext _ _ fun v => ?_
  have : Sigma.ι (fun x : S => (Discrete.functor Y).obj x) v ≫
      (finiteSubcoproductsCocone Y).ι.app S = Sigma.ι Y v.1.as := colimit.ι_desc _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) this).trans
    ((Sigma.ι_comp_sum Y _ (Finset.mem_image_of_mem _ v.2)).trans this.symm))

variable [Abelian C] [IsGrothendieckAbelian.{w} C] {J : Type w} [DecidableEq J] (Y : J → C)

/-- If the noetherian objects separate morphisms, a morphism from a noetherian object to a coproduct
comes from a finite partial sum. -/
theorem exists_finset_sum_comp_eq (h : (isNoetherianObject (C := C)).IsSeparating) {X : C}
    [IsNoetherianObject X] (f : X ⟶ ∐ Y) :
    ∃ s : Finset J, f ≫ ∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i = f := by
  obtain ⟨S, g, rfl⟩ := exists_comp_ι_eq_of_isNoetherianObject
    (isColimitFiniteSubproductsCocone Y) h f
  exact ⟨_, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (ι_comp_sum Y S))⟩

/-- If the noetherian objects separate morphisms, an extension class of a noetherian object by a
coproduct comes from a finite partial sum. -/
theorem exists_finset_comp_sum_eq [HasExt.{w'} C] (h : (isNoetherianObject (C := C)).IsSeparating)
    {X : C} [IsNoetherianObject X] {n : ℕ} (x : Ext.{w'} X (∐ Y) n) :
    ∃ s : Finset J, x.comp (Ext.mk₀ (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i)) (add_zero n) = x := by
  obtain ⟨S, y, rfl⟩ := (exists_ext_of_isNoetherianObject
    (isColimitFiniteSubproductsCocone Y) h n).1 x
  exact ⟨_, (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans (congrArg (y.comp · (add_zero n))
    ((Ext.mk₀_comp_mk₀ _ _).trans (congrArg Ext.mk₀ (ι_comp_sum Y S))))⟩

/-- **A criterion for noetherian objects**: if the noetherian objects separate morphisms, an object
is noetherian as soon as its morphisms to countable coproducts of injective objects come from finite
partial sums. -/
theorem isNoetherianObject_of_forall_sigma (h : (isNoetherianObject (C := C)).IsSeparating) {H : C}
    (hH : ∀ (I : ULift.{w} ℕ → C), (∀ i, Injective (I i)) → ∀ f : H ⟶ ∐ I,
      ∃ s : Finset (ULift.{w} ℕ), f ≫ ∑ i ∈ s, Sigma.π I i ≫ Sigma.ι I i = f) :
    IsNoetherianObject H := by
  have := IsGrothendieckAbelian.enoughInjectives.{w} (C := C)
  refine (isNoetherianObject_iff_monotone_chain_condition H).2 fun A => ?_
  let E (i : ULift.{w} ℕ) : C := Injective.under (cokernel (A i.down).arrow)
  let q (i : ULift.{w} ℕ) : H ⟶ E i := cokernel.π _ ≫ Injective.ι _
  let T (n : ℕ) : H ⟶ ∐ E := ∑ i ∈ Finset.range n, q ⟨i⟩ ≫ Sigma.ι E ⟨i⟩
  have hq {n m : ℕ} (hnm : n ≤ m) : (A n).arrow ≫ q ⟨m⟩ = 0 := by
    rw [← Subobject.ofLE_arrow (A.monotone hnm), Category.assoc, cokernel.condition_assoc,
      zero_comp, comp_zero]
  have hT {n m : ℕ} (hnm : n ≤ m) : (A n).arrow ≫ T m = (A n).arrow ≫ T n := by
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    refine (Finset.sum_subset (Finset.range_subset_range.2 hnm) fun i _ hi => ?_).symm
    rw [← Category.assoc, hq (by simpa using hi), zero_comp]
  let F : ULift.{w} ℕ ⥤ MonoOver H :=
    { obj j := MonoOver.mk (A j.down).arrow
      map {i j} u := MonoOver.homMk (Subobject.ofLE _ _ (A.monotone (show i ≤ j from leOfHom u))) }
  let s : Cocone (F ⋙ MonoOver.forget _ ⋙ Over.forget _) := Cocone.mk H
    { app j := (A j.down).arrow
      naturality i j u := (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm }
  have hs : Mono (colimit.desc _ s) :=
    IsGrothendieckAbelian.mono_of_isColimit_monoOver F (colimit.isColimit _) _ fun j =>
      colimit.ι_desc _ _
  let t : Cocone (F ⋙ MonoOver.forget _ ⋙ Over.forget _) := Cocone.mk (∐ E)
    { app j := (A j.down).arrow ≫ T j.down
      naturality i j u := by
        have hu : i.down ≤ j.down := (leOfHom u : i ≤ j)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T j.down)
          (Subobject.ofLE_arrow _)).trans ((hT hu).trans (Category.comp_id _).symm)) }
  have hE : Injective (∐ E) := injective_sigma h E fun i => inferInstance
  let f : H ⟶ ∐ E := Injective.factorThru (colimit.desc _ t) (colimit.desc _ s)
  have hf (n : ℕ) : (A n).arrow ≫ f = (A n).arrow ≫ T n := by
    have hst : colimit.desc _ s ≫ f = colimit.desc _ t := Injective.comp_factorThru _ _
    have hns : colimit.ι (F ⋙ MonoOver.forget _ ⋙ Over.forget _) ⟨n⟩ ≫ colimit.desc _ s =
      (A n).arrow := colimit.ι_desc s ⟨n⟩
    have hnt : colimit.ι (F ⋙ MonoOver.forget _ ⋙ Over.forget _) ⟨n⟩ ≫ colimit.desc _ t =
      (A n).arrow ≫ T n := colimit.ι_desc t ⟨n⟩
    rw [← hnt, ← hst, ← hns]
    exact Category.assoc _ _ _
  obtain ⟨S, hS⟩ := hH E (fun i => inferInstance) f
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ S, i.down < N :=
    ⟨S.sup ULift.down + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := ULift.down) hi)⟩
  have h₀ : f ≫ Sigma.π E ⟨N⟩ = 0 := by
    rw [← hS, Category.assoc, Preadditive.sum_comp, Finset.sum_eq_zero fun i hi => ?_, comp_zero]
    rw [Category.assoc, Sigma.ι_π_of_ne _ fun h => (hN i hi).ne (congrArg ULift.down h), comp_zero]
  refine ⟨N, fun m hm => le_antisymm (A.monotone hm) (Subobject.le_of_factors ?_)⟩
  have h₁ : T (m + 1) ≫ Sigma.π E ⟨N⟩ = q ⟨N⟩ := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single N (fun i _ hi => ?_) fun h => ?_]
    · rw [Category.assoc, Sigma.ι_π_eq_id, Category.comp_id]
    · rw [Category.assoc, Sigma.ι_π_of_ne _ fun h => hi (congrArg ULift.down h), comp_zero]
    · exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) h
  rw [Subobject.factors_iff_comp_cokernel_π_eq_zero]
  refine zero_of_comp_mono (Injective.ι _) ?_
  rw [Category.assoc]
  refine (congrArg ((A m).arrow ≫ ·) h₁).symm.trans ?_
  rw [← Category.assoc, hT m.le_succ, ← hf, Category.assoc, h₀, comp_zero]

end CategoryTheory
