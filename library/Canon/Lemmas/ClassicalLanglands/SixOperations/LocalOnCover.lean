import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Modules and complexes are determined on an open cover

For a sheaf of rings on a space and an open cover, a module, or an object of the derived category,
whose restrictions to the members of the cover vanish is zero, so a morphism is invertible exactly
when its restrictions are.  Cohomology commutes with restriction, so a property of modules that is
local on the cover gives a local property of complexes.

## Main results

* `ClassicalLanglands.isZero_of_forall_isZero_restrictModules`.
* `ClassicalLanglands.isZero_derived_of_forall_isZero_restrictModules`.
* `ClassicalLanglands.isIso_derived_of_forall_isIso_restrictModules`.
* `ClassicalLanglands.homologyIn_iff_forall_restrictModules`.
-/

universe w w' u t

open CategoryTheory Limits TopologicalSpace Opposite Pretriangulated

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {ι : Type t}
  {D : ι → Opens X}

/-- A module whose restrictions to the members of an open cover vanish is zero. -/
theorem isZero_of_forall_isZero_restrictModules (hD : ⨆ i, D i = ⊤) {M : SheafOfModules.{u} R}
    (h : ∀ i, IsZero ((restrictModules (D i) R).obj M)) : IsZero M := by
  suffices 𝟙 M = 0 from (IsZero.iff_id_eq_zero _).2 this
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩ (fun i => D i ⊓ W.unop) W.unop
    (fun i => homOfLE inf_le_right) ?_ _ _ fun i => ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hD.ge (Set.mem_univ x) : x ∈ ⨆ i, D i)
    exact Opens.mem_iSup.2 ⟨i, hi, hx⟩
  · let V : Opens ((Opens.toTopCat X).obj (D i)) := (Opens.map (D i).inclusion').obj W.unop
    have hV : (openImage (D i)).obj V = D i ⊓ W.unop :=
      (TopologicalSpace.Opens.functor_map_eq_inf (D i) W.unop).trans (inf_comm _ _)
    have : Subsingleton (M.val.obj (op ((openImage (D i)).obj V))) := by
      refine ⟨fun a b => ?_⟩
      have h0 : ∀ c : ((restrictModules (D i) R).obj M).val.obj (op V), c = 0 := fun c =>
        congrArg (fun φ : (restrictModules (D i) R).obj M ⟶ (restrictModules (D i) R).obj M =>
          (φ.val.app (op V)).hom c) ((IsZero.iff_id_eq_zero _).1 (h i))
      exact (h0 a).trans (h0 b).symm
    rw [hV] at this
    exact this.elim _ _

/-- A morphism of modules whose restrictions to the members of an open cover are invertible is
invertible. -/
theorem isIso_of_forall_isIso_restrictModules (hD : ⨆ i, D i = ⊤) {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) (h : ∀ i, IsIso ((restrictModules (D i) R).map f)) : IsIso f := by
  have hk : IsZero (kernel f) := isZero_of_forall_isZero_restrictModules hD fun i =>
    have := h i
    (isZero_kernel_of_mono ((restrictModules (D i) R).map f)).of_iso
      (PreservesKernel.iso (restrictModules (D i) R) f)
  have hc : IsZero (cokernel f) := isZero_of_forall_isZero_restrictModules hD fun i =>
    have := h i
    (isZero_cokernel_of_epi ((restrictModules (D i) R).map f)).of_iso
      (PreservesCokernel.iso (restrictModules (D i) R) f)
  have := Preadditive.mono_of_isZero_kernel f hk
  have := Preadditive.epi_of_isZero_cokernel f hc
  exact isIso_of_mono_of_epi f

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (D i) R))]

/-- An object of the derived category whose restrictions to the members of an open cover vanish
is zero. -/
theorem isZero_derived_of_forall_isZero_restrictModules (hD : ⨆ i, D i = ⊤)
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (h : ∀ i, IsZero ((restrictModules (D i) R).mapDerivedCategory.obj A)) : IsZero A := by
  suffices IsIso (0 : A ⟶ A) from
    (IsZero.iff_id_eq_zero A).2 ((cancel_epi (0 : A ⟶ A)).1 (by simp))
  rw [DerivedCategory.isIso_iff]
  intro n
  have hn : IsZero ((DerivedCategory.homologyFunctor _ n).obj A) := by
    refine isZero_of_forall_isZero_restrictModules hD fun i => ?_
    exact ((DerivedCategory.homologyFunctor _ n).map_isZero (h i)).of_iso
      (((restrictModules (D i) R).mapDerivedHomologyIso n).app A).symm
  exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩

/-- A morphism of the derived category whose restrictions to the members of an open cover are
invertible is invertible. -/
theorem isIso_derived_of_forall_isIso_restrictModules (hD : ⨆ i, D i = ⊤)
    {A B : DerivedCategory (SheafOfModules.{u} R)} (f : A ⟶ B)
    (h : ∀ i, IsIso ((restrictModules (D i) R).mapDerivedCategory.map f)) : IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_derived_of_forall_isZero_restrictModules hD fun i => ?_)
  exact Triangle.isZero₃_of_isIso₁ _
    ((restrictModules (D i) R).mapDerivedCategory.map_distinguished _ hT) (h i)

/-- Cohomology in a property local on an open cover is local on the cover. -/
theorem homologyIn_iff_forall_restrictModules (P : ObjectProperty (SheafOfModules.{u} R))
    (Q : ∀ i, ObjectProperty (SheafOfModules.{u} (restrictSheafRing (D i) R)))
    [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (hP : ∀ M, P M ↔ ∀ i, Q i ((restrictModules (D i) R).obj M))
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    DerivedCategory.homologyIn P A ↔ ∀ i,
      DerivedCategory.homologyIn (Q i) ((restrictModules (D i) R).mapDerivedCategory.obj A) := by
  refine ⟨fun h i n => ?_, fun h n => (hP _).2 fun i => ?_⟩
  · exact (Q i).prop_of_iso (((restrictModules (D i) R).mapDerivedHomologyIso n).app A).symm
      ((hP _).1 (h n) i)
  · exact (Q i).prop_of_iso (((restrictModules (D i) R).mapDerivedHomologyIso n).app A) (h i n)

end ClassicalLanglands
