import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleCover

/-!
# Complexes of D-modules split along a finite cover by disjoint open subschemes

For finitely many open immersions `j_i : V_i ⟶ Y` with disjoint ranges covering `Y`, the derived
category of `D_Y`-modules is split by the functors `j_i^!` and `j_{i*}`.

## Main results

* `ClassicalLanglands.restrictDModulesSplitFamily`: the splitting of D-modules.
* `ClassicalLanglands.shriekPullbackSplitFamily`: the splitting of their derived category.
-/

universe w u t

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

noncomputable section

namespace ClassicalLanglands

variable {k : Type u}

section Modules

variable [CommRing k] {Y : Over (Spec (CommRingCat.of k))}

/-- A D-module on a subscheme pushes forward to zero on a disjoint one. -/
theorem isZero_restrictDModules_pushforwardDModules {V V' : Over (Spec (CommRingCat.of k))}
    (j : V ⟶ Y) (j' : V' ⟶ Y) [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    (h : j.left.opensRange ⊓ j'.left.opensRange = ⊥)
    (N : SheafOfModules.{u} (differentialOperatorSheaf V)) :
    IsZero ((restrictDModules j').obj ((pushforwardDModules j).obj N)) :=
  (isZero_restrictDModules_iff j' _).2 fun W hW s => by
    have hle : j.left ⁻¹ᵁ W ≤ ⊥ := fun x hx =>
      (h.le (show j.left x ∈ j.left.opensRange ⊓ j'.left.opensRange from ⟨⟨x, rfl⟩, hW hx⟩)).elim
    exact (subsingleton_sections_of_le_bot N hle).elim _ _

variable {ι : Type t} {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Y)
  [∀ i, IsOpenImmersion (j i).left]

/-- Restriction to the members of a cover detects isomorphisms of D-modules. -/
theorem isIso_of_restrictDModules_cover (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : M ⟶ N)
    (h : ∀ i, IsIso ((restrictDModules (j i)).map f)) : IsIso f := by
  have hz : ∀ K : SheafOfModules.{u} (differentialOperatorSheaf Y),
      (∀ i, IsZero ((restrictDModules (j i)).obj K)) → IsZero K := fun K hK =>
    isZero_of_sections_eq_zero fun x U hx => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (Set.mem_univ x))
      exact ⟨U ⊓ (j i).left.opensRange, ⟨hx, hi⟩, inf_le_left,
        (isZero_restrictDModules_iff (j i) K).1 (hK i) _ inf_le_right⟩
  have := Preadditive.mono_of_isZero_kernel f (hz _ fun i =>
    have := h i
    (isZero_kernel_of_mono ((restrictDModules (j i)).map f)).of_iso
      (PreservesKernel.iso (restrictDModules (j i)) f))
  have := Preadditive.epi_of_isZero_cokernel f (hz _ fun i =>
    have := h i
    (isZero_cokernel_of_epi ((restrictDModules (j i)).map f)).of_iso
      (PreservesCokernel.iso (restrictDModules (j i)) f))
  exact isIso_of_mono_of_epi f

variable (hdisj : Pairwise fun i i' => (j i).left.opensRange ⊓ (j i').left.opensRange = ⊥)
  (hcov : ⨆ i, (j i).left.opensRange = ⊤)

/-- D-modules split along a finite cover by disjoint open subschemes. -/
def restrictDModulesSplitFamily :
    SplitFamily (fun i => restrictDModules (j i)) (fun i => pushforwardDModules (j i)) where
  adj i := restrictDModulesAdjunction (j i)
  additive _ := inferInstance
  isIso_counit _ _ := inferInstance
  isZero _ _ h := isZero_restrictDModules_pushforwardDModules _ _ (hdisj h)
  isIso f hf := isIso_of_restrictDModules_cover j hcov f hf

end Modules

section Derived

variable [Field k] [CharZero k] {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {ι : Type t}
  [Finite ι] {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Y)
  [∀ i, IsOpenImmersion (j i).left] [∀ i, Smooth (V i).hom] [∀ i, QuasiCompact (V i).hom]
  (hdisj : Pairwise fun i i' => (j i).left.opensRange ⊓ (j i').left.opensRange = ⊥)
  (hcov : ⨆ i, (j i).left.opensRange = ⊤)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- **The derived category of D-modules is split by `j_i^!` and `j_{i*}` along a finite cover by
disjoint open subschemes.** -/
def shriekPullbackSplitFamily :
    SplitFamily (fun i => shriekPullback.{w, w, u} (j i))
      (fun i => directImage.{w, w, u} (j i)) :=
  let S := restrictDModulesSplitFamily j hdisj hcov
  haveI : ∀ i, (pushforwardDModules (j i)).Additive := fun _ => inferInstance
  haveI : ∀ i, PreservesFiniteLimits (pushforwardDModules (j i)) := fun i =>
    S.preservesFiniteLimits i
  haveI : ∀ i, PreservesFiniteColimits (pushforwardDModules (j i)) := fun i =>
    S.preservesFiniteColimits i
  S.mapDerived.ofRightAdjoints (fun i => (shriekPullbackOpenIso (j i)).symm)
    fun i => shriekPullbackDirectImageAdjunction (j i)

end Derived

end ClassicalLanglands
