import Canon.LanglandsSatake.Torus.Convolution
import Canon.LanglandsSatake.Torus.Convolve.Sanity
import Canon.LanglandsStatement.Satake.Torus.Sanity
import Canon.Lemmas.LanglandsSatake.Torus.ConvolutionSymmetry

/-!
# Tests for the monoidal category of convolution on the Satake category of a torus

The product of the delta modules at `a` and `b` is the delta module at `a + b`.  The category is
semisimple, and every object that is not zero contains a delta module.  For a lattice the category
is that of the representations of the dual torus, with their tensor product, and de Rham cohomology
is a monoidal functor.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 2000

universe u

open CategoryTheory MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.ConvolutionTests

open scoped Classical
open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-! ### Tests -/

/-- Taking stalks makes convolution the tensor product of graded spaces, as monoidal categories. -/
theorem nonempty_stalks_monoidal :
    letI := convolutionMonoidal k M
    Nonempty (stalks k M).Monoidal :=
  ⟨stalksMonoidal⟩

/-- Convolution agrees with the graded tensor product of stalks. -/
theorem nonempty_convolve_iso_tensor (A B : TorusSatakeCat k M) :
    Nonempty ((stalks k M).obj (convolve A B) ≅ (stalks k M).obj (A ⊗ B)) :=
  ⟨stalksConvolveIso.{u} A B ≪≫ convolutionIso.{u} _ _ ≪≫
    (Functor.Monoidal.μIso (TorusSatakeCat.stalks (k := k) (M := M)) A B)⟩

/-- The unit of convolution has no stalk away from the base point. -/
theorem isZero_stalks_unit {y : TorusGrassmannianPoints k M} (h : y ≠ 0) :
    IsZero ((stalks k M).obj (convolutionMonoidal k M).tensorUnit y) :=
  (GradedObject.isInitialSingleObjApply 0 (𝟙_ (ModuleCat.{u} k)) y h).isZero.of_iso
    ((GradedObject.eval y).mapIso (TorusSatakeCat.stalksDeltaIso 0))

/-- In the monoidal category of convolution the product of the delta modules at `a` and `b` is a
line at `a + b`. -/
theorem nonempty_stalks_tensorObj_delta (a b : TorusGrassmannianPoints k M) :
    Nonempty ((stalks k M).obj ((convolutionMonoidal k M).tensorObj (TorusSatakeCat.delta a)
      (TorusSatakeCat.delta b)) (a + b) ≅ 𝟙_ (ModuleCat.{u} k)) :=
  ConvolveTests.nonempty_stalks_convolve_delta a b

/-- An object with a line at `y` and zero at the other points is the delta module at `y`. -/
theorem nonempty_iso_delta {A : TorusSatakeCat k M} {y : TorusGrassmannianPoints k M}
    (h₁ : Nonempty ((stalks k M).obj A y ≅ 𝟙_ (ModuleCat.{u} k)))
    (h₀ : ∀ z ≠ y, IsZero ((stalks k M).obj A z)) : Nonempty (A ≅ TorusSatakeCat.delta y) := by
  obtain ⟨e⟩ := h₁
  refine ⟨(stalksFullyFaithful (k := k) (M := M)).preimageIso (GradedObject.isoMk _ _ (fun z =>
    if h : z = y then eqToIso (by rw [h]) ≪≫ e ≪≫ (GradedObject.singleObjApplyIsoOfEq y _ z h).symm
    else (h₀ z h).iso (GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) z h).isZero) ≪≫
      (TorusSatakeCat.stalksDeltaIso y).symm)⟩

/-- **`IC_a ⋆ IC_b = IC_(a + b)`**: the product of the delta modules at `a` and `b` is the delta
module at `a + b`. -/
theorem nonempty_tensorObj_delta_iso (a b : TorusGrassmannianPoints k M) :
    Nonempty ((convolutionMonoidal k M).tensorObj (TorusSatakeCat.delta a)
      (TorusSatakeCat.delta b) ≅ TorusSatakeCat.delta (a + b)) :=
  nonempty_iso_delta (nonempty_stalks_tensorObj_delta a b)
    fun _ h => ConvolveTests.isZero_stalks_convolve_delta h

/-- Monomorphisms of families of stalks are injective. -/
theorem injective_of_mono {F G : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory}
    (g : F ⟶ G) [Mono g] (y : TorusGrassmannianPoints k M) :
    Function.Injective (g.hom y).hom := by
  have hF := F.property
  let K : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory :=
    ⟨fun y => ModuleCat.of k (LinearMap.ker (g.hom y).hom), fun y => by
        have := hF.1 y
        infer_instance, hF.2.1.subset fun y (hy : Nontrivial (LinearMap.ker (g.hom y).hom)) =>
          (LinearMap.ker (g.hom y).hom).subtype_injective.nontrivial, fun y _ g => arc_smul_eq g y⟩
  let i : K ⟶ F := ⟨fun y => ModuleCat.ofHom (LinearMap.ker (g.hom y).hom).subtype⟩
  let z : K ⟶ F := ⟨fun y => 0⟩
  have h : i = z := (cancel_mono g).1 (by
    refine ObjectProperty.hom_ext _ (funext fun y => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact x.2.trans (map_zero (g.hom y).hom).symm)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  exact congrArg (fun j : K ⟶ F => (j.hom y).hom ⟨x, hx⟩) h

/-- Monomorphisms of families of stalks split. -/
theorem isSplitMono_family {F G : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory}
    (g : F ⟶ G) [Mono g] : IsSplitMono g := by
  have h := fun y => (g.hom y).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_of_mono g y))
  choose r hr using h
  exact IsSplitMono.mk' ⟨⟨fun y => ModuleCat.ofHom (r y)⟩,
    ObjectProperty.hom_ext _ (funext fun y => ModuleCat.hom_ext (hr y))⟩

/-- Every monomorphism splits. -/
theorem isSplitMono_of_mono {A B : TorusSatakeCat k M} (f : A ⟶ B) [Mono f] : IsSplitMono f :=
  ((familyEquivalence k M).inverse.isSplitMono_iff f).1 (isSplitMono_family _)

/-- A vector of a stalk gives a map from the line at that point. -/
def ofVector {F : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)}
    {y : TorusGrassmannianPoints k M} (x : F y) :
    (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k)) ⟶ F := fun z =>
  if h : z = y then
    (GradedObject.singleObjApplyIsoOfEq y _ z h).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (F y) x) ≫ eqToHom (by rw [h])
  else (GradedObject.isInitialSingleObjApply y _ z h).to _

theorem mono_ofVector {F : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)}
    {y : TorusGrassmannianPoints k M} {x : F y} (hx : x ≠ 0) : Mono (ofVector x) := by
  have h : ∀ z, Mono (ofVector x z) := fun z => by
    unfold ofVector
    split_ifs with h
    · have : Mono (ModuleCat.ofHom (LinearMap.toSpanSingleton k (F y) x)) :=
        (ModuleCat.mono_iff_injective _).2 (smul_left_injective k hx)
      infer_instance
    · exact (GradedObject.isInitialSingleObjApply y _ z h).isZero.mono _
  exact ⟨fun g g' e => funext fun z => (cancel_mono (ofVector x z)).1 (congrFun e z)⟩

/-- Every object that is not zero contains a delta module. -/
theorem exists_mono_delta {A : TorusSatakeCat k M} (hA : ¬ IsZero A) :
    ∃ (y : TorusGrassmannianPoints k M) (f : TorusSatakeCat.delta y ⟶ A), Mono f := by
  by_contra! h
  have h0 : ∀ y, IsZero ((stalks k M).obj A y) := fun y => by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ (not_nontrivial_iff_subsingleton.1 fun hy => ?_)
    obtain ⟨x, hx⟩ := exists_ne (α := (stalks k M).obj A y) 0
    have := mono_ofVector hx
    refine h y ((stalksFullyFaithful (k := k) (M := M)).preimage
      ((TorusSatakeCat.stalksDeltaIso y).hom ≫ ofVector x)) ((stalks k M).mono_of_mono_map ?_)
    rw [Functor.FullyFaithful.map_preimage]
    infer_instance
  have := (stalksFullyFaithful (k := k) (M := M)).full
  refine hA (.of_full_of_faithful_of_isZero (stalks k M) A ⟨fun B => ?_, fun B => ?_⟩)
  · exact ⟨⟨⟨fun y => (h0 y).to_ _⟩, fun g => funext fun y => (h0 y).eq_of_src _ _⟩⟩
  · exact ⟨⟨⟨fun y => (h0 y).from_ _⟩, fun g => funext fun y => (h0 y).eq_of_tgt _ _⟩⟩

variable (k M) in
/-- **The category is semisimple**, and its simple objects are invertible for convolution: every
monomorphism splits, and every object that is not zero contains an invertible one. -/
theorem isSplitMono_and_exists_invertible :
    letI := convolutionMonoidal k M
    (∀ (A B : TorusSatakeCat k M) (f : A ⟶ B), Mono f → IsSplitMono f) ∧
      ∀ A : TorusSatakeCat k M, ¬ IsZero A → ∃ (L L' : TorusSatakeCat k M) (f : L ⟶ A),
        Mono f ∧ Nonempty (L ⊗ L' ≅ 𝟙_ (TorusSatakeCat k M)) := by
  refine ⟨fun A B f _ => isSplitMono_of_mono f, fun A hA => ?_⟩
  obtain ⟨y, f, hf⟩ := exists_mono_delta hA
  obtain ⟨e⟩ := nonempty_tensorObj_delta_iso y (-y)
  exact ⟨_, TorusSatakeCat.delta (-y), f, hf, ⟨e ≪≫ eqToIso (by rw [add_neg_cancel]; rfl)⟩⟩

variable (k M) in
/-- **Convolution is commutative**: its monoidal category is symmetric. -/
theorem nonempty_symmetricCategory :
    letI := convolutionMonoidal k M
    Nonempty (SymmetricCategory (TorusSatakeCat k M)) :=
  ⟨plainConvolutionSymmetric k M⟩

variable (k M) in
/-- De Rham cohomology is a monoidal functor for convolution. -/
theorem nonempty_deRham_monoidal [Module.Free ℤ M] [Module.Finite ℤ M] :
    letI := convolutionMonoidal k M
    Nonempty (TorusSatakeCat.deRhamCohomology (k := k) (M := M)).Monoidal := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  let := toDualTorusRepConvolutionBraided k M
  exact ⟨.transport (deRhamForgetIso k M).symm⟩

variable (k M) in
/-- **The Satake equivalence for a torus.**  For a lattice convolution is symmetric, and its
symmetric monoidal category is that of the finite-dimensional representations of the dual torus.
The delta module at `t^λ` goes to the character `λ`, and de Rham cohomology is the underlying
space. -/
theorem exists_dualTorus_equivalence [Module.Free ℤ M] [Module.Finite ℤ M] :
    letI := convolutionMonoidal k M
    ∃ (_ : SymmetricCategory (TorusSatakeCat k M))
      (F : TorusSatakeCat k M ⥤ FDComod k (AddMonoidAlgebra k (M →+ ℤ))) (_ : F.Braided),
      F.IsEquivalence ∧
        (∀ l : M →+ ℤ, Nonempty (F.obj (TorusSatakeCat.delta (cocharacterPoint k l)) ≅
          FDComod.character k l)) ∧
        Nonempty (TorusSatakeCat.deRhamCohomology ≅ F ⋙ FDComod.forgetModule) :=
  ⟨plainConvolutionSymmetric k M, toDualTorusRep k M, toDualTorusRepConvolutionBraided k M,
    inferInstance, fun l => ⟨toDualTorusRepDeltaIso l⟩, ⟨deRhamForgetIso k M⟩⟩

end LanglandsSatake.ConvolutionTests

end
