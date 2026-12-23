import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeExchange
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The derived tensor product with a bimodule that is locally free from the right

Near every point such a bimodule turns a presheaf of modules into a sum of copies of it, so the
tensor product followed by sheafification is exact and the augmentation `T ⊗^L K ⟶ T ⊗ K` is a
quasi-isomorphism for every complex bounded above. With the projection formula of
`SixOperations.FreeExchange` this computes `T ⊗^L f_* K` termwise.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsLocallyFree.preservesHomology_sheafTensor`
* `ClassicalLanglands.RelativeBimodule.IsLocallyFree.quasiIso_tensorComplexAugmentation`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

/-- A functor that preserves homology turns the augmentation of a resolution into a
quasi-isomorphism; stated for any map equal to the whiskered augmentation. -/
private theorem quasiIso_app_of_preservesHomology {C A D : Type*} [Category C] [Category A]
    [Category D] [Abelian A] [Abelian D] (K : C ⥤ A) (Λ : Abelian.LeftResolution (𝟭 A)) (H : A ⥤ D)
    [H.Additive] [H.PreservesHomology] {P Q : C ⥤ CochainComplex D ℤ}
    (hP : P = K ⋙ Λ.extendedResolution H)
    (hQ : Q = (K ⋙ H) ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) (ν : P ⟶ Q)
    (hν : HEq ν (Functor.whiskerLeft K (Λ.mapAugmentation H))) (X : C) : QuasiIso (ν.app X) := by
  subst hP hQ
  obtain rfl := eq_of_heq hν
  have := Λ.quasiIso_extendAugmentation_app (K.obj X)
  dsimp [Abelian.LeftResolution.mapAugmentation]
  infer_instance

/-- A natural map to the values of an exact functor is a quasi-isomorphism at the target of a
quasi-isomorphism if it is one at the source. -/
private theorem quasiIso_app_of_quasiIso_map {A D : Type*} [Category A] [Category D]
    [Preadditive A] [Preadditive D] [CategoryWithHomology A] [CategoryWithHomology D]
    {F : CochainComplex A ℤ ⥤ CochainComplex D ℤ} (H : A ⥤ D) [H.Additive] [H.PreservesHomology]
    (τ : F ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ)) {K L : CochainComplex A ℤ} (i : K ⟶ L)
    [QuasiIso i] (hF : QuasiIso (F.map i)) (hK : QuasiIso (τ.app K)) : QuasiIso (τ.app L) := by
  have : QuasiIso (F.map i ≫ τ.app L) := by
    rw [τ.naturality]
    infer_instance
  exact quasiIso_of_comp_left (F.map i) (τ.app L)

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}}

section Presheaf

variable {S R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- Every point has an open below which the bimodule is free from the right. -/
def IsLocallyFree (T : RelativeBimodule (𝟙 Y) S R) : Prop :=
  ∀ y : Y, ∃ (W : Opens Y) (ι : Type u) (e : ι → T.carrier.obj (op W)), y ∈ W ∧ T.IsFreeBelow e

variable {T : RelativeBimodule (𝟙 Y) S R}

/-- A morphism, as an additive map on the sections over an open. -/
def appHom {M N : PresheafOfModules.{u} R} (a : M ⟶ N) (U : Opens Y) :
    M.obj (op U) →+ N.obj (op U) :=
  (a.app (op U)).hom.toAddMonoidHom

lemma tensorMapApp_scatter {W : Opens Y} {ι : Type u} (e : ι → T.carrier.obj (op W))
    {M N : PresheafOfModules.{u} R} (a : M ⟶ N) {U : Opens Y} (i : U ⟶ W)
    (c : ι →₀ M.obj (op U)) :
    T.tensorMapApp a U (T.scatter e M i c) =
      T.scatter e N i (Finsupp.mapRange.addMonoidHom (appHom a U) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single b m =>
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, scatter_single,
      scatter_single, tensorMapApp_tmul]
    rfl

/-- The tensor product with a bimodule free from the right below `W` is exact on the sections over
opens inside `W`. -/
theorem IsFreeBelow.exact_tensorMapApp {W : Opens Y} {ι : Type u}
    {e : ι → T.carrier.obj (op W)} (he : T.IsFreeBelow e)
    {M N P : PresheafOfModules.{u} R} {a : M ⟶ N} {b : N ⟶ P} {U : Opens Y} (i : U ⟶ W)
    (h : Function.Exact (a.app (op U)) (b.app (op U))) :
    Function.Exact (T.tensorMapApp a U) (T.tensorMapApp b U) := by
  classical
  intro y
  obtain ⟨c, rfl⟩ := (he.bijective_scatter N i).2 y
  constructor
  · intro hy
    rw [tensorMapApp_scatter] at hy
    have hc := (he.bijective_scatter P i).1 (hy.trans (map_zero _).symm)
    choose m hm using fun x => (h (c x)).1 (DFunLike.congr_fun hc x)
    refine ⟨T.scatter e M i (Finsupp.onFinset c.support
      (fun x => if c x = 0 then 0 else m x) fun x hx => Finsupp.mem_support_iff.2 fun h0 => hx
        (if_pos h0)), ?_⟩
    rw [tensorMapApp_scatter]
    refine congrArg _ (Finsupp.ext fun x => ?_)
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.onFinset_apply]
    split_ifs with h0
    · exact (map_zero (appHom a U)).trans h0.symm
    · exact hm x
  · rintro ⟨z, hz⟩
    obtain ⟨d, rfl⟩ := (he.bijective_scatter M i).2 z
    rw [tensorMapApp_scatter] at hz
    rw [← hz, tensorMapApp_scatter]
    refine (congrArg _ (Finsupp.ext fun x => ?_)).trans (map_zero _)
    exact (h (appHom a U (d x))).2 ⟨d x, rfl⟩

end Presheaf

variable {S R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {T : RelativeBimodule (𝟙 Y) S.obj R.obj}

/-- The sheafified tensor product with a bimodule locally free from the right is exact. -/
theorem IsLocallyFree.preservesHomology_sheafTensor (hT : T.IsLocallyFree) :
    T.sheafTensor.PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun C hC => ?_
  have := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).left_adjoint_additive
  rw [ShortComplex.exact_iff_isZero_homology]
  refine IsZero.of_iso ?_ ((C.map T.tensor).mapHomologyIso
    (PresheafOfModules.sheafification (𝟙 S.obj)))
  refine (DerivedTensor.isZero_sheafification_iff _).2 fun U z y hy => ?_
  obtain ⟨W, ι, e, hyW, he⟩ := hT y
  refine ⟨U ⊓ W, inf_le_left, ⟨hy, hyW⟩, ?_⟩
  have hz : IsZero ((PresheafOfModules.evaluation S.obj (op (U ⊓ W))).obj
      (C.map T.tensor).homology) :=
    (((C.map T.tensor).map (PresheafOfModules.evaluation S.obj _)).exact_iff_isZero_homology.1
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (he.exact_tensorMapApp (Opens.infLERight U W)
          ((DerivedTensor.exact_iff_forall_function_exact C).1 hC _)))).of_iso
      (ShortComplex.mapHomologyIso _ _).symm
  have hs := ModuleCat.subsingleton_of_isZero hz
  exact hs.elim _ _

/-- On sheaves too, the tensor product with a bimodule locally free from the right is exact. -/
theorem IsLocallyFree.preservesHomology_sheafTensorOnSheaves (hT : T.IsLocallyFree) :
    T.sheafTensorOnSheaves.PreservesHomology := by
  have := hT.preservesHomology_sheafTensor
  have : PreservesFiniteLimits (SheafOfModules.forget.{u} R) := inferInstance
  have := Functor.preservesFiniteLimits_of_preservesHomology T.sheafTensor
  have : (SheafOfModules.forget R ⋙ T.sheafTensor).IsLeftAdjoint :=
    ⟨_, ⟨T.sheafTensorAdjunction⟩⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

variable {k : Type u} [CommRing k] (α : constRing Y k ⟶ R.obj)

/-- The augmentation `T ⊗^L K ⟶ T ⊗ K` is a quasi-isomorphism for a bimodule locally free from
the right and a complex bounded above. -/
theorem IsLocallyFree.quasiIso_tensorComplexAugmentation (hT : T.IsLocallyFree)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (N : ℤ) (hK : ∀ p, N < p → IsZero (K.X p)) :
    QuasiIso ((tensorComplexAugmentation α T).app K) := by
  have := SheafOfModules.isGrothendieckAbelian S
  have := hT.preservesHomology_sheafTensor
  have h : ∀ p, QuasiIso ((tensorResolutionAugmentation α T).app (K.X p)) := fun p =>
    quasiIso_app_of_preservesHomology (SheafOfModules.forget R) (inducedResolution α) T.sheafTensor
      (P := tensorResolution α T) rfl
      (Q := T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) rfl
      (tensorResolutionAugmentation α T) HEq.rfl (K.X p)
  exact quasiIso_tensorComplexAugmentation_app α T K hK h

variable {F : Type u} [Field F] (β : constRing Y F ⟶ R.obj)

/-- Over a field, the augmentation `T ⊗^L K ⟶ T ⊗ K` is a quasi-isomorphism for a bimodule
locally free from the right and a complex with cohomology bounded above. -/
theorem IsLocallyFree.quasiIso_tensorComplexAugmentation_of_isLE (hT : T.IsLocallyFree)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (N : ℤ) [K.IsLE N] :
    QuasiIso ((tensorComplexAugmentation β T).app K) := by
  have := hT.preservesHomology_sheafTensorOnSheaves
  exact quasiIso_app_of_quasiIso_map T.sheafTensorOnSheaves (tensorComplexAugmentation β T)
    (K.ιTruncLE N) (DerivedTensor.quasiIso_tensorComplex_map β T _)
    (hT.quasiIso_tensorComplexAugmentation β _ N fun p hp =>
      CochainComplex.isZero_of_isStrictlyLE _ N p hp)

end ClassicalLanglands.RelativeBimodule
