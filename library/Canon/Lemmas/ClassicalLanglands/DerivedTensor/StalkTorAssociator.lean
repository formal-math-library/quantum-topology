import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedAssociator
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorConstants

/-!
# Associativity from Tor on stalks

If at every point the stalk of `T'` has no higher Tor with the stalk of `T`, then `T` is acyclic
on the terms of `T' ⊗^L M` for every module `M`, so the associativity map of derived tensor
products is invertible on bounded objects.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_augmentation_sheafTensor_induced`.
* `ClassicalLanglands.RelativeBimodule.isIso_derivedAssociator_app_of_isTorAcyclicAt`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ u

namespace HomologicalComplex₂

variable {C : Type*} [Category C] [Preadditive C]

/-- A total degree of a bicomplex with one non-zero column. -/
def totalXIsoOfColumn (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (n p j₀ : ℤ) (hp : n + j₀ = p)
    (hz : ∀ i, i ≠ n → ∀ j, IsZero ((K.X i).X j)) :
    (K.X n).X j₀ ≅ (K.total (ComplexShape.up ℤ)).X p where
  hom := K.ιTotal (ComplexShape.up ℤ) n j₀ p hp
  inv := K.totalDesc fun i j hij =>
    if hi : i = n then
      eqToHom (by
        obtain rfl : j = j₀ := by change i + j = p at hij; omega
        subst hi; rfl)
    else 0
  hom_inv_id := by rw [ι_totalDesc, dif_pos rfl, eqToHom_refl]
  inv_hom_id := total.hom_ext _ fun i j hij => by
    by_cases hi : i = n
    · obtain rfl : j = j₀ := by change i + j = p at hij; omega
      subst hi
      rw [ι_totalDesc_assoc, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact (hz i hi j).eq_of_src _ _

/-- A total degree of a complex-valued functor applied to a single object in degree `n`. -/
theorem nonempty_totalSingleXIso {A : Type*} [Category A] [HasZeroMorphisms A] [HasZeroObject A]
    [∀ K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      K.HasTotal (ComplexShape.up ℤ)]
    (G : A ⥤ CochainComplex C ℤ) [G.PreservesZeroMorphisms]
    (T : CochainComplex A ℤ ⥤ CochainComplex C ℤ)
    (hT : T = G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      totalFunctor C _ _ (ComplexShape.up ℤ)) (n : ℤ) (M : A) (p : ℤ) :
    Nonempty ((G.obj M).X (p - n) ≅
      (T.obj ((HomologicalComplex.single A _ n).obj M)).X p) := by
  subst hT
  exact ⟨((HomologicalComplex.eval _ _ (p - n)).mapIso
      (G.mapIso (HomologicalComplex.singleObjXSelf _ n M))).symm ≪≫
    totalXIsoOfColumn ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj M))
      n p (p - n) (by omega) fun i hi j => (HomologicalComplex.eval _ _ j).map_isZero
        (G.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi))⟩

end HomologicalComplex₂

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (stalkObj moduleStalk)

variable {X Y Z : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (α : constRing Y k ⟶ R.obj) (β : constRing Z k ⟶ Q.obj)
  (T : RelativeBimodule f S.obj R.obj) (T' : RelativeBimodule g R.obj Q.obj)

section

variable (hT : ∀ x, T.IsTorAcyclicAt x (stalkObj T'.carrier (f x)))

include hT in
/-- `T` is acyclic on `T' ⊗` of an induced presheaf. -/
theorem quasiIso_augmentation_sheafTensor_induced (N : PresheafOfModules.{u} Q.obj) :
    QuasiIso ((tensorResolutionAugmentation α T).app
      (T'.sheafTensor.obj ((induced β).obj N))) :=
  (quasiIso_tensorResolutionAugmentation_iff α T _).2 fun x => by
    obtain ⟨ι, ⟨e⟩⟩ := exists_sheafTensorInducedStalkIso β T' N (f x)
    exact IsTorAcyclicAt.of_iso e.symm ((hT x).finsupp ι)

/-- The class of modules on which `T` is acyclic is closed under isomorphisms. -/
theorem quasiIso_augmentation_of_iso {M M' : SheafOfModules.{u} R} (e : M ≅ M')
    (h : QuasiIso ((tensorResolutionAugmentation α T).app M)) :
    QuasiIso ((tensorResolutionAugmentation α T).app M') :=
  (quasiIso_tensorResolutionAugmentation_iff α T M').2 fun x =>
    IsTorAcyclicAt.of_iso ((moduleStalk R.obj (f x)).mapIso ((SheafOfModules.forget R).mapIso e))
      ((quasiIso_tensorResolutionAugmentation_iff α T M).1 h x)

/-- `T` is acyclic on zero. -/
theorem quasiIso_augmentation_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) :
    QuasiIso ((tensorResolutionAugmentation α T).app M) :=
  (quasiIso_tensorResolutionAugmentation_iff α T M).2 fun x => by
    have h := (moduleStalk R.obj (f x)).map_isZero ((SheafOfModules.forget R).map_isZero hM)
    have : Projective ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M)) :=
      ⟨fun a e _ => ⟨0, h.eq_of_src _ _⟩⟩
    exact IsTorAcyclicAt.of_projective T _

include hT in
/-- `T` is acyclic on each term of `T'` applied to a resolution by induced modules. -/
theorem quasiIso_augmentation_tensorResolution_X (M : SheafOfModules.{u} Q) (q : ℤ) :
    QuasiIso ((tensorResolutionAugmentation α T).app (((tensorResolution β T').obj M).X q)) := by
  rcases le_or_gt q 0 with hq | hq
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = -(n : ℤ) := ⟨(-q).toNat, by omega⟩
    have key : ∃ N, Nonempty
        (((inducedResolution β).chainComplex ((SheafOfModules.forget Q).obj M)).X n ≅
          (induced β).obj N) := by
      match n with
      | 0 => exact ⟨_, ⟨(inducedResolution β).chainComplexXZeroIso _⟩⟩
      | 1 => exact ⟨_, ⟨(inducedResolution β).chainComplexXOneIso _⟩⟩
      | n + 2 => exact ⟨_, ⟨(inducedResolution β).chainComplexXIso _ n⟩⟩
    obtain ⟨N, ⟨e⟩⟩ := key
    exact quasiIso_augmentation_of_iso α T
      ((DerivedTensor.extendEvalIso (inducedResolution β).chainComplexFunctor T'.sheafTensor n).app
          ((SheafOfModules.forget Q).obj M) ≪≫ T'.sheafTensor.mapIso e).symm
      (quasiIso_augmentation_sheafTensor_induced α β T T' hT N)
  · exact quasiIso_augmentation_of_isZero α T (DerivedTensor.isZero_extendedResolution β T' q hq _)

end

/-- A term of `T' ⊗^L M`, for `M` in degree `n`, is a term of the resolution of `M`. -/
theorem nonempty_tensorComplexSingleXIso (n : ℤ) (M : SheafOfModules.{u} Q) (p : ℤ) :
    Nonempty (((tensorResolution β T').obj M).X (p - n) ≅
      ((tensorComplex β T').obj ((HomologicalComplex.single _ _ n).obj M)).X p) :=
  nonempty_totalSingleXIso (tensorResolution β T') (tensorComplex β T') rfl n M p

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} Q)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]

/-- **Associativity of derived tensor products from Tor on stalks.** If the stalk of `T'` at each
`f x` has no higher Tor with the stalk of `T` at `x`, the associativity map is invertible at
bounded objects with homology in any class of modules. -/
theorem isIso_derivedAssociator_app_of_isTorAcyclicAt
    (hT : ∀ x, T.IsTorAcyclicAt x (stalkObj T'.carrier (f x)))
    (P : ObjectProperty (SheafOfModules.{u} Q)) [P.IsClosedUnderIsomorphisms]
    (K : DerivedCategory (SheafOfModules.{u} Q))
    (hK : DerivedCategory.boundedHomologyIn P K) :
    IsIso ((derivedAssociator α β T T').app K) :=
  isIso_derivedAssociator_app_of_boundedHomologyIn α β T T' P
    (fun n M _ p => quasiIso_augmentation_of_iso α T
      (nonempty_tensorComplexSingleXIso β T' n M p).some
      (quasiIso_augmentation_tensorResolution_X α β T T' hT M (p - n))) K hK

end ClassicalLanglands.RelativeBimodule
