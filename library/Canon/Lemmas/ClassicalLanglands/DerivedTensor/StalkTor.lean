import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# The derived tensor product on stalks is Tor

Over a field the stalks of the induced resolution are projective resolutions, so the stalk at `x`
of the cohomology in degree `-(n + 1)` of `T` applied to the induced resolution of `M` is the
left derived functor of `T_x ⊗_{R_{f x}} -` on the stalk of `M` at `f x`. Hence the augmentation
is a quasi-isomorphism exactly when these Tor groups vanish at all points.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorResolutionStalkHomologyIso`.
* `ClassicalLanglands.RelativeBimodule.exactAt_tensorResolution_iff`.
* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorResolutionAugmentation_iff`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] [HasZeroObject C]
  (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ)

/-- Away from degree zero, the short complexes of a chain complex extended to degrees `≤ 0` and
mapped by an additive functor are those of the mapped chain complex. -/
def mapExtendShortComplexIso (n : ℕ) :
    ((F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingDownNat)).sc'
        (-((n + 2 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) ≅
      ((F.mapHomologicalComplex _).obj K).sc' (n + 2) (n + 1) n :=
  ShortComplex.isoMk (F.mapIso (K.extendXIso ComplexShape.embeddingDownNat (i := n + 2) rfl))
    (F.mapIso (K.extendXIso ComplexShape.embeddingDownNat (i := n + 1) rfl))
    (F.mapIso (K.extendXIso ComplexShape.embeddingDownNat (i := n) rfl))
    (by
      change F.map _ ≫ F.map _ = F.map ((K.extend _).d _ _) ≫ F.map _
      rw [← F.map_comp, ← F.map_comp, K.extend_d_eq ComplexShape.embeddingDownNat
        (i' := -((n + 2 : ℕ) : ℤ)) (j' := -((n + 1 : ℕ) : ℤ)) (i := n + 2) (j := n + 1) rfl rfl]
      simp)
    (by
      change F.map _ ≫ F.map _ = F.map ((K.extend _).d _ _) ≫ F.map _
      rw [← F.map_comp, ← F.map_comp, K.extend_d_eq ComplexShape.embeddingDownNat
        (i' := -((n + 1 : ℕ) : ℤ)) (j' := -(n : ℤ)) (i := n + 1) (j := n) rfl rfl]
      simp)

end CategoryTheory.Functor

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk moduleStalk stalkResolution)

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- The higher Tor of the stalk of `T` at `x` with the module vanishes. -/
def IsTorAcyclicAt (x : X) (N : ModuleCat.{u} (ringStalk R.obj (f x))) : Prop :=
  ∀ n : ℕ, IsZero (((T.stalkTensor x).leftDerived (n + 1)).obj N)

/-- The short complex of the tensored induced resolution in a negative degree. -/
abbrev resolutionShortComplex (M : SheafOfModules.{u} R) (n : ℕ) :
    ShortComplex (PresheafOfModules.{u} R.obj) :=
  ((inducedResolution α).chainComplex ((SheafOfModules.forget R).obj M)).sc' (n + 2) (n + 1) n

/-- In a negative degree the tensored resolution has the homology of that short complex. -/
def tensorResolutionHomologyIso (M : SheafOfModules.{u} R) (n : ℕ) :
    ((tensorResolution α T).obj M).homology (-((n + 1 : ℕ) : ℤ)) ≅
      ((resolutionShortComplex α M n).map T.sheafTensor).homology :=
  ((tensorResolution α T).obj M).homologyIsoSc' (-((n + 2 : ℕ) : ℤ)) _ (-(n : ℤ))
      (by simp; omega) (by simp) ≪≫
    ShortComplex.homologyMapIso (T.sheafTensor.mapExtendShortComplexIso
      ((inducedResolution α).chainComplex ((SheafOfModules.forget R).obj M)) n)

/-- On stalks the homology of that short complex is Tor. -/
def shortComplexStalkHomologyIso (M : SheafOfModules.{u} R) (x : X) (n : ℕ) :
    ((resolutionShortComplex α M n).map
        (moduleStalk R.obj (f x) ⋙ T.stalkTensor x)).homology ≅
      ((T.stalkTensor x).leftDerived (n + 1)).obj
        ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M)) :=
  let P := stalkResolution α ((SheafOfModules.forget R).obj M) (f x)
  let C := ((T.stalkTensor x).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  (C.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).symm ≪≫
    (P.isoLeftDerivedObj (T.stalkTensor x) (n + 1)).symm

/-- **Tor.** The stalk of the cohomology of `T` applied to the induced resolution of `M`, in
degree `-(n + 1)`, is the `n + 1`-st Tor of the stalk of `T` with the stalk of `M`. -/
def tensorResolutionStalkHomologyIso (M : SheafOfModules.{u} R) (x : X) (n : ℕ) :
    (SheafOfModules.stalkAb S x).obj
        (((tensorResolution α T).obj M).homology (-((n + 1 : ℕ) : ℤ))) ≅
      ((T.stalkTensor x).leftDerived (n + 1)).obj
        ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M)) :=
  (SheafOfModules.stalkAb S x).mapIso (tensorResolutionHomologyIso α T M n) ≪≫
    (((resolutionShortComplex α M n).map T.sheafTensor).mapHomologyIso
      (SheafOfModules.stalkAb S x)).symm ≪≫
    ShortComplex.homologyMapIso ((resolutionShortComplex α M n).mapNatIso
      (T.sheafTensorStalkIso x)) ≪≫
    shortComplexStalkHomologyIso α T M x n

/-- The complex is exact in a negative degree exactly when that Tor vanishes at all points. -/
theorem exactAt_tensorResolution_iff (M : SheafOfModules.{u} R) (n : ℕ) :
    ((tensorResolution α T).obj M).ExactAt (-((n + 1 : ℕ) : ℤ)) ↔
      ∀ x, IsZero (((T.stalkTensor x).leftDerived (n + 1)).obj
        ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M))) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine ⟨fun h x => ((SheafOfModules.stalkAb S x).map_isZero h).of_iso
    (tensorResolutionStalkHomologyIso α T M x n).symm, fun h => ?_⟩
  exact SheafOfModules.isZero_of_stalkAb _ fun x =>
    (h x).of_iso (tensorResolutionStalkHomologyIso α T M x n)

instance : T.tensor.IsLeftAdjoint := T.tensorAdjunction.isLeftAdjoint

instance : T.sheafTensor.IsLeftAdjoint := by
  have := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).isLeftAdjoint
  unfold sheafTensor
  infer_instance

/-- In degree zero a left adjoint keeps the augmentation of a resolution a quasi-isomorphism. -/
private theorem quasiIsoAt_zero_whiskerLeft_mapAugmentation_app {C A D : Type*} [Category C]
    [Category A] [Category D] [Abelian A] [Preadditive D] [HasZeroObject D] [CategoryWithHomology D]
    (K : C ⥤ A) (Λ : Abelian.LeftResolution (𝟭 A)) (H : A ⥤ D) [H.Additive] [H.IsLeftAdjoint]
    (X : C) : QuasiIsoAt ((Functor.whiskerLeft K (Λ.mapAugmentation H)).app X) 0 := by
  let s := HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) 0
  have hpres : ∀ J : CochainComplex A ℤ, (∀ q : ℤ, 0 < q → IsZero (J.X q)) →
      H.PreservesRightHomologyOf (s.obj J) := fun J hJ => ⟨fun h => ⟨inferInstance,
    preservesKernel_zero' _ _ ((hJ _ (by simp)).eq_of_tgt h.g' 0)⟩⟩
  let φ : (Λ.chainComplexFunctor.obj (K.obj X)).extend ComplexShape.embeddingDownNat ⟶
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj (K.obj X) :=
    Λ.extendAugmentation.app (K.obj X)
  have := hpres ((Λ.chainComplexFunctor.obj (K.obj X)).extend ComplexShape.embeddingDownNat)
    fun q hq => HomologicalComplex.isZero_extend_X _ _ q fun n (hn : -(n : ℤ) = q) => by omega
  have := hpres ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj (K.obj X))
    fun q hq => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  have : ShortComplex.QuasiIso (s.map φ) :=
    (quasiIsoAt_iff φ 0).1 ((Λ.quasiIso_extendAugmentation_app (K.obj X)).quasiIsoAt 0)
  have h0 : QuasiIsoAt ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) 0 :=
    (quasiIsoAt_iff _ 0).2 (ShortComplex.quasiIso_map_of_preservesRightHomology H (s.map φ))
  change QuasiIsoAt ((H.mapHomologicalComplex _).map φ ≫
    (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app (K.obj X)) 0
  infer_instance

/-- In degree zero the augmentation is always a quasi-isomorphism: the tensor product is right
exact. -/
theorem quasiIsoAt_zero_tensorResolutionAugmentation (M : SheafOfModules.{u} R) :
    QuasiIsoAt ((tensorResolutionAugmentation α T).app M) 0 :=
  quasiIsoAt_zero_whiskerLeft_mapAugmentation_app (SheafOfModules.forget R) (inducedResolution α)
    T.sheafTensor M

/-- The augmentation is a quasi-isomorphism exactly when the higher Tor vanishes at all points. -/
theorem quasiIso_tensorResolutionAugmentation_iff (M : SheafOfModules.{u} R) :
    QuasiIso ((tensorResolutionAugmentation α T).app M) ↔
      ∀ x, T.IsTorAcyclicAt x ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M)) := by
  have hs : ∀ i : ℤ, i ≠ 0 →
      ((T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M).ExactAt i :=
    fun i hi => HomologicalComplex.exactAt_single_obj _ 0 _ i hi
  refine ⟨fun h x n => (exactAt_tensorResolution_iff α T M n).1
    ((quasiIsoAt_iff_exactAt' _ _ (hs _ (by omega))).1 (h.quasiIsoAt _)) x, fun h => ⟨fun i => ?_⟩⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -((n + 1 : ℕ) : ℤ) := ⟨(-i).toNat - 1, by omega⟩
    exact (quasiIsoAt_iff_exactAt' _ _ (hs _ hi.ne)).2
      ((exactAt_tensorResolution_iff α T M n).2 fun x => h x n)
  · exact quasiIsoAt_zero_tensorResolutionAugmentation α T M
  · refine (quasiIsoAt_iff_exactAt' _ _ (hs _ hi.ne')).2 (HomologicalComplex.ExactAt.of_isZero ?_)
    exact T.sheafTensor.map_isZero (HomologicalComplex.isZero_extend_X _ _ i
      fun n (hn : -(n : ℤ) = i) => by omega)

end ClassicalLanglands.RelativeBimodule
