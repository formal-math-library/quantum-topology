import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Comparison maps along composites

Maps out of the inverse image of a tensor product are compared on products of sections pulled back.
The comparison maps of inverse images of tensor products, of the structure sheaf and of free
modules along a composite are those along the factors in turn.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory
open ClassicalLanglands.CurveBridge (HasFrames)

namespace AlgebraicGeometry.Scheme.Modules

section Tensor

variable {X Y : Scheme.{u}}

/-- The pulled back functional takes pulled back values. -/
theorem dualPullback_pullbackSec_apply (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (m : Γ(M, U))
    (φ : Γ(dual M, U)) :
    (show functionals ((pullback g).obj M) (g ⁻¹ᵁ U) from
        (dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g (dual M) U φ)).1 ⟨g ⁻¹ᵁ U, le_rfl⟩
          (pullbackSec g M U m) =
      g.app U ((show functionals M U from φ).1 ⟨U, le_rfl⟩ m) := by
  let φ' : functionals M U := φ
  have h : (show functionals ((pullback g).obj M) (g ⁻¹ᵁ U) from
      (dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g (dual M) U φ)) = pullbackFunctional g φ' :=
    homEquiv_symm_pullbackSec g _ φ
  refine (congrArg (fun ψ : functionals ((pullback g).obj M) (g ⁻¹ᵁ U) =>
    ψ.1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (pullbackSec g M U m)) h).trans ?_
  refine (congrArg (resRing (le_inf le_rfl le_rfl : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U))
    (homEquiv_symm_pullbackSec g (extendFunctional g φ') m)).trans ?_
  change resRing _ (g.appLE (U ⊓ U) (g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U) _
    (φ'.1 ⟨U ⊓ U, inf_le_right⟩ (sectionRes M inf_le_left m))) = _
  rw [← φ'.2 U (U ⊓ U) le_rfl inf_le_left m, appLE_resRing, resRing_resRing]
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op (g ⁻¹ᵁ U))) _

/-- Maps out of the pullback of a tensor product agree if they agree on pulled back products. -/
theorem pullback_tensor_hom_ext {g : X ⟶ Y} {M N : Y.Modules} {T : X.Modules}
    {φ ψ : (pullback g).obj (Scheme.Modules.tensorObj M N) ⟶ T}
    (h : ∀ (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul m n)) =
        ψ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul m n))) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
    (tensorObj_hom_ext fun U m n => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U m n

/-- Maps out of the pullback of a triple tensor product of modules with frames agree if they
agree on pulled back products. -/
theorem pullback_tensor_hom_ext₃ {g : X ⟶ Y} {M N P : Y.Modules} {T : X.Modules}
    (hM : HasFrames M) (hN : HasFrames N) (hP : HasFrames P)
    {φ ψ : (pullback g).obj (Scheme.Modules.tensorObj (Scheme.Modules.tensorObj M N) P) ⟶ T}
    (h : ∀ (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul (tmul m n) p)) =
        ψ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul (tmul m n) p))) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
    (tensorObj_hom_ext₃ hM hN hP fun U m n p => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U m n p

/-- A map out of a pullback after the pullback of a map, on pulled back sections. -/
theorem pullback_map_comp_pullbackSec (g : X ⟶ Y) {M N : Y.Modules} {T : X.Modules} (a : M ⟶ N)
    (b : (pullback g).obj N ⟶ T) {U : Y.Opens} (x : Γ(M, U)) :
    ((pullback g).map a ≫ b).app (g ⁻¹ᵁ U) (pullbackSec g M U x) =
      b.app (g ⁻¹ᵁ U) (pullbackSec g N U (a.app U x)) :=
  congrArg (b.app (g ⁻¹ᵁ U)) (pullback_map_pullbackSec g a x)

/-- The tensor product of two isomorphisms is given by the tensor product of their maps. -/
theorem tensorMapIso_hom {M M' N N' : X.Modules} (e : M ≅ M') (e' : N ≅ N') :
    (tensorMapIso e e').hom = tensorMap e.hom e'.hom :=
  (Modules.tensorMap_comp _ _ _ _).symm.trans
    (congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _))

/-- The dual of a module with frames has frames. -/
theorem _root_.ClassicalLanglands.CurveBridge.HasFrames.dual {M : X.Modules} (hM : HasFrames M) :
    HasFrames (dual M) := fun x => by
  classical
  obtain ⟨U, hx, n, e, he⟩ := hM x
  exact ⟨U, hx, n, _, he.isFrame_dualFrame⟩

end Tensor

variable {X Y Z W : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)

/-- Maps out of two inverse images in turn agree if they agree on sections pulled back twice. -/
theorem pullback_pullback_hom_ext {M : Z.Modules} {N : X.Modules}
    {φ ψ : (pullback g₁).obj ((pullback g₂).obj M) ⟶ N}
    (h : ∀ (U : Z.Opens) (x : Γ(M, U)),
      φ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ _ (pullbackSec g₂ M U x)) =
        ψ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ _ (pullbackSec g₂ M U x))) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g₁).homEquiv _ _).injective
    (pullback_sec_hom_ext fun U x => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U x

/-- Maps out of two inverse images in turn of a tensor product agree if they agree on products
pulled back twice. -/
theorem pullback_pullback_tensor_hom_ext {M N : Z.Modules} {T : X.Modules}
    {φ ψ : (pullback g₁).obj ((pullback g₂).obj (Scheme.Modules.tensorObj M N)) ⟶ T}
    (h : ∀ (U : Z.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ _ (pullbackSec g₂ _ U (tmul m n))) =
        ψ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)) (pullbackSec g₁ _ _ (pullbackSec g₂ _ U (tmul m n)))) :
    φ = ψ := by
  refine ((pullbackPushforwardAdjunction g₁).homEquiv _ _).injective
    (pullback_tensor_hom_ext fun U m n => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U m n

/-- The composite of two pullbacks on a section pulled back twice. -/
theorem pullbackComp_pullbackSec (M : Z.Modules) {U : Z.Opens} (x : Γ(M, U)) :
    ((pullbackComp g₁ g₂).hom.app M).app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U))
        (pullbackSec g₁ _ _ (pullbackSec g₂ M U x)) = pullbackSec (g₁ ≫ g₂) M U x := by
  have h : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) (x : Γ(M, U)),
      pullbackSec g M U x = pullbackSectionHom g M (le_refl (g ⁻¹ᵁ U)) x :=
    fun g M U x => unit_app_eq_pullbackSection g M U x
  rw [h, h, h]
  exact pullbackComp_hom_pullbackSection g₁ g₂ M le_rfl le_rfl x

/-- The identification along an equal composite is that along the composite. -/
theorem pullbackCompCongrIso_rfl (M : Z.Modules) :
    (pullbackCompCongrIso (g₁ := g₁) (g₂ := g₂) rfl M).hom = (pullbackComp g₁ g₂).hom.app M := by
  simp [pullbackCompCongrIso, pullbackCongr]

/-- The comparison map of tensor products is natural. -/
theorem tensorPullback_natural {M M' N N' : Y.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (pullback g₁).map (tensorMap a b) ≫ tensorPullback g₁ M' N' =
      tensorPullback g₁ M N ≫ tensorMap ((pullback g₁).map a) ((pullback g₁).map b) := by
  refine pullback_tensor_hom_ext fun U m n => ?_
  refine (pullback_map_comp_pullbackSec g₁ _ _ _).trans ?_
  rw [ClassicalLanglands.CurveBridge.tensorMap_app_tmul]
  refine (tensorPullback_pullbackSec g₁ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (tensorPullback_pullbackSec g₁ m n)).symm
  refine Eq.trans ?_ (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _).symm
  rw [pullback_map_pullbackSec, pullback_map_pullbackSec]

/-- The comparison of tensor products along a composite. -/
theorem tensorPullback_comp (M N : Z.Modules) :
    (pullback g₁).map (tensorPullback g₂ M N) ≫ tensorPullback g₁ _ _ ≫
        tensorMap (pullbackCompCongrIso e M).hom (pullbackCompCongrIso e N).hom =
      (pullbackCompCongrIso e (Scheme.Modules.tensorObj M N)).hom ≫ tensorPullback g₃ M N := by
  subst e
  rw [pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl]
  refine pullback_pullback_tensor_hom_ext g₁ g₂ fun U m n => ?_
  refine (pullback_map_comp_pullbackSec g₁ (tensorPullback g₂ M N) _ _).trans ?_
  rw [tensorPullback_pullbackSec]
  refine (congrArg ((tensorMap ((pullbackComp g₁ g₂).hom.app M)
    ((pullbackComp g₁ g₂).hom.app N)).app (g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g₁ (pullbackSec g₂ M U m) (pullbackSec g₂ N U n))).trans ?_
  refine (ClassicalLanglands.CurveBridge.tensorMap_app_tmul
    ((pullbackComp g₁ g₂).hom.app M) ((pullbackComp g₁ g₂).hom.app N)
    (pullbackSec g₁ _ _ (pullbackSec g₂ M U m))
    (pullbackSec g₁ _ _ (pullbackSec g₂ N U n))).trans ?_
  rw [pullbackComp_pullbackSec, pullbackComp_pullbackSec]
  exact ((congrArg ((tensorPullback (g₁ ≫ g₂) M N).app (g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ U))
    (pullbackComp_pullbackSec g₁ g₂ (Scheme.Modules.tensorObj M N) (tmul m n))).trans
    (tensorPullback_pullbackSec (g₁ ≫ g₂) m n)).symm

/-- The comparison of structure sheaves along a composite. -/
theorem unitPullback_comp :
    (pullback g₁).map (unitPullback g₂) ≫ unitPullback g₁ =
      (pullbackCompCongrIso e (structureModule Z)).hom ≫ unitPullback g₃ := by
  subst e
  rw [pullbackCompCongrIso_rfl]
  refine pullback_pullback_hom_ext g₁ g₂ fun U r => ?_
  refine (pullback_map_comp_pullbackSec g₁ (unitPullback g₂) _ _).trans ?_
  refine (unitPullback_pullbackSec g₁ _).trans ?_
  refine (congrArg (g₁.app (g₂ ⁻¹ᵁ U)).hom (unitPullback_pullbackSec g₂ r)).trans ?_
  refine Eq.trans ?_ (congrArg ((unitPullback (g₁ ≫ g₂)).app (g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ U))
    (pullbackComp_pullbackSec g₁ g₂ (structureModule Z) r)).symm
  exact (unitPullback_pullbackSec (g₁ ≫ g₂) r).symm

/-- The comparison of free modules along a composite. -/
theorem freePullback_comp (I : Type u) :
    (pullback g₁).map (freePullback g₂ I).hom ≫ (freePullback g₁ I).hom =
      (pullbackCompCongrIso e (freeModule Z I)).hom ≫ (freePullback g₃ I).hom := by
  subst e
  rw [pullbackCompCongrIso_rfl]
  refine ((pullbackPushforwardAdjunction g₁).homEquiv _ _).injective
    (pullback_free_hom_ext g₂ fun i => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  refine congrArg _ ?_
  rw [← Category.assoc, ← Functor.map_comp, map_ιFree_freePullback, Functor.map_comp,
    Category.assoc, map_ιFree_freePullback, ← Category.assoc, unitPullback_comp g₁ g₂ rfl,
    pullbackCompCongrIso_rfl, Category.assoc]
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    ((pullbackComp g₁ g₂).hom.naturality (freeGen (X := Z) i)).symm).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_ιFree_freePullback _ i))).symm

/-- Maps out of three inverse images in turn agree if they agree on sections pulled back three
times. -/
theorem pullback₃_hom_ext (g₄ : Z ⟶ W) {M : W.Modules} {N : X.Modules}
    {φ ψ : (pullback g₁).obj ((pullback g₂).obj ((pullback g₄).obj M)) ⟶ N}
    (h : ∀ (U : W.Opens) (x : Γ(M, U)),
      φ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ (g₄ ⁻¹ᵁ U)))
          (pullbackSec g₁ _ _ (pullbackSec g₂ _ _ (pullbackSec g₄ M U x))) =
        ψ.app (g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ (g₄ ⁻¹ᵁ U)))
          (pullbackSec g₁ _ _ (pullbackSec g₂ _ _ (pullbackSec g₄ M U x)))) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g₁).homEquiv _ _).injective
    (pullback_pullback_hom_ext g₂ g₄ fun U x => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U x

/-- The identification of inverse images along equal maps on a pulled back section. -/
theorem pullbackCongr_pullbackSec {g g' : X ⟶ Y} (h : g = g') (M : Y.Modules) {U : Y.Opens}
    (hle : g ⁻¹ᵁ U ≤ g' ⁻¹ᵁ U) (x : Γ(M, U)) :
    ((pullbackCongr h).hom.app M).app (g ⁻¹ᵁ U) (pullbackSec g M U x) =
      sectionRes ((pullback g').obj M) hle (pullbackSec g' M U x) := by
  subst h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact (ConcreteCategory.congr_hom
    (((pullback g).obj M).presheaf.map_id (op (g ⁻¹ᵁ U))) _).symm

/-- The identifications along composites are associative. -/
theorem pullbackCompCongrIso_assoc (g₄ : Z ⟶ W) {g₁₂ : X ⟶ Z} (e₁₂ : g₁ ≫ g₂ = g₁₂)
    {g₂₄ : Y ⟶ W} (e₂₄ : g₂ ≫ g₄ = g₂₄) {g : X ⟶ W} (h : g₁ ≫ g₂₄ = g) (h' : g₁₂ ≫ g₄ = g)
    (M : W.Modules) :
    (pullback g₁).map (pullbackCompCongrIso e₂₄ M).hom ≫ (pullbackCompCongrIso h M).hom =
      (pullbackCompCongrIso e₁₂ ((pullback g₄).obj M)).hom ≫
        (pullbackCompCongrIso h' M).hom := by
  subst e₁₂ e₂₄ h
  rw [pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl]
  have hh : (pullbackCompCongrIso h' M).hom = (pullbackComp (g₁ ≫ g₂) g₄).hom.app M ≫
      (pullbackCongr h').hom.app M := rfl
  rw [hh]
  refine pullback₃_hom_ext g₁ g₂ g₄ fun U x => ?_
  refine (pullback_map_comp_pullbackSec g₁ ((pullbackComp g₂ g₄).hom.app M) _ _).trans ?_
  rw [pullbackComp_pullbackSec]
  refine (pullbackComp_pullbackSec g₁ (g₂ ≫ g₄) M x).trans ?_
  refine Eq.trans ?_ (congrArg (((pullbackComp (g₁ ≫ g₂) g₄).hom.app M ≫
      (pullbackCongr h').hom.app M).app (g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ g₄ ⁻¹ᵁ U))
    (pullbackComp_pullbackSec g₁ g₂ ((pullback g₄).obj M) (pullbackSec g₄ M U x))).symm
  refine Eq.trans ?_ (congrArg (((pullbackCongr h').hom.app M).app (g₁ ⁻¹ᵁ g₂ ⁻¹ᵁ g₄ ⁻¹ᵁ U))
    (pullbackComp_pullbackSec (g₁ ≫ g₂) g₄ M x)).symm
  refine Eq.trans ?_ (pullbackCongr_pullbackSec h' M le_rfl x).symm
  exact (ConcreteCategory.congr_hom
    (((pullback _).obj M).presheaf.map_id (op _)) _).symm

end AlgebraicGeometry.Scheme.Modules
