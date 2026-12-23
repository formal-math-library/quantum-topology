import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHom
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Tensor product with a relative bimodule of sheaves

If `N` is a sheaf then so is `Hom_S(T, N)`. Hence `M ↦ (T ⊗_{f⁻¹R} f⁻¹M)^sh` is left adjoint on
sheaves of modules, preserves all colimits, and takes a presheaf and its associated sheaf to the
same sheaf.

## Main results

* `ClassicalLanglands.RelativeBimodule.sheafTensorAdjunction`: the adjunction on sheaves.
* `ClassicalLanglands.RelativeBimodule.tensorSheafifyIso`: tensoring sees only the associated
  sheaf.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands.RelativeBimodule

section Presheaf

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S R)

/-- `Hom_S(T, N)` is a sheaf of abelian groups when `N` is one, whatever the presheaves of
rings. -/
theorem isSheaf_homObj_of_isSheaf (N : PresheafOfModules.{u} S)
    (hN : Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (T.homObj N).presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (F := ((T.homObj N).presheaf : TopCat.Presheaf Ab.{u} Y))).2 fun ι V sf hsf => ?_
  let F : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, hN⟩
  let φ : ∀ i, T.homSections N (V i) := sf
  let W : Inside f (iSup V) → ι → Opens X := fun U i => U.1 ⊓ (Opens.map f).obj (V i)
  have hcov : ∀ U : Inside f (iSup V), U.1 ≤ iSup (W U) := fun U x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (U.2 hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have hagree : ∀ i j (Z : Opens X) (hi : Z ≤ (Opens.map f).obj (V i))
      (hj : Z ≤ (Opens.map f).obj (V j)) t, (φ i).1 ⟨Z, hi⟩ t = (φ j).1 ⟨Z, hj⟩ t :=
    fun i j Z hi hj t => congrArg
      (fun ψ : T.homSections N (V i ⊓ V j) => ψ.1 ⟨Z, fun x hx => ⟨hi hx, hj hx⟩⟩ t) (hsf i j)
  have key : ∀ (U : Inside f (iSup V)) (t : T.carrier.obj (op U.1)), ∃! s : N.obj (op U.1),
      ∀ i, N.map (homOfLE (inf_le_left : W U i ≤ U.1)).op s =
        (φ i).1 ⟨W U i, inf_le_right⟩ (T.res (homOfLE inf_le_left) t) := by
    intro U t
    refine F.existsUnique_gluing' (W U) U.1 (fun i => homOfLE inf_le_left) (hcov U) _ ?_
    intro i j
    let Z : Opens X := W U i ⊓ W U j
    have h : Z ≤ U.1 := inf_le_left.trans inf_le_left
    change N.map (homOfLE (inf_le_left : Z ≤ W U i)).op _ =
      N.map (homOfLE (inf_le_right : Z ≤ W U j)).op _
    rw [← (φ i).2 ⟨W U i, inf_le_right⟩ ⟨Z, inf_le_left.trans inf_le_right⟩
        (homOfLE inf_le_left),
      ← (φ j).2 ⟨W U j, inf_le_right⟩ ⟨Z, inf_le_right.trans inf_le_right⟩
        (homOfLE inf_le_right), ← T.res_comp, ← T.res_comp]
    exact hagree i j Z _ _ (T.res (homOfLE h) t)
  choose g hg huniq using key
  let ψ : T.HomFamily N (iSup V) := fun U =>
    { toFun := g U
      map_add' := fun s t => (huniq U (s + t) _ fun i => by
        simp only [map_add, hg]
        rfl).symm
      map_smul' := fun a t => (huniq U (a • t) _ fun i => by
        rw [PresheafOfModules.map_smul, hg, T.res_smul, LinearMap.map_smul]
        rfl).symm }
  have hψ : ψ ∈ T.homSections N (iSup V) := fun U U' j t => by
    refine (huniq U' (T.res j t) _ fun i => ?_).symm
    have h : W U' i ≤ W U i := inf_le_inf_right _ j.le
    rw [← PresheafOfModules.map_comp_apply, ← T.res_comp,
      show homOfLE inf_le_left ≫ j = homOfLE h ≫ homOfLE (inf_le_left : W U i ≤ U.1) from
        Subsingleton.elim _ _, T.res_comp,
      (φ i).2 ⟨W U i, inf_le_right⟩ ⟨W U' i, inf_le_right⟩ (homOfLE h),
      N.congr_map_apply (show j.op ≫ (homOfLE inf_le_left).op =
        (homOfLE (inf_le_left : W U i ≤ U.1)).op ≫ (homOfLE h).op from Subsingleton.elim _ _),
      PresheafOfModules.map_comp_apply]
    exact congrArg _ (hg U t i)
  have hres : ∀ (U : Inside f (iSup V)) (i : ι) (hi : U.1 ≤ (Opens.map f).obj (V i)) t,
      ψ U t = (φ i).1 ⟨U.1, hi⟩ t := fun U i hi t => (huniq U t _ fun j => by
    rw [← (φ i).2 ⟨U.1, hi⟩ ⟨W U j, inf_le_left.trans hi⟩ (homOfLE inf_le_left)]
    exact hagree i j _ _ _ _).symm
  refine ⟨⟨ψ, hψ⟩, fun i => T.homSections_ext fun U t =>
    hres ⟨U.1, U.2.trans ((Opens.map f).map (Opens.leSupr V i)).le⟩ i U.2 t, fun ψ' hψ' => ?_⟩
  refine T.homSections_ext fun U t => (huniq U t _ fun i => ?_)
  refine ((ψ' : T.homSections N (iSup V)).2 U ⟨W U i, inf_le_left.trans U.2⟩
    (homOfLE inf_le_left) t).symm.trans ?_
  exact congrArg (fun θ : T.homSections N (V i) =>
    θ.1 ⟨W U i, inf_le_right⟩ (T.res (homOfLE inf_le_left) t)) (hψ' i)

end Presheaf

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- `Hom_S(T, N)` is a sheaf when `N` is. -/
theorem isSheaf_homObj (N : SheafOfModules.{u} S) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (T.homObj N.val).presheaf :=
  T.isSheaf_homObj_of_isSheaf N.val N.isSheaf

/-- `N ↦ Hom_S(T, N)` on sheaves. -/
def sheafHom : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R where
  obj N := ⟨T.homObj N.val, T.isSheaf_homObj N⟩
  map g := ⟨T.homMap g.val⟩

/-- Tensor product followed by sheafification is left adjoint to `Hom_S(T, -)`, from presheaves
of `R`-modules. -/
def presheafSheafTensorAdjunction :
    T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj) ⊣
      T.sheafHom ⋙ SheafOfModules.forget R :=
  (T.tensorAdjunction.comp (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).ofNatIsoRight
    (NatIso.ofComponents fun _ => Iso.refl _)

/-- Tensor product followed by sheafification is left adjoint to `Hom_S(T, -)` on sheaves. -/
def sheafTensorAdjunction :
    SheafOfModules.forget R ⋙ T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj) ⊣
      T.sheafHom :=
  T.presheafSheafTensorAdjunction.restrictFullyFaithful (SheafOfModules.fullyFaithfulForget R)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- Tensoring with `T` and sheafifying sees only the associated sheaf of a presheaf of
modules. -/
def tensorSheafifyIso :
    PresheafOfModules.sheafification (𝟙 R.obj) ⋙
        (SheafOfModules.forget R ⋙ T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj)) ≅
      T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).comp
    T.sheafTensorAdjunction).ofNatIsoRight
      (NatIso.ofComponents fun _ => Iso.refl _)).leftAdjointUniq T.presheafSheafTensorAdjunction

end ClassicalLanglands.RelativeBimodule
