import Canon.Lemmas.Topology.Sheaves.Frame
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.Abelian

/-!
# Constant sheaves on a connected space

On a connected space the sections of a constant sheaf of vector spaces are its values. So the
constant sheaf functor is fully faithful, and kernels and cokernels of maps between constant
sheaves are constant.

## Main results

* `ComplementaryLemmas.ConstantSheaf.bijective_sec`: sections are values.
* `ComplementaryLemmas.ConstantSheaf.fullyFaithful`: maps are maps of vector spaces.
* `ComplementaryLemmas.ConstantSheaf.isClosedUnderKernels_constant`, `isClosedUnderCokernels_constant`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ComplementaryLemmas.ConstantSheaf

variable {K : Type u} [Field K] {X : TopCat.{u}}

/-- Over a connected space every section of a sheaf with a frame belongs to the frame. -/
theorem bijective_sec [ConnectedSpace X] {F : X.Sheaf (ModuleCat.{u} K)}
    (φ : TopCat.Sheaf.Frame F ⊤) : Function.Bijective φ.sec.hom := by
  have h (x : X) : x ∈ (⊤ : Opens X) := trivial
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    exact (φ.equiv x (h x)).injective (congrArg (F.presheaf.germ ⊤ x (h x)).hom hab)
  · let v (x : X) : φ.fiber := (φ.equiv x (h x)).symm ((F.presheaf.germ ⊤ x (h x)).hom s)
    have hv : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 fun x ↦ by
      obtain ⟨N, hN, hN', hx, a, ha⟩ := φ.exists_germ_eq_sec s x (h x) (h x)
      have key : ∀ y ∈ N, v y = a := fun y hy ↦
        (LinearEquiv.symm_apply_eq _).2 (ha y hy)
      filter_upwards [N.isOpen.mem_nhds hx] with y hy
      rw [key y hy, key x hx]
    obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
    refine ⟨v x₀, TopCat.Presheaf.section_ext F _ _ _ fun x hx ↦ ?_⟩
    have e : v x = v x₀ := hv.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    exact (congrArg (φ.equiv x hx) e).symm.trans ((φ.equiv x hx).apply_symm_apply _)

attribute [local instance] IsFiltered.isConnected in
/-- The sections of a constant sheaf that are given by its values are a frame. -/
def unitFrame (V : ModuleCat.{u} K) :
    TopCat.Sheaf.Frame ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj V :
      X.Sheaf (ModuleCat.{u} K)) ⊤ where
  fiber := V
  sec := (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} K)
      (isTerminalTop : IsTerminal (⊤ : Opens X))).unit.app V
  isIso_germ x hx := by
    let P : X.Presheaf (ModuleCat.{u} K) := (Functor.const _).obj V
    let ι := toSheafify (Opens.grothendieckTopology X) P
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} K) P
    have hc : IsIso (P.germ ⊤ x hx) := by
      have e : P.germ ⊤ x hx =
          (colimit.isoColimitCocone (F := (Functor.const (OpenNhds x)ᵒᵖ).obj V)
            ⟨constCocone _ V, isColimitConstCocone _ V⟩).inv :=
        (Iso.comp_hom_eq_id _).mp (colimit.isoColimitCocone_ι_hom
          (F := (Functor.const (OpenNhds x)ᵒᵖ).obj V) ⟨constCocone _ V, isColimitConstCocone _ V⟩
          (op (⟨⊤, hx⟩ : OpenNhds x)))
      rw [e]
      exact Iso.isIso_inv _
    have hu : (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} K)
        (isTerminalTop : IsTerminal (⊤ : Opens X))).unit.app V = ι.app (op ⊤) := by
      simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
      exact Category.id_comp _
    rw [hu]
    exact TopCat.Presheaf.stalkFunctor_map_germ ⊤ x hx ι ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hc this

/-- The constant sheaf functor, to the sheaves on a topological space. -/
def constantFunctor (K : Type u) [Field K] (X : TopCat.{u}) :
    ModuleCat.{u} K ⥤ X.Sheaf (ModuleCat.{u} K) :=
  constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)

/-- The constant sheaf functor is left adjoint to the global sections. -/
def constantAdjunction : constantFunctor K X ⊣
    (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj (op ⊤) :=
  constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} K) isTerminalTop

/-- On a connected space the constant sheaf functor is fully faithful. -/
def fullyFaithful [ConnectedSpace X] : (constantFunctor K X).FullyFaithful :=
  have (V : ModuleCat.{u} K) : IsIso ((constantAdjunction (X := X)).unit.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_sec (unitFrame V))
  have := NatIso.isIso_of_isIso_app (constantAdjunction (K := K) (X := X)).unit
  constantAdjunction.fullyFaithfulLOfIsIsoUnit

instance : (constantFunctor K X).IsLeftAdjoint := constantAdjunction.isLeftAdjoint

instance : PreservesFiniteLimits (constantFunctor K X) := by
  have h : PreservesFiniteLimits
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)) := by
    unfold constantSheaf
    infer_instance
  exact h

/-- The constant sheaves of vector spaces on a space. -/
def constant (K : Type u) [Field K] (X : TopCat.{u}) :
    ObjectProperty (X.Sheaf (ModuleCat.{u} K)) :=
  fun F ↦ F.IsConstant (Opens.grothendieckTopology X)

instance : (constant K X).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ haveI : Sheaf.IsConstant _ _ := h; Sheaf.isConstant_congr _ e⟩

/-- The constant sheaves are the essential image of the constant sheaf functor. -/
theorem constant_iff (F : X.Sheaf (ModuleCat.{u} K)) :
    constant K X F ↔ ∃ V, Nonempty (F ≅ (constantFunctor K X).obj V) :=
  ⟨fun h ↦ h.mem_essImage.imp fun _ ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨_, ⟨e⟩⟩ ↦ Sheaf.isConstant_of_iso _ e⟩

/-- A map between constant sheaves on a connected space comes from a map of vector spaces. -/
theorem exists_map_eq [ConnectedSpace X] {F G : X.Sheaf (ModuleCat.{u} K)} (f : F ⟶ G)
    (hF : constant K X F) (hG : constant K X G) :
    ∃ (V W : ModuleCat.{u} K) (h : V ⟶ W) (e : F ≅ (constantFunctor K X).obj V)
      (e' : G ≅ (constantFunctor K X).obj W), f ≫ e'.hom = e.hom ≫ (constantFunctor K X).map h := by
  obtain ⟨V, ⟨e⟩⟩ := (constant_iff F).1 hF
  obtain ⟨W, ⟨e'⟩⟩ := (constant_iff G).1 hG
  refine ⟨V, W, fullyFaithful.preimage (e.inv ≫ f ≫ e'.hom), e, e', ?_⟩
  rw [fullyFaithful.map_preimage, e.hom_inv_id_assoc]

/-- Kernels of maps between constant sheaves on a connected space are constant. -/
instance isClosedUnderKernels_constant [ConnectedSpace X] :
    (constant K X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hF, hG⟩
    obtain ⟨V, W, h, e, e', he⟩ := exists_map_eq f hF hG
    exact (constant_iff _).2 ⟨kernel h, ⟨IsLimit.conePointUniqueUpToIso hk (kernelIsKernel f) ≪≫
      kernel.mapIso f _ e e' he ≪≫ (PreservesKernel.iso _ h).symm⟩⟩

/-- Cokernels of maps between constant sheaves on a connected space are constant. -/
instance isClosedUnderCokernels_constant [ConnectedSpace X] :
    (constant K X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hF, hG⟩
    obtain ⟨V, W, h, e, e', he⟩ := exists_map_eq f hF hG
    exact (constant_iff _).2 ⟨cokernel h,
      ⟨IsColimit.coconePointUniqueUpToIso hk (cokernelIsCokernel f) ≪≫
        cokernel.mapIso f _ e e' he ≪≫ (PreservesCokernel.iso _ h).symm⟩⟩

end ComplementaryLemmas.ConstantSheaf
