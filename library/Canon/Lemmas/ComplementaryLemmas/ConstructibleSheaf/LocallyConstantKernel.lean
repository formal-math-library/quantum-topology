import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.MicrolocalSheaf.Strata.Stalks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Simple
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Kernels of maps of locally constant sheaves

On a locally connected space the kernel of a map of locally constant sheaves is locally constant.
So the local systems of rank one are simple among the locally constant sheaves on a connected and
locally connected space.

## Main results

* `ComplementaryLemmas.isLocallyConstant_kernel`
* `ComplementaryLemmas.simple_of_finrank_stalk`
* `ComplementaryLemmas.simple_constantSheaf`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf TopCat.Sheaf.Microlocal
  MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {X : TopCat.{u}}

section Ring

variable {k : Type u} [Ring k] {F G : X.Sheaf (ModuleCat.{u} k)}

/-- The map of stalks of a map of sheaves. -/
abbrev stalkLinearMap (f : F ⟶ G) (x : X) : F.presheaf.stalk x →ₗ[k] G.presheaf.stalk x :=
  ((moduleStalk k x).map f).hom

/-- Over a connected open set with frames of two sheaves, a map of the sheaves is one linear map
between the fibres of the frames. -/
theorem exists_linearMap_of_frame (f : F ⟶ G) {U : Opens X} (φ : Frame F U) (ψ : Frame G U)
    (hU : IsPreconnected (U : Set X)) : ∃ A : φ.fiber →ₗ[k] ψ.fiber, ∀ (x : X) (hx : x ∈ U) a,
      stalkLinearMap f x (φ.equiv x hx a) = ψ.equiv x hx (A a) := by
  by_cases hne : ∃ x, x ∈ U
  swap
  · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨(ψ.equiv x₀ hx₀).symm.toLinearMap ∘ₗ stalkLinearMap f x₀ ∘ₗ
    (φ.equiv x₀ hx₀).toLinearMap, fun x hx a ↦ ?_⟩
  have := isPreconnected_iff_preconnectedSpace.1 hU
  let g : U → ψ.fiber := fun y ↦
    (ψ.equiv y.1 y.2).symm (stalkLinearMap f y.1 (φ.equiv y.1 y.2 a))
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun y ↦ ?_
    obtain ⟨N, hN, hN', hy, b, hb⟩ := ψ.exists_germ_eq_sec (f.hom.app (op U) (φ.sec a)) y.1 y.2 y.2
    have key (z : U) (hz : z.1 ∈ N) : g z = b := by
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      rw [← hb z.1 hz]
      exact TopCat.Presheaf.stalkFunctor_map_germ_apply U z.1 z.2 f.hom (φ.sec a)
    filter_upwards [(N.isOpen.preimage continuous_subtype_val).mem_nhds hy] with z hz
    rw [key z hz, key y hy]
  have h := hg.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  exact ((LinearEquiv.symm_apply_eq _).1 h)

/-- If a map of sheaves is one linear map between the fibres of two frames, its kernel has a frame,
with the kernel of the linear map as fibre. -/
theorem exists_frame_kernel (f : F ⟶ G) {U : Opens X} (φ : Frame F U) (ψ : Frame G U)
    (A : φ.fiber →ₗ[k] ψ.fiber) (hA : ∀ (x : X) (hx : x ∈ U) a,
      stalkLinearMap f x (φ.equiv x hx a) = ψ.equiv x hx (A a)) :
    ∃ χ : Frame (kernel f) U, χ.fiber = ModuleCat.of k (LinearMap.ker A) := by
  let Γ : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ ModuleCat.{u} k :=
    TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ (evaluation _ _).obj (op U)
  have : Γ.Additive := ⟨rfl⟩
  have hev : PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op U)) :=
    inferInstance
  have : PreservesFiniteLimits Γ := @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ _ hev
  let σ : ModuleCat.of k (LinearMap.ker A) ⟶ Γ.obj F :=
    ModuleCat.ofHom (LinearMap.ker A).subtype ≫ φ.sec
  have hσ : σ ≫ Γ.map f = 0 := by
    ext a
    refine TopCat.Presheaf.section_ext G U _ _ fun x hx ↦ ?_
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.hom (φ.sec a.1)).symm.trans ?_
    refine (hA x hx a.1).trans ?_
    rw [LinearMap.mem_ker.1 a.2, map_zero]
    exact (map_zero (G.presheaf.germ U x hx).hom).symm
  let l := KernelFork.mapIsLimit _ (kernelIsKernel f) Γ
  obtain ⟨τ, hτ⟩ := KernelFork.IsLimit.lift' l σ hσ
  refine ⟨⟨ModuleCat.of k (LinearMap.ker A), τ, fun x hx ↦ ?_⟩, rfl⟩
  -- the germs of the kernel inject into those of `F`
  let ι := kernel.ι f
  have hι : Function.Injective (stalkLinearMap ι x) :=
    (ModuleCat.mono_iff_injective ((moduleStalk k x).map ι)).1 inferInstance
  have key (a : LinearMap.ker A) : stalkLinearMap ι x
      ((τ ≫ (kernel f).presheaf.germ U x hx).hom a) = φ.equiv x hx a.1 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ι.hom (τ a)).trans
      (congrArg (F.presheaf.germ U x hx).hom (congrArg (fun g ↦ g.hom a) hτ))
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · exact Subtype.ext ((φ.equiv x hx).injective
      ((key a).symm.trans ((congrArg (stalkLinearMap ι x) h).trans (key b))))
  · let c := (φ.equiv x hx).symm (stalkLinearMap ι x b)
    have hc : A c = 0 := by
      refine (ψ.equiv x hx).injective ?_
      rw [← hA x hx c, map_zero, LinearEquiv.apply_symm_apply]
      have h₀ : (moduleStalk k x).map ι ≫ (moduleStalk k x).map f = 0 := by
        rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
      exact congrArg (fun g ↦ g.hom b) h₀
    exact ⟨⟨c, hc⟩, hι ((key ⟨c, hc⟩).trans (LinearEquiv.apply_symm_apply _ _))⟩

/-- Over a connected open set with frames of two sheaves, the kernel of a map of the sheaves has a
frame. -/
theorem nonempty_frame_kernel (f : F ⟶ G) {U : Opens X} (φ : Frame F U) (ψ : Frame G U)
    (hU : IsPreconnected (U : Set X)) : Nonempty (Frame (kernel f) U) := by
  obtain ⟨A, hA⟩ := exists_linearMap_of_frame f φ ψ hU
  obtain ⟨χ, -⟩ := exists_frame_kernel f φ ψ A hA
  exact ⟨χ⟩

/-- On a locally connected space the kernel of a map of locally constant sheaves is locally
constant. -/
theorem isLocallyConstant_kernel [LocallyConnectedSpace X] (f : F ⟶ G) (hF : F.IsLocallyConstant)
    (hG : G.IsLocallyConstant) : TopCat.Sheaf.IsLocallyConstant (X := X) (kernel f) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hF x
  obtain ⟨V, hxV, hV⟩ := hG x
  obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
  obtain ⟨ψ⟩ := nonempty_frame_of_isConstant G V hV
  obtain ⟨W, hWUV, hW, hxW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance x (U ⊓ V : Opens X) ((U ⊓ V).isOpen.mem_nhds ⟨hxU, hxV⟩)
  obtain ⟨χ⟩ := nonempty_frame_kernel f (U := ⟨W, hW⟩) (φ.restrict fun y hy ↦ (hWUV hy).1)
    (ψ.restrict fun y hy ↦ (hWUV hy).2) hWc.isPreconnected
  exact ⟨⟨W, hW⟩, hxW, isConstant_of_frame χ⟩

/-- A map of sheaves that is zero on all stalks is zero. -/
theorem eq_zero_of_stalkLinearMap {f : F ⟶ G} (h : ∀ x, stalkLinearMap f x = 0) : f = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  ext s
  refine TopCat.Presheaf.section_ext G U.unop _ _ fun x hx ↦ ?_
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx f.hom s).symm.trans ?_
  exact (LinearMap.congr_fun (h x) _).trans (map_zero (G.presheaf.germ U.unop x hx).hom).symm

/-- A constant sheaf is locally constant. -/
theorem isLocallyConstant_constantSheafObj (M : ModuleCat.{u} k) :
    TopCat.Sheaf.IsLocallyConstant (constantSheafObj k X M) :=
  fun _ ↦ ⟨⊤, trivial, TopCat.isConstant_sheafRestrict_constantSheaf _ M⟩

/-- On a locally connected space a monomorphism in the category of locally constant sheaves is
injective on the stalks. -/
theorem injective_stalkLinearMap [LocallyConnectedSpace X] {Y Z : ObjectProperty.FullSubcategory
    fun G : X.Sheaf (ModuleCat.{u} k) ↦ G.IsLocallyConstant} (f : Y ⟶ Z) [Mono f] (x : X) :
    Function.Injective (stalkLinearMap f.hom x) := by
  let ι : (⟨kernel f.hom, isLocallyConstant_kernel f.hom Y.property Z.property⟩ :
      ObjectProperty.FullSubcategory fun G : X.Sheaf (ModuleCat.{u} k) ↦
        G.IsLocallyConstant) ⟶ Y := ObjectProperty.homMk (kernel.ι f.hom)
  have hι : ι = 0 := zero_of_comp_mono f (ObjectProperty.hom_ext _ (kernel.condition f.hom))
  have : Mono f.hom := Preadditive.mono_of_kernel_zero (congrArg (fun g ↦ g.hom) hι)
  exact (ModuleCat.mono_iff_injective ((moduleStalk k x).map f.hom)).1 inferInstance

end Ring

variable {k : Type u} [Field k] {F : X.Sheaf (ModuleCat.{u} k)}

/-- On a connected and locally connected space every local system of rank one is simple among the
locally constant sheaves. -/
theorem simple_of_finrank_stalk [ConnectedSpace X] [LocallyConnectedSpace X]
    (hF : F.IsLocallyConstant) {x₀ : X} (h : Module.finrank k (F.presheaf.stalk x₀) = 1) :
    Simple (C := ObjectProperty.FullSubcategory
      fun G : X.Sheaf (ModuleCat.{u} k) ↦ G.IsLocallyConstant) ⟨F, hF⟩ where
  mono_isIso_iff_nonzero {Y} f hf := by
    have hrank (x : X) : Module.finrank k (F.presheaf.stalk x) = 1 := by
      obtain ⟨e⟩ := hF.nonempty_stalk_equiv x₀ x
      rw [← h, e.finrank_eq]
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro hi rfl
      have h₀ := IsIso.inv_hom_id (0 : Y ⟶ (⟨F, hF⟩ : ObjectProperty.FullSubcategory _))
      have hz : IsZero F := (IsZero.iff_id_eq_zero F).2
        (congrArg (fun g ↦ g.hom) (h₀.symm.trans comp_zero))
      have := ModuleCat.subsingleton_of_isZero ((moduleStalk k x₀).map_isZero hz)
      have h₁ := Module.finrank_zero_of_subsingleton (R := k) (M := (moduleStalk k x₀).obj F)
      exact zero_ne_one (h₁.symm.trans h)
    · have hinj (x : X) : Function.Injective (stalkLinearMap f.hom x) :=
        injective_stalkLinearMap f x
      obtain ⟨y, hy⟩ : ∃ x, stalkLinearMap f.hom x ≠ 0 := by
        by_contra! h₀
        exact hne (ObjectProperty.hom_ext _ (eq_zero_of_stalkLinearMap h₀))
      have hfin (x : X) : FiniteDimensional k (F.presheaf.stalk x) :=
        Module.finite_of_finrank_eq_succ (hrank x)
      -- so the stalks of the subobject have dimension one
      have hY (x : X) : Module.finrank k (Y.obj.presheaf.stalk x) = 1 := by
        obtain ⟨e⟩ := Y.property.nonempty_stalk_equiv y x
        rw [← e.finrank_eq]
        refine le_antisymm ((hrank y) ▸ LinearMap.finrank_le_finrank_of_injective (hinj y)) ?_
        have : FiniteDimensional k (Y.obj.presheaf.stalk y) :=
          Module.Finite.of_injective _ (hinj y)
        have : Nontrivial (Y.obj.presheaf.stalk y) := by
          by_contra h₀
          rw [not_nontrivial_iff_subsingleton] at h₀
          exact hy (LinearMap.ext fun a ↦ by rw [Subsingleton.elim a 0, map_zero, map_zero])
        exact Module.finrank_pos
      have : IsIso f.hom := isIso_of_moduleStalk _ fun x ↦ by
        have : FiniteDimensional k (Y.obj.presheaf.stalk x) :=
          Module.finite_of_finrank_eq_succ (hY x)
        exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj x,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            ((hY x).trans (hrank x).symm)).1 (hinj x)⟩
      have : IsIso ((ObjectProperty.ι _).map f) := this
      exact isIso_of_reflects_iso f (ObjectProperty.ι _)

/-- On a connected and locally connected space the constant sheaf with fibre the field is simple
among the locally constant sheaves. -/
theorem simple_constantSheaf [ConnectedSpace X] [LocallyConnectedSpace X] :
    Simple (C := ObjectProperty.FullSubcategory
      fun G : X.Sheaf (ModuleCat.{u} k) ↦ G.IsLocallyConstant)
        ⟨constantSheafObj k X (ModuleCat.of k k), isLocallyConstant_constantSheafObj _⟩ := by
  let x : X := Classical.choice inferInstance
  refine simple_of_finrank_stalk _ (x₀ := x) ?_
  rw [← Module.finrank_self k]
  exact (TopCat.constantSheafStalkIso X (ModuleCat.of k k) x).toLinearEquiv.finrank_eq

end ComplementaryLemmas
