/-
Associated bundles of induced torsors are inverse images.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBaseChange
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorSections

/-!
# Associated bundles of induced torsors

Let `q : P₁ → P` over `g : Y₁ → Y` be a map of a torsor under `G'` to one under `G`, equivariant
through `μ` and `ν`, and `e : V → V'` a bijective intertwiner. Over affine opens `W ≤ g⁻¹ U` the
equivariant sections of `V'` are the base change of those of `V`, so, the associated bundle being
quasi-coherent, the map `g^* V_P → V'_{P₁}` is an isomorphism.

## Main results

* `ClassicalLanglands.isBaseChangeMap_inducedSections`
* `ClassicalLanglands.isIso_inducedComparison`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H H' C : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing C] [Algebra k C]

section Torsor

variable {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π}

attribute [local instance] totalAlgebra

/-- Functions on `P` times equivariant sections over an affine open are all of
`totalSections ⊗ V`. -/
theorem IsTorsorAction.bijective_liftBaseChange (hT : IsTorsorAction f π α hα) [IsAffineHom π]
    {U : Y.Opens} (hU : IsAffineOpen U) (V : FDComod.{u, u} k H) :
    Function.Bijective (((comodOfFDComod V).equivariantElements
      (coactionMap f π α hα hU)).subtype.liftBaseChange (totalSections f π U)) :=
  have := hT.faithfullyFlat_totalSections hU
  (comodOfFDComod V).bijective_liftBaseChange_equivariantElements _
    (hT.assoc_rTensor_coactionMap hU) (hT.rid_counit_coactionMap hU) (hT.bijective_shearMap hU)

/-- Over an affine open the equivariant sections as equivariant elements. -/
def sectionsEquiv [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U) (V : FDComod.{u, u} k H) :
    equivariantSections f π α hα V U ≃+
      (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU) where
  toFun x := ⟨x.1, (mem_equivariantSections_iff f π α hα hU V x.1).1 x.2⟩
  invFun x := ⟨x.1, (mem_equivariantSections_iff f π α hα hU V x.1).2 x.2⟩
  map_add' _ _ := rfl

/-- The identification of sections is linear over the functions on the open. -/
theorem sectionsEquiv_symm_smul [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (V : FDComod.{u, u} k H) (r : Γ(Y, U))
    (x : (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU)) :
    (sectionsEquiv hU V).symm ((show overSections f U from r) • x) =
      r • (sectionsEquiv hU V).symm x :=
  Subtype.ext <| ((algebraMap_smul (totalSections f π U) (show overSections f U from r)
    x.1).symm.trans (congrArg (fun a : totalSections f π U => a • x.1) (baseMap_apply f π U r)))

end Torsor

variable {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H'))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (μ : H' →ₐ[k] C) (ν : H →ₐ[k] C)
  (hequiv : changeFactor (π₁ ≫ f₁) μ ≫ α₁ ≫ q = inducedProductMap f f₁ π π₁ g hg q hq ν ≫ α)
  {V : FDComod.{u, u} k H} {V' : FDComod.{u, u} k H'} (e : V ≃ₗ[k] V')
  (he : ∀ v, μ.toLinearMap.lTensor V' (V'.coact (e v)) =
    e.toLinearMap.rTensor C (ν.toLinearMap.lTensor V (V.coact v)))
  (hμ : Function.Injective μ)
  (hT : IsTorsorAction f π α hα) (hT₁ : IsTorsorAction f₁ π₁ α₁ hα₁)

include hT hT₁ in
/-- Over affine opens `W ≤ g⁻¹ U` the equivariant sections of `V'` are the base change of those
of `V`. -/
theorem isBaseChangeMap_inducedSections {U : Y.Opens} (hU : IsAffineOpen U) {W : Y₁.Opens}
    (hW : IsAffineOpen W) (h : W ≤ g ⁻¹ᵁ U) :
    (g.appLE U W h).hom.IsBaseChangeMap ((equivariantRes f₁ π₁ α₁ hα₁ V' h).comp
      (inducedSections f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e.toLinearMap he hμ U)) := by
  let := totalAlgebra f π U
  let := totalAlgebra f₁ π₁ W
  have := hT.isAffineHom
  have := hT₁.isAffineHom
  have := hT₁.faithfullyFlat_totalSections hW
  let ψ : totalSections f π U →ₐ[k] totalSections f₁ π₁ W :=
    (totalRes f₁ π₁ h).comp (totalPullback f f₁ π π₁ g hg q hq U)
  let φ : overSections f U →+* overSections f₁ W := (g.appLE U W h).hom
  have hψ : ∀ r, ψ (algebraMap (overSections f U) (totalSections f π U) r) =
      algebraMap (overSections f₁ W) (totalSections f₁ π₁ W) (φ r) := fun r ↦ by
    change totalRes f₁ π₁ h (totalPullback f f₁ π π₁ g hg q hq U (baseMap f π U r)) =
      baseMap f₁ π₁ W (φ r)
    rw [baseMap_apply, baseMap_apply]
    exact (congrArg (totalRes f₁ π₁ h) (totalPullback_app f f₁ π π₁ g hg q hq U r)).trans
      (totalRes_app f₁ π₁ h _)
  let eM := sectionsEquiv (α := α) (hα := hα) hU V
  let eN := sectionsEquiv (α := α₁) (hα := hα₁) hW V'
  let u : (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU) →+
      (comodOfFDComod V').equivariantElements (coactionMap f₁ π₁ α₁ hα₁ hW) :=
    eN.toAddMonoidHom.comp (((equivariantRes f₁ π₁ α₁ hα₁ V' h).comp
      (inducedSections f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e.toLinearMap he hμ U)).comp
        eM.symm.toAddMonoidHom)
  have hm : ∀ m, (u m : totalSections f₁ π₁ W ⊗[k] V') =
      TensorProduct.map ψ.toLinearMap e.toLinearMap m := fun m ↦ by
    change (totalRes f₁ π₁ h).toLinearMap.rTensor V'
      (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e.toLinearMap m) = _
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    rfl
  have hu : φ.IsBaseChangeMap u :=
    Submodule.isBaseChangeMap_of_bijective_liftBaseChange (hT.bijective_liftBaseChange hU V)
      (hT₁.bijective_liftBaseChange hW V') φ ψ hψ e u hm
  refine hu.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) eM.symm eN.symm
    (fun r x ↦ sectionsEquiv_symm_smul hU V r x) (fun r x ↦ sectionsEquiv_symm_smul hW V' r x)
    fun x ↦ (eN.symm_apply_apply _).symm

/-- The map `g^* V_P ⟶ V'_{P₁}` adjoint to pullback of sections along an induced map. -/
def inducedComparison :
    (Scheme.Modules.pullback g).obj (associatedBundle f π α hα V) ⟶
      associatedBundle f₁ π₁ α₁ hα₁ V' :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e.toLinearMap he hμ)

/-- The comparison takes a pulled back section to its pullback along `q`. -/
theorem inducedComparison_pullbackSection {U : Y.Opens} {W : Y₁.Opens} (h : W ≤ g ⁻¹ᵁ U)
    (x : equivariantSections f π α hα V U) :
    (inducedComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ).app W
        (Scheme.Modules.pullbackSectionHom g (associatedBundle f π α hα V) h x) =
      equivariantRes f₁ π₁ α₁ hα₁ V' h
        (inducedSections f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e.toLinearMap he hμ U x) := by
  let w := inducedComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ
  have key : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app _ ≫
      (Scheme.Modules.pushforward g).map w =
      inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e.toLinearMap he hμ := by
    exact ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have n := ConcreteCategory.congr_hom (w.mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      (associatedBundle f π α hα V)).app U x)
  have hx := congr(($key).app U x)
  exact n.trans (congrArg (fun z => (associatedBundle f₁ π₁ α₁ hα₁ V').res h z) hx)

variable [(associatedBundle f π α hα V).IsQuasicoherent]

include hT hT₁ in
/-- **The bundle associated with an induced torsor pulls back to the bundle of the original
one.** -/
theorem isIso_inducedComparison :
    IsIso (inducedComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ) := by
  let β := inducedComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ
  let B : {W : Y₁.Opens // IsAffineOpen W ∧ ∃ U : Y.Opens, IsAffineOpen U ∧ W ≤ g ⁻¹ᵁ U} →
      Opens Y₁ := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro O y hy
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hle⟩ :=
      Y₁.isBasis_affineOpens.exists_subset_of_mem_open
        (show y ∈ ((g ⁻¹ᵁ U ⊓ O : Y₁.Opens) : Set Y₁) from ⟨hyU, hy⟩) (g ⁻¹ᵁ U ⊓ O).isOpen
    exact ⟨W, ⟨⟨W, hW, U, hU, fun a ha ↦ (hle ha).1⟩, rfl⟩, hyW, fun a ha ↦ (hle ha).2⟩
  let F : TopCat.Sheaf Ab Y₁ :=
    ⟨_, ((Scheme.Modules.pullback g).obj (associatedBundle f π α hα V)).isSheaf⟩
  let G : TopCat.Sheaf Ab Y₁ := ⟨_, (associatedBundle f₁ π₁ α₁ hα₁ V').isSheaf⟩
  let βs : F ⟶ G := ⟨β.mapPresheaf⟩
  have : IsIso βs := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦ by
    obtain ⟨W, hW, U, hU, h⟩ := i
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let w : Γ((Scheme.Modules.pullback g).obj (associatedBundle f π α hα V), W) →ₗ[Γ(Y₁, W)]
        equivariantSections f₁ π₁ α₁ hα₁ V' W :=
      { toFun := β.app W
        map_add' := map_add _
        map_smul' := Scheme.Modules.Hom.app_smul β }
    exact (Scheme.Modules.isBaseChangeMap_pullbackSection g (associatedBundle f π α hα V) hU hW
      h).bijective_of_comp (isBaseChangeMap_inducedSections f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν
        hequiv e he hμ hT hT₁ hU hW h) w
      (inducedComparison_pullbackSection f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ h)
  have : IsIso ((Scheme.Modules.toPresheaf Y₁).map β) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab Y₁) βs
  exact isIso_of_reflects_iso β (Scheme.Modules.toPresheaf Y₁)

end ClassicalLanglands
