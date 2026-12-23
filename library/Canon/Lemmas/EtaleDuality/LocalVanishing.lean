import Canon.Lemmas.Algebra.Homology.DerivedCategory.Effaceable
import Canon.Lemmas.EtaleDuality.ConstantSheaf
import Canon.Lemmas.EtaleDuality.PullSections

/-!
# Local vanishing of étale cohomology classes

Let `P` be a complex of étale sheaves on `X`. A morphism from the constant sheaf `κ`, placed in
degree `n`, to `P` is a cohomology class of `P` in degree `n`. It vanishes on an étale neighbourhood
of every point where the cohomology sheaf of `P` in degree `n` is zero.

## Main results

* `EtaleDuality.exists_pull_map_eq_zero`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open DerivedCategory

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] (X : Scheme.{u})

/-- The constant étale sheaf `κ`. -/
abbrev unitConstant : EtaleSheaf κ X :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ)).obj (.of κ κ)

/-- The section `1` of the constant étale sheaf `κ`. -/
def oneSection : (unitConstant κ X).obj.obj (op (⊤_ X.Etale)) :=
  ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} κ) terminalIsTerminal).unit.app
    (.of κ κ)).hom (1 : κ)

variable {κ X} {Y : Scheme.{u}} (f : Y ⟶ X)

/-- Morphisms from the inverse image of the constant sheaf `κ` are given by sections. -/
theorem exists_app_pullSection_oneSection {H : EtaleSheaf κ Y}
    (t : H.obj.obj (op (f.etaleBaseChange.obj (⊤_ X.Etale)))) :
    ∃ φ : (EtaleSheaf.pull κ f).obj (unitConstant κ X) ⟶ H,
      φ.hom.app _ (EtaleSheaf.pullSection f (oneSection κ X)) = t := by
  let adj := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} κ) terminalIsTerminal).comp
    (EtaleSheaf.pullPushAdj κ f)
  let a : ModuleCat.of κ κ ⟶ H.obj.obj (op (f.etaleBaseChange.obj (⊤_ X.Etale))) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton κ _ t)
  refine ⟨(adj.homEquiv (.of κ κ) H).symm a, ?_⟩
  have h := (adj.homEquiv (.of κ κ) H).apply_symm_apply a
  rw [Adjunction.homEquiv_unit] at h
  exact congr(($h).hom (1 : κ)).trans (one_smul κ t)

theorem pull_unitConstant_hom_ext {H : EtaleSheaf κ Y}
    {φ ψ : (EtaleSheaf.pull κ f).obj (unitConstant κ X) ⟶ H}
    (h : φ.hom.app _ (EtaleSheaf.pullSection f (oneSection κ X)) =
      ψ.hom.app _ (EtaleSheaf.pullSection f (oneSection κ X))) : φ = ψ := by
  let adj := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} κ) terminalIsTerminal).comp
    (EtaleSheaf.pullPushAdj κ f)
  refine (adj.homEquiv (.of κ κ) H).injective (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- A morphism of sheaves to the constant sheaf `κ` splits on the étale schemes on which the section
`1` lifts. -/
theorem exists_comp_pull_map_eq_id {A : EtaleSheaf κ X} (p : A ⟶ unitConstant κ X) {W : X.Etale}
    {a : A.obj.obj (op W)}
    (ha : p.hom.app _ a = (unitConstant κ X).obj.map (terminal.from W).op (oneSection κ X)) :
    ∃ ψ, ψ ≫ (EtaleSheaf.pull κ W.hom).map p = 𝟙 _ := by
  have : PreservesFiniteLimits W.hom.etaleBaseChange :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ W.hom))
  let T := W.hom.etaleBaseChange.obj (⊤_ X.Etale)
  let δ : T ⟶ W.hom.etaleBaseChange.obj W :=
    (MorphismProperty.Over.mapPullbackAdj @Etale ⊤ W.hom inferInstance trivial).homEquiv _ _
      (MorphismProperty.Over.homMk T.hom rfl)
  have hT : IsTerminal T := terminalIsTerminal.isTerminalObj W.hom.etaleBaseChange _
  have hδ : δ ≫ W.hom.etaleBaseChange.map (terminal.from W) = 𝟙 T := hT.hom_ext _ _
  obtain ⟨ψ, hψ⟩ := exists_app_pullSection_oneSection W.hom
    (((EtaleSheaf.pull κ W.hom).obj A).obj.map δ.op (EtaleSheaf.pullSection W.hom a))
  refine ⟨ψ, pull_unitConstant_hom_ext W.hom ?_⟩
  have h₁ : ((EtaleSheaf.pull κ W.hom).map p).hom.app _ (EtaleSheaf.pullSection W.hom a) =
      EtaleSheaf.pullSection W.hom (p.hom.app _ a) :=
    congr(($((EtaleSheaf.pullPushAdj κ W.hom).unit.naturality p)).hom.app (op W) a).symm
  have h₂ := NatTrans.naturality_apply ((EtaleSheaf.pull κ W.hom).map p).hom δ.op
    (EtaleSheaf.pullSection W.hom a)
  rw [h₁, ha, EtaleSheaf.pullSection_map, ← Functor.map_comp_apply, ← op_comp, hδ, op_id,
    Functor.map_id_apply, ← hψ] at h₂
  exact h₂

/-- A morphism of sheaves to the constant sheaf `κ` splits on an étale neighbourhood of the points
near which the section `1` lifts. -/
theorem exists_etale_comp_pull_map_eq_id {A : EtaleSheaf κ X} (p : A ⟶ unitConstant κ X)
    {W : X.Etale} {a : A.obj.obj (op W)}
    (ha : p.hom.app _ a = (unitConstant κ X).obj.map (terminal.from W).op (oneSection κ X)) {x : X}
    (hx : x ∈ Set.range W.hom) : ∃ (V : Scheme.{u}) (v : V ⟶ X), Etale v ∧ x ∈ Set.range v ∧
      ∃ ψ, ψ ≫ (EtaleSheaf.pull κ v).map p = 𝟙 _ :=
  ⟨W.left, W.hom, inferInstance, hx, exists_comp_pull_map_eq_id p ha⟩

/-- If a morphism of sheaves is zero on the section `1` over an étale scheme, and `q` is an
epimorphism to its kernel, then the section `1` lifts along `q`, near every point. -/
theorem exists_app_comp_kernel_ι_eq {A G : EtaleSheaf κ X} (ζ : unitConstant κ X ⟶ G)
    (q : A ⟶ kernel ζ) [Epi q] {W : X.Etale}
    (hW : G.obj.map (terminal.from W).op (ζ.hom.app _ (oneSection κ X)) = 0) (w : W.left) :
    ∃ (V : X.Etale) (a : A.obj.obj (op V)), W.hom w ∈ Set.range V.hom ∧
      (q ≫ kernel.ι ζ).hom.app _ a =
        (unitConstant κ X).obj.map (terminal.from V).op (oneSection κ X) := by
  let e := (unitConstant κ X).obj.map (terminal.from W).op (oneSection κ X)
  have he : sectionHom e ≫ ζ = 0 := freeSheaf_hom_ext <|
    (congrArg (ζ.hom.app _) (sectionHom_app_freeSection e)).trans
      ((NatTrans.naturality_apply ζ.hom _ _).trans hW)
  let b := (kernel.lift ζ _ he).hom.app _ (freeSection W)
  have hb : (kernel.ι ζ).hom.app _ b = e :=
    congr(($(kernel.lift_ι ζ _ he)).hom.app _ (freeSection W)).trans (sectionHom_app_freeSection e)
  have : Sheaf.IsLocallySurjective q := (Sheaf.isLocallySurjective_iff_epi' _ q).2 inferInstance
  obtain ⟨V, v, ⟨a, ha⟩, v', rfl⟩ :=
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1 (this.imageSieve_mem b) w
  refine ⟨V, a, ⟨v', congr(($(MorphismProperty.Over.w v)) v').symm⟩, ?_⟩
  refine (congrArg ((kernel.ι ζ).hom.app _) ha).trans ((NatTrans.naturality_apply _ _ _).trans ?_)
  rw [hb, ← Functor.map_comp_apply, ← op_comp, terminal.comp_from]

/-- **Étale cohomology classes vanish locally**: a cohomology class of a complex `P` in degree `n`
vanishes on an étale neighbourhood of every point where the cohomology sheaf of `P` in this degree
is zero. -/
theorem exists_pull_map_eq_zero {P : DerivedCategory (EtaleSheaf κ X)} {n : ℤ}
    (s : (singleFunctor _ n).obj (unitConstant κ X) ⟶ P) {Z : Scheme.{u}} (i : Z ⟶ X)
    (h : IsZero ((EtaleSheaf.pull κ i).obj ((homologyFunctor _ n).obj P))) (z : Z) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X), Etale w ∧ i z ∈ Set.range w ∧
      (EtaleSheaf.pull κ w).mapDerivedCategory.map s = 0 := by
  obtain ⟨ζ, A, q, _, hq⟩ := exists_epi_kernel_singleFunctor_map_comp_eq_zero s
  let t := ζ.hom.app _ (oneSection κ X)
  have ht : EtaleSheaf.pullSection i t = 0 :=
    congr(($(h.eq_of_src (𝟙 _) 0)).hom.app _ (EtaleSheaf.pullSection i t))
  let x : (⊤_ X.Etale).left := (terminal.from (Etale.mk (𝟙 X))).left (i z)
  have hx : (⊤_ X.Etale).hom x = i z :=
    congr(($(MorphismProperty.Over.w (terminal.from (Etale.mk (𝟙 X))))) (i z))
  obtain ⟨y, hy, -⟩ := Pullback.exists_preimage_pullback x z hx
  obtain ⟨W, f, hf, w, hw⟩ : x ∈ vanishingLocus t := by
    rw [← hy, ← EtaleSheaf.mem_vanishingLocus_pullSection_iff, ht]
    exact ⟨_, 𝟙 _, map_zero _, y, rfl⟩
  obtain ⟨V, a, hV, ha⟩ := exists_app_comp_kernel_ι_eq ζ q (W := W)
    (terminal.hom_ext f (terminal.from W) ▸ hf) w
  have hz : i z = W.hom w := by
    rw [← hx, ← hw]
    exact congr(($(MorphismProperty.Over.w f)) w)
  obtain ⟨V, v, hv, hz', ψ, hψ⟩ := exists_etale_comp_pull_map_eq_id _ ha hV
  exact ⟨V, v, hv, hz ▸ hz', mapDerivedCategory_map_eq_zero _ hψ hq⟩

end EtaleDuality
