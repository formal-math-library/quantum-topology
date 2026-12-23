import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Colimits of sheaves of modules, on stalks

Colimits of sheaves of modules are the sheafified colimits of presheaves, so passage to the
underlying abelian sheaf, and hence to a stalk, preserves them. Conversely a functor into sheaves
of modules preserves a colimit if it does so on every stalk. A functor to abelian groups that is
a pointwise cokernel of maps between functors preserving a colimit preserves it.

## Main results

* `SheafOfModules.preservesColimitsOfSize_stalkAb`: stalks preserve small colimits.
* `SheafOfModules.preservesColimit_of_stalkAb`: preservation of colimits is checked on stalks.
* `ClassicalLanglands.preservesColimit_of_cokernel`: cokernels of natural maps.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The underlying abelian sheaf preserves small colimits. -/
theorem preservesColimitsOfSize_toTopSheaf :
    PreservesColimitsOfSize.{u, u} (toTopSheaf R) := ⟨⟨fun {K} ↦ by
  let sh := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have : PreservesColimitsOfSize.{u, u} sh := adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (sh ⋙ toTopSheaf R) :=
    have : PreservesColimitsOfSize.{u, u}
        (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
      (sheafificationAdjunction _ _).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{u, u} (PresheafOfModules.toPresheaf.{u} R.obj ⋙
        presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
      comp_preservesColimits _ _
    @preservesColimits_of_natIso _ _ _ _ _ _
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm this
  let G := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have hc := colimit.isColimit (K ⋙ G)
  have : PreservesColimit ((K ⋙ G) ⋙ sh) (toTopSheaf R) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves sh hc)
      (isColimitOfPreserves (sh ⋙ toTopSheaf R) hc)
  exact preservesColimit_of_iso_diagram (toTopSheaf R)
    (K.associator G sh ≪≫ Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor)⟩⟩

/-- The stalk at a point preserves small colimits. -/
theorem preservesColimitsOfSize_stalkAb (x : X) :
    PreservesColimitsOfSize.{u, u} (stalkAb R x) :=
  have := preservesColimitsOfSize_toTopSheaf (R := R)
  comp_preservesColimits (toTopSheaf R) _

/-- A functor into sheaves of modules preserves a colimit if it does so on every stalk. -/
theorem preservesColimit_of_stalkAb {C : Type*} [Category* C] {J : Type u} [SmallCategory J]
    {K : J ⥤ C} (Θ : C ⥤ SheafOfModules.{u} R)
    (h : ∀ x, PreservesColimit K (Θ ⋙ stalkAb R x)) : PreservesColimit K Θ where
  preserves {c} hc := by
    have key : ∀ x, IsIso
        ((stalkAb R x).map ((colimit.isColimit (K ⋙ Θ)).desc (Θ.mapCocone c))) := by
      intro x
      have := preservesColimitsOfSize_stalkAb (R := R) x
      have := h x
      have e : (stalkAb R x).map ((colimit.isColimit (K ⋙ Θ)).desc (Θ.mapCocone c)) =
          ((isColimitOfPreserves (stalkAb R x) (colimit.isColimit (K ⋙ Θ))).coconePointUniqueUpToIso
            (isColimitOfPreserves (Θ ⋙ stalkAb R x) hc)).hom :=
        (isColimitOfPreserves (stalkAb R x) (colimit.isColimit (K ⋙ Θ))).hom_ext fun j ↦ by
          rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
          exact ((stalkAb R x).map_comp _ _).symm.trans
            (congrArg (stalkAb R x).map ((colimit.isColimit (K ⋙ Θ)).fac (Θ.mapCocone c) j))
      rw [e]
      infer_instance
    have := isIso_of_stalkAb _ key
    exact ⟨IsColimit.ofPointIso (colimit.isColimit (K ⋙ Θ))⟩

end SheafOfModules

namespace ClassicalLanglands

variable {C : Type*} [Category* C] {F G : C ⥤ AddCommGrpCat.{u}} (p : G ⟶ F) {ι : Type*}
  (σ : ι → (G ⟶ G)) (hp : ∀ M, Function.Surjective (p.app M))
  (hker : ∀ M, (p.app M).hom.ker = ⨆ i, ((σ i).app M).hom.range)

include hker in
theorem app_comp_app_of_cokernel (M : C) (i : ι) : (σ i).app M ≫ p.app M = 0 :=
  AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦
    (SetLike.le_def.1 ((le_iSup (fun i ↦ ((σ i).app M).hom.range) i).trans (hker M).ge)
      ⟨t, rfl⟩ : (σ i).app M t ∈ (p.app M).hom.ker)

include hp hker in
/-- A map killing the relations factors through a pointwise cokernel. -/
theorem exists_fac_of_cokernel (M : C) {A : AddCommGrpCat.{u}} (φ : G.obj M ⟶ A)
    (hφ : ∀ i, (σ i).app M ≫ φ = 0) : ∃ ψ, p.app M ≫ ψ = φ :=
  ⟨AddCommGrpCat.ofHom ((p.app M).hom.liftOfSurjective (hp M) ⟨φ.hom, by
      rw [hker]
      exact iSup_le fun i ↦ by
        rintro _ ⟨t, rfl⟩
        exact ConcreteCategory.congr_hom (hφ i) t⟩),
    AddCommGrpCat.hom_ext <| AddMonoidHom.liftOfRightInverse_comp _ _ _ _⟩

include p σ hp hker in
/-- A pointwise cokernel of natural maps preserves the colimits that its cover does. -/
theorem preservesColimit_of_cokernel {J : Type*} [Category* J] {K : J ⥤ C} [PreservesColimit K G] :
    PreservesColimit K F where
  preserves {c} hc := by
    have he : ∀ M, Epi (p.app M) := fun M ↦ (AddCommGrpCat.epi_iff_surjective _).2 (hp M)
    have hG := isColimitOfPreserves G hc
    have hd : ∀ s : Cocone (K ⋙ F), ∃ ψ : F.obj c.pt ⟶ s.pt,
        p.app c.pt ≫ ψ = hG.desc ((Cocone.precompose (Functor.whiskerLeft K p)).obj s) := fun s ↦
      exists_fac_of_cokernel p σ hp hker c.pt _ fun i ↦ hG.hom_ext fun j ↦ by
        refine Eq.trans ?_ comp_zero.symm
        refine ((σ i).naturality_assoc (c.ι.app j) _).trans ?_
        refine (congrArg (_ ≫ ·) (hG.fac _ j)).trans ?_
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.ι.app j)
          (app_comp_app_of_cokernel p σ hker (K.obj j) i))).trans zero_comp
    choose ψ hψ using hd
    refine ⟨⟨ψ, fun s j ↦ ?_, fun s m hm ↦ ?_⟩⟩
    · rw [← cancel_epi (p.app (K.obj j))]
      exact (p.naturality_assoc (c.ι.app j) (ψ s)).symm.trans
        ((congrArg (_ ≫ ·) (hψ s)).trans (hG.fac _ j))
    · rw [← cancel_epi (p.app c.pt), hψ]
      exact hG.hom_ext fun j ↦ ((p.naturality_assoc (c.ι.app j) m).trans
        (congrArg (_ ≫ ·) (hm j))).trans
        (hG.fac ((Cocone.precompose (Functor.whiskerLeft K p)).obj s) j).symm

include p σ hp hker in
/-- A pointwise cokernel of natural maps inverts the maps that its cover inverts. -/
theorem isIso_map_of_cokernel {M N : C} (g : M ⟶ N) [IsIso (G.map g)] : IsIso (F.map g) := by
  have : ∀ M, Epi (p.app M) := fun M ↦ (AddCommGrpCat.epi_iff_surjective _).2 (hp M)
  obtain ⟨ψ, hψ⟩ := exists_fac_of_cokernel p σ hp hker N (inv (G.map g) ≫ p.app M) fun i ↦ by
    rw [← cancel_epi (G.map g), comp_zero, (σ i).naturality_assoc, IsIso.hom_inv_id_assoc,
      app_comp_app_of_cokernel p σ hker]
  refine ⟨ψ, ?_, ?_⟩
  · rw [← cancel_epi (p.app M), ← p.naturality_assoc, hψ, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (p.app N), ← cancel_epi (G.map g), ← Category.assoc (p.app N), hψ]
    simp

end ClassicalLanglands

end
