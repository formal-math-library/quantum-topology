import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Flasque sheaves of modules compute derived direct images

For sheaves of (possibly non-commutative) rings on topological spaces, flasque sheaves of modules
form a class adapted to direct image along a morphism of ringed spaces. So the derived direct
image of modules over differential operators may be computed by any flasque resolution, and it
agrees with the direct image of the underlying abelian sheaves.

## Main results

* `ClassicalLanglands.isAcyclicClass_pushforward`: flasque modules are adapted to direct image.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R')

/-- A sheaf of modules is flasque if its restriction maps are surjective. -/
def IsFlasqueModule : ObjectProperty (SheafOfModules.{u} R') :=
  fun M ↦ ∀ ⦃U V : Opens X⦄ (h : V ≤ U), Function.Surjective (M.val.map (homOfLE h).op)

/-- A flasque module has a flasque underlying abelian sheaf. -/
theorem IsFlasqueModule.isFlasque_toSheaf {M : SheafOfModules.{u} R'} (h : IsFlasqueModule M) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R').obj M) where
  epi i := (AddCommGrpCat.epi_iff_surjective _).2 (h i.unop.le)

/-- A module with flasque underlying abelian sheaf is flasque. -/
theorem IsFlasqueModule.of_toSheaf {M : SheafOfModules.{u} R'}
    (h : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R').obj M)) : IsFlasqueModule M :=
  fun _ _ hVU ↦ (AddCommGrpCat.epi_iff_surjective _).1 (h.epi (homOfLE hVU).op)

/-- The underlying abelian sheaves of a short exact sequence of sheaves of modules form a short
exact sequence. -/
theorem shortExact_map_toSheaf {S : ShortComplex (SheafOfModules.{u} R')} (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf R')).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((SheafOfModules.toSheaf R').map S.f))
      epi_g := AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map R' S.g (hg := hS.epi_g) }

/-- Flasque modules are adapted to direct image. -/
theorem isAcyclicClass_pushforward :
    (SheafOfModules.pushforward.{u} φ).IsAcyclicClass IsFlasqueModule where
  of_isZero {M} hM U V h s := by
    refine ⟨0, ?_⟩
    have h1 : (𝟙 M : M ⟶ M).val.app (op V) s = (0 : M ⟶ M).val.app (op V) s := by
      rw [hM.eq_of_src (𝟙 M) 0]
    rw [map_zero]
    exact h1.symm
  of_injective I _ U V h :=
    AlgebraicGeometry.Scheme.Modules.surjective_map_of_injective I (homOfLE h)
  of_iso {M N} e hM U V h s := by
    obtain ⟨t, ht⟩ := hM h (e.inv.val.app (op V) s)
    refine ⟨e.hom.val.app (op U) t, ?_⟩
    rw [← PresheafOfModules.naturality_apply, ht]
    change (e.inv ≫ e.hom).val.app (op V) s = s
    rw [e.inv_hom_id]
    rfl
  biprod {M N} hM hN U V h s := by
    obtain ⟨x, hx⟩ := hM h ((biprod.fst : M ⊞ N ⟶ M).val.app (op V) s)
    obtain ⟨y, hy⟩ := hN h ((biprod.snd : M ⊞ N ⟶ N).val.app (op V) s)
    refine ⟨(biprod.inl : M ⟶ M ⊞ N).val.app (op U) x +
      (biprod.inr : N ⟶ M ⊞ N).val.app (op U) y, ?_⟩
    rw [map_add]
    refine (congrArg₂ (· + ·)
      (PresheafOfModules.naturality_apply (biprod.inl : M ⟶ M ⊞ N).val (homOfLE h).op x).symm
      (PresheafOfModules.naturality_apply (biprod.inr : N ⟶ M ⊞ N).val (homOfLE h).op y).symm).trans
      ?_
    change (biprod.inl : M ⟶ M ⊞ N).val.app (op V) (M.val.map (homOfLE h).op x) +
      (biprod.inr : N ⟶ M ⊞ N).val.app (op V) (N.val.map (homOfLE h).op y) = s
    rw [hx, hy]
    change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
      M ⊞ N ⟶ M ⊞ N).val.app (op V) s = s
    rw [biprod.total]
    rfl
  epi_map {S} hS h := by
    have hS' := shortExact_map_toSheaf hS
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R')).X₁ := h.isFlasque_toSheaf
    refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
    let g := (SheafOfModules.toSheaf R).map ((SheafOfModules.pushforward φ).map S.g)
    have : ∀ V, Epi (g.hom.app V) := fun V ↦
      TopCat.Sheaf.IsFlasque.epi_of_shortExact hS' (U := (Opens.map f).obj V.unop)
    have : Epi g.hom := NatTrans.epi_of_epi_app _
    exact (sheafToPresheaf _ _).epi_of_epi_map this
  of_shortExact {S} hS h₁ h₂ := by
    have hS' := shortExact_map_toSheaf hS
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R')).X₁ := h₁.isFlasque_toSheaf
    have : TopCat.Sheaf.IsFlasque (S.map (SheafOfModules.toSheaf R')).X₂ := h₂.isFlasque_toSheaf
    exact .of_toSheaf (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS')

end ClassicalLanglands
