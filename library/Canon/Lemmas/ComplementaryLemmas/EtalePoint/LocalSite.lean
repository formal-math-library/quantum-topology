import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.LocalSite

/-!
# The étale site of a separably closed field
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComplementaryLemmas.EtalePoint

variable (Y : Scheme.{u}) (R : Type u) [Ring R]

/-- The global sections of the sheaves of modules. -/
abbrev sections : Sheaf Y.smallEtaleTopology (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 Y)))

/-- Global sections are those over the final object. -/
def isTerminal : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
  IsTerminal.ofUniqueHom (fun V ↦ MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    fun _ f ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).symm.trans (MorphismProperty.Over.w f))

variable {Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The étale site of the spectrum of a separably closed field is local. -/
theorem isLocalSite (e : Spec (.of Ω) ≅ Y) : Y.smallEtaleTopology.IsLocalSite where
  eq_top_of_mem S hS := by
    let Φ := Scheme.pointSmallEtale e.hom
    obtain ⟨V, g, hg, y, -⟩ :=
      Φ.jointly_surjective S hS (Φ.uniqueFiberObj _ terminalIsTerminal).default
    have hy : (e.inv ≫ y.left) ≫ V.hom = 𝟙 Y :=
      (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) (Over.w y)).trans e.inv_hom_id)
    let σ : Scheme.Etale.mk (𝟙 Y) ⟶ V := MorphismProperty.Over.homMk (e.inv ≫ y.left) hy
    let τ : (⊤_ Y.Etale) ⟶ Scheme.Etale.mk (𝟙 Y) :=
      MorphismProperty.Over.homMk (⊤_ Y.Etale).hom (Category.comp_id _)
    rw [← Sieve.id_mem_iff_eq_top, ← terminalIsTerminal.hom_ext (τ ≫ σ ≫ g) (𝟙 _)]
    exact S.downward_closed (S.downward_closed hg σ) τ

end ComplementaryLemmas.EtalePoint
