import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheaves of vector spaces on a discrete space

On a discrete space the sections of a sheaf over an open set are the families of sections over its
points. So every sheaf of vector spaces on a discrete space is injective.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace ComplementaryLemmas.DiscreteSheaf

variable {Z : TopCat.{u}} [DiscreteTopology Z]

/-- The open set of one point of a discrete space. -/
def point (z : Z) : Opens Z := ⟨{z}, isOpen_discrete _⟩

theorem point_le {U : Opens Z} (z : U) : point z.1 ≤ U := Set.singleton_subset_iff.2 z.2

theorem le_iSup_point (U : Opens Z) : U ≤ ⨆ z : U, point z.1 := fun z hz =>
  Opens.mem_iSup.2 ⟨⟨z, hz⟩, rfl⟩

section Ring

variable {k : Type u} [Ring k] (F : TopCat.Sheaf (ModuleCat.{u} k) Z)

/-- Restriction of the sections over an open set to its points. -/
def restrict (U : Opens Z) : F.1.obj (op U) →ₗ[k] ∀ z : U, F.1.obj (op (point z.1)) :=
  LinearMap.pi fun z => (F.1.map (homOfLE (point_le z)).op).hom

theorem restrict_bijective (U : Opens Z) : Function.Bijective (restrict F U) := by
  refine ⟨fun s t h => F.eq_of_locally_eq' (fun z : U => point z.1) U
    (fun z => homOfLE (point_le z)) (le_iSup_point U) s t fun z => congrFun h z, fun s => ?_⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' (fun z : U => point z.1) U
    (fun z => homOfLE (point_le z)) (le_iSup_point U) s fun z w => by
      obtain rfl | h := eq_or_ne z w
      · rfl
      · have hzw : point z.1 ⊓ point w.1 = ⊥ := Opens.ext <|
          (Set.disjoint_singleton.2 (Subtype.coe_injective.ne h)).inter_eq
        have := ModuleCat.subsingleton_of_isZero ((isZero_zero _).of_iso
          (HasZeroObject.zeroIsoIsTerminal (F.isTerminalOfEqEmpty hzw)).symm)
        exact Subsingleton.elim _ _
  exact ⟨t, funext ht⟩

/-- The sections of a sheaf over an open set of a discrete space are the families of sections over
its points. -/
def sectionsEquiv (U : Opens Z) : F.1.obj (op U) ≃ₗ[k] ∀ z : U, F.1.obj (op (point z.1)) :=
  LinearEquiv.ofBijective (restrict F U) (restrict_bijective F U)

theorem map_sectionsEquiv_symm {U : Opens Z} (s : ∀ z : U, F.1.obj (op (point z.1))) (z : U) :
    F.1.map (homOfLE (point_le z)).op ((sectionsEquiv F U).symm s) = s z :=
  congrFun ((sectionsEquiv F U).apply_symm_apply s) z

variable {F} {G : TopCat.Sheaf (ModuleCat.{u} k) Z}

/-- A family of linear maps between the sections over the points is a map of sheaves. -/
def ofPoints (g : ∀ z, G.1.obj (op (point z)) ⟶ F.1.obj (op (point z))) : G ⟶ F :=
  ObjectProperty.homMk
  { app U := ModuleCat.ofHom ((sectionsEquiv F U.unop).symm.toLinearMap ∘ₗ
      LinearMap.pi fun z => (g z.1).hom ∘ₗ (G.1.map (homOfLE (point_le z)).op).hom)
    naturality U V i := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => (restrict_bijective F V.unop).1 ?_)
      funext z
      refine (map_sectionsEquiv_symm F _ z).trans ?_
      have hz : z.1 ∈ U.unop := i.unop.le z.2
      have h₁ : G.1.map (homOfLE (point_le z)).op (G.1.map i x) =
          G.1.map (homOfLE (point_le (⟨z.1, hz⟩ : U.unop))).op x := by
        rw [← ConcreteCategory.comp_apply, ← G.1.map_comp]
        rfl
      have h₂ (y : F.1.obj U) : F.1.map (homOfLE (point_le z)).op (F.1.map i y) =
          F.1.map (homOfLE (point_le (⟨z.1, hz⟩ : U.unop))).op y := by
        rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
        rfl
      let s (w : U.unop) : F.1.obj (op (point w.1)) :=
        g w.1 (G.1.map (homOfLE (point_le w)).op x)
      exact (congrArg (g z.1) h₁).trans
        ((h₂ ((sectionsEquiv F U.unop).symm s)).trans (map_sectionsEquiv_symm F s ⟨z.1, hz⟩)).symm }

theorem hom_ext {f f' : G ⟶ F} (h : ∀ z, f.1.app (op (point z)) = f'.1.app (op (point z))) :
    f = f' := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => (restrict_bijective F U.unop).1 (funext fun z => ?_))))
  have h₁ (f : G ⟶ F) : F.1.map (homOfLE (point_le z)).op (f.1.app U x) =
      f.1.app (op (point z.1)) (G.1.map (homOfLE (point_le z)).op x) :=
    (NatTrans.naturality_apply f.1 _ x).symm
  exact (h₁ f).trans ((congrArg (fun e => e.hom (G.1.map (homOfLE (point_le z)).op x))
    (h z.1)).trans (h₁ f').symm)

theorem ofPoints_app (g : ∀ z, G.1.obj (op (point z)) ⟶ F.1.obj (op (point z))) (z : Z) :
    (ofPoints g).1.app (op (point z)) = g z := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h (H : TopCat.Sheaf (ModuleCat.{u} k) Z) (y : H.1.obj (op (point z))) :
      H.1.map (homOfLE (point_le (⟨z, rfl⟩ : point z))).op y = y :=
    ConcreteCategory.congr_hom (H.1.map_id _) y
  exact (h F _).symm.trans ((map_sectionsEquiv_symm F _ (⟨z, rfl⟩ : point z)).trans
    (congrArg (g z) (h G x)))

end Ring

/-- Every sheaf of vector spaces on a discrete space is injective. -/
theorem injective {k : Type u} [Field k] (F : TopCat.Sheaf (ModuleCat.{u} k) Z) : Injective F where
  factors {A B} f i hm := by
    have hi (z : Z) : Function.Injective (i.1.app (op (point z))) := by
      have : Mono (C := Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} k)) i := hm
      have : Mono i.1 := presheaf_mono_of_mono ..
      exact (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i.1).1 this _)
    choose r hr using fun z => LinearMap.exists_leftInverse_of_injective
      (i.1.app (op (point z))).hom (LinearMap.ker_eq_bot.2 (hi z))
    refine ⟨ofPoints fun z => ModuleCat.ofHom (r z) ≫ f.1.app (op (point z)), hom_ext fun z => ?_⟩
    refine (congrArg (i.1.app (op (point z)) ≫ ·) (ofPoints_app _ z)).trans ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (f.1.app (op (point z))) (LinearMap.congr_fun (hr z) x)

end ComplementaryLemmas.DiscreteSheaf
