/-
The values of locally constant algebras on the components of disks.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.InertComponents
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.FurtherNotions.LineAlgebras.Components

/-!
# The values of locally constant algebras on components

A disk of an interval `J` is the disjoint union of its components, so the value of a locally
constant algebra there is the tensor product of its values on the components.  Conversely a map on
families of basic intervals that sends inert morphisms to coCartesian edges, pushed forward from
components to disks, is a locally constant algebra.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.componentsMap`: the components of families of disks.
* `ComparisonTheorems.IntervalAlgebra.areNaturallyEquivalentOver_of_discs`
* `ComparisonTheorems.IntervalAlgebra.SendsInert`, with `isSymMonFunctor_end`, `isLocallyConstant_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL.Operators IntervalFam

section Maps

variable (J : Set ℝ)

/-- The components of families of disks. -/
def componentsMap : (IntervalOp.{u} J).1 ⟶ nerve (IntervalFam.{u} J) where
  app _ := ↾fun X => ((components J).mapComposableArrows _).obj X

/-- The components of a family of basic intervals are its members. -/
@[reassoc]
theorem discs_comp_componentsMap : discs.{u} J ≫ componentsMap J = 𝟙 _ := by
  ext m x
  exact congrArg (fun F : IntervalFam.{u} J ⥤ IntervalFam.{u} J =>
    (show ComposableArrows (IntervalFam.{u} J) _ from x) ⋙ F) (toFam_comp_components J)

/-- The inclusion of the components is the identity for families of basic intervals. -/
theorem discs_whiskerRight_nerveHomotopy_counit :
    discs.{u} J ▷ Δ[1] ≫ nerveHomotopy (counit J) = fst _ _ ≫ discs J := by
  have hid : ∀ {X Y : Fam.{u} J} (h : X = Y),
      ComposableArrows.mk₁ (eqToHom h) = ComposableArrows.mk₁ (𝟙 Y) := by
    rintro X _ rfl
    rfl
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · exact (congrArg (discs J ≫ ·) (ι₀_nerveHomotopy (counit J))).trans
      (discs_comp_componentsMap_assoc J (discs J))
  · exact congrArg (discs J ≫ ·) (ι₁_nerveHomotopy (counit J))
  · obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective x
    refine (component_eq_app_σ (nerveHomotopy (counit.{u} J)) (nerveEquiv.symm
      ((toFam J).obj S))).symm.trans ((component_nerveHomotopy (counit J) _).trans ?_)
    refine (congrArg ComposableArrows.mk₁ (ofComponents_toFam S)).trans
      ((hid _).trans (ComposableArrows.ext₁ rfl rfl ?_))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Maps

variable {J : Set ℝ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The inclusion of the components is coCartesian. -/
theorem isCoCartesianEdge_ofComponents (X : Fam.{u} J) :
    IsCoCartesianEdge (IntervalOp J).2 (ComposableArrows.mk₁ (ofComponents X)) := by
  refine Fam.isCoCartesianEdge_of_mem_eq _ fun j => subset_antisymm (fun x hx => ?_)
    (iUnion₂_subset fun a ha => (ofComponents X).down.2.2 a j ha)
  obtain ⟨a, ha, hxa⟩ := (isDecomposition_ofComponents X).exists_mem j x hx
  exact mem_iUnion₂.2 ⟨a, ha, hxa⟩

/-- A locally constant algebra sends the inclusions of components to coCartesian edges. -/
theorem isCoCartesianEdge_component_counit {T : (IntervalOp.{u} J).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp J).2 q T) (x : (IntervalOp.{u} J).1 _⦋0⦌) :
    IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveHomotopy (counit J) ≫ T)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  exact (congrArg (IsCoCartesianEdge q) (congrArg (T.app _)
    (component_nerveHomotopy (counit J) X))).mpr (hT.2 _ (isCoCartesianEdge_ofComponents X))

/-- **Symmetric monoidal functors on the disks of `J` that agree on the families of basic intervals
are equivalent.** -/
theorem areNaturallyEquivalentOver_of_discs (hq : IsCoCartesianFibration q)
    {T T' : (IntervalOp.{u} J).1 ⟶ V} (hT : IsSymMonFunctor (IntervalOp J).2 q T)
    (hT' : IsSymMonFunctor (IntervalOp J).2 q T')
    (h : AreNaturallyEquivalentOver q (discs J ≫ T) (discs J ≫ T')) :
    AreNaturallyEquivalentOver q T T' := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have h₀ : ∀ T : (IntervalOp.{u} J).1 ⟶ V,
      ι₀ ≫ nerveHomotopy (counit J) ≫ T = componentsMap J ≫ discs J ≫ T :=
    fun T => (ι₀_nerveHomotopy_assoc (counit J) T).trans rfl
  have h₁ : ∀ T : (IntervalOp.{u} J).1 ⟶ V, ι₁ ≫ nerveHomotopy (counit J) ≫ T = T :=
    fun T => (ι₁_nerveHomotopy_assoc (counit J) T).trans (Category.id_comp T)
  have := hq.areNaturallyEquivalentOver_ends (nerveHomotopy (counit J) ≫ T)
    (nerveHomotopy (counit J) ≫ T')
    (congrArg (nerveHomotopy (counit J) ≫ ·) (hT.1.trans hT'.1.symm))
    (isCoCartesianEdge_component_counit hT) (isCoCartesianEdge_component_counit hT')
    (by rw [h₀, h₀]; exact CatTransfer.areNaturallyEquivalentOver_comp_left (componentsMap J) h)
  rwa [h₁, h₁] at this

/-- A map on families of basic intervals *sends inert morphisms to coCartesian edges*. -/
def SendsInert (q : V ⟶ NFin.{u + 1}) (F : nerve (IntervalFam.{u} J) ⟶ V) : Prop :=
  ∀ {X Y : IntervalFam.{u} J} (f : X ⟶ Y), IsInert f.1 →
    IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ f))

section End

variable {F : nerve (IntervalFam.{u} J) ⟶ V} {L : (IntervalOp.{u} J).1 ⊗ Δ[1] ⟶ V}

/-- The end of the push-forward sends a morphism that is inert on components to a coCartesian
edge. -/
theorem isCoCartesianEdge_end (hq : InnerFibration q) (hF : SendsInert q F)
    (hL₀ : ι₀ ≫ L = componentsMap J ≫ F)
    (hL : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ L)))
    {X Y : Fam.{u} J} (f : X ⟶ Y) (hf : IsInert (mapComponents f).1) :
    IsCoCartesianEdge q ((ι₁ ≫ L).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  refine isCoCartesianEdge_app_end hq L (ComposableArrows.mk₁ f :) ?_ hL
  rw [hL₀]
  have h : (componentsMap J).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (mapComponents f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun e => IsCoCartesianEdge q (F.app (op ⦋1⦌) e)) h).mpr (hF _ hf)

variable (hq : IsCoCartesianFibration q) (hF : SendsInert q F) (hL₀ : ι₀ ≫ L = componentsMap J ≫ F)
  (hLq : L ≫ q = nerveHomotopy (counit J) ≫ (IntervalOp J).2)
  (hL : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ L)))

include hq hF hL₀ hLq hL

/-- The end of the push-forward is symmetric monoidal. -/
theorem isSymMonFunctor_end : IsSymMonFunctor (IntervalOp J).2 q (ι₁ ≫ L) := by
  refine ⟨(Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hLq).trans
    (ι₁_nerveHomotopy_assoc (counit J) _)), fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_end hq.1 hF hL₀ hL f (isInert_mapComponents_of_subset f
    (FurtherNotions.LineAlgebras.subset_pushMem_of_isCoCartesianEdge he))

/-- The end of the push-forward is locally constant. -/
theorem isLocallyConstant_end : IsLocallyConstant J (ι₁ ≫ L) := fun U U' h => by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hin := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hin _
    (isCoCartesianEdge_end hin hF hL₀ hL _ (isInert_mapComponents_of_isIsotopyEquivalence h)) ?_)
  have hb : q.app _ ((ι₁ ≫ L).app _ (inclEdge h.isDiscLike_left h.isDiscLike_right
      h.subset).edge) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (isSymMonFunctor_end hq hF hL₀ hLq hL).1 _) _).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact (congrArg NFin.{u + 1}.IsInvertibleEdge hb).mpr (isInvertibleEdge_nerve_mk₁ (𝟙 _))

end End

end ComparisonTheorems.IntervalAlgebra

end
