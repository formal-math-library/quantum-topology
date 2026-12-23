import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.FurtherNotions.LineAlgebras.Components

/-!
# Factorization algebras on the disks of the line

A locally constant factorization algebra on the line, read on the disks of the line, is an
`E₁`-algebra.

## Main results

* `Checks.LineAlgebras.isE1Algebra_lineOpens`: factorization algebras give `E₁`-algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite Set InfinityCat
open TopologicalSpace FactorizationHomology FactorizationHomology.IntervalOp FurtherNotions.LineAlgebras

noncomputable section

namespace Checks.LineAlgebras

/-- A disk of the line is open. -/
theorem isOpen_of_isDiscLike {U : Set ℝ} (hU : IsDiscLike univ U) : IsOpen U := by
  obtain ⟨O, hO, h⟩ := hU.exists_isOpen
  rwa [h, inter_univ]

/-- A disk of the line as an open subset of the space of dimension one. -/
def openSet {U : Set ℝ} (hU : IsDiscLike univ U) : Opens (ULift.{u} (Fin 1 → ℝ)) :=
  ⟨(fun x => x.down 0) ⁻¹' U, (isOpen_of_isDiscLike hU).preimage
    ((continuous_apply 0).comp continuous_uliftDown)⟩

/-- A family of disks of the line as a family of open subsets. -/
def toOpens : Fam.{u} (univ : Set ℝ) ⥤ OpenFam (ULift.{u + 1} (Fin 1 → ℝ)) where
  obj X := ⟨X.card, fun i => openSet (X.down.2 i).2⟩
  map f := ⟨f.down.1, fun a b h _ hx => f.down.2.2 a b h hx, fun a a' b h h' hne =>
    (f.down.2.1 a a' b h h' hne).preimage _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families of disks of the line among the families of open subsets. -/
def lineOpens : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶
    nerve (OpenFam (ULift.{u + 1} (Fin 1 → ℝ))) where
  app _ := ↾fun x => (x ⋙ toOpens :)
  naturality _ _ _ := rfl

/-- The edge of a morphism of families of disks is that of the morphism of families of opens. -/
theorem lineOpens_mk₁ {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y) :
    lineOpens.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f :) = ComposableArrows.mk₁ (toOpens.map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An interval of the line is a disk. -/
theorem nonempty_openSet_homeomorph {I : Set ℝ} (hI : IsBasic univ I) :
    Nonempty (openSet.{u} hI.isDiscLike ≃ₜ (Fin 1 → ℝ)) := by
  obtain ⟨hne, hc, ho⟩ := isBasic_univ_iff.1 hI
  obtain ⟨e⟩ := nonempty_homeomorph_real_of_ordConnected ho hc hne
  exact ⟨((((Homeomorph.ulift.trans (Homeomorph.funUnique (Fin 1) ℝ)).sets rfl).trans e).trans
    (Homeomorph.funUnique (Fin 1) ℝ).symm)⟩

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  {G : nerve (OpenFam (ULift.{u + 1} (Fin 1 → ℝ))) ⟶ C.total}

/-- A locally constant factorization algebra on the line, on its disks, is an `E₁`-algebra. -/
theorem isE1Algebra_lineOpens (hG : IsLocallyConstantFactorizationAlgebra 1 C G) :
    IsE1Algebra C.proj (lineOpens ≫ G) := by
  refine ⟨C.isSymmetricMonoidal, ⟨?_, fun e he => ?_⟩, fun U U' h => ?_⟩
  · rw [Category.assoc, hG.1.1.1]
    rfl
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (fun e => IsCoCartesianEdge C.proj (G.app _ e)) (lineOpens_mk₁ f)).mpr ?_
    refine FactorizationUnions.isCoCartesianEdge_app_of_unions hG.1 _ fun b x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (subset_pushMem_of_isCoCartesianEdge he b hx)
    exact ⟨i, hi, hxi⟩
  · have hin : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
    obtain ⟨k, I, I', hI, hd, hU, hU'⟩ := id h
    let F : OpenFam (ULift.{u + 1} (Fin 1 → ℝ)) := ⟨k, fun i => openSet (hI i).1.isDiscLike⟩
    let F' : OpenFam (ULift.{u + 1} (Fin 1 → ℝ)) := ⟨k, fun i => openSet (hI i).2.1.isDiscLike⟩
    let m : F ⟶ F' := ⟨some, fun a b hab x hx => by
        obtain rfl := Option.some_injective _ hab; exact (hI a).2.2.1 hx,
      fun a a' b hb hb' hne => absurd (Option.some_injective _ (hb.trans hb'.symm)) hne⟩
    let s : OpenFam.single.obj (openSet.{u + 1} h.isDiscLike_left) ⟶
        OpenFam.single.obj (openSet h.isDiscLike_right) :=
      OpenFam.single.map (homOfLE fun _ hx => h.subset hx)
    let a : F ⟶ OpenFam.single.obj (openSet h.isDiscLike_left) :=
      ⟨fun _ => some (0 : Fin 1), fun i _ _ x hx => hU.ge (mem_iUnion.2 ⟨i, hx⟩),
        fun i j _ _ _ hne => ((hd hne).mono (hI i).2.2.1 (hI j).2.2.1).preimage _⟩
    let a' : F' ⟶ OpenFam.single.obj (openSet h.isDiscLike_right) :=
      ⟨fun _ => some (0 : Fin 1), fun i _ _ x hx => hU'.ge (mem_iUnion.2 ⟨i, hx⟩),
        fun i j _ _ _ hne => (hd hne).preimage _⟩
    have hm : IsCoCartesianEdge C.proj (G.app (op ⦋1⦌) (ComposableArrows.mk₁ m)) :=
      isCoCartesianEdge_of_isInvertibleEdge (p := (C.proj : C.total ⟶ nerve FinPtd.{u + 1})) hin
        (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_app_of_members hG.1.1 m
          (Equiv.refl _) (fun _ => rfl) fun i => hG.2 _ _ _ (nonempty_openSet_homeomorph (hI i).1)
            (nonempty_openSet_homeomorph (hI i).2.1)))
    have ha : IsCoCartesianEdge C.proj (G.app (op ⦋1⦌) (ComposableArrows.mk₁ a)) :=
      FactorizationUnions.isCoCartesianEdge_app_of_unions hG.1 a fun b x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.le hx)
        exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩
    have ha' : IsCoCartesianEdge C.proj (G.app (op ⦋1⦌) (ComposableArrows.mk₁ a')) :=
      FactorizationUnions.isCoCartesianEdge_app_of_unions hG.1 a' fun b x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hU'.le hx)
        exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩
    have hδ {A B D : OpenFam (ULift.{u + 1} (Fin 1 → ℝ))} (f : A ⟶ B) (g : B ⟶ D) :
        C.total.δ 2 (G.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
            G.app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
          C.total.δ 0 (G.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
            G.app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
          C.total.δ 1 (G.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
            G.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
      ⟨(δ_naturality_apply G (n := 1) 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g)),
        (δ_naturality_apply G (n := 1) 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g)),
        (δ_naturality_apply G (n := 1) 1 _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))⟩
    have hma := IsCoCartesianEdge.comp_triangle (q := (C.proj : C.total ⟶ nerve FinPtd.{u + 1}))
      hin (G.app (op ⦋2⦌) (ComposableArrows.mk₂ m a')) ((hδ m a').1 ▸ hm) ((hδ m a').2.1 ▸ ha')
    have hs := IsCoCartesianEdge.of_triangle (q := (C.proj : C.total ⟶ nerve FinPtd.{u + 1}))
      hin (G.app (op ⦋2⦌) (ComposableArrows.mk₂ a s)) ((hδ a s).1 ▸ ha)
      ((hδ a s).2.2 ▸ (hδ m a').2.2 ▸ hma)
    rw [(hδ a s).2.1] at hs
    have hb : C.proj.app (op ⦋1⦌) (G.app (op ⦋1⦌) (ComposableArrows.mk₁ s)) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
      (proj_app_app hG.1.1.1 _).trans (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    have := IsCoCartesianEdge.isInvertibleEdge_of_base hin (Edge.mk' _) hs
      ((congrArg NFin.{u + 1}.IsInvertibleEdge hb).mpr (isInvertibleEdge_nerve_mk₁ (𝟙 _)))
    refine (isInvertibleEdge_iff_edge _).2 ?_
    exact (congrArg C.total.IsInvertibleEdge (congrArg (G.app _) (lineOpens_mk₁ _))).mpr this

end Checks.LineAlgebras
