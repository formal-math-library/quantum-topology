/-
Maps of values of a factorization algebra on the line that are equivalences away from cuts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.ColimitComparison
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.Lemmas.Checks.PointedMorita.Proofs.CutColimits
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# Equivalences away from cuts

The value of a factorization algebra at an open subset of the line is the colimit of the values at
its complements of cuts.  So the map of values of two open subsets, one in the other, is an
equivalence as soon as the maps are for their complements of cuts.

## Main results

* `FactorizationHomology.isInvertibleEdge_of_cutOpen`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

section

variable {U V : Opens ℝ} (x : ℕ → ℝ)

/-- The complements of cuts in an open subset. -/
def cutOpens (U : Opens ℝ) : CutSetᵒᵖ ⥤ Opens ℝ where
  obj K := cutOpen U x K.unop
  map f := homOfLE (cutOpen_anti U x (leOfHom f.unop))

/-- An open subset as a cocone over its complements of cuts. -/
def cutCocone (U : Opens ℝ) : Cocone (cutOpens x U) where
  pt := U
  ι := { app := fun K => homOfLE (cutOpen_le U x K.unop) }

/-- Its inclusions are the ones of the families with one member. -/
theorem nerveCocone_cutCocone (U : Opens ℝ) :
    nerveCocone (cutCocone x U) ≫ nerveMap OpenFam.single = nerveHomotopy (cutTop U x) :=
  (nerveCocone_comp_nerveMap _ _).trans rfl

/-- The inclusions of the complements of cuts in those of a larger open subset. -/
def cutOpensMap (h : U ≤ V) : cutOpens x U ⟶ cutOpens x V where
  app K := homOfLE (cutOpen_mono x h K.unop)

/-- The inclusions of an open subset and of its complements of cuts in a larger one. -/
def cutSquare (h : U ≤ V) : transformationFunctor (cutCocone x U).ι ⟶
    transformationFunctor (cutCocone x V).ι :=
  Functor.uncurry.map (ComposableArrows.homMk₁ (cutOpensMap x h)
    ((Functor.const CutSetᵒᵖ).map (homOfLE h)) rfl)

/-- The cocones of the complements of cuts, with the map between them. -/
def cutCylinder (h : U ≤ V) : (nerve CutSetᵒᵖ ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve (Opens ℝ) :=
  prismMap CutSetᵒᵖ 1 ▷ Δ[1] ≫ nerveHomotopy (cutSquare x h)

variable (h : U ≤ V)

/-- It starts at the cocone of the smaller open subset. -/
theorem ι₀_cutCylinder : ι₀ ≫ cutCylinder x h = nerveCocone (cutCocone x U) := by
  rw [cutCylinder, ι₀_comp_assoc, ι₀_nerveHomotopy]
  rfl

/-- It ends at the cocone of the larger open subset. -/
theorem ι₁_cutCylinder : ι₁ ≫ cutCylinder x h = nerveCocone (cutCocone x V) := by
  rw [cutCylinder, ι₁_comp_assoc, ι₁_nerveHomotopy]
  rfl

/-- On the diagrams it is given by the inclusions of the complements of cuts. -/
theorem ι₀_whiskerRight_cutCylinder :
    ι₀ ▷ Δ[1] ≫ cutCylinder x h = nerveHomotopy (cutOpensMap x h) := by
  have e : (ι₀ : nerve CutSetᵒᵖ ⟶ _) ≫ prismMap _ 1 = nerveMap (Prod.sectR (0 : Fin 2) _) := by
    ext n σ
    rfl
  rw [cutCylinder, ← comp_whiskerRight_assoc, e, whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-- At the vertices it is the inclusion of the one open subset in the other. -/
theorem ι₁_whiskerRight_cutCylinder : ι₁ ▷ Δ[1] ≫ cutCylinder x h =
    snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge := by
  have e : (ι₁ : nerve CutSetᵒᵖ ⟶ _) ≫ prismMap _ 1 = nerveMap (Prod.sectR (1 : Fin 2) _) := by
    ext n σ
    rfl
  rw [cutCylinder, ← comp_whiskerRight_assoc, e, whiskerRight_nerveMap_comp_nerveHomotopy]
  exact nerveHomotopy_const_map _

end

/-- **A map of values is an equivalence if it is one away from all cuts.** -/
theorem isInvertibleEdge_of_cutOpen {C : SymmetricMonoidalInfinityCategory.{0}} {m : ℕ}
    {s : ℝ → ℕ} {A : nerve (OpenFam ℝ) ⟶ C.total}
    (hA : IsConstructibleFactorizationAlgebra m s C A) {U V : Opens ℝ} (h : U ≤ V) {x : ℕ → ℝ}
    (hx : Function.Injective x)
    (H : ∀ K : CutSet, IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE (cutOpen_mono x h K))))))) :
    IsInvertibleEdge
      (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) := by
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration
  have hin := hp.1
  have : Quasicategory (underlying C.proj : SSet.{0}) := quasicategory_fibre C.proj _
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve FinPtd.{0}))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  obtain ⟨k₀, c₀, hk₀, hc₀, hl₀⟩ := exists_isColimitCocone_cutTop U hA hx
  obtain ⟨k₁, c₁, hk₁, hc₁, hl₁⟩ := exists_isColimitCocone_cutTop V hA hx
  let B : nerve (Opens ℝ) ⟶ (underlying C.proj : SSet.{0}) :=
    Subcomplex.lift (nerveMap OpenFam.single ≫ A) (range_le_fibre _ (NFin.pt 1) _ (by
      rw [Category.assoc, hA.2.1.1]
      rfl))
  have hB : B ≫ (underlying C.proj).ι = nerveMap OpenFam.single ≫ A := Subcomplex.lift_ι _ _
  have hE : ∀ {W W' : Opens ℝ} (f : W ⟶ W'), (B.app (op ⦋1⦌) (nerve.edgeMk f).edge).1 =
      A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map f)) := fun f =>
    congrArg (A.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl rfl)
  have e₀ : ι₀ ≫ cutCylinder x h ≫ B = k₀ := (cancel_mono (underlying C.proj).ι).1 (by
    rw [← Category.assoc, ι₀_cutCylinder, Category.assoc, hB, hk₀, ← nerveCocone_cutCocone,
      Category.assoc])
  have e₁ : ι₁ ≫ cutCylinder x h ≫ B = k₁ := (cancel_mono (underlying C.proj).ι).1 (by
    rw [← Category.assoc, ι₁_cutCylinder, Category.assoc, hB, hk₁, ← nerveCocone_cutCocone,
      Category.assoc])
  have b₀ : B.app (op ⦋0⦌) (nerveEquiv.symm U) = c₀ := Subtype.ext hc₀.symm
  have b₁ : B.app (op ⦋0⦌) (nerveEquiv.symm V) = c₁ := Subtype.ext hc₁.symm
  subst b₀ b₁
  have key := IsColimitCocone.isInvertibleEdge_of_transformation (cutCylinder x h ≫ B)
    (e₀ ▸ hl₀) (e₁ ▸ hl₁) ?_ ((nerve.edgeMk (homOfLE h)).map B) ?_
  · exact isInvertibleEdge_of_edge_eq
      (f := ((nerve.edgeMk (homOfLE h)).map B).map (underlying C.proj).ι) (hE (homOfLE h))
      (key.map _)
  · intro k
    obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
    have hK : SSet.yonedaEquiv (lift (const (nerveEquiv.symm K)) (𝟙 Δ[1]) ≫
        ι₀ ▷ Δ[1] ≫ cutCylinder x h ≫ B) =
          B.app (op ⦋1⦌) (nerve.edgeMk ((cutOpensMap x h).app K)).edge := by
      rw [← Category.assoc (ι₀ ▷ Δ[1]), ι₀_whiskerRight_cutCylinder, ← Category.assoc,
        SSet.yonedaEquiv_comp, component_nerveHomotopy]
      rfl
    rw [hK]
    refine hp.isInvertibleEdge_fibre _ (isCoCartesianEdge_of_isEquivalenceEdge hin ?_)
    rw [hE]
    exact (isInvertibleEdge_iff_isEquivalenceEdge _).1 (H K.unop)
  · rw [← Category.assoc, ι₁_whiskerRight_cutCylinder, Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl

end FactorizationHomology
