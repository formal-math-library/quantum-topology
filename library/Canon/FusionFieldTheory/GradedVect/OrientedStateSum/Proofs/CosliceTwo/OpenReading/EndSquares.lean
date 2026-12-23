/-
Paths of heads and homotopies between the paths of two heads.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFillers

/-!
# Paths of heads

A head joins the two ends of edges by paths which are constant on degenerate edges, these being a
trivial cofibration.  Heads of two spaces agree along a map of them up to homotopy relative to
their ends.  The paths at two vertices make paths of pairs.

## Main results

* `HigherCat.exists_headPath`: heads exist.
* `HigherCat.pairPaths`, `HigherCat.pairPaths_ev`: paths of pairs.
* `HigherCat.exists_headHomotopy`: **heads agree along maps up to homotopy.**
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {E₁ E₀ F₁ F₀ S W : SSet.{u}}

/-- A pair of families of paths as a family of paths of pairs. -/
abbrev pairPaths (θ : Fin 2 → (S ⟶ pathSpace F₀)) : S ⟶ pathSpace (F₀ ⊗ F₀) :=
  curry (lift (uncurry (θ 0)) (uncurry (θ 1)))

/-- Restrictions of pairs of paths. -/
theorem comp_pairPaths (e : W ⟶ S) (θ : Fin 2 → (S ⟶ pathSpace F₀)) :
    e ≫ pairPaths θ = pairPaths fun v ↦ e ≫ θ v := by
  rw [pairPaths, pairPaths, ← curry_natural_left, CartesianMonoidalCategory.comp_lift,
    ← uncurry_natural_left, ← uncurry_natural_left]

/-- The ends of pairs of paths. -/
theorem pairPaths_ev (θ : Fin 2 → (S ⟶ pathSpace F₀)) (i : Fin 2) :
    pairPaths θ ≫ pathSpace.ev (F₀ ⊗ F₀) i =
      lift (θ 0 ≫ pathSpace.ev F₀ i) (θ 1 ≫ pathSpace.ev F₀ i) := by
  simp only [pairPaths, pathSpace.comp_ev, uncurry_curry, CartesianMonoidalCategory.comp_lift]

/-- The two ends of the paths of a family. -/
theorem curry_pathEnds (h : (Δ[1] : SSet.{u}) ⊗ F₁ ⟶ F₀) :
    curry h ≫ pathEnds F₀ = lift (pathSpace.incl F₁ 0 ≫ h) (pathSpace.incl F₁ 1 ≫ h) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [pathEnds, pathSpace.comp_ev, uncurry_curry]

/-- A lift against the map to the point. -/
theorem exists_extension_tensor {A B K' K Z : SSet.{u}} [SSet.KanComplex Z] (j : A ⟶ B) [Mono j]
    (hj : IsWeakEquivalence j) (k : K' ⟶ K) [Mono k] (u : K ⊗ A ⟶ Z) (v : K' ⊗ B ⟶ Z)
    (huv : k ▷ A ≫ u = K' ◁ j ≫ v) : ∃ G : K ⊗ B ⟶ Z, K ◁ j ≫ G = u ∧ k ▷ B ≫ G = v := by
  obtain ⟨G, -, hu, hv⟩ := exists_lift_tensor_of_trivialCofibration (p := terminal.from Z) j hj k
    (terminal.from _) u v huv (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨G, hu, hv⟩

/-- **Heads exist**: maps of edges with one restriction to degenerate edges are joined by paths
which are constant there. -/
theorem exists_headPath [SSet.KanComplex F₀] (s : F₀ ⟶ F₁) [Mono s] (hs : IsWeakEquivalence s)
    (d : Fin 2 → (F₁ ⟶ F₀)) (hd : ∀ v, s ≫ d v = 𝟙 _) :
    ∃ h : (Δ[1] : SSet.{u}) ⊗ F₁ ⟶ F₀,
      (∀ v, pathSpace.incl F₁ v ≫ h = d v) ∧ (Δ[1] : SSet.{u}) ◁ s ≫ h = snd _ _ := by
  obtain ⟨h, hu, hv⟩ := exists_extension_tensor s hs
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (snd _ _) (boundaryOneTensorDesc (d 0) (d 1)) (by
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, hd, hd]
      simp [pathSpace.incl])
  refine ⟨h, fun v ↦ ?_, hu⟩
  fin_cases v
  exacts [(incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hv).1,
    (incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hv).2]

variable [SSet.KanComplex F₀] (sE : E₀ ⟶ E₁) [Mono sE] (sF : F₀ ⟶ F₁)
  (hsE : IsWeakEquivalence sE) {ψ₀ : E₀ ⟶ F₀} {ψ₁ : E₁ ⟶ F₁}
  (hψ : sE ≫ ψ₁ = ψ₀ ≫ sF) {dF : Fin 2 → (F₁ ⟶ F₀)} (hdF : ∀ v, sF ≫ dF v = 𝟙 _)
  {hE : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ E₀}
  (hEψ : ∀ v, pathSpace.incl E₁ v ≫ hE ≫ ψ₀ = ψ₁ ≫ dF v)
  (hEs : (Δ[1] : SSet.{u}) ◁ sE ≫ hE = snd _ _)

include hsE hψ hEψ hEs in
/-- **Heads agree along maps**: the paths of the head of the source, mapped, are homotopic to
those of a head of the target relative to their ends. -/
theorem exists_headHomotopy {h : (Δ[1] : SSet.{u}) ⊗ F₁ ⟶ F₀}
    (hh : ∀ v, pathSpace.incl F₁ v ≫ h = dF v) (hhs : (Δ[1] : SSet.{u}) ◁ sF ≫ h = snd _ _) :
    ∃ M : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ pathSpace F₀, pathSpace.incl E₁ 0 ≫ M = ψ₁ ≫ curry h ∧
      pathSpace.incl E₁ 1 ≫ M = curry (hE ≫ ψ₀) ∧
      M ≫ pathEnds F₀ = snd _ _ ≫ ψ₁ ≫ lift (dF 0) (dF 1) := by
  have hends : ∀ v, pathSpace.incl E₁ v ≫ (Δ[1] : SSet.{u}) ◁ ψ₁ ≫ h = ψ₁ ≫ dF v := fun v ↦ by
    rw [← hh v]
    simp only [← Category.assoc]
    refine congrArg (· ≫ h) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl, SSet.comp_const]
  obtain ⟨M, hM₀, hM₁, hM⟩ := exists_homotopy_rel_ends sE hsE (ψ₁ ≫ curry h) (curry (hE ≫ ψ₀))
    (by
      rw [← Category.assoc, hψ, ← curry_natural_left, ← curry_natural_left,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, hhs, ← Category.assoc, hEs]
      simp)
    (by
      rw [← curry_natural_left, curry_pathEnds, curry_pathEnds, hends, hends, hEψ, hEψ])
  refine ⟨M, hM₀, hM₁, hM.trans ?_⟩
  rw [Category.assoc, curry_pathEnds, hh, hh]

end HigherCat
