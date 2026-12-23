/-
Fine arrows under the start of an inert edge that use only the members it keeps.
-/
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.InertSlices

/-!
# Members kept by an inert edge

Let `τ` have inert index.  An arrow out of the start of `τ` uses only the members that `τ` keeps
exactly when its index factors through that of `τ`, and the fine ones among these are those that
come from fine arrows out of the end.

## Main results

* `FieldTheoryResults.DefectTriple.InertSlices.factors_of_usesOnly`.
* `FieldTheoryResults.DefectTriple.InertSlices.preimage_fineUsing`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.InertSlices

open Squares (cells cellsMap vertexMap)
open InertCylinders (Factors edgeAt)

variable {D : SSet.{u}} {t : D ⟶ NFin.{u}} {τ : (Δ[1] : SSet.{u}) ⟶ D}

variable (t τ) in
/-- The members that an edge does not send to the base point. -/
abbrev keptMembers : Set ℕ :=
  {m | ∃ i : Fin ((baseChain t τ).obj 0).card, (i : ℕ) = m ∧ (baseChain t τ).hom i ≠ none}

/-- An inert map of pointed sets is an epimorphism. -/
theorem epi_of_isInert {a b : FinPtd.{u}} {f : a ⟶ b} (hf : FinPtd.IsInert f) : Epi f where
  left_cancellation g g' h := funext fun j => by
    obtain ⟨i, hi, -⟩ := hf j
    have h' : (f i).bind g = (f i).bind g' := congrFun h i
    rwa [hi] at h'

/-- The index of an arrow out of the start of `τ` starts where that of `τ` starts. -/
theorem exists_chain_eq (c : (cells (𝟙 D) (vertexMap (0 : Fin 2) ≫ τ)) _⦋0⦌) :
    ∃ (y : FinPtd.{u}) (f : (baseChain t τ).obj 0 ⟶ y),
      ArrowLabels.chain t c = ComposableArrows.mk₁ f := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (SSet.yonedaEquiv.symm c)
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  let t' : D ⟶ nerve FinPtd.{u} := t
  have hc : ArrowLabels.chain t c = edgeAt (G ≫ t') (stdSimplex.obj₀Equiv.symm 0, z) := by
    rw [show c = (altSlice.lift G v h₀ h₁).app _ z by
      rw [hG]
      exact (yonedaEquiv_symm_app_id c).symm]
    refine (congrArg (t'.app _) (legEdge_lift _ _ _ _ _ _)).trans ?_
    exact (SSet.yonedaEquiv_comp _ t').symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  have h₀' : ι₀ ≫ G ≫ t' =
      fst _ _ ≫ SSet.const (nerveEquiv.symm ((baseChain t τ).obj 0)) := by
    rw [reassoc_of% h₀]
    exact congrArg (fst _ _ ≫ ·) vertexMap_zero_comp
  exact ⟨_, _, hc.trans (InertCylinders.mk₁_componentEdge h₀' rfl _).symm⟩

/-- A map out of the source of an inert map that uses only what it keeps factors through it. -/
theorem exists_comp_eq {a b y : FinPtd.{u}} {φ : a ⟶ b} (hφ : FinPtd.IsInert φ) (f : a ⟶ y)
    (hf : ∀ i, φ i = none → f i = none) : ∃ g : b ⟶ y, φ ≫ g = f := by
  choose pre hpre hu using hφ
  refine ⟨fun j => f (pre j), funext fun i => ?_⟩
  change (φ i).bind _ = f i
  cases h : φ i with
  | none => exact (hf i h).symm
  | some j => exact congrArg f (hu j i h).symm

/-- Composing with an inert map keeps and reflects fineness. -/
theorem fine_comp_iff {a b y : FinPtd.{u}} {φ : a ⟶ b} (hφ : FinPtd.IsInert φ) (g : b ⟶ y) :
    (∀ i j : Fin a.card, (φ ≫ g) i = (φ ≫ g) j → (φ ≫ g) i ≠ none → i = j) ↔
      ∀ i j : Fin b.card, g i = g j → g i ≠ none → i = j := by
  constructor
  · intro h i j e hi
    obtain ⟨i', hi', -⟩ := hφ i
    obtain ⟨j', hj', -⟩ := hφ j
    have h' := h i' j' (show (φ i').bind g = (φ j').bind g by rw [hi', hj']; exact e)
      (show (φ i').bind g ≠ none by rw [hi']; exact hi)
    subst h'
    exact Option.some.inj (hi'.symm.trans hj')
  · intro h i j (e : (φ i).bind g = (φ j).bind g) (hi : (φ i).bind g ≠ none)
    cases hi' : φ i with
    | none => exact absurd (by rw [hi']; rfl) hi
    | some i' =>
      cases hj' : φ j with
      | none => exact absurd (e.trans (by rw [hj']; rfl)) hi
      | some j' =>
        rw [hi', hj'] at e
        rw [hi'] at hi
        obtain rfl : i' = j' := h i' j' e hi
        exact (hφ i').unique hi' hj'

/-- An arrow that uses only the kept members has index through that of `τ`. -/
theorem factors_of_usesOnly (hφ : FinPtd.IsInert (baseChain t τ).hom)
    (c : (cells (𝟙 D) (vertexMap (0 : Fin 2) ≫ τ)) _⦋0⦌)
    (hc : ArrowLabels.UsesOnly t (keptMembers t τ) c) :
    Factors (baseChain t τ) (ArrowLabels.chain t c) := by
  obtain ⟨y, f, hf⟩ := exists_chain_eq (t := t) c
  revert hc
  simp only [ArrowLabels.UsesOnly, ArrowLabels.index]
  rw [hf]
  intro hc
  obtain ⟨g, hg⟩ := exists_comp_eq hφ f fun i hi => hc i fun ⟨i', hi', hn⟩ =>
    hn ((congrArg _ (Fin.ext hi' : i' = i)).trans hi)
  exact ⟨y, g, congrArg ComposableArrows.mk₁ hg.symm⟩

/-- **The fine arrows that use only the kept members come from the fine arrows out of the end.** -/
theorem preimage_fineUsing (hφ : FinPtd.IsInert (baseChain t τ).hom) :
    (ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) (keptMembers t τ)).preimage
        (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) =
      (ArrowLabels.fineUsing t (vertexMap (1 : Fin 2) ≫ τ) Set.univ).preimage
        (cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl) := by
  have key : ∀ x : (cells (𝟙 D) τ) _⦋0⦌,
      (ArrowLabels.IsFine t ((cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl).app _ x) ∧
        ArrowLabels.UsesOnly t (keptMembers t τ)
          ((cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl).app _ x)) ↔
      ArrowLabels.IsFine t ((cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl).app _ x) ∧
        ArrowLabels.UsesOnly t Set.univ
          ((cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl).app _ x) := fun x => by
    obtain ⟨y, g, h₁, h₀⟩ := exists_chain_cellsMap (t := t) x
    simp only [ArrowLabels.IsFine, ArrowLabels.UsesOnly, ArrowLabels.index]
    rw [h₀, h₁]
    refine ⟨fun h => ⟨(fine_comp_iff hφ g).1 h.1, fun i hi => absurd (Set.mem_univ _) hi⟩,
      fun h => ⟨(fine_comp_iff hφ g).2 h.1, fun i hi => ?_⟩⟩
    change ((baseChain t τ).hom i).bind g = none
    rw [show (baseChain t τ).hom i = none from by_contra fun hn => hi ⟨i, rfl, hn⟩]
    rfl
  ext d x
  refine forall_congr' fun i => ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact key _

end FieldTheoryResults.DefectTriple.InertSlices

end
