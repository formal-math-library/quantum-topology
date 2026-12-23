import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Moving
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid

/-!
# Moving star families to standard positions

A family whose patch covers all the region of the model of moving data over a simplex, with the
times, frames and labels of the data, is moved to the family of the data: its positions go to the
standard ones while intervals, times, frames and labels stay.  The moved points depend only on the
points, so families over the simplices of a simplicial set agreeing on faces are moved naturally.

## Main definitions

* `CobordismLow.Sites.IsModelPatch σ φ X`: the patch `φ` covers the region of the model of `X`.
* `CobordismLow.Sites.IsModelPatch.blended`: the moving families.
* `CobordismLow.Sites.blendSweep`: the deformation.

## Main results

* `CobordismLow.Sites.IsModelPatch.blended_zero`, `blended_one`, `blended_face`.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a b c : SimplexCategory} {ε : ℝ} {N N' : ℕ}

/-- A patch covers all the region of the model of data over the simplex of a family, with their
intervals, times, frames, labels and colour. -/
structure IsModelPatch (σ : StructuredFamily (fieldStructure labelType) m k a)
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ))
    (X : BirthData (Canon.TopologicalSimplex a.len) k m ε) : Prop where
  /-- The patch parametrises the family by the region of the model. -/
  isPatch : IsPatchOf σ.family.total univ
    {q | foldTimes ε X.profile q ∈ X.grid.span q.2} φ
  /-- The intervals are those of the data. -/
  grid : gridOf σ.family.intervals = X.grid
  /-- The times are those of the model. -/
  times : ∀ q, foldTimes ε X.profile q ∈ X.grid.span q.2 → (φ q).2 = foldTimes ε X.profile q
  /-- The frames and labels in the coordinates are those of the data. -/
  coords : ∀ q, foldTimes ε X.profile q ∈ X.grid.span q.2 →
    coordinateFrame σ φ q = X.frame q ∧ (coordinateValue σ φ q).2 = X.tag q
  /-- All points have the colour of the data. -/
  colour : ∀ γ, γ ≠ X.colour → σ.family.part γ = ∅

namespace IsModelPatch

variable {σ : StructuredFamily (fieldStructure labelType) m k a}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {X : BirthData (Canon.TopologicalSimplex a.len) k m ε} (h : IsModelPatch σ φ X)

/-- The patch of the family. -/
abbrev startPatches (_ : IsModelPatch σ φ X) : Patches (Canon.TopologicalSimplex a.len) 2 m :=
  coordinatePatches σ X.colour {q | foldTimes ε X.profile q ∈ X.grid.span q.2} φ

/-- The patch moving to standard positions. -/
abbrev movedPatches : Patches (Canon.TopologicalSimplex a.len × unitInterval) 2 m :=
  h.startPatches.moved fun _ q ↦ X.frame (q.1, q.2.1)

/-- The moving patch is placed. -/
theorem isPlaced : h.movedPatches.IsPlaced
    (X.grid.comap (⟨Prod.fst, continuous_fst⟩ :
      C(Canon.TopologicalSimplex a.len × unitInterval, Canon.TopologicalSimplex a.len))) := by
  have hA := h.isPatch.isPlaced_coordinatePatches (β := X.colour)
  rw [h.grid] at hA
  exact hA.moved (fun _ q hq ↦ (congrFun (h.times q hq) 0).trans (by simp [foldTimes]))
    (fun _ ↦ X.model.continuousOn_frame.comp (by fun_prop) fun _ hq ↦ hq)
    fun {_ q} hq ↦ X.model.frame_indep (q.1, q.2.1) hq

/-- The labels along the moving patch are continuous. -/
theorem continuousOn_tag (i : Fin h.movedPatches.num) :
    ContinuousOn
      (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len × unitInterval ↦ X.tag (q.1, q.2.1))
      (h.movedPatches.dom i) :=
  X.continuousOn_tag.comp (by fun_prop) fun _ hq ↦ hq

/-- The family moving to standard positions. -/
def blended (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)) :
    StructuredFamily (fieldStructure labelType) m k b :=
  h.isPlaced.labelled (tag := fun _ q ↦ X.tag (q.1, q.2.1)) h.continuousOn_tag w

/-- **It starts at the family.** -/
theorem blended_zero : h.blended ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = σ := by
  have hσ : DimensionOne.pullField (ContinuousMap.id _) σ = σ :=
    StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl rfl) fun _ _ _ ↦ rfl
  refine Eq.trans ?_ ((h.isPatch.labelled_coordinatePatches (β := X.colour) h.colour
    (ContinuousMap.id _)).trans hσ)
  have hA : h.startPatches.IsPlaced X.grid := h.grid ▸ h.isPatch.isPlaced_coordinatePatches
  refine (h.isPlaced.labelled_moved_zero h.continuousOn_tag (ContinuousMap.id _) hA
    h.isPatch.continuousOn_coordinateTag (fun _ u s hu ↦ ((h.coords (u, s) hu).1).symm)
    fun _ u s hu ↦ ((h.coords (u, s) hu).2).symm).trans ?_
  congr 1
  exact h.grid.symm

/-- **It ends at the family of the data.** -/
theorem blended_one : h.blended ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
    X.family (ContinuousMap.id _) := by
  refine h.isPlaced.labelled_moved_one h.continuousOn_tag _ X.model.isPlaced
    (fun _ ↦ X.continuousOn_tag) (Equiv.refl _) (fun i ↦ ?_) (fun _ _ _ ↦ Iff.rfl)
    (Fin.forall_fin_one.2 fun u s hu ↦ ?_) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  · exact (List.mem_singleton.1 (List.get_mem [X.colour] i) :)
  · exact congrArg (inclLinear 2 3 ⟨_, ·⟩) (h.times (u, s) hu).symm

/-- Families with agreeing data and points on a face are moved to the same families there. -/
theorem blended_face {σ' : StructuredFamily (fieldStructure labelType) m k c}
    {φ' : (Fin 2 → ℝ) × Canon.TopologicalSimplex c.len → (Fin N' → ℝ) × (Fin 2 → ℝ)}
    {X' : BirthData (Canon.TopologicalSimplex c.len) k m ε} (h' : IsModelPatch σ' φ' X')
    (f : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len))
    (hX : X'.Agrees (X.comap f))
    (hpoint : ∀ u s, foldTimes ε X'.profile (u, s) ∈ X'.grid.span s →
      inclLinear 2 N' (φ' (u, s)) = inclLinear 2 N (φ (u, f s)))
    (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex c.len × unitInterval)) :
    h'.blended w = h.blended ((f.prodMap (ContinuousMap.id unitInterval)).comp w) := by
  have hgrid : X.grid.comap f = X'.grid := hX.grid
  refine h.isPlaced.labelled_moved_congr h.continuousOn_tag h'.isPlaced h'.continuousOn_tag f w
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ hX.colour) (fun _ u s ↦ ?_) hgrid
    (fun _ u s hu ↦ (hpoint u s hu).symm) (fun _ u s _ hu ↦ (hX.coords u s hu).1)
    fun _ u s _ hu ↦ (hX.coords u s hu).2
  show foldTimes ε X.profile (u, f s) ∈ X.grid.span (f s) ↔
    foldTimes ε X'.profile (u, s) ∈ X'.grid.span s
  rw [← hX.foldTimes_eq u s, ← hgrid]
  exact Iff.rfl

end IsModelPatch

section Sweep

variable {d : Local.Index 2} {K : SSet.{0}} {τ : K ⟶ (fieldBord labelType).obj d}
  {Ns : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → ℕ}
  {φ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    (Fin 2 → ℝ) × Canon.TopologicalSimplex L.unop.len → (Fin (Ns x) → ℝ) × (Fin 2 → ℝ)}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → BirthData (Canon.TopologicalSimplex L.unop.len)
    (fun i ↦ (d.2.unop i).len) (Bridge.toCanonGamma.obj d.1).card ε}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsModelPatch (familyOf τ x) (φ x) (X x))
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    (X (K.map f x)).Agrees ((X x).comap (Canon.TopologicalSimplex.map f.unop)))
  (hpoint : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) u s,
    foldTimes ε (X (K.map f x)).profile (u, s) ∈ (X (K.map f x)).grid.span s →
      inclLinear 2 (Ns (K.map f x)) (φ (K.map f x) (u, s)) =
        inclLinear 2 (Ns x) (φ x (u, Canon.TopologicalSimplex.map f.unop s)))

/-- **The deformation to standard positions.** -/
def blendSweep : Sweep K ((fieldBord labelType).obj d) where
  value _ x b w := (h x).blended (b := ⦋b⦌) w
  map_value _ x b c α w :=
    ((h x).isPlaced.labelled_comp_map (h x).continuousOn_tag (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map _ _ f x b w :=
    (h x).blended_face (h (K.map f x)) (Canon.TopologicalSimplex.map f.unop) (hX f x)
      (hpoint f x) (b := ⦋b⦌) w

end Sweep

end CobordismLow.Sites
