/-
Symmetries of drawn subdivisions.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Canon.Lemmas.Combinatorics.FinePattern.Symmetry

/-!
# Symmetries of drawings

A permutation of the vertices of a complex acts on weights.  If a drawing turns it into a map of
the space, the drawing of the fine subdivision turns the induced permutation of nodes into the
same map, as the linear extension commutes with both.

## Main results

* `FinePattern.fineWeights_comp_symm`: linear extension commutes with a symmetry.
* `FinePattern.Drawing.subdivide_map_comp_symm`: so does the drawing of the subdivision.
* `FinePattern.Drawing.image_cell_of_map_comp_symm`: so it moves cells.

This file contains auxiliary lemmas only.
-/

universe u

noncomputable section

open Set

namespace FinePattern

variable {V : Type u}

/-- A moved weight is on the moved simplex. -/
theorem comp_symm_mem_weights [DecidableEq V] (φ : Equiv.Perm V) {t : Finset V} {x : V → ℝ}
    (hx : x ∈ weights t) : x ∘ φ.symm ∈ weights (t.image φ) :=
  ⟨fun _ => hx.1 _, fun v hv => hx.2.1 _ fun h => hv (Finset.mem_image.2 ⟨_, h, by simp⟩), by
    rw [Finset.sum_image φ.injective.injOn]
    simpa using hx.2.2⟩

/-- A moved weight of a vertex is that of the moved vertex. -/
theorem single_comp_symm [DecidableEq V] (φ : Equiv.Perm V) (v : V) :
    (Pi.single v 1 : V → ℝ) ∘ φ.symm = Pi.single (φ v) 1 := by
  funext w
  simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

variable [DecidableEq V]

theorem nodeWeight_map (φ : Equiv.Perm V) (n : Node V) (v : V) :
    nodeWeight (n.map φ) v = nodeWeight n (φ.symm v) := by
  cases n with
  | old a => simp [nodeWeight, Node.map, Equiv.symm_apply_eq]
  | mid e =>
    simp only [nodeWeight, Node.map, Finset.mem_image]
    refine if_congr ⟨fun ⟨a, ha, e'⟩ => by simpa [← e'] using ha,
      fun h => ⟨_, h, φ.apply_symm_apply v⟩⟩ rfl rfl
  | inner t a =>
    simp only [nodeWeight, Node.map, Finset.mem_image]
    refine if_congr (by rw [Equiv.symm_apply_eq]) rfl (if_congr
      ⟨fun ⟨a, ha, e'⟩ => by simpa [← e'] using ha, fun h => ⟨_, h, φ.apply_symm_apply v⟩⟩
      rfl rfl)

variable {K : Set (Finset V)}

/-- **Linear extension commutes with a symmetry.** -/
theorem fineWeights_comp_symm (φ : Equiv.Perm V) (ψ : Equiv.Perm (FineVertex K))
    (hψ : ∀ n, (ψ n).1 = n.1.map φ) (x : FineVertex K → ℝ) :
    fineWeights (x ∘ ψ.symm) = fineWeights x ∘ φ.symm := by
  funext v
  refine (finsum_comp_equiv ψ).symm.trans (finsum_congr fun n => ?_)
  simp [hψ, nodeWeight_map]

namespace Drawing

variable {W : Type*} [TopologicalSpace W] (D : Drawing K W)

/-- **The drawing of the subdivision commutes with a symmetry** if the drawing does. -/
theorem subdivide_map_comp_symm (φ : Equiv.Perm V) (ψ : Equiv.Perm (FineVertex K))
    (hψ : ∀ n, (ψ n).1 = n.1.map φ) {h : W → W}
    (hD : ∀ x ∈ body K, D.map (x ∘ φ.symm) = h (D.map x)) {x : FineVertex K → ℝ}
    (hx : x ∈ body (cliques (fineGraph K))) :
    D.subdivide.map (x ∘ ψ.symm) = h (D.subdivide.map x) := by
  show D.map (fineWeights (x ∘ ψ.symm)) = h (D.map (fineWeights x))
  rw [fineWeights_comp_symm φ ψ hψ]
  exact hD _ (mapsTo_fineWeights_body hx)

/-- A drawing that commutes with a symmetry moves cells. -/
theorem image_cell_of_map_comp_symm (φ : Equiv.Perm V) {h : W → W}
    (hD : ∀ x ∈ body K, D.map (x ∘ φ.symm) = h (D.map x)) {t : Finset V} (ht : t ∈ simplices K) :
    h '' D.cell t = D.cell (t.image φ) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, comp_symm_mem_weights φ hx, hD x (weights_subset_body ht hx)⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hx : y ∘ φ ∈ weights t := by
      have h' := comp_symm_mem_weights φ.symm hy
      rwa [Finset.image_image, show (φ.symm : V → V) ∘ φ = id from funext φ.symm_apply_apply,
        Finset.image_id, Equiv.symm_symm] at h'
    refine ⟨_, mem_image_of_mem _ hx, ?_⟩
    rw [← hD _ (weights_subset_body ht hx)]
    exact congrArg D.map (funext fun v => congrArg y (φ.apply_symm_apply v))

end Drawing

end FinePattern

end
