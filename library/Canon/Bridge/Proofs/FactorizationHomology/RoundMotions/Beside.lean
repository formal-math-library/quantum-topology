/-
Embeddings of the first planes, put beside planes that are kept.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Families

/-!
# Embeddings of the first planes

A morphism of families of planes acts on the first planes of larger families, the further planes
being kept. This is continuous and functorial, so homotopies of paths between few planes give
homotopies beside any number of further planes.

## Main definitions

* `FactorizationHomology.Bridge.besideEmbedding`
-/

universe u

open CategoryTheory Set Topology
open InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n r : ℕ}

/-- The place of one of the first planes. -/
def firstPlace (r : ℕ) (j : Fin n) : Fin (r + n) :=
  ⟨j, by omega⟩

theorem firstPlace_injective : Function.Injective (firstPlace (n := n) r) :=
  fun _ _ h => Fin.ext (congrArg Fin.val h :)

/-- The place of a further plane, when `m` first planes are replaced by `n`. -/
def keptPlace (n : ℕ) (i : Fin (r + m)) (h : ¬(i : ℕ) < m) : Fin (r + n) :=
  ⟨(i : ℕ) - m + n, by omega⟩

theorem keptPlace_ne_firstPlace (i : Fin (r + m)) (h : ¬(i : ℕ) < m) (j : Fin n) :
    keptPlace n i h ≠ firstPlace r j := fun e => by
  have := congrArg Fin.val e
  simp only [keptPlace, firstPlace] at this
  omega

/-- The embedding that acts by `f` on the first planes and keeps the others. -/
def besideEmbedding (r : ℕ) (f : PlanesEmbedding m n) : PlanesEmbedding (r + m) (r + n) where
  index i := if h : (i : ℕ) < m then firstPlace r (f.index ⟨i, h⟩) else keptPlace n i h
  map i := if h : (i : ℕ) < m then f.map ⟨i, h⟩ else id
  smooth i := by
    split_ifs
    exacts [f.smooth _, contDiff_id]
  injective i := by
    split_ifs
    exacts [f.injective _, Function.injective_id]
  positive i p := by
    split_ifs
    exacts [f.positive _ _, PlaneMap.det_fderiv_id_pos p]
  apart i i' hii' hi p q := by
    by_cases h : (i : ℕ) < m <;> by_cases h' : (i' : ℕ) < m
    · rw [dif_pos h, dif_pos h'] at hi
      rw [dif_pos h, dif_pos h']
      exact f.apart _ _ hii' (firstPlace_injective hi) p q
    · rw [dif_pos h, dif_neg h'] at hi
      exact absurd hi.symm (keptPlace_ne_firstPlace _ h' _)
    · exact absurd h' (by omega)
    · rw [dif_neg h, dif_neg h'] at hi
      exact absurd (congrArg Fin.val hi) (by simp only [keptPlace]; omega)

theorem isTame_besideEmbedding {T : Type*} [TopologicalSpace T] (r : ℕ)
    {H : T → PlanesEmbedding m n} (hH : IsTame H) : IsTame fun t => besideEmbedding r (H t) := by
  refine ⟨fun t t' i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [besideEmbedding]
    split_ifs with h
    · rw [hH.index_eq t t']
    · rfl
  all_goals
    by_cases h : (i : ℕ) < m
    · have e : ∀ t, complexMap (besideEmbedding r (H t)) i = complexMap (H t) ⟨i, h⟩ :=
        fun t => funext fun z => by simp [complexMap, besideEmbedding, h]
      simp only [e]
      first | exact hH.continuous_map _ | exact hH.continuous_fderiv _
    · have e : ∀ t, complexMap (besideEmbedding r (H t)) i = id :=
        fun t => funext fun z => by simp [complexMap, besideEmbedding, h]
      simp only [e]
      first | exact continuous_snd | (simp only [fderiv_id]; exact continuous_const)

end FactorizationHomology.Bridge

end
