/-
The dual of the boundary of a simplex as a labelled complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereModels
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# The dual of the boundary of a simplex

The spheres transverse to the strata in the decorated duals of triangulations are the duals of the
boundaries of simplices. They only depend on the labels and on a sign, which is that of the
dimension of the data.

## Main definition

* `DefectTQFT.StratifiedComplex.boundaryDual`

## Main results

* `DefectTQFT.StratifiedComplex.raise_boundaryDual`: one dimension higher.
* `DefectTQFT.OrbifoldLabels.lowerSphere_eq_boundaryDual`: the transverse spheres.
-/

noncomputable section

open Finset
open FurtherTheory.PointDefects (raise raiseLabel isTop_raise)

universe u

namespace DefectTQFT.StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u}

open Classical in
/-- The index and label of a simplex of the dual of the boundary of the simplex with the vertices
`0, …, n + 1 - c`. -/
def boundaryDualLabel (a : ∀ i, L i) (c : ℕ) (u : Finset ℕ) : Option (Σ i, L i) :=
  if IsNatChain (properFaces (n + 2 - c)) u then
    some ⟨⟨n - ((dualCell (natChainOf u)).card - 1), by omega⟩, a _⟩
  else none

/-- The dual of the boundary of the simplex with the vertices `0, …, n + 1 - c`, decorated by the
labels `a`. The stratum of a face with `k` vertices is oriented by the listings that its flags give,
up to the sign `s ^ (n + c + k)`. -/
def boundaryDual (s : ℤˣ) (a : ∀ i, L i) (c : ℕ) : StratifiedComplex L c where
  label := boundaryDualLabel a c
  label_empty := by
    rw [boundaryDualLabel, if_neg]
    rintro ⟨h, -⟩
    exact not_nonempty_empty h
  finite_faces := by
    refine (((range (n + 2 - c)).powerset.image
      Finset.equivBitIndices.symm).powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq, boundaryDualLabel] at hu
    split_ifs at hu with h
    · exact mem_powerset.2 fun x hx => mem_image.2 ⟨_, mem_powerset.2
        (h.2.1 _ (mem_image_of_mem _ hx)).1.subset, Equiv.symm_apply_apply _ x⟩
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    simp only [boundaryDualLabel] at hu ⊢
    split_ifs at hu with h
    · rw [if_pos (h.mono htu ht)]
      simp
    · simp at hu
  card_le u x hx := by
    simp only [boundaryDualLabel] at hx
    split_ifs at hx with h
    obtain rfl := Option.some.inj hx
    obtain ⟨hmem, -⟩ := dualCell_spec h.2.2 h.nonempty_chain
    have hp := card_lt_card (show dualCell (natChainOf u) ⊂ range _ from (h.2.1 _ hmem).1)
    have hp0 := Finset.card_pos.2 (h.2.1 _ hmem).2
    have key := card_chain_add_card_le h.2.2 h.nonempty_chain (b := n + 1 - c) fun t ht => by
      have := card_lt_card (show t ⊂ _ from (h.2.1 t ht).1)
      rw [card_range] at this
      omega
    rw [card_natChainOf] at key
    rw [card_range] at hp
    show u.card + c ≤ n - ((dualCell (natChainOf u)).card - 1) + 1
    omega
  orient := topOrient (boundaryDualLabel a c) c fun u =>
    -(s ^ (n + c + (dualCell (natChainOf u)).card) * (-1) ^ inversions
      (flagList ∅ ((u.sort (· ≤ ·)).map Finset.equivBitIndices ++ [range (n + 2 - c)])))
  orient_eq_one := topOrient_eq_one _ _ _

theorem card_dualCell_of_isNatChain {p : ℕ} {u : Finset ℕ} (h : IsNatChain (properFaces p) u) :
    0 < (dualCell (natChainOf u)).card ∧ (dualCell (natChainOf u)).card < p := by
  obtain ⟨hm, -⟩ := dualCell_spec h.2.2 h.nonempty_chain
  have := card_lt_card (show dualCell (natChainOf u) ⊂ range p from (h.2.1 _ hm).1)
  rw [card_range] at this
  exact ⟨card_pos.2 (h.2.1 _ hm).2, this⟩

/-- The dual with all indices raised by one. -/
theorem raise_boundaryDual {L : Fin (n + 2) → Type u} (s : ℤˣ) (a : ∀ i, L i) (c : ℕ) :
    raise (boundaryDual s (fun i => a i.succ) c) = boundaryDual s a (c + 1) := by
  have e : n + 1 + 2 - (c + 1) = n + 2 - c := by omega
  have hl (u) : (raise (boundaryDual s (fun i => a i.succ) c)).label u =
      (boundaryDual s a (c + 1)).label u := by
    change (boundaryDualLabel (L := fun i : Fin (n + 1) => L i.succ) (fun i => a i.succ) c u).map
      raiseLabel = boundaryDualLabel a (c + 1) u
    by_cases h : IsNatChain (properFaces (n + 2 - c)) u
    · have := card_dualCell_of_isNatChain h
      rw [boundaryDualLabel, boundaryDualLabel, if_pos h, if_pos (e ▸ h)]
      exact congrArg (fun i => some (⟨i, a i⟩ : Σ i, L i)) (Fin.ext (by simp; omega))
    · rw [boundaryDualLabel, boundaryDualLabel, if_neg h, if_neg (e ▸ h)]
      rfl
  refine ext_of_isTop hl fun u hu => ?_
  refine (if_pos (isTop_raise.1 hu)).trans (Eq.trans ?_ (if_pos ?_).symm)
  · rw [e, show n + 1 + (c + 1) = n + c + 2 by omega, add_right_comm _ 2, pow_add _ _ 2,
      Int.units_sq, mul_one]
  · obtain ⟨x, hx, hc⟩ := hu
    exact ⟨x, (hl u).symm.trans hx, hc⟩

/-- The dual with other labels. -/
theorem boundaryDual_mapLabel {L' : Fin (n + 1) → Type u} (f : ∀ i, L i → L' i) (s : ℤˣ)
    (a : ∀ i, L i) (c : ℕ) :
    (boundaryDual s a c).mapLabel f = boundaryDual s (fun i => f i (a i)) c := by
  have hl (u) : ((boundaryDual s a c).mapLabel f).label u =
      (boundaryDual s (fun i => f i (a i)) c).label u := by
    change (boundaryDualLabel a c u).map _ = boundaryDualLabel (fun i => f i (a i)) c u
    unfold boundaryDualLabel
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => (if_pos ((isTop_mapLabel f).1 hu)).trans (if_pos ?_).symm
  obtain ⟨x, hx, hc⟩ := hu
  exact ⟨x, (hl u).symm.trans hx, hc⟩

end DefectTQFT.StratifiedComplex

namespace DefectTQFT.OrbifoldLabels

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The transverse spheres are duals of boundaries of simplices. -/
theorem lowerSphere_eq_boundaryDual {p i : ℕ} (h : i + p = n + 1) :
    A.lowerSphere p i = boundaryDual ((-1) ^ (n + 1)) (Fin.cons A.pos A.label) (i + 1) := by
  have e : n + 2 - (i + 1) = p := by omega
  have hl (u) : (A.lowerSphere p i).label u =
      (boundaryDual ((-1) ^ (n + 1)) (Fin.cons A.pos A.label) (i + 1)).label u := by
    change A.lowerLabel p i u = boundaryDualLabel _ _ u
    by_cases hu : IsNatChain (properFaces p) u
    · have := card_dualCell_of_isNatChain hu
      rw [lowerLabel, boundaryDualLabel, if_pos ⟨hu, h.le⟩, if_pos (e ▸ hu), stratum,
        dif_pos (by omega), dif_pos this.1]
      let a : ∀ i, D.Label i := Fin.cons A.pos A.label
      exact congrArg (fun i => some (⟨i, a i⟩ : Σ i, D.Label i)) (Fin.ext (by simp; omega) :
        Fin.succ ⟨n - (dualCell (natChainOf u)).card, by omega⟩ = _)
    · rw [lowerLabel, boundaryDualLabel, if_neg fun h => hu h.1, if_neg (e ▸ hu)]
  refine ext_of_isTop hl fun u hu => ?_
  refine (if_pos hu).trans (Eq.trans ?_ (if_pos ?_).symm)
  · rw [e, show n + (i + 1) + (dualCell (natChainOf u)).card =
      p + (dualCell (natChainOf u)).card + 2 * i by omega, pow_add _ _ (2 * i), pow_mul _ 2,
      Int.units_sq, one_pow, mul_one, ← pow_mul, mul_comm (n + 1)]
  · obtain ⟨x, hx, hc⟩ := hu
    exact ⟨x, (hl u).symm.trans hx, hc⟩

end DefectTQFT.OrbifoldLabels

end
