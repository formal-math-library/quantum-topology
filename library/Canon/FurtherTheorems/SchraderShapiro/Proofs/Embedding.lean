/-
Proof of the explicit formulas for the Schrader–Shapiro embedding.
-/
import Canon.Lemmas.FurtherTheorems.SchraderShapiro.PathMutation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.FurtherTheorems.SchraderShapiro.Statements

/-!
# Proof of the explicit formulas for the Schrader–Shapiro embedding

## Main results

* `FurtherTheorems.SchraderShapiro.exists_embedding_eq_path_products_proved`.
-/

open Cluster QuantumGroup QuantumGroup.ClusterRealisation Skein

namespace FurtherTheorems.SchraderShapiro

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ} (s : Bool) (i : Fin n)

/-- `q ^ j` times the ordered product of the first `j + 1` variables of a path is the Weyl ordered
monomial of these vertices. -/
theorem smul_prod_take {j : ℕ} (hj : j < 2 * (i : ℕ) + 3) :
    ((v ^ 2 : kˣ) : k) ^ j • (((List.ofFn (pathVertex s i)).take (j + 1)).map fun a =>
      (DiscTorus.monomial v (Pi.single a 1) : DiscTorus k v n)).prod =
        DiscTorus.monomial v (pathExponent s i (j + 1)) := by
  let u : ℕ → DiscVertex n := fun l =>
    if h : l < 2 * (i : ℕ) + 3 then pathVertex s i ⟨l, h⟩ else pathVertex s i 0
  have hu : ∀ l : Fin (2 * (i : ℕ) + 3), u l = pathVertex s i l := fun l => dif_pos l.isLt
  have hl : (List.ofFn (pathVertex s i)).take (j + 1) = (List.range (j + 1)).map u := by
    refine List.ext_getElem (by simp; omega) fun l h₁ h₂ => ?_
    have hl : l < 2 * (i : ℕ) + 3 := by simp at h₁; omega
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (hu ⟨l, hl⟩).symm
  rw [hl, List.map_map]
  exact smul_prod_monomial s i v u hu j hj

/-- The sum along a path as a sum of ordered products. -/
theorem pathImage_eq_sum_take :
    pathImage v s i = ∑ j ∈ Finset.range (2 * ((i : ℕ) + 1)), ((v ^ 2 : kˣ) : k) ^ j •
      (((List.ofFn (pathVertex s i)).take (j + 1)).map fun a =>
        (DiscTorus.monomial v (Pi.single a 1) : DiscTorus k v n)).prod := by
  rw [pathImage, Finset.sum_congr rfl fun j hj => smul_prod_take v s i (by simp at hj; omega)]
  refine (Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun _ _ _ _ h => by simpa using h)
    (fun m hm => ⟨m - 1, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp at * <;> omega

/-- The Weyl ordered monomial of a path as an ordered product. -/
theorem monomial_eq_prod :
    DiscTorus.monomial v (pathExponent s i (2 * (i : ℕ) + 3)) =
      ((v ^ 2 : kˣ) : k) ^ (2 * ((i : ℕ) + 1)) • ((List.ofFn (pathVertex s i)).map fun a =>
        (DiscTorus.monomial v (Pi.single a 1) : DiscTorus k v n)).prod := by
  have h := smul_prod_take v s i (j := 2 * ((i : ℕ) + 1)) (by omega)
  rw [List.take_of_length_le (by simp; omega)] at h
  exact h.symm

/-- The sum along a path is the cluster variable at its first vertex after the mutations at its
other vertices, from the last but one to the second. -/
theorem pathImage_eq_clusterVariable :
    (pathImage v s i /ₒ 1 : QuantumTorus.FractionField k v (quiverForm (discMatrix n))) =
      clusterVariable v (List.ofFn (pathVertex s i)).tail.dropLast.reverse (pathVertex s i 0) := by
  have hl : (List.ofFn (pathVertex s i)).tail.dropLast =
      (List.finRange (2 * (i : ℕ) + 1)).map fun l : Fin (2 * (i : ℕ) + 1) =>
        pathVertex s i ⟨l + 1, by have := l.isLt; omega⟩ :=
    List.ext_getElem (by simp) fun l h₁ h₂ => by
      rw [List.getElem_dropLast, List.getElem_tail, List.getElem_ofFn, List.getElem_map,
        List.getElem_finRange]
      rfl
  rw [hl, ← List.map_reverse]
  exact toFractionField_pathImage s i v

/-- The Schrader–Shapiro embedding by explicit formulas.

Route: the embedding is the one of the library, whose values are sums of Weyl ordered monomials
(`QuantumGroup.ClusterRealisation.embedding_values`).  They are ordered products because neighbours
on a path `q ^ 2`-commute and other vertices of it commute (`smul_prod_monomial`), and they are
cluster variables because the path is a linear quiver, along which the mutations are computed by
induction (`toFractionField_pathImage`). -/
theorem exists_embedding_eq_path_products_proved {k : Type*} [Field k] (v : kˣ)
    (hv : ¬ IsOfFinOrder v) (I : k) (hI : I * I = -1) (n : ℕ) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let V (i : Fin n) : List (DiscVertex n) := List.ofFn (pathVertex false i)
    let Λ (i : Fin n) : List (DiscVertex n) := List.ofFn (pathVertex true i)
    let X (l : List (DiscVertex n)) : DiscTorus k v n :=
      (l.map fun a => DiscTorus.monomial v (Pi.single a 1)).prod
    ∃ ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n, Function.Injective ι ∧
      (∀ i : Fin n,
        ι (BorelDouble.E k _ n i) =
          I • ∑ j ∈ Finset.range (2 * (i + 1)), q ^ j • X ((V i).take (j + 1)) ∧
        ι (BorelDouble.K k _ n i) = q ^ (2 * ((i : ℕ) + 1)) • X (V i) ∧
        ι (BorelDouble.F k _ n i.rev) =
          I • ∑ j ∈ Finset.range (2 * (i + 1)), q ^ j • X ((Λ i).take (j + 1)) ∧
        ι (BorelDouble.K' k _ n i.rev) = q ^ (2 * ((i : ℕ) + 1)) • X (Λ i)) ∧
      ∀ i : Fin n,
        ι (BorelDouble.E k _ n i) /ₒ 1 =
          I • clusterVariable v (V i).tail.dropLast.reverse (pathVertex false i 0) ∧
        ι (BorelDouble.F k _ n i.rev) /ₒ 1 =
          I • clusterVariable v (Λ i).tail.dropLast.reverse (pathVertex true i 0) := by
  intro q V Λ X
  have hval := embedding_values (n := n) v ⟨I, hI⟩
  have hF : ∀ i : Fin n, (embedding v ⟨I, hI⟩).1 (BorelDouble.F k (v ^ 2) n i.rev) =
      I • pathImage v true i := fun i => by
    rw [(hval i.rev).2.1, imageF, Fin.rev_rev]
  have hfrac : ∀ x : DiscTorus k v n, ((I • x) /ₒ 1 :
      QuantumTorus.FractionField k v (quiverForm (discMatrix n))) = I • (x /ₒ 1) := fun x =>
    map_smul (QuantumTorus.toFractionField v (quiverForm (discMatrix n))) I x
  refine ⟨(embedding v ⟨I, hI⟩).1, embedding_injective_of_generic v ⟨I, hI⟩ fun j hj h => hv ?_,
    fun i => ⟨?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, Units.ext (by simpa using h)⟩
  · rw [(hval i).1, imageE, pathImage_eq_sum_take]
  · exact (hval i).2.2.1.trans (monomial_eq_prod v false i)
  · rw [hF, pathImage_eq_sum_take]
  · rw [(hval i.rev).2.2.2, imageK', exponentK', Fin.rev_rev]
    exact monomial_eq_prod v true i
  · rw [(hval i).1, imageE, hfrac, pathImage_eq_clusterVariable]
  · rw [hF, hfrac, pathImage_eq_clusterVariable]

end FurtherTheorems.SchraderShapiro
