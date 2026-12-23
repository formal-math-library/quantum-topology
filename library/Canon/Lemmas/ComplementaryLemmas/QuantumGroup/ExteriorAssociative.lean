import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon

/-!
# The quantum exterior powers form an algebra and a coalgebra

The wedge of quantum exterior powers is associative and the splitting is coassociative. Both
bracketings are compared on a set `S` of letters, whose number of elements may be read as
`(k + l) + m` and as `k + (l + m)`.

## Main results

* `QuantumExteriorLaws.wedge_assoc`: the wedge is associative.
* `QuantumExteriorLaws.comultiply_coassoc`: the splitting is coassociative.
-/

open TensorProduct QuantumGroup QuantumGroup.exteriorPower

namespace QuantumExteriorLaws

variable {K : Type} [Field K] {n k l m : ℕ} (q : Kˣ)

/-- **The wedge of quantum exterior powers is associative**: both bracketings have the same
coefficient at every set of `k + l + m` letters. -/
theorem wedge_assoc (x : Subsets n k →₀ K) (y : Subsets n l →₀ K) (z : Subsets n m →₀ K)
    (S : Finset (Fin n)) (h : S.card = k + l + m) :
    wedge q (k + l) m (wedge q k l (x ⊗ₜ y) ⊗ₜ z) ⟨S, h⟩ =
      wedge q k (l + m) (x ⊗ₜ wedge q l m (y ⊗ₜ z)) ⟨S, h.trans (add_assoc k l m)⟩ := by
  rw [← toWedge_apply, ← toWedge_apply, toWedge_wedge, toWedge_wedge, map_tmul, map_tmul,
    toWedge_wedge, toWedge_wedge, map_tmul, map_tmul]
  exact DFunLike.congr_fun (LinearMap.congr_fun (ExteriorWebs.mul_comp_rTensor q)
    ((toWedge k x ⊗ₜ toWedge l y) ⊗ₜ toWedge m z)) S

/-- **The splitting of quantum exterior powers is coassociative**: to split off the last `m`
letters and then to part the others is to split off the first `k` letters and then to part the
others. -/
theorem comultiply_coassoc (S : Finset (Fin n)) (h : S.card = k + l + m) :
    TensorProduct.assoc K _ _ _ ((comultiply q k l).rTensor (Subsets n m →₀ K)
        (comultiply q (k + l) m (Finsupp.single ⟨S, h⟩ 1))) =
      (comultiply q l m).lTensor (Subsets n k →₀ K)
        (comultiply q k (l + m) (Finsupp.single ⟨S, h.trans (add_assoc k l m)⟩ 1)) := by
  have hr (z : (Subsets n (k + l) →₀ K) ⊗[K] (Subsets n m →₀ K)) :
      TensorProduct.map (TensorProduct.map (toWedge k) (toWedge l)) (toWedge m)
          ((comultiply q k l).rTensor _ z) =
        (ExteriorWebs.split q k).rTensor _
          (TensorProduct.map (toWedge (k + l)) (toWedge m) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp only [LinearMap.rTensor_tmul, map_tmul, toWedge_comultiply]
  have hl (z : (Subsets n k →₀ K) ⊗[K] (Subsets n (l + m) →₀ K)) :
      TensorProduct.map (toWedge k) (TensorProduct.map (toWedge l) (toWedge m))
          ((comultiply q l m).lTensor _ z) =
        (ExteriorWebs.split q l).lTensor _
          (TensorProduct.map (toWedge k) (toWedge (l + m)) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp only [LinearMap.lTensor_tmul, map_tmul, toWedge_comultiply]
  refine TensorProduct.map_injective_of_flat_flat _ _ (toWedge_injective k)
    (map_toWedge_injective l m) ?_
  rw [map_map_assoc, hr, hl, toWedge_comultiply, toWedge_comultiply, toWedge_single,
    toWedge_single]
  exact (LinearMap.congr_fun (ExteriorWebs.split_comp_split q l k) (Finsupp.single S 1)).symm

end QuantumExteriorLaws
