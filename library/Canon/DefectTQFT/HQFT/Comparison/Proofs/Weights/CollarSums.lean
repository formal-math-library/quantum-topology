/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarLayers
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.TopInvariance

/-!
# The collars of a coupon as sums over layers

The coefficients after the collar at the bottom, and after that at the top, are sums over layers: of
the dimensions of the new sides times, for every slot and sheet, the weights of the three
tetrahedra there.

## Main definitions

* `FieldTheoryResults.CouponWeights.bottomWeight`, `topWeight`: the weights at a slot.
* `FieldTheoryResults.CouponWeights.bottomFactor`, `topFactor`: with the dimensions and the conditions.

## Main results

* `FieldTheoryResults.CouponWeights.bottomCollar_eq_sum_layer`, `topCollar_eq_sum_layer`: the sums.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {J : Type*} [Fintype J] [DecidableEq J] (S : J → C)
  (deg : J → G) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- The weights of the three tetrahedra at a slot on a sheet at the bottom, `true` the pulled one:
`x` at the inner end, `x'` above it, `c` the states at the two ends of the slit. -/
def bottomWeight (e : Bool) (z i v lo : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀)
    (c : Bool → I₀) : k :=
  let M := categoryLabelModel tr S B B' hB
  (bif e then M.gp else M.gn) z x'.downLeft x.downLeft x.upLeft v i (x.state 0) (x'.state 0) a
      (c false) *
    (bif e then M.gn else M.gp) z x'.downLeft x.downLeft lo x.cut x'.cut (x.state 2) (x'.state 2)
      (c true) (c false) *
    (bif e then M.gn else M.gp) z x'.cut x.cut x.upRight x.side x'.side (x.state 3) (x'.state 3) a'
      (c true)

/-- The weights of the three tetrahedra at a slot on a sheet at the top: `x` in the middle, `x'` at
the outer end. -/
def topWeight (e : Bool) (z i v hi : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀)
    (c : Bool → I₀) : k :=
  let M := categoryLabelModel tr S B B' hB
  (bif e then M.gn else M.gp) x.downLeft v x.upLeft z x'.upLeft i (c false) a (x'.state 0)
      (x.state 0) *
    (bif e then M.gn else M.gp) hi x.upLeft x.upRight z x'.upRight x'.upLeft (c true) (c false)
      (x'.state 1) (x.state 1) *
    (bif e then M.gp else M.gn) x.cut x.side x.upRight z x'.upRight x'.side (c true) a'
      (x'.state 3) (x.state 3)

/-- The conditions and dimensions of a slot on a sheet at the bottom, and the weights. -/
def bottomFactor (e : Bool) (z i v lo : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀)
    (c : Bool → I₀) : k :=
  if x'.upLeft = x.upLeft ∧ x'.upRight = x.upRight ∧ x'.state 1 = x.state 1 ∧
      (e = true → deg x.cut = deg x'.cut * (deg z)⁻¹ ∧
        deg x.downLeft = (deg lo)⁻¹ * deg x.cut ∧ deg v = deg x.upLeft * deg x.downLeft) ∧
      (e = false → deg x'.downLeft = deg x.downLeft * deg z ∧ deg x'.cut = deg x.cut * deg z ∧
        deg x'.side = deg x.side * deg z) then
    (bif e then tr (S x.cut) (𝟙 (S x.cut)) * tr (S x.downLeft) (𝟙 (S x.downLeft)) *
          tr (S v) (𝟙 (S v))
      else tr (S x'.downLeft) (𝟙 (S x'.downLeft)) * tr (S x'.cut) (𝟙 (S x'.cut)) *
          tr (S x'.side) (𝟙 (S x'.side))) *
      bottomWeight S B B' hB e z i v lo a x x' a' c
  else 0

/-- The conditions and dimensions of a slot on a sheet at the top, and the weights. -/
def topFactor (e : Bool) (z i v hi : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀)
    (c : Bool → I₀) : k :=
  if x'.downLeft = x.downLeft ∧ x'.cut = x.cut ∧ x'.state 2 = x.state 2 ∧
      (e = true → deg x'.side = deg z * deg x.side ∧
        deg x.upRight = deg x.side * (deg x'.cut)⁻¹ ∧ deg x.upLeft = deg x.upRight * deg hi ∧
        deg v = deg x.upLeft * deg x'.downLeft) ∧
      (e = false → deg x'.upLeft = deg z * deg x.upLeft ∧ deg x'.upRight = deg z * deg x.upRight ∧
        deg x'.side = deg z * deg x.side) then
    (bif e then tr (S x.upRight) (𝟙 (S x.upRight)) * tr (S x.upLeft) (𝟙 (S x.upLeft)) *
          tr (S v) (𝟙 (S v))
      else tr (S x'.upLeft) (𝟙 (S x'.upLeft)) * tr (S x'.upRight) (𝟙 (S x'.upRight)) *
          tr (S x'.side) (𝟙 (S x'.side))) *
      topWeight S B B' hB e z i v hi a x x' a' c
  else 0

omit [Fintype J] [DecidableEq J] [DecidableEq I₀] in
/-- A sum over the states at the two ends of a slit. -/
theorem sum_bool_fun (F : I₀ → I₀ → k) :
    ∑ c : Bool → I₀, F (c false) (c true) = ∑ aL, ∑ aR, F aL aR := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.boolArrowEquivProd I₀)) _ _ fun c => rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem cellPush_eq_sum_bottomFactor (z i v lo : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) :
    cellPush S deg B B' hB z i v lo a x x' a' =
      ∑ c, bottomFactor S deg B B' hB false z i v lo a x x' a' c := by
  simp only [cellPush, bottomFactor, bottomWeight, cond_false, Bool.false_eq_true,
    IsEmpty.forall_iff, forall_const, true_and, ← sum_of_ite, ← Finset.mul_sum]
  refine if_congr Iff.rfl ?_ rfl
  rw [← sum_bool_fun]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem cellPull_eq_sum_bottomFactor (z i v lo : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) :
    cellPull S deg B B' hB z i x.side lo x' a' v a x =
      ∑ c, bottomFactor S deg B B' hB true z i v lo a x x' a' c := by
  simp only [cellPull, bottomFactor, bottomWeight, cond_true, Bool.true_eq_false,
    IsEmpty.forall_iff, forall_const, and_true, ← sum_of_ite, ← Finset.mul_sum]
  refine if_congr ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.2⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, trivial, h.2.2.2⟩⟩ ?_ rfl
  rw [← sum_bool_fun]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem cellPushTop_eq_sum_topFactor (z i v hi : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) :
    cellPushTop S deg B B' hB z i v hi a x x' a' =
      ∑ c, topFactor S deg B B' hB false z i v hi a x x' a' c := by
  simp only [cellPushTop, topFactor, topWeight, cond_false, Bool.false_eq_true, IsEmpty.forall_iff,
    forall_const, true_and, ← sum_of_ite, ← Finset.mul_sum]
  refine if_congr Iff.rfl ?_ rfl
  rw [← sum_bool_fun]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem cellPullTop_eq_sum_topFactor (z i v hi : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) :
    (if deg x'.side = deg z * deg x.side then
        cellPullTop S deg B B' hB z i x.side hi x' a' v a x else 0) =
      ∑ c, topFactor S deg B B' hB true z i v hi a x x' a' c := by
  simp only [cellPullTop, topFactor, topWeight, cond_true, Bool.true_eq_false, IsEmpty.forall_iff,
    forall_const, and_true, ← sum_of_ite, ← Finset.mul_sum]
  rw [← ite_and]
  refine ite_congr (propext ⟨fun h => ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.2.2.2.1, h.1.symm, h.2.1.symm, h.2.2.1.symm, trivial, h.2.2.2.2⟩⟩) (fun h => ?_)
    fun _ => rfl
  rw [← sum_bool_fun, h.1, h.2.1]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem segPush_ofFn (z : J) : ∀ {N : ℕ} (t : Fin N → G × J × J) (i v : J) (a : I₀)
    (x x' : Fin N → Cell J I₀) (a' : I₀),
    segPush S deg B B' hB z (List.ofFn t) i v a (List.ofFn x) (List.ofFn x') a' =
      pathSum (fun j b b' => cellPush S deg B B' hB z (leftSide i x' j.castSucc)
        (leftSide v x j.castSucc) (t j).2.2 b (x j) (x' j) b') a a'
  | 0, _, _, _, _, _, _, _ => by simp [segPush, pathSum_zero]
  | N + 1, t, i, v, a, x, x', a' => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, segPush, pathSum_succ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [segPush_ofFn z]
    simp only [Fin.castSucc_zero, leftSide_zero, Fin.castSucc_succ, ← leftSide_tail]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem segPull_ofFn (z p : J) : ∀ {N : ℕ} (t : Fin N → G × J × J) (i v : J) (a : I₀)
    (x x' : Fin N → Cell J I₀) (a' : I₀), leftSide v x (Fin.last N) = p →
    segPull S deg B B' hB z p (List.ofFn t) i (List.ofFn x') a' v a (List.ofFn x) =
      pathSum (fun j b b' => cellPull S deg B B' hB z (leftSide i x' j.castSucc) (x j).side
        (t j).2.2 (x' j) b' (leftSide v x j.castSucc) b (x j)) a a'
  | 0, _, _, v, _, _, _, _, h => by
    simp [segPull, pathSum_zero, show v = p from h, eq_comm]
  | N + 1, t, i, v, a, x, x', a', h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, segPull, pathSum_succ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [segPull_ofFn z p _ _ _ _ _ _ _ (by rw [leftSide_tail, Fin.succ_last]; exact h)]
    simp only [Fin.castSucc_zero, leftSide_zero, Fin.castSucc_succ, ← leftSide_tail, mul_comm]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem segPushTop_ofFn (z : J) : ∀ {N : ℕ} (t : Fin N → G × J × J) (i v : J) (a : I₀)
    (x x' : Fin N → Cell J I₀) (a' : I₀),
    segPushTop S deg B B' hB z (List.ofFn t) i v a (List.ofFn x) (List.ofFn x') a' =
      pathSum (fun j b b' => cellPushTop S deg B B' hB z (leftSide i x' j.castSucc)
        (leftSide v x j.castSucc) (t j).2.1 b (x j) (x' j) b') a a'
  | 0, _, _, _, _, _, _, _ => by simp [segPushTop, pathSum_zero]
  | N + 1, t, i, v, a, x, x', a' => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, segPushTop, pathSum_succ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [segPushTop_ofFn z]
    simp only [Fin.castSucc_zero, leftSide_zero, Fin.castSucc_succ, ← leftSide_tail]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
theorem segPullTop_ofFn (z p : J) : ∀ {N : ℕ} (t : Fin N → G × J × J) (i v : J) (a : I₀)
    (x x' : Fin N → Cell J I₀) (a' : I₀), leftSide v x (Fin.last N) = p →
    segPullTop S deg B B' hB z p (List.ofFn t) i (List.ofFn x') a' v a (List.ofFn x) =
      pathSum (fun j b b' => if deg (x' j).side = deg z * deg (x j).side then
        cellPullTop S deg B B' hB z (leftSide i x' j.castSucc) (x j).side (t j).2.1 (x' j) b'
          (leftSide v x j.castSucc) b (x j) else 0) a a'
  | 0, _, _, v, _, _, _, _, h => by
    simp [segPullTop, pathSum_zero, show v = p from h, eq_comm]
  | N + 1, t, i, v, a, x, x', a', h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, segPullTop, pathSum_succ, sum_of_ite]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [segPullTop_ofFn z p _ _ _ _ _ _ _ (by rw [leftSide_tail, Fin.succ_last]; exact h)]
    simp only [Fin.castSucc_zero, leftSide_zero, Fin.castSucc_succ, ← leftSide_tail, ite_mul,
      zero_mul, mul_comm]

variable (st : J → J → J → Finset I₀) {N : ℕ}

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- **The collar at the bottom over its layers.** -/
theorem bottomCollar_eq_sum_layer (z v t' : J) (t : Bool → Fin N → G × J × J)
    (x : Bool → Fin N → Cell J I₀) (hx : leftSide v (x true) (Fin.last N) = t')
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    bottomCollar S deg B B' hB z v t' (List.ofFn (t false)) (List.ofFn (t true)) st (keepEnd W)
        (List.ofFn (x false)) (List.ofFn (x true)) =
      ∑ L : Layer J I₀ N,
        if deg L.first = deg v * deg z ∧ L.beside false 0 ∈ st v L.first z ∧ L.Joins then
          tr (S L.first) (𝟙 (S L.first)) * (tr (S v) (𝟙 (S v)))⁻¹ *
            (∏ e, ∏ j : Fin N, bottomFactor S deg B B' hB e z (L.sides e j.castSucc)
              (leftSide v (x e) j.castSucc) (t e j).2.2 (L.beside e j.castSucc) (x e j)
              (L.cells e j) (L.beside e j.succ) (L.corner e j)) *
            W L.first (L.sides false (Fin.last N)) (L.list false) (L.list true)
        else 0 := by
  simp only [bottomCollar, List.length_ofFn]
  refine (collarSum_eq_sum_layer (Finset.univ.filter fun i => deg i = deg v * deg z)
    (fun i => st v i z) (fun i => tr (S i) (𝟙 (S i)) * (tr (S v) (𝟙 (S v)))⁻¹) W
    (fun e i f j b b' c => bottomFactor S deg B B' hB e z (leftSide i f j.castSucc)
      (leftSide v (x e) j.castSucc) (t e j).2.2 b (x e j) (f j) b' c)
    (fun i a l a' => segPush S deg B B' hB z (List.ofFn (t false)) i v a (List.ofFn (x false)) l a')
    (fun i a l a' => segPull S deg B B' hB z t' (List.ofFn (t true)) i l a' v a
      (List.ofFn (x true))) (fun i a f a' => ?_) (fun i a f a' => ?_)).trans ?_
  · simp only [segPush_ofFn, cellPush_eq_sum_bottomFactor]
  · simp only [segPull_ofFn S deg B B' hB z t' _ _ _ _ _ _ _ hx, cellPull_eq_sum_bottomFactor]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- **The collar at the top over its layers.** -/
theorem topCollar_eq_sum_layer (z v t' : J) (t : Bool → Fin N → G × J × J)
    (x : Bool → Fin N → Cell J I₀) (hx : leftSide v (x true) (Fin.last N) = t')
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    topCollar S deg B B' hB z v t' (List.ofFn (t false)) (List.ofFn (t true)) st (keepEnd W)
        (List.ofFn (x false)) (List.ofFn (x true)) =
      ∑ L : Layer J I₀ N,
        if deg L.first = deg z * deg v ∧ L.beside false 0 ∈ st z L.first v ∧ L.Joins then
          tr (S L.first) (𝟙 (S L.first)) * (tr (S v) (𝟙 (S v)))⁻¹ *
            (∏ e, ∏ j : Fin N, topFactor S deg B B' hB e z (L.sides e j.castSucc)
              (leftSide v (x e) j.castSucc) (t e j).2.1 (L.beside e j.castSucc) (x e j)
              (L.cells e j) (L.beside e j.succ) (L.corner e j)) *
            W L.first (L.sides false (Fin.last N)) (L.list false) (L.list true)
        else 0 := by
  simp only [topCollar, List.length_ofFn]
  refine (collarSum_eq_sum_layer (Finset.univ.filter fun i => deg i = deg z * deg v)
    (fun i => st z i v) (fun i => tr (S i) (𝟙 (S i)) * (tr (S v) (𝟙 (S v)))⁻¹) W
    (fun e i f j b b' c => topFactor S deg B B' hB e z (leftSide i f j.castSucc)
      (leftSide v (x e) j.castSucc) (t e j).2.1 b (x e j) (f j) b' c)
    (fun i a l a' => segPushTop S deg B B' hB z (List.ofFn (t false)) i v a (List.ofFn (x false)) l
      a')
    (fun i a l a' => segPullTop S deg B B' hB z t' (List.ofFn (t true)) i l a' v a
      (List.ofFn (x true))) (fun i a f a' => ?_) (fun i a f a' => ?_)).trans ?_
  · simp only [segPushTop_ofFn, cellPushTop_eq_sum_topFactor]
  · simp only [segPullTop_ofFn S deg B B' hB z t' _ _ _ _ _ _ _ hx, cellPullTop_eq_sum_topFactor]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end FieldTheoryResults.CouponWeights

end
