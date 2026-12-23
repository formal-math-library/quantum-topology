/-
The prism operator of a homotopy on singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The prism operator

A continuous map `H : [0, 1] × X → Y` is a homotopy from `H (0, ·)` to `H (1, ·)`.  The prism
operator `P` sends a singular `n`-simplex `σ` of `X` to the alternating sum of the `n + 1`
simplices of the prism over `σ`, mapped by `H`; it is a chain homotopy between the maps of
chains induced by the two ends: `∂ P + P ∂ = H₁ - H₀`.

## Main definitions

* `AlgebraicTopology.prismOperator H n`: the prism operator on `n`-chains.
* `AlgebraicTopology.homotopySlice H t`: the map `x ↦ H (t, x)`.

## Main results

* `AlgebraicTopology.sum_prism_faces`: the index bookkeeping of the prism identity.
* `AlgebraicTopology.δ_castSucc_prismSimplex_succ`,
  `AlgebraicTopology.δ_succ_prismSimplex_castSucc`: the faces of a simplex of the prism over `σ`
  other than its two levels are simplices of the prisms over the faces of `σ`.
* `AlgebraicTopology.singularChainBoundary_prismOperator_succ`,
  `AlgebraicTopology.singularChainBoundary_prismOperator_zero`: the prism identity.
* `AlgebraicTopology.prismOperator_mem_singularChainsIn`: the prism over a chain carried by a
  subset.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

/-! ### Indices -/

/-- A degeneracy after a face below it: for `k ≤ i`, collapsing the vertices `i + 1`, `i + 2`
after skipping the vertex `k` is skipping `k` after collapsing `i`, `i + 1`. -/
theorem predAbove_succ_comp_succAbove_castSucc {n : ℕ} {i : Fin (n + 1)} {k : Fin (n + 2)}
    (h : k ≤ i.castSucc) (x : Fin (n + 2)) :
    i.succ.predAbove (k.castSucc.succAbove x) = k.succAbove (i.predAbove x) := by
  have := congrArg (fun f => f.toOrderHom x) (SimplexCategory.δ_comp_σ_of_le h)
  exact this

/-- A degeneracy after a face above it: for `i < k`, collapsing the vertices `i`, `i + 1` after
skipping the vertex `k + 1` is skipping `k` after collapsing `i`, `i + 1`. -/
theorem predAbove_castSucc_comp_succAbove_succ {n : ℕ} {i : Fin (n + 1)} {k : Fin (n + 2)}
    (h : i.castSucc < k) (x : Fin (n + 2)) :
    i.castSucc.predAbove (k.succ.succAbove x) = k.succAbove (i.predAbove x) := by
  have := congrArg (fun f => f.toOrderHom x) (SimplexCategory.δ_comp_σ_of_gt h)
  exact this

/-- A double sum over the pairs of different indices, read along the rows or along the
columns. -/
theorem sum_sum_succAbove_comm {A : Type*} [AddCommGroup A] {N : ℕ}
    (f : Fin (N + 1) → Fin (N + 1) → A) :
    ∑ i, ∑ y : Fin N, f i (i.succAbove y) = ∑ k, ∑ y : Fin N, f (k.succAbove y) k := by
  have h1 : ∀ i, ∑ y : Fin N, f i (i.succAbove y) = ∑ k, f i k - f i i := fun i => by
    rw [Fin.sum_univ_succAbove _ i]
    abel
  have h2 : ∀ k, ∑ y : Fin N, f (k.succAbove y) k = ∑ i, f i k - f k k := fun k => by
    rw [Fin.sum_univ_succAbove (fun i => f i k) k]
    abel
  simp only [h1, h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- **The faces of the simplices of a prism.**  Let `F i j` stand for the `j`-th face of the
`i`-th simplex of a prism, `ρ l` for its levels and `Q k i` for the `i`-th simplex of the prism
over the `k`-th face.  If the faces `i` and `i + 1` of the `i`-th simplex are the levels `i` and
`i + 1` and its other faces are the simplices of the prisms over the faces, then the
alternating sum of all faces is the top level minus the bottom level minus the alternating sum
of the simplices of the prisms over the faces. -/
theorem sum_prism_faces {A : Type*} [AddCommGroup A] (m : ℕ)
    (F : Fin (m + 2) → Fin (m + 3) → A) (Q : Fin (m + 2) → Fin (m + 1) → A) (ρ : ℕ → A)
    (h1 : ∀ i : Fin (m + 2), F i i.castSucc = ρ i)
    (h2 : ∀ i : Fin (m + 2), F i i.succ = ρ (i + 1))
    (h3 : ∀ (i : Fin (m + 1)) (k : Fin (m + 2)), k ≤ i.castSucc → F i.succ k.castSucc = Q k i)
    (h4 : ∀ (i : Fin (m + 1)) (k : Fin (m + 2)), i.castSucc < k → F i.castSucc k.succ = Q k i) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • F i j =
      ρ 0 - ρ (m + 2) -
        ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
          ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • Q k i := by
  -- the faces of one simplex: two levels and the faces over the boundary
  have hsplit : ∀ i : Fin (m + 2), ∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • F i j =
      (-1 : ℤ) ^ (i : ℕ) • ρ i + ((-1 : ℤ) ^ ((i : ℕ) + 1) • ρ (i + 1) +
        ∑ y : Fin (m + 1), (-1 : ℤ) ^ ((i.castSucc.succAbove (i.succAbove y) : Fin (m + 3)) : ℕ) •
          F i (i.castSucc.succAbove (i.succAbove y))) := by
    intro i
    rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i,
      Fin.succAbove_castSucc_self, h1, h2]
    rfl
  have tele : ∑ i : Fin (m + 2), (ρ i - ρ ((i : ℕ) + 1)) = ρ 0 - ρ (m + 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => ρ l - ρ (l + 1)), Finset.sum_range_sub']
  -- the faces over the boundary are the simplices of the prisms over the faces
  have hswap := sum_sum_succAbove_comm (fun (i k : Fin (m + 2)) =>
    (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ ((i.castSucc.succAbove k : Fin (m + 3)) : ℕ) •
      F i (i.castSucc.succAbove k)))
  have hterm : ∀ (k : Fin (m + 2)) (y : Fin (m + 1)),
      (-1 : ℤ) ^ ((k.succAbove y : Fin (m + 2)) : ℕ) •
        ((-1 : ℤ) ^ (((k.succAbove y).castSucc.succAbove k : Fin (m + 3)) : ℕ) •
          F (k.succAbove y) ((k.succAbove y).castSucc.succAbove k)) =
      -((-1 : ℤ) ^ (k : ℕ) • ((-1 : ℤ) ^ (y : ℕ) • Q k y)) := by
    intro k y
    rcases lt_or_ge y.castSucc k with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le), h4 y k h,
        Fin.val_succ, Fin.val_castSucc, pow_succ]
      simp only [smul_smul]
      rw [show (-1 : ℤ) ^ (y : ℕ) * ((-1) ^ (k : ℕ) * -1) = -((-1) ^ (k : ℕ) * (-1) ^ (y : ℕ)) by
        ring, neg_smul]
    · rw [Fin.succAbove_of_le_castSucc _ _ h,
        Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_castSucc_iff.2 (Fin.le_castSucc_iff.1 h)), h3 y k h,
        Fin.val_succ, Fin.val_castSucc, pow_succ]
      simp only [smul_smul]
      rw [show (-1 : ℤ) ^ (y : ℕ) * -1 * (-1) ^ (k : ℕ) = -((-1) ^ (k : ℕ) * (-1) ^ (y : ℕ)) by
        ring, neg_smul]
  simp only [hsplit, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  beta_reduce at hswap
  rw [hswap]
  simp only [hterm, Finset.sum_neg_distrib]
  have e1 : ∀ i : ℕ, ((-1 : ℤ) ^ i) * (-1) ^ i = 1 := fun i => by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨i, rfl⟩
  have e2 : ∀ i : ℕ, ((-1 : ℤ) ^ i) * (-1) ^ (i + 1) = -1 := fun i => by
    rw [pow_succ, ← mul_assoc, e1]
    norm_num
  simp only [smul_smul, e1, e2, one_smul, neg_one_smul]
  rw [← tele, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  generalize (∑ x : Fin (m + 2), ρ (x : ℕ)) = a
  generalize (∑ x : Fin (m + 2), ρ ((x : ℕ) + 1)) = b
  generalize (∑ k : Fin (m + 2), ∑ y : Fin (m + 1),
    ((-1 : ℤ) ^ (k : ℕ) * (-1) ^ (y : ℕ)) • Q k y) = q
  abel

/-! ### The prism operator -/

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The `i`-th simplex of the prism over the singular simplex `σ` along `H`: the map
`s ↦ H (height of s, σ (projection of s))` on the `i`-th simplex `prismMap i` of the prism. -/
def prismSimplex (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of Y)) _⦋n + 1⦌ :=
  SingularSimplex.ofMap
    ((H.comp (ContinuousMap.prodMk ContinuousMap.snd
      ((SingularSimplex.toMap σ).comp ContinuousMap.fst))).comp (prismMap i))

/-- The prism operator of a map `H` on `[0, 1] × X`: a singular simplex `σ` goes to the
alternating sum of the simplices of the prism over `σ`. -/
def prismOperator (H : C(unitInterval × X, Y)) (n : ℕ) :
    singularChain X n →ₗ[ℤ] singularChain Y (n + 1) :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (prismSimplex H σ i) (1 : ℤ)

/-- The map `x ↦ H (t, x)`. -/
def homotopySlice (H : C(unitInterval × X, Y)) (t : unitInterval) : C(X, Y) :=
  H.comp ⟨fun x => (t, x), by fun_prop⟩

/-! ### The faces of the simplices of the prism -/

/-- The level `l` of the prism over the singular simplex `σ` along `H`: the simplex
`t ↦ H (height of t, σ t)` over the graph `prismLevel l`, a common face of two consecutive
simplices of the prism. -/
def prismLevelSimplex (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (l : ℕ) :
    (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  SingularSimplex.ofMap
    ((H.comp (ContinuousMap.prodMk ContinuousMap.snd
      ((SingularSimplex.toMap σ).comp ContinuousMap.fst))).comp (prismLevel l))

/-- The face of the `i`-th simplex of the prism opposite to its vertex `i` is the level `i`. -/
theorem δ_castSucc_prismSimplex (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i.castSucc (prismSimplex H σ i) =
      prismLevelSimplex H σ i := by
  rw [prismSimplex, SingularSimplex.δ_ofMap]
  exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t =>
    congrArg (H.comp (ContinuousMap.prodMk ContinuousMap.snd
      ((SingularSimplex.toMap σ).comp ContinuousMap.fst))) (prismMap_map_castSucc i t))

/-- The face of the `i`-th simplex of the prism opposite to its vertex `i + 1` is the level
`i + 1`. -/
theorem δ_succ_prismSimplex (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i.succ (prismSimplex H σ i) =
      prismLevelSimplex H σ ((i : ℕ) + 1) := by
  rw [prismSimplex, SingularSimplex.δ_ofMap]
  exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t =>
    congrArg (H.comp (ContinuousMap.prodMk ContinuousMap.snd
      ((SingularSimplex.toMap σ).comp ContinuousMap.fst))) (prismMap_map_succ i t))

/-- The image of a simplex under a continuous map is the simplex of the composition. -/
theorem singularSimplexMap_eq_ofMap (n : ℕ) (f : C(X, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularSimplexMap n f σ = SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ)) :=
  (SingularSimplex.ofMap_toMap _).symm

/-- The level `0` of the prism over `σ` is the simplex `σ` at the end `1` of the homotopy. -/
theorem prismLevelSimplex_zero (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    prismLevelSimplex H σ 0 = singularSimplexMap n (homotopySlice H 1) σ := by
  rw [singularSimplexMap_eq_ofMap, prismLevelSimplex]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
  change H ((prismLevel 0 t).2, SingularSimplex.toMap σ (prismLevel 0 t).1) = _
  rw [prismLevel_zero]
  rfl

/-- The last level of the prism over `σ` is the simplex `σ` at the end `0` of the homotopy. -/
theorem prismLevelSimplex_succ (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    prismLevelSimplex H σ (n + 1) = singularSimplexMap n (homotopySlice H 0) σ := by
  rw [singularSimplexMap_eq_ofMap, prismLevelSimplex]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
  change H ((prismLevel (n + 1) t).2, SingularSimplex.toMap σ (prismLevel (n + 1) t).1) = _
  rw [prismLevel_succ]
  rfl

/-- The continuous map underlying a face of a singular simplex. -/
private theorem toMap_δ_eq_comp {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (k : Fin (n + 2)) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) =
      (SingularSimplex.toMap σ).comp
        ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩ := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap]
  rw [SingularSimplex.toMap_ofMap]

/-- A face of a simplex of the prism below its two levels is a simplex of the prism over a face:
for `k ≤ i`, the face opposite to the vertex `k` of the `(i + 1)`-st simplex of the prism over
`σ` is the `i`-th simplex of the prism over the `k`-th face of `σ`. -/
theorem δ_castSucc_prismSimplex_succ (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) {i : Fin (n + 1)} {k : Fin (n + 2)}
    (h : k ≤ i.castSucc) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ k.castSucc (prismSimplex H σ i.succ) =
      prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) i := by
  rw [prismSimplex, SingularSimplex.δ_ofMap, prismSimplex, toMap_δ_eq_comp]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
  change H ((prismMap i.succ (stdSimplex.map k.castSucc.succAbove t)).2,
      SingularSimplex.toMap σ (prismMap i.succ (stdSimplex.map k.castSucc.succAbove t)).1) =
    H ((prismMap i t).2, SingularSimplex.toMap σ (stdSimplex.map k.succAbove (prismMap i t).1))
  have e1 : (prismMap i.succ (stdSimplex.map k.castSucc.succAbove t)).1 =
      stdSimplex.map k.succAbove (prismMap i t).1 := by
    change stdSimplex.map i.succ.predAbove (stdSimplex.map k.castSucc.succAbove t) =
      stdSimplex.map k.succAbove (stdSimplex.map i.predAbove t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun f => stdSimplex.map f t)
      (funext fun x => predAbove_succ_comp_succAbove_castSucc h x)
  have e2 : (prismMap i.succ (stdSimplex.map k.castSucc.succAbove t)).2 = (prismMap i t).2 := by
    have hset : (Finset.univ.filter fun x : Fin (n + 2) => k.castSucc.succAbove x ∈
        Finset.univ.filter fun l : Fin (n + 3) => i.succ.castSucc < l) =
        Finset.univ.filter fun l : Fin (n + 2) => i.castSucc < l := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h' := Fin.le_def.1 h
      rcases lt_or_ge x.castSucc k.castSucc with hx | hx
      · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
        have hx' := Fin.lt_def.1 hx
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hx' h' ⊢
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ hx]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        omega
    change coordSum _ (stdSimplex.map k.castSucc.succAbove t) = coordSum _ t
    rw [coordSum_map, hset]
  rw [e1, e2]

/-- A face of a simplex of the prism above its two levels is a simplex of the prism over a face:
for `i < k`, the face opposite to the vertex `k + 1` of the `i`-th simplex of the prism over `σ`
is the `i`-th simplex of the prism over the `k`-th face of `σ`. -/
theorem δ_succ_prismSimplex_castSucc (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) {i : Fin (n + 1)} {k : Fin (n + 2)}
    (h : i.castSucc < k) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ k.succ (prismSimplex H σ i.castSucc) =
      prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) i := by
  rw [prismSimplex, SingularSimplex.δ_ofMap, prismSimplex, toMap_δ_eq_comp]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
  change H ((prismMap i.castSucc (stdSimplex.map k.succ.succAbove t)).2,
      SingularSimplex.toMap σ (prismMap i.castSucc (stdSimplex.map k.succ.succAbove t)).1) =
    H ((prismMap i t).2, SingularSimplex.toMap σ (stdSimplex.map k.succAbove (prismMap i t).1))
  have e1 : (prismMap i.castSucc (stdSimplex.map k.succ.succAbove t)).1 =
      stdSimplex.map k.succAbove (prismMap i t).1 := by
    change stdSimplex.map i.castSucc.predAbove (stdSimplex.map k.succ.succAbove t) =
      stdSimplex.map k.succAbove (stdSimplex.map i.predAbove t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun f => stdSimplex.map f t)
      (funext fun x => predAbove_castSucc_comp_succAbove_succ h x)
  have e2 : (prismMap i.castSucc (stdSimplex.map k.succ.succAbove t)).2 = (prismMap i t).2 := by
    have hset : (Finset.univ.filter fun x : Fin (n + 2) => k.succ.succAbove x ∈
        Finset.univ.filter fun l : Fin (n + 3) => i.castSucc.castSucc < l) =
        Finset.univ.filter fun l : Fin (n + 2) => i.castSucc < l := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h' := Fin.lt_def.1 h
      rcases lt_or_ge x.castSucc k.succ with hx | hx
      · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
        simp only [Fin.lt_def, Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ hx]
        have hx' := Fin.le_def.1 hx
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hx' h' ⊢
        omega
    change coordSum _ (stdSimplex.map k.succ.succAbove t) = coordSum _ t
    rw [coordSum_map, hset]
  rw [e1, e2]

/-- The prism over a multiple of a singular simplex. -/
theorem prismOperator_single (H : C(unitInterval × X, Y)) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a : ℤ) :
    prismOperator H n (Finsupp.single σ a) =
      a • ∑ i : Fin (n + 1),
        (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (prismSimplex H σ i) (1 : ℤ) := by
  rw [prismOperator, Finsupp.linearCombination_single]

/-- **The prism identity**, in positive degrees: `∂ P + P ∂ = H₁ - H₀`. -/
theorem singularChainBoundary_prismOperator_succ (H : C(unitInterval × X, Y)) (n : ℕ)
    (c : singularChain X (n + 1)) :
    singularChainBoundary Y (n + 2) (prismOperator H (n + 1) c) =
      singularChainPush (n + 1) (homotopySlice H 1) c -
          singularChainPush (n + 1) (homotopySlice H 0) c -
        prismOperator H n (singularChainBoundary X (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, hc, hc']
    abel
  | single σ a =>
    have key : singularChainBoundary Y (n + 2)
        (prismOperator H (n + 1) (Finsupp.single σ 1)) =
        singularChainPush (n + 1) (homotopySlice H 1) (Finsupp.single σ 1) -
          singularChainPush (n + 1) (homotopySlice H 0) (Finsupp.single σ 1) -
          prismOperator H n (singularChainBoundary X (n + 1) (Finsupp.single σ 1)) := by
      rw [prismOperator_single, one_smul, map_sum]
      simp only [map_smul, singularChainBoundary_single_succ]
      rw [sum_prism_faces n
        (fun i j => Finsupp.single
          ((TopCat.toSSet.obj (TopCat.of Y)).δ j (prismSimplex H σ i)) (1 : ℤ))
        (fun k i => Finsupp.single
          (prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) i) (1 : ℤ))
        (fun l => Finsupp.single (prismLevelSimplex H σ l) (1 : ℤ))
        (fun i => by rw [δ_castSucc_prismSimplex])
        (fun i => by rw [δ_succ_prismSimplex])
        (fun i k h => by rw [δ_castSucc_prismSimplex_succ H σ h])
        (fun i k h => by rw [δ_succ_prismSimplex_castSucc H σ h])]
      have hlast : prismLevelSimplex H σ (n + 2) =
          singularSimplexMap (n + 1) (homotopySlice H 0) σ := prismLevelSimplex_succ H σ
      rw [prismLevelSimplex_zero, hlast, singularChainPush_single, singularChainPush_single,
        map_sum]
      simp only [map_smul, prismOperator_single, one_smul]
    have e : (Finsupp.single σ a : singularChain X (n + 1)) = a • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    simp only [map_smul, key, smul_sub]

/-- **The prism identity**, in degree zero: `∂ P = H₁ - H₀`. -/
theorem singularChainBoundary_prismOperator_zero (H : C(unitInterval × X, Y))
    (c : singularChain X 0) :
    singularChainBoundary Y 1 (prismOperator H 0 c) =
      singularChainPush 0 (homotopySlice H 1) c - singularChainPush 0 (homotopySlice H 0) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, hc, hc']
    abel
  | single σ a =>
    have key : singularChainBoundary Y 1 (prismOperator H 0 (Finsupp.single σ 1)) =
        singularChainPush 0 (homotopySlice H 1) (Finsupp.single σ 1) -
          singularChainPush 0 (homotopySlice H 0) (Finsupp.single σ 1) := by
      have h0 : (TopCat.toSSet.obj (TopCat.of Y)).δ 0 (prismSimplex H σ 0) =
          singularSimplexMap 0 (homotopySlice H 1) σ :=
        (δ_castSucc_prismSimplex H σ 0).trans (prismLevelSimplex_zero H σ)
      have h1 : (TopCat.toSSet.obj (TopCat.of Y)).δ 1 (prismSimplex H σ 0) =
          singularSimplexMap 0 (homotopySlice H 0) σ :=
        (δ_succ_prismSimplex H σ 0).trans (prismLevelSimplex_succ H σ)
      rw [prismOperator_single, one_smul, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rw [singularChainBoundary_single_succ, Fin.sum_univ_two, singularChainPush_single,
        singularChainPush_single, h0, h1]
      simp [sub_eq_add_neg]
    have e : (Finsupp.single σ a : singularChain X 0) = a • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    simp only [map_smul, key, smul_sub]

/-- The prism over a chain carried by `S` is carried by every set which contains
`H ([0, 1] × S)`. -/
theorem prismOperator_mem_singularChainsIn (H : C(unitInterval × X, Y)) (n : ℕ) {S : Set X}
    {T : Set Y} (h : ∀ x ∈ S, ∀ t, H (t, x) ∈ T) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : prismOperator H n c ∈ singularChainsIn Y T (n + 1) := by
  obtain ⟨c', rfl⟩ := hc
  induction c' using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add c c' hc hc' =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hc hc'
  | single τ a =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, prismOperator_single]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
    rw [prismSimplex, SingularSimplex.toMap_ofMap]
    exact h _ (SingularSimplex.toMap τ (prismMap i t).1).2 _

end AlgebraicTopology
