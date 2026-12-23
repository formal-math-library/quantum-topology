import Canon.Cluster.FeedTransformation
import Canon.Lemmas.Cluster.QuantumXTorus
import Canon.Lemmas.QuantumTorus.RankTwoRun
import Canon.Models.Cluster.QuantumDoubleKronecker

/-!
# The polygons of quantum mutations

Let `i` and `j` be two indices of a feed.  Mutate the feed in the direction `j`, exchange the two
indices, and repeat.  If `ε i j = -(p * ε j i) = -p` for `p = 0, 1, 2, 3`, then after `h + 2` steps,
for `h = 2, 3, 4, 6`, the quantum mutations return every generator `X l` to itself.  The proof
extends the quantum mutations to the doubles of the feeds, where they are given on monomials, and
applies the periodicity of the sequences of rank two.

## Main definitions and results

* `Cluster.IsQuantumDouble.IsMutationRun F i j`: the feeds `F 0, F 1, …` arise in this way.
* `Cluster.IsQuantumDouble.exists_isMutationRun`: every feed begins such a sequence.
* `Cluster.IsQuantumDouble.IsMutationRun.xImage`: the images of the generators.
* `Cluster.IsQuantumDouble.IsMutationRun.xImage_polygon`: the generators return.
-/

noncomputable section

namespace Cluster.IsQuantumDouble

open Feed Feed.QuantumTorus IsQuantumXVariety LaurentPolynomial QuantumXVarietySanity
open RationalFeed.ClusterTransformation
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each feed `F (n + 1)` is the mutation of `F n` in the direction `j`, with the indices `i` and
`j` exchanged. -/
structure IsMutationRun (F : ℕ → Feed I) (i j : I) : Prop where
  /-- The multipliers of the next feed. -/
  d_swap : ∀ n a, (F (n + 1)).d (Equiv.swap i j a) = (F n).d a
  /-- The matrix of the next feed. -/
  ε_swap : ∀ n a b, (F (n + 1)).ε (Equiv.swap i j a) (Equiv.swap i j b) =
    matrixMutation id (F n).ε j a b

/-- Every feed begins a sequence of mutated feeds. -/
theorem exists_isMutationRun (f : Feed I) (i j : I) :
    ∃ F : ℕ → Feed I, F 0 = f ∧ IsMutationRun F i j := by
  have h : ∀ f : Feed I, ∃ f' : Feed I, (∀ a, f'.d (Equiv.swap i j a) = f.d a) ∧
      ∀ a b, f'.ε (Equiv.swap i j a) (Equiv.swap i j b) = matrixMutation id f.ε j a b := fun f => by
    have h1 : mutationMatrix f.toRationalFeed.ε j = matrixMutation id f.ε j := by
      ext a b
      simp [mutationMatrix, matrixMutation, toRationalFeed]
    have h2 := mutationMatrix_skew f.toRationalFeed j
    rw [h1] at h2
    exact ⟨⟨fun a b => matrixMutation id f.ε j (Equiv.swap i j a) (Equiv.swap i j b),
      fun a => f.d (Equiv.swap i j a), fun a => f.d_pos _, fun a b => h2 _ _⟩,
      fun a => by simp, fun a b => by simp⟩
  choose s h1 h2 using h
  refine ⟨fun n => s^[n] f, rfl, fun n a => ?_, fun n a b => ?_⟩
  · rw [Function.iterate_succ_apply']
    exact h1 _ a
  · rw [Function.iterate_succ_apply']
    exact h2 _ a b

/-- The exponents of the monomial part of the quantum mutation in the direction `j`, after the
exchange of the indices `i` and `j`. -/
def runLattice (ε : Matrix I I ℤ) (i j : I) : (I → ℤ) →+ (I → ℤ) where
  toFun x := x ∘ Equiv.swap i j + (∑ l, coeffX ε j l * x (Equiv.swap i j l)) • Pi.single j 1
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
    ext l
    simp
    ring

/-- The map `runLattice` is the restriction of that of the doubles. -/
theorem latticeMap_xInclusion (ε : Matrix I I ℤ) (i j : I) (x : I → ℤ) :
    latticeMap ε j (relabelLattice (Equiv.sumCongr (Equiv.swap i j) (Equiv.swap i j))
      (xInclusion I x)) = xInclusion I (runLattice ε i j x) := by
  ext (l | l)
  · rw [latticeMap_apply_inl]
    simp [relabelLattice_apply, xInclusion]
  · rw [latticeMap_apply_inr]
    by_cases hl : l = j
    · subst hl
      simp [relabelLattice_apply, xInclusion, runLattice]
    · simp [relabelLattice_apply, xInclusion, runLattice, hl]

/-- The form of a feed on a basis vector. -/
theorem form_single (f : Feed I) (k : I) (x : I → ℤ) :
    f.torusForm x (Pi.single k 1) = ((lcmD f / f.d k : ℕ) : ℤ) * ∑ l, f.ε l k * x l := by
  rw [← form_xInclusion, xInclusion_single, form_single_inr, expX_apply]
  simp [xInclusion]

omit [DecidableEq I] in
/-- The quotient of the least common multiple of the multipliers by a multiplier is not zero. -/
theorem lcmD_div_ne_zero (f : Feed I) (k : I) : ((lcmD f / f.d k : ℕ) : ℤ) ≠ 0 :=
  Int.natCast_ne_zero.2
    (Nat.div_pos (Nat.le_of_dvd (lcmD_pos f) (d_dvd_lcmD f k)) (f.d_pos k)).ne'

namespace IsMutationRun

variable {F : ℕ → Feed I} {i j : I}

/-- The composite of the first `n` quantum mutations of the doubles. -/
def hom (h : IsMutationRun F i j) :
    ∀ n, (doubleFeed (F n)).SkewField →ₐ[ℚ[T;T⁻¹]] (doubleFeed (F 0)).SkewField
  | 0 => AlgHom.id _ _
  | n + 1 => (h.hom n).comp
    (relabelMutation (F n) (F (n + 1)) j (Equiv.swap i j) (h.d_swap n) (h.ε_swap n)).toAlgHom

/-- The images of the monomials in the generators `X` under these composites. -/
def monomial (h : IsMutationRun F i j) (n : ℕ) (x : I → ℤ) : (doubleFeed (F 0)).SkewField :=
  h.hom n (gen (F n) (xInclusion I x))

/-- The images of the monomials under one more mutation. -/
theorem monomial_succ (h : IsMutationRun F i j) (n : ℕ) (x : I → ℤ) :
    h.monomial (n + 1) x = (dilogRatio (qk (F n) j) (h.monomial n (Pi.single j 1))
      (∑ l, (F n).ε l j * x (Equiv.swap i j l)))⁻¹ * h.monomial n (runLattice (F n).ε i j x) := by
  have h1 : h.monomial (n + 1) x = h.hom n (relabelMutation (F n) (F (n + 1)) j (Equiv.swap i j)
      (h.d_swap n) (h.ε_swap n) (gen (F (n + 1)) (xInclusion I x))) := rfl
  have h2 : relabelLattice (Equiv.sumCongr (Equiv.swap i j) (Equiv.swap i j)) (xInclusion I x)
      (Sum.inl j) = 0 := by
    simp [relabelLattice_apply, xInclusion]
  rw [h1, relabelMutation_gen, mutationImageGen, latticeMap_xInclusion, h2, dilogRatio_zero,
    one_mul, add_zero, map_mul, map_inv₀, DilogTwist.map_ratio, monomial, xInclusion_single]
  rfl

/-- The images of the monomials multiply with the form of the feed. -/
theorem isTwisted_monomial (h : IsMutationRun F i j) (n : ℕ) :
    IsTwisted laurentRoot (F n).torusForm (h.monomial n) := by
  have h1 := (isTwisted_gen (F n)).map (h.hom n)
  refine ⟨?_, fun x y => ?_⟩
  · rw [monomial, map_zero]
    exact h1.map_zero
  · have h2 := h1.mul (xInclusion I x) (xInclusion I y)
    rw [form_xInclusion, ← map_add] at h2
    exact h2

/-- The map `runLattice` carries the form of the next feed to that of the feed. -/
theorem form_runLattice (h : IsMutationRun F i j) (n : ℕ) (x y : I → ℤ) :
    (F n).torusForm (runLattice (F n).ε i j x) (runLattice (F n).ε i j y) =
      (F (n + 1)).torusForm x y := by
  rw [← form_xInclusion, ← latticeMap_xInclusion, ← latticeMap_xInclusion,
    form_latticeMap (F n) (pullFeed (Equiv.swap i j) (F (n + 1))) j (funext (h.d_swap n))
      (Matrix.ext (h.ε_swap n)),
    form_relabelLattice (doubleFeed (pullFeed (Equiv.swap i j) (F (n + 1))))
      (doubleFeed (F (n + 1))) _
      (doubleFeed_ε_sumCongr _ _ _ (pullFeed_ε (Equiv.swap i j) (F (n + 1))))
      (doubleFeed_d_sumCongr _ _ _ (pullFeed_d (Equiv.swap i j) (F (n + 1)))), form_xInclusion]

/-- The feeds have the same least common multiple of the multipliers. -/
theorem lcmD_eq (h : IsMutationRun F i j) (n : ℕ) : lcmD (F n) = lcmD (F 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lcmD_congr (F n) (F (n + 1)) (Equiv.swap i j) (h.d_swap n), ih]

/-- The multipliers of `i` and `j` alternate. -/
theorem d_eq (h : IsMutationRun F i j) (n : ℕ) :
    (F n).d j = (if Even n then (F 0).d j else (F 0).d i) ∧
      (F n).d i = if Even n then (F 0).d i else (F 0).d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.d_swap n i
    have h2 := h.d_swap n j
    rw [Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_right] at h2
    rw [h1, h2, ih.1, ih.2]
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]

/-- The entries of the matrix at `i` and `j` alternate. -/
theorem ε_eq (h : IsMutationRun F i j) (n : ℕ) :
    (F n).ε i j = (if Even n then (F 0).ε i j else -(F 0).ε j i) ∧
      (F n).ε j i = if Even n then (F 0).ε j i else -(F 0).ε i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.ε_swap n i j
    have h2 := h.ε_swap n j i
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, matrixMutation_apply_right] at h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, matrixMutation_apply_left] at h2
    rw [h1, h2, ih.1, ih.2]
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]

/-- The quotients `N / d i` and `N / d j`, for the least common multiple `N` of the multipliers,
alternate and differ by the factor `p` if `ε i j = -p` and `ε j i = 1`. -/
theorem scale_eq (h : IsMutationRun F i j) {p : ℕ} (h1 : (F 0).ε i j = -(p : ℤ))
    (h2 : (F 0).ε j i = 1) (n : ℕ) :
    ((lcmD (F n) / (F n).d j : ℕ) : ℤ) = (if Even n then ((lcmD (F 0) / (F 0).d j : ℕ) : ℤ) else
      p * ((lcmD (F 0) / (F 0).d j : ℕ) : ℤ)) ∧
    ((lcmD (F n) / (F n).d i : ℕ) : ℤ) = if Even n then
      p * ((lcmD (F 0) / (F 0).d j : ℕ) : ℤ) else ((lcmD (F 0) / (F 0).d j : ℕ) : ℤ) := by
  have h3 := scaledSkew_antisymm (F 0) i j
  rw [scaledSkew, scaledSkew, h1, h2, one_mul, neg_mul, neg_inj] at h3
  rw [h.lcmD_eq n, (h.d_eq n).1, (h.d_eq n).2]
  split_ifs
  · exact ⟨rfl, h3.symm⟩
  · exact ⟨h3.symm, rfl⟩

/-- If `ε i j = -p` and `ε j i = 1`, the images of the monomials are a run of rank two. -/
theorem isRankTwoRun (h : IsMutationRun F i j) (hij : i ≠ j) {p : ℕ}
    (h1 : (F 0).ε i j = -(p : ℤ)) (h2 : (F 0).ε j i = 1) :
    IsRankTwoRun laurentRoot p ((lcmD (F 0) / (F 0).d j : ℕ) : ℤ) (Pi.single j 1) (Pi.single i 1)
      (fun n => (F n).torusForm) (fun n => runLattice (F n).ε i j)
      (fun n x => ∑ l, (F n).ε l j * x (Equiv.swap i j l)) h.monomial where
  twisted := h.isTwisted_monomial
  form_self n := (F n).torusForm_self
  form_map n x y := h.form_runLattice n x y
  form_fst_snd n := by
    rw [form_single]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [(h.scale_eq h1 h2 n).2, (h.ε_eq n).2, h1, h2]
    split_ifs <;> simp [mul_comm]
  map_fst n := by
    have hneg : (F n).ε i j ≤ 0 := by
      rw [(h.ε_eq n).1, h1, h2]
      split_ifs <;> simp
    ext l
    simp [runLattice, Pi.single_apply, coeffX_of_ne _ hij, hneg, Equiv.swap_apply_eq_iff]
  map_snd n := by
    ext l
    by_cases hl : l = j <;>
      simp [runLattice, Pi.single_apply, coeffX_self, Equiv.swap_apply_eq_iff, hl]
  exists_map_eq n x := by
    refine ⟨x i - x j + ∑ l, coeffX (F n).ε j l * x (Equiv.swap i j l), x j - x i, ?_⟩
    ext l
    rcases eq_or_ne l j with rfl | hlj
    · simp [runLattice, hij]
      ring
    rcases eq_or_ne l i with rfl | hli
    · simp [runLattice, hlj]
    · simp [runLattice, hlj, hli, Equiv.swap_apply_of_ne_of_ne]
  form_snd n x := by
    rw [form_single, (h.scale_eq h1 h2 (n + 1)).2, ← Equiv.sum_comp (Equiv.swap i j)]
    have h3 : ∀ l, (F (n + 1)).ε (Equiv.swap i j l) i = -(F n).ε l j := fun l => by
      have h4 := h.ε_swap n l j
      rwa [Equiv.swap_apply_right, matrixMutation_apply_right] at h4
    simp only [h3, neg_mul, Finset.sum_neg_distrib, mul_neg, Nat.even_add_one, ite_not]
  apply_succ n x := by
    rw [h.monomial_succ, qk, ← zpow_natCast, (h.scale_eq h1 h2 n).1]

/-- The images of the generators of the feeds `F n` in a division ring under the composites of the
first `n` quantum mutations, when `t` is the image of `q ^ (1 / N)` and `x l` that of `X l` for the
feed `F 0`. -/
def xImage (F : ℕ → Feed I) (i j : I) {D : Type*} [DivisionRing D] (t : D) (x : I → D) :
    ℕ → I → D
  | 0 => x
  | n + 1 => fun l => mutationImage (F n) t (xImage F i j t x n) j (Equiv.swap i j l)

/-- The images under one more mutation. -/
theorem xImage_succ (F : ℕ → Feed I) (i j : I) {D : Type*} [DivisionRing D] (t : D) (x : I → D)
    (n : ℕ) (l : I) : xImage F i j t x (n + 1) (Equiv.swap i j l) =
      mutationImage (F n) t (xImage F i j t x n) j l :=
  congrArg (mutationImage (F n) t (xImage F i j t x n) j) (Equiv.swap_apply_self i j l)

/-- A homomorphism of division rings carries images to images. -/
theorem map_xImage (F : ℕ → Feed I) (i j : I) {D D' : Type*} [DivisionRing D] [DivisionRing D']
    (ψ : D →+* D') (t : D) (x : I → D) (n : ℕ) (l : I) :
    ψ (xImage F i j t x n l) = xImage F i j (ψ t) (fun l => ψ (x l)) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    exact (map_mutationImage (F n) ψ t (xImage F i j t x n) j (Equiv.swap i j l)).trans
      (congrArg (fun Y => mutationImage (F n) (ψ t) Y j (Equiv.swap i j l)) (funext ih))

/-- The images of the generators of the doubles. -/
theorem hom_X (h : IsMutationRun F i j) (n : ℕ) (l : I) : h.hom n (X (F n) l) =
    xImage F i j (SkewField.qRoot (doubleFeed (F 0))) (X (F 0)) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ := (Equiv.swap i j).surjective l
    have h1 : h.hom (n + 1) (X (F (n + 1)) (Equiv.swap i j m)) =
        h.hom n (relabelMutation (F n) (F (n + 1)) j (Equiv.swap i j) (h.d_swap n) (h.ε_swap n)
          (X (F (n + 1)) (Equiv.swap i j m))) := rfl
    rw [h1, relabelMutation_X, xImage_succ]
    exact (map_mutationImage (F n) (h.hom n : _ →+* (doubleFeed (F 0)).SkewField)
      (SkewField.qRoot (doubleFeed (F n))) (X (F n)) j m).trans
      (congrArg₂ (fun t Y => mutationImage (F n) t Y j m) ((h.hom n).commutes _) (funext ih))

/-- If the monomials of the doubles return, then so do the generators of the feed. -/
theorem xImage_eq_of_monomial_eq (h : IsMutationRun F i j) {n : ℕ}
    (hm : ∀ x, h.monomial n x = h.monomial 0 x) (l : I) :
    xImage F i j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) n l = SkewField.X (F 0) l := by
  refine xEmbedding_injective (F 0) ?_
  have h1 := hm (Pi.single l 1)
  rw [monomial, monomial, xInclusion_single, ← X_eq_gen, ← X_eq_gen] at h1
  refine (map_xImage F i j (xEmbedding (F 0) : (F 0).SkewField →+* (doubleFeed (F 0)).SkewField)
    _ _ n l).trans ?_
  refine Eq.trans ?_ ((h.hom_X n l).symm.trans (h1.trans (xEmbedding_X (F 0) l).symm))
  exact congrArg₂ (fun t Y => xImage F i j t Y n l) (xEmbedding_qRoot (F 0))
    (funext (xEmbedding_X (F 0)))

/-- The pentagon, the hexagon and the octagon: the generators return if `ε i j = -p` and
`ε j i = 1` for `p = 1, 2, 3`. -/
theorem xImage_eq_of_ne_zero (h : IsMutationRun F i j) (hij : i ≠ j) {p : Fin 4} (hp : p ≠ 0)
    (h1 : (F 0).ε i j = -(p : ℤ)) (h2 : (F 0).ε j i = 1) (hF : F (![2, 3, 4, 6] p + 2) = F 0)
    (l : I) : xImage F i j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) (![2, 3, 4, 6] p + 2) l =
      SkewField.X (F 0) l := by
  have h3 := h.isRankTwoRun hij h1 h2
  have hc := lcmD_div_ne_zero (F 0) j
  refine h.xImage_eq_of_monomial_eq (fun x => ?_) l
  fin_cases p
  · exact absurd rfl hp
  · exact h3.eq_five hc (congrArg torusForm hF) x
  · exact h3.eq_six hc (congrArg torusForm hF) x
  · exact h3.eq_eight hc (congrArg torusForm hF) x

/-- An element that commutes with `q` and `x` commutes with the factor of the quantum mutation
formula. -/
theorem commute_mutationFactor {D : Type*} [DivisionRing D] {q x y : D} (hq : Commute q y)
    (hx : Commute x y) (e : ℤ) : Commute (mutationFactor q x e) y :=
  Commute.list_prod_left _ _ fun z hz => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact ((Commute.one_left y).add_left
      ((hq.pow_left _).mul_left (hx.zpow_left₀ _))).zpow_left₀ _

omit [DecidableEq I] in
/-- The powers of `q ^ (1 / N)` are central. -/
theorem commute_qRoot_pow (f : Feed I) (n : ℕ) (y : f.SkewField) :
    Commute (SkewField.qRoot f ^ n) y :=
  (show Commute (SkewField.qRoot f) y from QuantumTorusCatSanity.qRoot_central f y).pow_left n

/-- The square: the generators return if `ε i j = 0` for two distinct indices. -/
theorem xImage_of_eq_zero (h : IsMutationRun F i j) (hij : i ≠ j) (h1 : (F 0).ε i j = 0)
    (h2 : (F 0).ε j i = 0) (l : I) :
    xImage F i j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) 4 l = SkewField.X (F 0) l := by
  obtain ⟨y, hy⟩ : ∃ y, y = xImage F i j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) := ⟨_, rfl⟩
  have hs : ∀ n l, y (n + 1) (Equiv.swap i j l) =
      mutationImage (F n) (SkewField.qRoot (F 0)) (y n) j l := fun n l => by
    rw [hy, xImage_succ]
  have h0 : y 0 = SkewField.X (F 0) := congrFun hy 0
  rw [← hy]
  have hε : ∀ n, (F n).ε i j = 0 := fun n => by
    rw [(h.ε_eq n).1, h1, h2, neg_zero, ite_self]
  have hε' : ∀ n, (F n).ε j i = 0 := fun n => by
    rw [(h.ε_eq n).2, h1, h2, neg_zero, ite_self]
  have e1 : ∀ n, y (n + 1) i = (y n j)⁻¹ := fun n => by
    have h3 := hs n j
    rwa [Equiv.swap_apply_right, mutationImage_self] at h3
  have e2 : ∀ n, y (n + 1) j = y n i := fun n => by
    have h3 := hs n i
    rwa [Equiv.swap_apply_left, mutationImage_of_ne _ _ _ hij, hε, mutationFactor_zero,
      mul_one] at h3
  rcases eq_or_ne l i with rfl | hli
  · rw [e1, e2, e1, e2, inv_inv, h0]
  rcases eq_or_ne l j with rfl | hlj
  · rw [e2, e1, e2, e1, inv_inv, h0]
  have hsw : Equiv.swap i j l = l := Equiv.swap_apply_of_ne_of_ne hli hlj
  have e3 : ∀ n, y (n + 1) l = y n l *
      mutationFactor (SkewField.qRoot (F 0) ^ (lcmD (F n) / (F n).d j)) (y n j)
        ((F n).ε l j) := fun n => by
    have h3 := hs n l
    rwa [hsw, mutationImage_of_ne _ _ _ hlj] at h3
  have e4 : ∀ n, (F (n + 1)).ε l j = (F n).ε l i := fun n => by
    have h3 := h.ε_swap n l i
    rw [hsw, Equiv.swap_apply_left, matrixMutation_of_ne _ _ _ _ _ hlj hij] at h3
    simpa [hε'] using h3
  have e5 : ∀ n, (F (n + 1)).ε l i = -(F n).ε l j := fun n => by
    have h3 := h.ε_swap n l j
    rwa [hsw, Equiv.swap_apply_right, matrixMutation_apply_right] at h3
  have e6 : ∀ n, lcmD (F (n + 2)) / (F (n + 2)).d j = lcmD (F n) / (F n).d j := fun n => by
    rw [h.lcmD_eq, h.lcmD_eq n, (h.d_eq (n + 2)).1, (h.d_eq n).1]
    simp [Nat.even_add]
  have hX : Commute (SkewField.X (F 0) i) (SkewField.X (F 0) j) := by
    have h3 := QuantumTorusCatSanity.X_mul_X (F 0) i j
    rwa [scaledSkew, h1, zero_mul, mul_zero, zpow_zero, one_mul] at h3
  have hc : Commute (mutationFactor (SkewField.qRoot (F 0) ^ (lcmD (F (0 + 1)) / (F (0 + 1)).d j))
      (SkewField.X (F 0) i) ((F 0).ε l i))
      (mutationFactor (SkewField.qRoot (F 0) ^ (lcmD (F 0) / (F 0).d j))
        (SkewField.X (F 0) j)⁻¹ (-(F 0).ε l j)) :=
    commute_mutationFactor (commute_qRoot_pow _ _ _)
      (commute_mutationFactor (commute_qRoot_pow _ _ _) hX.symm.inv_left₀ _).symm _
  rw [e3 3, e3 2, e3 1, e3 0, e6 1, e6 0, e4 2, e5 1, e4 1, e5 0, e4 0, e2 2, e1 1, e2 1, e2 0,
    e1 0, h0, mul_assoc (_ * _) (mutationFactor _ (SkewField.X (F 0) i) _), hc.eq, ← mul_assoc,
    mul_assoc (SkewField.X (F 0) l), mutationFactor_X_mul_mutationFactor_inv_X, mul_one, mul_assoc,
    mutationFactor_X_mul_mutationFactor_inv_X, mul_one]

/-- Four mutations in the same direction return the generators. -/
theorem xImage_self (h : IsMutationRun F j j) (l : I) :
    xImage F j j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) 4 l = SkewField.X (F 0) l := by
  obtain ⟨y, hy⟩ : ∃ y, y = xImage F j j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) := ⟨_, rfl⟩
  have hs : ∀ n l, y (n + 1) l =
      mutationImage (F n) (SkewField.qRoot (F 0)) (y n) j l := fun n l => by
    have h1 := xImage_succ F j j (SkewField.qRoot (F 0)) (SkewField.X (F 0)) n l
    rwa [Equiv.swap_self, Equiv.refl_apply, ← hy] at h1
  have h0 : y 0 = SkewField.X (F 0) := congrFun hy 0
  rw [← hy]
  have e1 : ∀ n, y (n + 1) j = (y n j)⁻¹ := fun n => by
    rw [hs, mutationImage_self]
  rcases eq_or_ne l j with rfl | hlj
  · rw [e1, e1, e1, e1, inv_inv, inv_inv, h0]
  have e2 : ∀ n, y (n + 1) l = y n l *
      mutationFactor (SkewField.qRoot (F 0) ^ (lcmD (F 0) / (F 0).d j)) (y n j)
        ((F n).ε l j) := fun n => by
    rw [hs, mutationImage_of_ne _ _ _ hlj, h.lcmD_eq, (h.d_eq n).1, ite_self]
  have e3 : ∀ n, (F (n + 1)).ε l j = -(F n).ε l j := fun n => by
    have h3 := h.ε_swap n l j
    rwa [Equiv.swap_self, matrixMutation_apply_right] at h3
  rw [e2 3, e2 2, e2 1, e2 0, e3 2, e3 1, e3 0, e1 2, e1 1, e1 0, h0, inv_inv, neg_neg,
    mul_assoc (SkewField.X (F 0) l), mutationFactor_X_mul_mutationFactor_inv_X, mul_one, mul_assoc,
    mutationFactor_X_mul_mutationFactor_inv_X, mul_one]

/-- The polygon relations of the quantum mutations. -/
theorem xImage_polygon (h : IsMutationRun F i j) {f : Feed I} (h0 : F 0 = f) {p : Fin 4}
    (h1 : f.ε i j = -((p : ℤ) * f.ε j i)) (h2 : f.ε i j = -(p : ℤ))
    (hF : F (![2, 3, 4, 6] p + 2) = f) (l : I) :
    xImage F i j (SkewField.qRoot f) (SkewField.X f) (![2, 3, 4, 6] p + 2) l = SkewField.X f l := by
  subst h0
  rcases eq_or_ne p 0 with rfl | hp
  · have h3 : (F 0).ε i j = 0 := by simpa using h2
    have h4 : (F 0).ε j i = 0 := by
      rw [← scaledSkew_eq_zero_iff, scaledSkew_antisymm, (scaledSkew_eq_zero_iff _ _ _).2 h3,
        neg_zero]
    rcases eq_or_ne i j with rfl | hij
    · exact h.xImage_self l
    · exact h.xImage_of_eq_zero hij h3 h4 l
  · have h3 : (F 0).ε j i = 1 := by
      rw [h2, neg_inj] at h1
      exact (mul_eq_left₀ (Int.natCast_ne_zero.2 (Fin.val_ne_zero_iff.2 hp))).1 h1.symm
    have hij : i ≠ j := by
      rintro rfl
      rw [h2] at h3
      omega
    exact h.xImage_eq_of_ne_zero hij hp h2 h3 hF l

end IsMutationRun

end Cluster.IsQuantumDouble
