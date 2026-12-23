import Canon.Cluster.SemifieldSeed
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# Seeds without labels

In *Cluster algebras II* the cluster of a seed is a finite set.  Its elements are the labels of the
rows and columns of the exchange matrix, and each has a pair of coefficients `p⁺`, `p⁻` with
`p⁺ ⊕ p⁻ = 1`.  Up to the choice of labels, the seeds of `Cluster.SemifieldSeed` are those with a
skew-symmetrizable matrix, and the mutations are the same.

## Main definitions

* `Cluster.SetSeed`: the seeds of *Cluster algebras II*.
* `Cluster.SetSeed.IsMutation`: their mutations.
* `Cluster.SetSeed.IsLabelled T S`: the seed `S` is the seed `T` with labels.

## Main results

* `Cluster.SetSeed.existsUnique_isLabelled`: a seed with labels comes from exactly one without.
* `Cluster.SetSeed.exists_isLabelled_iff`: the seeds that can be labelled.
* `Cluster.SetSeed.IsLabelled.iff_relabelling`: two labellings of a seed.
* `Cluster.SetSeed.IsLabelled.isMutation_iff`: the mutations agree.
-/

noncomputable section

namespace Cluster

open ClusterAlgebra StandardForms.ClusterType

variable (P : Type*) [CoefficientSemifield P] (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- A seed `(x, p, B)` of *Cluster algebras II*, without labels. -/
structure SetSeed where
  /-- The cluster. -/
  x : Set F
  /-- The coefficients `p⁺`. -/
  pos : x → P
  /-- The coefficients `p⁻`. -/
  neg : x → P
  /-- The exchange matrix. -/
  B : Matrix x x ℤ
  /-- The cluster is finite. -/
  finite : x.Finite
  /-- The cluster is algebraically independent over `ℤP`. -/
  algebraicIndependent : AlgebraicIndependent (MonoidAlgebra ℤ P) (Subtype.val : x → F)
  /-- The cluster and `ℤP` generate the field. -/
  generates : Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ x) = ⊤
  /-- The coefficients are normalized. -/
  normalized (z : x) : pos z + neg z = 1
  /-- The exchange matrix is sign-skew-symmetric. -/
  signSkewSymmetric : IsSignSkewSymmetric B

namespace SetSeed

variable {P F} {ι κ : Type*}

/-- The seed `T'` results from the seed `T` by mutation in the direction of the element `z` of the
cluster: the bijection `f` of the clusters replaces `z` by the solution of the exchange relation and
fixes all other elements. -/
def IsMutation (T : SetSeed P F) (z : T.x) (T' : SetSeed P F) : Prop :=
  ∃ f : T.x ≃ T'.x, ((∀ w, w ≠ z → (f w : F) = w) ∧
    (z : F) * f z = SemifieldSeed.coeff (T.pos z) * ∏ᶠ w : T.x, (w : F) ^ (T.B w z).toNat +
      SemifieldSeed.coeff (T.neg z) * ∏ᶠ w : T.x, (w : F) ^ (-T.B w z).toNat) ∧
    (T'.pos (f z) / T'.neg (f z) = T.neg z / T.pos z ∧
      ∀ w, w ≠ z → (0 ≤ T.B z w → T'.pos (f w) / T'.neg (f w) =
          T.pos z ^ T.B z w * (T.pos w / T.neg w)) ∧
        (T.B z w ≤ 0 → T'.pos (f w) / T'.neg (f w) = T.neg z ^ T.B z w * (T.pos w / T.neg w))) ∧
    ∀ v w, (v = z ∨ w = z → T'.B (f v) (f w) = -T.B v w) ∧
      (¬(v = z ∨ w = z) → T'.B (f v) (f w) =
        T.B v w + (|T.B v z| * T.B z w + T.B v z * |T.B z w|) / 2)

/-- The seed `S` is the seed `T` with labels. -/
def IsLabelled (T : SetSeed P F) (S : SemifieldSeed P F ι) : Prop :=
  ∃ e : ι ≃ T.x, (∀ i, (e i : F) = S.x i) ∧ (∀ i, T.pos (e i) / T.neg (e i) = S.y i) ∧
    ∀ i j, T.B (e i) (e j) = S.B i j

/-- Normalized coefficients are determined by their ratio. -/
theorem eq_div_of_add_eq_one {p q : P} (h : p + q = 1) :
    p = p / q / (p / q + 1) ∧ q = 1 / (p / q + 1) := by
  have e : p / q + 1 = q⁻¹ :=
    calc p / q + 1 = p * q⁻¹ + q * q⁻¹ := by rw [div_eq_mul_inv, mul_inv_cancel]
      _ = q⁻¹ := by rw [← CoefficientSemifield.add_mul, h, one_mul]
  simp [e]

/-- The cluster as the set of the values of a labelling. -/
theorem range_eq {T : SetSeed P F} (e : ι ≃ T.x) {x : ι → F} (hx : ∀ i, (e i : F) = x i) :
    Set.range x = T.x := by
  rw [← funext hx]
  exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- Two seeds with the same labelled seed are equal. -/
theorem IsLabelled.unique {T T' : SetSeed P F} {S : SemifieldSeed P F ι} (h : T.IsLabelled S)
    (h' : T'.IsLabelled S) : T = T' := by
  obtain ⟨e, hx, hy, hB⟩ := h
  obtain ⟨e', hx', hy', hB'⟩ := h'
  have hc : T.x = T'.x := (range_eq e hx).symm.trans (range_eq e' hx')
  obtain ⟨x, p, q, B, _, _, _, hn, _⟩ := T
  obtain ⟨x', p', q', B', _, _, _, hn', _⟩ := T'
  obtain rfl : x = x' := hc
  obtain rfl : e = e' := Equiv.ext fun i => Subtype.ext ((hx i).trans (hx' i).symm)
  have hr : ∀ z, p z / q z = p' z / q' z := fun z => by
    obtain ⟨i, rfl⟩ := e.surjective z
    exact (hy i).trans (hy' i).symm
  obtain rfl : p = p' := funext fun z => by
    rw [(eq_div_of_add_eq_one (hn z)).1, (eq_div_of_add_eq_one (hn' z)).1, hr]
  obtain rfl : q = q' := funext fun z => by
    rw [(eq_div_of_add_eq_one (hn z)).2, (eq_div_of_add_eq_one (hn' z)).2, hr]
  obtain rfl : B = B' := by
    ext v w
    obtain ⟨i, rfl⟩ := e.surjective v
    obtain ⟨j, rfl⟩ := e.surjective w
    exact (hB i j).trans (hB' i j).symm
  rfl

/-- A labelled seed comes from exactly one seed without labels. -/
theorem existsUnique_isLabelled [Finite ι] (S : SemifieldSeed P F ι) :
    ∃! T : SetSeed P F, T.IsLabelled S := by
  have hinj : Function.Injective S.x := S.algebraicIndependent.injective
  let e : ι ≃ Set.range S.x := Equiv.ofInjective S.x hinj
  have he : ∀ z, S.x (e.symm z) = z := fun z => Equiv.apply_ofInjective_symm hinj z
  suffices h : ∃ T : SetSeed P F, T.IsLabelled S from
    h.imp fun T hT => ⟨hT, fun T' hT' => hT'.unique hT⟩
  refine ⟨
    { x := Set.range S.x
      pos := fun z => S.y (e.symm z) / (S.y (e.symm z) + 1)
      neg := fun z => 1 / (S.y (e.symm z) + 1)
      B := S.B.submatrix e.symm e.symm
      finite := Set.finite_range S.x
      algebraicIndependent := by
        rw [← funext he]
        exact S.algebraicIndependent.comp e.symm e.symm.injective
      generates := S.generates
      normalized := fun z => ?_
      signSkewSymmetric := fun v w => ?_ }, e, fun i => rfl, fun i => ?_, fun i j => ?_⟩
  · rw [div_eq_mul_inv, div_eq_mul_inv, ← CoefficientSemifield.add_mul, mul_inv_cancel]
  · obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    show S.B (e.symm v) (e.symm w) = 0 ∧ S.B (e.symm w) (e.symm v) = 0 ∨
      S.B (e.symm v) (e.symm w) * S.B (e.symm w) (e.symm v) < 0
    generalize e.symm v = i, e.symm w = j
    have hij := h i j
    have hi := hd i
    have hj := hd j
    by_cases h0 : S.B i j = 0
    · rw [h0, mul_zero, eq_comm, neg_eq_zero] at hij
      exact .inl ⟨h0, (mul_eq_zero.1 hij).resolve_left hj.ne'⟩
    · have h1 : d j * (S.B i j * S.B j i) = -(d i * S.B i j ^ 2) := by
        linear_combination S.B i j * hij
      refine .inr (neg_of_mul_neg_right (h1.trans_lt ?_) hj.le)
      exact neg_neg_of_pos (by positivity)
  · simp
  · simp

/-- A seed can be labelled exactly when its exchange matrix is skew-symmetrizable. -/
theorem exists_isLabelled_iff (T : SetSeed P F) :
    (∃ S : SemifieldSeed P F T.x, T.IsLabelled S) ↔ T.B.IsSkewSymmetrizable := by
  constructor
  · rintro ⟨S, e, -, -, hB⟩
    obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    refine ⟨d ∘ e.symm, fun z => hd _, fun v w => ?_⟩
    have := h (e.symm v) (e.symm w)
    rwa [← hB, ← hB, e.apply_symm_apply, e.apply_symm_apply] at this
  · intro h
    exact ⟨⟨Subtype.val, fun z => T.pos z / T.neg z, T.B, T.algebraicIndependent,
      by rw [Subtype.range_coe]; exact T.generates, h⟩, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl⟩

/-- Two labellings of one seed differ by a bijection of the labels. -/
theorem IsLabelled.iff_relabelling {T : SetSeed P F} {S : SemifieldSeed P F ι}
    (h : T.IsLabelled S) (S' : SemifieldSeed P F κ) : T.IsLabelled S' ↔
      ∃ σ : κ ≃ ι, S'.x = S.x ∘ σ ∧ S'.y = S.y ∘ σ ∧ S'.B = S.B.submatrix σ σ := by
  obtain ⟨e, hx, hy, hB⟩ := h
  constructor
  · rintro ⟨e', hx', hy', hB'⟩
    refine ⟨e'.trans e.symm, funext fun i => ?_, funext fun i => ?_, ?_⟩
    · simp [← hx, ← hx']
    · simp [← hy, ← hy']
    · ext i j
      simp [← hB, ← hB']
  · rintro ⟨σ, hx', hy', hB'⟩
    exact ⟨σ.trans e, fun i => by simp [hx', hx], fun i => by simp [hy', hy],
      fun i j => by simp [hB', hB]⟩

variable [Fintype ι] [DecidableEq ι]

/-- **The mutations agree.**  The mutations of a seed are the mutations of its labelled seeds,
without the labels. -/
theorem IsLabelled.isMutation_iff {T : SetSeed P F} {S : SemifieldSeed P F ι}
    (h : T.IsLabelled S) (k : ι) {z : T.x} (hz : (z : F) = S.x k) (T' : SetSeed P F) :
    T.IsMutation z T' ↔ T'.IsLabelled (S.mutate k) := by
  obtain ⟨e, hx, hy, hB⟩ := h
  obtain rfl : z = e k := Subtype.ext (hz.trans (hx k).symm)
  obtain ⟨hp, hq⟩ := eq_div_of_add_eq_one (T.normalized (e k))
  rw [hy] at hp hq
  have hprod : ∀ g : ℤ → ℕ, ∏ᶠ w : T.x, (w : F) ^ g (T.B w (e k)) = ∏ i, S.x i ^ g (S.B i k) :=
    fun g => by
      rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
      exact Finset.prod_congr rfl fun i _ => by rw [hx, hB]
  have hz0 : S.x k ≠ 0 := S.algebraicIndependent.ne_zero k
  have hc : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p =>
    ((Group.isUnit p).map SemifieldSeed.coeff).ne_zero
  let Φ : (T.x ≃ T'.x) ≃ (ι ≃ T'.x) := e.symm.equivCongr (Equiv.refl _)
  refine Φ.exists_congr fun f => and_congr ?_ (and_congr ?_ ?_)
  · show _ ↔ ∀ i, (f (e i) : F) = (S.mutate k).x i
    have hk : S.x k * f (e k) = SemifieldSeed.coeff (S.y k) / SemifieldSeed.coeff (S.y k + 1) *
        ∏ i, S.x i ^ (S.B i k).toNat + 1 / SemifieldSeed.coeff (S.y k + 1) *
          ∏ i, S.x i ^ (-S.B i k).toNat ↔ (f (e k) : F) = (S.mutate k).x k := by
      have h := hc (S.y k + 1)
      have hk : (S.mutate k).x k = S.exchangeVariable k := Function.update_self _ _ _
      rw [hk, SemifieldSeed.exchangeVariable, eq_div_iff (mul_ne_zero h hz0)]
      field_simp
    have hi : ∀ i, i ≠ k → (S.mutate k).x i = S.x i := fun i hi => Function.update_of_ne hi _ _
    rw [hprod, hprod fun b => (-b).toNat, hp, hq, hx, map_div, map_div, map_one, hk]
    refine ⟨fun h i => ?_, fun h => ⟨fun w hw => ?_, h k⟩⟩
    · rcases eq_or_ne i k with rfl | hik
      · exact h.2
      · exact (h.1 _ (e.injective.ne hik)).trans ((hx i).trans (hi i hik).symm)
    · obtain ⟨i, rfl⟩ := e.surjective w
      exact (h i).trans ((hi i fun h => hw (congrArg e h)).trans (hx i).symm)
  · show _ ↔ ∀ i, T'.pos (f (e i)) / T'.neg (f (e i)) = (S.mutate k).y i
    have hk : T.neg (e k) / T.pos (e k) = (S.mutate k).y k := by
      rw [← inv_div, hy]
      exact (if_pos rfl).symm
    have hi : ∀ i, i ≠ k → (S.mutate k).y i =
        S.y i * S.y k ^ max (S.B k i) 0 * (S.y k + 1) ^ (-S.B k i) := fun i hi => if_neg hi
    have hpos : ∀ i, i ≠ k → 0 ≤ S.B k i → T.pos (e k) ^ S.B k i * S.y i = (S.mutate k).y i :=
      fun i hik h => by
        rw [hi i hik, hp, max_eq_left h, div_zpow, div_eq_mul_inv, zpow_neg, mul_comm, mul_assoc]
    have hneg : ∀ i, i ≠ k → S.B k i ≤ 0 → T.neg (e k) ^ S.B k i * S.y i = (S.mutate k).y i :=
      fun i hik h => by
        rw [hi i hik, hq, max_eq_right h, one_div, inv_zpow', zpow_zero, mul_one, mul_comm]
    rw [hk]
    refine ⟨fun h i => ?_, fun h => ⟨h k, fun w hw => ?_⟩⟩
    · rcases eq_or_ne i k with rfl | hik
      · exact h.1
      · have h' := h.2 (e i) (e.injective.ne hik)
        rw [hB, hy] at h'
        rcases le_total 0 (S.B k i) with h0 | h0
        · exact (h'.1 h0).trans (hpos i hik h0)
        · exact (h'.2 h0).trans (hneg i hik h0)
    · obtain ⟨i, rfl⟩ := e.surjective w
      have hik : i ≠ k := fun h => hw (congrArg e h)
      rw [hB, hy]
      exact ⟨fun h0 => (h i).trans (hpos i hik h0).symm, fun h0 => (h i).trans (hneg i hik h0).symm⟩
  · show _ ↔ ∀ i j, T'.B (f (e i)) (f (e j)) = (S.mutate k).B i j
    rw [e.surjective.forall₂]
    refine forall₂_congr fun i j => ?_
    rw [e.injective.eq_iff, e.injective.eq_iff, hB, hB, hB]
    show _ ↔ _ = if i = k ∨ j = k then _ else _
    split_ifs with h <;> simp [h]

end SetSeed

end Cluster
