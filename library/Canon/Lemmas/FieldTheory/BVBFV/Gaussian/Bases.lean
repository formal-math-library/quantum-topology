/-
Bases adapted to a fibre of a BV pushforward.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bases adapted to a fibre

A basis adapted to a Lagrangian `L` of the orthogonal of the image of `Φ` consists of the `Φ u`
for a basis `u`, of a basis `e` of `L` and of a dual family `f`.  Two of them are related in the
directions of `L` by the matrix `P t r = b (e' r, f t)`, and by the transposed inverse in the
conjugate directions, so the Berezinian between them is that of the two `u` times the square of
`det P₀ / det P₁`, up to sign.

## Main results

* `BVBFV.IsAdapted.linear_expansion`
* `BVBFV.IsAdapted.exists_degree_equiv`
* `BVBFV.IsAdapted.abs_berezinian`
-/

open Module Matrix

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- The data of `IsPushforward` in the fields: bases `e` of `L` and `u` completed by a dual family
`f` to the basis `v`. -/
structure IsAdapted (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g)
    (L : ∀ g, Submodule ℝ (V g)) {m : ℕ} (u : GradedBasis V₀) (e f : Fin m → Σ g, V g)
    (v : GradedBasis V) : Prop where
  /-- The family `e` lies in `L`. -/
  mem : ∀ r, (e r).2 ∈ L (e r).1
  /-- It spans `L`. -/
  span_eq : ∀ k, Submodule.span ℝ {x : V k | ∃ r, e r = ⟨k, x⟩} = L k
  /-- The family `f` is orthogonal to the image. -/
  orth : ∀ r, (f r).2 ∈ orthogonal b (fun k => LinearMap.range (Φ k)) (f r).1
  /-- The families are dual. -/
  dual : ∀ r s, b (e r).1 (f s).1 (e r).2 (f s).2 = if r = s then 1 else 0
  /-- The basis is made of the three families. -/
  range_iff : ∀ k x, x ∈ Set.range (v k) ↔
    (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨ ∃ r, f r = ⟨k, x⟩

/-- A vector of one degree, read in another: itself when the degrees agree, zero otherwise. -/
def componentMap (k h : ℤ) : V h →ₗ[ℝ] V k :=
  if hh : h = k then hh ▸ LinearMap.id else 0

@[simp]
theorem componentMap_self (k : ℤ) : componentMap k k = (LinearMap.id : V k →ₗ[ℝ] V k) :=
  dif_pos rfl

/-- Membership in the orthogonal of a graded subspace. -/
theorem mem_orthogonal_iff {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {W : ∀ g, Submodule ℝ (V g)}
    {g : ℤ} {x : V g} : x ∈ orthogonal b W g ↔ ∀ h, ∀ w ∈ W h, b g h x w = 0 := by
  simp [orthogonal, Submodule.mem_iInf]

/-- The three families which make an adapted basis in degree `k`. -/
def adaptedFamily (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) {m : ℕ} (u : GradedBasis V₀)
    (e f : Fin m → Σ g, V g) (k : ℤ) :
    Fin (finrank ℝ (V₀ k)) ⊕ ({r // (e r).1 = k} ⊕ {r // (f r).1 = k}) → V k
  | Sum.inl i => Φ k (u k i)
  | Sum.inr (Sum.inl r) => componentMap k (e r.1).1 (e r.1).2
  | Sum.inr (Sum.inr r) => componentMap k (f r.1).1 (f r.1).2

/-- The members of the three families in one degree. -/
theorem mem_range_adaptedFamily {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {m : ℕ} {u : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {k : ℤ} (x : V k) :
    x ∈ Set.range (adaptedFamily Φ u e f k) ↔
      (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨ ∃ r, f r = ⟨k, x⟩ := by
  constructor
  · rintro ⟨i | ⟨r, hr⟩ | ⟨r, hr⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr (Or.inl ⟨r, ?_⟩)
      subst hr
      simp [adaptedFamily]
    · refine Or.inr (Or.inr ⟨r, ?_⟩)
      subst hr
      simp [adaptedFamily]
  · rintro (⟨i, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · refine ⟨Sum.inr (Sum.inl ⟨r, congrArg Sigma.fst hr⟩), ?_⟩
      show componentMap k (e r).1 (e r).2 = x
      rw [hr]; simp
    · refine ⟨Sum.inr (Sum.inr ⟨r, congrArg Sigma.fst hr⟩), ?_⟩
      show componentMap k (f r).1 (f r).2 = x
      rw [hr]; simp

/-- A part of a matrix preserving degrees has as determinant the product of those of its
degrees. -/
theorem det_submatrix_degree {m : ℕ} (deg : Fin m → ℤ) (p : ℤ → Prop) [DecidablePred p]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : ∀ t r, P t r ≠ 0 → deg t = deg r)
    {S : Finset ℤ} (hS : ∀ r, deg r ∈ S) :
    (P.submatrix (fun r : {r // p (deg r)} => r.1) (fun r : {r // p (deg r)} => r.1)).det =
      ∏ k ∈ S.filter p, (P.toSquareBlock (fun r => deg r) k).det := by
  set b₁ : {r // p (deg r)} → ℤ := fun r => deg r.1
  set Q := P.submatrix (fun r : {r // p (deg r)} => r.1) (fun r : {r // p (deg r)} => r.1)
  have hQ : Q.BlockTriangular b₁ := fun i j hij => by
    by_contra hne
    exact (ne_of_gt hij) (hP _ _ hne)
  have hblk : ∀ k, p k → (Q.toSquareBlock b₁ k).det =
      (P.toSquareBlock (fun r => deg r) k).det := fun k hk => by
    let σ : {i : {r // p (deg r)} // b₁ i = k} ≃ {r // deg r = k} :=
      { toFun := fun i => ⟨i.1.1, i.2⟩
        invFun := fun r => ⟨⟨r.1, by rw [r.2]; exact hk⟩, r.2⟩ }
    exact Matrix.det_submatrix_equiv_self σ (P.toSquareBlock (fun r => deg r) k)
  rw [hQ.det]
  rw [Finset.prod_subset (s₂ := S.filter p) (fun k hk => ?_) fun k hk hk' => ?_]
  · exact Finset.prod_congr rfl fun k hk => hblk k (Finset.mem_filter.1 hk).2
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_filter.2 ⟨hS _, i.2⟩
  · have : IsEmpty {i // b₁ i = k} :=
      ⟨fun i => hk' (Finset.mem_image.2 ⟨i.1, Finset.mem_univ _, i.2⟩)⟩
    exact Matrix.det_isEmpty

namespace IsAdapted

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {m m' : ℕ} {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g}
  {e' f' : Fin m' → Σ g, V g} {v v' : GradedBasis V}

/-- The degrees of dual vectors are conjugate. -/
theorem degree_dual (h : IsAdapted b Φ L u e f v) (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
    (r : Fin m) : (f r).1 = -1 - (e r).1 := by
  by_contra hne
  have := h.dual r r
  rw [hdeg _ _ (by omega), LinearMap.zero_apply, LinearMap.zero_apply, if_pos rfl] at this
  exact zero_ne_one this

/-- **The expansion of a vector of `L`** in the family `e`, read by a linear map. -/
theorem linear_expansion (h : IsAdapted b Φ L u e f v) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (G : ∀ k, V k →ₗ[ℝ] X) {k : ℤ} {x : V k} (hx : x ∈ L k) :
    G k x = ∑ r, b k (f r).1 x (f r).2 • G (e r).1 (e r).2 := by
  rw [← h.span_eq k] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := hx
    have key : ∀ F : (Σ k, V k) → X, F (e r) = F ⟨k, x⟩ := fun F => congrArg F hr
    have h1 : ∀ s, b k (f s).1 x (f s).2 = if r = s then 1 else 0 := fun s => by
      rw [← h.dual r s]
      exact (congrArg (fun p : Σ k, V k => b p.1 (f s).1 p.2 (f s).2) hr).symm
    simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (key fun p => G p.1 p.2).symm
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx => simp [hx, Finset.smul_sum, smul_smul]

/-- The matrices between two adapted families are inverse to each other. -/
theorem change_mul_change (h : IsAdapted b Φ L u e f v) (h' : IsAdapted b Φ L u' e' f' v') :
    (Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2) *
      (Matrix.of fun r s => b (e s).1 (f' r).1 (e s).2 (f' r).2) = 1 := by
  ext t s
  have := h'.linear_expansion (fun k => (b k (f t).1).flip (f t).2) (h.mem s)
  simp only [LinearMap.flip_apply, smul_eq_mul, h.dual] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [show (if t = s then (1 : ℝ) else 0) = if s = t then 1 else 0 by simp [eq_comm], this]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The change of family preserves the degrees. -/
theorem degree_change (h : IsAdapted b Φ L u e f v) (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
    {k : ℤ} {x : V k} {t : Fin m} (ht : b k (f t).1 x (f t).2 ≠ 0) : (e t).1 = k := by
  by_contra hne
  refine ht ?_
  rw [hdeg _ _ (by have := h.degree_dual hdeg t; omega)]
  rfl

/-- Two adapted families have equally many members of every degree. -/
theorem exists_degree_equiv (h : IsAdapted b Φ L u e f v) (h' : IsAdapted b Φ L u' e' f' v')
    (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0) :
    ∃ σ : Fin m' ≃ Fin m, ∀ r, (e (σ r)).1 = (e' r).1 := by
  set A : Matrix (Fin m) (Fin m') ℝ :=
    Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2 with hA
  set A' : Matrix (Fin m') (Fin m) ℝ :=
    Matrix.of fun r s => b (e s).1 (f' r).1 (e s).2 (f' r).2 with hA'
  have h1 : A * A' = 1 := h.change_mul_change h'
  have h2 : A' * A = 1 := h'.change_mul_change h
  have hcard : ∀ k : ℤ, Fintype.card {r // (e' r).1 = k} = Fintype.card {t // (e t).1 = k} := by
    intro k
    refine Nat.cast_injective (R := ℝ) ?_
    calc (Fintype.card {r // (e' r).1 = k} : ℝ)
        = ∑ r, if (e' r).1 = k then (A' * A) r r else 0 := by
          simp [h2, Fintype.card_subtype, Finset.sum_boole]
      _ = ∑ r, ∑ t, if (e' r).1 = k then A' r t * A t r else 0 := by
          simp only [Matrix.mul_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = ∑ t, ∑ r, if (e t).1 = k then A t r * A' r t else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
          by_cases ha : A t r = 0
          · simp [ha]
          · rw [h.degree_change hdeg (x := (e' r).2) ha, mul_comm]
      _ = ∑ t, if (e t).1 = k then (A * A') t t else 0 := by
          simp only [Matrix.mul_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = (Fintype.card {t // (e t).1 = k} : ℝ) := by
          simp [h1, Fintype.card_subtype, Finset.sum_boole]
  exact ⟨Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (hcard k),
    fun r => Equiv.ofFiberEquiv_map (f := fun r => (e' r).1) (g := fun t => (e t).1)
      (fun k => Fintype.equivOfCardEq (hcard k)) r⟩

/-- The pairing of a vector with a family, read in a fixed degree. -/
theorem pairing_componentMap {k : ℤ} (p : Σ g, V g) (hp : p.1 = k) {h : ℤ} (y : V h) :
    b k h (componentMap k p.1 p.2) y = b p.1 h p.2 y := by
  subst hp
  simp

variable (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
  (hsymm : ∀ g h x y, b g h x y = b h g y x)
  (hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0)
  (horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0)

include hsymm hiso horth in
/-- The pairings of the members of an adapted basis with `e t`. -/
theorem pairing_adaptedFamily (h : IsAdapted b Φ L u e f v) (k : ℤ) (t : Fin m)
    (j : Fin (finrank ℝ (V₀ k)) ⊕ ({r // (e r).1 = k} ⊕ {r // (f r).1 = k})) :
    b (e t).1 k (e t).2 (adaptedFamily Φ u e f k j) =
      match j with
      | Sum.inr (Sum.inr r) => if t = r.1 then 1 else 0
      | _ => 0 := by
  rcases j with i | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact horth _ _ (h.mem t) k _
  · simp only [adaptedFamily]
    rw [hsymm, pairing_componentMap _ hr]
    exact hiso _ _ _ (h.mem r) _ (h.mem t)
  · simp only [adaptedFamily]
    rw [hsymm, pairing_componentMap _ hr, hsymm]
    exact h.dual t r

include hsymm hiso horth in
/-- The three families are linearly independent. -/
theorem linearIndependent_adaptedFamily (h : IsAdapted b Φ L u e f v)
    (hΦ : ∀ g, Function.Injective (Φ g)) (k : ℤ) :
    LinearIndependent ℝ (adaptedFamily Φ u e f k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hf : ∀ r, c (Sum.inr (Sum.inr r)) = 0 := fun r => by
    have h0 := congrArg (b (e r.1).1 k (e r.1).2) hc
    have hp := h.pairing_adaptedFamily hsymm hiso horth k r.1
    simp only [map_sum, map_smul, map_add, map_zero, Fintype.sum_sum_type, smul_eq_mul] at h0
    simp only [fun i => hp (Sum.inl i), fun s => hp (Sum.inr (Sum.inl s)),
      fun s => hp (Sum.inr (Sum.inr s))] at h0
    simpa [← Subtype.ext_iff] using h0
  have he : ∀ r, c (Sum.inr (Sum.inl r)) = 0 := fun r => by
    have h0 := congrArg (b (f r.1).1 k (f r.1).2) hc
    have hΦf : ∀ i, b (f r.1).1 k (f r.1).2 (adaptedFamily Φ u e f k (Sum.inl i)) = 0 := fun i =>
      mem_orthogonal_iff.1 (h.orth r.1) k _ ⟨_, rfl⟩
    have hef : ∀ s, b (f r.1).1 k (f r.1).2 (adaptedFamily Φ u e f k (Sum.inr (Sum.inl s))) =
        if s.1 = r.1 then 1 else 0 := fun s => by
      simp only [adaptedFamily]
      rw [hsymm, pairing_componentMap _ s.2]
      exact h.dual s.1 r.1
    simp only [map_sum, map_smul, map_add, map_zero, Fintype.sum_sum_type, hΦf, hef, hf,
      smul_eq_mul,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one] at h0
    simpa [← Subtype.ext_iff] using h0
  have h0 : ∑ i, c (Sum.inl i) • u k i = 0 := hΦ k (by
    simp only [Fintype.sum_sum_type, hf, he, zero_smul, Finset.sum_const_zero, add_zero] at hc
    simpa [adaptedFamily] using hc)
  have hu := Fintype.linearIndependent_iff.1 (u k).linearIndependent _ h0
  rintro (i | r | r)
  exacts [hu i, he r, hf r]

/-- The three families make the members of the adapted basis. -/
theorem range_adaptedFamily (h : IsAdapted b Φ L u e f v) (k : ℤ) :
    Set.range (adaptedFamily Φ u e f k) = Set.range (v k) :=
  Set.ext fun x => (mem_range_adaptedFamily x).trans (h.range_iff k x).symm

include hsymm hiso horth in
/-- An adapted basis, indexed by the three families. -/
theorem exists_reindex (h : IsAdapted b Φ L u e f v) (hΦ : ∀ g, Function.Injective (Φ g))
    (k : ℤ) :
    ∃ π : Fin (finrank ℝ (V k)) ≃
        (Fin (finrank ℝ (V₀ k)) ⊕ ({r // (e r).1 = k} ⊕ {r // (f r).1 = k})),
      ∀ j, (v k).reindex π j = adaptedFamily Φ u e f k j := by
  have hmem : ∀ j, ∃ i, v k i = adaptedFamily Φ u e f k j := fun j =>
    show adaptedFamily Φ u e f k j ∈ Set.range (v k) from h.range_adaptedFamily k ▸ ⟨j, rfl⟩
  choose g hg using hmem
  have hinj : Function.Injective g := fun j j' hjj' =>
    (h.linearIndependent_adaptedFamily hsymm hiso horth hΦ k).injective
      (by rw [← hg j, ← hg j', hjj'])
  have hsurj : Function.Surjective g := fun i => by
    have hi : v k i ∈ Set.range (adaptedFamily Φ u e f k) := by
      rw [h.range_adaptedFamily]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, (v k).injective (by rw [hg, hj])⟩
  refine ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).symm, fun j => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm]
  exact hg j

/-- The change of family as a matrix, for two families of the same degrees. -/
theorem abs_det_block {k : ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (bk : Basis ι ℝ (V k)) (v₁ : Basis (Fin (finrank ℝ (V k))) ℝ (V k))
    (π π' : Fin (finrank ℝ (V k)) ≃ ι) (hv : v₁.reindex π = bk)
    (v₂ : Basis (Fin (finrank ℝ (V k))) ℝ (V k)) :
    |v₁.det v₂| = |(bk.toMatrix (v₂.reindex π')).det| := by
  subst hv
  rw [Basis.det_apply, Basis.toMatrix_reindex, show ((v₂.reindex π' : Basis ι ℝ (V k)) :
      ι → V k) = v₂ ∘ π'.symm from funext fun j => Basis.reindex_apply _ _ _]
  rw [← Matrix.abs_det_submatrix_equiv_equiv π.symm π'.symm]
  rfl

variable {e₁ f₁ : Fin m → Σ g, V g}

include hdeg hsymm hiso horth in
/-- **The determinant of one degree** between two adapted bases. -/
theorem abs_det_degree (h : IsAdapted b Φ L u e f v) (h' : IsAdapted b Φ L u' e₁ f₁ v')
    (hΦ : ∀ g, Function.Injective (Φ g)) (hee : ∀ r, (e₁ r).1 = (e r).1) (k : ℤ) :
    |(v k).det (v' k)| = |(u k).det (u' k)| *
      |(((Matrix.of fun t r => b (e₁ r).1 (f t).1 (e₁ r).2 (f t).2) :
        Matrix (Fin m) (Fin m) ℝ).toSquareBlock (fun r => (e r).1) k).det| *
      |(((Matrix.of fun r t => b (e t).1 (f₁ r).1 (e t).2 (f₁ r).2) :
        Matrix (Fin m) (Fin m) ℝ).toSquareBlock (fun r => (e r).1) (-1 - k)).det| := by
  classical
  obtain ⟨π, hπ⟩ := h.exists_reindex hsymm hiso horth hΦ k
  obtain ⟨π₁, hπ₁⟩ := h'.exists_reindex hsymm hiso horth hΦ k
  let τe : {r // (e₁ r).1 = k} ≃ {r // (e r).1 = k} :=
    Equiv.subtypeEquivRight fun r => by rw [hee]
  let τf : {r // (f₁ r).1 = k} ≃ {r // (f r).1 = k} := Equiv.subtypeEquivRight fun r => by
    rw [h.degree_dual hdeg, h'.degree_dual hdeg, hee]
  let τ := (Equiv.refl (Fin (finrank ℝ (V₀ k)))).sumCongr (τe.sumCongr τf)
  set bk := (v k).reindex π with hbk
  rw [abs_det_block bk (v k) π (π₁.trans τ) rfl (v' k)]
  set M := bk.toMatrix ((v' k).reindex (π₁.trans τ))
  have hcol : ∀ j, ((v' k).reindex (π₁.trans τ)) j = adaptedFamily Φ u' e₁ f₁ k (τ.symm j) :=
    fun j => by
    rw [← hπ₁, Basis.reindex_apply, Basis.reindex_apply]
    rfl
  -- the coordinate along `f t` is the pairing with `e t`
  have hcoord : ∀ (t : {r // (f r).1 = k}) (x : V k),
      bk.repr x (Sum.inr (Sum.inr t)) = b (e t.1).1 k (e t.1).2 x := fun t x => by
    have hlin : bk.coord (Sum.inr (Sum.inr t)) = b (e t.1).1 k (e t.1).2 := bk.ext fun j => by
      rw [Basis.coord_apply, Basis.repr_self, hπ j,
        h.pairing_adaptedFamily hsymm hiso horth]
      rcases j with i | r | r <;> simp [Finsupp.single_apply, Subtype.ext_iff, eq_comm]
    exact LinearMap.congr_fun hlin x
  have hU : ∀ i j, bk.repr (Φ k (u' k i)) j = match j with
      | Sum.inl j => (u k).toMatrix (u' k) j i
      | Sum.inr _ => 0 := fun i j => by
    have e0 : ∑ a, (u k).toMatrix (u' k) a i • bk (Sum.inl a) = Φ k (u' k i) := by
      simp only [hπ, adaptedFamily, ← map_smul, ← map_sum, Basis.toMatrix_apply, (u k).sum_repr]
    conv_lhs => rw [← e0]
    rcases j with j | j <;> simp [Finsupp.single_apply]
  have hE : ∀ (r : {r // (e₁ r).1 = k}) j,
      bk.repr (componentMap k (e₁ r.1).1 (e₁ r.1).2) j = match j with
      | Sum.inr (Sum.inl t) => b (e₁ r.1).1 (f t.1).1 (e₁ r.1).2 (f t.1).2
      | _ => 0 := fun r j => by
    have e0 : ∑ t : {t // (e t).1 = k}, b (e₁ r.1).1 (f t.1).1 (e₁ r.1).2 (f t.1).2 •
        bk (Sum.inr (Sum.inl t)) = componentMap k (e₁ r.1).1 (e₁ r.1).2 := by
      rw [h.linear_expansion (componentMap k) (h'.mem r.1)]
      simp only [hπ, adaptedFamily]
      rw [← Finset.sum_subtype (Finset.univ.filter fun t => (e t).1 = k) (by simp) fun t =>
        b (e₁ r.1).1 (f t).1 (e₁ r.1).2 (f t).2 • componentMap k (e t).1 (e t).2]
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      rw [componentMap, dif_neg fun he => ht (by simp [he]), LinearMap.zero_apply, smul_zero]
    conv_lhs => rw [← e0]
    rcases j with j | j | j <;> simp [Finsupp.single_apply]
  have hblock : M = Matrix.fromBlocks
      ((u k).toMatrix (u' k))
      (Matrix.of fun i c => M (Sum.inl i) (Sum.inr c)) 0
      (Matrix.fromBlocks
        (Matrix.of fun t r : {t // (e t).1 = k} =>
          b (e₁ r.1).1 (f t.1).1 (e₁ r.1).2 (f t.1).2)
        (Matrix.of fun t c => M (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr c))) 0
        (Matrix.of fun t r : {t // (f t).1 = k} =>
          b (e t.1).1 (f₁ r.1).1 (e t.1).2 (f₁ r.1).2)) := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply] <;>
      first
        | rfl
        | (simp only [M, Basis.toMatrix_apply, hcol]
           first
            | exact hU _ _
            | exact hE _ _
            | (rw [hcoord]
               show b (e i.1).1 k (e i.1).2 (componentMap k (f₁ j.1).1 (f₁ j.1).2) = _
               rw [hsymm, pairing_componentMap (f₁ j.1) (τf.symm j).2, hsymm]))
  have hconj : ((Matrix.of fun t r : {t // (f t).1 = k} =>
      b (e t.1).1 (f₁ r.1).1 (e t.1).2 (f₁ r.1).2) : Matrix _ _ ℝ).det =
      (((Matrix.of fun r t => b (e t).1 (f₁ r).1 (e t).2 (f₁ r).2) :
        Matrix (Fin m) (Fin m) ℝ).toSquareBlock (fun r => (e r).1) (-1 - k)).det := by
    rw [← Matrix.det_transpose]
    exact Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight fun r => by
        rw [h.degree_dual hdeg]; omega :
      {t // (f t).1 = k} ≃ {t // (e t).1 = -1 - k})
      (((Matrix.of fun r t => b (e t).1 (f₁ r).1 (e t).2 (f₁ r).2) :
        Matrix (Fin m) (Fin m) ℝ).toSquareBlock (fun r => (e r).1) (-1 - k))
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, hconj, abs_mul,
    abs_mul, Basis.det_apply, ← mul_assoc]
  rfl

include hdeg hsymm hiso horth in
/-- **The Berezinian** between two adapted bases. -/
theorem abs_berezinian (h : IsAdapted b Φ L u e f v) (h' : IsAdapted b Φ L u' e₁ f₁ v')
    (hfin : {g | Nontrivial (V g)}.Finite) (hΦ : ∀ g, Function.Injective (Φ g))
    (hee : ∀ r, (e₁ r).1 = (e r).1) :
    |berezinian v v'| ^ (1 / 2 : ℝ) = |berezinian u u'| ^ (1 / 2 : ℝ) *
      (|(((Matrix.of fun t r => b (e₁ r).1 (f t).1 (e₁ r).2 (f t).2) :
          Matrix (Fin m) (Fin m) ℝ).submatrix (fun r : {r // Even (e r).1} => r.1)
            (fun r : {r // Even (e r).1} => r.1)).det| /
        |(((Matrix.of fun t r => b (e₁ r).1 (f t).1 (e₁ r).2 (f t).2) :
          Matrix (Fin m) (Fin m) ℝ).submatrix (fun r : {r // Odd (e r).1} => r.1)
            (fun r : {r // Odd (e r).1} => r.1)).det|) := by
  classical
  set P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r => b (e₁ r).1 (f t).1 (e₁ r).2 (f t).2
    with hPdef
  set P' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r t => b (e t).1 (f₁ r).1 (e t).2 (f₁ r).2
    with hP'def
  set S : Finset ℤ := (hfin.toFinset ∪ Finset.univ.image fun r => (e r).1) ∪
    (hfin.toFinset ∪ Finset.univ.image fun r => (e r).1).image (fun k => -1 - k)
  have hconj : ∀ k, k ∈ S → -1 - k ∈ S := fun k hk => by
    simp only [S, Finset.mem_union, Finset.mem_image] at hk ⊢
    rcases hk with hk | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl (by rwa [show -1 - (-1 - j) = j by ring])
  have hP : ∀ t r, P t r ≠ 0 → (e t).1 = (e r).1 := fun t r hne =>
    (h.degree_change hdeg hne).trans (hee r)
  set A : ℤ → ℝ := fun k => |(P.toSquareBlock (fun r => (e r).1) k).det| with hA
  set U : ℤ → ℝ := fun k => |(u k).det (u' k)|
  have hinv : ∀ k, A k * |(P'.toSquareBlock (fun r => (e r).1) k).det| = 1 := fun k => by
    rw [hA, ← abs_mul, ← Matrix.det_mul, show P.toSquareBlock (fun r => (e r).1) k *
      P'.toSquareBlock (fun r => (e r).1) k = 1 from ?_, Matrix.det_one, abs_one]
    ext t s
    have := congrFun₂ (h.change_mul_change h') t.1 s.1
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Subtype.ext_iff]
    rw [← this]
    rw [← Finset.sum_subtype (Finset.univ.filter fun r => (e r).1 = k) (by simp) fun r =>
      P t.1 r * P' r s.1]
    exact Finset.sum_filter_of_ne fun r _ hr => (hP t.1 r (left_ne_zero_of_mul hr)).symm.trans t.2
  have hsplit : ∀ k, |(v k).det (v' k)| = U k * A k * (A (-1 - k))⁻¹ := fun k => by
    rw [h.abs_det_degree hdeg hsymm hiso horth h' hΦ hee k,
      eq_inv_of_mul_eq_one_right (hinv (-1 - k))]
  have hout : ∀ {X : ℤ → Type} [∀ g, AddCommGroup (X g)] [∀ g, Module ℝ (X g)]
      (w w' : GradedBasis X), (∀ k, Nontrivial (X k) → Nontrivial (V k)) →
      berezinian w w' = ∏ k ∈ S, (w k).det (w' k) ^ ((k.negOnePow : ℤˣ) : ℤ) := by
    intro X _ _ w w' hX
    refine finprod_eq_prod_of_mulSupport_subset _ fun k hk => ?_
    by_contra hkS
    refine hk ?_
    have hs : Subsingleton (X k) := not_nontrivial_iff_subsingleton.1 fun hn => hkS
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 (hX k hn))))
    have : IsEmpty (Fin (finrank ℝ (X k))) := by
      rw [finrank_zero_of_subsingleton]; infer_instance
    show (w k).det (w' k) ^ _ = 1
    rw [Basis.det_apply, Matrix.det_isEmpty, one_zpow]
  have habs : ∀ (x : ℝ) (k : ℤ), |x ^ ((k.negOnePow : ℤˣ) : ℤ)| =
      |x| ^ ((k.negOnePow : ℤˣ) : ℤ) := fun x k => abs_zpow x _
  rw [hout v v' fun k hk => hk, hout u u' fun k hk => (hΦ k).nontrivial, Finset.abs_prod,
    Finset.abs_prod]
  simp only [habs, hsplit, mul_zpow, inv_zpow', Finset.prod_mul_distrib]
  rw [Finset.prod_bij' (s := S) (t := S) (fun k _ => -1 - k) (fun k _ => -1 - k) hconj hconj
    (fun k _ => by ring) (fun k _ => by ring)
    (f := fun k => A (-1 - k) ^ (-((k.negOnePow : ℤˣ) : ℤ)))
    (g := fun k => A k ^ ((k.negOnePow : ℤˣ) : ℤ)) fun k _ => by
      simp only [Int.negOnePow_sub, Int.negOnePow_neg]
      simp]
  have hpar : ∏ k ∈ S, A k ^ ((k.negOnePow : ℤˣ) : ℤ) =
      |(P.submatrix (fun r : {r // Even (e r).1} => r.1)
        (fun r : {r // Even (e r).1} => r.1)).det| /
      |(P.submatrix (fun r : {r // Odd (e r).1} => r.1)
        (fun r : {r // Odd (e r).1} => r.1)).det| := by
    have hmem : ∀ r, (e r).1 ∈ S := fun r => by simp [S]
    rw [det_submatrix_degree (fun r => (e r).1) Even hP hmem,
      det_submatrix_degree (fun r => (e r).1) Odd hP hmem, Finset.abs_prod,
      Finset.abs_prod, ← Finset.prod_filter_mul_prod_filter_not S Even, div_eq_mul_inv,
      ← Finset.prod_inv_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun k hk => by
        rw [Int.negOnePow_even _ (Finset.mem_filter.1 hk).2]; simp [hA]
    · refine Finset.prod_congr (Finset.filter_congr fun k _ => Int.not_even_iff_odd) fun k hk => ?_
      rw [Int.negOnePow_odd _ (Finset.mem_filter.1 hk).2]
      simp [hA]
  rw [hpar, mul_assoc, Real.mul_rpow (Finset.prod_nonneg fun k _ => zpow_nonneg (abs_nonneg _) _)
    (mul_self_nonneg _), ← Real.sqrt_eq_rpow (_ * _), Real.sqrt_mul_self (by positivity)]

end IsAdapted

end BVBFV
