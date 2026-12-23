/-
Defects of the iterated coproducts of a complete algebra over a power series ring.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Linear

/-!
# Defects in completed tensor powers

Let `ε : A → k⟦X⟧` be an augmentation and `S` a set of legs of `A^{⊗̂ n}`. The map `qMap S`
applies `id - ε` in the legs of `S` and `ε` in the others. Over the subsets of `T` these maps add
up to the algebra map `gMap T`, whence the rule for the value of `qMap S` at a product.

For maps `Δ n : A → A^{⊗̂ n}` an element is *primitive up to h* when its defect at a set of
legs is divisible by one power of `h` less than the size of the set and is, at one leg, the
element in that leg modulo `h`. Such elements are closed under commutators, and their multiples
by `h` lie in the subalgebra `strongLattice` of the elements with all defects divisible.

## Main statements

* `Export.DrinfeldLattice.qMap_mul`: the value at a product.
* `Export.DrinfeldLattice.IsPrimModH.commutator`: closure under commutators.
* `Export.DrinfeldLattice.mul_mem_strongLattice`: closure under products.
-/

open PowerSeries
open scoped TensorProduct

noncomputable section

namespace Export.DrinfeldLattice

variable (k : Type*) [CommRing k]

section Multiples

variable {M N : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [AddCommGroup N] [Module k⟦X⟧ N]

variable (M) in
/-- The multiples of `X ^ p`. -/
def multiples (p : ℕ) : Submodule k⟦X⟧ M :=
  LinearMap.range (LinearMap.lsmul k⟦X⟧ M (X ^ p))

variable {k}

/-- Membership in the multiples of `X ^ p`. -/
theorem mem_multiples {p : ℕ} {x : M} :
    x ∈ multiples k M p ↔ ∃ y, x = (X ^ p : k⟦X⟧) • y := by
  simp [multiples, eq_comm]

/-- A multiple of `X ^ p` is one. -/
theorem smul_mem_multiples (p : ℕ) (x : M) : (X ^ p : k⟦X⟧) • x ∈ multiples k M p :=
  mem_multiples.2 ⟨x, rfl⟩

/-- A multiple of `X` is one. -/
theorem X_smul_mem_multiples (x : M) : (X : k⟦X⟧) • x ∈ multiples k M 1 :=
  mem_multiples.2 ⟨x, by rw [pow_one]⟩

/-- The multiples decrease. -/
theorem multiples_anti {p q : ℕ} (h : p ≤ q) : multiples k M q ≤ multiples k M p := fun x hx => by
  obtain ⟨y, rfl⟩ := mem_multiples.1 hx
  exact mem_multiples.2 ⟨(X ^ (q - p) : k⟦X⟧) • y,
    by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]⟩

/-- Linear maps keep the multiples. -/
theorem map_mem_multiples (f : M →ₗ[k⟦X⟧] N) {p : ℕ} {x : M} (hx : x ∈ multiples k M p) :
    f x ∈ multiples k N p := by
  obtain ⟨y, rfl⟩ := mem_multiples.1 hx
  exact mem_multiples.2 ⟨f y, map_smul f _ _⟩

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- Products of multiples. -/
theorem mul_mem_multiples {p q : ℕ} {x y : A} (hx : x ∈ multiples k A p)
    (hy : y ∈ multiples k A q) : x * y ∈ multiples k A (p + q) := by
  obtain ⟨u, rfl⟩ := mem_multiples.1 hx
  obtain ⟨v, rfl⟩ := mem_multiples.1 hy
  exact mem_multiples.2 ⟨u * v, by rw [smul_mul_smul_comm, ← pow_add]⟩

/-- A multiple times an element. -/
theorem mul_right_mem_multiples {p : ℕ} {x : A} (hx : x ∈ multiples k A p) (y : A) :
    x * y ∈ multiples k A p :=
  map_mem_multiples (LinearMap.mulRight k⟦X⟧ y) hx

/-- An element times a multiple. -/
theorem mul_left_mem_multiples {p : ℕ} {y : A} (x : A) (hy : y ∈ multiples k A p) :
    x * y ∈ multiples k A p :=
  map_mem_multiples (LinearMap.mulLeft k⟦X⟧ x) hy

end Multiples

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

variable (A) in
/-- A completed tensor power, as a type. -/
abbrev Power (n : ℕ) : Type _ := Hadic.completedPower k A n

/-- A pure tensor in a completed tensor power. -/
abbrev pure (e : Fin n → A) : Power k A n :=
  Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ e)

/-- An element in one leg of a completed tensor power. -/
abbrev leg (l : Fin n) (x : A) : Power k A n :=
  pure k (Pi.mulSingle l x)

/-- A pure tensor with multiples of `X` in the legs of `S` is a multiple of `X ^ |S|`. -/
theorem pure_mem_multiples (e : Fin n → A) (S : Finset (Fin n))
    (h : ∀ l ∈ S, e l ∈ multiples k A 1) : pure k e ∈ multiples k (Power k A n) S.card := by
  classical
  choose y hy using fun l (hl : l ∈ S) => mem_multiples.1 (h l hl)
  let z : Fin n → A := fun l => if hl : l ∈ S then y l hl else e l
  have he : e = S.piecewise (fun l => (X : k⟦X⟧) • z l) z := funext fun l => by
    by_cases hl : l ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hl, show z l = y l hl from dif_pos hl, hy l hl, pow_one]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hl, show z l = e l from dif_neg hl]
  rw [he, pure, MultilinearMap.map_piecewise_smul, Finset.prod_const, map_smul]
  exact smul_mem_multiples _ _

/-- A pure tensor changes by a multiple of `X` if one leg does. -/
theorem pure_update_sub_mem (e : Fin n → A) (l : Fin n) {x y : A}
    (h : x - y ∈ multiples k A 1) :
    pure k (Function.update e l x) - pure k (Function.update e l y) ∈ multiples k (Power k A n) 1 := by
  rw [pure, pure, ← map_sub, ← MultilinearMap.map_update_sub]
  exact map_mem_multiples ((Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)).toLinearMap ∘ₗ
    (PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin n => A)).toLinearMap e l) h

/-- Pure tensors multiply leg by leg. -/
theorem pure_mul_pure (e f : Fin n → A) : pure k e * pure k f = pure k (e * f) := by
  rw [pure, pure, ← map_mul, PiTensorProduct.tprod_mul_tprod]

variable (ε : A →ₐ[k⟦X⟧] k⟦X⟧)

/-- The augmentation followed by the unit. -/
def augUnit : A →ₐ[k⟦X⟧] A := (Algebra.ofId k⟦X⟧ A).comp ε

/-- The value of the augmentation followed by the unit. -/
theorem augUnit_apply (x : A) : augUnit k ε x = algebraMap k⟦X⟧ A (ε x) := rfl

variable {k}

open Classical in
/-- The multilinear map that keeps the legs of `T` and augments the others. -/
def keepMap (T : Finset (Fin n)) : MultilinearMap k⟦X⟧ (fun _ : Fin n => A) (⨂[k⟦X⟧] _ : Fin n, A) :=
  (PiTensorProduct.tprod k⟦X⟧).compLinearMap fun l =>
    if l ∈ T then LinearMap.id else (augUnit k ε).toLinearMap

open Classical in
/-- The value of `keepMap` on a family of legs. -/
theorem keepMap_apply (T : Finset (Fin n)) (e : Fin n → A) :
    keepMap ε T e = PiTensorProduct.tprod k⟦X⟧ fun l => if l ∈ T then e l else augUnit k ε (e l) := by
  rw [keepMap, MultilinearMap.compLinearMap_apply]
  congr 1 with l
  split <;> rfl

/-- The algebra map that keeps the legs of `T` and augments the others. -/
def gMap (T : Finset (Fin n)) : (Power k A n) →ₐ[k⟦X⟧] Power k A n :=
  Hadic.completionMap k (PiTensorProduct.liftAlgHom (keepMap ε T)
    (by rw [keepMap_apply, PiTensorProduct.one_def]; congr 1 with l; split <;> simp)
    fun x y => by
      rw [keepMap_apply, keepMap_apply, keepMap_apply, PiTensorProduct.tprod_mul_tprod]
      congr 1 with l
      simp only [Pi.mul_apply]
      split <;> simp [map_mul])

open Classical in
/-- The map with `id - ε` in the legs of `S` and `ε` in the others. -/
def qMap (S : Finset (Fin n)) : (Power k A n) →ₗ[k⟦X⟧] Power k A n :=
  Hadic.completionLinearMap k (PiTensorProduct.map fun l =>
    if l ∈ S then LinearMap.id - (augUnit k ε).toLinearMap else (augUnit k ε).toLinearMap)

open Classical in
/-- The value of `gMap` at a pure tensor. -/
theorem gMap_pure (T : Finset (Fin n)) (e : Fin n → A) :
    gMap ε T (pure k e) = pure k fun l => if l ∈ T then e l else augUnit k ε (e l) := by
  rw [gMap, pure, Hadic.completionMap_toCompletion]
  simp [pure, keepMap_apply]

open Classical in
/-- The value of `qMap` at a pure tensor. -/
theorem qMap_pure (S : Finset (Fin n)) (e : Fin n → A) :
    qMap ε S (pure k e) =
      pure k fun l => if l ∈ S then e l - augUnit k ε (e l) else augUnit k ε (e l) := by
  rw [qMap, pure, Hadic.completionLinearMap_toCompletion, PiTensorProduct.map_tprod, pure]
  congr 2 with l
  split <;> rfl

/-- Linear maps of completed powers that agree on pure tensors are equal. -/
theorem linearMap_ext_pure {m : ℕ} (f g : (Power k A n) →ₗ[k⟦X⟧] Power k A m)
    (h : ∀ e, f (pure k e) = g (pure k e)) : f = g :=
  Hadic.completion_linearMap_ext k fun s =>
    DFunLike.congr_fun (f := f ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (g := g ∘ₗ (Hadic.toCompletion k _).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext h)) s

/-- The maps `qMap` over the subsets of `T` add up to `gMap T`. -/
theorem sum_powerset_qMap (T : Finset (Fin n)) (u : Power k A n) :
    ∑ S ∈ T.powerset, qMap ε S u = gMap ε T u := by
  classical
  have key : ∑ S ∈ T.powerset, qMap ε S = (gMap ε T).toLinearMap := by
    refine linearMap_ext_pure _ _ fun e => ?_
    rw [LinearMap.sum_apply, AlgHom.toLinearMap_apply, gMap_pure]
    simp only [qMap_pure]
    let a : Fin n → A := fun l => e l - augUnit k ε (e l)
    let b : Fin n → A := fun l => augUnit k ε (e l)
    have h := (((Hadic.toCompletion k _).toLinearMap.compMultilinearMap
      (PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin n => A)))).map_piecewise_add a b T
    refine (Eq.trans (Eq.trans ?_ h.symm) ?_)
    · refine Finset.sum_congr rfl fun S _ => ?_
      change pure k _ = pure k (S.piecewise a b)
      congr 1 with l
    · change pure k (T.piecewise (a + b) b) = _
      congr 1 with l
      by_cases hl : l ∈ T <;> simp [hl, a, b]
  rw [← LinearMap.sum_apply, key, AlgHom.toLinearMap_apply]

open Classical in
/-- The value of `qMap` at a product. -/
theorem qMap_mul (S : Finset (Fin n)) (u v : Power k A n) :
    qMap ε S (u * v) = ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S),
      qMap ε p.1 u * qMap ε p.2 v := by
  induction S using Finset.strongInduction with
  | H S ih =>
    let f : Finset (Fin n) → Power k A n := fun T =>
      ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p => p.1 ∪ p.2 = T),
        qMap ε p.1 u * qMap ε p.2 v
    change qMap ε S (u * v) = f S
    have h1 : ∑ T ∈ S.powerset, qMap ε T (u * v) = ∑ T ∈ S.powerset, f T := by
      rw [sum_powerset_qMap, map_mul, ← sum_powerset_qMap ε S u, ← sum_powerset_qMap ε S v,
        Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_fiberwise_of_maps_to (t := S.powerset)
          (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) fun p hp => by
            simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
            exact Finset.union_subset hp.1 hp.2]
      refine Finset.sum_congr rfl fun T hT => Finset.sum_congr ?_ fun p _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hT ⊢
      constructor
      · rintro ⟨-, rfl⟩
        exact ⟨⟨Finset.subset_union_left, Finset.subset_union_right⟩, rfl⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨h₁.trans hT, h₂.trans hT⟩, h₃⟩
    have hsplit : ∀ F : Finset (Fin n) → Power k A n,
        ∑ T ∈ S.powerset, F T = F S + ∑ T ∈ S.ssubsets, F T := fun F =>
      (Finset.add_sum_erase _ _ (Finset.mem_powerset.2 subset_rfl)).symm
    rw [hsplit, hsplit,
      Finset.sum_congr rfl fun T hT => ih T (Finset.mem_ssubsets.1 hT)] at h1
    exact add_right_cancel h1

/-- The values of `qMap` at disjoint sets commute. -/
theorem commute_qMap {B C : Finset (Fin n)} (h : Disjoint B C) (u v : Power k A n) :
    qMap ε B u * qMap ε C v = qMap ε C v * qMap ε B u := by
  classical
  have h1 : ∀ e f : Fin n → A, qMap ε B (pure k e) * qMap ε C (pure k f) =
      qMap ε C (pure k f) * qMap ε B (pure k e) := fun e f => by
    rw [qMap_pure, qMap_pure, pure_mul_pure, pure_mul_pure]
    congr 1
    funext l
    simp only [Pi.mul_apply]
    by_cases hB : l ∈ B
    · rw [if_pos hB, if_neg (Finset.disjoint_left.1 h hB)]
      exact (Algebra.commutes _ _).symm
    · rw [if_neg hB]
      exact Algebra.commutes _ _
  have h2 : ∀ e : Fin n → A, LinearMap.mulLeft k⟦X⟧ (qMap ε B (pure k e)) ∘ₗ qMap ε C =
      LinearMap.mulRight k⟦X⟧ (qMap ε B (pure k e)) ∘ₗ qMap ε C :=
    fun e => linearMap_ext_pure _ _ (h1 e)
  have h3 : LinearMap.mulRight k⟦X⟧ (qMap ε C v) ∘ₗ qMap ε B =
      LinearMap.mulLeft k⟦X⟧ (qMap ε C v) ∘ₗ qMap ε B :=
    linearMap_ext_pure _ _ fun e => LinearMap.congr_fun (h2 e) v
  exact LinearMap.congr_fun h3 u

/-- At all legs `qMap` is the tensor power of `id - ε`. -/
theorem qMap_univ : qMap ε (Finset.univ : Finset (Fin n)) =
    Hadic.completedPowerMap k n (LinearMap.id - (augUnit k ε).toLinearMap) := by
  rw [qMap, Hadic.completedPowerMap]
  simp

variable (Δ : ∀ n, A →ₐ[k⟦X⟧] Power k A n)

/-- The defect of an element at a set of legs. -/
def defect (S : Finset (Fin n)) : A →ₗ[k⟦X⟧] Power k A n :=
  qMap ε S ∘ₗ (Δ n).toLinearMap

open Classical in
/-- The defect of a product. -/
theorem defect_mul (S : Finset (Fin n)) (x y : A) :
    defect ε Δ S (x * y) = ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S),
      defect ε Δ p.1 x * defect ε Δ p.2 y := by
  simp only [defect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact qMap_mul ε S _ _

/-- The defects of `1` at non-empty sets vanish. -/
theorem defect_one {S : Finset (Fin n)} (hS : S.Nonempty) : defect ε Δ S (1 : A) = 0 := by
  classical
  rw [defect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    show (1 : Power k A n) = pure k 1 by rw [pure, ← PiTensorProduct.one_def, map_one], qMap_pure]
  obtain ⟨l, hl⟩ := hS
  rw [pure, MultilinearMap.map_coord_zero _ l (by rw [if_pos hl, Pi.one_apply, map_one, sub_self]),
    map_zero]

/-- The elements all of whose defects are divisible by the power of `X` of the number of legs. -/
def strongLattice : Submodule k⟦X⟧ A :=
  ⨅ (n : ℕ) (S : Finset (Fin n)), (multiples k (Power k A n) S.card).comap (defect ε Δ S)

/-- Membership in the strong lattice. -/
theorem mem_strongLattice {x : A} : x ∈ strongLattice ε Δ ↔
    ∀ (n : ℕ) (S : Finset (Fin n)), defect ε Δ S x ∈ multiples k (Power k A n) S.card := by
  simp [strongLattice]

/-- The strong lattice is closed under products. -/
theorem mul_mem_strongLattice {x y : A} (hx : x ∈ strongLattice ε Δ)
    (hy : y ∈ strongLattice ε Δ) : x * y ∈ strongLattice ε Δ := by
  classical
  rw [mem_strongLattice] at *
  intro n S
  rw [defect_mul]
  refine Submodule.sum_mem _ fun p hp => multiples_anti ?_ (mul_mem_multiples (hx n p.1) (hy n p.2))
  rw [← (Finset.mem_filter.1 hp).2]
  exact Finset.card_union_le _ _

/-- The strong lattice contains `1`. -/
theorem one_mem_strongLattice : (1 : A) ∈ strongLattice ε Δ := by
  refine (mem_strongLattice ε Δ).2 fun n S => ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact mem_multiples.2 ⟨defect ε Δ ∅ 1, by simp⟩
  · rw [defect_one ε Δ hS]
    exact zero_mem _

/-- The defects of an element behave as those of a primitive one, modulo `X`. -/
structure IsPrimModH (x : A) : Prop where
  empty : ∀ n, defect ε Δ (∅ : Finset (Fin n)) x = 0
  mem : ∀ (n : ℕ) (S : Finset (Fin n)), defect ε Δ S x ∈ multiples k (Power k A n) (S.card - 1)
  single : ∀ (n : ℕ) (l : Fin n), defect ε Δ {l} x - leg k l x ∈ multiples k (Power k A n) 1

/-- An element is primitive modulo `X` if its images are sums over the legs of pure tensors
with the element in that leg and elements congruent to `1` elsewhere. -/
theorem isPrimModH_of_eq_sum {x : A} (hx : ε x = 0) (e : ∀ n, Fin n → Fin n → A)
    (hΔ : ∀ n, Δ n x = ∑ l, pure k (e n l)) (hdiag : ∀ n l, e n l l = x)
    (haug : ∀ n l j, j ≠ l → ε (e n l j) = 1)
    (hcongr : ∀ n l j, j ≠ l → e n l j - 1 ∈ multiples k A 1) : IsPrimModH ε Δ x := by
  classical
  have hz : augUnit k ε x = 0 := by rw [augUnit_apply, hx, map_zero]
  have hone : ∀ n l j, j ≠ l → augUnit k ε (e n l j) = 1 := fun n l j h => by
    rw [augUnit_apply, haug n l j h, map_one]
  have hdef : ∀ (n : ℕ) (S : Finset (Fin n)), defect ε Δ S x = ∑ l ∈ S,
      pure k (fun j => if j = l then x else if j ∈ S then e n l j - 1 else 1) := fun n S => by
    rw [defect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔ, map_sum]
    simp only [qMap_pure]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      congr 1
      funext j
      by_cases hj : j = l
      · subst hj
        rw [if_pos rfl, if_pos hl, hdiag, hz, sub_zero]
      · rw [if_neg hj, hone n l j hj]
    · rw [pure, MultilinearMap.map_coord_zero _ l (by rw [if_neg hl, hdiag, hz]), map_zero]
  refine ⟨fun n => by rw [hdef, Finset.sum_empty], fun n S => ?_, fun n l => ?_⟩
  · rw [hdef]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [← Finset.card_erase_of_mem hl]
    refine pure_mem_multiples k _ _ fun j hj => ?_
    obtain ⟨hjl, hjS⟩ := Finset.mem_erase.1 hj
    rw [if_neg hjl, if_pos hjS]
    exact hcongr n l j hjl
  · rw [hdef, Finset.sum_singleton,
      show (fun j => if j = l then x else if j ∈ ({l} : Finset (Fin n)) then e n l j - 1 else 1) =
        Pi.mulSingle (M := fun _ => A) l x from funext fun j => by
        by_cases hj : j = l <;> simp [hj], sub_self]
    exact zero_mem _

variable {ε Δ}

/-- Multiples by `X` of elements primitive modulo `X` lie in the strong lattice. -/
theorem IsPrimModH.X_smul_mem {x : A} (hx : IsPrimModH ε Δ x) :
    (X : k⟦X⟧) • x ∈ strongLattice ε Δ := by
  refine (mem_strongLattice ε Δ).2 fun n S => ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [map_smul, hx.empty, smul_zero]
    exact zero_mem _
  · obtain ⟨y, hy⟩ := mem_multiples.1 (hx.mem n S)
    rw [map_smul, hy, smul_smul, ← pow_succ', Nat.sub_add_cancel hS.card_pos]
    exact smul_mem_multiples _ _

/-- Commutators of elements primitive modulo `X` are primitive modulo `X`. -/
theorem IsPrimModH.commutator {x y : A} (hx : IsPrimModH ε Δ x) (hy : IsPrimModH ε Δ y) :
    IsPrimModH ε Δ (x * y - y * x) := by
  classical
  have hd : ∀ (n : ℕ) (S : Finset (Fin n)), defect ε Δ S (x * y - y * x) =
      ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S),
        (defect ε Δ p.1 x * defect ε Δ p.2 y - defect ε Δ p.2 y * defect ε Δ p.1 x) :=
      fun n S => by
    rw [map_sub, defect_mul, defect_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => Prod.swap_swap _)
      (fun _ _ => Prod.swap_swap _) fun _ _ => rfl
    all_goals
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [Finset.union_comm]; exact hp.2⟩
  refine ⟨fun n => ?_, fun n S => ?_, fun n l => ?_⟩
  · rw [map_sub, defect_mul, defect_mul]
    simp [hx.empty, hy.empty, Finset.filter_singleton]
  · rw [hd]
    refine Submodule.sum_mem _ fun p hp => ?_
    by_cases hdis : Disjoint p.1 p.2
    · simp only [defect, LinearMap.comp_apply, commute_qMap ε hdis, sub_self]
      exact zero_mem _
    · have hc : S.card + 1 ≤ p.1.card + p.2.card := by
        have h1 := Finset.card_union_add_card_inter p.1 p.2
        have h2 : 0 < (p.1 ∩ p.2).card :=
          Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hdis)
        rw [(Finset.mem_filter.1 hp).2] at h1
        omega
      refine sub_mem (multiples_anti ?_ (mul_mem_multiples (hx.mem n p.1) (hy.mem n p.2)))
        (multiples_anti ?_ (mul_mem_multiples (hy.mem n p.2) (hx.mem n p.1))) <;> omega
  · have hone : ∀ a b : A, (∀ n, defect ε Δ (∅ : Finset (Fin n)) a = 0) →
        (∀ n, defect ε Δ (∅ : Finset (Fin n)) b = 0) →
        defect ε Δ {l} (a * b) = defect ε Δ {l} a * defect ε Δ {l} b := fun a b ha hb => by
      rw [defect_mul, Finset.sum_eq_single ({l}, {l})]
      · intro p hp hne
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.subset_singleton_iff] at hp
        rcases hp.1 with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2, ha, hb]
        exact absurd (Prod.ext h1 h2) hne
      · simp
    have hl : leg k l (x * y - y * x) = leg k l x * leg k l y - leg k l y * leg k l x := by
      simp only [leg, pure_mul_pure, ← Pi.mulSingle_mul]
      rw [show (Pi.mulSingle l (x * y - y * x) : Fin n → A) = Function.update (1 : Fin n → A) l (x * y - y * x)
        from rfl, pure, MultilinearMap.map_update_sub, map_sub]
      rfl
    rw [map_sub, hone x y hx.empty hy.empty, hone y x hy.empty hx.empty, hl]
    have hmul : ∀ {a a' b b' : Power k A n}, a - a' ∈ multiples k (Power k A n) 1 → b - b' ∈ multiples k (Power k A n) 1 →
        a * b - a' * b' ∈ multiples k (Power k A n) 1 := fun {a a' b b'} ha hb => by
      rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by rw [sub_mul, mul_sub]; abel]
      exact add_mem (mul_right_mem_multiples ha _) (mul_left_mem_multiples _ hb)
    convert sub_mem (hmul (hx.single n l) (hy.single n l)) (hmul (hy.single n l) (hx.single n l))
      using 1
    abel

end Export.DrinfeldLattice

end
