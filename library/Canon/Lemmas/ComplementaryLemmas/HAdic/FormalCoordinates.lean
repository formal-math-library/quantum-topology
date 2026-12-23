/-
Coordinates with arbitrary power series as coefficients.
-/
import Canon.Lemmas.Hadic.ClaspFormExists
import Canon.Lemmas.Hadic.PowerBasis

/-!
# Coordinates with arbitrary power series as coefficients

Let `e` be a family that tends to `0` in a `k⟦X⟧`-module `V`.  Every family `a` of power series has
a sum `∑ aᵢ eᵢ` when `V` is complete; the coefficients need not tend to `0`.  This file shows, over
a field, that the coefficients depend continuously on the sum when they are unique, and that
uniqueness passes to the tensors of the members of `e` in the completed tensor powers of an algebra
with a topological basis.

## Main results

* `ComplementaryLemmas.formalSpan`: the sums of a family with arbitrary power series as coefficients.
* `ComplementaryLemmas.hasSum_multilinearMap`: the value of a multilinear map on convergent sums.
* `ComplementaryLemmas.exists_forall_hasSum_exists_eq_smul`: the coefficients are continuous.
* `ComplementaryLemmas.eq_zero_of_hasSum_tprod_zero`: uniqueness of coefficients in tensor powers.
-/

open PowerSeries Hadic

namespace ComplementaryLemmas

section Sums

variable (k : Type*) [CommRing k] {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W]
  [Module k⟦X⟧ W] {ι κ : Type*}

/-- The sums of a family with arbitrary power series as coefficients. -/
def formalSpan (e : ι → V) : Submodule k⟦X⟧ V where
  carrier := {x | ∃ a : ι → k⟦X⟧, Hadic.HasSum k (fun i => a i • e i) x}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [Pi.add_apply, add_smul, Pi.add_def] using ha.add k hb⟩
  zero_mem' := ⟨0, by simpa only [Pi.zero_apply, zero_smul, Pi.zero_def] using hasSum_zero k⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    exact ⟨c • a, by simpa only [Pi.smul_apply, Pi.smul_def, smul_smul, smul_eq_mul] using
      Hadic.HasSum.smul k ha c⟩

/-- Sums in a product of two modules are formed in the factors. -/
theorem hasSum_prodMk {x : ι → V} {y : ι → W} {s : V} {t : W} (hx : Hadic.HasSum k x s)
    (hy : Hadic.HasSum k y t) : Hadic.HasSum k (fun i => (x i, y i)) (s, t) := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hx n
  obtain ⟨F', hF'⟩ := hy n
  refine ⟨F ∪ F', fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF G (Finset.subset_union_left.trans hG)
  obtain ⟨v, hv⟩ := hF' G (Finset.subset_union_right.trans hG)
  exact ⟨(u, v), Prod.ext (by simpa [Prod.fst_sum] using hu) (by simpa [Prod.snd_sum] using hv)⟩

/-- The sum of a family of multiples of `X ^ n` is a multiple of `X ^ n`. -/
theorem exists_eq_smul_of_hasSum {n : ℕ} {x : ι → V} {s : V} (hs : Hadic.HasSum k x s)
    (h : ∀ i, ∃ y, x i = (X ^ n : k⟦X⟧) • y) : ∃ y, s = (X ^ n : k⟦X⟧) • y := by
  obtain ⟨F, hF⟩ := hs n
  obtain ⟨y, hy⟩ := hF F (Finset.Subset.refl F)
  obtain ⟨z, hz⟩ := exists_sum_eq_smul k F fun i _ => h i
  exact ⟨y + z, by rw [smul_add, ← hy, ← hz, sub_add_cancel]⟩

/-- A linear map on a submodule which is continuous for the topology of the whole module may be
applied term by term to a sum that converges in the whole module. -/
theorem hasSum_apply_of_continuous {P : Submodule k⟦X⟧ V} (f : P →ₗ[k⟦X⟧] W)
    (hf : ∀ n : ℕ, ∃ m : ℕ, ∀ u : P, (∃ v, (u : V) = (X ^ m : k⟦X⟧) • v) →
      ∃ w, f u = (X ^ n : k⟦X⟧) • w) {x : ι → P} {s : P}
    (hs : Hadic.HasSum k (fun i => (x i : V)) (s : V)) :
    Hadic.HasSum k (fun i => f (x i)) (f s) := by
  intro n
  obtain ⟨m, hm⟩ := hf n
  obtain ⟨F, hF⟩ := hs m
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨v, hv⟩ := hF G hG
  obtain ⟨w, hw⟩ := hm (s - ∑ i ∈ G, x i) ⟨v, by rw [← hv, Submodule.coe_sub, Submodule.coe_sum]⟩
  exact ⟨w, by rw [← hw, map_sub, map_sum]⟩

/-- Summation over a product in two steps: the sums over the second index have the same sum as the
whole family. -/
theorem hasSum_of_hasSum_prod {f : ι × κ → V} {s : V} (hf : Hadic.HasSum k f s) {g : ι → V}
    (hg : ∀ i, Hadic.HasSum k (fun j => f (i, j)) (g i)) : Hadic.HasSum k g s := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hf n
  refine ⟨F.image Prod.fst, fun G hG => ?_⟩
  choose H hH using fun i => hg i n
  let P : ι → Finset κ := fun i => H i ∪ F.image Prod.snd
  obtain ⟨u, hu⟩ := hF (G.sigma P |>.map (Equiv.sigmaEquivProd ι κ).toEmbedding) fun p hp => by
    rw [Finset.mem_map_equiv, Finset.mem_sigma]
    exact ⟨hG (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨v, hv⟩ := exists_sum_eq_smul k (n := n) (x := fun i => g i - ∑ j ∈ P i, f (i, j)) G
    fun i _ => hH i (P i) Finset.subset_union_left
  refine ⟨u - v, ?_⟩
  rw [smul_sub, ← hu, ← hv, Finset.sum_map, Finset.sum_sigma, Finset.sum_sub_distrib]
  simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
  abel

/-- The value of a multilinear map at a family one member of which is a multiple of `X ^ n` is a
multiple of `X ^ n`. -/
theorem exists_multilinearMap_eq_smul {m : ℕ} (f : MultilinearMap k⟦X⟧ (fun _ : Fin m => V) W)
    {n : ℕ} {z : Fin m → V} (i : Fin m) (h : ∃ y, z i = (X ^ n : k⟦X⟧) • y) :
    ∃ w, f z = (X ^ n : k⟦X⟧) • w := by
  obtain ⟨y, hy⟩ := h
  refine ⟨f (Function.update z i y), ?_⟩
  rw [← f.map_update_smul, ← hy, Function.update_eq_self]

/-- The values of a multilinear map on families that tend to `0` tend to `0`. -/
theorem isZeroConvergent_multilinearMap {m : ℕ} (f : MultilinearMap k⟦X⟧ (fun _ : Fin m => V) W)
    {v : Fin m → ι → V} (hv : ∀ i, IsZeroConvergent k (v i)) :
    IsZeroConvergent k fun p : Fin m → ι => f fun i => v i (p i) := by
  classical
  refine (isZeroConvergent_iff k).2 fun n => ?_
  choose F hF using fun i => (isZeroConvergent_iff k).1 (hv i) n
  refine ⟨Fintype.piFinset F, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ∉ F i := by simpa [Fintype.mem_piFinset] using hp
  exact exists_multilinearMap_eq_smul k f i (hF i _ hi)

/-- **The value of a multilinear map on convergent sums** is the sum of its values on the terms. -/
theorem hasSum_multilinearMap {m : ℕ} (f : MultilinearMap k⟦X⟧ (fun _ : Fin m => V) W)
    {v : Fin m → ι → V} {x : Fin m → V} (hx : ∀ i, Hadic.HasSum k (v i) (x i)) :
    Hadic.HasSum k (fun p : Fin m → ι => f fun i => v i (p i)) (f x) := by
  classical
  intro n
  choose F hF using fun i => hx i n
  choose F' hF' using fun i => (isZeroConvergent_iff k).1 (hx i).isZeroConvergent n
  choose y hy using fun i => hF i (F i ∪ F' i) Finset.subset_union_left
  set s : Fin m → V := fun i => ∑ j ∈ F i ∪ F' i, v i j with hs
  have hfs : f s = ∑ p ∈ Fintype.piFinset fun i => F i ∪ F' i, f fun i => v i (p i) :=
    f.map_sum_finset _ _
  -- the difference of the values at `x` and `s`
  have hdiff : ∃ w, f x - f s = (X ^ n : k⟦X⟧) • w := by
    have h : ∀ t : Finset (Fin m), ∃ w, f (t.piecewise x s) - f s = (X ^ n : k⟦X⟧) • w := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert i t hi ih =>
        obtain ⟨w, hw⟩ := ih
        obtain ⟨w', hw'⟩ := exists_multilinearMap_eq_smul k f (n := n)
          (z := Function.update (t.piecewise x s) i (x i - s i)) i
          ⟨y i, by rw [Function.update_self, ← hy]⟩
        refine ⟨w' + w, ?_⟩
        rw [smul_add, ← hw, ← hw', f.map_update_sub, Finset.piecewise_insert]
        have e : Function.update (t.piecewise x s) i (s i) = t.piecewise x s := by
          rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
        rw [e]
        abel
    simpa using h Finset.univ
  obtain ⟨w, hw⟩ := hdiff
  refine ⟨Fintype.piFinset fun i => F i ∪ F' i, fun G hG => ?_⟩
  obtain ⟨z, hz⟩ := exists_sum_eq_smul k (n := n) (x := fun p : Fin m → ι => f fun i => v i (p i))
    (G \ Fintype.piFinset fun i => F i ∪ F' i) fun p hp => by
      obtain ⟨i, hi⟩ : ∃ i, p i ∉ F i ∪ F' i := by
        simpa [Fintype.mem_piFinset] using (Finset.mem_sdiff.1 hp).2
      exact exists_multilinearMap_eq_smul k f i
        (hF' i (p i) fun h => hi (Finset.mem_union_right _ h))
  refine ⟨w - z, ?_⟩
  rw [← Finset.sum_sdiff hG, hz, smul_sub, ← hw, ← hfs]
  abel

end Sums

section Continuity

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Over a field, the coefficients in a family that tends to `0` are continuous functions of the sum
when they are unique. -/
theorem exists_forall_hasSum_exists_eq_smul {e : ι → V} (he : IsZeroConvergent k e)
    (hu : ∀ a : ι → k⟦X⟧, Hadic.HasSum k (fun i => a i • e i) 0 → a = 0) (j : ι) (n : ℕ) :
    ∃ m : ℕ, ∀ (a : ι → k⟦X⟧) (x : V), Hadic.HasSum k (fun i => a i • e i) x →
      (∃ y, x = (X ^ m : k⟦X⟧) • y) → ∃ b, a j = (X ^ n : k⟦X⟧) • b := by
  classical
  by_contra! hcon
  have hn : 0 < n := by
    by_contra h
    obtain ⟨a, x, -, -, hb⟩ := hcon 0
    exact hb (a j) (by simp [show n = 0 by omega])
  -- the coefficient of index `j` modulo `X ^ n`, together with the sum
  let I : Submodule k⟦X⟧ k⟦X⟧ := Submodule.span k⟦X⟧ {X ^ n}
  have hI : ∀ {f g : k⟦X⟧}, I.mkQ f = I.mkQ g ↔ ∀ i < n, coeff i f = coeff i g := fun {f g} => by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Submodule.mem_span_singleton]
    simp only [← sub_eq_zero (a := coeff _ f), ← map_sub]
    rw [← exists_eq_X_pow_smul_iff]
    exact exists_congr fun a => by rw [smul_eq_mul, smul_eq_mul, mul_comm, eq_comm]
  let e' : ι → V × (k⟦X⟧ ⧸ I) := fun i => (e i, if i = j then I.mkQ 1 else 0)
  have he' : IsZeroConvergent k e' := by
    refine (isZeroConvergent_iff k).2 fun m => ?_
    obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 he m
    refine ⟨insert j F, fun i hi => ?_⟩
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨y, hy⟩ := hF i hi.2
    exact ⟨(y, 0), Prod.ext hy (by simp [e', hi.1])⟩
  have hsum : ∀ {a : ι → k⟦X⟧} {x : V}, Hadic.HasSum k (fun i => a i • e i) x →
      Hadic.HasSum k (fun i => a i • e' i) (x, I.mkQ (a j)) := fun {a x} hx => by
    have h := hasSum_of_eq_zero k
      (x := fun i => a i • (if i = j then I.mkQ 1 else 0)) {j} fun i hi => by
        rw [if_neg (by simpa using hi), smul_zero]
    rw [Finset.sum_singleton, if_pos rfl, ← map_smul, smul_eq_mul, mul_one] at h
    exact hasSum_prodMk k hx h
  have hmem : ((0 : V), I.mkQ (X ^ (n - 1))) ∈ Hadic.closure k (formalSpan k e') := by
    intro m
    obtain ⟨a, x, hx, ⟨y, hy⟩, hb⟩ := hcon m
    -- the first coefficient that does not vanish
    have hex : ∃ d, d < n ∧ coeff d (a j) ≠ 0 := by
      by_contra! h
      obtain ⟨b, hb'⟩ := exists_eq_X_pow_smul_iff.2 h
      exact hb b hb'
    obtain ⟨hd, hd0⟩ := Nat.find_spec hex
    set d := Nat.find hex
    have hlow : ∀ i < d, coeff i (a j) = 0 := fun i hi => by
      by_contra h
      exact Nat.find_min hex hi ⟨hi.trans hd, h⟩
    let c : k⟦X⟧ := C (coeff d (a j))⁻¹ * X ^ (n - 1 - d)
    refine ⟨c • (x, I.mkQ (a j)), (formalSpan k e').smul_mem c ⟨a, hsum hx⟩,
      (-(c • y), 0), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_neg, zero_sub, hy]
      rw [smul_comm]
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_zero]
      rw [sub_eq_zero, ← map_smul, hI]
      intro i hi
      rw [coeff_X_pow, smul_eq_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases hi1 : i = n - 1
      · rw [if_pos hi1, if_pos (by omega), hi1, show n - 1 - (n - 1 - d) = d by omega,
          inv_mul_cancel₀ hd0]
      · rw [if_neg hi1]
        split_ifs with h
        · rw [hlow (i - (n - 1 - d)) (by omega), mul_zero]
        · rw [mul_zero]
  obtain ⟨a, ha⟩ := exists_hasSum_smul_of_mem_closure he' (formalSpan k e') (fun _ h => h) hmem
  have ha0 : a = 0 := hu a (by simpa using ha.map k (LinearMap.fst k⟦X⟧ V (k⟦X⟧ ⧸ I)))
  obtain ⟨F, hF⟩ := ha n
  obtain ⟨⟨y, b⟩, hb⟩ := hF F le_rfl
  obtain ⟨b, rfl⟩ := I.mkQ_surjective b
  have h1 := congrArg Prod.snd hb
  simp only [ha0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, Prod.smul_snd] at h1
  rw [← map_smul, hI] at h1
  have h2 := h1 (n - 1) (by omega)
  rw [coeff_X_pow, if_pos rfl, smul_eq_mul, coeff_X_pow_mul', if_neg (by omega)] at h2
  exact one_ne_zero h2

end Continuity

section Tensor

variable {k : Type*} [CommRing k] {ι μ : Type*}

/-- Uniqueness of coefficients for products.  Let `m` be a matrix of power series whose rows tend to
`0`, and suppose that a family of power series is zero when its products with all the rows of `m`
have sum `0`.  The same then holds for the families with `n` indices and the products of `n`
rows. -/
theorem eq_zero_of_hasSum_prod_zero {m : μ → ι → k⟦X⟧} (hm : ∀ q, IsZeroConvergent k (m q))
    (hu : ∀ b : ι → k⟦X⟧, (∀ q, Hadic.HasSum k (fun j => b j * m q j) 0) → b = 0) :
    ∀ (n : ℕ) (a : (Fin n → ι) → k⟦X⟧),
      (∀ q : Fin n → μ, Hadic.HasSum k (fun p => a p * ∏ i, m (q i) (p i)) 0) → a = 0
  | 0, a, ha => funext fun p => by
      obtain rfl : p = Fin.elim0 := Subsingleton.elim _ _
      have h1 := ha Fin.elim0
      have h2 := hasSum_sum k fun p : Fin 0 → ι => a p * ∏ i, m ((Fin.elim0 : Fin 0 → μ) i) (p i)
      have h3 := h2.unique k h1
      simpa [Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → ι) Fin.elim0] using h3
  | n + 1, a, ha => by
      have hq : ∀ (q : Fin n → μ), ∃ b : ι → k⟦X⟧, ∀ j,
          Hadic.HasSum k (fun p : Fin n → ι => a (Fin.cons j p) * ∏ i, m (q i) (p i)) (b j) :=
        fun q => Classical.skolem.1 fun j => by
          have h0 : IsZeroConvergent k fun p : Fin n → ι => ∏ i, m (q i) (p i) := by
            simpa using isZeroConvergent_multilinearMap k
              (MultilinearMap.mkPiAlgebra k⟦X⟧ (Fin n) k⟦X⟧) fun i => hm (q i)
          exact (h0.smul_left k fun p => a (Fin.cons j p)).exists_hasSum k
      have h0 : ∀ j, (fun p : Fin n → ι => a (Fin.cons j p)) = 0 := fun j =>
        eq_zero_of_hasSum_prod_zero hm hu n _ fun q => by
          obtain ⟨b, hb⟩ := hq q
          have hb0 : b = 0 := hu b fun q₀ => by
            have h1 := (ha (Fin.cons q₀ q)).comp_equiv k (Fin.consEquiv fun _ => ι)
            refine hasSum_of_hasSum_prod k h1 fun j => ?_
            have h2 := (hb j).smul k (m q₀ j)
            convert h2 using 1
            · funext p
              change a (Fin.cons j p) * ∏ i, m ((Fin.cons q₀ q : Fin (n + 1) → μ) i)
                ((Fin.cons j p : Fin (n + 1) → ι) i) = _
              simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
                smul_eq_mul]
              ring
            · rw [smul_eq_mul, mul_comm]
          have h1 := hb j
          rwa [hb0] at h1
      funext p
      rw [← Fin.cons_self_tail p]
      exact congrFun (h0 (p 0)) (Fin.tail p)

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

/-- Let `A` be an algebra with a topological basis and `c` a family of elements of `A` that tends to
`0` and has unique coefficients: only the zero family of coefficients has sum `0`.  The tensors of
the members of `c` in a completed tensor power of `A` then have unique coefficients. -/
theorem eq_zero_of_hasSum_tprod_zero {e : μ → A} (he : IsTopologicalBasis k e) {c : ι → A}
    (hc : IsZeroConvergent k c)
    (hu : ∀ a : ι → k⟦X⟧, Hadic.HasSum k (fun i => a i • c i) 0 → a = 0)
    {a : (Fin n → ι) → k⟦X⟧}
    (ha : Hadic.HasSum k (fun p => a p • (Hadic.toCompletion k _
      (PiTensorProduct.tprod k⟦X⟧ fun i => c (p i)) : Hadic.completedPower k A n)) 0) : a = 0 := by
  have := he.isAdicComplete
  refine eq_zero_of_hasSum_prod_zero (m := fun q j => he.coord (c j) q)
    (fun q => hc.map k ((LinearMap.proj q).comp he.coord)) (fun b hb => ?_) n a fun q => ?_
  · obtain ⟨x, hx⟩ := (hc.smul_left k b).exists_hasSum k
    refine hu b ?_
    have hx0 : x = 0 := he.coord_injective (funext fun q => by
      have h := hx.map k ((LinearMap.proj q).comp he.coord)
      rw [map_zero]
      exact h.unique k (by simpa using hb q))
    rwa [hx0] at hx
  · have h := ha.map k (powerCoord he q)
    simp only [map_smul, map_zero, powerCoord_tprod, smul_eq_mul] at h
    exact h

end Tensor

end ComplementaryLemmas
