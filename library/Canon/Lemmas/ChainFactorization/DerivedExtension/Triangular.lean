/-
Quasi-isomorphisms between products and between direct sums with triangular differentials.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex

/-!
# Triangular products and sums of complexes

Let the differential of a product of graded complexes be diagonal up to components of smaller rank.
A map between two such products, of the same kind, is a quasi-isomorphism if its diagonal consists
of quasi-isomorphisms.  The same is true of direct sums, where the ranks go the other way.

## Main definitions

* `ChainFactorization.DerivedExtension.GComplex.IsProduct`: triangular products.
* `ChainFactorization.DerivedExtension.GComplex.IsSum`: triangular direct sums.

## Main results

* `ChainFactorization.DerivedExtension.GComplex.IsProduct.isHomologyIso`
* `ChainFactorization.DerivedExtension.GComplex.IsSum.isHomologyIso`
-/

universe w v v' v₁ v₂ u

namespace ChainFactorization.DerivedExtension.GComplex

variable {R : Type w} [CommRing R] {M : GComplex.{w, v} R} {N : GComplex.{w, v'} R}
  {f : M.carrier →ₗ[R] N.carrier}

instance (M : GComplex.{w, v} R) : DirectSum.Decomposition M.deg := M.decomposition

/-- A map that shifts degrees takes the parts of an element to the parts of its image. -/
theorem map_decompose {g : M.carrier →ₗ[R] N.carrier} (k : ℤ)
    (hg : ∀ {n x}, x ∈ M.deg n → g x ∈ N.deg (n + k)) (x : M.carrier) (n : ℤ) :
    g (DirectSum.decompose M.deg x n) = DirectSum.decompose N.deg (g x) (n + k) := by
  refine M.induction (P := fun x => g (DirectSum.decompose M.deg x n) =
    DirectSum.decompose N.deg (g x) (n + k)) (by simp) (fun {m x} hx => ?_)
    (fun a b ha hb => ?_) x
  · by_cases h : m = n
    · subst h
      rw [DirectSum.decompose_of_mem_same M.deg hx, DirectSum.decompose_of_mem_same N.deg (hg hx)]
    · rw [DirectSum.decompose_of_mem_ne M.deg hx h, map_zero,
        DirectSum.decompose_of_mem_ne N.deg (hg hx) (by omega)]
  · simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, ha, hb]

theorem d_decompose (M : GComplex.{w, v} R) (x : M.carrier) (n : ℤ) :
    M.d (DirectSum.decompose M.deg x n) = DirectSum.decompose M.deg (M.d x) (n - 1) :=
  map_decompose (-1) M.d_mem x n

theorem map_decompose_same (hf : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n) (x : M.carrier) (n : ℤ) :
    f (DirectSum.decompose M.deg x n) = DirectSum.decompose N.deg (f x) n :=
  (map_decompose 0 (fun h => by rw [add_zero]; exact hf h) x n).trans (by rw [add_zero])

/-- **Homogeneous elements suffice**: a map of graded complexes is a quasi-isomorphism if the
homogeneous cycles of its cone are boundaries. -/
theorem isHomologyIso_of_homogeneous (hf : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (h : ∀ n, ∀ x ∈ M.deg (n - 1), ∀ y ∈ N.deg n, M.d x = 0 →
      N.d y + f x = 0 → ∃ x' y', x + M.d x' = 0 ∧ y = N.d y' + f x') :
    IsHomologyIso M.d N.d f := by
  classical
  refine ⟨hfd, fun x hx ⟨y, hy⟩ => ?_, fun z hz => ?_⟩
  · rw [← DirectSum.sum_support_decompose M.deg x]
    refine sum_mem fun n _ => ?_
    obtain ⟨x', -, hx', -⟩ := h (n + 1) (DirectSum.decompose M.deg x n)
      (by rw [add_sub_cancel_right]; exact Subtype.prop _) (-DirectSum.decompose N.deg y (n + 1))
      (neg_mem (Subtype.prop _)) (by rw [d_decompose, hx]; simp) (by
        rw [map_neg, d_decompose, hy, map_decompose_same hf, add_sub_cancel_right, neg_add_cancel])
    exact ⟨-x', by rw [map_neg]; exact neg_eq_of_add_eq_zero_left hx'⟩
  · have key (n : ℤ) : ∃ x, M.d x = 0 ∧ (DirectSum.decompose N.deg z n : N.carrier) - f x ∈
        LinearMap.range N.d := by
      obtain ⟨x, y, hx, hy⟩ := h n 0 (zero_mem _) (DirectSum.decompose N.deg z n) (Subtype.prop _)
        (map_zero _) (by rw [d_decompose, hz]; simp)
      exact ⟨x, by rwa [zero_add] at hx, y, by rw [hy, add_sub_cancel_right]⟩
    choose x hx hx' using key
    refine ⟨∑ n ∈ (DirectSum.decompose N.deg z).support, x n, by simp [hx], ?_⟩
    nth_rw 1 [← DirectSum.sum_support_decompose N.deg z]
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun n _ => hx' n

/-- A homogeneous cycle of the cone of a quasi-isomorphism bounds a homogeneous element. -/
theorem exists_of_isHomologyIso (h : IsHomologyIso M.d N.d f)
    (hf : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n) {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg (n - 1))
    {y : N.carrier} (hy : y ∈ N.deg n) (hx' : M.d x = 0) (hxy : N.d y + f x = 0) :
    ∃ x' ∈ M.deg n, ∃ y' ∈ N.deg (n + 1), x + M.d x' = 0 ∧ y = N.d y' + f x' := by
  have hfd (x) : f (M.d x) = N.d (f x) := LinearMap.congr_fun h.1 x
  obtain ⟨a, rfl⟩ := h.2.1 x hx' ⟨-y, by rw [map_neg, neg_eq_iff_add_eq_zero, hxy]⟩
  obtain ⟨a', ha', b, hb⟩ := h.2.2 (y + f a) (by rw [map_add, ← hfd, hxy])
  refine ⟨DirectSum.decompose M.deg (a' - a) n, Subtype.prop _,
    DirectSum.decompose N.deg b (n + 1), Subtype.prop _, ?_, ?_⟩
  · rw [d_decompose, map_sub, ha', zero_sub, DirectSum.decompose_of_mem_same M.deg (neg_mem hx),
      add_neg_cancel]
  · have e : N.d b = y - f (a' - a) := by rw [hb, map_sub]; abel
    rw [d_decompose, e, add_sub_cancel_right, DirectSum.decompose_sub, map_decompose_same hf]
    simp [DirectSum.decompose_of_mem_same N.deg hy]

section Complete

/-- A decreasing filtration by subcomplexes, in which sums of homogeneous sequences exist. -/
structure IsComplete (M : GComplex.{w, v} R) (F : ℕ → Submodule R M.carrier) : Prop where
  zero : F 0 = ⊤
  d_mem {k n x} : x ∈ M.deg n → x ∈ F k → M.d x ∈ F k
  eq_zero {n x} : x ∈ M.deg n → (∀ k, x ∈ F k) → x = 0
  exists_limit {n} {s : ℕ → M.carrier} : (∀ k, s k ∈ M.deg n) → (∀ k, s (k + 1) - s k ∈ F k) →
    ∃ t ∈ M.deg n, ∀ k, t - s k ∈ F k

/-- **Complete filtrations.** A map of graded complexes with complete filtrations is a
quasi-isomorphism if it is one on the graded pieces. -/
theorem isHomologyIso_of_isComplete {F : ℕ → Submodule R M.carrier}
    {G : ℕ → Submodule R N.carrier} (hF : M.IsComplete F) (hG : N.IsComplete G)
    (hf : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n) (hfF : ∀ {k x}, x ∈ F k → f x ∈ G k)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f)
    (h : ∀ n k, ∀ x ∈ M.deg (n - 1) ⊓ F k, ∀ y ∈ N.deg n ⊓ G k, M.d x = 0 → N.d y + f x = 0 →
      ∃ x' ∈ M.deg n ⊓ F k, ∃ y' ∈ N.deg (n + 1) ⊓ G k, x + M.d x' ∈ F (k + 1) ∧
        y - N.d y' - f x' ∈ G (k + 1)) : IsHomologyIso M.d N.d f := by
  have hfd' (x) : f (M.d x) = N.d (f x) := LinearMap.congr_fun hfd x
  refine isHomologyIso_of_homogeneous hf hfd fun n x hx y hy hx' hxy => ?_
  let P (k : ℕ) (z : M.carrier × N.carrier) : Prop := (z.1 ∈ M.deg n ∧ z.2 ∈ N.deg (n + 1)) ∧
    x + M.d z.1 ∈ F k ∧ y - N.d z.2 - f z.1 ∈ G k
  have step (k : ℕ) (z : M.carrier × N.carrier) (hz : P k z) :
      ∃ z', P (k + 1) z' ∧ z'.1 - z.1 ∈ F k ∧ z'.2 - z.2 ∈ G k := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    obtain ⟨u, hu, v, hv, h₅, h₆⟩ := h n k (x + M.d z.1) ⟨add_mem hx (M.d_mem h₁), h₃⟩
      (y - N.d z.2 - f z.1) ⟨sub_mem (sub_mem hy (by simpa using N.d_mem h₂)) (hf h₁), h₄⟩
      (by rw [map_add, hx', M.d_d, add_zero]) (by
        rw [map_sub, map_sub, N.d_d, map_add, hfd', sub_zero, sub_add_add_cancel, hxy])
    exact ⟨(z.1 + u, z.2 + v), ⟨⟨add_mem h₁ hu.1, add_mem h₂ hv.1⟩,
      by rwa [map_add, ← add_assoc], by
        have e : y - N.d (z.2 + v) - f (z.1 + u) = y - N.d z.2 - f z.1 - N.d v - f u := by
          rw [map_add, map_add]
          abel
        exact e ▸ h₆⟩, by simpa using hu.2, by simpa using hv.2⟩
  have h₀ : P 0 0 := ⟨⟨zero_mem _, zero_mem _⟩, hF.zero ▸ trivial, hG.zero ▸ trivial⟩
  let s (k : ℕ) : {z // P k z} := k.rec ⟨0, h₀⟩ fun k z => ⟨(step k z.1 z.2).choose,
    (step k z.1 z.2).choose_spec.1⟩
  obtain ⟨a, ha, ha'⟩ := hF.exists_limit (s := fun k => (s k).1.1) (fun k => (s k).2.1.1)
    fun k => (step k (s k).1 (s k).2).choose_spec.2.1
  obtain ⟨b, hb, hb'⟩ := hG.exists_limit (s := fun k => (s k).1.2) (fun k => (s k).2.1.2)
    fun k => (step k (s k).1 (s k).2).choose_spec.2.2
  refine ⟨a, b, hF.eq_zero (add_mem hx (M.d_mem ha)) fun k => ?_, ?_⟩
  · have e : x + M.d a = x + M.d (s k).1.1 + M.d (a - (s k).1.1) := by
      rw [map_sub]
      abel
    exact e ▸ add_mem (s k).2.2.1 (hF.d_mem (sub_mem ha (s k).2.1.1) (ha' k))
  · rw [← sub_eq_zero]
    refine hG.eq_zero (sub_mem hy (add_mem (by simpa using N.d_mem hb) (hf ha))) fun k => ?_
    have e : y - (N.d b + f a) = y - N.d (s k).1.2 - f (s k).1.1 - N.d (b - (s k).1.2) -
        f (a - (s k).1.1) := by
      rw [map_sub, map_sub]
      abel
    exact e ▸ sub_mem (sub_mem (s k).2.2.2 (hG.d_mem (sub_mem hb (s k).2.1.2) (hb' k)))
      (hfF (ha' k))

end Complete

section Product

variable {I : Type u} {r : I → ℕ} {A : I → GComplex.{w, v₁} R} {B : I → GComplex.{w, v₂} R}

/-- A complex is the product of the complexes `A i`, by the maps `ev i`, with a differential that is
diagonal up to components of smaller rank. -/
structure IsProduct (M : GComplex.{w, v} R) (r : I → ℕ) (A : I → GComplex.{w, v₁} R)
    (ev : ∀ i, M.carrier →ₗ[R] (A i).carrier) : Prop where
  mem {n x} : x ∈ M.deg n → ∀ i, ev i x ∈ (A i).deg n
  eq_zero {n x} : x ∈ M.deg n → (∀ i, ev i x = 0) → x = 0
  exists_mem {n} {y : ∀ i, (A i).carrier} : (∀ i, y i ∈ (A i).deg n) →
    ∃ x ∈ M.deg n, ∀ i, ev i x = y i
  ev_d {n x} (i) : x ∈ M.deg n → (∀ j, r j < r i → ev j x = 0) → ev i (M.d x) = (A i).d (ev i x)

variable {ev : ∀ i, M.carrier →ₗ[R] (A i).carrier} {ev' : ∀ i, N.carrier →ₗ[R] (B i).carrier}

/-- Families of elements that are zero where the rank is less than `k`. -/
def lowerKernel (ev : ∀ i, M.carrier →ₗ[R] (A i).carrier) (r : I → ℕ) (k : ℕ) :
    Submodule R M.carrier :=
  ⨅ i, ⨅ _ : r i < k, LinearMap.ker (ev i)

theorem mem_lowerKernel {k : ℕ} {x : M.carrier} :
    x ∈ lowerKernel ev r k ↔ ∀ i, r i < k → ev i x = 0 := by
  simp [lowerKernel]

theorem eq_zero_of_mem_lowerKernel {k : ℕ} {x : M.carrier} (hx : x ∈ lowerKernel ev r k) {i : I}
    (hi : r i ≤ k) (j : I) (hj : r j < r i) : ev j x = 0 := mem_lowerKernel.1 hx j (hj.trans_le hi)

theorem IsProduct.isComplete (h : M.IsProduct r A ev) : M.IsComplete (lowerKernel ev r) where
  zero := by simp [lowerKernel]
  d_mem hx' hx := mem_lowerKernel.2 fun i hi => by
    rw [h.ev_d i hx' (eq_zero_of_mem_lowerKernel hx hi.le), mem_lowerKernel.1 hx i hi, map_zero]
  eq_zero hx hk := h.eq_zero hx fun i => mem_lowerKernel.1 (hk (r i + 1)) i (Nat.lt_succ_self _)
  exists_limit {n s} hs hs' := by
    obtain ⟨t, ht, ht'⟩ := h.exists_mem (y := fun i => ev i (s (r i + 1))) fun i => h.mem (hs _) i
    refine ⟨t, ht, fun k => mem_lowerKernel.2 fun i hi => ?_⟩
    rw [map_sub, ht', sub_eq_zero]
    induction k, Nat.succ_le_of_lt hi using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [ih (Nat.lt_of_succ_le hk), ← sub_eq_zero, ← neg_sub, ← map_sub,
        mem_lowerKernel.1 (hs' k) i (Nat.lt_of_succ_le hk), neg_zero]

/-- **Triangular products.** A map of products that is diagonal, up to components of smaller rank,
is a quasi-isomorphism if its diagonal consists of quasi-isomorphisms. -/
theorem IsProduct.isHomologyIso (h : M.IsProduct r A ev) (h' : N.IsProduct r B ev')
    (hf : ∀ {n x}, x ∈ M.deg n → f x ∈ N.deg n) (hfd : f ∘ₗ M.d = N.d ∘ₗ f)
    {g : ∀ i, (A i).carrier →ₗ[R] (B i).carrier}
    (hg : ∀ i {n x}, x ∈ (A i).deg n → g i x ∈ (B i).deg n)
    (hfg : ∀ i x, (∀ j, r j < r i → ev j x = 0) → ev' i (f x) = g i (ev i x))
    (hgi : ∀ i, IsHomologyIso (A i).d (B i).d (g i)) : IsHomologyIso M.d N.d f := by
  have hF {k x} (hx : x ∈ lowerKernel ev r k) {i} (hi : r i ≤ k) :=
    eq_zero_of_mem_lowerKernel hx hi
  have hG {k x} (hx : x ∈ lowerKernel ev' r k) {i} (hi : r i ≤ k) :=
    eq_zero_of_mem_lowerKernel hx hi
  refine isHomologyIso_of_isComplete h.isComplete h'.isComplete hf
    (fun {k x} hx => mem_lowerKernel.2 fun i hi => by
      rw [hfg i x (hF hx hi.le), mem_lowerKernel.1 hx i hi, map_zero])
    hfd fun n k x hx y hy hx' hxy => ?_
  have key (i) : ∃ u ∈ (A i).deg n, ∃ v ∈ (B i).deg (n + 1), (r i < k → u = 0 ∧ v = 0) ∧
      (r i = k → ev i x + (A i).d u = 0 ∧ ev' i y = (B i).d v + g i u) := by
    by_cases hi : r i = k
    · obtain ⟨u, hu, v, hv, e, e'⟩ := exists_of_isHomologyIso (hgi i) (hg i) (h.mem hx.1 i)
        (h'.mem hy.1 i) (by rw [← h.ev_d i hx.1 (hF hx.2 hi.le), hx', map_zero]) (by
          rw [← h'.ev_d i hy.1 (hG hy.2 hi.le), ← hfg i x (hF hx.2 hi.le), ← map_add, hxy,
            map_zero])
      exact ⟨u, hu, v, hv, fun h => absurd hi h.ne, fun _ => ⟨e, e'⟩⟩
    · exact ⟨0, zero_mem _, 0, zero_mem _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h hi⟩
  choose u hu v hv h₀ h₁ using key
  obtain ⟨x', hx₁, hx₂⟩ := h.exists_mem hu
  obtain ⟨y', hy₁, hy₂⟩ := h'.exists_mem hv
  have hx₃ : x' ∈ lowerKernel ev r k := mem_lowerKernel.2 fun i hi => by
    rw [hx₂, (h₀ i hi).1]
  have hy₃ : y' ∈ lowerKernel ev' r k := mem_lowerKernel.2 fun i hi => by
    rw [hy₂, (h₀ i hi).2]
  refine ⟨x', ⟨hx₁, hx₃⟩, y', ⟨hy₁, hy₃⟩, mem_lowerKernel.2 fun i hi => ?_,
    mem_lowerKernel.2 fun i hi => ?_⟩
  · have hi' := Nat.le_of_lt_succ hi
    rw [map_add, h.ev_d i hx₁ (hF hx₃ hi'), hx₂]
    rcases hi'.eq_or_lt with hi' | hi'
    · exact (h₁ i hi').1
    · rw [mem_lowerKernel.1 hx.2 i hi', (h₀ i hi').1, map_zero, add_zero]
  · have hi' := Nat.le_of_lt_succ hi
    rw [map_sub, map_sub, h'.ev_d i hy₁ (hG hy₃ hi'), hfg i x' (hF hx₃ hi'), hx₂, hy₂]
    rcases hi'.eq_or_lt with hi' | hi'
    · rw [(h₁ i hi').2]
      abel
    · rw [mem_lowerKernel.1 hy.2 i hi', (h₀ i hi').1, (h₀ i hi').2, map_zero, map_zero,
        sub_zero, sub_zero]

end Product

section Sum

variable {I : Type u} {r : I → ℕ} {A : I → GComplex.{w, v₁} R} {B : I → GComplex.{w, v₂} R}

/-- A complex is the direct sum of the complexes `A i`, by the maps `ev i`, with a differential that
is diagonal up to components of larger rank. -/
structure IsSum (M : GComplex.{w, v} R) (r : I → ℕ) (A : I → GComplex.{w, v₁} R)
    (ev : ∀ i, M.carrier →ₗ[R] (A i).carrier) : Prop where
  eq_zero {x} : (∀ i, ev i x = 0) → x = 0
  finite x : {i | ev i x ≠ 0}.Finite
  exists_eq {y : ∀ i, (A i).carrier} : {i | y i ≠ 0}.Finite → ∃ x, ∀ i, ev i x = y i
  ev_d i x : (∀ j, r i < r j → ev j x = 0) → ev i (M.d x) = (A i).d (ev i x)

variable {ev : ∀ i, M.carrier →ₗ[R] (A i).carrier} {ev' : ∀ i, N.carrier →ₗ[R] (B i).carrier}

/-- Families of elements that are zero where the rank is at least `k`. -/
def upperKernel (ev : ∀ i, M.carrier →ₗ[R] (A i).carrier) (r : I → ℕ) (k : ℕ) :
    Submodule R M.carrier :=
  ⨅ i, ⨅ _ : k ≤ r i, LinearMap.ker (ev i)

theorem mem_upperKernel {k : ℕ} {x : M.carrier} :
    x ∈ upperKernel ev r k ↔ ∀ i, k ≤ r i → ev i x = 0 := by
  simp [upperKernel]

theorem upperKernel_mono : Monotone (upperKernel ev r) := fun _ _ h _ hx =>
  mem_upperKernel.2 fun i hi => mem_upperKernel.1 hx i (h.trans hi)

theorem IsSum.exists_mem (h : M.IsSum r A ev) (x : M.carrier) : ∃ n, x ∈ upperKernel ev r n := by
  obtain ⟨b, hb⟩ := ((h.finite x).image r).bddAbove
  exact ⟨b + 1, mem_upperKernel.2 fun i hi => by_contra fun hx =>
    absurd (hb ⟨i, hx, rfl⟩) (not_le.2 hi)⟩

theorem IsSum.upperKernel_zero (h : M.IsSum r A ev) : upperKernel ev r 0 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => h.eq_zero fun i => mem_upperKernel.1 hx i (Nat.zero_le _)

/-- **Triangular sums.** A map of direct sums that is diagonal, up to components of larger rank, is
a quasi-isomorphism if its diagonal consists of quasi-isomorphisms. -/
theorem IsSum.isHomologyIso (h : M.IsSum r A ev) (h' : N.IsSum r B ev')
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) {g : ∀ i, (A i).carrier →ₗ[R] (B i).carrier}
    (hfg : ∀ i x, (∀ j, r i < r j → ev j x = 0) → ev' i (f x) = g i (ev i x))
    (hgi : ∀ i, IsHomologyIso (A i).d (B i).d (g i)) : IsHomologyIso M.d N.d f := by
  have hF {k x} (hx : x ∈ upperKernel ev r k) {i} (hi : k ≤ r i + 1) (j) (hj : r i < r j) :
      ev j x = 0 := mem_upperKernel.1 hx j (hi.trans hj)
  have hG {k x} (hx : x ∈ upperKernel ev' r k) {i} (hi : k ≤ r i + 1) (j) (hj : r i < r j) :
      ev' j x = 0 := mem_upperKernel.1 hx j (hi.trans hj)
  refine IsHomologyIso.of_filtration (LinearMap.ext M.d_d) (LinearMap.ext N.d_d) hfd
    (upperKernel ev r) (upperKernel ev' r) h.upperKernel_zero h'.upperKernel_zero upperKernel_mono
    upperKernel_mono h.exists_mem h'.exists_mem (fun k x hx => mem_upperKernel.2 fun i hi => by
      rw [hfg i x (hF hx (hi.trans (Nat.le_succ _))), mem_upperKernel.1 hx i hi, map_zero]) ?_ ?_
  · intro n x hx hx' w hw hfx
    have key (i) : ∃ u, (¬ (r i = n ∧ ev i x ≠ 0) → u = 0) ∧ (r i = n → (A i).d u = ev i x) := by
      by_cases hi : r i = n ∧ ev i x ≠ 0
      · obtain ⟨u, hu⟩ := (hgi i).2.1 (ev i x)
          (by rw [← h.ev_d i x (hF hx (by omega)), mem_upperKernel.1 hx' i hi.1.ge])
          ⟨ev' i w, by rw [← hfg i x (hF hx (by omega)), ← h'.ev_d i w (hG hw (by omega)),
            eq_comm, ← sub_eq_zero, ← map_sub, mem_upperKernel.1 hfx i hi.1.ge]⟩
        exact ⟨u, fun h => absurd hi h, fun _ => hu⟩
      · exact ⟨0, fun _ => rfl, fun hi' => by
          rw [map_zero, eq_comm, ← not_not (a := ev i x = 0)]
          exact fun h => hi ⟨hi', h⟩⟩
    choose u hu₀ hu using key
    obtain ⟨a, ha⟩ := h.exists_eq (y := u) ((h.finite x).subset fun i hi =>
      (not_imp_comm.1 (hu₀ i) hi).2)
    have ha' : a ∈ upperKernel ev r (n + 1) := mem_upperKernel.2 fun i hi => by
      rw [ha, hu₀]
      omega
    refine ⟨a, ha', mem_upperKernel.2 fun i hi => ?_⟩
    rw [map_sub, h.ev_d i a (hF ha' (by omega)), ha]
    rcases hi.eq_or_lt with hi | hi
    · rw [hu i hi.symm, sub_self]
    · rw [mem_upperKernel.1 hx i hi, hu₀ i (by omega), map_zero, sub_zero]
  · intro n z hz hz'
    have key (i) : ∃ u v, (¬ (r i = n ∧ ev' i z ≠ 0) → u = 0 ∧ v = 0) ∧ (A i).d u = 0 ∧
        (r i = n → (B i).d v = ev' i z - g i u) := by
      by_cases hi : r i = n ∧ ev' i z ≠ 0
      · obtain ⟨u, hu, v, hv⟩ := (hgi i).2.2 (ev' i z)
          (by rw [← h'.ev_d i z (hG hz (by omega)), mem_upperKernel.1 hz' i hi.1.ge])
        exact ⟨u, v, fun h => absurd hi h, hu, fun _ => hv⟩
      · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, map_zero _, fun hi' => by
          rw [map_zero, map_zero, sub_zero, eq_comm, ← not_not (a := ev' i z = 0)]
          exact fun h => hi ⟨hi', h⟩⟩
    choose u v h₀ hu hv using key
    obtain ⟨x, hx⟩ := h.exists_eq (y := u) ((h'.finite z).subset fun i hi =>
      (not_imp_comm.1 (h₀ i) fun h => hi h.1).2)
    obtain ⟨c, hc⟩ := h'.exists_eq (y := v) ((h'.finite z).subset fun i hi =>
      (not_imp_comm.1 (h₀ i) fun h => hi h.2).2)
    have hx' : x ∈ upperKernel ev r (n + 1) := mem_upperKernel.2 fun i hi => by
      rw [hx, (h₀ i (by omega)).1]
    have hc' : c ∈ upperKernel ev' r (n + 1) := mem_upperKernel.2 fun i hi => by
      rw [hc, (h₀ i (by omega)).2]
    refine ⟨x, hx', mem_upperKernel.2 fun i hi => ?_, c, hc', mem_upperKernel.2 fun i hi => ?_⟩
    · rw [h.ev_d i x (hF hx' (by omega)), hx, hu]
    · rw [map_sub, map_sub, hfg i x (hF hx' (by omega)), h'.ev_d i c (hG hc' (by omega)), hx, hc]
      rcases hi.eq_or_lt with hi | hi
      · rw [hv i hi.symm, sub_self]
      · rw [mem_upperKernel.1 hz i hi, (h₀ i (by omega)).1, (h₀ i (by omega)).2, map_zero,
          map_zero, sub_zero, sub_zero]

end Sum

end ChainFactorization.DerivedExtension.GComplex
