import Canon.Cluster.BarInvolution
import Canon.Cluster.QuantumSeedTorus
import Canon.Lemmas.Cluster.Adjacent
import Canon.Lemmas.Cluster.Reordering

/-!
# The bar involution on the intersection of the quantum tori of a mutation class

Let `v` be the variable `T` of the ground ring `ℤ[T;T⁻¹]`. The quantum torus of every quantum seed
has its own bar involution, which fixes the monomials of that seed. This file proves Proposition 6.2
of Berenstein and Zelevinsky: on the intersection of the quantum tori of all the seeds that are
mutation equivalent to a given one, all these involutions are the same map, and it sends the
intersection to itself.

## Main results

* `Checks.TorusBar.bar_mutate_M`: the bar involution of a seed fixes the monomials of its mutation
  at `i` with non-negative exponent at `i`.
* `Checks.TorusBar.bar_eq_and_mem`: the proposition.
-/

open scoped LaurentPolynomial

open Matrix LaurentPolynomial Cluster Cluster.QuantumSeed

namespace Checks.TorusBar

variable {v : ℤ[T;T⁻¹]ˣ} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The bar involution of the quantum torus as an additive map. -/
noncomputable def barHom (S : QuantumSeed v K ex) :
    Submodule.span ℤ[T;T⁻¹] (Set.range S.M) →+ K :=
  (Finsupp.linearCombination ℤ[T;T⁻¹] S.M).toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (invert (R := ℤ)).toRingEquiv.toAddMonoidHom).comp
      (Module.Basis.span S.M_linearIndependent).repr.toLinearMap.toAddMonoidHom)

/-- On the quantum torus the bar involution is `barHom`. -/
theorem bar_eq_barHom (S : QuantumSeed v K ex) {y : K}
    (hy : y ∈ Submodule.span ℤ[T;T⁻¹] (Set.range S.M)) : S.bar y = barHom S ⟨y, hy⟩ :=
  dif_pos hy

/-- The bar involution is additive on the quantum torus. -/
theorem bar_add (S : QuantumSeed v K ex) {x y : K} (hx : x ∈ S.torus) (hy : y ∈ S.torus) :
    S.bar (x + y) = S.bar x + S.bar y := by
  rw [bar_eq_barHom S hx, bar_eq_barHom S hy, bar_eq_barHom S (Submodule.add_mem _ hx hy),
    ← map_add]
  rfl

/-- The bar involution fixes the monomials and exchanges `T` and `T⁻¹`. -/
theorem bar_smul_M (S : QuantumSeed v K ex) (r : ℤ[T;T⁻¹]) (α : ι → ℤ) :
    S.bar (r • S.M α) = invert r • S.M α := by
  have h : S.M α ∈ Submodule.span ℤ[T;T⁻¹] (Set.range S.M) := Submodule.subset_span ⟨α, rfl⟩
  have h' : (⟨r • S.M α, Submodule.smul_mem _ r h⟩ : Submodule.span ℤ[T;T⁻¹] (Set.range S.M)) =
      r • Module.Basis.span S.M_linearIndependent α :=
    Subtype.ext (by simp [Module.Basis.span_apply])
  rw [bar_eq_barHom S (Submodule.smul_mem _ r h), h']
  change Finsupp.linearCombination _ S.M (Finsupp.mapRange invert (map_zero _)
    ((Module.Basis.span S.M_linearIndependent).repr _)) = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.mapRange_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The bar involution sends `0` to `0`. -/
theorem bar_zero (S : QuantumSeed v K ex) : S.bar 0 = 0 := by
  simpa using bar_smul_M S 0 0

/-- The elements of the quantum torus are the sums of multiples of monomials. -/
theorem torus_induction (S : QuantumSeed v K ex) {p : K → Prop} (h0 : p 0)
    (hadd : ∀ x ∈ S.torus, ∀ y ∈ S.torus, p x → p y → p (x + y))
    (hM : ∀ (r : ℤ[T;T⁻¹]) α, p (r • S.M α)) {x : K} (hx : x ∈ S.torus) : p x := by
  refine Submodule.closure_induction (p := fun x _ => p x) h0
    (fun x y hx hy => hadd x hx y hy) ?_ hx
  rintro r _ ⟨α, rfl⟩
  exact hM r α

/-- The exchange of `T` and `T⁻¹` inverts the powers of `v = T`. -/
theorem invert_zpow (hv : (v : ℤ[T;T⁻¹]) = T 1) (n : ℤ) :
    invert ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (v ^ (-n) : ℤ[T;T⁻¹]ˣ) := by
  have h : Units.map (invert (R := ℤ) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) v = v⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
    change invert (v : ℤ[T;T⁻¹]) * v = 1
    rw [hv, invert_T, ← T_add, neg_add_cancel, T_zero]
  change ((Units.map (invert (R := ℤ) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (v ^ n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
  rw [map_zpow, h, inv_zpow, zpow_neg]

/-- The bar involution reverses products. -/
theorem bar_mul (hv : (v : ℤ[T;T⁻¹]) = T 1) (S : QuantumSeed v K ex) {x y : K} (hx : x ∈ S.torus)
    (hy : y ∈ S.torus) : S.bar (x * y) = S.bar y * S.bar x := by
  refine torus_induction S (p := fun x => S.bar (x * y) = S.bar y * S.bar x) (by simp [bar_zero])
    (fun x hx x' hx' h h' => ?_) (fun r α => ?_) hx
  · rw [add_mul, bar_add S (S.torus.mul_mem hx hy) (S.torus.mul_mem hx' hy), h, h',
      bar_add S hx hx', mul_add]
  have hα : r • S.M α ∈ S.torus := S.torus.smul_mem (Submodule.subset_span ⟨α, rfl⟩) r
  refine torus_induction S (p := fun y => S.bar (r • S.M α * y) = S.bar y * S.bar (r • S.M α))
    (by simp [bar_zero]) (fun y hy y' hy' h h' => ?_) (fun s β => ?_) hy
  · rw [mul_add, bar_add S (S.torus.mul_mem hα hy) (S.torus.mul_mem hα hy'), h, h',
      bar_add S hy hy', add_mul]
  rw [smul_mul_smul_comm, S.M_mul_M, Units.smul_def, smul_smul, bar_smul_M, bar_smul_M, bar_smul_M,
    smul_mul_smul_comm, S.M_mul_M, Units.smul_def, smul_smul, map_mul, map_mul, invert_zpow hv,
    S.form_skew α β, neg_neg, add_comm α β, mul_comm (invert r)]

/-- The bar involution is semilinear for the exchange of `T` and `T⁻¹`. -/
theorem bar_smul (hv : (v : ℤ[T;T⁻¹]) = T 1) (S : QuantumSeed v K ex) (r : ℤ[T;T⁻¹]) {x : K}
    (hx : x ∈ S.torus) : S.bar (r • x) = invert r • S.bar x := by
  have h1 : r • (1 : K) ∈ S.torus := S.torus.smul_mem S.torus.one_mem r
  have h := bar_mul hv S h1 hx
  rwa [smul_mul_assoc, one_mul, ← S.M_zero, bar_smul_M, S.M_zero, mul_smul_comm, mul_one] at h

/-- The bar involution of a seed fixes the monomials of its mutation at `i` with non-negative
exponent at `i`, which lie in the quantum torus of the seed. -/
theorem bar_mutate_M (hv : (v : ℤ[T;T⁻¹]) = T 1) (S : QuantumSeed v K ex) (i : ex) {α : ι → ℤ}
    (hα : 0 ≤ α i) : (S.mutate i).M α ∈ S.torus ∧ S.bar ((S.mutate i).M α) = (S.mutate i).M α := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hα
  have hM (β) : S.M β ∈ S.torus ∧ S.bar (S.M β) = S.M β :=
    ⟨Submodule.subset_span ⟨β, rfl⟩, by simpa using bar_smul_M S 1 β⟩
  induction n generalizing α with
  | zero =>
    rw [S.mutate_M_of_eq_zero i hn]
    exact hM α
  | succ n ih =>
    have he : S.exch i ∈ S.torus ∧ S.bar (S.exch i) = S.exch i := by
      refine ⟨S.torus.add_mem (hM _).1 (hM _).1, ?_⟩
      rw [exch, bar_add S (hM _).1 (hM _).1, (hM _).2, (hM _).2]
    obtain ⟨β, rfl⟩ : ∃ β : ι → ℤ, α = β + Pi.single (i : ι) 1 :=
      ⟨α - Pi.single (i : ι) 1, (sub_add_cancel _ _).symm⟩
    have hβ : β i = n := by simpa using hn
    obtain ⟨h, h'⟩ := ih (hβ ▸ Int.natCast_nonneg n) hβ
    have h1 : (S.mutate i).M (β + Pi.single (i : ι) 1) =
        v ^ (-(S.mutate i).form β (Pi.single (i : ι) 1)) • ((S.mutate i).M β * S.exch i) := by
      rw [M_add, S.mutate_M_single]
    have h2 : (S.mutate i).M (β + Pi.single (i : ι) 1) =
        v ^ (S.mutate i).form β (Pi.single (i : ι) 1) • (S.exch i * (S.mutate i).M β) := by
      rw [add_comm, M_add, S.mutate_M_single, form_skew, neg_neg]
    refine ⟨h1 ▸ S.torus.smul_mem (S.torus.mul_mem h he.1) _, ?_⟩
    refine (congrArg S.bar h1).trans (Eq.trans ?_ h2.symm)
    rw [Units.smul_def, bar_smul hv S _ (S.torus.mul_mem h he.1), bar_mul hv S h he.1, he.2, h',
      invert_zpow hv, neg_neg, Units.smul_def]

/-- On the combinations of the monomials of a mutation at `i` with non-negative exponents at `i` the
bar involutions of the mutation and of the seed agree. -/
theorem bar_eq_of_mem_Mspan_mutate (hv : (v : ℤ[T;T⁻¹]) = T 1) (S : QuantumSeed v K ex) (i : ex)
    {x : K} (hx : x ∈ (S.mutate i).Mspan {α | 0 ≤ α i}) :
    x ∈ S.torus ∧ (S.mutate i).bar x = S.bar x := by
  refine (Submodule.closure_induction (p := fun x _ => (x ∈ (S.mutate i).torus ∧ x ∈ S.torus) ∧
    (S.mutate i).bar x = S.bar x) ?_ ?_ ?_ hx).imp_left And.right
  · exact ⟨⟨zero_mem _, zero_mem _⟩, by rw [bar_zero, bar_zero]⟩
  · rintro x y - - ⟨⟨hx, hx'⟩, h⟩ ⟨⟨hy, hy'⟩, h'⟩
    exact ⟨⟨add_mem hx hy, add_mem hx' hy'⟩, by rw [bar_add _ hx hy, bar_add _ hx' hy', h, h']⟩
  · rintro r _ ⟨α, hα, rfl⟩
    obtain ⟨h, h'⟩ := bar_mutate_M hv S i hα
    have hα' : (S.mutate i).M α ∈ (S.mutate i).torus := Submodule.subset_span ⟨α, rfl⟩
    exact ⟨⟨(S.mutate i).torus.smul_mem hα' r, S.torus.smul_mem h r⟩,
      by rw [bar_smul_M, bar_smul hv S r h, h']⟩

/-- The bar involutions of a seed and of its mutation agree on the intersection of their tori. -/
theorem bar_mutate (hv : (v : ℤ[T;T⁻¹]) = T 1) (S : QuantumSeed v K ex) (i : ex) {x : K}
    (hx : x ∈ S.torus) (hx' : x ∈ (S.mutate i).torus) : (S.mutate i).bar x = S.bar x := by
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Submodule.mem_sup.1 (S.mem_sup_of_mem_torus_of_mem_torus_mutate i hx hx')
  have hy' := bar_eq_of_mem_Mspan_mutate hv (S.mutate i) i ((S.mutate_mutate i).symm ▸ hy)
  have hz' := bar_eq_of_mem_Mspan_mutate hv S i
    ((S.mutate i).Mspan_mono (fun α (h : 1 ≤ α i) => zero_le_one.trans h) hz)
  rw [S.mutate_mutate] at hy'
  rw [bar_add _ hy'.1 ((S.mutate i).Mspan_le_torus _ hz), bar_add _ (S.Mspan_le_torus _ hy) hz'.1,
    hz'.2, hy'.2]

/-- The bar involution does not change when the indices of a seed are reordered. -/
theorem bar_of_isReordering {σ : Equiv.Perm ι} {S S' : QuantumSeed v K ex}
    (h : IsReordering σ S S') {x : K} (hx : x ∈ S'.torus) : S'.bar x = S.bar x := by
  refine torus_induction S' (p := fun x => S'.bar x = S.bar x) ?_ ?_ ?_ hx
  · rw [bar_zero, bar_zero]
  · intro x hx y hy hx' hy'
    rw [bar_add S' hx hy, bar_add S (h.torus_eq ▸ hx) (h.torus_eq ▸ hy), hx', hy']
  · intro r α
    rw [bar_smul_M, h.2.2.2, bar_smul_M]

/-- **The bar involution belongs to the mutation class.** On the intersection of the quantum tori of
all the seeds that are mutation equivalent to `S`, the bar involutions of these seeds agree, and
they send the intersection to itself. -/
theorem bar_eq_and_mem (hv : (v : ℤ[T;T⁻¹]) = T 1) {S S' : QuantumSeed v K ex}
    (h : S.MutationEquiv S') {x : K}
    (hx : ∀ S'' : QuantumSeed v K ex, S.MutationEquiv S'' → x ∈ S''.quantumTorus) :
    S'.bar x = S.bar x ∧ S.bar x ∈ S'.quantumTorus := by
  have htorus (S : QuantumSeed v K ex) : S.quantumTorus = S.torus :=
    le_antisymm (Algebra.adjoin_le Submodule.subset_span)
      (fun _ hy => Algebra.span_le_adjoin ℤ[T;T⁻¹] _ hy)
  have key : S'.bar x = S.bar x := by
    induction h with
    | rel S S' h =>
      have hS := htorus S ▸ hx S (.refl S)
      have hS' := htorus S' ▸ hx S' (.rel _ _ h)
      obtain ⟨i, h⟩ | ⟨σ, h⟩ := h
      · obtain rfl := h.eq_mutate
        exact bar_mutate hv S i hS hS'
      · exact bar_of_isReordering h hS'
    | refl S => rfl
    | symm S S' h ih =>
      exact (ih fun S'' h'' => hx S'' ((Relation.EqvGen.symm _ _ h).trans _ _ _ h'')).symm
    | trans S S' S'' h h' ih ih' =>
      exact (ih' fun T hT => hx T (h.trans _ _ _ hT)).trans (ih hx)
  refine ⟨key, htorus S' ▸ key ▸ ?_⟩
  refine torus_induction S' (p := fun x => S'.bar x ∈ S'.torus) ?_ ?_ ?_ (htorus S' ▸ hx S' h)
  · exact (bar_zero S').symm ▸ zero_mem _
  · intro y hy z hz hy' hz'
    exact bar_add S' hy hz ▸ add_mem hy' hz'
  · intro r α
    exact bar_smul_M S' r α ▸ S'.torus.smul_mem (Submodule.subset_span ⟨α, rfl⟩) _

end Checks.TorusBar
