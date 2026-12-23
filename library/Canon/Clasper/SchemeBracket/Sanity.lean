/-
Tests of the definition of the bracket of a scheme of claspers for a link.
-/
import Canon.Clasper.SchemeBracket
import Canon.Clasper.GraphScheme
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.CMove.Sanity

/-!
# Tests for schemes and their brackets

* The empty scheme: its bracket is the class of the link.
* A scheme with one member `G`: its brackets are the differences of the class of a result of
  surgery on `G` from `γ`, in the sense of `Clasper.Link.IsSurgery`, and of the class of `γ`.
* A scheme with two members: its bracket is the class of the result of surgery on both members,
  minus the classes of the results of surgery on each of them, plus the class of the link.
* The members of a scheme with a bracket are pairwise disjoint and tame, and every one of them
  has a result of surgery; if they are connected, they form a graph scheme.
* The sum of the coefficients of a bracket is `1` for the empty scheme and `0` otherwise.
* The bracket does not depend on the order of the members.
* Surgery that changes nothing: the scheme formed by the graph clasper without constituents has
  the bracket `0` only; a scheme one of whose members has no constituents has no bracket but
  `0`, the subfamilies cancelling in pairs; outside dimension three every bracket of a nonempty
  scheme is `0`.
* Uniqueness: in a complete normed space the brackets of a scheme with one member that are
  obtained through one system of solid tori of the member are equal.
* The two loops through the disk-leaves of the standard edge: the bracket of the scheme formed
  by the standard edge is the class of the clasped link minus the class of the two loops, and
  the clasped link is not equivalent to the two loops; so the bracket is not zero.  The standard
  edge taken twice is not a scheme.  The standard edge and the graph clasper without
  constituents form a scheme of size two, with bracket `0`.
* A trivial disk-leaf: for the knot through the first disk-leaf of the standard edge the
  bracket of the scheme formed by the standard edge is `0`.
-/

namespace Clasper

namespace Link

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-! ### The empty scheme and schemes with one member -/

/-- **The bracket of the empty scheme is the class of the link.** -/
theorem isSchemeBracket_zero_iff (o : Manifold.Orientation I M) (γ : Link I M P c)
    (x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) :
    γ.IsSchemeBracket (fun i : Fin 0 => (i.elim0 : GraphClasper o γ.carrier)) x ↔
      x = FreeAbelianGroup.of (Quot.mk _ γ) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  constructor
  · rintro ⟨N, f, F, R, -, -, -, hF, hR, rfl⟩
    have hmap : ∀ p, F ∅ p = p := fun p => hF ∅ p fun i => i.elim0
    have h0 : R ∅ = γ := Link.ext (fun j t => by rw [(hR ∅).1, hmap])
      (fun j t => by rw [(hR ∅).2, hmap])
    rw [huniv, Finset.sum_singleton, h0]
    simp
  · rintro rfl
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun _ => id, fun _ => γ, fun i => i.elim0,
      fun i => i.elim0, fun s i => i.elim0, fun s p _ => rfl,
      fun s => ⟨fun j t => rfl, fun j t => rfl⟩, ?_⟩
    rw [huniv, Finset.sum_singleton]
    simp

/-- **The bracket of a scheme with one member.**  The brackets of the scheme formed by one graph
clasper `G` for `γ` are the differences of the class of a result of surgery on `G` from `γ` and
of the class of `γ`. -/
theorem isSchemeBracket_one_iff (γ : Link I M P c) (S : Fin 1 → GraphClasper o γ.carrier)
    (x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) :
    γ.IsSchemeBracket S x ↔ ∃ γ' : Link I M P c, γ.IsSurgery (S 0) γ' ∧
      x = FreeAbelianGroup.of (Quot.mk _ γ') - FreeAbelianGroup.of (Quot.mk _ γ) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  constructor
  · rintro ⟨N, f, F, R, hN, hS, hF1, hF2, hR, rfl⟩
    have hmap0 : ∀ p, F ∅ p = p := fun p =>
      hF2 ∅ p fun i hi => absurd hi (Finset.notMem_empty i)
    have h0 : R ∅ = γ := Link.ext (fun j t => by rw [(hR ∅).1, hmap0])
      (fun j t => by rw [(hR ∅).2, hmap0])
    have hmap : ∀ p, F {0} p = f 0 p := by
      intro p
      by_cases hp : p ∈ N 0
      · exact hF1 {0} 0 (Finset.mem_singleton_self 0) p hp
      · rw [hF2 {0} p fun i hi => by rwa [Finset.mem_singleton.1 hi], (hS 0).2.2 p hp]
    refine ⟨R {0}, ⟨f 0, (hS 0).2.1, fun j t => by rw [(hR {0}).1, hmap],
      fun j t => by rw [(hR {0}).2, hmap]⟩, ?_⟩
    rw [huniv, Finset.sum_pair hne, h0]
    simp
    abel
  · rintro ⟨γ', ⟨f, hf, harc, hcirc⟩, rfl⟩
    refine ⟨fun _ => Set.univ, fun _ => f, fun s => if 0 ∈ s then f else id,
      fun s => if 0 ∈ s then γ' else γ, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i => ⟨Set.subset_univ _, by rwa [Subsingleton.elim i 0], fun p hp =>
        absurd (Set.mem_univ p) hp⟩, fun s i hi p _ => ?_, fun s p hp => ?_, fun s => ?_, ?_⟩
    · rw [Subsingleton.elim i 0] at hi
      simp only [if_pos hi]
    · have hs : (0 : Fin 1) ∉ s := fun h0 => hp 0 h0 (Set.mem_univ p)
      simp only [if_neg hs]
      rfl
    · by_cases h : (0 : Fin 1) ∈ s
      · simp only [if_pos h]
        exact ⟨harc, hcirc⟩
      · simp only [if_neg h]
        exact ⟨fun j t => rfl, fun j t => rfl⟩
    · rw [huniv, Finset.sum_pair hne]
      simp
      abel

/-! ### Schemes with two members -/

/-- **The bracket of a scheme with two members** is an alternating sum of four classes: the
class of the result of surgery on both members, minus the classes of the results of surgery on
each of the two members, plus the class of the link. -/
theorem IsSchemeBracket.exists_eq_of_two {γ : Link I M P c}
    {S : Fin 2 → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) :
    ∃ γ₁ γ₂ γ₁₂ : Link I M P c, γ.IsSurgery (S 0) γ₁ ∧ γ.IsSurgery (S 1) γ₂ ∧
      x = FreeAbelianGroup.of (Quot.mk _ γ₁₂) - FreeAbelianGroup.of (Quot.mk _ γ₁) -
        FreeAbelianGroup.of (Quot.mk _ γ₂) + FreeAbelianGroup.of (Quot.mk _ γ) := by
  obtain ⟨N, f, F, R, hN, hS, hF1, hF2, hR, rfl⟩ := h
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hmap0 : ∀ p, F ∅ p = p := fun p =>
    hF2 ∅ p fun i hi => absurd hi (Finset.notMem_empty i)
  have h0 : R ∅ = γ := Link.ext (fun j t => by rw [(hR ∅).1, hmap0])
    (fun j t => by rw [(hR ∅).2, hmap0])
  have hmap : ∀ i p, F {i} p = f i p := by
    intro i p
    by_cases hp : p ∈ N i
    · exact hF1 {i} i (Finset.mem_singleton_self i) p hp
    · rw [hF2 {i} p fun k hk => by rwa [Finset.mem_singleton.1 hk], (hS i).2.2 p hp]
  refine ⟨R {0}, R {1}, R {0, 1},
    ⟨f 0, (hS 0).2.1, fun j t => by rw [(hR {0}).1, hmap], fun j t => by rw [(hR {0}).2, hmap]⟩,
    ⟨f 1, (hS 1).2.1, fun j t => by rw [(hR {1}).1, hmap], fun j t => by rw [(hR {1}).2, hmap]⟩,
    ?_⟩
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), h0]
  simp
  abel

/-! ### The members of a scheme with a bracket -/

/-- **The members of a scheme are pairwise disjoint**: a family of graph claspers that has a
bracket consists of pairwise disjoint surfaces. -/
theorem IsSchemeBracket.pairwise_disjoint {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier := by
  obtain ⟨N, f, F, R, hN, hS, -⟩ := h
  exact fun i j hij => (hN hij).mono (hS i).1 (hS j).1

/-- A family of connected graph claspers that has a bracket is a graph scheme in the sense of
`Clasper.IsGraphScheme`: the two notions of a scheme agree. -/
theorem IsSchemeBracket.isGraphScheme {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) (hS : ∀ i, IsConnected (S i).carrier) :
    IsGraphScheme false false false S :=
  ⟨h.pairwise_disjoint, fun i => ⟨hS i, by simp, by simp, by simp⟩⟩

/-- **The members of a scheme with a bracket are tame**: some map realises surgery on each of
them. -/
theorem IsSchemeBracket.exists_isSurgeryMap {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) (i : Fin l) : ∃ f : M → M, (S i).IsSurgeryMap f := by
  obtain ⟨N, f, F, R, -, hS, -⟩ := h
  exact ⟨f i, (hS i).2.1⟩

/-- Each member of a scheme with a bracket has a result of surgery from the link, in the sense
of `Clasper.Link.IsSurgery`: the link of the subfamily with this one member. -/
theorem IsSchemeBracket.exists_isSurgery {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) (i : Fin l) : ∃ γ' : Link I M P c, γ.IsSurgery (S i) γ' := by
  obtain ⟨N, f, F, R, hN, hS, hF1, hF2, hR, -⟩ := h
  have hmap : ∀ p, F {i} p = f i p := by
    intro p
    by_cases hp : p ∈ N i
    · exact hF1 {i} i (Finset.mem_singleton_self i) p hp
    · rw [hF2 {i} p fun k hk => by rwa [Finset.mem_singleton.1 hk], (hS i).2.2 p hp]
  exact ⟨R {i}, f i, (hS i).2.1, fun j t => by rw [(hR {i}).1, hmap],
    fun j t => by rw [(hR {i}).2, hmap]⟩

/-! ### The sum of the coefficients -/

/-- The signs of a bracket add up to `1` for the empty scheme and to `0` otherwise. -/
theorem sum_neg_one_pow_sub_card (l : ℕ) :
    ∑ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) = if l = 0 then 1 else 0 := by
  have key : ∀ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) = (-1) ^ l * (-1) ^ s.card := by
    intro s
    have hs : s.card ≤ l := by simpa using s.card_le_univ
    have h1 : (-1 : ℤ) ^ l = (-1) ^ (l - s.card) * (-1) ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  simp_rw [key, ← Finset.mul_sum]
  rw [← Finset.powerset_univ, Finset.sum_powerset_neg_one_pow_card]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have hne : (Finset.univ : Finset (Fin l)) ≠ ∅ :=
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hl⟩⟩).ne_empty
    rw [if_neg hne, if_neg hl.ne', mul_zero]

/-- **The coefficients of a bracket add up to `0`**, except for the empty scheme, where the
bracket is one class: the homomorphism that sends every class of links to `1` takes the value
`1` on the bracket of the empty scheme and `0` on every other bracket. -/
theorem IsSchemeBracket.lift_one {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) :
    FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = if l = 0 then 1 else 0 := by
  obtain ⟨N, f, F, R, -, -, -, -, -, rfl⟩ := h
  rw [map_sum, ← sum_neg_one_pow_sub_card l]
  exact Finset.sum_congr rfl fun s _ => by simp

/-! ### The order of the members -/

/-- A bracket of a scheme is a bracket of the scheme with its members in another order. -/
theorem IsSchemeBracket.comp_perm {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) (σ : Equiv.Perm (Fin l)) : γ.IsSchemeBracket (S ∘ σ) x := by
  obtain ⟨N, f, F, R, hN, hS, hF1, hF2, hR, rfl⟩ := h
  refine ⟨N ∘ σ, f ∘ σ, fun s => F (s.map σ.toEmbedding), fun s => R (s.map σ.toEmbedding),
    fun i j hij => hN (σ.injective.ne hij), fun i => hS (σ i),
    fun s i hi p hp => hF1 _ (σ i) (Finset.mem_map_of_mem σ.toEmbedding hi) p hp,
    fun s p hp => hF2 _ p fun j hj => ?_, fun s => hR _, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact hp i hi
  · exact (Fintype.sum_equiv σ.finsetCongr _ _ fun s => by
      rw [Equiv.finsetCongr_apply, Finset.card_map]).symm

/-- **The bracket does not depend on the order of the members**: the brackets of a scheme and of
the scheme with its members permuted are the same. -/
theorem isSchemeBracket_comp_perm_iff {l : ℕ} (γ : Link I M P c)
    (S : Fin l → GraphClasper o γ.carrier) (σ : Equiv.Perm (Fin l))
    (x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) :
    γ.IsSchemeBracket (S ∘ σ) x ↔ γ.IsSchemeBracket S x := by
  refine ⟨fun h => ?_, fun h => h.comp_perm σ⟩
  have h' := h.comp_perm σ.symm
  have hS : (S ∘ σ) ∘ σ.symm = S := by
    funext i
    simp
  rwa [hS] at h'

/-! ### Surgery that changes nothing -/

/-- The scheme formed by the graph clasper without constituents has the bracket `0`, and no
other: surgery on it gives back the link, and the difference of its class with itself is `0`. -/
theorem isSchemeBracket_empty_iff (o : Manifold.Orientation I M) (γ : Link I M P c)
    (x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) :
    γ.IsSchemeBracket (fun _ : Fin 1 => GraphClasper.empty o γ.carrier) x ↔ x = 0 := by
  rw [isSchemeBracket_one_iff]
  constructor
  · rintro ⟨γ', h, rfl⟩
    rw [(isSurgery_empty_iff o γ γ').1 h, sub_self]
  · rintro rfl
    exact ⟨γ, (isSurgery_empty_iff o γ γ).2 rfl, (sub_self _).symm⟩

/-- **A member on which surgery changes nothing makes the bracket vanish.**  If one member of a
scheme is the graph clasper without constituents, the `2 ^ l` subfamilies come in pairs, a
subfamily without this member and the same subfamily with it; the two results of surgery are
the same link and the two signs are opposite, so the bracket is `0`. -/
theorem IsSchemeBracket.eq_zero_of_empty {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) {i : Fin l}
    (hi : S i = GraphClasper.empty o γ.carrier) : x = 0 := by
  classical
  obtain ⟨N, f, F, R, hN, hS, hF1, hF2, hR, rfl⟩ := h
  have hfi : f i = id := by
    have h1 := (hS i).2.1
    rw [hi] at h1
    exact funext fun p =>
      h1.apply_of_isEmpty (inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))) p
  have hmap : ∀ s : Finset (Fin l), i ∉ s → ∀ p, F (insert i s) p = F s p := by
    intro s his p
    by_cases hp : p ∈ N i
    · rw [hF1 _ i (Finset.mem_insert_self i s) p hp, hfi,
        hF2 s p fun j hj hpj =>
          Set.disjoint_left.1 (hN (fun hji : j = i => his (hji ▸ hj))) hpj hp]
      rfl
    · by_cases hq : ∃ j ∈ s, p ∈ N j
      · obtain ⟨j, hj, hpj⟩ := hq
        rw [hF1 _ j (Finset.mem_insert_of_mem hj) p hpj, hF1 s j hj p hpj]
      · rw [hF2 s p fun j hj hpj => hq ⟨j, hj, hpj⟩,
          hF2 _ p fun j hj hpj => by
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact hp hpj
            · exact hq ⟨j, hj, hpj⟩]
  have hR' : ∀ s : Finset (Fin l), i ∉ s → R (insert i s) = R s := fun s his =>
    Link.ext (fun j t => by rw [(hR _).1, (hR s).1, hmap s his])
      (fun j t => by rw [(hR _).2, (hR s).2, hmap s his])
  have hcard : ∀ s : Finset (Fin l), i ∉ s → s.card + 1 ≤ l := fun s his => by
    have h1 := (insert i s).card_le_univ
    rwa [Finset.card_insert_of_notMem his, Fintype.card_fin] at h1
  have hterm : ∀ s : Finset (Fin l), i ∉ s →
      (-1 : ℤ) ^ (l - s.card) • FreeAbelianGroup.of (Quot.mk Equivalent (R s)) +
        (-1 : ℤ) ^ (l - (insert i s).card) •
          FreeAbelianGroup.of (Quot.mk Equivalent (R (insert i s))) = 0 := by
    intro s his
    have h1 : l - s.card = (l - (insert i s).card) + 1 := by
      rw [Finset.card_insert_of_notMem his]
      have := hcard s his
      omega
    rw [hR' s his, h1, pow_succ, ← add_smul]
    simp
  refine Finset.sum_involution (fun s _ => if i ∈ s then s.erase i else insert i s)
    (fun s _ => ?_) (fun s _ _ => ?_) (fun s _ => Finset.mem_univ _) (fun s _ => ?_)
  · by_cases his : i ∈ s
    · simp only [if_pos his]
      have h2 := hterm (s.erase i) (Finset.notMem_erase i s)
      rw [Finset.insert_erase his] at h2
      rw [add_comm]
      exact h2
    · simp only [if_neg his]
      exact hterm s his
  · by_cases his : i ∈ s
    · simp only [if_pos his]
      exact fun h => Finset.notMem_erase i s (by rw [h]; exact his)
    · simp only [if_neg his]
      exact fun h => his (by rw [← h]; exact Finset.mem_insert_self i s)
  · by_cases his : i ∈ s
    · simp only [if_pos his, Finset.notMem_erase, if_false, Finset.insert_erase his]
    · simp only [if_neg his, Finset.mem_insert_self, if_true, Finset.erase_insert his]

/-- Outside dimension three a graph clasper has no constituents and surgery changes nothing: the
bracket of a scheme is the class of the link for the empty scheme and `0` otherwise. -/
theorem IsSchemeBracket.eq_of_finrank_ne {l : ℕ} {γ : Link I M P c}
    {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket S x) (hdim : Module.finrank ℝ E ≠ 3) :
    x = if l = 0 then FreeAbelianGroup.of (Quot.mk _ γ) else 0 := by
  obtain ⟨N, f, F, R, hN, hS, hF1, hF2, hR, rfl⟩ := h
  have hf : ∀ i p, f i p = p := by
    intro i p
    obtain ⟨N', κ, ν, ⟨ends, twist, χ, -, hN', -⟩, ⟨K, -, hKN, hout⟩, -⟩ := (hS i).2.1
    have hE : (S i).numEdges = 0 := by
      by_contra hne
      exact hdim ((S i).finrank_eq_three (Nat.pos_of_ne_zero hne))
    have h2 := (S i).two_mul_numEdges
    have hempty :
        IsEmpty (Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes) := by
      have h1 : (S i).numLeaves = 0 := by omega
      have h3 : (S i).numDiskLeaves = 0 := by omega
      have h4 : (S i).numNodes = 0 := by omega
      rw [h1, h3, h4]
      infer_instance
    refine hout p fun hpK => ?_
    have hpN := hKN hpK
    rw [hN'] at hpN
    obtain ⟨c, -⟩ := Set.mem_iUnion.1 hpN
    exact hempty.elim c
  have hmap : ∀ s p, F s p = p := by
    intro s p
    by_cases hp : ∃ i ∈ s, p ∈ N i
    · obtain ⟨i, hi, hpi⟩ := hp
      rw [hF1 s i hi p hpi, hf]
    · exact hF2 s p fun i hi hpi => hp ⟨i, hi, hpi⟩
  have hRs : ∀ s, R s = γ := fun s =>
    Link.ext (fun j t => by rw [(hR s).1, hmap]) (fun j t => by rw [(hR s).2, hmap])
  simp_rw [hRs, ← Finset.sum_smul, sum_neg_one_pow_sub_card]
  split_ifs <;> simp

end General

/-! ### Uniqueness through one system of solid tori -/

section UniqueModel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a c : ℕ} {P : Fin a × Bool → V} {o : Manifold.Orientation 𝓘(ℝ, V) V}

/-- **In a complete normed space the bracket of a scheme with one member is unique through one
system of solid tori.**  Let `f` and `f'` realise the surgery along one system `κ` of solid tori
of a graph clasper `G` for the link `γ`, both being the identity outside compact subsets of the
neighbourhood `N` of the clasper.  Then the class of `f ∘ γ` minus the class of `γ` and the
class of `f' ∘ γ` minus the class of `γ` are brackets of the scheme formed by `G`, and they are
equal. -/
theorem isSchemeBracket_eq_of_isTubeExchange {γ γ₁ γ₂ : Link 𝓘(ℝ, V) V P c}
    {G : GraphClasper o γ.carrier} {N : Set V}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → V} {f f' : V → V} (hκ : G.IsSurgeryTube N κ)
    (hf : IsTubeExchange o κ ν f) (hf' : IsTubeExchange o κ ν' f') {K K' : Set V}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p)
    (h₁a : ∀ i t, γ₁.arc i t = f (γ.arc i t)) (h₁ : ∀ j s, γ₁.toFun j s = f (γ.toFun j s))
    (h₂a : ∀ i t, γ₂.arc i t = f' (γ.arc i t)) (h₂ : ∀ j s, γ₂.toFun j s = f' (γ.toFun j s)) :
    γ.IsSchemeBracket (fun _ : Fin 1 => G)
        (FreeAbelianGroup.of (Quot.mk _ γ₁) - FreeAbelianGroup.of (Quot.mk _ γ)) ∧
      γ.IsSchemeBracket (fun _ : Fin 1 => G)
        (FreeAbelianGroup.of (Quot.mk _ γ₂) - FreeAbelianGroup.of (Quot.mk _ γ)) ∧
      FreeAbelianGroup.of (Quot.mk Equivalent γ₁) - FreeAbelianGroup.of (Quot.mk _ γ) =
        FreeAbelianGroup.of (Quot.mk _ γ₂) - FreeAbelianGroup.of (Quot.mk _ γ) := by
  obtain ⟨hs₁, hs₂, he⟩ := isSurgery_and_equivalent_of_isTubeExchange hκ hf hf' hK hKN hfK
    hK' hKN' hfK' h₁a h₁ h₂a h₂
  exact ⟨(isSchemeBracket_one_iff _ _ _).2 ⟨γ₁, hs₁, rfl⟩,
    (isSchemeBracket_one_iff _ _ _).2 ⟨γ₂, hs₂, rfl⟩, by rw [Quot.sound he]⟩

end UniqueModel

/-! ### The two loops through the standard edge -/

section Model

/-- **A scheme of size one and its bracket.**  The standard edge is a scheme of size one for
the link `γ` of two loops through its disk-leaves, and it has as a bracket the class of `γ'`
minus the class of `γ`, where `γ'`, the result of the surgery, is not equivalent to `γ`: the two
loops have become clasped.  In particular this bracket is not zero. -/
theorem exists_isSchemeBracket_loopTree :
    ∃ x γ', loopLink.IsSchemeBracket (fun _ : Fin 1 => loopTree) x ∧
      ¬ γ'.Equivalent loopLink ∧
      x = FreeAbelianGroup.of (Quot.mk _ γ') - FreeAbelianGroup.of (Quot.mk _ loopLink) ∧
      x ≠ 0 := by
  obtain ⟨γ', h, -, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  refine ⟨_, γ', (isSchemeBracket_one_iff _ _ _).2 ⟨γ', h, rfl⟩, hne, rfl, fun h0 => hne ?_⟩
  exact equivalent_equivalence.eqvGen_iff.1
    (Quot.eq.1 (FreeAbelianGroup.of_injective (sub_eq_zero.1 h0)))

/-- **Not a scheme**: the standard edge taken twice is not a family of disjoint claspers, and
has no bracket. -/
theorem not_isSchemeBracket_loopTree_twice :
    ∀ x, ¬ loopLink.IsSchemeBracket (fun _ : Fin 2 => loopTree) x := by
  intro x h
  have hd := h.pairwise_disjoint (i := 0) (j := 1) (by decide)
  obtain ⟨p, hp⟩ := loopTree_spec.1.1.nonempty
  exact Set.disjoint_left.1 hd hp hp

/-- **A scheme of size two.**  The standard edge and the graph clasper without constituents form
a scheme of size two for the link `γ` of two loops.  With `γ'` the clasped link, the four
subfamilies give the links `γ`, `γ'`, `γ`, `γ'` with the signs `+`, `-`, `-`, `+`: the scheme
has a bracket, and every bracket of it is `0`. -/
theorem isSchemeBracket_loopTree_empty :
    (∃ x, loopLink.IsSchemeBracket ![loopTree, GraphClasper.empty stdOr loopLink.carrier] x) ∧
    ∀ x, loopLink.IsSchemeBracket ![loopTree, GraphClasper.empty stdOr loopLink.carrier] x →
      x = 0 := by
  refine ⟨?_, fun x h => h.eq_zero_of_empty (i := 1) rfl⟩
  have hid : (GraphClasper.empty stdOr loopLink.carrier).IsSurgeryMap id := by
    obtain ⟨g, hg, -⟩ := (isSurgery_empty_iff stdOr loopLink loopLink).2 rfl
    have hgid : g = id := funext fun p =>
      hg.apply_of_isEmpty (inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))) p
    rwa [hgid] at hg
  obtain ⟨γ', ⟨f, hf, harc, hcirc⟩, -⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  refine ⟨_, ![Set.univ, ∅], ![f, id], fun s => if 0 ∈ s then f else id,
    fun s => if 0 ∈ s then γ' else loopLink, fun i j hij => ?_, fun i => ?_,
    fun s i hi p hp => ?_, fun s p hp => ?_, fun s => ?_, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i
    · exact ⟨Set.subset_univ _, hf, fun p hp => absurd (Set.mem_univ p) hp⟩
    · exact ⟨by simp, hid, fun p _ => rfl⟩
  · fin_cases i
    · have h0 : (0 : Fin 2) ∈ s := hi
      simp only [if_pos h0]
      rfl
    · exact absurd hp (Set.notMem_empty p)
  · have hs : (0 : Fin 2) ∉ s := fun h0 => hp 0 h0 (Set.mem_univ p)
    simp only [if_neg hs]
    rfl
  · by_cases hs : (0 : Fin 2) ∈ s
    · simp only [if_pos hs]
      exact ⟨harc, hcirc⟩
    · simp only [if_neg hs]
      exact ⟨fun j t => rfl, fun j t => rfl⟩

/-- **A trivial disk-leaf.**  For the knot through the first disk-leaf of the standard edge,
whose second disk-leaf no strand crosses, surgery on the standard edge gives back the knot, and
`0` is a bracket of the scheme formed by the standard edge. -/
theorem isSchemeBracket_oneLoopTree_zero :
    oneLoopLink.IsSchemeBracket (fun _ : Fin 1 => oneLoopTree) 0 :=
  (isSchemeBracket_one_iff _ _ _).2
    ⟨oneLoopLink, isSurgery_oneLoopTree_self.2.1, (sub_self _).symm⟩

end Model

end Link

end Clasper
