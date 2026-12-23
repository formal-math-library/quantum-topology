import Canon.AlgebraicGeometry.DModule.HolomorphicOperators.GoodFiltration

/-!
# Regular filtrations of a cyclic module

Let `N` be a module with one generator `e` over a ring of differential operators. All good
filtrations of `N` are comparable to the one given by the orders of the operators. If `θ` is an
operator of order one and `θ²` moves `e` to an element of order one, then some power of the symbol
of `θ` annihilates the graded module of every good filtration. So if `N` has a regular filtration
then its pieces are stable under `θ`, and the orders of the elements `θ ^ k e` are bounded.

## Main results

* `ComplementaryLemmas.Holomorphic.not_hasRegularFiltration`
-/

universe u v

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.Holomorphic

section Transport

variable {D : Type u} [Ring D] {F : ℕ → Set D} {N N' : ModuleCat.{v} D}

/-- A linear equivalence as a map of elements placed in degrees. -/
def degreewise (e : N ≃ₗ[D] N') : N × ℕ ↪ N' × ℕ :=
  (e.toEquiv.prodCongr (Equiv.refl ℕ)).toEmbedding

theorem generatedPiece_map (e : N ≃ₗ[D] N') (s : Finset (N × ℕ)) (j : ℕ) :
    generatedPiece F (s.map (degreewise e)) j =
      (generatedPiece F s j).map (e : N →+ N') := by
  rw [generatedPiece, generatedPiece, AddMonoidHom.map_closure]
  congr 1
  ext m'
  constructor
  · rintro ⟨m, l, hm, hl, P, hP, rfl⟩
    obtain ⟨⟨n, l'⟩, hn, h⟩ := Finset.mem_map.1 hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨P • n, ⟨n, l', hn, hl, P, hP, rfl⟩, map_smul e P n⟩
  · rintro ⟨_, ⟨n, l, hn, hl, P, hP, rfl⟩, rfl⟩
    exact ⟨e n, l, Finset.mem_map.2 ⟨(n, l), hn, rfl⟩, hl, P, hP, map_smul e P n⟩

theorem pieceBefore_map (e : N ≃ₗ[D] N') (s : Finset (N × ℕ)) (j : ℕ) :
    pieceBefore F (s.map (degreewise e)) j = (pieceBefore F s j).map (e : N →+ N') := by
  rcases j with - | j
  · exact (AddSubgroup.map_bot _).symm
  · exact generatedPiece_map e s j

theorem symbolKills_map (e : N ≃ₗ[D] N') (s : Finset (N × ℕ)) (i : ℕ) (P : D) :
    SymbolKills F (s.map (degreewise e)) i P ↔ SymbolKills F s i P := by
  refine forall_congr' fun j => ?_
  rw [generatedPiece_map, pieceBefore_map]
  constructor
  · intro h m hm
    obtain ⟨n, hn, h'⟩ := h (e m) ⟨m, hm, rfl⟩
    rwa [← e.injective (h'.trans (map_smul e P m).symm)]
  · rintro h _ ⟨m, hm, rfl⟩
    exact ⟨P • m, h m hm, map_smul e P m⟩

/-- Regular filtrations are transported along isomorphisms. -/
theorem HasRegularFiltration.of_linearEquiv (e : N ≃ₗ[D] N') (h : HasRegularFiltration F N) :
    HasRegularFiltration F N' := by
  obtain ⟨s, hs, hr⟩ := h
  refine ⟨s.map (degreewise e), fun m => ?_, fun i P hP => ?_⟩
  · obtain ⟨j, hj⟩ := hs (e.symm m)
    exact ⟨j, by rw [generatedPiece_map]; exact ⟨_, hj, e.apply_symm_apply m⟩⟩
  · simp only [symbolKills_map]
    exact hr i P hP

theorem hasRegularFiltration_of_subsingleton [Subsingleton N] : HasRegularFiltration F N :=
  ⟨∅, fun m => ⟨0, Subsingleton.elim 0 m ▸ zero_mem _⟩, fun _ P _ _ _ m _ => by
    rw [Subsingleton.elim (P • m) 0]
    exact zero_mem _⟩

end Transport

variable {D : Type u} [Ring D] (F : ℕ → AddSubgroup D) {N : ModuleCat.{v} D} (e : N)

/-- The elements `P e` with `P` of order at most `j`. -/
def cyclicPiece (j : ℕ) : AddSubgroup N :=
  (F j).map (AddMonoidHom.flip (smulAddHom D N) e)

variable {F e}

theorem mem_cyclicPiece {j : ℕ} {m : N} : m ∈ cyclicPiece F e j ↔ ∃ P ∈ F j, P • e = m :=
  Iff.rfl

variable (hmono : Monotone F) (hmul : ∀ {i j P Q}, P ∈ F i → Q ∈ F j → P * Q ∈ F (i + j))

include hmono in
theorem cyclicPiece_mono : Monotone (cyclicPiece F e) := fun _ _ h =>
  AddSubgroup.map_mono (hmono h)

include hmul in
theorem smul_mem_cyclicPiece {i j : ℕ} {P : D} (hP : P ∈ F i) {m : N}
    (hm : m ∈ cyclicPiece F e j) : P • m ∈ cyclicPiece F e (i + j) := by
  obtain ⟨Q, hQ, rfl⟩ := mem_cyclicPiece.1 hm
  exact ⟨P * Q, hmul hP hQ, mul_smul P Q e⟩

variable {s : Finset (N × ℕ)}

include hmono in
theorem generatedPiece_mono : Monotone (generatedPiece (fun j => (F j : Set D)) s) := by
  intro i j h
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨m, l, hm, hl, P, hP, rfl⟩
  exact ⟨m, l, hm, hl.trans h, P, hmono (Nat.sub_le_sub_right h l) hP, rfl⟩

include hmul in
theorem smul_mem_generatedPiece {i j : ℕ} {P : D} (hP : P ∈ F i) {m : N}
    (hm : m ∈ generatedPiece (fun j => (F j : Set D)) s j) :
    P • m ∈ generatedPiece (fun j => (F j : Set D)) s (i + j) := by
  induction hm using AddSubgroup.closure_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨m, l, hm, hl, Q, hQ, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨m, l, hm, hl.trans (Nat.le_add_left j i), P * Q, ?_,
      (mul_smul P Q m).symm⟩
    have h := hmul hP hQ
    rwa [← Nat.add_sub_assoc hl] at h

include hmono hmul in
/-- In a cyclic module with a regular filtration the powers of an operator `θ` of order one move the
generator only to elements of bounded order, if `θ²` moves it to an element of order one. -/
theorem exists_pow_smul_mem (he : ∀ m : N, ∃ j, m ∈ cyclicPiece F e j) {θ : D} (hθ : θ ∈ F 1)
    (hcomm : ∀ {j Q}, Q ∈ F j → θ * Q - Q * θ ∈ F j)
    (h2 : θ ^ 2 • e ∈ cyclicPiece F e 1)
    (hreg : HasRegularFiltration (fun j => (F j : Set D)) N) :
    ∃ J, ∀ k, θ ^ k • e ∈ cyclicPiece F e J := by
  obtain ⟨s, hs, hrad⟩ := hreg
  set S := generatedPiece (fun j => (F j : Set D)) s with hS
  -- the two filtrations are comparable
  obtain ⟨c, hc⟩ : ∃ c, ∀ m ∈ s, m.1 ∈ cyclicPiece F e c := by
    choose n hn using he
    exact ⟨s.sup fun m => n m.1, fun m hm =>
      cyclicPiece_mono hmono (Finset.le_sup (f := fun m : N × ℕ => n m.1) hm) (hn m.1)⟩
  obtain ⟨c', hc'⟩ := hs e
  have h3 (j : ℕ) : S j ≤ cyclicPiece F e (j + c) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨m, l, hm, hl, P, hP, rfl⟩
    exact cyclicPiece_mono hmono (Nat.add_le_add_right (Nat.sub_le j l) c)
      (smul_mem_cyclicPiece hmul hP (hc _ hm))
  have h4 (j : ℕ) : cyclicPiece F e j ≤ S (j + c') := by
    rintro _ ⟨P, hP, rfl⟩
    exact smul_mem_generatedPiece hmul hP hc'
  -- the symbol of `θ ^ 2` raises the standard filtration by one only
  have h5 (j : ℕ) (m : N) (hm : m ∈ cyclicPiece F e j) : θ ^ 2 • m ∈ cyclicPiece F e (j + 1) := by
    obtain ⟨Q, hQ, rfl⟩ := hm
    have h6 : θ ^ 2 * Q = Q * θ ^ 2 + (θ * (θ * Q - Q * θ) + (θ * Q - Q * θ) * θ) := by
      noncomm_ring
    have h7 := hcomm hQ
    have h8 : θ * (θ * Q - Q * θ) + (θ * Q - Q * θ) * θ ∈ F (j + 1) :=
      add_mem (Nat.add_comm 1 j ▸ hmul hθ h7) (hmul h7 hθ)
    change θ ^ 2 • Q • e ∈ _
    rw [← mul_smul, h6, add_smul, mul_smul]
    exact add_mem (smul_mem_cyclicPiece hmul hQ h2) ⟨_, h8, rfl⟩
  have h7 (k j : ℕ) (m : N) (hm : m ∈ cyclicPiece F e j) :
      θ ^ (2 * k) • m ∈ cyclicPiece F e (j + k) := by
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm (2 * k), pow_add, mul_smul]
      exact h5 _ _ ih
  have h8 : SymbolKills (fun j => (F j : Set D)) s 1 θ := by
    refine hrad 1 θ hθ ⟨2 * (c + c' + 1), fun j m hm => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, 2 * (c + c' + 1) * 1 + j = n + 1 := ⟨2 * (c + c') + 1 + j, by ring⟩
    rw [hn]
    exact generatedPiece_mono hmono (by omega) (h4 _ (h7 (c + c' + 1) _ m (h3 j hm)))
  have h10 (k : ℕ) : θ ^ k • e ∈ S c' := by
    induction k with
    | zero => simpa using hc'
    | succ k ih =>
      have h11 := h8 _ _ ih
      rw [Nat.add_comm] at h11
      rwa [pow_succ', mul_smul]
  exact ⟨c' + c, fun k => h3 _ (h10 k)⟩

include hmono hmul in
/-- A cyclic module with the relation `r` has no regular filtration if the powers of `θ` have no
bounded order modulo `r`. -/
theorem not_hasRegularFiltration (hF : ∀ Q, ∃ j, Q ∈ F j) (he : ∀ m : N, ∃ Q : D, Q • e = m) {r : D}
    (hr : r • e = 0) (hr' : ∀ Q : D, Q • e = 0 → ∃ T, Q = T * r) {θ : D} (hθ : θ ∈ F 1)
    (hcomm : ∀ {j Q}, Q ∈ F j → θ * Q - Q * θ ∈ F j) {T P : D} (hP : P ∈ F 1)
    (h2 : θ ^ 2 = T * r + P) (hne : ∀ J, ∃ k, ∀ Q ∈ F J, ∀ T, θ ^ k ≠ Q + T * r) :
    ¬ HasRegularFiltration (fun j => (F j : Set D)) N := by
  intro h
  have he' (m : N) : ∃ j, m ∈ cyclicPiece F e j := by
    obtain ⟨Q, rfl⟩ := he m
    obtain ⟨j, hj⟩ := hF Q
    exact ⟨j, Q, hj, rfl⟩
  have h2' : θ ^ 2 • e ∈ cyclicPiece F e 1 := by
    rw [h2, add_smul, mul_smul, hr, smul_zero, zero_add]
    exact ⟨P, hP, rfl⟩
  obtain ⟨J, hJ⟩ := exists_pow_smul_mem hmono hmul he' hθ hcomm h2' h
  obtain ⟨k, hk⟩ := hne J
  obtain ⟨Q, hQ, hQ'⟩ := mem_cyclicPiece.1 (hJ k)
  obtain ⟨T, hT⟩ := hr' (θ ^ k - Q) (by rw [sub_smul, hQ', sub_self])
  exact hk Q hQ T (by rw [← hT, add_sub_cancel])

end ComplementaryLemmas.Holomorphic
