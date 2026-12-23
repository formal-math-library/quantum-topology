import Canon.FiniteTypeFoundations.SymplecticJacobi.Contraction
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe
import Canon.Lemmas.Jacobi.GaussianParts.Glued

/-!
# Tests for the inverse of the symmetrisation

* A graph with a strut goes to zero; without any ordered pair, or when the form vanishes on the
  colours, nothing is glued; only the pairs of colours that the form sees matter.
* The average of the values over all orders of the points is the graph itself.
* Exchanging two neighbours in the order changes the value by the form times the value of the
  graph in which they are glued.
* In numbers: one gluing counts one half of the form, three at once an eighth of the product of
  their values.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.ContractionSanity

open Jacobi Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
variable {L : Type} [Fintype L] [DecidableEq L]

/-- A graph with a strut component goes to zero. -/
theorem chiInverse_strut (r : L → L → Prop) (c : L → H) {n : ℕ} (D : Diagram (Fin n) L)
    (hD : ¬ D.LegsOnVertices) : chiInverse ω r c (Jacobi.Space.of ℚ n D) = 0 := by
  rw [chiInverse, LinearMap.comp_apply, strutFree_of, if_neg hD, map_zero]

/-- When no point precedes another, the order is forgotten and nothing is glued. -/
theorem chiInverse_no_order (c : L → H) {V : Type} [Fintype V] (D : Diagram V L)
    (hD : D.LegsOnVertices) :
    chiInverse ω (fun _ _ => False) c (D.cls ℚ) = cls D c := by
  rw [chiInverse_cls ω _ c D hD, contraction_eq_ofSpace ω _ _ fun a b => by
    rw [precedingHalf_of_not (r := fun _ _ : L => False) id, zero_mul]]
  rfl

/-- When the form vanishes on all the colours, the order is only forgotten. -/
theorem chiInverse_orthogonal (r : L → L → Prop) (c : L → H) (h : ∀ a b, ω (c a) (c b) = 0)
    {V : Type} [Fintype V] (D : Diagram V L) (hD : D.LegsOnVertices) :
    chiInverse ω r c (D.cls ℚ) = cls D c := by
  rw [chiInverse_cls ω _ c D hD,
    contraction_eq_ofSpace ω _ _ fun a b => by rw [h, mul_zero]]
  rfl

/-- The order matters only on the pairs of points whose colours the form sees: so a partial order
gives the value of a total order that refines it when the other pairs are orthogonal. -/
theorem chiInverse_congr (r r' : L → L → Prop) (c : L → H)
    (h : ∀ a b, ω (c a) (c b) ≠ 0 → (r a b ↔ r' a b)) :
    chiInverse ω r c = chiInverse ω r' c := by
  classical
  have hw : ∀ P : PairSet L, pairWeight ω (precedingHalf r) c P =
      pairWeight ω (precedingHalf r') c P := fun P => Finset.prod_congr rfl fun p _ => by
    by_cases h0 : ω (c p.1) (c p.2) = 0
    · rw [h0, mul_zero, mul_zero]
    · congr 1
      exact if_congr (h _ _ h0) rfl rfl
  rw [chiInverse, chiInverse, contraction, contraction]
  simp only [hw]

omit [Fintype L] in
/-- Turning round the pair of a point leaves every point with its partner. -/
theorem map_swap_partner (P : PairSet L) (a l : L) :
    (PairSet.map (Equiv.swap a (P.partner a)) P).partner l = P.partner l := by
  have key := P.map_partner (Equiv.swap a (P.partner a)) (Equiv.swap a (P.partner a) l)
  rw [Equiv.swap_apply_self] at key
  rw [key]
  by_cases ha : l = a
  · subst ha
    rw [Equiv.swap_apply_left, P.partner_partner, Equiv.swap_apply_left]
  by_cases hb : l = P.partner a
  · subst hb
    rw [Equiv.swap_apply_right, P.partner_partner, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => hb (by rw [← h, P.partner_partner])
  · exact fun h => ha (by rw [← P.partner_partner l, h, P.partner_partner])

/-- The glued graph depends on the partners alone. -/
theorem glueTerm_congr (c : L → H) {P Q : PairSet L} (h : ∀ l, P.partner l = Q.partner l) :
    glueTerm c P = glueTerm c Q := by
  have key : ∀ (m m' : L → L) (hm : ∀ l, m (m l) = l) (hm' : ∀ l, m' (m' l) = l), m = m' →
      (ofSpace fun l : {l // m l = l} => c l.1).comp (Jacobi.Space.contract ℚ 0 m hm) =
        (ofSpace fun l : {l // m' l = l} => c l.1).comp (Jacobi.Space.contract ℚ 0 m' hm') := by
    rintro m _ hm hm' rfl
    rfl
  exact key _ _ _ _ (funext h)

omit [Fintype L] in
/-- Turning round one pair and moving the coefficients along changes the sign of a weight. -/
theorem pairWeight_map_swap (hω : ∀ a b, ω a b = -ω b a) (k : L → L → ℚ) (c : L → H)
    (P : PairSet L) {a : L} (ha : P.partner a ≠ a) :
    pairWeight ω (fun x y => k (Equiv.swap a (P.partner a) x) (Equiv.swap a (P.partner a) y)) c
      (PairSet.map (Equiv.swap a (P.partner a)) P) = -pairWeight ω k c P := by
  obtain ⟨p, hp, hpa⟩ | h := P.cases_point a
  swap
  · exact absurd (P.partner_of_notMem h) ha
  have hτ : Equiv.swap a (P.partner a) = Equiv.swap p.1 p.2 := by
    rcases hpa with rfl | rfl
    · rw [P.partner_fst hp]
    · rw [P.partner_snd hp, Equiv.swap_comm]
  rw [hτ, pairWeight, PairSet.map_val, Finset.prod_map, pairWeight,
    ← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp, ← neg_mul]
  congr 1
  · simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [hω]
    ring
  · refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq
    have h1 : ∀ x, x = q.1 ∨ x = q.2 → Equiv.swap p.1 p.2 x = x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne
        (fun e => hqp (P.eq_of_common q hq p hp x hx (Or.inl e)))
        (fun e => hqp (P.eq_of_common q hq p hp x hx (Or.inr e)))
    simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map, h1 q.1 (Or.inl rfl),
      h1 q.2 (Or.inr rfl)]

/-- The average over all orders of the points is the graph itself: `χ⁻¹` inverts the
symmetrisation, which averages a graph over the orders of its legs. -/
theorem chiInverse_average (hω : ∀ a b, ω a b = -ω b a) (c : L → H) {V : Type} [Fintype V]
    (D : Diagram V L) (hD : D.LegsOnVertices) :
    ((Fintype.card L).factorial : ℚ)⁻¹ • ∑ e : L ≃ Fin (Fintype.card L),
      chiInverse ω (fun a b => e a < e b) c (D.cls ℚ) = cls D c := by
  classical
  set W : PairSet L → ℚ := fun P => ∑ e : L ≃ Fin (Fintype.card L),
    pairWeight ω (precedingHalf fun a b => e a < e b) c P with hW
  have hsum : ∑ e : L ≃ Fin (Fintype.card L), chiInverse ω (fun a b => e a < e b) c (D.cls ℚ) =
      ∑ P : PairSet L, W P • glueTerm c P (D.cls ℚ) := by
    simp only [chiInverse_cls ω _ c D hD, contraction, LinearMap.sum_apply, LinearMap.smul_apply,
      hW, Finset.sum_smul]
    exact Finset.sum_comm
  have hturn : ∀ (P : PairSet L) (a : L), P.partner a ≠ a →
      W (PairSet.map (Equiv.swap a (P.partner a)) P) = -W P := by
    intro P a ha
    rw [hW]
    simp only
    rw [← (Equiv.equivCongr (Equiv.swap a (P.partner a)) (Equiv.refl _)).sum_comp,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← pairWeight_map_swap ω hω _ c P ha]
    rfl
  have hchoose : ∀ (m m' : L → L) (h : ∃ l, m l ≠ l) (h' : ∃ l, m' l ≠ l), m = m' →
      h.choose = h'.choose := by
    rintro m _ h h' rfl
    rfl
  have hne : ∀ P ∈ Finset.univ.erase (PairSet.empty L), ∃ l, P.partner l ≠ l := by
    intro P hP
    by_contra hne
    push Not at hne
    refine (Finset.mem_erase.mp hP).1 (PairSet.ext ?_)
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact P.fst_ne_snd p hp ((hne p.1).symm.trans (P.partner_fst hp))
  have hinv : ∀ σ : Equiv.Perm L, σ.symm = σ → ∀ P, PairSet.map σ (PairSet.map σ P) = P :=
    fun σ h P => by
      have := (PairSet.map σ).symm_apply_apply P
      change PairSet.mapFun σ.symm _ = _ at this
      rwa [h] at this
  have hrest : ∑ P ∈ Finset.univ.erase (PairSet.empty L), W P • glueTerm c P (D.cls ℚ) = 0 := by
    have hpart : ∀ (P : PairSet L) (hP : ∃ l, P.partner l ≠ l),
        (PairSet.map (Equiv.swap hP.choose (P.partner hP.choose)) P).partner = P.partner :=
      fun P hP => funext fun l => map_swap_partner P _ l
    refine Finset.sum_involution
      (fun P hP => PairSet.map (Equiv.swap (hne P hP).choose (P.partner (hne P hP).choose)) P)
      ?_ ?_ ?_ ?_
    · intro P hP
      rw [hturn P _ (hne P hP).choose_spec,
        glueTerm_congr c fun l => map_swap_partner P (hne P hP).choose l, neg_smul,
        add_neg_cancel]
    · intro P hP h0 heq
      refine h0 ?_
      have := hturn P _ (hne P hP).choose_spec
      rw [heq] at this
      rw [show W P = 0 by linarith, zero_smul]
    · intro P hP
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      obtain ⟨l, hl⟩ := hne P hP
      refine hl ?_
      rw [← hpart P (hne P hP), h0, PairSet.empty_partner]
    · intro P hP
      have key : ∀ Q : PairSet L, Q.partner = P.partner → ∀ hQ : ∃ l, Q.partner l ≠ l,
          Equiv.swap hQ.choose (Q.partner hQ.choose) =
            Equiv.swap (hne P hP).choose (P.partner (hne P hP).choose) := fun Q h hQ => by
        rw [hchoose _ _ hQ (hne P hP) h, h]
      rw [key _ (hpart P (hne P hP))]
      exact hinv _ (Equiv.symm_swap _ _) P
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (PairSet.empty L)), hrest, add_zero]
  have hempty : W (PairSet.empty L) = (Fintype.card L).factorial := by
    simp [hW, pairWeight_empty, Fintype.card_equiv (Fintype.equivFin L)]
  have hglue : ∀ (m : L → L) (hm : ∀ l, m (m l) = l), m = id →
      ofSpace (fun l : {l // m l = l} => c l.1)
        (Jacobi.Space.contract ℚ 0 m hm (D.cls ℚ)) = ofSpace c (D.cls ℚ) := by
    rintro m hm rfl
    rw [contract_id, ofSpace_relabelLegs]
    rfl
  rw [hempty, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  exact hglue _ _ (funext PairSet.empty_partner)

section Exchange

variable {N : Type} {τ : Equiv.Perm N}

/-- The pairs of points that `τ` fixes as pairs of points. -/
def fixedPairs (τ : Equiv.Perm N) : {l // τ l = l} × {l // τ l = l} ↪ N × N :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)

/-- A set of pairs of the points that `τ` fixes together with one pair of points that it moves. -/
def addPair [DecidableEq N] (p : N × N) (hp : p.1 ≠ p.2)
    (hτ : ∀ x, (x = p.1 ∨ x = p.2) → τ x ≠ x) (Q : PairSet {l // τ l = l}) : PairSet N :=
  ⟨insert p (Q.pairs.map (fixedPairs τ)), by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hq
        exact fun e => Q.fst_ne_snd q₀ hq₀ (Subtype.ext e), by
      have hfix : ∀ q ∈ Q.pairs.map (fixedPairs τ), ∀ x, (x = q.1 ∨ x = q.2) → τ x = x := by
        intro q hq x hx
        obtain ⟨q₀, -, rfl⟩ := Finset.mem_map.mp hq
        rcases hx with rfl | rfl
        exacts [q₀.1.2, q₀.2.2]
      intro q hq q' hq' x hx hx'
      rcases Finset.mem_insert.mp hq with h | h <;> rcases Finset.mem_insert.mp hq' with h' | h'
      · rw [h, h']
      · exact absurd (hfix q' h' x hx') (hτ x (h ▸ hx))
      · exact absurd (hfix q h x hx) (hτ x (h' ▸ hx'))
      · have hx0 := hfix q h x hx
        obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp h
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp h'
        rw [Q.eq_of_common q₀ hq₀ q₁ hq₁ ⟨x, hx0⟩ (hx.imp (fun e => Subtype.ext e)
          fun e => Subtype.ext e) (hx'.imp (fun e => Subtype.ext e) fun e => Subtype.ext e)]⟩

variable [DecidableEq N] {p : N × N} (hp : p.1 ≠ p.2)
  (hτ : ∀ x, (x = p.1 ∨ x = p.2) → τ x ≠ x)

include hτ in
omit [DecidableEq N] in
/-- A moved pair is no pair of fixed points. -/
theorem notMem_fixedPairs (Q : PairSet {l // τ l = l}) :
    p ∉ Q.pairs.map (fixedPairs τ) := by
  intro h
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp h
  exact hτ _ (Or.inl rfl) q.1.2

/-- The added pair multiplies the weight by its own. -/
theorem pairWeight_addPair (k : N → N → ℚ) (c : N → H) (Q : PairSet {l // τ l = l}) :
    pairWeight ω k c (addPair p hp hτ Q) = k p.1 p.2 * ω (c p.1) (c p.2) *
      pairWeight ω (fun a b => k a.1 b.1) (fun l => c l.1) Q := by
  rw [pairWeight, addPair, PairSet.pairs_mk, Finset.prod_insert (notMem_fixedPairs hτ Q),
    Finset.prod_map]
  rfl

/-- The other pairs are determined. -/
theorem addPair_injective : Function.Injective (addPair p hp hτ) := by
  intro Q Q' h
  have h1 := congrArg (fun P : PairSet N => P.pairs.erase p) h
  simp only [addPair, PairSet.pairs_mk, Finset.erase_insert (notMem_fixedPairs hτ _)] at h1
  exact PairSet.ext (Finset.map_injective _ h1)

/-- Every set of pairs with the pair `p` arises so when `τ` moves only the points of `p`. -/
theorem exists_addPair (hτ' : ∀ x, τ x ≠ x → (x = p.1 ∨ x = p.2)) [Fintype N] (P : PairSet N)
    (hP : p ∈ P.pairs) : ∃ Q, addPair p hp hτ Q = P := by
  classical
  refine ⟨⟨Finset.univ.filter fun q => fixedPairs τ q ∈ P.pairs, ?_, ?_⟩, PairSet.ext ?_⟩
  · intro q hq e
    exact P.fst_ne_snd _ (Finset.mem_filter.mp hq).2 (congrArg Subtype.val e)
  · intro q hq q' hq' x hx hx'
    refine (fixedPairs τ).injective (P.eq_of_common _ (Finset.mem_filter.mp hq).2 _
      (Finset.mem_filter.mp hq').2 x.1 (hx.imp (congrArg Subtype.val) (congrArg Subtype.val))
      (hx'.imp (congrArg Subtype.val) (congrArg Subtype.val)))
  · ext q
    show q ∈ insert p ((Finset.univ.filter fun q => fixedPairs τ q ∈ P.pairs).map
      (fixedPairs τ)) ↔ q ∈ P.pairs
    rw [Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact hP
      · exact (Finset.mem_filter.mp hq).2
    · intro hq
      by_cases hqp : q = p
      · exact Or.inl hqp
      have hfix : ∀ x, (x = q.1 ∨ x = q.2) → τ x = x := fun x hx => by
        by_contra hne
        exact hqp (P.eq_of_common q hq p hP x hx (hτ' x hne))
      exact Or.inr ⟨(⟨q.1, hfix _ (Or.inl rfl)⟩, ⟨q.2, hfix _ (Or.inr rfl)⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩

/-- Gluing the pair `p` first and then the others gives the same graph. -/
theorem glueTerm_addPair [Fintype N] (hp1 : τ p.1 = p.2) (hp2 : τ p.2 = p.1)
    (hτ' : ∀ x, τ x ≠ x → (x = p.1 ∨ x = p.2)) (hinv : ∀ x, τ (τ x) = x) (c : N → H)
    (Q : PairSet {l // τ l = l}) (x : Jacobi.Space ℚ N) :
    glueTerm c (addPair p hp hτ Q) x =
      glueTerm (fun l : {l // τ l = l} => c l.1) Q (Jacobi.Space.contract ℚ 0 τ hinv x) := by
  rw [glueTerm, glueTerm, LinearMap.comp_apply, LinearMap.comp_apply, contract_contract,
    ofSpace_relabelLegs]
  have key : ∀ (m m' : N → N) (hm : ∀ l, m (m l) = l) (hm' : ∀ l, m' (m' l) = l), m = m' →
      (ofSpace fun l : {l // m l = l} => c l.1) (Jacobi.Space.contract ℚ 0 m hm x) =
        (ofSpace fun l : {l // m' l = l} => c l.1) (Jacobi.Space.contract ℚ 0 m' hm' x) := by
    rintro m _ hm hm' rfl
    rfl
  refine key _ _ _ _ (funext fun l => ?_)
  by_cases hl : τ l = l
  · rw [show l = (⟨l, hl⟩ : {l // τ l = l}).1 from rfl, joinInv_of_fixed]
    obtain ⟨q, hq, hl'⟩ | h := Q.cases_point ⟨l, hl⟩
    · have hmem : fixedPairs τ q ∈ (addPair p hp hτ Q).pairs :=
        Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hq)
      rcases hl' with h | h
      · rw [← h, Q.partner_fst hq]
        exact (addPair p hp hτ Q).partner_fst hmem
      · rw [← h, Q.partner_snd hq]
        exact (addPair p hp hτ Q).partner_snd hmem
    · rw [Q.partner_of_notMem h, PairSet.partner_of_notMem]
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨fun e => hτ _ (Or.inl rfl) (e ▸ hl), fun e => hτ _ (Or.inr rfl) (e ▸ hl)⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hq
        exact ⟨fun e => (h q₀ hq₀).1 (Subtype.ext e), fun e => (h q₀ hq₀).2 (Subtype.ext e)⟩
  · rw [joinInv_of_ne _ _ hl]
    have hmem : p ∈ (addPair p hp hτ Q).pairs := Finset.mem_insert_self _ _
    rcases hτ' l hl with rfl | rfl
    · rw [hp1, PairSet.partner_fst _ hmem]
    · rw [hp2, PairSet.partner_snd _ hmem]

end Exchange

/-- Exchanging two neighbours in the order of any number of points changes the value by the form
on their colours times the value of the graph in which they are glued, as in the relation that
exchanges two neighbouring legs of an ordered graph. -/
theorem chiInverse_exchange (hω : ∀ a b, ω a b = -ω b a) {N : Type} [Fintype N] [LinearOrder N]
    {i j : N} (hij : i ⋖ j) (c : N → H) {V : Type} [Fintype V] (D : Diagram V N)
    (hD : D.LegsOnVertices) :
    chiInverse ω (· < ·) c (D.cls ℚ) -
        chiInverse ω (fun a b => Equiv.swap i j a < Equiv.swap i j b) c (D.cls ℚ) =
      ω (c i) (c j) • chiInverse ω (fun a b => a.1 < b.1)
        (fun l : {l // Equiv.swap i j l = l} => c l.1)
        (Jacobi.Space.contract ℚ 0 (Equiv.swap i j) (Equiv.swap_apply_self i j) (D.cls ℚ)) := by
  classical
  set τ := Equiv.swap i j with hτ
  have hne : i ≠ j := hij.lt.ne
  have hi : τ i = j := Equiv.swap_apply_left i j
  have hj : τ j = i := Equiv.swap_apply_right i j
  have hmove : ∀ x, τ x ≠ x ↔ x = i ∨ x = j := fun x => by
    constructor
    · intro h
      by_contra hx
      push Not at hx
      exact h (Equiv.swap_apply_of_ne_of_ne hx.1 hx.2)
    · rintro (rfl | rfl)
      · rw [hi]; exact hne.symm
      · rw [hj]; exact hne
  have h1 : ∀ x, (x = (i, j).1 ∨ x = (i, j).2) → τ x ≠ x := fun x hx => (hmove x).2 hx
  have h2 : ∀ x, (x = (j, i).1 ∨ x = (j, i).2) → τ x ≠ x := fun x hx => (hmove x).2 hx.symm
  set k : N → N → ℚ := precedingHalf (· < ·) with hk
  set k' : N → N → ℚ := precedingHalf fun a b => τ a < τ b with hk'
  set F : PairSet N → SymplecticJacobi.Space H := fun P =>
    (pairWeight ω k c P - pairWeight ω k' c P) • glueTerm c P (D.cls ℚ) with hF
  have hhalf : ∀ (r r' : N → N → Prop) (a b : N), (r a b ↔ r' a b) →
      precedingHalf r a b = precedingHalf r' a b := fun r r' a b h => by
    by_cases hr : r a b
    · rw [precedingHalf_of hr, precedingHalf_of (h.1 hr)]
    · rw [precedingHalf_of_not hr, precedingHalf_of_not (mt h.2 hr)]
  have hlt : ∀ l, l ≠ i → l ≠ j → (l < i ↔ l < j) ∧ (i < l ↔ j < l) := fun l hli hlj =>
    ⟨⟨fun h => h.trans hij.lt, fun h => (not_lt.1 fun h' => hij.2 h' h).lt_of_ne hli⟩,
      ⟨fun h => (not_lt.1 (hij.2 h)).lt_of_ne hlj.symm, fun h => hij.lt.trans h⟩⟩
  -- the terms in which the two neighbours are not glued agree
  have hzero : ∀ P : PairSet N, (i, j) ∉ P.pairs → (j, i) ∉ P.pairs → F P = 0 := by
    intro P hP hP'
    have : pairWeight ω k c P = pairWeight ω k' c P := by
      refine Finset.prod_congr rfl fun p hp => congrArg (· * _) (hhalf _ _ _ _ ?_)
      obtain ⟨a, b⟩ := p
      have hab : a ≠ b := P.fst_ne_snd _ hp
      simp only
      by_cases ha : τ a = a <;> by_cases hb : τ b = b
      · rw [ha, hb]
      · have ha' := not_or.1 fun h => (hmove a).2 h ha
        rcases (hmove b).1 hb with rfl | rfl
        · rw [ha, hi]; exact (hlt a ha'.1 ha'.2).1
        · rw [ha, hj]; exact (hlt a ha'.1 ha'.2).1.symm
      · have hb' := not_or.1 fun h => (hmove b).2 h hb
        rcases (hmove a).1 ha with rfl | rfl
        · rw [hb, hi]; exact (hlt b hb'.1 hb'.2).2
        · rw [hb, hj]; exact (hlt b hb'.1 hb'.2).2.symm
      · rcases (hmove a).1 ha with rfl | rfl <;> rcases (hmove b).1 hb with rfl | rfl
        exacts [absurd rfl hab, absurd hp hP, absurd hp hP', absurd rfl hab]
    rw [hF]
    simp only
    rw [this, sub_self, zero_smul]
  have hF1 : ∀ Q : PairSet {l // τ l = l}, F (addPair (i, j) hne h1 Q) =
      (1 / 2 * ω (c i) (c j)) • pairWeight ω (precedingHalf fun a b => a.1 < b.1)
        (fun l : {l // τ l = l} => c l.1) Q • glueTerm (fun l : {l // τ l = l} => c l.1) Q
          (Jacobi.Space.contract ℚ 0 τ (Equiv.swap_apply_self i j) (D.cls ℚ)) := by
    intro Q
    rw [hF]
    simp only
    rw [pairWeight_addPair, pairWeight_addPair, glueTerm_addPair hne h1 hi hj
      (fun x => (hmove x).1) (Equiv.swap_apply_self i j), hk, precedingHalf_of hij.lt, hk',
      precedingHalf_of_not (r := fun a b => τ a < τ b) (by simp only [hi, hj]; exact hij.lt.asymm),
      zero_mul, zero_mul, sub_zero, mul_smul]
    rfl
  have hF2 : ∀ Q : PairSet {l // τ l = l}, F (addPair (j, i) hne.symm h2 Q) =
      (1 / 2 * ω (c i) (c j)) • pairWeight ω (precedingHalf fun a b => a.1 < b.1)
        (fun l : {l // τ l = l} => c l.1) Q • glueTerm (fun l : {l // τ l = l} => c l.1) Q
          (Jacobi.Space.contract ℚ 0 τ (Equiv.swap_apply_self i j) (D.cls ℚ)) := by
    intro Q
    rw [hF]
    simp only
    rw [pairWeight_addPair, pairWeight_addPair, glueTerm_addPair hne.symm h2 hj hi
      (fun x h => ((hmove x).1 h).symm) (Equiv.swap_apply_self i j), hk,
      precedingHalf_of_not (r := fun a b : N => a < b) hij.lt.asymm, hk',
      precedingHalf_of (r := fun a b => τ a < τ b) (by simp only [hi, hj]; exact hij.lt),
      zero_mul, zero_mul, zero_sub, hω (c j) (c i), mul_neg, neg_mul, neg_neg, mul_smul]
    congr 2
    refine Finset.prod_congr rfl fun q _ => congrArg (· * _) ?_
    exact hhalf (fun a b => τ a < τ b) (· < ·) q.1.1 q.2.1 (by simp only [q.1.2, q.2.2])
  have hsum : ∑ P, F P =
      ∑ Q, F (addPair (i, j) hne h1 Q) + ∑ Q, F (addPair (j, i) hne.symm h2 Q) := by
    rw [← Finset.sum_image (f := F) (g := addPair (i, j) hne h1)
        (fun _ _ _ _ h => addPair_injective hne h1 h),
      ← Finset.sum_image (f := F) (g := addPair (j, i) hne.symm h2)
        (fun _ _ _ _ h => addPair_injective hne.symm h2 h), ← Finset.sum_union]
    · refine (Finset.sum_subset (Finset.subset_univ _) fun P _ hP => hzero P ?_ ?_).symm
      · intro h
        obtain ⟨Q, rfl⟩ := exists_addPair hne h1 (fun x => (hmove x).1) P h
        exact hP (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · intro h
        obtain ⟨Q, rfl⟩ := exists_addPair hne.symm h2 (fun x h => ((hmove x).1 h).symm) P h
        exact hP (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rw [Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨Q', -, h⟩ := Finset.mem_image.mp hP'
      have m1 : (i, j) ∈ (addPair (i, j) hne h1 Q).pairs := Finset.mem_insert_self _ _
      have m2 : (j, i) ∈ (addPair (i, j) hne h1 Q).pairs := h ▸ Finset.mem_insert_self _ _
      exact hne (congrArg Prod.fst (PairSet.eq_of_common _ _ m1 _ m2 i (Or.inl rfl) (Or.inr rfl)))
  have hr : chiInverse ω (fun a b => a.1 < b.1) (fun l : {l // τ l = l} => c l.1)
      (Jacobi.Space.contract ℚ 0 τ (Equiv.swap_apply_self i j) (D.cls ℚ)) =
      contraction ω (precedingHalf fun a b => a.1 < b.1) (fun l : {l // τ l = l} => c l.1)
        (Jacobi.Space.contract ℚ 0 τ (Equiv.swap_apply_self i j) (D.cls ℚ)) := by
    rw [Jacobi.Space.contract_cls, Diagram.glueLoops_eq_zero D hD, pow_zero, one_smul,
      chiInverse_cls _ _ _ _ (Diagram.LegsOnVertices.glue hD (Equiv.swap_apply_self i j) _)]
  rw [chiInverse_cls _ _ _ _ hD, chiInverse_cls _ _ _ _ hD, hr, contraction, contraction,
    contraction, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_sub_distrib]
  simp only [LinearMap.smul_apply, ← sub_smul]
  refine hsum.trans ?_
  simp only [hF1, hF2, ← Finset.smul_sum, ← add_smul]
  congr 1
  ring

/-- In numbers: for the points of a first tripod before those of a second, each in their order,
the single gluing counts `1/2`. -/
theorem chiInverse_probe :
    so3Weight lastTwo (chiInverse pairForm (Sum.Lex (· < ·) (· < ·))
      (Sum.elim (probeColours 0) (probeColours 1)) ((tripod.sum tripod).cls ℚ)) = 1 / 2 := by
  rw [chiInverse_cls _ _ _ _ (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩),
    so3Weight_contraction_probe _ _ _ _ (Or.inl rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [pairForm, probeColours, precedingHalf] at hab ⊢),
    precedingHalf_of (r := Sum.Lex (· < ·) (· < ·)) (Sum.Lex.sep _ _)]
  simp [pairForm]

/-- In numbers: three pairs glued at once count an eighth. For two tripods with dual colours, the
points of the first before those of the second, the part without legs is an eighth of the theta
graph, whose weight is `6`. -/
theorem chiInverse_full_probe :
    so3Weight (0 : Fin 3 → (Fin 6 → ℚ) →ₗ[ℚ] ℚ) (chiInverse sixForm (Sum.Lex (· < ·) (· < ·))
      (Sum.elim (fun i => Pi.single (Fin.castAdd 3 i) 1) fun i => Pi.single (Fin.natAdd 3 i) 1)
      ((tripod.sum tripod).cls ℚ)) = 1 / 8 * 6 := by
  rw [chiInverse_cls _ _ _ _ (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩),
    so3Weight_zero_contraction_tripod_full _ _ _ _ (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [matchingPairs, sixForm, precedingHalf] at hab ⊢),
    so3Weight_theta, Fin.prod_univ_three]
  simp [sixForm, precedingHalf]
  norm_num

/-- In numbers: exchanging the order of the two glued points changes the value by the form. -/
theorem chiInverse_exchange_probe :
    so3Weight lastTwo (chiInverse pairForm (Sum.Lex (· < ·) (· < ·))
        (Sum.elim (probeColours 0) (probeColours 1)) ((tripod.sum tripod).cls ℚ)) -
      so3Weight lastTwo (chiInverse pairForm (fun a b => Sum.Lex (· < ·) (· < ·) a.swap b.swap)
        (Sum.elim (probeColours 0) (probeColours 1)) ((tripod.sum tripod).cls ℚ)) =
      pairForm (Pi.single 0 1) (Pi.single 1 1) := by
  have hswap : (tripod.sum tripod).cls ℚ = Jacobi.Space.relabelLegs ℚ (Equiv.sumComm _ _)
      ((tripod.sum tripod).cls ℚ) := by
    conv_lhs => rw [← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_comm]
    rw [Jacobi.Space.union_cls_cls]
  conv_lhs => arg 2; rw [hswap, chiInverse_relabelLegs]
  rw [show (fun a b : Fin 3 ⊕ Fin 3 => Sum.Lex (· < ·) (· < ·)
      ((Equiv.sumComm _ _) a).swap ((Equiv.sumComm _ _) b).swap) =
      Sum.Lex (· < ·) (· < ·) by funext a b; rcases a with a | a <;> rcases b with b | b <;> rfl,
    show Sum.elim (probeColours 0) (probeColours 1) ∘ Equiv.sumComm _ _ =
      Sum.elim (probeColours 1) (probeColours 0) by funext a; rcases a with a | a <;> rfl,
    chiInverse_probe,
    chiInverse_cls _ _ _ _ (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩),
    so3Weight_contraction_probe _ _ _ _ (Or.inr rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [pairForm, probeColours, precedingHalf] at hab ⊢)]
  simp [pairForm, precedingHalf]
  norm_num

end FiniteTypeFoundations.SymplecticJacobi.ContractionSanity

end
