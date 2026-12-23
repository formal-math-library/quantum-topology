import Canon.FiniteTypeFoundations.SymplecticJacobi.Product
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Terms
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Weight
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Associativity
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Degree
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackProduct

/-!
# Tests for the product and the bracket of symplectic Jacobi diagrams

The empty diagram is the unit; two tripods with one possible contraction give their disjoint
union plus half the graph `H`, and their bracket is that graph; three simultaneous contractions
count an eighth, and a quarter in the bracket, while an even number cancels; without a form the
bracket vanishes; the product is associative, internal degrees add, and the connected diagrams
form a Lie algebra for the bracket.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.ProductSanity

open Jacobi Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)

theorem nil_legsOnVertices : (Diagram.nil (Fin 0) (Fin 0)).LegsOnVertices := fun l => l.elim0

/-- The empty diagram is a left unit. -/
theorem emptyDiagram_star (x : Space H) : star ω (emptyDiagram H) x = x := by
  suffices h : star ω (emptyDiagram H) = LinearMap.id from LinearMap.congr_fun h x
  refine Space.hom_ext fun n m E d => ?_
  by_cases hE : E.LegsOnVertices
  swap
  · rw [Space.ofFin_eq_zero hE, map_zero, map_zero]
  rw [emptyDiagram, star_ofFin_union ω _ nil_legsOnVertices _ E hE, LinearMap.id_apply,
    contraction_eq_ofSpace ω _ _ (by rintro (a | a) (b | b) <;> first | exact a.elim0 | simp),
    ← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_comm, ofSpace_relabelLegs]
  have hu := LMO.union_nil_right ℚ (Equiv.sumEmpty (Fin m) (Fin 0)) (E.cls ℚ)
  rw [show (Sum.elim (Fin.elim0 : Fin 0 → H) d) ∘ Equiv.sumComm (Fin m) (Fin 0) =
      d ∘ Equiv.sumEmpty (Fin m) (Fin 0) by
    funext a; rcases a with a | a
    · rfl
    · exact a.elim0, ← ofSpace_relabelLegs, hu, ofSpace_relabelLegs, Diagram.cls_fin, ofSpace_of, Equiv.symm_trans_self]
  rfl

/-- The empty diagram is a right unit. -/
theorem star_emptyDiagram (x : Space H) : star ω x (emptyDiagram H) = x := by
  suffices h : (star ω).flip (emptyDiagram H) = LinearMap.id from LinearMap.congr_fun h x
  refine Space.hom_ext fun n m E d => ?_
  rw [LinearMap.flip_apply]
  by_cases hE : E.LegsOnVertices
  swap
  · rw [Space.ofFin_eq_zero hE, map_zero, LinearMap.zero_apply, map_zero]
  rw [emptyDiagram, star_ofFin_union ω E hE _ _ nil_legsOnVertices, LinearMap.id_apply,
    contraction_eq_ofSpace ω _ _ (by rintro (a | a) (b | b) <;> first | exact b.elim0 | simp),
    ← Jacobi.Space.union_cls_cls]
  have hu := LMO.union_nil_right ℚ (Equiv.sumEmpty (Fin m) (Fin 0)) (E.cls ℚ)
  rw [show Sum.elim d (Fin.elim0 : Fin 0 → H) = d ∘ Equiv.sumEmpty (Fin m) (Fin 0) by
    funext a; rcases a with a | a
    · rfl
    · exact a.elim0, ← ofSpace_relabelLegs, hu, ofSpace_relabelLegs, Diagram.cls_fin, ofSpace_of, Equiv.symm_trans_self]
  rfl

/-- The product of two diagrams between whose colours the form is zero is symmetric, and their
bracket vanishes. -/
theorem bracket_eq_zero_of_orthogonal {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m))
    (c : Fin m → H) (E : Diagram (Fin n') (Fin m')) (d : Fin m' → H)
    (h : ∀ a b, ω (c a) (d b) = 0) (h' : ∀ a b, ω (d b) (c a) = 0) :
    bracket ω (ofFin D c) (ofFin E d) = 0 := by
  by_cases hD : D.LegsOnVertices
  swap
  · simp [Space.ofFin_eq_zero hD]
  by_cases hE : E.LegsOnVertices
  swap
  · simp [Space.ofFin_eq_zero hE]
  rw [bracket_apply, sub_eq_zero, star_ofFin_union ω D hD c E hE, star_ofFin_union ω E hE d D hD,
    contraction_eq_ofSpace ω _ _ (by rintro (a | a) (b | b) <;> simp [h]),
    contraction_eq_ofSpace ω _ _ (by rintro (a | a) (b | b) <;> simp [h']),
    ← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_comm,
    ofSpace_relabelLegs]
  congr 2
  funext a
  rcases a with a | a <;> rfl

/-- The bracket is antisymmetric. -/
theorem bracket_antisymm (x y : Space H) : bracket ω x y = - bracket ω y x := by
  simp [bracket_apply]

/-- The bracket of an element with itself vanishes. -/
theorem bracket_self (x : Space H) : bracket ω x x = 0 := by simp [bracket_apply]

/-- Two tripods whose only contraction is between their first legs: the product is the disjoint
union plus half of `ω (a, b)` times the graph `H` on the other four legs. -/
theorem star_tripod_single (c d : Fin 3 → H)
    (h : ∀ i j, ¬(i = 0 ∧ j = 0) → ω (c i) (d j) = 0) :
    star ω (ofFin tripod c) (ofFin tripod d) =
      ofSpace (Sum.elim c d) ((tripod.sum tripod).cls ℚ) +
        (ω (c 0) (d 0) / 2) • ofFin hGraph ![c 1, c 2, d 1, d 2] := by
  rw [star_ofFin_union ω tripod tripod_legsOnVertices c tripod tripod_legsOnVertices,
    contraction_tripod_pair ω (precedingHalf leftBeforeRight) c d (by
      rintro (a | a) (b | b) hab <;> simp at hab ⊢
      exact h a b fun e => hab e.1 e.2)]
  congr 2
  simp
  ring

/-- Their bracket is the single contraction with weight one: the form of the glued colours times
the graph `H`. -/
theorem bracket_tripod_single (c d : Fin 3 → H)
    (h : ∀ i j, ¬(i = 0 ∧ j = 0) → ω (c i) (d j) = 0) (hω : ∀ a b, ω a b = - ω b a) :
    bracket ω (ofFin tripod c) (ofFin tripod d) =
      ω (c 0) (d 0) • ofFin hGraph ![c 1, c 2, d 1, d 2] := by
  have h' : ∀ i j, ¬(i = 0 ∧ j = 0) → ω (d i) (c j) = 0 := fun i j hij => by
    rw [hω, h j i (fun hh => hij ⟨hh.2, hh.1⟩), neg_zero]
  rw [bracket_apply, star_tripod_single ω c d h, star_tripod_single ω d c h',
    show ofSpace (Sum.elim d c) ((tripod.sum tripod).cls ℚ) =
      ofSpace (Sum.elim c d) ((tripod.sum tripod).cls ℚ) by
    rw [← Jacobi.Space.union_cls_cls]
    conv_lhs => rw [← Jacobi.Space.union_comm, ofSpace_relabelLegs]
    congr 2
    funext a
    rcases a with a | a <;> rfl,
    show ofFin hGraph ![d 1, d 2, c 1, c 2] = ofFin hGraph ![c 1, c 2, d 1, d 2] by
    rw [← ofFin_relabel (hGraph) ![c 1, c 2, d 1, d 2] (Equiv.swap 0 1),
      ← ofFin_relabelLegs (hGraph.relabel _) ![c 1, c 2, d 1, d 2]
        ((Equiv.swap 0 2).trans (Equiv.swap 1 3))]
    congr 1
    · ext x; revert x; decide
    · funext i; fin_cases i <;> rfl,
    hω (d 0)]
  module

/-- In numbers: with a symplectic pair on the first legs the product counts `1/2`, with the
factors exchanged `-1/2`. -/
theorem star_probe :
    so3Weight lastTwo (star pairForm (ofFin tripod (probeColours 0))
        (ofFin tripod (probeColours 1))) = 1 / 2 ∧
      so3Weight lastTwo (star pairForm (ofFin tripod (probeColours 1))
        (ofFin tripod (probeColours 0))) = -1 / 2 := by
  constructor <;>
    rw [star_ofFin_union _ _ tripod_legsOnVertices _ _ tripod_legsOnVertices,
      so3Weight_contraction_probe _ _ _ _ (by simp) (by
        rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
          simp [pairForm, probeColours] at hab ⊢)] <;>
    simp [pairForm]
  norm_num

/-- In numbers: the bracket counts one. -/
theorem bracket_probe :
    so3Weight lastTwo (bracket pairForm (ofFin tripod (probeColours 0))
      (ofFin tripod (probeColours 1))) = 1 := by
  rw [bracket_apply, map_sub, star_probe.1, star_probe.2]
  norm_num

/-- Three contractions at once count an eighth: the part without legs of the product of two
tripods with dual colours is an eighth of the theta graph. -/
theorem star_tripod_full (c d : Fin 3 → H)
    (h : ∀ i j, ω (c i) (d j) = if i = j then 1 else 0) :
    so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (star ω (ofFin tripod c) (ofFin tripod d)) =
      1 / 8 * so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (ofFin theta (Fin.elim0 : Fin 0 → H)) := by
  rw [star_ofFin_union ω tripod tripod_legsOnVertices c tripod tripod_legsOnVertices,
    so3Weight_zero_contraction_tripod_full ω _ c d (by
      rintro (a | a) (b | b) hab <;> simp
      rw [h, if_neg]
      rintro rfl
      exact hab (by simp [matchingPairs])), Fin.prod_univ_three]
  simp [h]
  norm_num

/-- In the bracket three contractions count a quarter, as `2 ^ (1 - 3)`, so that the legless part
of the bracket of two tripods with dual colours is a quarter of the theta graph; it is not zero. -/
theorem bracket_tripod_full (c d : Fin 3 → H)
    (h : ∀ i j, ω (c i) (d j) = if i = j then 1 else 0) (hω : ∀ a b, ω a b = - ω b a) :
    so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (bracket ω (ofFin tripod c) (ofFin tripod d)) = 3 / 2 := by
  have hflip : star ω (ofFin tripod d) (ofFin tripod c) =
      - star ω (ofFin tripod (-d)) (ofFin tripod c) := by
    have hneg : ofFin tripod (-d) = - ofFin tripod d := by
      have h1 : ∀ (f : Fin 3 → H) (l : Fin 3),
          ofFin tripod (Function.update f l (-f l)) = - ofFin tripod f := fun f l => by
        rw [← neg_one_smul ℚ (f l), ofFin_update_smul, Function.update_eq_self, neg_one_smul]
      have e : -d = Function.update (Function.update (Function.update d 0 (-d 0)) 1 (-d 1)) 2
          (-d 2) := by
        funext i
        fin_cases i <;> simp
      rw [e]
      have e1 := h1 d 0
      have e2 := h1 (Function.update d 0 (-d 0)) 1
      have e3 := h1 (Function.update (Function.update d 0 (-d 0)) 1 (-d 1)) 2
      simp only [Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at e2 e3
      rw [e3, e2, e1, neg_neg]
    rw [hneg, map_neg, LinearMap.neg_apply, neg_neg]
  rw [bracket_apply, hflip, sub_neg_eq_add, map_add, star_tripod_full ω c d h,
    star_tripod_full ω (-d) c fun i j => by
      rw [Pi.neg_apply, map_neg, LinearMap.neg_apply, hω, neg_neg, h]
      exact if_congr eq_comm rfl rfl, so3Weight_theta]
  norm_num

/-- A set of disjoint pairs with the two points of each pair exchanged. -/
def reversePairs {L : Type} : PairSet L ≃ PairSet L where
  toFun P := ⟨P.pairs.map (Equiv.prodComm L L).toEmbedding, fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact (P.fst_ne_snd q hq).symm, fun p hp p' hp' x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hp'
    exact congrArg _ (P.eq_of_common q hq q' hq' x hx.symm hx'.symm)⟩
  invFun P := ⟨P.pairs.map (Equiv.prodComm L L).toEmbedding, fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact (P.fst_ne_snd q hq).symm, fun p hp p' hp' x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hp'
    exact congrArg _ (P.eq_of_common q hq q' hq' x hx.symm hx'.symm)⟩
  left_inv P := PairSet.ext (Finset.ext fun p => by simp)
  right_inv P := PairSet.ext (Finset.ext fun p => by simp)

theorem reversePairs_pairs {L : Type} (P : PairSet L) :
    (reversePairs P).pairs = P.pairs.map (Equiv.prodComm L L).toEmbedding := rfl

theorem reversePairs_partner {L : Type} (P : PairSet L) :
    (reversePairs P).partner = P.partner := by
  funext l
  rcases P.cases_point l with ⟨p, hp, rfl | rfl⟩ | h
  · rw [P.partner_fst hp]
    exact (reversePairs P).partner_snd (p := (p.2, p.1)) (by simp [reversePairs_pairs, hp])
  · rw [P.partner_snd hp]
    exact (reversePairs P).partner_fst (p := (p.2, p.1)) (by simp [reversePairs_pairs, hp])
  · rw [P.partner_of_notMem h]
    refine (reversePairs P).partner_of_notMem fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (reversePairs_pairs P ▸ hq)
    exact ⟨(h p hp).2, (h p hp).1⟩

/-- For an alternating form the bracket is the sum over the sets of an odd number of pairs, each
of twice the weight: the gluings of an even number of pairs cancel. -/
theorem bracket_eq_sum_odd (hω : ∀ a b, ω a b = - ω b a) {n m n' m' : ℕ}
    (D : Diagram (Fin n) (Fin m)) (hD : D.LegsOnVertices) (c : Fin m → H)
    (E : Diagram (Fin n') (Fin m')) (hE : E.LegsOnVertices) (d : Fin m' → H) :
    bracket ω (ofFin D c) (ofFin E d) =
      ∑ P : PairSet (Fin m ⊕ Fin m'), if Odd P.pairs.card then
        (2 * pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P) •
          glueTerm (Sum.elim c d) P ((D.sum E).cls ℚ) else 0 := by
  have hswap : (E.sum D).cls ℚ = Jacobi.Space.relabelLegs ℚ (Equiv.sumComm _ _)
      ((D.sum E).cls ℚ) := by
    rw [← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_cls_cls, Jacobi.Space.union_comm]
  rw [bracket_apply, star_ofFin_union ω D hD c E hE d, star_ofFin_union ω E hE d D hD c, hswap,
    contraction_relabelLegs,
    show Sum.elim d c ∘ Equiv.sumComm (Fin m) (Fin m') = Sum.elim c d by
      funext a; rcases a with a | a <;> rfl,
    contraction, contraction]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  conv_lhs => arg 2; rw [← reversePairs.sum_comp]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hterm : glueTerm (Sum.elim c d) (reversePairs P) ((D.sum E).cls ℚ) =
      glueTerm (Sum.elim c d) P ((D.sum E).cls ℚ) := by
    have key : ∀ (m₁ m₂ : Fin m ⊕ Fin m' → Fin m ⊕ Fin m') (h₁ : ∀ l, m₁ (m₁ l) = l)
        (h₂ : ∀ l, m₂ (m₂ l) = l), m₁ = m₂ →
        ofSpace (fun l : {l // m₁ l = l} => Sum.elim c d l.1)
            (Jacobi.Space.contract ℚ 0 m₁ h₁ ((D.sum E).cls ℚ)) =
          ofSpace (fun l : {l // m₂ l = l} => Sum.elim c d l.1)
            (Jacobi.Space.contract ℚ 0 m₂ h₂ ((D.sum E).cls ℚ)) := by
      rintro m₁ m₂ h₁ h₂ rfl
      rfl
    exact key _ _ _ _ (reversePairs_partner P)
  have hweight : pairWeight ω (fun a b => precedingHalf leftBeforeRight
        (Equiv.sumComm _ _ a) (Equiv.sumComm _ _ b)) (Sum.elim c d) (reversePairs P) =
      (-1) ^ P.pairs.card * pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P := by
    rw [pairWeight, pairWeight, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    rw [reversePairs_pairs, Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨a | a, b | b⟩ := p <;> simp [precedingHalf_leftBeforeRight]
    rw [hω]
    ring
  rw [hterm, hweight, ← sub_smul]
  rcases Nat.even_or_odd P.pairs.card with he | ho
  · rw [if_neg (Nat.not_odd_iff_even.mpr he), he.neg_one_pow, one_mul, sub_self, zero_smul]
  · rw [if_pos ho, ho.neg_one_pow]
    congr 1
    ring

/-- The product makes `A(H)` an algebra graded by the internal degree. -/
theorem star_graded_assoc {a b : ℕ} (x y z : Space H) (hx : x ∈ degreePart H a)
    (hy : y ∈ degreePart H b) :
    star ω x y ∈ degreePart H (a + b) ∧ star ω (star ω x y) z = star ω x (star ω y z) :=
  ⟨star_mem_degreePart ω hx hy, star_assoc ω x y z⟩

/-- The connected diagrams form a Lie algebra for the bracket, which adds internal degrees. -/
theorem connected_lie {a b : ℕ} (x y z : Space H) :
    (x ∈ connectedPart H a → y ∈ connectedPart H b → bracket ω x y ∈ connectedPart H (a + b)) ∧
      (x ∈ connected H → y ∈ connected H → bracket ω x y ∈ connected H) ∧
      bracket ω x (bracket ω y z) + bracket ω y (bracket ω z x) +
        bracket ω z (bracket ω x y) = 0 :=
  ⟨bracket_mem_connectedPart ω, bracket_mem_connected ω, bracket_jacobi ω x y z⟩

/-- Gluing `r` pairs takes away `2 r` points. -/
theorem card_fixed_add {L : Type} [Fintype L] [DecidableEq L] (P : PairSet L) :
    Fintype.card {x // P.partner x = x} + 2 * P.pairs.card = Fintype.card L := by
  classical
  have h : (Finset.univ.filter fun x => ¬ P.partner x = x) =
      P.pairs.image Prod.fst ∪ P.pairs.image Prod.snd := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      P.partner_eq_self_iff]
    push Not
    constructor
    · rintro ⟨q, hq, h⟩
      by_cases h1 : q.1 = x
      · exact Or.inl ⟨q, hq, h1⟩
      · exact Or.inr ⟨q, hq, h h1⟩
    · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
      · exact ⟨q, hq, fun h' => absurd h h'⟩
      · exact ⟨q, hq, fun _ => h⟩
  have hd : Disjoint (P.pairs.image Prod.fst) (P.pairs.image Prod.snd) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro x ⟨q, hq, rfl⟩ ⟨q', hq', h'⟩
    obtain rfl := P.eq_of_common q hq q' hq' q.1 (Or.inl rfl) (Or.inr h'.symm)
    exact P.fst_ne_snd q hq h'.symm
  rw [Fintype.card_subtype, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => P.partner x = x), h,
    Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · omega
  · exact fun q hq q' hq' e => P.eq_of_common q hq q' hq' q.2 (Or.inr rfl) (Or.inr e)
  · exact fun q hq q' hq' e => P.eq_of_common q hq q' hq' q.1 (Or.inl rfl) (Or.inl e)

/-- Modulo diagrams with loops (connected, with fewer legs than a tree with as many trivalent
vertices), the bracket of two trees is the sum of their single contractions. -/
theorem bracket_trees (hω : ∀ a b, ω a b = - ω b a) {a b : ℕ}
    (D : Diagram (Fin a) (Fin (a + 2))) (hD : D.LegsOnVertices) (cD : D.Connected)
    (c : Fin (a + 2) → H) (E : Diagram (Fin b) (Fin (b + 2))) (hE : E.LegsOnVertices)
    (cE : E.Connected) (d : Fin (b + 2) → H) :
    bracket ω (ofFin D c) (ofFin E d) -
        ∑ q : Fin (a + 2) × Fin (b + 2), ω (c q.1) (d q.2) • glueTerm (Sum.elim c d)
          (PairSet.single (Sum.inl q.1) (Sum.inr q.2) Sum.inl_ne_inr) ((D.sum E).cls ℚ) ∈
      Submodule.span ℚ {x | ∃ (m : ℕ) (F : Diagram (Fin (a + b)) (Fin m)) (e : Fin m → H),
        F.Connected ∧ m < a + b + 2 ∧ x = ofFin F e} := by
  classical
  let φ : Fin (a + 2) × Fin (b + 2) → PairSet (Fin (a + 2) ⊕ Fin (b + 2)) :=
    fun q => PairSet.single (Sum.inl q.1) (Sum.inr q.2) Sum.inl_ne_inr
  have hφ : Function.Injective φ := fun q q' e => by
    have := congrArg PairSet.pairs e
    simp [φ, PairSet.single, PairSet.pairs] at this
    exact Prod.ext this.1 this.2
  have hterm : ∀ q, (if Odd (φ q).pairs.card then
      (2 * pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) (φ q)) •
        glueTerm (Sum.elim c d) (φ q) ((D.sum E).cls ℚ) else 0) =
      ω (c q.1) (d q.2) • glueTerm (Sum.elim c d) (φ q) ((D.sum E).cls ℚ) := fun q => by
    rw [if_pos (by simp [φ, PairSet.single, PairSet.pairs]), pairWeight_single]
    congr 1
    simp
  rw [bracket_eq_sum_odd ω hω D hD c E hE d, ← Finset.sum_congr rfl fun q _ => hterm q,
    ← Finset.sum_image (s := Finset.univ) (g := φ) hφ.injOn
      (f := fun P => if Odd P.pairs.card then
        (2 * pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P) •
          glueTerm (Sum.elim c d) P ((D.sum E).cls ℚ) else 0),
    ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image φ)), add_sub_cancel_right]
  refine Submodule.sum_mem _ fun P hP => ?_
  split_ifs with hodd
  swap
  · exact zero_mem _
  by_cases hw : pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P = 0
  · simp [hw]
  have hcross : ∀ p ∈ P.pairs, ∃ i j, p = (Sum.inl i, Sum.inr j) := fun p hp => by
    have := Finset.prod_ne_zero_iff.mp hw p hp
    obtain ⟨x | x, y | y⟩ := p <;> simp at this
    exact ⟨x, y, rfl⟩
  have h1 : P.pairs.card ≠ 1 := fun h => by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    obtain ⟨i, j, rfl⟩ := hcross p (by simp [hp])
    exact (Finset.mem_sdiff.mp hP).2 (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_univ _, PairSet.ext hp.symm⟩)
  obtain ⟨p, hp⟩ : P.pairs.Nonempty := Finset.card_pos.mp hodd.pos
  obtain ⟨i, j, rfl⟩ := hcross p hp
  have hG : (D.sum E).LegsOnVertices := hD.sum hE
  have hconn := connected_glue_sum hD hE cD cE P.partner_partner
    ((D.sum E).glueValid_of_involutive P.partner_partner) (P.partner_fst hp)
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hc := card_fixed_add P
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  refine ⟨_, _, _, (hconn.relabel finSumFinEquiv).relabelLegs (Fintype.equivFin _), ?_,
    glueTerm_cls _ P _ P.partner_partner (fun _ => rfl) _ hG finSumFinEquiv (Fintype.equivFin _)
      _ rfl⟩
  obtain ⟨r, hr⟩ := hodd
  omega

/-- On the colours `i⁺`, `i⁻` with the form `2 δ`, a leg `i⁺` against a leg `i⁻`, the product is the
stack, which glues some legs `i⁺` of the first diagram to legs `i⁻` of the second, each with
weight one. -/
theorem star_colourMap_eq_stackGlue {g : ℕ} (c : Fin g ⊕ Fin g → H)
    (h : ∀ i j, ω (c (Sum.inl i)) (c (Sum.inr j)) = if i = j then 2 else 0)
    (h0 : ∀ a b, (a.isRight ∨ b.isLeft) → ω (c a) (c b) = 0)
    (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    star ω (colourMap c x) (colourMap c y) = colourMap c (DiagramSpace.stackGlue x y) := by
  have hw : starWeight ω c c = DiagramSpace.stackWeight g := by
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
        simp [DiagramSpace.stackWeight, DiagramSpace.stackWeight.pair, starWeight, pairFormWeight,
          crossHalf, precedingHalf, leftBeforeRight, h, h0]
  rw [star_colourMap, hw, DiagramSpace.stackGlue_apply, colourMap_recolour]
  exact congrArg (fun e => colourMap e _) (funext fun u => by rcases u with u | u <;> rfl)

/-- With that form the bracket is the commutator of the stack. -/
theorem bracket_colourMap_eq_stackGlue {g : ℕ} (c : Fin g ⊕ Fin g → H)
    (h : ∀ i j, ω (c (Sum.inl i)) (c (Sum.inr j)) = if i = j then 2 else 0)
    (h0 : ∀ a b, (a.isRight ∨ b.isLeft) → ω (c a) (c b) = 0)
    (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    bracket ω (colourMap c x) (colourMap c y) =
      colourMap c (DiagramSpace.stackGlue x y - DiagramSpace.stackGlue y x) := by
  rw [bracket_apply, star_colourMap_eq_stackGlue ω c h h0, star_colourMap_eq_stackGlue ω c h h0,
    map_sub]

/-- Such a form exists in every genus. -/
theorem exists_stack_form (g : ℕ) :
    ∃ (ω : ((Fin g ⊕ Fin g) → ℚ) →ₗ[ℚ] ((Fin g ⊕ Fin g) → ℚ) →ₗ[ℚ] ℚ),
      (∀ i j, ω (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1) = if i = j then 2 else 0) ∧
      ∀ a b : Fin g ⊕ Fin g, (a.isRight ∨ b.isLeft) → ω (Pi.single a 1) (Pi.single b 1) = 0 := by
  refine ⟨LinearMap.mk₂ ℚ (fun v w => ∑ i, 2 * v (Sum.inl i) * w (Sum.inr i))
    (fun v v' w => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun r v w => by simp [Finset.mul_sum, mul_assoc, mul_left_comm])
    (fun v w w' => by simp [mul_add, Finset.sum_add_distrib])
    (fun r v w => by simp [Finset.mul_sum, mul_left_comm]), fun i j => ?_, fun a b hab => ?_⟩
  · simp [Pi.single_apply, eq_comm]
  · rcases a with a | a <;> rcases b with b | b <;> simp [Pi.single_apply] at hab ⊢

/-- In numbers: in genus three the legless part of the bracket of two tripods with dual colours
is `3 / 2`: three pairs of legs are glued at once. -/
theorem full_probe :
    so3Weight (0 : Fin 3 → (Fin 6 → ℚ) →ₗ[ℚ] ℚ) (bracket sixForm
      (ofFin tripod fun i => Pi.single (Fin.castAdd 3 i) 1)
      (ofFin tripod fun i => Pi.single (Fin.natAdd 3 i) 1)) = 3 / 2 :=
  bracket_tripod_full sixForm _ _
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [sixForm, Pi.single_apply])
    fun a b => by simp only [sixForm, LinearMap.mk₂_apply]; ring

end FiniteTypeFoundations.SymplecticJacobi.ProductSanity

end
