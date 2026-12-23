import Canon.FiniteTypeFoundations.SymplecticJacobi
import Canon.Jacobi.Contract
import Canon.Lemmas.LMO.GlueGraft

/-!
# The inverse of the symmetrisation of symplectic Jacobi diagrams

The formula of the inverse of the symmetrisation `χ`: the weighted sum over all sets of disjoint
ordered pairs of points, each point before its partner, of the graphs in which these pairs are
glued.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.PairSet L`: sets of disjoint ordered pairs of points.
* `FiniteTypeFoundations.SymplecticJacobi.Space.chiInverse ω r c`: the formula of `χ⁻¹`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

variable {L M : Type}

/-- A set of ordered pairs of distinct points, no two of which have a point in common: a partial
matching of the points together with an order in each matched pair. -/
def PairSet (L : Type) : Type :=
  {s : Finset (L × L) // (∀ p ∈ s, p.1 ≠ p.2) ∧
    ∀ p ∈ s, ∀ q ∈ s, ∀ x : L, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q}

namespace PairSet

/-- The pairs of a set of disjoint pairs. -/
abbrev pairs (P : PairSet L) : Finset (L × L) := P.1

@[simp]
theorem pairs_mk (s : Finset (L × L)) (h) : pairs (⟨s, h⟩ : PairSet L) = s := rfl

theorem fst_ne_snd (P : PairSet L) : ∀ p ∈ P.pairs, p.1 ≠ p.2 := P.2.1

theorem eq_of_common (P : PairSet L) : ∀ p ∈ P.pairs, ∀ q ∈ P.pairs, ∀ x : L,
    (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q := P.2.2

@[ext]
theorem ext {P Q : PairSet L} (h : P.pairs = Q.pairs) : P = Q := Subtype.ext h

/-- A finite set has finitely many sets of disjoint ordered pairs. -/
instance [Finite L] : Fintype (PairSet L) :=
  haveI := Fintype.ofFinite L
  Fintype.ofFinite {s : Finset (L × L) // _}

variable (P : PairSet L)

open Classical in
/-- The point with which a point is paired, or the point itself if it is in no pair. -/
def partner (l : L) : L :=
  if h : ∃ p ∈ P.pairs, p.1 = l then h.choose.2
  else if h : ∃ p ∈ P.pairs, p.2 = l then h.choose.1 else l

theorem partner_fst {p : L × L} (hp : p ∈ P.pairs) : P.partner p.1 = p.2 := by
  have h : ∃ q ∈ P.pairs, q.1 = p.1 := ⟨p, hp, rfl⟩
  rw [partner, dif_pos h]
  rw [P.eq_of_common _ h.choose_spec.1 p hp p.1 (Or.inl h.choose_spec.2.symm) (Or.inl rfl)]

theorem partner_snd {p : L × L} (hp : p ∈ P.pairs) : P.partner p.2 = p.1 := by
  have h' : ¬ ∃ q ∈ P.pairs, q.1 = p.2 := fun ⟨q, hq, hq'⟩ => by
    obtain rfl := P.eq_of_common q hq p hp p.2 (Or.inl hq'.symm) (Or.inr rfl)
    exact P.fst_ne_snd q hq hq'
  have h : ∃ q ∈ P.pairs, q.2 = p.2 := ⟨p, hp, rfl⟩
  rw [partner, dif_neg h', dif_pos h]
  rw [P.eq_of_common _ h.choose_spec.1 p hp p.2 (Or.inr h.choose_spec.2.symm) (Or.inr rfl)]

theorem partner_of_notMem {l : L} (h : ∀ p ∈ P.pairs, p.1 ≠ l ∧ p.2 ≠ l) : P.partner l = l := by
  rw [partner, dif_neg (fun ⟨p, hp, e⟩ => (h p hp).1 e), dif_neg (fun ⟨p, hp, e⟩ => (h p hp).2 e)]

theorem cases_point (l : L) :
    (∃ p ∈ P.pairs, p.1 = l ∨ p.2 = l) ∨ ∀ p ∈ P.pairs, p.1 ≠ l ∧ p.2 ≠ l := by
  by_cases h : ∃ p ∈ P.pairs, p.1 = l ∨ p.2 = l
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

theorem partner_eq_self_iff {l : L} : P.partner l = l ↔ ∀ p ∈ P.pairs, p.1 ≠ l ∧ p.2 ≠ l := by
  refine ⟨fun h p hp => ⟨fun e => ?_, fun e => ?_⟩, P.partner_of_notMem⟩
  · subst e
    rw [P.partner_fst hp] at h
    exact P.fst_ne_snd p hp h.symm
  · subst e
    rw [P.partner_snd hp] at h
    exact P.fst_ne_snd p hp h

theorem partner_partner (l : L) : P.partner (P.partner l) = l := by
  rcases P.cases_point l with ⟨p, hp, rfl | rfl⟩ | h
  · rw [P.partner_fst hp, P.partner_snd hp]
  · rw [P.partner_snd hp, P.partner_fst hp]
  · rw [P.partner_of_notMem h, P.partner_of_notMem h]

/-- The image of a set of disjoint pairs under a bijection of the points. -/
def mapFun (e : L ≃ M) (P : PairSet L) : PairSet M :=
  ⟨P.pairs.map (e.prodCongr e).toEmbedding, fun p hp => by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    exact e.injective.ne (P.fst_ne_snd p₀ hp₀), fun p hp q hq x hxp hxq => by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨x₀, rfl⟩ := e.surjective x
    exact congrArg _ (P.eq_of_common p₀ hp₀ q₀ hq₀ x₀
      (hxp.imp (fun h => e.injective h) fun h => e.injective h)
      (hxq.imp (fun h => e.injective h) fun h => e.injective h))⟩

/-- The bijection of the sets of disjoint pairs given by a bijection of the points. -/
def map (e : L ≃ M) : PairSet L ≃ PairSet M where
  toFun := mapFun e
  invFun := mapFun e.symm
  left_inv P := PairSet.ext <| Finset.ext fun p => by
    simp [mapFun, pairs, Prod.map]
  right_inv P := PairSet.ext <| Finset.ext fun p => by
    simp [mapFun, pairs, Prod.map]

theorem map_val (e : L ≃ M) : (map e P).pairs = P.pairs.map (e.prodCongr e).toEmbedding := rfl

theorem map_partner (e : L ≃ M) (l : L) : (map e P).partner (e l) = e (P.partner l) := by
  rcases P.cases_point l with ⟨p, hp, rfl | rfl⟩ | h
  · rw [P.partner_fst hp]
    exact (map e P).partner_fst (p := (e p.1, e p.2))
      (Finset.mem_map_of_mem (e.prodCongr e).toEmbedding hp)
  · rw [P.partner_snd hp]
    exact (map e P).partner_snd (p := (e p.1, e p.2))
      (Finset.mem_map_of_mem (e.prodCongr e).toEmbedding hp)
  · rw [P.partner_of_notMem h, partner_of_notMem]
    intro q hq
    rw [map_val] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨fun he => (h p hp).1 (e.injective he), fun he => (h p hp).2 (e.injective he)⟩

end PairSet

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The weight of a set of disjoint pairs: the product over its pairs `(a, b)` of the coefficient
`k a b` and of the value of the form on the colours of `a` and `b`. -/
def pairWeight (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H) (P : PairSet L) : ℚ :=
  ∏ p ∈ P.pairs, k p.1 p.2 * ω (c p.1) (c p.2)

variable [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The term of a set of disjoint pairs: the combination of graphs in which the two legs of each
pair are glued, the other legs keeping their colours. -/
def glueTerm (c : L → H) (P : PairSet L) : Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  (ofSpace fun l : {l // P.partner l = l} => c l.1).comp
    (Jacobi.Space.contract ℚ 0 P.partner P.partner_partner)

/-- The weighted sum of all ways of gluing some of the points in ordered pairs: a pair `(a, b)`
counts `k a b * ω (c a) (c b)`. A gluing that closes a circle without vertices counts zero; none
occurs in a graph without strut. -/
def contraction (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H) :
    Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  ∑ P : PairSet L, pairWeight ω k c P • glueTerm c P

theorem glueTerm_relabelLegs (c : M → H) (e : L ≃ M) (P : PairSet L)
    (x : Jacobi.Space ℚ L) :
    glueTerm c (PairSet.map e P) (Jacobi.Space.relabelLegs ℚ e x) = glueTerm (c ∘ e) P x := by
  rw [glueTerm, LinearMap.comp_apply,
    Jacobi.Space.contract_relabelLegs ℚ 0 e P.partner_partner (PairSet.map e P).partner_partner
      (P.map_partner e), ofSpace_relabelLegs]
  rfl

/-- The weighted sum of gluings does not depend on the names of the points. -/
theorem contraction_relabelLegs (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : M → M → ℚ) (c : M → H)
    (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    contraction ω k c (Jacobi.Space.relabelLegs ℚ e x) =
      contraction ω (fun a b => k (e a) (e b)) (c ∘ e) x := by
  simp only [contraction, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← (PairSet.map e).sum_comp]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [glueTerm_relabelLegs]
  congr 1
  simp [pairWeight, PairSet.map_val]

omit [Fintype L] in
theorem pairWeight_update (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H)
    (P : PairSet L) (l : L) :
    (P.partner l = l → ∀ a, pairWeight ω k (Function.update c l a) P = pairWeight ω k c P) ∧
    (P.partner l ≠ l → ∃ f : H →ₗ[ℚ] ℚ,
      ∀ a, pairWeight ω k (Function.update c l a) P = f a) := by
  constructor
  · intro h a
    rw [P.partner_eq_self_iff] at h
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Function.update_of_ne (h p hp).1, Function.update_of_ne (h p hp).2]
  · intro h
    obtain ⟨p, hp, hpl⟩ : ∃ p ∈ P.pairs, p.1 = l ∨ p.2 = l := by
      by_contra hne
      push Not at hne
      exact h (P.partner_of_notMem hne)
    have hrest : ∀ a, ∀ q ∈ P.pairs.erase p,
        k q.1 q.2 * ω (Function.update c l a q.1) (Function.update c l a q.2) =
          k q.1 q.2 * ω (c q.1) (c q.2) := by
      intro a q hq
      obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq
      rw [Function.update_of_ne, Function.update_of_ne]
      · exact fun e => hqp (P.eq_of_common q hq p hp l (Or.inr e.symm) (hpl.imp Eq.symm Eq.symm))
      · exact fun e => hqp (P.eq_of_common q hq p hp l (Or.inl e.symm) (hpl.imp Eq.symm Eq.symm))
    have hsplit : ∀ a, pairWeight ω k (Function.update c l a) P =
        k p.1 p.2 * ω (Function.update c l a p.1) (Function.update c l a p.2) *
          ∏ q ∈ P.pairs.erase p, k q.1 q.2 * ω (c q.1) (c q.2) := by
      intro a
      rw [pairWeight, ← Finset.mul_prod_erase _ _ hp, Finset.prod_congr rfl (hrest a)]
    rcases hpl with rfl | rfl
    · refine ⟨(k p.1 p.2 * ∏ q ∈ P.pairs.erase p, k q.1 q.2 * ω (c q.1) (c q.2)) •
        ω.flip (c p.2), fun a => ?_⟩
      rw [hsplit, Function.update_self, Function.update_of_ne (Ne.symm (P.fst_ne_snd p hp))]
      simp only [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
      ring
    · refine ⟨(k p.1 p.2 * ∏ q ∈ P.pairs.erase p, k q.1 q.2 * ω (c q.1) (c q.2)) •
        ω (c p.1), fun a => ?_⟩
      rw [hsplit, Function.update_self, Function.update_of_ne (P.fst_ne_snd p hp)]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      ring

theorem glueTerm_update_of_ne (c : L → H) {P : PairSet L} {l : L} (h : P.partner l ≠ l) (a : H) :
    glueTerm (Function.update c l a) P = glueTerm c P := by
  rw [glueTerm, glueTerm]
  congr 2
  funext x
  refine Function.update_of_ne (fun e => h ?_) _ _
  rw [← e]
  exact x.2

theorem glueTerm_update_of_eq (c : L → H) {P : PairSet L} {l : L} (h : P.partner l = l) (a : H) :
    glueTerm (Function.update c l a) P =
      (ofSpace (Function.update (fun x : {x // P.partner x = x} => c x.1) ⟨l, h⟩ a)).comp
        (Jacobi.Space.contract ℚ 0 P.partner P.partner_partner) := by
  rw [glueTerm]
  congr 2
  funext x
  by_cases hx : x = ⟨l, h⟩
  · subst hx
    simp
  · rw [Function.update_of_ne hx, Function.update_of_ne fun e => hx (Subtype.ext e)]

/-- The weighted sum of gluings is linear in the colour of each point. -/
theorem exists_linearMap_contraction_update (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ)
    (c : L → H) (l : L) (x : Jacobi.Space ℚ L) :
    (∀ a b, contraction ω k (Function.update c l (a + b)) x =
      contraction ω k (Function.update c l a) x + contraction ω k (Function.update c l b) x) ∧
    ∀ (r : ℚ) a, contraction ω k (Function.update c l (r • a)) x =
      r • contraction ω k (Function.update c l a) x := by
  simp only [contraction, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  constructor
  · refine fun a b => Finset.sum_congr rfl fun P _ => ?_
    by_cases h : P.partner l = l
    · simp only [(pairWeight_update ω k c P l).1 h, glueTerm_update_of_eq c h,
        ofSpace_update_add, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
    · obtain ⟨f, hf⟩ := (pairWeight_update ω k c P l).2 h
      simp only [hf, glueTerm_update_of_ne c h, map_add, add_smul]
  · refine fun r a => Finset.sum_congr rfl fun P _ => ?_
    by_cases h : P.partner l = l
    · simp only [(pairWeight_update ω k c P l).1 h, glueTerm_update_of_eq c h,
        ofSpace_update_smul, LinearMap.comp_apply, LinearMap.smul_apply, smul_comm r]
    · obtain ⟨f, hf⟩ := (pairWeight_update ω k c P l).2 h
      simp only [hf, glueTerm_update_of_ne c h, map_smul, smul_eq_mul, mul_smul]

open Classical in
/-- The coefficient `1/2` on the pairs whose first point precedes the second in the relation `r`,
zero on the others. -/
def precedingHalf (r : L → L → Prop) (a b : L) : ℚ := if r a b then 1 / 2 else 0

omit [Fintype L] [DecidableEq L] in
theorem precedingHalf_of {r : L → L → Prop} {a b : L} (h : r a b) :
    precedingHalf r a b = 1 / 2 := if_pos h

omit [Fintype L] [DecidableEq L] in
theorem precedingHalf_of_not {r : L → L → Prop} {a b : L} (h : ¬ r a b) :
    precedingHalf r a b = 0 := if_neg h

/-- The inverse `χ⁻¹` of the symmetrisation, on the graphs on a finite set of points with a colour
`c a` at each point `a` and the points put in order by `r`: a graph with a strut component goes to
zero, and any other graph to the sum, over all sets of disjoint pairs `(a, b)` with `r a b`, of the
product over the pairs of `(1/2) ω (c a) (c b)` times the class in `A(H)` of the graph in which
each pair is glued, the other points keeping their colours and losing their order.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, Prop. 3.1, χ⁻¹(D) = Σ over pairings 2^(-p) ∏ ω(c(v_i), c(v_j)) · D_(v_i = v_j), i < j in the order
Convention: `r` is a strict total order in the source; it may be any relation here, as for a partial order whose unrelated pairs have colours orthogonal for `ω`. -/
def chiInverse (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (r : L → L → Prop) (c : L → H) :
    Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  (contraction ω (precedingHalf r) c).comp strutFree

/-- The value on a graph without strut component. -/
theorem chiInverse_cls (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (r : L → L → Prop) (c : L → H) {V : Type}
    [Fintype V] (D : Diagram V L) (hD : D.LegsOnVertices) :
    chiInverse ω r c (D.cls ℚ) = contraction ω (precedingHalf r) c (D.cls ℚ) := by
  have h : (D.relabel (Fintype.equivFin V)).LegsOnVertices :=
    (legsOnVertices_map_iff D _ _).mpr hD
  rw [chiInverse, LinearMap.comp_apply, Diagram.cls, strutFree_of, if_pos h]

/-- The value does not depend on the names of the points. -/
theorem chiInverse_relabelLegs (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (r : M → M → Prop) (c : M → H)
    (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    chiInverse ω r c (Jacobi.Space.relabelLegs ℚ e x) =
      chiInverse ω (fun a b => r (e a) (e b)) (c ∘ e) x := by
  rw [chiInverse, LinearMap.comp_apply, strutFree_relabelLegs, contraction_relabelLegs]
  rfl

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
