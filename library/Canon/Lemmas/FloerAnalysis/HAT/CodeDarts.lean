/-
The dart map of a cell code and the Euler count of a set of its faces.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Classify
import Canon.Lemmas.HeegaardFloer.MirrorCode

/-!
# The dart map of a cell code

The ends of a cell code are darts: a quarter turn adds one to the number of an end, and `edge`
takes an end to the other end of its arc.  The next corner of a dart is the next corner of the
code.  A domain of the code between two generators is then a domain of a nice dart map, and for a
union of bigons and squares the Euler count in the definition of an embedded disc is a count of
bigons and of vertices with one corner.

## Main results

* `FloerAnalysis.CodeDarts.isNiceDomain`: non-negative domains of a nice code, on darts.
* `FloerAnalysis.CodeDarts.euler_eq_iff`: the Euler count.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- The family of an end: whether it lies on an upper circle. -/
def endColour (d : Fin m × ZMod 4) : Bool :=
  decide (d.2 = 1 ∨ d.2 = 3)

/-- What the ends and circles of a code satisfy: `edge` is an involution without fixed points, an
arc stays on one circle, and its successive arcs reach every crossing of a circle. -/
structure IsDartCode (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g) :
    Prop where
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The two ends of an arc differ. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- The two ends of an arc belong to one family. -/
  colour_edge : ∀ d, endColour (edge d) = endColour d
  /-- The two ends of an arc lie on one circle. -/
  circ_edge : ∀ d, circ ((edge d).1, endColour d) = circ (d.1, endColour d)
  /-- Going straight on along a circle reaches each of its crossings. -/
  exists_iterate : ∀ (d : Fin m × ZMod 4) (q : Fin m),
    circ (q, endColour d) = circ (d.1, endColour d) →
      ∃ k : ℕ, ((fun e => ((edge e).1, (edge e).2 + 2))^[k] d).1 = q

variable (hc : IsDartCode edge circ)

/-- The dart map of a code. -/
def codeMap : DartMap (Fin m × ZMod 4) where
  rot := (Equiv.refl (Fin m)).prodCongr (Equiv.addRight (1 : ZMod 4))
  flip := Function.Involutive.toPerm edge hc.edge_edge
  colour := endColour
  rot_four d := Prod.ext rfl (by
    have : ∀ j : ZMod 4, j + 1 + 1 + 1 + 1 = j := by decide
    exact this d.2)
  rot_rot_ne d e := by
    have : ∀ j : ZMod 4, j + 1 + 1 ≠ j := by decide
    exact this d.2 (congrArg Prod.snd e)
  flip_flip := hc.edge_edge
  flip_ne := hc.edge_ne
  colour_rot d := by
    have : ∀ j : ZMod 4, decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
    exact this d.2
  colour_flip := hc.colour_edge

theorem codeMap_rot (d : Fin m × ZMod 4) : (codeMap hc).rot d = (d.1, d.2 + 1) := rfl

theorem codeMap_flip (d : Fin m × ZMod 4) : (codeMap hc).flip d = edge d := rfl

theorem codeMap_rot_rot (d : Fin m × ZMod 4) :
    (codeMap hc).rot ((codeMap hc).rot d) = (d.1, d.2 + 2) :=
  Prod.ext rfl (by simp only [codeMap_rot]; ring)

theorem codeMap_rot_rot_rot (d : Fin m × ZMod 4) :
    (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot d)) = (d.1, d.2 + 3) :=
  Prod.ext rfl (by simp only [codeMap_rot]; ring)

/-- The next corner of a dart is the next corner of the code. -/
theorem codeMap_next (d : Fin m × ZMod 4) : (codeMap hc).next d = faceNext edge d := by
  rw [DartMap.next_apply, codeMap_rot_rot_rot, codeMap_flip]
  refine Prod.ext rfl ?_
  show (edge d).2 + 3 = (edge d).2 - 1
  have : ∀ j : ZMod 4, j + 3 = j - 1 := by decide
  exact this _

/-- The next dart along a circle. -/
theorem codeMap_east (d : Fin m × ZMod 4) :
    (codeMap hc).east d = ((edge d).1, (edge d).2 + 2) := by
  rw [DartMap.east_apply, codeMap_rot_rot, codeMap_flip]

/-- The darts at a vertex are those at the same crossing. -/
theorem atVertex_iff (d e : Fin m × ZMod 4) : (codeMap hc).AtVertex d e ↔ e.1 = d.1 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> rfl
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, e = (d.1, d.2 + j) := ⟨e.2 - d.2, Prod.ext h (by simp)⟩
    have : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases this j with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp [hj])
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl (by rw [codeMap_rot_rot, hj])))
    · exact Or.inr (Or.inr (Or.inr (by rw [codeMap_rot_rot_rot, hj])))

/-- Going straight on stays on the circle. -/
theorem circ_east (d : Fin m × ZMod 4) :
    circ (((codeMap hc).east d).1, endColour d) = circ (d.1, endColour d) := by
  rw [codeMap_east]
  exact hc.circ_edge d

/-- Going across stays on the circle of the neighbouring end. -/
theorem circ_north (d : Fin m × ZMod 4) :
    circ (((codeMap hc).north d).1, !endColour d) = circ (d.1, !endColour d) := by
  have h := hc.circ_edge ((codeMap hc).rot d)
  have hcol : endColour ((codeMap hc).rot d) = !endColour d := (codeMap hc).colour_rot d
  rw [hcol] at h
  exact h

/-- Going straight on repeatedly stays on the circle. -/
theorem circ_east_iterate (d : Fin m × ZMod 4) (k : ℕ) :
    circ (((codeMap hc).east^[k] d).1, endColour d) = circ (d.1, endColour d) ∧
      endColour ((codeMap hc).east^[k] d) = endColour d := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    refine ⟨?_, ((codeMap hc).colour_east _).trans ih.2⟩
    have h := circ_east hc ((codeMap hc).east^[k] d)
    rw [ih.2] at h
    exact h.trans ih.1

/-- Two crossings of a generator on one circle are equal. -/
theorem eq_of_circ_eq {x : Finset (Fin m)} (hx : IsGenerator circ x) {s : Bool} {p q : Fin m}
    (hp : p ∈ x) (hq : q ∈ x) (h : circ (q, s) = circ (p, s)) : q = p := by
  obtain ⟨r, hr⟩ := card_eq_one.1 (hx s (circ (p, s)))
  have hp' : p ∈ ({r} : Finset (Fin m)) := hr ▸ mem_filter.2 ⟨hp, rfl⟩
  have hq' : q ∈ ({r} : Finset (Fin m)) := hr ▸ mem_filter.2 ⟨hq, h⟩
  rw [mem_singleton] at hp' hq'
  rw [hp', hq']

/-- The defect of a domain of a code at an end is, up to sign, its defect at the crossing. -/
theorem defect_eq (D : Fin m × ZMod 4 → ℤ) (p : Fin m) (j : ZMod 4) :
    D (p, j) + D (p, j + 2) - D (p, j + 1) - D (p, j + 3) =
        D (p, 1) + D (p, 3) - D (p, 0) - D (p, 2) ∨
      D (p, j) + D (p, j + 2) - D (p, j + 1) - D (p, j + 3) =
        -(D (p, 1) + D (p, 3) - D (p, 0) - D (p, 2)) := by
  have : ∀ j : ZMod 4, (j = 1 ∧ j + 2 = 3 ∧ j + 1 = 2 ∧ j + 3 = 0) ∨
      (j = 3 ∧ j + 2 = 1 ∧ j + 1 = 0 ∧ j + 3 = 2) ∨ (j = 0 ∧ j + 2 = 2 ∧ j + 1 = 1 ∧ j + 3 = 3) ∨
      (j = 2 ∧ j + 2 = 0 ∧ j + 1 = 3 ∧ j + 3 = 1) := by decide
  rcases this j with ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ <;>
    rw [a, b, c]
  exacts [Or.inl (by ring), Or.inl (by ring), Or.inr (by ring), Or.inr (by ring)]

/-- A domain of a code is balanced at an end whose crossing is in both or in neither tuple, and
has defect one otherwise. -/
theorem balanced_and_defect {D : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)}
    (hD : HeegaardFloer.IsDomain edge P D x y) (d : Fin m × ZMod 4) :
    ((d.1 ∈ x ↔ d.1 ∈ y) → (codeMap hc).Balanced D d) ∧
      (¬ (d.1 ∈ x ↔ d.1 ∈ y) →
        D d + D ((codeMap hc).rot ((codeMap hc).rot d)) - D ((codeMap hc).rot d) -
              D ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot d))) = 1 ∨
          D d + D ((codeMap hc).rot ((codeMap hc).rot d)) - D ((codeMap hc).rot d) -
              D ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot d))) = -1) := by
  obtain ⟨p, j⟩ := d
  have h := hD.2.2 p
  rw [DartMap.Balanced, codeMap_rot_rot_rot, codeMap_rot_rot, codeMap_rot]
  rcases defect_eq D p j with e | e <;> by_cases hx : p ∈ x <;> by_cases hy : p ∈ y <;>
    refine ⟨fun hiff => ?_, fun hiff => ?_⟩ <;>
    simp [hx, hy] at h hiff ⊢ <;>
    omega

/-- The boundary circuit through a corner has as many corners as its period. -/
theorem card_faceOf (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    (faceOf edge d).card = minimalPeriod (faceNext edge) d := by
  have h : faceOf edge d = (Finset.range (minimalPeriod (faceNext edge) d)).image
      fun n => (faceNext edge)^[n] d := by
    ext e
    rw [mem_faceOf_iff hedge, Finset.mem_image]
    refine ⟨fun ⟨n, hn⟩ => ⟨n % minimalPeriod (faceNext edge) d, ?_, ?_⟩,
      fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
    · exact Finset.mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
        ((faceNext_injective hedge).mem_periodicPts d)))
    · rw [iterate_mod_minimalPeriod_eq, hn]
  rw [h, card_image_of_injOn, card_range]
  simpa using iterate_injOn_Iio_minimalPeriod (f := faceNext edge) (x := d)

/-- The circuits through the corners of one circuit are that circuit. -/
theorem faceOf_eq_of_mem (hedge : ∀ d, edge (edge d) = d) {d e : Fin m × ZMod 4}
    (he : e ∈ faceOf edge d) : faceOf edge e = faceOf edge d := by
  have key : ∀ {d e}, e ∈ faceOf edge d → faceOf edge e ⊆ faceOf edge d := by
    intro d e he f hf
    obtain ⟨k, rfl⟩ := (mem_faceOf_iff hedge).1 hf
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 he
    exact (mem_faceOf_iff hedge).2 ⟨k + n, by rw [iterate_add_apply]⟩
  exact (key he).antisymm (key ((mem_faceOf_comm hedge).1 he))

theorem mem_faceOf_self (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    d ∈ faceOf edge d :=
  (mem_faceOf_iff hedge).2 ⟨0, rfl⟩

include hc in
/-- No region has one corner, so a circuit of at most two corners is a bigon. -/
theorem next_next_iff (d : Fin m × ZMod 4) :
    faceNext edge (faceNext edge d) = d ↔ (faceOf edge d).card = 2 := by
  rw [card_faceOf hc.edge_edge]
  have h1 : minimalPeriod (faceNext edge) d ≠ 1 := fun h => by
    have e : faceNext edge d = d := minimalPeriod_eq_one_iff_isFixedPt.1 h
    have := congrArg (codeMap hc).colour e
    rw [← codeMap_next hc, DartMap.colour_next] at this
    simp at this
  constructor
  · intro h
    have h2 : minimalPeriod (faceNext edge) d ∣ 2 :=
      (show IsPeriodicPt (faceNext edge) 2 d from h).minimalPeriod_dvd
    exact ((Nat.dvd_prime Nat.prime_two).1 h2).resolve_left h1
  · intro h
    have := isPeriodicPt_minimalPeriod (faceNext edge) d
    rw [h] at this
    exact this

include hc in
/-- Off the basepoint the corners of a nice code are corners of squares or of bigons. -/
theorem isSquareAt_or_next_next (hnice : HasBigonSquareFaces edge P) {d : Fin m × ZMod 4}
    (hd : d ∉ P) :
    (codeMap hc).IsSquareAt d ∨ (codeMap hc).next ((codeMap hc).next d) = d := by
  simp only [DartMap.IsSquareAt, codeMap_next]
  rcases hnice d hd with h | h
  · exact Or.inr ((next_next_iff hc d).2 h)
  · refine Or.inl ⟨?_, fun e => by rw [(next_next_iff hc d).1 e] at h; omega⟩
    have := isPeriodicPt_minimalPeriod (faceNext edge) d
    rw [← card_faceOf hc.edge_edge, h] at this
    exact this

variable {x y : Finset (Fin m)} {D : Fin m × ZMod 4 → ℤ}

/-- **A non-negative domain of a nice code is a nice domain on darts**, when jumps along one
family alone force a domain to vanish. -/
theorem isNiceDomain (hnice : HasBigonSquareFaces edge P) (hx : IsGenerator circ x)
    (hy : IsGenerator circ y)
    (hjump : ∀ (e : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, endColour d = e → f (edge d) = f d) → f = 0)
    (hD : HeegaardFloer.IsDomain edge P D x y) (hnn : ∀ d, 0 ≤ D d) :
    DartMap.IsNiceDomain (codeMap hc) (· ∈ P) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D where
  faceConstant d := by rw [codeMap_next, hD.1]
  nonneg := hnn
  zero_of_marked := hD.2.1
  nice d hd := isSquareAt_or_next_next hc hnice hd
  eq_zero_of_no_jump e f hf hP he := by
    refine hjump e f (fun d => ?_) hP he
    rw [← codeMap_next hc]
    exact hf d
  fst_rot _ := Iff.rfl
  snd_rot _ := Iff.rfl
  fst_line d := by
    obtain ⟨q, hq⟩ := card_eq_one.1 (hx (endColour d) (circ (d.1, endColour d)))
    obtain ⟨hqx, hqc⟩ := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
    obtain ⟨k, hk⟩ := hc.exists_iterate d q hqc
    refine ⟨k, ?_⟩
    rw [show ((codeMap hc).east : _ → _) = fun e => ((edge e).1, (edge e).2 + 2) from
      funext (codeMap_east hc), hk]
    exact hqx
  snd_line d := by
    obtain ⟨q, hq⟩ := card_eq_one.1 (hy (endColour d) (circ (d.1, endColour d)))
    obtain ⟨hqy, hqc⟩ := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
    obtain ⟨k, hk⟩ := hc.exists_iterate d q hqc
    refine ⟨k, ?_⟩
    rw [show ((codeMap hc).east : _ → _) = fun e => ((edge e).1, (edge e).2 + 2) from
      funext (codeMap_east hc), hk]
    exact hqy
  fst_unique d k hd hk :=
    (atVertex_iff hc _ _).2 (eq_of_circ_eq hx hd hk (circ_east_iterate hc d k).1)
  snd_unique d k hd hk :=
    (atVertex_iff hc _ _).2 (eq_of_circ_eq hy hd hk (circ_east_iterate hc d k).1)
  balanced d h := (balanced_and_defect hc hD d).1 h
  defect d h := (balanced_and_defect hc hD d).2 h

/-! ### The Euler count -/

theorem card_filter_prod (Q : Fin m × ZMod 4 → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ p, (univ.filter fun j => Q (p, j)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun p _ => (card_filter _ _).symm

include hc in
/-- In a union of bigons and squares four times the number of faces is the number of corners plus
the number of bigon corners, and the latter is even. -/
theorem four_mul_card_faces {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (hsize : ∀ d ∈ S, (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4) :
    4 * (S.image (faceOf edge)).card =
        S.card + (S.filter fun d => faceNext edge (faceNext edge d) = d).card ∧
      Even (S.filter fun d => faceNext edge (faceNext edge d) = d).card := by
  have hclosed : ∀ d ∈ S, faceOf edge d ⊆ S := by
    intro d hd e he
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff hc.edge_edge).1 he
    induction n with
    | zero => exact hd
    | succ n ih =>
      rw [iterate_succ_apply', hS]
      exact ih ((mem_faceOf_iff hc.edge_edge).2 ⟨n, rfl⟩)
  have hfib : ∀ Φ ∈ S.image (faceOf edge), S.filter (fun d => faceOf edge d = Φ) = Φ := by
    intro Φ hΦ
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hΦ
    ext e
    rw [mem_filter]
    exact ⟨fun h => h.2 ▸ mem_faceOf_self hc.edge_edge e,
      fun h => ⟨hclosed d hd h, faceOf_eq_of_mem hc.edge_edge h⟩⟩
  have hsum : ∀ u : ℕ → ℕ, ∑ d ∈ S, u (faceOf edge d).card =
      ∑ Φ ∈ S.image (faceOf edge), Φ.card * u Φ.card := fun u => by
    rw [← sum_fiberwise_of_maps_to fun d hd => mem_image_of_mem (faceOf edge) hd]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], hfib Φ hΦ, sum_const, smul_eq_mul]
  have hB : (S.filter fun d => faceNext edge (faceNext edge d) = d).card =
      ∑ d ∈ S, if (faceOf edge d).card = 2 then 1 else 0 := by
    rw [card_filter]
    exact sum_congr rfl fun d _ => by simp only [next_next_iff hc]
  rw [hB, card_eq_sum_ones S]
  constructor
  · rw [← sum_add_distrib, hsum fun c => 1 + if c = 2 then 1 else 0,
      card_eq_sum_ones (S.image (faceOf edge)), mul_sum]
    refine sum_congr rfl fun Φ hΦ => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hΦ
    rcases hsize d hd with h | h <;> simp [h]
  · rw [hsum fun c => if c = 2 then 1 else 0]
    refine Finset.even_sum _ fun Φ _ => ?_
    split_ifs with h <;> simp [h]

/-- The Euler count at one crossing, without opposite pairs and triples of corners. -/
theorem ends_count : ∀ T : Finset (ZMod 4), T.card ≠ 3 →
    (∀ j, j ∈ T → j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) →
    4 * (if T.Nonempty then 1 else 0) + T.card =
      2 * (univ.filter fun j => j ∈ T ∨ j - 1 ∈ T).card + if T.card = 1 then 1 else 0 := by
  decide

include hc in
/-- **The Euler count.**  For a union `S` of bigons and squares without opposite pairs and triples
of corners at a crossing, twice the number of crossings and of faces is two plus the number of ends
exactly when the bigon corners and the crossings with one corner are four together. -/
theorem euler_eq_iff {S : Finset (Fin m × ZMod 4)} (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (hsize : ∀ d ∈ S, (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4)
    (h3 : ∀ p, cornerCount S p ≠ 3)
    (hopp : ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    2 * (S.image Prod.fst).card + 2 * (S.image (faceOf edge)).card =
        2 + (univ.filter fun d : Fin m × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card ↔
      (S.filter fun d => faceNext edge (faceNext edge d) = d).card +
        (univ.filter fun p => cornerCount S p = 1).card = 4 := by
  obtain ⟨hF, -⟩ := four_mul_card_faces hc hS hsize
  have hV : (S.image Prod.fst).card =
      ∑ p, if (univ.filter fun j => (p, j) ∈ S).Nonempty then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext p
    simp [Finset.Nonempty, mem_image]
  have hcard : S.card = ∑ p, cornerCount S p := by
    conv_lhs => rw [← Finset.filter_univ_mem S, card_filter_prod]
    rfl
  have hkey : 4 * (S.image Prod.fst).card + S.card =
      2 * (univ.filter fun d : Fin m × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card +
        (univ.filter fun p => cornerCount S p = 1).card := by
    rw [hV, hcard, card_filter_prod, card_filter, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have := ends_count (univ.filter fun j => (p, j) ∈ S) (h3 p) fun j => by simpa using hopp p j
    simp only [cornerCount, mem_filter, mem_univ, true_and] at *
    convert this using 3
    congr 1
  omega

end FloerAnalysis.CodeDarts
