import Canon.CobordismSingularities.Collar.Proofs.Product
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# The algebra of products with links

Sequences placed in selected coordinates add and restrict coordinate by coordinate, and so the
product of the graph of a bordism with the graph of a link commutes with the structure maps of
the bordisms (changes of the parameter, cuts, unions); a sum of placed sequences determines its
summands, and the times of a vector its frame vector.

## Main results

* `CobordismSingularities.Collar.linkProduct_preimage`, `linkProduct_inter`,
  `linkProduct_iUnion`, `linkProduct_shift`: the product commutes with the structure maps and
  with putting a positive radial coordinate in front.
* `CobordismSingularities.Collar.push_add_push_inj`, `slots_injective`: what determines the
  summands and the frame vector.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

section Push

variable {ι L ι' : ℕ → ℕ}

/-- A sequence placed in selected coordinates has its own entries there. -/
theorem push_apply (hι : ι.Injective) (v : ℕ → ℝ) (p : ℕ) : push ι v (ι p) = v p :=
  hι.extend_apply v (0 : ℕ → ℝ) p

/-- A sequence placed in selected coordinates vanishes at the others. -/
theorem push_apply_of_notMem {q : ℕ} (h : q ∉ Set.range ι) (v : ℕ → ℝ) : push ι v q = 0 :=
  Function.extend_apply' v (0 : ℕ → ℝ) q fun ⟨p, hp⟩ => h ⟨p, hp⟩

/-- Sequences that vanish outside selected coordinates are placed there. -/
theorem push_comp (hι : ι.Injective) {v : ℕ → ℝ} (hv : ∀ q ∉ Set.range ι, v q = 0) :
    push ι (v ∘ ι) = v := by
  funext q
  by_cases hq : q ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hq
    exact push_apply hι _ i
  · rw [push_apply_of_notMem hq, hv q hq]

/-- Placing in selected coordinates is additive. -/
theorem push_add (hι : ι.Injective) (v w : ℕ → ℝ) : push ι (v + w) = push ι v + push ι w := by
  funext q
  by_cases h : q ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := h
    simp [push_apply hι]
  · simp [push_apply_of_notMem h]

/-- Placing in selected coordinates commutes with scalars. -/
theorem push_smul (hι : ι.Injective) (t : ℝ) (v : ℕ → ℝ) : push ι (t • v) = t • push ι v := by
  funext q
  by_cases h : q ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := h
    simp [push_apply hι]
  · simp [push_apply_of_notMem h]

/-- The zero sequence goes to zero. -/
theorem push_zero (hι : ι.Injective) : push ι 0 = 0 := by
  funext q
  by_cases h : q ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := h
    simp [push_apply hι]
  · simp [push_apply_of_notMem h]

/-- A unit sequence goes to a unit sequence. -/
theorem push_single (hι : ι.Injective) (p : ℕ) (a : ℝ) :
    push ι (Pi.single p a) = Pi.single (ι p) a := by
  funext q
  by_cases h : q ∈ Set.range ι
  · obtain ⟨p', rfl⟩ := h
    rw [push_apply hι]
    by_cases hp : p' = p
    · subst hp; simp
    · simp [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (hι.ne hp)]
  · rw [push_apply_of_notMem h, Pi.single_eq_of_ne]
    exact fun hq => h ⟨p, hq.symm⟩

/-- Changing one entry changes the placed sequence at that coordinate. -/
theorem push_update (hι : ι.Injective) (v : ℕ → ℝ) (p : ℕ) (a : ℝ) :
    push ι (Function.update v p a) = Function.update (push ι v) (ι p) a := by
  funext q
  by_cases h : q ∈ Set.range ι
  · obtain ⟨p', rfl⟩ := h
    rw [push_apply hι, Function.update_apply, Function.update_apply]
    by_cases hp : p' = p <;> simp [hp, hι.eq_iff, push_apply hι]
  · rw [push_apply_of_notMem h, Function.update_apply, if_neg, push_apply_of_notMem h]
    exact fun hq => h ⟨p, hq.symm⟩

/-- Placing twice is placing along the composite. -/
theorem push_push (hι : ι.Injective) (hι' : ι'.Injective) (v : ℕ → ℝ) :
    push ι (push ι' v) = push (ι ∘ ι') v := by
  funext q
  by_cases h : q ∈ Set.range (ι ∘ ι')
  · obtain ⟨p, rfl⟩ := h
    rw [push_apply (hι.comp hι')]
    exact (push_apply hι _ _).trans (push_apply hι' _ _)
  · rw [push_apply_of_notMem h]
    by_cases h' : q ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := h'
      rw [push_apply hι]
      exact push_apply_of_notMem (fun ⟨p', hp'⟩ => h ⟨p', congrArg ι hp'⟩) v
    · exact push_apply_of_notMem h' _

/-- Putting a coordinate in front commutes with placing, the coordinates being moved along. -/
theorem push_shiftInf (hι : ι.Injective) (hι' : ι'.Injective) (h0 : ι 0 = 0)
    (hsucc : ∀ p, ι (p + 1) = ι' p + 1) (a : ℝ) (v : ℕ → ℝ) :
    push ι (shiftInf a v) = shiftInf a (push ι' v) := by
  funext q
  rcases q with - | q
  · exact (congrArg (push ι (shiftInf a v)) h0.symm).trans (push_apply hι _ 0)
  show push ι (shiftInf a v) (q + 1) = push ι' v q
  by_cases h : q ∈ Set.range ι'
  · obtain ⟨p, rfl⟩ := h
    rw [← hsucc, push_apply hι, push_apply hι']
    rfl
  · rw [push_apply_of_notMem h, push_apply_of_notMem]
    rintro ⟨p, hp⟩
    rcases p with - | p
    · exact (Nat.succ_ne_zero q) ((h0.symm.trans hp).symm)
    · exact h ⟨p, Nat.succ_injective ((hsucc p).symm.trans hp)⟩

/-- A sequence placed away from the first coordinate has a zero in front. -/
theorem push_succ (hL : L.Injective) (v : ℕ → ℝ) :
    push (fun p => L p + 1) v = shiftInf 0 (push L v) := by
  have hL' : (fun p => L p + 1).Injective := fun p q h => hL (Nat.succ_injective h)
  funext q
  rcases q with - | q
  · exact push_apply_of_notMem (fun ⟨p, hp⟩ => Nat.succ_ne_zero _ hp) v
  show push (fun p => L p + 1) v (q + 1) = push L v q
  by_cases h : q ∈ Set.range L
  · obtain ⟨p, rfl⟩ := h
    exact (push_apply hL' v p).trans (push_apply hL v p).symm
  · rw [push_apply_of_notMem h, push_apply_of_notMem]
    exact fun ⟨p, hp⟩ => h ⟨p, Nat.succ_injective hp⟩

/-- Adding shifted sequences adds the entries in front. -/
theorem shiftInf_add (a b : ℝ) (v w : ℕ → ℝ) :
    shiftInf a v + shiftInf b w = shiftInf (a + b) (v + w) := by
  funext q
  rcases q with - | q <;> rfl

variable (hι : ι.Injective) (hL : L.Injective) (hd : Disjoint (Set.range ι) (Set.range L))
include hι hd

/-- The entries of a sum of placed sequences at the coordinates of the first. -/
theorem push_add_push_apply_left (v w : ℕ → ℝ) (p : ℕ) :
    (push ι v + push L w) (ι p) = v p := by
  rw [Pi.add_apply, push_apply hι,
    push_apply_of_notMem (Set.disjoint_left.1 hd ⟨p, rfl⟩), add_zero]

include hL in
/-- A sum of placed sequences determines both. -/
theorem push_add_push_inj {v v' w w' : ℕ → ℝ} :
    push ι v + push L w = push ι v' + push L w' ↔ v = v' ∧ w = w' := by
  refine ⟨fun h => ⟨funext fun p => ?_, funext fun p => ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have e := congrFun h (ι p)
    rwa [push_add_push_apply_left hι hd, push_add_push_apply_left hι hd] at e
  · have e := congrFun h (L p)
    rw [add_comm (push ι v), add_comm (push ι v')] at e
    rwa [push_add_push_apply_left hL hd.symm, push_add_push_apply_left hL hd.symm] at e

end Push

section Slots

variable {d m c : ℕ}

/-- The time `c` carries the last coordinate. -/
theorem slots_apply_self (u : EuclideanSpace ℝ (Fin (m + 1))) (h : c < d) :
    slots c u (⟨c, h⟩ : Fin d) = u (Fin.last m) := if_pos rfl

/-- The time `c + 1 + q` carries the coordinate `q`. -/
theorem slots_apply_castSucc (u : EuclideanSpace ℝ (Fin (m + 1))) (q : Fin m)
    (h : c + 1 + (q : ℕ) < d) :
    slots c u (⟨c + 1 + (q : ℕ), h⟩ : Fin d) = u q.castSucc := by
  rw [slots, if_neg (by simp only; omega), dif_pos ⟨by simp only; omega, by simp only; omega⟩]
  exact congrArg u (Fin.ext (by simp))

/-- The times of a vector determine the frame vector when there is room for it. -/
theorem slots_injective (h : c + (m + 1) ≤ d) :
    Function.Injective (slots c : EuclideanSpace ℝ (Fin (m + 1)) → Fin d → ℝ) := by
  intro u u' e
  ext i
  refine Fin.lastCases ?_ (fun q => ?_) i
  · rw [← slots_apply_self u (show c < d by omega), ← slots_apply_self u' (show c < d by omega),
      e]
  · have hq : c + 1 + (q : ℕ) < d := by have := q.isLt; omega
    rw [← slots_apply_castSucc u q hq, ← slots_apply_castSucc u' q hq, e]

/-- The frame vector with first coordinates `v` and last coordinate `b`. -/
def withLast (v : EuclideanSpace ℝ (Fin m)) (b : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun q => v q) b)

/-- The last coordinate. -/
theorem withLast_last (v : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    withLast v b (Fin.last m) = b := by
  simp [withLast]

/-- The other coordinates. -/
theorem withLast_castSucc (v : EuclideanSpace ℝ (Fin m)) (b : ℝ) (q : Fin m) :
    withLast v b q.castSucc = v q := by
  simp [withLast]

/-- A frame vector is given by its first coordinates and its last. -/
theorem withLast_self (u : EuclideanSpace ℝ (Fin (m + 1))) :
    withLast (WithLp.toLp 2 fun q => u q.castSucc) (u (Fin.last m)) = u :=
  PiLp.ext fun q => Fin.lastCases (withLast_last _ _) (fun q => withLast_castSucc _ _ q) q

end Slots

variable {d m l l' : ℕ} {Z X F : Type} {E : X → Type} {ι L : ℕ → ℕ} {c : ℕ}

/-- The product commutes with changes of the parameter. -/
theorem linkProduct_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l))
    (GE : Set (GraphInf F E d 0)) :
    linkProduct ι L c (GraphInf.map f ⁻¹' GW) GE = GraphInf.map f ⁻¹' linkProduct ι L c GW GE := by
  ext z
  constructor
  · rintro ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩
    exact ⟨GraphInf.map f zW, hW, zE, hE, congrArg (TotalInf.map f) h1, h2, h3, h4⟩
  · rintro ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩
    have hx : z.1.1.1 = push ι zW.1.1.1 + push L zE.1.1.1 :=
      congrArg (fun y : TotalInf d l => y.1) h1
    have ht : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = zW.1.1.2 :=
      congrArg (fun y : TotalInf d l => y.2) h1
    refine ⟨(((zW.1.1.1, z.1.1.2), zW.1.2), zW.2), ?_, zE, hE, Prod.ext hx rfl, h2, h3, h4⟩
    have : GraphInf.map f (((zW.1.1.1, z.1.1.2), zW.1.2), zW.2) = zW :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    exact this.symm ▸ hW

variable {GW GW' : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
    (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l)} {GE GE' : Set (GraphInf F E d 0)}

/-- The product is monotone. -/
theorem linkProduct_mono (hW : GW ⊆ GW') (hE : GE ⊆ GE') :
    linkProduct ι L c GW GE ⊆ linkProduct ι L c GW' GE' :=
  fun _ ⟨zW, h, zE, h', e⟩ => ⟨zW, hW h, zE, hE h', e⟩

variable (ι L c GW GE)

/-- The product commutes with cutting down in the times and the parameter. -/
theorem linkProduct_inter (B : Set ((Fin d → ℝ) × ExtSimplex l)) :
    linkProduct ι L c (GW ∩ {z | z.1.1.2 ∈ B}) GE =
      linkProduct ι L c GW GE ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨zW, ⟨hW, hB⟩, zE, hE, h1, h⟩
    refine ⟨⟨zW, hW, zE, hE, h1, h⟩, ?_⟩
    have ht : z.1.1.2 = zW.1.1.2 := by rw [h1]
    show z.1.1.2 ∈ B
    rw [ht]
    exact hB
  · rintro ⟨⟨zW, hW, zE, hE, h1, h⟩, hB⟩
    refine ⟨zW, ⟨hW, ?_⟩, zE, hE, h1, h⟩
    have ht : z.1.1.2 = zW.1.1.2 := by rw [h1]
    show zW.1.1.2 ∈ B
    rw [← ht]
    exact hB

/-- The product commutes with unions of bordisms. -/
theorem linkProduct_iUnion {κ : Sort*}
    (GW : κ → Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l)) :
    linkProduct ι L c (⋃ β, GW β) GE = ⋃ β, linkProduct ι L c (GW β) GE := by
  ext z
  simp only [linkProduct, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨zW, ⟨β, hW⟩, h⟩ => ⟨β, zW, hW, h⟩, fun ⟨β, zW, hW, h⟩ => ⟨zW, ⟨β, hW⟩, h⟩⟩

variable {ι L c GW GE}

/-- With a positive radial coordinate in front, the product is the product in one coordinate
less with that coordinate put in front. -/
theorem linkProduct_shift {ι' L' : ℕ → ℕ} (hι : ι.Injective) (hι' : ι'.Injective)
    (hL' : L'.Injective) (h0 : ι 0 = 0) (hsucc : ∀ p, ι (p + 1) = ι' p + 1)
    (hLL' : ∀ p, L p = L' p + 1) (a : ℝ) :
    linkProduct ι L c (GraphInf.shift a '' GW) GE =
      GraphInf.shift a '' linkProduct ι' L' c GW GE := by
  have hL : L = fun p => L' p + 1 := funext hLL'
  have key : ∀ (b : ℝ) (v w : ℕ → ℝ),
      push ι (shiftInf b v) + push L w = shiftInf b (push ι' v + push L' w) := fun b v w => by
    rw [hL, push_shiftInf hι hι' h0 hsucc, push_succ hL', shiftInf_add, add_zero]
  ext z
  constructor
  · rintro ⟨_, ⟨zW, hW, rfl⟩, zE, hE, h1, h2, h3, h4⟩
    refine ⟨(((push ι' zW.1.1.1 + push L' zE.1.1.1, zW.1.1.2),
      (push ι' zW.1.2.1 + push L' zE.1.2.1, zW.1.2.2)), z.2),
      ⟨zW, hW, zE, hE, rfl, rfl, h3, h4⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show (shiftInf a (push ι' zW.1.1.1 + push L' zE.1.1.1), zW.1.1.2) = z.1.1
      rw [h1]
      exact Prod.ext (key a _ _).symm rfl
    · show (shiftInf 0 (push ι' zW.1.2.1 + push L' zE.1.2.1), zW.1.2.2) = z.1.2
      rw [h2]
      exact Prod.ext (key 0 _ _).symm rfl
  · rintro ⟨w, ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨GraphInf.shift a zW, ⟨zW, hW, rfl⟩, zE, hE, ?_, ?_, h3, h4⟩
    · show (shiftInf a w.1.1.1, w.1.1.2) = _
      rw [h1]
      exact Prod.ext (key a _ _).symm rfl
    · show (shiftInf 0 w.1.2.1, w.1.2.2) = _
      rw [h2]
      exact Prod.ext (key 0 _ _).symm rfl

end CobordismSingularities.Collar
