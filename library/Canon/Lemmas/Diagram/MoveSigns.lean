/-
Orientations and signs of crossings when crossings are erased.
-/
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.Orientable

/-!
# Orientations and signs of crossings under the erasing of crossings

An orientation of a diagram restricts to the diagram obtained by pulling strands straight through
some crossings, the remaining crossings keep their local writhes, and the numbers of positive and
of negative crossings change by the numbers of positive and negative crossings erased: one
crossing of the sign of the curl for a curl, one crossing of each sign for a bigon.  For a diagram
of a knot the local writhes do not depend on the orientation.

## Main results

* `Diagram.PD.Orientation.out_straightened`: an orientation is reversed along the arcs of the
  diagram with strands pulled straight.
* `Diagram.PD.Erases.exists_erasesCarrying`: an orientation of the larger diagram restricts to the
  smaller one.
* `Diagram.PD.ErasesCarrying.card_filter_sign`: the crossings of a given local writhe.
* `Diagram.PD.AddsCurl.exists_orientation`, `Diagram.PD.AddsBigon.exists_orientation`: the numbers
  of positive and negative crossings of a diagram with a curl or a bigon added.
* `Diagram.PD.sign_eq_of_numComponents_eq_one`: the local writhes of a knot diagram are the same
  for all its orientations.
-/

namespace Diagram

/-- If a pairing exchanges the two values of a marking, so does the pairing with a pair of
differently marked points cut out. -/
theorem detach_marking {α : Type*} [DecidableEq α] (out : α → Bool) {e : α → α}
    (he : ∀ x, out (e x) = !out x) {a b : α} (hab : out b = !out a) (d : α) :
    out (detach e a b d) = !out d := by
  have hsw : ∀ x, out (Equiv.swap a (e b) x) = out x := by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, he, hab, Bool.not_not]
    · rw [h2, he, hab, Bool.not_not]
    · rfl
  unfold detach
  rw [hsw, he, hsw]

namespace PD

/-- After strands have been pulled straight through some crossings, every arc still leaves
exactly one of its two ends. -/
theorem Orientation.out_straightened {D : PD} (o : D.Orientation) (cs : List D.Crossing)
    (d : D.Dart) : o.out (D.straightened cs d) = !o.out d := by
  induction cs generalizing d with
  | nil => exact o.out_edge d
  | cons c cs ih =>
    exact detach_marking o.out (fun x => detach_marking o.out ih (o.out_opp (c, 0)) x)
      (o.out_opp (c, 1)) d

variable {D D' : PD} {cs : List D'.Crossing}

/-- An orientation of a diagram restricts to the diagram with some crossings erased. -/
theorem ErasesVia.exists_orientation {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia cs D f r) (o' : D'.Orientation) :
    ∃ o : D.Orientation, ∀ x i, o'.out (f x, i + r x) = o.out (x, i) := by
  refine ⟨{ out := fun d => o'.out (f d.1, d.2 + r d.1)
            out_edge := fun d => ?_
            out_opp := fun d => ?_
            loopDir := fun _ => false }, fun x i => rfl⟩
  · obtain ⟨x, i⟩ := d
    have h1 := h.2.2.2.1 x i
    show o'.out (f (D.edge (x, i)).1, (D.edge (x, i)).2 + r (D.edge (x, i)).1) =
      !o'.out (f x, i + r x)
    rw [← h1, o'.out_straightened]
  · obtain ⟨x, i⟩ := d
    have h1 : ((f x, i + 2 + r x) : D'.Dart) = D'.opp (f x, i + r x) := by
      show _ = ((f x, i + r x + 2) : D'.Dart)
      rw [add_right_comm]
    show o'.out (f x, i + 2 + r x) = !o'.out (f x, i + r x)
    rw [h1, o'.out_opp]

/-- An orientation of a diagram restricts to the diagram with some crossings erased, and the
erasing carries the one to the other. -/
theorem Erases.exists_erasesCarrying (h : D'.Erases cs D) (o' : D'.Orientation) :
    ∃ o : D.Orientation, D'.ErasesCarrying cs D o'.out o.out := by
  obtain ⟨f, r, hfr⟩ := h
  obtain ⟨o, ho⟩ := hfr.exists_orientation o'
  exact ⟨o, f, r, hfr, ho⟩

/-- A sum over the crossings of a diagram splits into the sum over the crossings that remain
after an erasing and the sum over the erased ones. -/
theorem ErasesVia.sum_eq {M : Type*} [AddCommMonoid M] {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (g : D'.Crossing → M) :
    ∑ c', g c' = ∑ x, g (f x) + ∑ c' ∈ cs.toFinset, g c' := by
  obtain ⟨-, hf, hcs, -, -⟩ := h
  have hcompl : cs.toFinset = (Finset.univ.image f)ᶜ := by
    ext b
    rw [List.mem_toFinset, hcs b, Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro h ⟨x, -, hx⟩
      exact h x hx
    · intro h x hx
      exact h ⟨x, Finset.mem_univ x, hx⟩
  rw [hcompl, ← Finset.sum_add_sum_compl (Finset.univ.image f) g,
    Finset.sum_image fun a _ b _ hab => hf hab]

/-- The crossings of a given local writhe in an oriented diagram with crossings erased: those of
the larger diagram are those of the smaller one together with the erased ones. -/
theorem ErasesCarrying.card_filter_sign {o' : D'.Orientation} {o : D.Orientation}
    (h : D'.ErasesCarrying cs D o'.out o.out) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card +
        (cs.toFinset.filter fun c' => D'.sign o' c' = ε).card := by
  obtain ⟨f, r, hfr, hout⟩ := h
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    hfr.sum_eq fun c' => if D'.sign o' c' = ε then 1 else 0]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sign_eq_of_dart_eq o o' x (f x) (r x) (hfr.2.2.2.2 x) (hout x)]

/-- Adding a curl: every orientation of the diagram with the curl restricts to the diagram
without it, and the curl adds one crossing, which is positive for a positive curl and negative
for a negative one. -/
theorem AddsCurl.exists_orientation {positive : Bool} (h : AddsCurl positive D D')
    (o' : D'.Orientation) :
    ∃ o : D.Orientation,
      (Finset.univ.filter fun c' => D'.sign o' c' = 1).card =
          (Finset.univ.filter fun c => D.sign o c = 1).card + (if positive then 1 else 0) ∧
        (Finset.univ.filter fun c' => D'.sign o' c' = -1).card =
          (Finset.univ.filter fun c => D.sign o c = -1).card + (if positive then 0 else 1) := by
  obtain ⟨d, hd, hover, he⟩ := h
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
  have hs := D'.sign_of_edge_eq_rot o' d hd
  rw [hover] at hs
  refine ⟨o, ?_, ?_⟩
  · rw [ho.card_filter_sign 1, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases positive <;> rfl
  · rw [ho.card_filter_sign (-1), List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases positive <;> rfl

/-- Adding a bigon: every orientation of the diagram with the bigon restricts to the diagram
without it, and the bigon adds one positive and one negative crossing. -/
theorem AddsBigon.exists_orientation (h : AddsBigon D D') (o' : D'.Orientation) :
    ∃ o : D.Orientation,
      (Finset.univ.filter fun c' => D'.sign o' c' = 1).card =
          (Finset.univ.filter fun c => D.sign o c = 1).card + 1 ∧
        (Finset.univ.filter fun c' => D'.sign o' c' = -1).card =
          (Finset.univ.filter fun c => D.sign o c = -1).card + 1 := by
  obtain ⟨a, b, hab, h1, h2, hover, he⟩ := h
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying o'
  have hs := D'.sign_add_sign_of_bigon o' a b h1 h2 hover
  have key : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List D'.Crossing).toFinset.filter fun c' => D'.sign o' c' = ε).card = 1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases D'.sign_eq_one_or o' a.1 with ha | ha <;> rcases D'.sign_eq_one_or o' b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  exact ⟨o, by rw [ho.card_filter_sign 1, key 1 (Or.inl rfl)],
    by rw [ho.card_filter_sign (-1), key (-1) (Or.inr rfl)]⟩

/-- Two orientations of a diagram with one component agree at every dart or differ at every
dart: a diagram with two orientations related in neither way has at least four directed
components, that is, at least two components. -/
theorem out_eq_or_ne_of_numComponents_eq_one (D : PD) (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) : (∀ d, o₁.out d = o₂.out d) ∨ ∀ d, o₁.out d ≠ o₂.out d := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h2, h3⟩ := hcon
  rw [not_forall] at h2 h3
  obtain ⟨d, hd⟩ := h2
  obtain ⟨d', hd'⟩ := h3
  rw [not_not] at hd'
  let f : Equiv.Perm D.Dart := D.oppPerm * D.edgePerm
  have hconst : ∀ (o : D.Orientation) (x y : D.Dart), f.SameCycle x y → o.out x = o.out y := by
    rintro o x y ⟨k, rfl⟩
    have hstep : ∀ z, o.out (f z) = o.out z := by
      intro z
      show o.out (D.opp (D.edge z)) = o.out z
      rw [o.out_opp, o.out_edge, Bool.not_not]
    have hinv : ∀ z, o.out (f⁻¹ z) = o.out z := by
      intro z
      have := hstep (f⁻¹ z)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
      exact this.symm
    symm
    induction k using Int.induction_on generalizing x with
    | zero => rfl
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hstep]
    | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]
  let φ : Quotient (Equiv.Perm.SameCycle.setoid f) → Bool × Bool :=
    Quotient.lift (fun x => (o₁.out x, o₂.out x)) fun x y hxy =>
      Prod.ext (hconst o₁ x y hxy) (hconst o₂ x y hxy)
  have hφ : Function.Surjective φ := by
    have e1 : φ (Quotient.mk _ d) = (o₁.out d, o₂.out d) := rfl
    have e2 : φ (Quotient.mk _ (D.edge d)) = (!o₁.out d, !o₂.out d) :=
      Prod.ext (o₁.out_edge d) (o₂.out_edge d)
    have e3 : φ (Quotient.mk _ d') = (o₁.out d', o₂.out d') := rfl
    have e4 : φ (Quotient.mk _ (D.edge d')) = (!o₁.out d', !o₂.out d') :=
      Prod.ext (o₁.out_edge d') (o₂.out_edge d')
    rintro ⟨u, v⟩
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = o₁.out d'
      · exact ⟨_, e3.trans (by rw [← hd', ← hu])⟩
      · refine ⟨_, e4.trans ?_⟩
        rw [← hd']
        revert hu
        cases u <;> cases o₁.out d' <;> simp
    · by_cases hu : u = o₁.out d
      · refine ⟨_, e1.trans ?_⟩
        revert hd huv hu
        cases u <;> cases v <;> cases o₁.out d <;> cases o₂.out d <;> simp
      · refine ⟨_, e2.trans ?_⟩
        revert hd huv hu
        cases u <;> cases v <;> cases o₁.out d <;> cases o₂.out d <;> simp
  have hcard : 4 ≤ numCycles f := by
    rw [numCycles_eq_natCard]
    have h4 : Nat.card (Bool × Bool) = 4 := by
      rw [Nat.card_eq_fintype_card]
      rfl
    rw [← h4]
    exact Nat.card_le_card_of_surjective φ hφ
  have h5 : D.numComponentsB = numCycles f / 2 + D.loops := rfl
  omega

/-- The local writhes of the crossings of a diagram with one component, a diagram of a knot, do
not depend on the orientation of the diagram. -/
theorem sign_eq_of_numComponents_eq_one (D : PD) (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) (c : D.Crossing) : D.sign o₁ c = D.sign o₂ c := by
  unfold sign
  rcases D.out_eq_or_ne_of_numComponents_eq_one h1 o₁ o₂ with h | h
  · rw [h (c, 0), h (c, 1)]
  · have h0 := h (c, 0)
    have h1' := h (c, 1)
    have key : ∀ x y x' y' : Bool, x ≠ x' → y ≠ y' → (x == y) = (x' == y') := by decide
    rw [key _ _ _ _ h0 h1']

/-- The numbers of crossings of each local writhe of a diagram with one component do not depend
on the orientation of the diagram. -/
theorem card_filter_sign_eq_of_numComponents_eq_one (D : PD) (h1 : D.numComponentsB = 1)
    (o₁ o₂ : D.Orientation) (ε : ℤ) :
    (Finset.univ.filter fun c => D.sign o₁ c = ε).card =
      (Finset.univ.filter fun c => D.sign o₂ c = ε).card := by
  congr 1
  exact Finset.filter_congr fun c _ => by rw [D.sign_eq_of_numComponents_eq_one h1 o₁ o₂ c]

end PD

end Diagram
