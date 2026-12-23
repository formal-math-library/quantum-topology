import Canon.Algebra.CircuitAlgebra.Presented

/-!
# Weights on free and presented directed circuit algebras

A weight is a function `w` on the generators of a free directed circuit algebra with values in a
commutative additive monoid.  The weight of an element is the sum of the weights of its
generators; a wiring diagram adds the weights of its inputs (`Free.weight_act`).

A weight that has the same value on the two sides of every relation is constant on the classes
of the presented algebra (`Free.weight_eq_of_presentedRel`).  More generally, for a second weight
`u` with values in `ℕ` that the relations keep, a weight that the relations keep wherever `u`
vanishes is constant on the classes where `u` vanishes (`Free.weight_agree_of_presentedRel`).

The file also reads off an element of the free algebra its number of closed circles
(`Free.circles`) and the outer outgoing point that an outer incoming point is joined to by an
arc (`Free.direct`).
-/

namespace DirectedCircuitAlgebra

variable {G : ℕ → ℕ → Type} {A : Type*} [AddCommMonoid A]

/-- The sum of a weight `w` over the generators of a term of the free algebra. -/
def FreeTerm.weight (w : ∀ {p q : ℕ}, G p q → A) {t : ℕ × ℕ} (a : FreeTerm G t) : A :=
  ∑ i : Fin a.1, w (a.2.2.2 i)

/-- Renumbering the inputs of a term keeps its weight. -/
theorem FreeTerm.weight_reindex (w : ∀ {p q : ℕ}, G p q → A) {t : ℕ × ℕ} (a : FreeTerm G t)
    {m : ℕ} (e : Fin a.1 ≃ Fin m) : (a.reindex e).weight w = a.weight w :=
  Equiv.sum_comp e.symm fun i => w (a.2.2.2 i)

/-- The composite term carries the weights of all the terms put into it. -/
theorem FreeTerm.weight_compTerm (w : ∀ {p q : ℕ}, G p q → A) {ι : Type} [Fintype ι]
    {ins : ι → ℕ × ℕ} {t : ℕ × ℕ} (D : WiringDiagram ins t) (a : ∀ j, FreeTerm G (ins j))
    {N : ℕ} (e : (Σ j, Fin (a j).1) ≃ Fin N) :
    (FreeTerm.compTerm D a e).weight w = ∑ j, (a j).weight w := by
  show (∑ i : Fin N, w ((a (e.symm i).1).2.2.2 (e.symm i).2)) = _
  rw [Equiv.sum_comp e.symm fun p => w ((a p.1).2.2.2 p.2)]
  exact Fintype.sum_sigma _

/-- The weight of an element of the free algebra: the sum of `w` over its generators. -/
def Free.weight (w : ∀ {p q : ℕ}, G p q → A) {t : ℕ × ℕ} : (Free G).C t → A :=
  Quot.lift (FreeTerm.weight w) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    exact (FreeTerm.weight_reindex w a e).symm

/-- A wiring diagram adds the weights of its inputs. -/
theorem Free.weight_act (w : ∀ {p q : ℕ}, G p q → A) {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ}
    {t : ℕ × ℕ} (D : WiringDiagram ins t) (x : ∀ i, (Free G).C (ins i)) :
    Free.weight w ((Free G).act D x) = ∑ i, Free.weight w (x i) := by
  show (FreeTerm.compTerm D (fun i => (x i).out) (Fintype.equivFin _)).weight w = _
  rw [FreeTerm.weight_compTerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Quot.out_eq (x j)]
  rfl

/-- The weight of a generator, as the element of the free algebra with the identity diagram. -/
theorem Free.weight_gen (w : ∀ {p q : ℕ}, G p q → A) {p q : ℕ} (g : G p q) :
    Free.weight w
      (Quot.mk _ ⟨1, fun _ => (p, q), WiringDiagram.id (p, q), fun _ => g⟩ : (Free G).C (p, q)) =
      w g := by
  show (∑ _ : Fin 1, w g) = _
  simp

/-- An element without generators has weight zero. -/
theorem Free.weight_mk_zero (w : ∀ {p q : ℕ}, G p q → A) {t : ℕ × ℕ}
    (a : FreeTerm G t) (h : a.1 = 0) : Free.weight w (Quot.mk _ a : (Free G).C t) = 0 := by
  obtain ⟨n, ins, D, g⟩ := a
  subst h
  show (∑ i : Fin 0, w (g i)) = 0
  simp

/-- A weight that the relations keep is constant on the classes of the presented algebra. -/
theorem Free.weight_eq_of_presentedRel (w : ∀ {p q : ℕ}, G p q → A)
    {R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)}
    (hR : ∀ t, ∀ p ∈ R t, Free.weight w p.1 = Free.weight w p.2) {t : ℕ × ℕ}
    {a b : (Free G).C t} (h : PresentedRel G R t a b) : Free.weight w a = Free.weight w b :=
  h (fun _ x y => Free.weight w x = Free.weight w y)
    (fun _ => ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩) hR
    (fun D x y hxy => by
      rw [Free.weight_act, Free.weight_act]
      exact Finset.sum_congr rfl fun i _ => hxy i)

/-- If the relations keep the weight `u`, and keep the weight `w` where `u` vanishes, then related
elements have the same `u`, and the same `w` where `u` vanishes. -/
theorem Free.weight_agree_of_presentedRel (u : ∀ {p q : ℕ}, G p q → ℕ)
    (w : ∀ {p q : ℕ}, G p q → A) {R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)}
    (hR : ∀ t, ∀ p ∈ R t, Free.weight u p.1 = Free.weight u p.2 ∧
      (Free.weight u p.1 = 0 → Free.weight w p.1 = Free.weight w p.2)) {t : ℕ × ℕ}
    {a b : (Free G).C t} (h : PresentedRel G R t a b) :
    Free.weight u a = Free.weight u b ∧
      (Free.weight u a = 0 → Free.weight w a = Free.weight w b) :=
  h (fun _ x y => Free.weight u x = Free.weight u y ∧
      (Free.weight u x = 0 → Free.weight w x = Free.weight w y))
    (fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩,
      fun {x y} hxy => ⟨hxy.1.symm, fun h0 => (hxy.2 (hxy.1.trans h0)).symm⟩,
      fun {x y z} hxy hyz => ⟨hxy.1.trans hyz.1,
        fun h0 => (hxy.2 h0).trans (hyz.2 (hxy.1.symm.trans h0))⟩⟩) hR
    (fun D x y hxy => by
      refine ⟨?_, fun h0 => ?_⟩
      · rw [Free.weight_act, Free.weight_act]
        exact Finset.sum_congr rfl fun i _ => (hxy i).1
      · rw [Free.weight_act] at h0
        rw [Free.weight_act, Free.weight_act]
        exact Finset.sum_congr rfl fun i hi =>
          (hxy i).2 ((Finset.sum_eq_zero_iff.mp h0) i hi))

/-- The number of closed circles of an element of the free algebra. -/
def Free.circles {t : ℕ × ℕ} : (Free G).C t → ℕ :=
  Quot.lift (fun a => a.2.2.1.circles) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    rfl

/-- The outer outgoing point that the arc from the outer incoming point `i` reaches, or `none`
when that arc runs into a generator. -/
def Free.direct {t : ℕ × ℕ} : (Free G).C t → Fin t.1 → Option (Fin t.2) :=
  Quot.lift (fun a i => (a.2.2.1.arc (Sum.inl i)).getLeft?) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    funext i
    show _ = (Sum.map id _ (a.2.2.1.arc (Sum.inl i))).getLeft?
    cases a.2.2.1.arc (Sum.inl i) <;> rfl

end DirectedCircuitAlgebra
