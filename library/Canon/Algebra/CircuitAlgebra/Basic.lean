import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

universe u v

namespace CircuitAlgebra.WiringDiagram

/-- Needed by `CircuitAlgebra.WiringDiagram.comp`: leg-following in closed form. For involutions
`α` (the pairings, without fixed points) and `β` (the gluing) of a finite set, and a `β`-fixed
leg `x`, the leg `(β ∘ α)^[m / 2] x`, with `m` the minimal period of `x`, is `β`-fixed, differs
from `x`, and is sent back to `x` by the same rule.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.9, pdf p. 12.
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem legFollow_spec {X : Type} [Finite X] {α β : X → X} (hα : Function.Involutive α)
    (hβ : Function.Involutive β) (hfp : ∀ y, α y ≠ y) {x : X} (hx : β x = x) :
    β ((β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x) =
        (β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x ∧
      (β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x ≠ x ∧
      (β ∘ α)^[Function.minimalPeriod (β ∘ α)
          ((β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x) / 2]
        ((β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x) = x := by
  have hα' : ∀ y, α (α y) = y := hα
  have hβ' : ∀ y, β (β y) = y := hβ
  have hinj : Function.Injective (β ∘ α) := hβ.injective.comp hα.injective
  have hper : x ∈ Function.periodicPts (β ∘ α) := hinj.mem_periodicPts x
  have hpos : 0 < Function.minimalPeriod (β ∘ α) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hmx : (β ∘ α)^[Function.minimalPeriod (β ∘ α) x] x = x := Function.iterate_minimalPeriod
  have hback : ∀ j y, (β ∘ α)^[j] ((α ∘ β)^[j] y) = y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      simp only [Function.comp_apply, hα', hβ']
      exact ih y
  have hβσ : ∀ j, β ((β ∘ α)^[j] x) = (α ∘ β)^[j] x := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp only [Function.comp_apply, hβ']
  have hασ : ∀ j, α ((β ∘ α)^[j] x) = (α ∘ β)^[j + 1] x := by
    intro j
    rw [Function.iterate_succ_apply', ← hβσ j]
    simp only [Function.comp_apply, hβ']
  have heven : Function.minimalPeriod (β ∘ α) x % 2 = 0 := by
    by_contra hodd
    apply hfp ((β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x)
    rw [hασ]
    apply hinj.iterate (Function.minimalPeriod (β ∘ α) x / 2 + 1)
    rw [hback, ← Function.iterate_add_apply,
      show Function.minimalPeriod (β ∘ α) x / 2 + 1 + Function.minimalPeriod (β ∘ α) x / 2 =
        Function.minimalPeriod (β ∘ α) x by omega, hmx]
  have hhalf : (β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2]
      ((β ∘ α)^[Function.minimalPeriod (β ∘ α) x / 2] x) = x := by
    rw [← Function.iterate_add_apply,
      show Function.minimalPeriod (β ∘ α) x / 2 + Function.minimalPeriod (β ∘ α) x / 2 =
        Function.minimalPeriod (β ∘ α) x by omega, hmx]
  refine ⟨?_, ?_, ?_⟩
  · rw [hβσ]
    apply hinj.iterate (Function.minimalPeriod (β ∘ α) x / 2)
    rw [hback, hhalf]
  · intro heq
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := _ / 2) (by omega) (by omega)
      heq
  · rw [Function.minimalPeriod_apply_iterate hper, hhalf]

/-- Plumbing for `CircuitAlgebra.WiringDiagram.comp`: a left leg read back by `Sum.getLeft`.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.9, pdf p. 12.
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem inl_getLeft_eq {A B : Type} : ∀ (y : A ⊕ B) (h : y.isLeft = true),
    Sum.inl (y.getLeft h) = y
  | .inl _, _ => rfl
  | .inr _, h => by simp only [Sum.isLeft_inr, Bool.false_eq_true] at h

end CircuitAlgebra.WiringDiagram

/-- A wiring diagram with inputs `ins i` (`i : ι`) and outputs `n` (Definition 2.9), in the
printed combinatorial form: a pairing (an involution without fixed point, footnote 7) of the legs
`Fin n ⊕ Σ i, Fin (ins i)`, that is `n ∐ n_1 ∐ ⋯ ∐ n_k`, with a natural number counting closed
circles. The printed first form, an unoriented compact 1-manifold with that boundary up to
homeomorphism, is the printed equivalent. Labels are fixed: no quotient by relabelling is taken.
Ours, not the source's: `Fin n` for the printed set `n` (label `i` is index `i - 1`), a finite type
`ι` of inputs (`Fin k` the printed instance, `ι` empty allowed).
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.9, the sentence on
`N` before it and footnote 7, pdf p. 12 (printed p. 10).
Catalogue: qt-def-wiring-diagram-circuit-algebras. -/
structure CircuitAlgebra.WiringDiagram {ι : Type} [Fintype ι] (ins : ι → ℕ) (n : ℕ) where
  /-- The pairing of the legs: outputs `Fin n`, then input legs `⟨i, l⟩`. -/
  pair : Fin n ⊕ (Σ i, Fin (ins i)) → Fin n ⊕ (Σ i, Fin (ins i))
  /-- The pairing is an involution. -/
  pair_involutive : Function.Involutive pair
  /-- The pairing has no fixed point. -/
  pair_ne : ∀ x, pair x ≠ x
  /-- The number of closed circles. -/
  circles : ℕ

namespace CircuitAlgebra.WiringDiagram

/-- The composite `D(D_j)` of wiring diagrams: output leg `l` of `Ds j` is glued to input leg
`⟨j, l⟩` of `D`. The legs are the outer legs, then each glued point twice (its side in `D`, its
side in `Ds j`); `α` is the pairings of `D` and the `Ds j`, `β` the gluing, fixing the outer legs.
The partner of an outer leg is reached by following legs alternately through the pairings and the
gluing until an outer leg is met; in closed form it is `(β ∘ α)^[m / 2]` of it, `m` its minimal
period (`legFollow_spec`). The circles are those of `D`, those of the `Ds j`, and the classes of
legs under `α` and `β` that contain no outer leg. The inputs are indexed by `Σ j, κ j`, the printed
doubly indexed family `(n_ij)`. Ours, not the source's: the print calls the composition obvious.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.9 and the
composition sentence after it, pdf p. 12 (printed p. 10).
Catalogue: qt-con-composition-of-wiring-diagrams. -/
noncomputable def comp {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ} (D : WiringDiagram ins n)
    {κ : ι → Type} [∀ j, Fintype (κ j)] {ins' : ∀ j, κ j → ℕ}
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    WiringDiagram (fun p : Σ j, κ j => ins' p.1 p.2) n :=
  let eD : Fin n ⊕ (Σ j, Fin (ins j)) → (Fin n ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2)) ⊕
      ((Σ j, Fin (ins j)) ⊕ Σ j, Fin (ins j)) :=
    Sum.elim (fun a => .inl (.inl a)) (fun g => .inr (.inl g))
  let eS : ∀ j, Fin (ins j) ⊕ (Σ i, Fin (ins' j i)) → (Fin n ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2)) ⊕
      ((Σ j, Fin (ins j)) ⊕ Σ j, Fin (ins j)) :=
    fun j => Sum.elim (fun l => .inr (.inr ⟨j, l⟩)) (fun q => .inl (.inr ⟨⟨j, q.1⟩, q.2⟩))
  let α := Sum.elim (Sum.elim (fun a => eD (D.pair (.inl a)))
      (fun q => eS q.1.1 ((Ds q.1.1).pair (.inr ⟨q.1.2, q.2⟩))))
    (Sum.elim (fun g => eD (D.pair (.inr g))) (fun g => eS g.1 ((Ds g.1).pair (.inl g.2))))
  let β : (Fin n ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2)) ⊕ ((Σ j, Fin (ins j)) ⊕ Σ j, Fin (ins j)) →
      (Fin n ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2)) ⊕ ((Σ j, Fin (ins j)) ⊕ Σ j, Fin (ins j)) :=
    Sum.map (fun o => o) Sum.swap
  have hαD : ∀ a, α (eD a) = eD (D.pair a) := by rintro (a | g) <;> rfl
  have hαS : ∀ j b, α (eS j b) = eS j ((Ds j).pair b) := by rintro j (l | ⟨i, l⟩) <;> rfl
  have heD : Function.Injective eD := by rintro (a | g) (a' | g') h <;> cases h <;> rfl
  have heS : ∀ j, Function.Injective (eS j) := by
    rintro j (l | ⟨i, l⟩) (l' | ⟨i', l'⟩) h <;> cases h <;> rfl
  have hα : Function.Involutive α := by
    have hD : ∀ a, α (α (eD a)) = eD a := fun a => by
      rw [hαD, hαD, D.pair_involutive _]
    have hS : ∀ j b, α (α (eS j b)) = eS j b := fun j b => by
      rw [hαS, hαS, (Ds j).pair_involutive _]
    rintro ((a | ⟨⟨j, i⟩, l⟩) | (g | ⟨j, l⟩))
    exacts [hD (.inl a), hS j (.inr ⟨i, l⟩), hD (.inr g), hS j (.inl l)]
  have hfp : ∀ y, α y ≠ y := by
    rintro ((a | ⟨⟨j, i⟩, l⟩) | (g | ⟨j, l⟩)) h
    · exact D.pair_ne _ (heD (a₂ := .inl a) ((hαD (.inl a)).symm.trans h))
    · exact (Ds j).pair_ne _ (heS j (a₂ := .inr ⟨i, l⟩) ((hαS j (.inr ⟨i, l⟩)).symm.trans h))
    · exact D.pair_ne _ (heD (a₂ := .inr g) ((hαD (.inr g)).symm.trans h))
    · exact (Ds j).pair_ne _ (heS j (a₂ := .inl l) ((hαS j (.inl l)).symm.trans h))
  have hβ : Function.Involutive β := by rintro (o | g | g) <;> rfl
  have hleft : ∀ y, β y = y → y.isLeft = true := by
    rintro (o | g | g) h
    · rfl
    · cases h
    · cases h
  have hspec := fun o => legFollow_spec hα hβ hfp (x := Sum.inl o) rfl
  let f : Fin n ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2)) →
      Fin n ⊕ Σ p : Σ j, κ j, Fin (ins' p.1 p.2) :=
    fun o => ((β ∘ α)^[Function.minimalPeriod (β ∘ α) (.inl o) / 2] (.inl o)).getLeft
      (hleft _ (hspec o).1)
  have hf : ∀ o, Sum.inl (f o) = (β ∘ α)^[Function.minimalPeriod (β ∘ α) (.inl o) / 2] (.inl o) :=
    fun o => inl_getLeft_eq _ _
  { pair := f
    pair_involutive := fun o => Sum.inl_injective (by rw [hf, hf o]; exact (hspec o).2.2)
    pair_ne := fun o h => (hspec o).2.1 (by rw [← hf o, h])
    circles := D.circles + ∑ j, (Ds j).circles +
      Nat.card {c : Quot (fun x y => y = α x ∨ y = β x) // ∀ x, Quot.mk _ x = c → β x ≠ x} }

/-- The identity wiring diagram on `n` legs: one input of `n` legs, output leg `i` paired with
input leg `⟨0, i⟩`, no closed circle. The source prints no such notion. Definition 2.10 refers to this
diagram; here its arity is read as counting legs, so the diagram has a single input of `n` legs.
This reading of the obvious diagram is ours, not the source's.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.10, p. 10.
Catalogue: qt-def-circuit-algebra. -/
def id (n : ℕ) : WiringDiagram (fun _ : Fin 1 => n) n where
  pair := Sum.elim (fun i => Sum.inr ⟨0, i⟩) (fun p => Sum.inl p.2)
  pair_involutive := by
    rintro (i | ⟨j, i⟩)
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  pair_ne := by rintro (i | ⟨j, i⟩) h <;> cases h
  circles := 0

/-- The wiring diagram `D` with its inputs re-indexed along `e : ι ≃ ι'`: input `i'` is input
`e.symm i'` of `D`, with the same legs; the pairing is carried along and the circles are kept.
No printed notion: the print lists the inputs `n_1, …, n_k` of a diagram and of a composite
`D(D_1, …, D_m)`, and this relabelling lets `act_reindex` tie the operations on two indexings of
the same inputs. Ours, not the source's: this construction.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definitions 2.9 and 2.10, pdf
p. 12 (printed p. 10).
Catalogue: qt-def-circuit-algebra (auxiliary, internal, unpaired). -/
def reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ} (e : ι ≃ ι')
    (D : WiringDiagram ins n) : WiringDiagram (fun i' => ins (e.symm i')) n :=
  let f : Fin n ⊕ (Σ i', Fin (ins (e.symm i'))) → Fin n ⊕ (Σ i, Fin (ins i)) :=
    Sum.map (fun o => o) (fun q => ⟨e.symm q.1, q.2⟩)
  let g : Fin n ⊕ (Σ i, Fin (ins i)) → Fin n ⊕ (Σ i', Fin (ins (e.symm i'))) :=
    Sum.map (fun o => o)
      (fun p => ⟨e p.1, Fin.cast (congrArg ins (e.symm_apply_apply p.1)).symm p.2⟩)
  have hfg : ∀ y, f (g y) = y := by
    have key : ∀ {a b : ι} (h : a = b) (l : Fin (ins b)) (h' : ins b = ins a),
        (⟨a, Fin.cast h' l⟩ : Σ i, Fin (ins i)) = ⟨b, l⟩ := by
      rintro a _ rfl l h'
      rfl
    rintro (o | ⟨i, l⟩)
    · rfl
    · exact congrArg Sum.inr
        (key (e.symm_apply_apply i) l (congrArg ins (e.symm_apply_apply i)).symm)
  have hgf : ∀ y, g (f y) = y := by
    have key : ∀ {a b : ι'} (h : a = b) (l : Fin (ins (e.symm b)))
        (h' : ins (e.symm b) = ins (e.symm a)),
        (⟨a, Fin.cast h' l⟩ : Σ i', Fin (ins (e.symm i'))) = ⟨b, l⟩ := by
      rintro a _ rfl l h'
      rfl
    rintro (o | ⟨i', l⟩)
    · rfl
    · exact congrArg Sum.inr
        (key (e.apply_symm_apply i') l
          (congrArg (fun j => ins (e.symm j)) (e.apply_symm_apply i')).symm)
  { pair := fun y => g (D.pair (f y))
    pair_involutive := fun y => by
      simp only [hfg, D.pair_involutive _, hgf]
    pair_ne := fun y h => D.pair_ne (f y) (by rw [← hfg (D.pair (f y)), h])
    circles := D.circles }

end CircuitAlgebra.WiringDiagram

/-- A circuit algebra (Definition 2.10, the set-valued reading): a set `C n` of circuits with `n`
legs for every `n : ℕ`, and for every wiring diagram `D` with inputs `ins` and outputs `n` an
operation `C (ins i)`-tuples `→ C n`, such that the identity diagrams act as identities and the
action is compatible with composition. Ours, not the source's: `C` is a field; the inputs are
indexed by any finite type, so a field `act_reindex` says that a diagram acts alike on every
indexing of its inputs: the printed composite, whose inputs `(n_ij)` are listed, and the
composite indexed by `Σ j, κ j` then act alike. Not declared here: directed, coloured, free and
S-graded circuit algebras, presentations `CA⟨G|R⟩`, morphisms.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.10, with
Definition 2.9, the sentence on `N` and footnote 7, pdf p. 12 (printed p. 10).
Catalogue: qt-def-circuit-algebra. -/
structure CircuitAlgebra where
  /-- The circuits with `n` legs. -/
  C : ℕ → Type u
  /-- The operation of a wiring diagram. -/
  act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ},
    CircuitAlgebra.WiringDiagram ins n → (∀ i, C (ins i)) → C n
  /-- The identity diagrams act as identities. -/
  act_id : ∀ (n : ℕ) (x : C n), act (CircuitAlgebra.WiringDiagram.id n) (fun _ => x) = x
  /-- The action is compatible with composition. -/
  act_comp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
    (D : CircuitAlgebra.WiringDiagram ins n) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ} (Ds : ∀ j, CircuitAlgebra.WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
    act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩))
  /-- The action does not depend on how the inputs are indexed: a diagram re-indexed along
  `e : ι ≃ ι'`, on its inputs re-indexed along `e`, acts as the diagram. -/
  act_reindex : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ} (e : ι ≃ ι')
    (D : CircuitAlgebra.WiringDiagram ins n) (x : ∀ i, C (ins i)),
    act (D.reindex e) (fun i' => x (e.symm i')) = act D x

/-- A linear circuit algebra (Definition 2.10, the module reading): `R`-modules `C n` and, for every
wiring diagram, a multilinear operation (the print's linear map out of `C_{n_1} ⊗ ⋯ ⊗ C_{n_k}`),
with the identity and composition laws and the law `act_reindex` (a diagram acts alike on every
indexing of its inputs, as for `CircuitAlgebra`). A declared widening: `R` a commutative ring,
`R = ℤ` the printed case. Ours, not the source's: `C` is a parameter, so the module structures
come first.
See more: Bar-Natan and Dancso, w-knotted objects II, Section 2.4, Definition 2.10, with
Definition 2.9, the sentence on `N` and footnote 7, pdf p. 12 (printed p. 10).
Catalogue: qt-def-linear-circuit-algebra. -/
structure LinearCircuitAlgebra (R : Type u) [CommRing R] (C : ℕ → Type v)
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] where
  /-- The multilinear operation of a wiring diagram. -/
  act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ},
    CircuitAlgebra.WiringDiagram ins n → MultilinearMap R (fun i => C (ins i)) (C n)
  /-- The identity diagrams act as identities. -/
  act_id : ∀ (n : ℕ) (x : C n), act (CircuitAlgebra.WiringDiagram.id n) (fun _ => x) = x
  /-- The action is compatible with composition. -/
  act_comp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
    (D : CircuitAlgebra.WiringDiagram ins n) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ} (Ds : ∀ j, CircuitAlgebra.WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
    act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩))
  /-- The action does not depend on how the inputs are indexed: a diagram re-indexed along
  `e : ι ≃ ι'`, on its inputs re-indexed along `e`, acts as the diagram. -/
  act_reindex : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ} (e : ι ≃ ι')
    (D : CircuitAlgebra.WiringDiagram ins n) (x : ∀ i, C (ins i)),
    act (D.reindex e) (fun i' => x (e.symm i')) = act D x
