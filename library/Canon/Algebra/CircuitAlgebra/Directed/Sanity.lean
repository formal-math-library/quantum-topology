import Canon.Algebra.CircuitAlgebra.Directed
import Canon.Algebra.CircuitAlgebra.Basic
import Canon.Algebra.CircuitAlgebra.DirectedLaws.FreeAct
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators

universe u

namespace DirectedCircuitAlgebra.Sanity

/-- The printed skeleton `P ∈ S_{2,2}`, the pairing of `1&3` and `2&4` (pdf p. 14); no inputs
(`k = 0`, the empty family `Fin.elim0` over `Fin 0`). -/
def P : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (2, 2) where
  arc := (Equiv.refl (Fin 2)).sumCongr (Equiv.equivOfIsEmpty _ _)
  circles := 0

/-- The pairing of `1&4` and `2&3`. -/
def Q : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (2, 2) where
  arc := Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.equivOfIsEmpty _ _)
  circles := 0

/-- One strand, type `(1, 1)`. -/
def strand : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (1, 1) where
  arc := (Equiv.refl (Fin 1)).sumCongr (Equiv.equivOfIsEmpty _ _)
  circles := 0

/-- A cap closing the ends of one input of type `(1, 1)`. -/
def closure : DirectedCircuitAlgebra.WiringDiagram (fun _ : Fin 1 => ((1, 1) : ℕ × ℕ)) (0, 0) where
  arc := Equiv.refl _
  circles := 0

/-- Two wiring diagrams with the same arcs and circles are equal. -/
theorem ext_of {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    {D D' : DirectedCircuitAlgebra.WiringDiagram ins out} (ha : ∀ x, D.arc x = D'.arc x)
    (hc : D.circles = D'.circles) : D = D' := by
  rcases D with ⟨a, c⟩
  rcases D' with ⟨a', c'⟩
  obtain rfl : a = a' := Equiv.ext ha
  obtain rfl : c = c' := hc
  rfl

/-- `P` and `Q` differ, and `P` joins incoming `1` to outgoing `3` and `2` to `4`. -/
theorem P_ne_Q : P ≠ Q ∧ P.arc (Sum.inl 0) = Sum.inl 0 ∧ P.arc (Sum.inl 1) = Sum.inl 1 := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  have h0 : P.arc (Sum.inl 0) = Q.arc (Sum.inl 0) := by rw [h]
  exact absurd h0 (by decide)

/-- With no inputs, a diagram of type `(p, q)` exists only if `p = q`. -/
theorem isEmpty_of_ne {p q : ℕ} (h : p ≠ q) :
    IsEmpty (DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (p, q)) :=
  ⟨fun D => h (by simpa using Fintype.card_congr D.arc)⟩

/-- No diagram joins two incoming points to each other. -/
theorem two_tails_empty : IsEmpty (DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (2, 0)) :=
  isEmpty_of_ne (by decide)

/-- A diagram of type `(2, 2)` with no inputs and no circles is `P` or `Q`. -/
theorem eq_P_or_Q (D : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (2, 2)) (h : D.circles = 0) :
    D = P ∨ D = Q := by
  rcases D with ⟨arc, c⟩
  obtain rfl : c = 0 := h
  obtain ⟨a, ha⟩ : ∃ a, arc (Sum.inl 0) = Sum.inl a := by
    rcases arc (Sum.inl 0) with a | ⟨i, _⟩
    exacts [⟨a, rfl⟩, i.elim0]
  obtain ⟨b, hb⟩ : ∃ b, arc (Sum.inl 1) = Sum.inl b := by
    rcases arc (Sum.inl 1) with b | ⟨i, _⟩
    exacts [⟨b, rfl⟩, i.elim0]
  have hab : a ≠ b := fun e => by
    subst e
    exact absurd (arc.injective (ha.trans hb.symm)) (by decide)
  have key : ∀ f : Fin 2 ⊕ (Σ i : Fin 0, Fin (Fin.elim0 i : ℕ × ℕ).2) ≃
      Fin 2 ⊕ (Σ i : Fin 0, Fin (Fin.elim0 i : ℕ × ℕ).1),
      f (Sum.inl 0) = arc (Sum.inl 0) → f (Sum.inl 1) = arc (Sum.inl 1) → arc = f := by
    intro f h0 h1
    ext x
    rcases x with x | ⟨i, _⟩
    · fin_cases x
      exacts [h0.symm, h1.symm]
    · exact i.elim0
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · left
    rw [key P.arc (by rw [ha]; decide) (by rw [hb]; decide)]
    rfl
  · right
    rw [key Q.arc (by rw [ha]; decide) (by rw [hb]; decide)]
    rfl
  · exact absurd rfl hab

/-- A cap glued onto a strand (a cup glued to a cap) makes one closed circle. -/
theorem cup_cap : (closure.comp (fun _ => strand)).circles = 1 := by
  unfold DirectedCircuitAlgebra.WiringDiagram.comp
  dsimp only
  rw [Nat.card_eq_one_iff_unique.mpr ⟨?_, ?_⟩]
  · simp [closure, strand]
  · refine ⟨fun a b => ?_⟩
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    rcases a with ⟨⟨i, x⟩ | ⟨i, x⟩, ha⟩ <;> rcases b with ⟨⟨j, y⟩ | ⟨j, y⟩, hb⟩ <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _ <;> obtain rfl : j = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : x = 0 := Subsingleton.elim _ _ <;> obtain rfl : y = 0 := Subsingleton.elim _ _
    · rfl
    · exact Quot.sound rfl
    · exact Quot.sound rfl
    · rfl
  · exact ⟨Quot.mk _ ⟨Sum.inl ⟨0, 0⟩, by decide⟩⟩

/-- Inputs are labelled the opposite way: an input of type `(2, 0)` fits an output of type
`(2, 0)` and not one of type `(0, 2)`. -/
theorem input_reversed :
    IsEmpty (DirectedCircuitAlgebra.WiringDiagram (fun _ : Fin 1 => ((2, 0) : ℕ × ℕ)) (0, 2)) ∧
      Nonempty (DirectedCircuitAlgebra.WiringDiagram (fun _ : Fin 1 => ((2, 0) : ℕ × ℕ)) (2, 0)) :=
  ⟨⟨fun D => by simpa using Fintype.card_congr D.arc⟩,
    ⟨DirectedCircuitAlgebra.WiringDiagram.id (2, 0)⟩⟩

/-- The identity joins outer incoming `k` to the input's incoming `k`, the input's outgoing `k`
to outer outgoing `k`, and has no circles. -/
theorem id_arc : (DirectedCircuitAlgebra.WiringDiagram.id (2, 0)).arc (Sum.inl 1) = Sum.inr ⟨0, 1⟩ ∧
    (DirectedCircuitAlgebra.WiringDiagram.id (1, 1)).arc (Sum.inr ⟨0, 0⟩) = Sum.inl 0 ∧
    ∀ t, (DirectedCircuitAlgebra.WiringDiagram.id t).circles = 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- the circles of the outer diagram are kept by composition. -/
theorem outer_circles_kept (D1 : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (0, 0))
    (h : D1.circles = 3) :
    ((DirectedCircuitAlgebra.WiringDiagram.id (0, 0)).comp (fun _ => D1)).circles = 3 := by
  unfold DirectedCircuitAlgebra.WiringDiagram.comp
  dsimp only
  rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun q => ?_⟩)]
  · simp [DirectedCircuitAlgebra.WiringDiagram.id, h]
  · induction q using Quot.ind with | mk a => ?_
    rcases a with ⟨⟨_, x⟩ | ⟨_, x⟩, _⟩ <;> exact x.elim0

/-- T9: the circles of the inner diagrams are kept by composition. -/
theorem inner_circles_kept (D : DirectedCircuitAlgebra.WiringDiagram Fin.elim0 (0, 0))
    (h : D.circles = 2) :
    (D.comp (κ := fun _ => Fin 0) (ins' := fun j => j.elim0) (fun j => j.elim0)).circles = 2 := by
  unfold DirectedCircuitAlgebra.WiringDiagram.comp
  dsimp only
  rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun q => ?_⟩)]
  · simp [h]
  · induction q using Quot.ind with | mk a => ?_
    rcases a with ⟨⟨j, _⟩ | ⟨j, _⟩, _⟩ <;> exact j.elim0

/-- Re-indexing keeps the circles. -/
theorem reindex_circles {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : DirectedCircuitAlgebra.WiringDiagram ins out) :
    (D.reindex e).circles = D.circles :=
  rfl

/-- Re-indexing `P` along the identity gives `P`. -/
theorem reindex_refl_P : P.reindex (Equiv.refl (Fin 0)) = P :=
  ext_of (fun x => by rcases x with x | ⟨i, _⟩; exacts [rfl, i.elim0]) rfl

/-- The identity diagram acts injectively (`act_id`). -/
theorem act_id_ne (A : DirectedCircuitAlgebra.{u}) (x y : A.C (1, 1)) (h : x ≠ y) :
    A.act (DirectedCircuitAlgebra.WiringDiagram.id (1, 1)) (fun _ => x) ≠
      A.act (DirectedCircuitAlgebra.WiringDiagram.id (1, 1)) (fun _ => y) := by
  rwa [A.act_id, A.act_id]

/-- Acting by the cap after the strand is acting by their composite (`act_comp`). -/
theorem act_cup_cap (A : DirectedCircuitAlgebra.{u}) :
    A.act closure (fun _ => A.act strand (fun i => i.elim0)) =
      A.act (closure.comp (fun _ => strand)) (fun p => p.2.elim0) :=
  (A.act_comp closure (fun _ => strand) (fun p => p.2.elim0)).symm

/-- The product model: every circuit module is `ℤ` and a diagram multiplies its inputs. -/
def prodModel : LinearDirectedCircuitAlgebra.{0} ℤ where
  C _ := ℤ
  act D := MultilinearMap.mkPiAlgebra ℤ _ ℤ
  act_id t x := by
    show MultilinearMap.mkPiAlgebra ℤ (Fin 1) ℤ (fun _ => x) = x
    rw [MultilinearMap.mkPiAlgebra_apply]
    simp
  act_comp := by
    intro ι _ ins out D κ _ ins' Ds x
    show MultilinearMap.mkPiAlgebra ℤ (Σ j, κ j) ℤ x = MultilinearMap.mkPiAlgebra ℤ ι ℤ
      (fun j => MultilinearMap.mkPiAlgebra ℤ (κ j) ℤ (fun i => x ⟨j, i⟩))
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_sigma x
  act_reindex := by
    intro ι ι' _ _ ins out e D x
    show MultilinearMap.mkPiAlgebra ℤ ι' ℤ (fun i' => x (e.symm i')) =
      MultilinearMap.mkPiAlgebra ℤ ι ℤ x
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

/-- In the product model the identity diagram fixes `5`. -/
theorem prodModel_id : prodModel.act (DirectedCircuitAlgebra.WiringDiagram.id (1, 1))
    (fun _ => (5 : ℤ)) = (5 : ℤ) := by
  show MultilinearMap.mkPiAlgebra ℤ (Fin 1) ℤ (fun _ => 5) = 5
  rw [MultilinearMap.mkPiAlgebra_apply]
  simp

/-- No linear model multiplies its inputs and weighs each closed circle by `2`: the created
circle of `cup_cap` would give `2 = 1`. -/
theorem no_circle_weight_two : ¬ ∃ A : LinearDirectedCircuitAlgebra.{0} ℤ, ∃ e : ∀ t, A.C t ≃ ℤ,
    ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
      (D : DirectedCircuitAlgebra.WiringDiagram ins out) (x : ∀ i, A.C (ins i)),
      e out (A.act D x) = 2 ^ D.circles * ∏ i, e (ins i) (x i) := by
  rintro ⟨A, e, he⟩
  have h := congrArg (e (0, 0)) (A.act_comp closure (fun _ => strand) (fun p => p.2.elim0))
  simp only [he, cup_cap, Fintype.prod_sigma] at h
  simp [closure, strand] at h

/-- The set version of a directed circuit algebra of modules. -/
def toSet {R : Type} [CommRing R] (A : LinearDirectedCircuitAlgebra.{u} R) :
    DirectedCircuitAlgebra.{u} where
  C := A.C
  act D x := A.act D x
  act_id := A.act_id
  act_comp := A.act_comp
  act_reindex := A.act_reindex

/-- The set version of the product model. -/
def prodSetModel : DirectedCircuitAlgebra.{0} := toSet prodModel

/-- The set version of the product model has the circuits `ℤ`. -/
theorem prodSetModel_C : prodSetModel.C = fun _ => ℤ :=
  rfl

/-- The undirected diagram underlying a directed one: the symmetric closure of `arc`, points read
through footnote 8's labels (`finSumFinEquiv`; an input's incoming points first), circles kept. -/
def toUndirected {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : DirectedCircuitAlgebra.WiringDiagram ins out) :
    CircuitAlgebra.WiringDiagram (fun i => (ins i).1 + (ins i).2) (out.1 + out.2) :=
  let ψ : ((Fin out.1 ⊕ Σ i, Fin (ins i).2) ⊕ (Fin out.2 ⊕ Σ i, Fin (ins i).1)) ≃
      (Fin (out.1 + out.2) ⊕ Σ i, Fin ((ins i).1 + (ins i).2)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv ((Equiv.sumComm _ _).trans
      ((Equiv.sigmaSumDistrib (fun i => Fin (ins i).1) fun i => Fin (ins i).2).symm.trans
        (Equiv.sigmaCongrRight fun _ => finSumFinEquiv))))
  let σ := (D.arc.sumCongr D.arc.symm).trans (Equiv.sumComm _ _)
  { pair := fun x => ψ (σ (ψ.symm x))
    pair_involutive := by
      intro x
      obtain ⟨y, rfl⟩ := ψ.surjective x
      rcases y with t | h <;> simp [σ]
    pair_ne := by
      intro x hx
      obtain ⟨y, rfl⟩ := ψ.surjective x
      simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at hx
      rcases y with t | h <;> simp [σ] at hx
    circles := D.circles }

/-- Under the forgetful map, `P` pairs boundary labels `0` with `2` and `1` with `3` (the
printed `1&3` and `2&4`, counted from `0`). -/
theorem toUndirected_P : (toUndirected P).pair (Sum.inl (0 : Fin 4)) = Sum.inl (2 : Fin 4) ∧
    (toUndirected P).pair (Sum.inl (1 : Fin 4)) = Sum.inl (3 : Fin 4) :=
  ⟨by decide, by decide⟩

open WiringDiagram

section Colours

variable {T U G : Type} {V : Type} (F : T ⊕ G ≃ U ⊕ G)

/-- Colours of the heads and glued points that do not change along a gluing. -/
abbrev GluedColouring (V : Type) : Type :=
  {f : U ⊕ G → V // ∀ g, f (F (Sum.inr g)) = f (Sum.inr g)}

variable {F}

/-- A colour is constant along a walk. -/
theorem GluedColouring.iterate (f : GluedColouring F V) (k : ℕ) (y : U ⊕ G) :
    f.1 ((gluingStep F)^[k] y) = f.1 y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases y with u | g
    exacts [rfl, f.2 g]

variable [Fintype G]

/-- A point off the cycles ends at a head. -/
theorem exists_head {g : G} (h : ¬ OnCycle F g) :
    ∃ u, (gluingStep F)^[Fintype.card G] (Sum.inr g) = Sum.inl u := by
  rcases hx : (gluingStep F)^[Fintype.card G] (Sum.inr g) with u | g'
  · exact ⟨u, rfl⟩
  · exact absurd ((onCycle_iff F g).mpr (by rw [hx]; rfl)) h

/-- The colour of a glued point made from colours of the heads and of the cycles. -/
noncomputable def glueColour (c : U → V) (q : Cycles F → V) (g : G) : V := by
  classical
  exact if h : OnCycle F g then q (cycleClass F g h) else c (exists_head h).choose

/-- Colours made from the heads and the cycles do not change along the gluing. -/
theorem glueColour_spec (c : U → V) (q : Cycles F → V) (g : G) :
    Sum.elim c (glueColour c q) (F (Sum.inr g)) = glueColour c q g := by
  by_cases h : OnCycle F g
  · obtain ⟨g', hg'⟩ := h.step
    have h' : OnCycle F g' := h.of_iterate (k := 1) hg'
    rw [hg', Sum.elim_inr, glueColour, glueColour, dif_pos h', dif_pos h]
    exact congrArg q (cycleClass_eq_of_iterate h h' (k := 1) hg').symm
  · have hs := (exists_head h).choose_spec
    have hfix : (gluingStep F)^[Fintype.card G] (F (Sum.inr g)) =
        (gluingStep F)^[Fintype.card G] (Sum.inr g) := by
      rw [show F (Sum.inr g) = gluingStep F (Sum.inr g) from rfl, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', hs]
      rfl
    rcases hg : F (Sum.inr g) with u | g'
    · rw [hg, hs, Function.iterate_fixed rfl] at hfix
      rw [Sum.elim_inl, glueColour, dif_neg h, Sum.inl_injective hfix]
    · rw [hg, hs] at hfix
      have h' : ¬ OnCycle F g' := fun h' => by simpa [hfix] using h' (Fintype.card G)
      rw [Sum.elim_inr, glueColour, glueColour, dif_neg h', dif_neg h]
      exact congrArg c (Sum.inl_injective ((exists_head h').choose_spec.symm.trans hfix))

/-- Colours constant along a gluing: a colour for each head and one for each cycle. -/
noncomputable def gluedEquiv : GluedColouring F V ≃ (U → V) × (Cycles F → V) where
  toFun f := (fun u => f.1 (Sum.inl u),
    Quot.lift (fun g => f.1 (Sum.inr g.1)) fun a b hab => by rw [← f.2 a.1, hab])
  invFun p := ⟨Sum.elim p.1 (glueColour p.1 p.2), fun g => glueColour_spec p.1 p.2 g⟩
  left_inv f := by
    refine Subtype.ext (funext ?_)
    rintro (u | g)
    · rfl
    · show glueColour _ _ g = f.1 (Sum.inr g)
      rw [glueColour]
      by_cases h : OnCycle F g
      · rw [dif_pos h]
        rfl
      · rw [dif_neg h]
        show f.1 (Sum.inl _) = _
        rw [← (exists_head h).choose_spec, f.iterate]
  right_inv p := by
    refine Prod.ext (funext fun u => rfl) (funext fun q => ?_)
    obtain ⟨g, h, rfl⟩ := cycleClass_surjective F q
    show glueColour p.1 p.2 g = _
    rw [glueColour, dif_pos h]

/-- The colour at a tail is the colour at the end of its walk. -/
theorem GluedColouring.tail (f : GluedColouring F V) (t : T) :
    f.1 (F (Sum.inl t)) = f.1 (Sum.inl (walkEquiv F t)) := by
  rw [← f.iterate (Fintype.card G) (F (Sum.inl t))]
  exact congrArg f.1 (Sum.inl_getLeft _ _).symm

end Colours

variable {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}

/-- A colouring of the arcs of `D` by `V`, given on the heads, with the colours `a` at the outer
incoming points and `b` at the outer outgoing ones. -/
abbrev Colouring {V : Type} (D : WiringDiagram ins out) (a : Fin out.1 → V) (b : Fin out.2 → V) :
    Type :=
  {c : Fin out.2 ⊕ (Σ i, Fin (ins i).1) → V //
    (∀ k, c (D.arc (Sum.inl k)) = a k) ∧ ∀ k, c (Sum.inl k) = b k}

/-- The colours at the incoming points of input `i`. -/
abbrev Colouring.inColour {V : Type} {D : WiringDiagram ins out} {a : Fin out.1 → V}
    {b : Fin out.2 → V} (c : Colouring D a b) (i : ι) : Fin (ins i).1 → V :=
  fun k => c.1 (Sum.inr ⟨i, k⟩)

/-- The colours at the outgoing points of input `i`. -/
abbrev Colouring.outColour {V : Type} {D : WiringDiagram ins out} {a : Fin out.1 → V}
    {b : Fin out.2 → V} (c : Colouring D a b) (i : ι) : Fin (ins i).2 → V :=
  fun k => c.1 (D.arc (Sum.inr ⟨i, k⟩))

/-- A tensor of type `t` on `R^n`, by its coefficients. -/
abbrev Tensor (R : Type) (n : ℕ) (t : ℕ × ℕ) : Type :=
  (Fin t.1 → Fin n) → (Fin t.2 → Fin n) → R

variable (R : Type) [CommRing R] (n : ℕ)

open scoped Classical in
/-- Contraction along the arcs: sum over their colours, and `n` for each circle. -/
noncomputable def contract (D : WiringDiagram ins out) :
    MultilinearMap R (fun i => Tensor R n (ins i)) (Tensor R n out) :=
  MultilinearMap.pi fun a => MultilinearMap.pi fun b => (n : R) ^ D.circles •
    ∑ c : Colouring D a b, (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i =>
      (LinearMap.proj (c.outColour i) : ((Fin (ins i).2 → Fin n) → R) →ₗ[R] R).comp
        (LinearMap.proj (c.inColour i))

open scoped Classical in
/-- The coefficients of a contraction. -/
theorem contract_apply (D : WiringDiagram ins out) (x : ∀ i, Tensor R n (ins i))
    (a : Fin out.1 → Fin n) (b : Fin out.2 → Fin n) :
    contract R n D x a b =
      (n : R) ^ D.circles * ∑ c : Colouring D a b, ∏ i, x i (c.inColour i) (c.outColour i) := by
  simp [contract]

open scoped Classical in
/-- A contraction as a sum over any type equivalent to that of the colourings. -/
theorem contract_eq_sum {α : Type} [Fintype α] (D : WiringDiagram ins out)
    (x : ∀ i, Tensor R n (ins i)) (a : Fin out.1 → Fin n) (b : Fin out.2 → Fin n)
    (e : Colouring D a b ≃ α) :
    contract R n D x a b = (n : R) ^ D.circles *
      ∑ s, ∏ i, x i ((e.symm s).inColour i) ((e.symm s).outColour i) := by
  rw [contract_apply]
  exact congrArg (_ * ·) (Fintype.sum_equiv e _ _ fun c => by rw [e.symm_apply_apply])

/-- The colourings of the identity: one, copying the boundary. -/
def idColouring (t : ℕ × ℕ) {V : Type} (a : Fin t.1 → V) (b : Fin t.2 → V) :
    Colouring (WiringDiagram.id t) a b ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.elim b fun p => a p.2, fun _ => rfl, fun _ => rfl⟩
  left_inv c := by
    refine Subtype.ext (funext ?_)
    rintro (k | ⟨i, k⟩)
    · exact (c.2.2 k).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (c.2.1 k).symm
  right_inv _ := rfl

/-- Colourings of a renumbered diagram are those of the diagram. -/
def reindexColouring {ι' : Type} [Fintype ι'] (e : ι ≃ ι') (D : WiringDiagram ins out) {V : Type}
    (a : Fin out.1 → V) (b : Fin out.2 → V) : Colouring D a b ≃ Colouring (D.reindex e) a b :=
  Equiv.subtypeEquiv (Equiv.arrowCongr ((Equiv.refl _).sumCongr
    (Equiv.sigmaCongrLeft' (β := fun i => Fin (ins i).1) e)) (Equiv.refl V)) fun c => by
      refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun k => Iff.rfl)
      simp [WiringDiagram.reindex]

variable {κ : ι → Type} [∀ j, Fintype (κ j)] {ins' : ∀ j, κ j → ℕ × ℕ}

/-- The colourings of the pieces, glued. -/
noncomputable def stagedColouring (D : WiringDiagram ins out)
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) {V : Type} (a : Fin out.1 → V)
    (b : Fin out.2 → V) :
    (Σ c : Colouring D a b, ∀ j, Colouring (Ds j) (c.inColour j) (c.outColour j)) ≃
      {f : GluedColouring (glue D Ds) V // (∀ k, f.1 (glue D Ds (Sum.inl (Sum.inl k))) = a k) ∧
        ∀ k, f.1 (Sum.inl (Sum.inl k)) = b k} :=
  Equiv.ofBijective (fun p => ⟨⟨Sum.elim
      (Sum.elim (fun k => p.1.1 (Sum.inl k)) fun r => (p.2 r.1.1).1 (Sum.inr ⟨r.1.2, r.2⟩))
      (Sum.elim (fun r => (p.2 r.1).1 (Sum.inl r.2)) fun r => p.1.1 (Sum.inr r)), by
    rintro (⟨j, k⟩ | ⟨j, k⟩)
    · have h := (p.2 j).2.2 k
      rw [glue_inr_inl]
      rcases hd : D.arc (Sum.inr ⟨j, k⟩) with v | v <;>
        simp [Colouring.outColour, hd] at h ⊢ <;> exact h.symm
    · have h := (p.2 j).2.1 k
      rw [glue_inr_inr]
      rcases hd : (Ds j).arc (Sum.inl k) with v | v <;>
        simp [Colouring.inColour, hd] at h ⊢ <;> exact h⟩, by
    intro k
    have h := p.1.2.1 k
    show Sum.elim _ _ (glue D Ds (Sum.inl (Sum.inl k))) = _
    rw [glue_inl_inl]
    rcases hd : D.arc (Sum.inl k) with v | v <;> simp [hd] at h ⊢ <;> exact h,
    p.1.2.2⟩) (by
    refine ⟨?_, fun f => ?_⟩
    · rintro ⟨c, d⟩ ⟨c', d'⟩ h
      have h' := fun z => congrFun (congrArg (fun f => f.1.1) h) z
      obtain rfl : c = c' := Subtype.ext (funext fun z => by
        rcases z with v | v
        exacts [h' (Sum.inl (Sum.inl v)), h' (Sum.inr (Sum.inr v))])
      refine congrArg _ (funext fun j => Subtype.ext (funext fun z => ?_))
      rcases z with v | ⟨k, v⟩
      exacts [h' (Sum.inr (Sum.inl ⟨j, v⟩)), h' (Sum.inl (Sum.inr ⟨⟨j, k⟩, v⟩))]
    · let c : Fin out.2 ⊕ (Σ i, Fin (ins i).1) → V :=
        Sum.elim (fun k => f.1.1 (Sum.inl (Sum.inl k))) (fun r => f.1.1 (Sum.inr (Sum.inr r)))
      have hc : ∀ z, c z =
          f.1.1 (Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun q => Sum.inr (Sum.inr q)) z) := by
        rintro (v | v) <;> rfl
      let d : ∀ j, Fin (ins j).2 ⊕ (Σ k, Fin (ins' j k).1) → V := fun j =>
        Sum.elim (fun k => f.1.1 (Sum.inr (Sum.inl ⟨j, k⟩)))
          (fun r => f.1.1 (Sum.inl (Sum.inr ⟨⟨j, r.1⟩, r.2⟩)))
      have hd : ∀ j z, d j z = f.1.1 (Sum.elim (fun b => Sum.inr (Sum.inl ⟨j, b⟩))
          (fun q => Sum.inl (Sum.inr ⟨⟨j, q.1⟩, q.2⟩)) z) := by
        rintro j (v | v) <;> rfl
      refine ⟨⟨⟨c, fun k => ?_, f.2.2⟩, fun j => ⟨d j, fun k => ?_, fun k => ?_⟩⟩, ?_⟩
      · rw [hc, ← glue_inl_inl D Ds k]
        exact f.2.1 k
      · rw [hd, ← glue_inr_inr D Ds j k]
        exact f.1.2 _
      · show f.1.1 (Sum.inr (Sum.inl ⟨j, k⟩)) = c (D.arc (Sum.inr ⟨j, k⟩))
        rw [hc, ← glue_inr_inl D Ds ⟨j, k⟩]
        exact (f.1.2 _).symm
      · refine Subtype.ext (Subtype.ext (funext ?_))
        rintro ((v | ⟨⟨j, k⟩, v⟩) | (⟨j, v⟩ | v)) <;> rfl)

/-- Glued colourings with the boundary colours `a`, `b`: a colouring of the composite and a colour
for each new circle. -/
noncomputable def compColouring (D : WiringDiagram ins out)
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) {V : Type} (a : Fin out.1 → V)
    (b : Fin out.2 → V) :
    {f : GluedColouring (glue D Ds) V // (∀ k, f.1 (glue D Ds (Sum.inl (Sum.inl k))) = a k) ∧
        ∀ k, f.1 (Sum.inl (Sum.inl k)) = b k} ≃
      Colouring (D.comp Ds) a b × (Cycles (glue D Ds) → V) :=
  ((gluedEquiv (F := glue D Ds) (V := V)).subtypeEquiv
    (q := fun p : ((_ → V) × (Cycles (glue D Ds) → V)) =>
      (∀ k, p.1 ((D.comp Ds).arc (Sum.inl k)) = a k) ∧ ∀ k, p.1 (Sum.inl k) = b k) fun f =>
    and_congr (forall_congr' fun k => by rw [f.tail]; rfl) Iff.rfl).trans
  { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
    invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

open scoped Classical in
/-- Contraction respects gluing. -/
theorem contract_comp (D : WiringDiagram ins out) (Ds : ∀ j, WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, Tensor R n (ins' p.1 p.2)) :
    contract R n (D.comp Ds) x =
      contract R n D fun j => contract R n (Ds j) fun i => x ⟨j, i⟩ := by
  funext a b
  have := Fintype.ofFinite (GluedColouring (glue D Ds) (Fin n))
  have := Fintype.ofFinite (Cycles (glue D Ds))
  let W : GluedColouring (glue D Ds) (Fin n) → R := fun f =>
    ∏ p, x p (fun k => f.1 (Sum.inl (Sum.inr ⟨p, k⟩)))
      (fun k => f.1 (glue D Ds (Sum.inl (Sum.inr ⟨p, k⟩))))
  have hglue : ∑ f : {f : GluedColouring (glue D Ds) (Fin n) //
      (∀ k, f.1 (glue D Ds (Sum.inl (Sum.inl k))) = a k) ∧
        ∀ k, f.1 (Sum.inl (Sum.inl k)) = b k}, W f.1 =
      (n : R) ^ cycleCount (glue D Ds) * ∑ c : Colouring (D.comp Ds) a b,
        ∏ i, x i (c.inColour i) (c.outColour i) := by
    rw [Fintype.sum_equiv (compColouring D Ds a b) (fun f => W f.1)
      (fun p => ∏ i, x i (p.1.inColour i) (p.1.outColour i)) fun f => ?_]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cycleCount_eq_card, ← Nat.cast_pow]
      congr 2
      rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
    · refine Finset.prod_congr rfl fun p _ => congrArg (x p _) (funext fun k => f.1.tail _)
  have hsplit : ∑ c : Colouring D a b, ∑ d : ∀ j, Colouring (Ds j) (c.inColour j) (c.outColour j),
      ∏ j, ∏ k, x ⟨j, k⟩ ((d j).inColour k) ((d j).outColour k) =
      ∑ f : {f : GluedColouring (glue D Ds) (Fin n) //
        (∀ k, f.1 (glue D Ds (Sum.inl (Sum.inl k))) = a k) ∧
          ∀ k, f.1 (Sum.inl (Sum.inl k)) = b k}, W f.1 := by
    rw [← Fintype.sum_sigma' fun (c : Colouring D a b)
      (d : ∀ j, Colouring (Ds j) (c.inColour j) (c.outColour j)) =>
        ∏ j, ∏ k, x ⟨j, k⟩ ((d j).inColour k) ((d j).outColour k)]
    refine Fintype.sum_equiv (stagedColouring D Ds a b) _ _ fun p => ?_
    rw [← Fintype.prod_sigma' fun j k => x ⟨j, k⟩ ((p.2 j).inColour k) ((p.2 j).outColour k)]
    refine Finset.prod_congr rfl fun ⟨j, k⟩ _ => congrArg (x _ _) (funext fun v => ?_)
    show (p.2 j).1 ((Ds j).arc (Sum.inr ⟨k, v⟩)) = Sum.elim _ _ (glue D Ds _)
    rw [glue_inl_inr]
    rcases (Ds j).arc (Sum.inr ⟨k, v⟩) with w | w <;> rfl
  rw [contract_apply, contract_apply]
  simp only [contract_apply, Finset.prod_mul_distrib, Fintype.prod_sum, ← Finset.mul_sum, hsplit,
    hglue, comp_circles, pow_add, Finset.prod_pow_eq_pow_sum, mul_assoc]
  congr!

/-- Contraction along the identity diagram is the identity. -/
theorem contract_id (t : ℕ × ℕ) (x : Tensor R n t) (a : Fin t.1 → Fin n) (b : Fin t.2 → Fin n) :
    contract R n (WiringDiagram.id t) (fun _ => x) a b = x a b := by
  rw [contract_eq_sum R n _ _ a b (idColouring t a b)]
  simp [idColouring, WiringDiagram.id]
  rfl

/-- Tensor contraction: a linear directed circuit algebra in which the arcs matter. -/
noncomputable def tensorModel : LinearDirectedCircuitAlgebra.{0} R where
  C := Tensor R n
  act D := contract R n D
  act_id t x := funext fun a => funext fun b => contract_id R n t x a b
  act_comp D _ _ _ Ds x := contract_comp R n D Ds x
  act_reindex := by
    classical
    intro ι ι' _ _ ins out e D x
    funext a b
    rw [contract_apply, contract_apply]
    refine congrArg (_ * ·) (Fintype.sum_equiv (reindexColouring e D a b) _ _ fun c => ?_).symm
    refine (Fintype.prod_equiv e.symm _ _ fun i => congrArg₂ (x (e.symm i)) ?_ ?_).symm <;> funext k
    · rfl
    · exact congrArg c.1 (Equiv.symm_apply_apply _ _)

/-- A colouring of no inputs is fixed by the outer colours. -/
theorem colouring_noInput_unique {D : WiringDiagram Fin.elim0 out} {V : Type}
    {a : Fin out.1 → V} {b : Fin out.2 → V} (c c' : Colouring D a b) : c = c' := by
  refine Subtype.ext (funext ?_)
  rintro (k | ⟨i, _⟩)
  exacts [(c.2.2 k).trans (c'.2.2 k).symm, i.elim0]

/-- The contraction along `P` is the identity of `R² ⊗ R²` and along `Q` the exchange: they
differ at the colours `(0, 1)`, `(0, 1)`, so this model sees the arcs. -/
theorem tensor_P_ne_Q :
    (tensorModel ℤ 2).act P (fun i => i.elim0) (fun k => k) (fun k => k) = (1 : ℤ) ∧
      (tensorModel ℤ 2).act Q (fun i => i.elim0) (fun k => k) (fun k => k) = (0 : ℤ) := by
  constructor
  · let c₀ : Colouring P (V := Fin 2) (fun k => k) fun k => k :=
      ⟨Sum.elim (fun k => k) fun r => r.1.elim0, fun k => rfl, fun k => rfl⟩
    refine (contract_eq_sum ℤ 2 P _ _ _ (α := Unit)
      ⟨fun _ => (), fun _ => c₀, fun c => colouring_noInput_unique _ c, fun _ => rfl⟩).trans ?_
    simp [P]
  · have : IsEmpty (Colouring Q (V := Fin 2) (fun k => k) fun k => k) := ⟨fun c => by
      have h := c.2.1 0
      rw [show Q.arc (Sum.inl 0) = Sum.inl 1 from rfl, c.2.2 1] at h
      exact absurd h (by decide)⟩
    refine (contract_eq_sum ℤ 2 Q _ _ _ (Equiv.equivEmpty _)).trans ?_
    simp

/-- The arcs of `inSeries`: outer incoming to input `0`, then input `1`, then outer outgoing. -/
def seriesArc : Fin 1 ⊕ (Σ _ : Fin 2, Fin 1) → Fin 1 ⊕ (Σ _ : Fin 2, Fin 1)
  | Sum.inl _ => Sum.inr ⟨0, 0⟩
  | Sum.inr ⟨i, _⟩ => if i = 0 then Sum.inr ⟨1, 0⟩ else Sum.inl 0

/-- Two inputs of type `(1, 1)` one after the other. -/
noncomputable def inSeries : WiringDiagram (fun _ : Fin 2 => ((1, 1) : ℕ × ℕ)) (1, 1) where
  arc := Equiv.ofBijective seriesArc ⟨by unfold Function.Injective; decide,
    by unfold Function.Surjective; decide⟩
  circles := 0

/-- Two inputs in series contract to the product of their matrices, in the order of the
arrows. -/
theorem tensor_inSeries (R : Type) [CommRing R] (n : ℕ) (x : Fin 2 → Tensor R n (1, 1))
    (a b : Fin 1 → Fin n) :
    (tensorModel R n).act inSeries x a b = ∑ m : Fin n, x 0 a (fun _ => m) * x 1 (fun _ => m) b := by
  let e : Colouring inSeries a b ≃ Fin n :=
    { toFun := fun c => c.1 (Sum.inr ⟨1, 0⟩)
      invFun := fun m => ⟨Sum.elim b fun r => if r.1 = 0 then a 0 else m,
        fun k => by obtain rfl : k = 0 := Subsingleton.elim _ _; rfl, fun _ => rfl⟩
      left_inv := fun c => by
        refine Subtype.ext (funext ?_)
        rintro (k | ⟨i, k⟩)
        · exact (c.2.2 k).symm
        · obtain rfl : k = 0 := Subsingleton.elim _ _
          fin_cases i
          exacts [(c.2.1 0).symm, rfl]
      right_inv := fun _ => rfl }
  refine (contract_eq_sum R n inSeries x a b e).trans ?_
  rw [show inSeries.circles = 0 from rfl, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  generalize hc : e.symm m = c
  obtain rfl : e c = m := by rw [← hc, e.apply_symm_apply]
  rw [Fin.prod_univ_two]
  refine congrArg₂ (· * ·) (congrArg₂ (x 0) ?_ ?_) (congrArg₂ (x 1) ?_ ?_) <;> funext k <;>
    obtain rfl : k = 0 := Subsingleton.elim _ _
  exacts [c.2.1 0, rfl, rfl, c.2.2 0]

/-- the trace of one strand is `n`, the weight of the circle that `comp` creates. -/
theorem tensor_trace_strand (R : Type) [CommRing R] (n : ℕ) :
    (tensorModel R n).act closure (fun _ => (tensorModel R n).act strand fun i => i.elim0)
      Fin.elim0 Fin.elim0 = (n : R) := by
  classical
  refine (congrFun (congrFun ((tensorModel R n).act_comp closure (fun _ => strand)
    fun p => p.2.elim0).symm _) _).trans ?_
  let c₀ : Colouring (closure.comp fun _ => strand) (V := Fin n) Fin.elim0 Fin.elim0 :=
    ⟨Sum.elim Fin.elim0 fun r => r.1.2.elim0, fun k => k.elim0, fun k => k.elim0⟩
  have huniq : ∀ c, c₀ = c := fun c => Subtype.ext (funext fun z => by
    rcases z with k | ⟨⟨_, i⟩, _⟩
    exacts [k.elim0, i.elim0])
  refine (contract_eq_sum R n _ _ _ _ (α := Unit)
    ⟨fun _ => (), fun _ => c₀, huniq, fun _ => rfl⟩).trans ?_
  rw [cup_cap, Fintype.sum_unique, pow_one,
    Finset.prod_eq_one fun p _ => p.2.elim0, mul_one]

/-- One input of type `(2, 2)` entered with the strands exchanged. -/
def cross : WiringDiagram (fun _ : Fin 1 => ((2, 2) : ℕ × ℕ)) (2, 2) where
  arc :=
    { toFun := fun
        | Sum.inl a => Sum.inr ⟨0, Equiv.swap 0 1 a⟩
        | Sum.inr ⟨_, b⟩ => Sum.inl b
      invFun := fun
        | Sum.inl b => Sum.inr ⟨0, b⟩
        | Sum.inr ⟨_, a⟩ => Sum.inl (Equiv.swap 0 1 a)
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- Composition follows both diagrams: the exchange of the exchange `Q` has the arcs of `P`,
and the exchange of `P` those of `Q`. -/
theorem cross_comp_arc :
    (cross.comp fun _ => Q).arc (Sum.inl 0) = Sum.inl 0 ∧
      (cross.comp fun _ => P).arc (Sum.inl 0) = Sum.inl 1 :=
  ⟨walkEquiv_eq_of_iterate _ _ _ 2 rfl, walkEquiv_eq_of_iterate _ _ _ 2 rfl⟩

/-- Where the first incoming point goes in an element of the free algebra. -/
def freeArc {G : ℕ → ℕ → Type} : (Free G).C (2, 2) → Fin 2 ⊕ Unit :=
  Quot.lift (fun a => (a.2.2.1.arc (Sum.inl 0)).map (fun b => b) fun _ => ()) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    show _ = ((a.2.2.1.reindex e).arc (Sum.inl 0)).map (fun b => b) fun _ => ()
    rcases hd : a.2.2.1.arc (Sum.inl 0) with v | v <;> simp [WiringDiagram.reindex, hd]

/-- An element of the free algebra without generators. -/
def bare (G : ℕ → ℕ → Type) (D : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (2, 2)) :
    (Free G).C (2, 2) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i, D, fun i => i.elim0⟩

/-- In the free algebra `P` and `Q` differ, and the exchange carries `Q` to an element with
the arcs of `P`. -/
theorem free_sees_arcs (G : ℕ → ℕ → Type) :
    bare G P ≠ bare G Q ∧
      freeArc ((Free G).act cross fun _ => bare G Q) = freeArc (bare G P) := by
  refine ⟨fun h => absurd (congrArg freeArc h)
    (show (Sum.inl 0 : Fin 2 ⊕ Unit) ≠ Sum.inl 1 by decide), ?_⟩
  refine (congrArg freeArc (freeAct_mk cross
    (fun _ => (⟨0, fun i : Fin 0 => Fin.elim0 i, Q, fun i => i.elim0⟩ : FreeTerm G (2, 2)))
    (⟨fun p => p.2.elim0, fun i => i.elim0, fun p => p.2.elim0, fun i => i.elim0⟩ :
      (Σ _ : Fin 1, Fin 0) ≃ Fin 0))).trans ?_
  show (((cross.comp fun _ => Q).reindex _).arc (Sum.inl 0)).map (fun b => b) (fun _ => ()) =
    Sum.inl 0
  simp [WiringDiagram.reindex, cross_comp_arc.1]

/-- A diagram of type `(0, 0)` without inputs and with `k` circles. -/
def loops (k : ℕ) : WiringDiagram Fin.elim0 (0, 0) where
  arc := (Equiv.refl (Fin 0)).sumCongr (Equiv.equivOfIsEmpty _ _)
  circles := k

/-- Some directed circuit algebra tells `P` from `Q`. -/
theorem exists_model_sees_arcs : ∃ A : DirectedCircuitAlgebra.{0},
    A.act P (fun i => i.elim0) ≠ A.act Q (fun i => i.elim0) :=
  ⟨toSet (tensorModel ℤ 2), fun h => one_ne_zero (α := ℤ)
    (tensor_P_ne_Q.1.symm.trans ((congrFun (congrFun h _) _).trans tensor_P_ne_Q.2))⟩

/-- Some directed circuit algebra tells one circle from none. -/
theorem exists_model_sees_circles : ∃ A : DirectedCircuitAlgebra.{0},
    A.act (loops 1) (fun i => i.elim0) ≠ A.act (loops 0) (fun i => i.elim0) := by
  refine ⟨toSet (tensorModel ℤ 2), fun h => ?_⟩
  have h' : contract ℤ 2 (loops 1) (fun i => i.elim0) Fin.elim0 Fin.elim0 =
      contract ℤ 2 (loops 0) (fun i => i.elim0) Fin.elim0 Fin.elim0 :=
    congrFun (congrFun h Fin.elim0) Fin.elim0
  have hu : ∀ k, ∀ c : Colouring (loops k) (V := Fin 2) Fin.elim0 Fin.elim0,
      (⟨Sum.elim Fin.elim0 fun r => r.1.elim0, fun k => k.elim0, fun k => k.elim0⟩ :
        Colouring (loops k) Fin.elim0 Fin.elim0) = c := fun k c => colouring_noInput_unique _ c
  rw [contract_eq_sum ℤ 2 (loops 1) _ _ _ (α := Unit) ⟨fun _ => (), fun _ => _, hu 1, fun _ => rfl⟩,
    contract_eq_sum ℤ 2 (loops 0) _ _ _ (α := Unit) ⟨fun _ => (), fun _ => _, hu 0, fun _ => rfl⟩]
    at h'
  simp [loops] at h'

/-- Two inputs without end points, in a diagram without arcs or circles. -/
def pair : WiringDiagram (fun _ : Fin 2 => ((0, 0) : ℕ × ℕ)) (0, 0) where
  arc := Equiv.refl _
  circles := 0

/-- A diagram acts by a multilinear map, so zero in every input gives zero. -/
theorem linear_act_pair_zero {R : Type} [CommRing R] (A : LinearDirectedCircuitAlgebra.{0} R) :
    A.act pair (fun _ => 0) = 0 :=
  (A.act pair).map_coord_zero 0 rfl

/-- The identity diagram acts injectively in the linear case too. -/
theorem linear_act_id_ne (A : LinearDirectedCircuitAlgebra.{0} ℤ) (x y : A.C (1, 1)) (h : x ≠ y) :
    A.act (WiringDiagram.id (1, 1)) (fun _ => x) ≠ A.act (WiringDiagram.id (1, 1)) (fun _ => y) := by
  rwa [A.act_id, A.act_id]

end DirectedCircuitAlgebra.Sanity
