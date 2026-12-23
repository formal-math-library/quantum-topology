import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# The value of a diagram read on its threads

A thread is a part of a component that is monotone in the height. When the points of a diagram are
sorted into threads, the composite value is the product of the values of the levels, every one
placed on the threads through its upper cut, with the threads joined into the components.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.threadPlace`: the place of a thread above a level.
* `FiniteTypeFoundations.QTangleDecomposition.IsThreading`: the points sorted into threads.
* `FiniteTypeFoundations.QTangleDecomposition.IsThreading.compositeValue_eq`.
* `FiniteTypeFoundations.pull_value_crossing`: a crossing on threads.
* `FiniteTypeFoundations.pull_value_move`: a move of brackets on threads.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue SupportedOn rMatrix)
open Kontsevich (Level)

variable {R : Type*} [CommRing R]

/-- Factors on pieces that go down glue to the product of what they glue to. -/
theorem glue_prod_of_decreasing {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ]
    {p : ι → κ × ℕ} (hp : Function.Injective p) {n : ℕ} (y : Fin n → CompletedChordAlgebra R ι)
    (S : Fin n → Set ι) (hy : ∀ j, SupportedOn R (S j) (y j))
    (h : ∀ j k, j < k → ∀ a ∈ S j, ∀ b ∈ S k, (p a).1 = (p b).1 → (p b).2 < (p a).2) :
    glue R p (fun _ => false) (List.ofFn y).prod =
      (List.ofFn fun j => glue R p (fun _ => false) (y j)).prod := by
  induction n with
  | zero => simpa using CompletedChordAlgebra.glue_one hp _
  | succ n ih =>
    have hone : ∀ T : Set ι, SupportedOn R T (1 : CompletedChordAlgebra R ι) := fun T => by
      have h1 := CompletedChordAlgebra.supportedOn_pull (R := R)
        (fun _ : ι => (none : Option ι)) (1 : CompletedChordAlgebra R ι)
      rw [map_one] at h1
      exact h1.mono fun a ha => absurd rfl ha
    have hrest : SupportedOn R (⋃ k : Fin n, S k.succ) (List.ofFn fun k => y k.succ).prod := by
      have key : ∀ l : List (CompletedChordAlgebra R ι),
          (∀ a ∈ l, SupportedOn R (⋃ k : Fin n, S k.succ) a) →
            SupportedOn R (⋃ k : Fin n, S k.succ) l.prod := by
        intro l
        induction l with
        | nil => exact fun _ => by rw [List.prod_nil]; exact hone _
        | cons a l ihl =>
          intro hl
          rw [List.prod_cons]
          exact CompletedChordAlgebra.SupportedOn.mul (hl a List.mem_cons_self)
            (ihl fun b hb => hl b (List.mem_cons_of_mem _ hb))
      refine key _ fun a ha => ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact CompletedChordAlgebra.SupportedOn.mono
        (fun z hz => Set.mem_iUnion.mpr ⟨k, hz⟩) (hy k.succ)
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      CompletedChordAlgebra.glue_mul_of_supportedOn hp (fun a ha b hb hab => ?_) (hy 0) hrest,
      ih (fun k => y k.succ) (fun k => S k.succ) (fun k => hy k.succ)
        fun j k hjk => h _ _ (Fin.succ_lt_succ_iff.mpr hjk)]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    exact Or.inl (h 0 k.succ (Fin.succ_pos k) a ha b hk hab)

namespace QTangleDecomposition

variable {X : Type} {ι : Type} [DecidableEq ι]

/-- The place on the cut above the level `j` of the thread `a`, the points being sorted by `t`. -/
def threadPlace (D : QTangleDecomposition X) (t : ℕ × ℕ → ι) (j : Fin D.levels.length) (a : ι) :
    Option (Fin D.levels[j].shape.width) :=
  (List.finRange D.levels[j].shape.width).find? fun i => t ((j : ℕ), (i : ℕ)) == a

/-- The map `t` sorts the points of `D` into threads, the thread `a` being the piece number
`(P a).2` of the component `(P a).1`, directed downwards where `r a` holds. -/
structure IsThreading (D : QTangleDecomposition X) (t : ℕ × ℕ → ι) (P : ι → X × ℕ) (r : ι → Bool) :
    Prop where
  /-- A thread meets a cut once. -/
  inj : ∀ s ∈ QTangle.points D.top D.levels, ∀ s' ∈ QTangle.points D.top D.levels,
    t s = t s' → s.1 = s'.1 → s.2 = s'.2
  /-- A point is on the component of its thread. -/
  mem : ∀ s ∈ QTangle.points D.top D.levels, s ∈ D.walk (P (t s)).1
  /-- Along a component the threads follow each other, and each is run through in its
  direction. -/
  order : ∀ s ∈ QTangle.points D.top D.levels, ∀ s' ∈ QTangle.points D.top D.levels,
    (P (t s)).1 = (P (t s')).1 →
      (D.walk (P (t s)).1).idxOf s < (D.walk (P (t s)).1).idxOf s' →
        (P (t s)).2 < (P (t s')).2 ∨
          (t s = t s' ∧ if r (t s) then s.1 < s'.1 else s'.1 < s.1)
  /-- The direction of a thread is that of its points. -/
  turned : ∀ s ∈ QTangle.points D.top D.levels, r (t s) = !D.isUp s

/-- A point above a level is a point of the diagram. -/
theorem mem_points_above (D : QTangleDecomposition X) (j : Fin D.levels.length)
    (i : Fin D.levels[j].shape.width) : ((j : ℕ), (i : ℕ)) ∈ QTangle.points D.top D.levels :=
  mem_points_iff.mpr ⟨j.2.le, by rw [width_eq_length_dirs D j]; exact i.2⟩

/-- **The composite value read on the threads.** -/
theorem IsThreading.compositeValue_eq [Fintype ι] [DecidableEq X] [Algebra ℚ R]
    {D : QTangleDecomposition X} {t : ℕ × ℕ → ι} {P : ι → X × ℕ} {r : ι → Bool}
    (h : D.IsThreading t P r) (hP : Function.Injective P)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.compositeValue Φ = glue R P r
      (List.ofFn fun j => pull R (D.threadPlace t j) (D.levels[j].shape.value Φ)).prod := by
  set n := D.levels.length with hn
  let q : D.Strand → ι × ℕ := fun s => (t s.1, n - s.1.1)
  have hle : ∀ s : D.Strand, s.1.1 ≤ n := fun s => (mem_points_iff.mp s.2).1
  have hq : Function.Injective q := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    have e : a.1.1 = b.1.1 := by have := hle a; have := hle b; omega
    exact Subtype.ext (Prod.ext e (h.inj _ a.2 _ b.2 h1 e))
  have hcomp : ∀ s : D.Strand, D.componentOf s = (P (t s.1)).1 := fun s =>
    (D.componentOf_eq_iff s _).mpr (h.mem _ s.2)
  have hglue : ∀ v, glue R P r (glue R q (fun _ => false) v) =
      glue R D.piece (fun s => !D.isUp s.1) v := by
    intro v
    refine CompletedChordAlgebra.glue_glue R hq hP _ _ (piece_injective D) hcomp ?_
      (fun a => by simp [q, h.turned _ a.2]) v
    intro a b hab hlt
    have hab' : (P (t a.1)).1 = (P (t b.1)).1 := by rw [← hcomp, ← hcomp]; exact hab
    have hlt' : (D.walk (P (t a.1)).1).idxOf a.1 < (D.walk (P (t a.1)).1).idxOf b.1 := by
      have e : (D.walk (D.componentOf a)).idxOf a.1 < (D.walk (D.componentOf b)).idxOf b.1 := hlt
      rwa [hcomp, hcomp, ← hab'] at e
    refine (h.order _ a.2 _ b.2 hab' hlt').imp_right fun h' => ⟨h'.1, ?_⟩
    have := hle a
    have := hle b
    have h2 := h'.2
    simp only [q]
    split_ifs at h2 ⊢ <;> omega
  unfold compositeValue
  rw [← hglue]
  refine congrArg (glue R P r) ?_
  rw [glue_prod_of_decreasing hq (D.levelValue Φ) (fun j => {s | s.1.1 = (j : ℕ)})
    (fun j => (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => ?_)
    fun j k hjk a ha b hb _ => ?_]
  · refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    let e : Fin D.levels[j].shape.width → D.Strand := fun i => ⟨_, D.mem_points_above j i⟩
    have he : ∀ (k : D.Strand) i,
        (if hk : k.1.1 = (j : ℕ) ∧ k.1.2 < D.levels[j].shape.width then
          some (⟨k.1.2, hk.2⟩ : Fin D.levels[j].shape.width) else none) = some i ↔ e i = k := by
      intro k i
      constructor
      · intro hk
        split_ifs at hk with hk'
        cases hk
        exact Subtype.ext (Prod.ext hk'.1.symm rfl)
      · rintro rfl
        exact dif_pos ⟨rfl, i.2⟩
    have hf : ∀ a i, D.threadPlace t j a = some i ↔ t (e i).1 = a := by
      intro a i
      simp only [threadPlace, e]
      constructor
      · intro hi
        simpa using List.find?_some hi
      · intro hi
        obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp
          ((List.find?_isSome (xs := List.finRange D.levels[j].shape.width)
            (p := fun i => t ((j : ℕ), (i : ℕ)) == a)).mpr
            ⟨i, List.mem_finRange _, by simpa using hi⟩)
        have h1 : t ((j : ℕ), (i' : ℕ)) = a := by simpa using List.find?_some hi'
        rw [hi', Fin.ext (h.inj _ (D.mem_points_above j i') _ (D.mem_points_above j i)
          (h1.trans hi.symm) rfl)]
    unfold levelValue
    rw [CompletedChordAlgebra.glue_pull_of_injective he hq]
    conv_rhs => rw [← CompletedChordAlgebra.glue_self R (fun _ => n - (j : ℕ))
      (D.levels[j].shape.value Φ),
      CompletedChordAlgebra.pull_glue_of_injective hf (fun a b hab => (Prod.mk.inj hab).1)]
  · simp only [Set.mem_ofPred_eq, ne_eq] at hs ⊢
    by_contra hne
    exact hs (dif_neg fun h' => hne h'.1)
  · simp only [Set.mem_ofPred_eq] at ha hb
    simp only [q, ha, hb]
    have := k.2
    omega

end QTangleDecomposition

variable [Algebra ℚ R] {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A crossing read on threads: the chord between the threads through its two points. -/
theorem pull_value_crossing (Φ : CompletedChordAlgebra R (Fin 3)) {pos : Bool}
    {w : FreeMagma Unit} {i : ℕ} {hi : i < w.length}
    (hw : i + 1 < (Level.Shape.crossing pos w i (hi := hi)).width)
    (f : ι → Option (Fin (Level.Shape.crossing pos w i (hi := hi)).width)) {a b : ι}
    (ha : Finset.univ.filter (fun c => f c = some ⟨i, by omega⟩) = {a})
    (hb : Finset.univ.filter (fun c => f c = some ⟨i + 1, hw⟩) = {b}) :
    pull R f ((Level.Shape.crossing pos w i (hi := hi)).value Φ) =
      (if pos then rMatrix R a b else (rMatrix R a b)⁻¹).val := by
  have key := pullU_rMatrix_of_filter R f
    (i := (⟨i, by omega⟩ : Fin (Level.Shape.crossing pos w i (hi := hi)).width))
    (j := ⟨i + 1, hw⟩) (by simp [Fin.ext_iff]) ha hb
  simp only [Level.Shape.value, dif_pos hw]
  cases pos
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← key, ← map_inv]
    rfl
  · rw [if_pos rfl, if_pos rfl, ← key]
    rfl

/-- A move of brackets read on threads: the associator or its inverse, cabled. -/
theorem pull_value_move (Φ : CompletedChordAlgebra R (Fin 3)) {rev : Bool}
    {w : FreeMagma Unit} {i : ℕ} {A B C : FreeMagma Unit} {hi : i < w.length}
    (f : ι → Option (Fin (Level.Shape.move rev w i A B C (hi := hi)).width))
    (g : ι → Option (Fin 3))
    (hg : ∀ c, (f c).bind (Level.Shape.cabling i A.length B.length C.length) = g c) :
    pull R f ((Level.Shape.move rev w i A B C (hi := hi)).value Φ) =
      pull R g (if rev then Ring.inverse Φ else Φ) := by
  show pull R f (pull R _ _) = _
  rw [CompletedChordAlgebra.pull_pull]
  exact congrArg (fun h => pull R h _) (funext hg)

end FiniteTypeFoundations

end
