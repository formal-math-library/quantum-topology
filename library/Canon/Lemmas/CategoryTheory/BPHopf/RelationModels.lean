/-
Two models of the axioms of BP Hopf algebras by relations.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory
import Canon.Lemmas.CategoryTheory.PROB.RelationModel
import Mathlib.Data.ZMod.Basic

/-!
# Models of BP Hopf algebras by relations

A group with a central element of order at most two is a BP Hopf algebra among sets and relations,
with trivial copairing, and the mod 2 colours of a handle, pairs of a charge and a holonomy, give
one that is factorizable and anomaly-free.
-/

namespace CategoryTheory.FreeBPHopfCat

open PROB

/-- The operations on mod 2 colours of handles. -/
def torusRel : {a b : ℕ} → Op a b → List (ZMod 2 × ZMod 2) → List (ZMod 2 × ZMod 2) → Prop
  | _, _, .mul => fun X Y => ∃ a q r, X = [(a, q), (a, r)] ∧ Y = [(a, q + r)]
  | _, _, .unit => fun X Y => X = [] ∧ ∃ a, Y = [(a, 0)]
  | _, _, .comul => fun X Y => ∃ a b q, X = [(a + b, q)] ∧ Y = [(a, q), (b, q)]
  | _, _, .counit => fun X Y => Y = [] ∧ ∃ q, X = [(0, q)]
  | _, _, .antipode => fun X Y => ∃ c, X = [c] ∧ Y = [c]
  | _, _, .antipodeInv => fun X Y => ∃ c, X = [c] ∧ Y = [c]
  | _, _, .integral => fun X Y => Y = [] ∧ ∃ a, X = [(a, 0)]
  | _, _, .cointegral => fun X Y => X = [] ∧ ∃ q, Y = [(0, q)]
  | _, _, .ribbon => fun X Y => ∃ a q, X = [(a, q)] ∧ Y = [(a, q + a)]
  | _, _, .ribbonInv => fun X Y => ∃ a q, X = [(a, q)] ∧ Y = [(a, q + a)]
  | _, _, .copairing => fun X Y => X = [] ∧ ∃ a b, Y = [(a, b), (b, a)]

/-- The operations give values on all inputs and outputs. -/
theorem torusRel_length {a b : ℕ} (g : Op a b) {X Y : List (ZMod 2 × ZMod 2)}
    (h : torusRel g X Y) : X.length = a ∧ Y.length = b := by
  cases g <;> simp only [torusRel] at h <;> aesop

/-- Twice a bit is zero. -/
theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- Adding a bit twice does nothing. -/
theorem bit_add_cancel (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, bit_add_self, zero_add]

/-- The monodromy exchanges charges into holonomies. -/
theorem torusRel_monodromy (X Y : List (ZMod 2 × ZMod 2)) :
    Word.eval torusRel monodromyWord X Y ↔
      ∃ a q b r, X = [(a, q), (b, r)] ∧ Y = [(a, q + b), (b, r + a)] := by
  simp only [Word.eval, torusRel]
  constructor
  · intro h
    simp [List.length_eq_one_iff] at h
    aesop (add simp [add_comm])
  · rintro ⟨a, q, b, r, rfl, rfl⟩
    exact ⟨[(a, q), (a, b), (b, a), (b, r)], ⟨[(a, q)], [(b, r)], [(a, q), (a, b), (b, a)], [(b, r)],
      rfl, rfl, ⟨[(a, q)], [], [(a, q)], _, rfl, rfl, ⟨rfl, rfl⟩, rfl, a, b, rfl⟩, rfl, rfl⟩,
      [(a, q), (a, b)], [(b, a), (b, r)], [(a, q + b)], [(b, r + a)], rfl, rfl,
      ⟨a, q, b, rfl, rfl⟩, b, a, r, rfl, by rw [add_comm r a]⟩

/-- The left and the right coaction, in colours. -/
theorem torusRel_coactions (X Y : List (ZMod 2 × ZMod 2)) :
    (Word.eval torusRel ((ww.tensor iw).comp (iw.tensor μw)) X Y ↔
        ∃ a q s, X = [(a, q)] ∧ Y = [(s, a), (a, q + s)]) ∧
      (Word.eval torusRel ((iw.tensor ww).comp (μw.tensor iw)) X Y ↔
        ∃ a q t, X = [(a, q)] ∧ Y = [(a, q + t), (t, a)]) := by
  simp only [Word.eval, torusRel]
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · simp [List.length_eq_one_iff] at h
    aesop (add simp [add_comm])
  · rintro ⟨a, q, s, rfl, rfl⟩
    exact ⟨[(s, a), (a, s), (a, q)], ⟨[], [(a, q)], [(s, a), (a, s)], [(a, q)], rfl, rfl,
      ⟨rfl, s, a, rfl⟩, rfl, rfl⟩, [(s, a)], [(a, s), (a, q)], [(s, a)], [(a, q + s)], rfl, rfl,
      ⟨rfl, rfl⟩, a, s, q, rfl, by rw [add_comm q s]⟩
  · simp [List.length_eq_one_iff] at h
    aesop (add simp [add_comm])
  · rintro ⟨a, q, t, rfl, rfl⟩
    exact ⟨[(a, q), (a, t), (t, a)], ⟨[(a, q)], [], [(a, q)], _, rfl, rfl, ⟨rfl, rfl⟩, rfl, a, t,
      rfl⟩, [(a, q), (a, t)], [(t, a)], [(a, q + t)], [(t, a)], rfl, rfl, ⟨a, q, t, rfl, rfl⟩,
      rfl, rfl⟩

/-- The mod 2 colours of a handle satisfy the axioms of a BP Hopf algebra. -/
theorem torusRel_relation {a b : ℕ} {f g : Word Op a b} (h : Relation a b f g) :
    ∀ X Y, Word.eval torusRel f X Y ↔ Word.eval torusRel g X Y := by
  cases h
  case comul_integral =>
    intro X Y
    simp only [Word.eval, torusRel, List.length_eq_one_iff]
    constructor
    · intro h
      simp at h ⊢
      grind
    · rintro ⟨Z, ⟨rfl, a, rfl⟩, -, b, rfl⟩
      exact ⟨[(b, 0), (a + b, 0)], ⟨b, a + b, 0, by simp [add_left_comm, bit_add_self], rfl⟩,
        [(b, 0)], [(a + b, 0)], [(b, 0)], [], rfl, rfl, ⟨rfl, _, rfl⟩, rfl, _, rfl⟩
  case cointegral_mul =>
    intro X Y
    simp only [Word.eval, torusRel, List.length_eq_one_iff]
    constructor
    · intro h
      simp at h ⊢
      grind
    · rintro ⟨Z, ⟨rfl, q, rfl⟩, -, r, rfl⟩
      exact ⟨[(0, r + q), (0, q)], ⟨[], [(0, q)], [(0, r + q)], [(0, q)], rfl, rfl,
        ⟨rfl, _, rfl⟩, rfl, _, rfl⟩, 0, r + q, q, rfl, by simp [add_assoc, bit_add_self]⟩
  case ribbonInv_comul =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨a, q, rfl, rfl⟩, a₁, a₂, r, e, rfl⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨[(a₂, q), (a₁, q)], ⟨a₂, a₁, q, by rw [add_comm a₁ a₂], rfl⟩, [(a₁, q), (a₂, q)],
        ⟨[(a₁, q)], [(a₂, q)], rfl, rfl, rfl, rfl⟩, [(a₁, q + a₂), (a₂, q + a₁)],
        (torusRel_monodromy _ _).2 ⟨a₁, q, a₂, q, rfl, rfl⟩,
        [(a₁, q + a₂)], [(a₂, q + a₁)], [(a₁, q + (a₁ + a₂))], [(a₂, q + (a₁ + a₂))], rfl, rfl,
        ⟨a₁, q + a₂, rfl, by rw [add_assoc, add_comm a₂ a₁]⟩, a₂, q + a₁, rfl, by rw [add_assoc]⟩
    · rintro ⟨Z, ⟨a₁, a₂, q, rfl, rfl⟩, W, ⟨u, v, hu, hv, e, rfl⟩, U, hU, P, Q, P', Q', rfl, rfl,
        ⟨b₁, r₁, rfl, rfl⟩, b₂, r₂, rfl, rfl⟩
      obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨c₁, s₁, c₂, s₂, e₁, e₂⟩ := (torusRel_monodromy _ _).1 hU
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true]
        at e e₁ e₂
      obtain ⟨rfl, rfl⟩ := e
      simp only [Prod.mk.injEq] at e₁
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e₁
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e₂
      exact ⟨[(b₂ + b₁, q + (b₂ + b₁))], ⟨b₂ + b₁, q, rfl, rfl⟩, b₁, b₂, q + (b₂ + b₁),
        by rw [add_comm b₁ b₂], by simp [add_left_comm, add_comm]⟩
  case braiding_eq =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨P, Q, P', Q', rfl, rfl, hL, hR⟩, W, ⟨A, B, A', B', e, rfl,
        ⟨C, D, C', D', rfl, rfl, ⟨c, rfl, rfl⟩, V, hM, V', ⟨u, v, hu, hv, eV, rfl⟩, hM'⟩,
        c', rfl, rfl⟩, E, F, E', F', e', rfl, ⟨p, q₁, q₂, rfl, rfl⟩, p', r₁, r₂, rfl, rfl⟩
      obtain ⟨x, xq, s, rfl, rfl⟩ := (torusRel_coactions _ _).1.1 hL
      obtain ⟨y, yq, t, rfl, rfl⟩ := (torusRel_coactions _ _).2.1 hR
      obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨i₁, i₂, i₃, i₄, rfl, eM⟩ := (torusRel_monodromy _ _).1 hM
      obtain ⟨j₁, j₂, j₃, j₄, eM', rfl⟩ := (torusRel_monodromy _ _).1 hM'
      subst eM
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true]
        at e e' eV eM'
      obtain ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := eV
      simp only [Prod.mk.injEq] at eM' e'
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := eM'
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := e'
      refine ⟨[(_, _)], [(_, _)], rfl, rfl, rfl, ?_⟩
      simp
      simp [add_assoc, add_left_comm, bit_add_self]
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨⟨x, xq⟩, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨⟨y, yq⟩, rfl⟩ := List.length_eq_one_iff.1 hv
      refine ⟨[(y, x), (x, xq + y), (y, yq + x), (x, y)],
        ⟨[(x, xq)], [(y, yq)], [(y, x), (x, xq + y)], [(y, yq + x), (x, y)], rfl, rfl,
          (torusRel_coactions _ _).1.2 ⟨x, xq, y, rfl, rfl⟩,
          (torusRel_coactions _ _).2.2 ⟨y, yq, x, rfl, rfl⟩⟩,
        [(y, x), (y, yq + x), (x, xq + y), (x, y)],
        ⟨[(y, x), (x, xq + y), (y, yq + x)], [(x, y)], [(y, x), (y, yq + x), (x, xq + y)], [(x, y)],
          rfl, rfl, ⟨[(y, x)], _, [(y, x)], _, rfl, rfl, ⟨_, rfl, rfl⟩, [(x, xq), (y, yq)],
            (torusRel_monodromy _ _).2 ⟨x, xq + y, y, yq + x, rfl, by simp [add_assoc, bit_add_self]⟩,
            [(y, yq), (x, xq)], ⟨[(y, yq)], [(x, xq)], rfl, rfl, rfl, rfl⟩,
            (torusRel_monodromy _ _).2 ⟨y, yq, x, xq, rfl, rfl⟩⟩, _, rfl, rfl⟩,
        [(y, x), (y, yq + x)], [(x, xq + y), (x, y)], [(y, yq)], [(x, xq)], rfl, rfl,
        ⟨y, x, yq + x, rfl, ?_⟩, x, xq + y, y, rfl, by simp [add_assoc, bit_add_self]⟩
      rw [add_comm yq x, bit_add_cancel]
  all_goals
    intro X Y
    simp only [Word.eval, torusRel, List.length_eq_one_iff, List.length_eq_zero_iff]
    constructor <;>
    · intro h
      simp [bit_add_self, bit_add_cancel, add_comm, add_left_comm] at h ⊢
      first
        | grind
        | aesop (add simp [bit_add_self, bit_add_cancel, add_assoc, add_comm, add_left_comm])

/-- The operations of the group of order two with its non-trivial element as ribbon. -/
def involutionRel : {a b : ℕ} → Op a b → List (ZMod 2) → List (ZMod 2) → Prop
  | _, _, .mul => fun X Y => ∃ a b, X = [a, b] ∧ Y = [a + b]
  | _, _, .unit => fun X Y => X = [] ∧ Y = [0]
  | _, _, .comul => fun X Y => ∃ a, X = [a] ∧ Y = [a, a]
  | _, _, .counit => fun X Y => Y = [] ∧ ∃ a, X = [a]
  | _, _, .antipode => fun X Y => ∃ a, X = [a] ∧ Y = [a]
  | _, _, .antipodeInv => fun X Y => ∃ a, X = [a] ∧ Y = [a]
  | _, _, .integral => fun X Y => Y = [] ∧ X = [0]
  | _, _, .cointegral => fun X Y => X = [] ∧ ∃ a, Y = [a]
  | _, _, .ribbon => fun X Y => ∃ a, X = [a] ∧ Y = [a + 1]
  | _, _, .ribbonInv => fun X Y => ∃ a, X = [a] ∧ Y = [a + 1]
  | _, _, .copairing => fun X Y => X = [] ∧ Y = [0, 0]

/-- The operations give values on all inputs and outputs. -/
theorem involutionRel_length {a b : ℕ} (g : Op a b) {X Y : List (ZMod 2)}
    (h : involutionRel g X Y) : X.length = a ∧ Y.length = b := by
  cases g <;> simp only [involutionRel] at h <;> aesop

/-- The group of order two satisfies the axioms of a BP Hopf algebra. -/
theorem involutionRel_relation {a b : ℕ} {f g : Word Op a b} (h : Relation a b f g) :
    ∀ X Y, Word.eval involutionRel f X Y ↔ Word.eval involutionRel g X Y := by
  cases h
  case cointegral_mul =>
    intro X Y
    simp only [Word.eval, involutionRel, List.length_eq_one_iff]
    constructor
    · intro h
      simp at h ⊢
      grind
    · rintro ⟨Z, ⟨rfl, a, rfl⟩, -, b, rfl⟩
      exact ⟨[b + a, a], ⟨[], [a], [b + a], [a], rfl, rfl, ⟨rfl, _, rfl⟩, rfl, _, rfl⟩,
        b + a, a, rfl, by simp [add_assoc, bit_add_self]⟩
  all_goals
    intro X Y
    simp only [Word.eval, involutionRel, List.length_eq_one_iff, List.length_eq_zero_iff]
    constructor <;>
    · intro h
      simp [bit_add_self, bit_add_cancel, add_comm, add_left_comm] at h ⊢
      first
        | grind
        | aesop (add simp [bit_add_self, bit_add_cancel, add_assoc, add_comm, add_left_comm])

end CategoryTheory.FreeBPHopfCat
