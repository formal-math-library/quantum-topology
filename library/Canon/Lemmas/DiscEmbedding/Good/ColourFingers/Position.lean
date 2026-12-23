/-
Positions of a set whose translates are moved by fingers.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff

/-!
# Positions during colour commutations

A group acts on a space, a set `Q` is disjoint from its translates, and an open set `N`, disjoint
from its translates too, meets only the translates by a finite set `F`.  A position is a map `h`
of `Q`, fixed on `Q ∩ N`, whose image has the same properties.  A move changes, inside a set `K`
in `N`, what the translate by one colour shows there, and avoids all other translates in `K`; it
gives a position again, and outside `K` all translates look the same in `N`.

## Main definitions

* `DiscEmbedding.IsColourPosition`: a position.
* `DiscEmbedding.colouredPart`: the translates by colours.

## Main results

* `DiscEmbedding.IsColourPosition.move`: a move gives a position.
-/

open scoped Pointwise
open Set

namespace DiscEmbedding

variable {E G : Type*} [Group G] [MulAction G E]

/-- The translates of the image of `Q` by the colours in `F` other than `1`. -/
def colouredPart (Q : Set E) (F : Finset G) (h : E → E) : Set E :=
  ⋃ x ∈ {x | x ∈ F ∧ x ≠ 1}, x • (h '' Q)

theorem mem_colouredPart {Q : Set E} {F : Finset G} {h : E → E} {y : E} :
    y ∈ colouredPart Q F h ↔ ∃ x ∈ F, x ≠ 1 ∧ ∃ p ∈ Q, x • h p = y := by
  simp [colouredPart, mem_smul_set, and_assoc]

variable [TopologicalSpace E]

theorem isCompact_colouredPart [ContinuousConstSMul G E] {Q : Set E} {F : Finset G} {h : E → E}
    (hQ : IsCompact Q) (hh : ContinuousOn h Q) : IsCompact (colouredPart Q F h) :=
  (F.finite_toSet.subset fun _ hx => hx.1).isCompact_biUnion fun x _ =>
    (hQ.image_of_continuousOn hh).smul x

/-- A position of `Q`. -/
structure IsColourPosition (Q N : Set E) (F : Finset G) (h : E → E) : Prop where
  continuousOn : ContinuousOn h Q
  eqOn : EqOn h id (Q ∩ N)
  mem_of_mem : ∀ p ∈ Q, h p ∈ N → h p ∈ Q
  eq_one : ∀ x : G, ∀ p ∈ Q, ∀ p' ∈ Q, h p = x • h p' → x = 1
  mem_finset : ∀ x : G, ∀ p ∈ Q, x • h p ∈ N → x ∈ F

variable {Q N : Set E} {F : Finset G} {h h' : E → E}

/-- The identity is a position. -/
theorem IsColourPosition.id (hQ : ∀ x : G, x ≠ 1 → Disjoint Q (x • Q))
    (hN : ∀ x ∉ F, Disjoint N (x • Q)) : IsColourPosition Q N F id where
  continuousOn := continuousOn_id
  eqOn := fun _ _ => rfl
  mem_of_mem := fun _ hp _ => hp
  eq_one := fun x p hp p' hp' he => by
    by_contra hx
    exact disjoint_left.1 (hQ x hx) hp ⟨p', hp', he.symm⟩
  mem_finset := fun x p hp hm => by
    by_contra hx
    exact disjoint_left.1 (hN x hx) hm ⟨p, hp, rfl⟩

/-- Translates of a position by different elements are disjoint. -/
theorem IsColourPosition.eq_of_smul_eq (hh : IsColourPosition Q N F h) {x x' : G} {p p' : E}
    (hp : p ∈ Q) (hp' : p' ∈ Q) (he : x • h p = x' • h p') : x = x' :=
  inv_mul_eq_one.1 (hh.eq_one _ p hp p' hp' (by rw [mul_smul, ← he, inv_smul_smul]))

/-- **A move gives a position**, unchanged in `N` outside the set where it happens. -/
theorem IsColourPosition.move (hh : IsColourPosition Q N F h)
    (hN : ∀ x : G, ∀ n ∈ N, x • n ∈ N → x = 1) {b : G} (hb : b ≠ 1) (hbF : b ∈ F) {K : Set E}
    (hK : K ⊆ N) (hcont : ContinuousOn h' Q)
    (hmove : ∀ p ∈ Q, h' p = h p ∨ b • h p ∈ K ∧ b • h' p ∈ K ∧
      ∀ z : G, z ≠ b → ∀ p' ∈ Q, b • h' p ≠ z • h p') :
    IsColourPosition Q N F h' ∧
      ∀ q ∈ N \ K, ∀ x : G, q ∈ x • (h' '' Q) ↔ q ∈ x • (h '' Q) := by
  have key : ∀ {n : E} {x : G}, b • n ∈ K → x • n ∈ N → x = b := fun {n x} hn hx =>
    mul_inv_eq_one.1 (hN _ _ (hK hn) (by rwa [mul_smul, inv_smul_smul]))
  have key' : ∀ {n : E}, b • n ∈ K → n ∉ N := fun hn hn' =>
    hb (key hn (by rwa [one_smul])).symm
  refine ⟨⟨hcont, fun p hp => ?_, fun p hp hm => ?_, fun x p hp p' hp' he => ?_,
    fun x p hp hm => ?_⟩, ?_⟩
  · rcases hmove p hp.1 with he | ⟨hm, -, -⟩
    · exact he.trans (hh.eqOn hp)
    · exact absurd (by simpa [hh.eqOn hp] using hp.2) (key' hm)
  · rcases hmove p hp with he | ⟨-, hm', -⟩
    · rw [he] at hm ⊢
      exact hh.mem_of_mem p hp hm
    · exact absurd hm (key' hm')
  · rcases hmove p hp with e | ⟨-, hm, hne⟩ <;> rcases hmove p' hp' with e' | ⟨-, hm', hne'⟩
    · exact hh.eq_one x p hp p' hp' (by rw [← e, ← e', he])
    · by_contra hx
      refine hne' (b * x⁻¹) (fun h => hx ?_) p hp ?_
      · simpa using mul_left_cancel (h.trans (mul_one b).symm)
      · rw [← e, he, mul_smul, inv_smul_smul]
    · by_contra hx
      refine hne (b * x) (fun h => hx (mul_left_cancel (h.trans (mul_one b).symm))) p' hp' ?_
      rw [← e', he, mul_smul]
    · have := key (x := b * x) hm' (by rw [mul_smul, ← he]; exact hK hm)
      exact mul_left_cancel (this.trans (mul_one b).symm)
  · rcases hmove p hp with e | ⟨-, hm', -⟩
    · exact hh.mem_finset x p hp (by rwa [← e])
    · exact key hm' hm ▸ hbF
  · rintro q ⟨hqN, hqK⟩ x
    constructor
    all_goals
      rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rcases hmove p hp with e | ⟨hm, hm', -⟩
    · exact ⟨_, ⟨p, hp, rfl⟩, by simp only; rw [e]⟩
    · exact absurd (key hm' hqN ▸ hm') hqK
    · exact ⟨_, ⟨p, hp, rfl⟩, by simp only; rw [e]⟩
    · exact absurd (key hm hqN ▸ hm) hqK

end DiscEmbedding
