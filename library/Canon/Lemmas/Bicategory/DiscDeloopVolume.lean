/-
A monoidal bicategory of integers that has no braiding satisfying the shuffle axioms.
-/
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The volume cocycle on `DiscDeloop (Fin 4 → ℤ) ℤ`

The multilinear function `(a, b, c, d) ↦ a₀ b₁ c₂ d₃` is a 4-cocycle, so it is the pentagonator of
a monoidal bicategory. A (1,3)-shuffle axiom makes the alternating sum of the pentagonator vanish,
whatever the hexagonators are, and this sum is `1` at the four unit vectors.

* `DiscDeloop.volumeMonoidal`: the monoidal bicategory with pentagonator `a₀ b₁ c₂ d₃`.
* `DiscDeloop.shuffleOneThree_alternating`: the shuffle axiom kills the alternating sum.
* `DiscDeloop.not_braided_volumeMonoidal`: no braided structure over `volumeMonoidal`.
-/

universe u w

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DiscDeloop

open TensorAssociator TensorUnit

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A]

/-- The naturality cells of any braiding of `DiscDeloop G A` are zero. -/
theorem val_bNat_hom_eq_zero (β : Braiding (tensorAssociator G A)) {X X' Y Y' : DiscDeloop G A}
    (f : X ⟶ X') (g : Y ⟶ Y') : val A (β.bNat f g).hom = 0 := by
  obtain ⟨rfl⟩ := f
  obtain ⟨rfl⟩ := g
  have h := congrArg (val A) (β.hom.naturality_id (X, Y))
  simp at h
  have z : val A ((tensorAssociator G A).tensor.mapId (X, Y)).hom = 0 := rfl
  rw [z] at h
  refine Eq.trans ?_ h
  show val A (β.hom.naturality (𝟙 X ×ₘ 𝟙 Y)).hom = _
  refine (left_eq_add.2 ?_).trans rfl
  show ((0 : A) + 0) + 0 = 0
  simp

/-- In `DiscDeloop G A` the (1,3)-shuffle axiom is an equation between the pentagonator and the
first hexagonator. -/
theorem shuffleOneThree_eq (f : G → G → G → G → A) {β : Braiding (tensorAssociator G A)}
    (H : Hexagonators β) (h : H.ShuffleOneThree (pentagonator A f)) (a b c d : G) :
    f a b c d + val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c + d⟩).hom - f b a c d - f b c d a =
      val A (H.hexR ⟨a⟩ ⟨b + c⟩ ⟨d⟩).hom + val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom -
        val A (H.hexR ⟨a⟩ ⟨c⟩ ⟨d⟩).hom - f b c a d := by
  have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩)
  simp [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, bicategoricalComp,
    val_bNat_hom_eq_zero] at h'
  rw [← sub_eq_zero] at h' ⊢
  refine Eq.trans ?_ h'
  show _ = _ - (val A (H.hexR ⟨a⟩ ⟨b + c⟩ ⟨d⟩).hom + _)
  show _ = -f b c d a + (f a b c d + (val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c + d⟩).hom + _)) - _
  abel

/-- The alternating sum of `f` over the orders of four elements. -/
def alternatingSum (f : G → G → G → G → A) (a b c d : G) : A :=
  f a b c d - f a b d c - f a c b d + f a c d b + f a d b c - f a d c b - f b a c d + f b a d c +
    f b c a d - f b c d a - f b d a c + f b d c a + f c a b d - f c a d b - f c b a d + f c b d a +
    f c d a b - f c d b a - f d a b c + f d a c b + f d b a c - f d b c a - f d c a b + f d c b a

/-- If a pentagonator with integer values satisfies the (1,3)-shuffle axiom for some hexagonators,
its alternating sums vanish. -/
theorem shuffleOneThree_alternating (f : G → G → G → G → ℤ)
    {β : Braiding (tensorAssociator G ℤ)} (H : Hexagonators β)
    (h : H.ShuffleOneThree (pentagonator ℤ f)) (a b c d : G) : alternatingSum f a b c d = 0 := by
  obtain ⟨R, e⟩ : ∃ R : G → G → G → ℤ, ∀ a b c d,
      f a b c d + R a b (c + d) - f b a c d - f b c d a =
        R a (b + c) d + R a b c - R a c d - f b c a d :=
    ⟨fun a b c => val ℤ (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom, shuffleOneThree_eq f H h⟩
  have e₁ := e a b c d
  have e₂ := e a b d c
  have e₃ := e a c b d
  have e₄ := e a c d b
  have e₅ := e a d b c
  have e₆ := e a d c b
  have e₇ := e b a c d
  have e₈ := e b a d c
  have e₉ := e b c a d
  have e₁₀ := e b c d a
  have e₁₁ := e b d a c
  have e₁₂ := e b d c a
  have e₁₃ := e c a b d
  have e₁₄ := e c a d b
  have e₁₅ := e c b a d
  have e₁₆ := e c b d a
  have e₁₇ := e c d a b
  have e₁₈ := e c d b a
  have e₁₉ := e d a b c
  have e₂₀ := e d a c b
  have e₂₁ := e d b a c
  have e₂₂ := e d b c a
  have e₂₃ := e d c a b
  have e₂₄ := e d c b a
  simp only [add_comm b a, add_comm c a, add_comm d a, add_comm c b, add_comm d b,
    add_comm d c] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ e₁₉ e₂₀ e₂₁ e₂₂ e₂₃ e₂₄
  unfold alternatingSum
  linarith

/-- The multilinear 4-cocycle `a₀ b₁ c₂ d₃`. -/
def volume (a b c d : Fin 4 → ℤ) : ℤ :=
  a 0 * b 1 * c 2 * d 3

/-- The monoidal bicategory `DiscDeloop (Fin 4 → ℤ) ℤ` with pentagonator `volume` and zero
2-unitors. -/
def volumeMonoidal : MonoidalBicategory (DiscDeloop (Fin 4 → ℤ) ℤ) where
  toTensorAssociator := tensorAssociator (Fin 4 → ℤ) ℤ
  pentagonator := pentagonator ℤ volume
  associahedron := (associahedron_iff _).2 fun a b c d e => by
    simp only [volume, Pi.add_apply]
    ring
  tensorUnit := tensorUnit (Fin 4 → ℤ) ℤ
  twoUnitors := twoUnitors ℤ (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0
  unitPrism₂ := fun _ _ _ => val_injective (by simp [bicategoricalComp, volume])
  unitPrism₃ := fun _ _ _ => val_injective (by simp [bicategoricalComp, volume])

/-- There is no braided monoidal bicategory over `volumeMonoidal`. -/
theorem not_braided_volumeMonoidal :
    IsEmpty (BraidedMonoidalBicategory volumeMonoidal.toTensorAssociator
      volumeMonoidal.pentagonator volumeMonoidal.associahedron volumeMonoidal.tensorUnit
      volumeMonoidal.twoUnitors) :=
  ⟨fun B => by
    have h := shuffleOneThree_alternating volume B.hexagonators B.shuffleOneThree
      (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1)
    simp [alternatingSum, volume] at h⟩

end CategoryTheory.Bicategory.DiscDeloop
