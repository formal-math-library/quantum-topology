/-
The product of the framed Homfly skein of the annulus: one annulus placed outside another.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# The product of the skein of the annulus

Two diagrams in the annulus are multiplied by shrinking the first radially into the outer half of
the annulus and the second into the inner half.

## Main definitions

* `Homfly.Annulus.stack D₁ D₂`: the framed link `φ_out(D₁) ∪ φ_in(D₂)`.
* `Homfly.Annulus.mul`: the bilinear product of `Homfly.ClosedSkein Homfly.Annulus.region`.
-/

noncomputable section

namespace Homfly.Annulus

/-- The framed link `φ_out(D₁) ∪ φ_in(D₂)` in the thickened annulus, where `φ_out` and `φ_in` are
the radial maps `w ↦ (w / |w|) (|w| + 2) / 2` and `w ↦ (w / |w|) (|w| + 1) / 2`, which keep heights:
the annulus of `D₁` is placed outside that of `D₂`. The framings are carried by the differentials,
so the blackboard framing stays one.

See more: aiston-morton-idempotents-hecke p.6
Convention: A is 1 ≤ |w| ≤ 2; the first factor goes outside; a diagram stands for the framed link it presents in A × ℝ, and both halves keep heights. -/
def stack (D₁ D₂ : ClosedLink region) : ClosedLink region :=
  isEmbeddingFamily_halves.push ![D₁, D₂]

variable {R : Type*} [CommRing R]

/-- The product of the skein `C` of the annulus: the class of `D₁` times that of `D₂` is the class
of `φ_out(D₁) ∪ φ_in(D₂)`, extended bilinearly.

See more: aiston-morton-idempotents-hecke p.6
See more: lukac-idempotents-hecke-algebra p.3
Convention: the first factor goes outside; C is the skein with the value of a circle beside the empty diagram imposed. -/
def mul (x v : Rˣ) (z : R) :
    ClosedSkein region x v z →ₗ[R] ClosedSkein region x v z →ₗ[R] ClosedSkein region x v z :=
  LinearMap.mk₂ R (fun a b => ClosedSkein.pushMap isEmbeddingFamily_halves x v z ![a, b])
    (fun a a' b => by
      have e : ∀ d, Function.update ![a, b] 0 d = ![d, b] :=
        fun d => funext fun j => by fin_cases j <;> simp
      simpa only [e] using MultilinearMap.map_update_add
        (ClosedSkein.pushMap isEmbeddingFamily_halves x v z) ![a, b] 0 a a')
    (fun c a b => by
      have e : ∀ d, Function.update ![a, b] 0 d = ![d, b] :=
        fun d => funext fun j => by fin_cases j <;> simp
      simpa only [e] using MultilinearMap.map_update_smul
        (ClosedSkein.pushMap isEmbeddingFamily_halves x v z) ![a, b] 0 c a)
    (fun a b b' => by
      have e : ∀ d, Function.update ![a, b] 1 d = ![a, d] :=
        fun d => funext fun j => by fin_cases j <;> simp
      simpa only [e] using MultilinearMap.map_update_add
        (ClosedSkein.pushMap isEmbeddingFamily_halves x v z) ![a, b] 1 b b')
    (fun c a b => by
      have e : ∀ d, Function.update ![a, b] 1 d = ![a, d] :=
        fun d => funext fun j => by fin_cases j <;> simp
      simpa only [e] using MultilinearMap.map_update_smul
        (ClosedSkein.pushMap isEmbeddingFamily_halves x v z) ![a, b] 1 c b)

/-- The product of the classes of two framed links is the class of their stack. -/
theorem mul_mk (x v : Rˣ) (z : R) (D₁ D₂ : ClosedLink region) :
    mul x v z (ClosedSkein.mk x v z D₁) (ClosedSkein.mk x v z D₂) =
      ClosedSkein.mk x v z (stack D₁ D₂) := by
  show ClosedSkein.pushMap isEmbeddingFamily_halves x v z _ = _
  rw [stack, ← ClosedSkein.pushMap_mk]
  congr 1
  funext i
  fin_cases i <;> rfl

end Homfly.Annulus
