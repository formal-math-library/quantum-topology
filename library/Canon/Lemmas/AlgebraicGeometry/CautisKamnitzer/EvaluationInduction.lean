/-
Induction over the evaluation of tangle diagrams.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# Properties of evaluated tangle diagrams

A property of values that holds of the units and of the values of caps, cups and crossings and
is kept by composition holds of the value of every tangle diagram.

## Main results

* `CautisKamnitzer.TangleDiagram.evaluate_induction`
-/

universe w

namespace CautisKamnitzer.TangleDiagram

open Diagram Diagram.Layered

variable {K : ℕ → ℕ → Sort w} (p : ∀ a b, K a b → Prop)

/-- A property is kept by renaming the numbers of ends. -/
theorem prop_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (x : K a b) (hx : p a b x) :
    p a' b' (cast (congrArg₂ K ha hb) x) := by
  subst ha hb
  exact hx

variable {one : ∀ k, K k k} {conv : ∀ {a b c}, K b c → K a b → K a c}
  {cap : ∀ k, Fin (k + 1) → K k (k + 2)} {cup : ∀ k, Fin (k + 1) → K (k + 2) k}
  {cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2)}
  (hone : ∀ k, p k k (one k))
  (hconv : ∀ {a b c} (x : K b c) (y : K a b), p b c x → p a b y → p a c (conv x y))
  (hcap : ∀ k i, p k (k + 2) (cap k i)) (hcup : ∀ k i, p (k + 2) k (cup k i))
  (hcross : ∀ l k i, p (k + 2) (k + 2) (cross l k i))

include hcap hcup hcross in
/-- The property holds of the value of a layer. -/
theorem prop_layerValue : ∀ l : TangleLayer, p _ _ (layerValue cap cup cross l)
  | (_, .inl f, _) => f.elim
  | (r, .inr (.inl x), q) => by
    rw [layerValue]
    exact prop_cast p (length_append_nil r q).symm (length_append_pair r q (!x) x).symm _ (hcap _ _)
  | (r, .inr (.inr (.inl x)), q) => by
    rw [layerValue]
    exact prop_cast p (length_append_pair r q x (!x)).symm (length_append_nil r q).symm _ (hcup _ _)
  | (r, .inr (.inr (.inr (x, y, o))), q) => by
    rw [layerValue]
    exact prop_cast p (length_append_pair r q y x).symm (length_append_pair r q x y).symm _
      (hcross _ _ _)

include hone hconv hcap hcup hcross in
/-- The property holds of the composite of a sequence of layers. -/
theorem prop_pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (h : IsTanglePath u ls v), p _ _ (pathValue one @conv cap cup cross u ls v h)
  | u, [], _, h => by
    rw [pathValue]
    exact prop_cast p (congrArg List.length h) rfl _ (hone u.length)
  | _, l :: ls, v, h => by
    rw [pathValue]
    exact prop_cast p rfl (congrArg List.length h.1).symm _
      (hconv _ _ (prop_layerValue p hcap hcup hcross l) (prop_pathValue _ ls v h.2))

include hone hconv hcap hcup hcross in
/-- **A property of the pieces that composition keeps holds of every diagram.** -/
theorem evaluate_induction {u v : List Bool} (D : TangleDiagram u v) :
    p _ _ (D.evaluate one @conv cap cup cross) :=
  prop_pathValue p hone hconv hcap hcup hcross u D.1 v D.2

end CautisKamnitzer.TangleDiagram
