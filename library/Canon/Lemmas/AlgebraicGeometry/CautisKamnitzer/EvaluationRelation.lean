/-
Comparing two evaluations of a tangle diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# Two evaluations of a tangle diagram

Two systems of values related on units and pieces, by a relation that compositions keep over lines
whose numbers of points have some property, give related values to each diagram with such lines.

## Main results

* `CautisKamnitzer.TangleDiagram.evaluate_rel`
-/

universe w w'

namespace CautisKamnitzer.TangleDiagram

open Diagram Diagram.Layered

variable {K : ℕ → ℕ → Sort w} {K' : ℕ → ℕ → Sort w'} (R : ∀ a b, K a b → K' a b → Prop)
  (good : ℕ → Prop)

/-- A relation is kept by renaming the numbers of ends. -/
theorem rel_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (x : K a b) (x' : K' a b)
    (hx : R a b x x') :
    R a' b' (cast (congrArg₂ K ha hb) x) (cast (congrArg₂ K' ha hb) x') := by
  subst ha hb
  exact hx

variable {one : ∀ k, K k k} {conv : ∀ {a b c}, K b c → K a b → K a c}
  {cap : ∀ k, Fin (k + 1) → K k (k + 2)} {cup : ∀ k, Fin (k + 1) → K (k + 2) k}
  {cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2)}
  {one' : ∀ k, K' k k} {conv' : ∀ {a b c}, K' b c → K' a b → K' a c}
  {cap' : ∀ k, Fin (k + 1) → K' k (k + 2)} {cup' : ∀ k, Fin (k + 1) → K' (k + 2) k}
  {cross' : Fin 4 → ∀ k, Fin (k + 1) → K' (k + 2) (k + 2)}
  (hone : ∀ k, R k k (one k) (one' k))
  (hconv : ∀ {a b c}, good b → ∀ (x : K b c) (x' : K' b c) (y : K a b) (y' : K' a b),
    R b c x x' → R a b y y' → R a c (conv x y) (conv' x' y'))
  (hcap : ∀ k i, R k (k + 2) (cap k i) (cap' k i))
  (hcup : ∀ k i, R (k + 2) k (cup k i) (cup' k i))
  (hcross : ∀ l k i, R (k + 2) (k + 2) (cross l k i) (cross' l k i))

include hcap hcup hcross in
/-- The values of a layer are related. -/
theorem rel_layerValue :
    ∀ l : TangleLayer, R _ _ (layerValue cap cup cross l) (layerValue cap' cup' cross' l)
  | (_, .inl f, _) => f.elim
  | (r, .inr (.inl x), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_nil r q).symm (length_append_pair r q (!x) x).symm _ _
      (hcap _ _)
  | (r, .inr (.inr (.inl x)), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_pair r q x (!x)).symm (length_append_nil r q).symm _ _
      (hcup _ _)
  | (r, .inr (.inr (.inr (x, y, o))), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_pair r q y x).symm (length_append_pair r q x y).symm _ _
      (hcross _ _ _)

include hone hconv hcap hcup hcross in
/-- The composites of a sequence of layers are related. -/
theorem rel_pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (h : IsTanglePath u ls v),
      (∀ l ∈ ls, good (l.cod opposite PEmpty.elim).length) →
      R _ _ (pathValue one @conv cap cup cross u ls v h)
        (pathValue one' @conv' cap' cup' cross' u ls v h)
  | u, [], _, h, _ => by
    rw [pathValue, pathValue]
    exact rel_cast R (congrArg List.length h) rfl _ _ (hone u.length)
  | _, l :: ls, v, h, hg => by
    rw [pathValue, pathValue]
    exact rel_cast R rfl (congrArg List.length h.1).symm _ _
      (hconv (hg l List.mem_cons_self) _ _ _ _ (rel_layerValue R hcap hcup hcross l)
        (rel_pathValue _ ls v h.2 fun l' hl' => hg l' (List.mem_cons_of_mem _ hl')))

include hone hconv hcap hcup hcross in
/-- **Related values of the pieces give related values of diagrams.** -/
theorem evaluate_rel {u v : List Bool} (D : TangleDiagram u v)
    (hD : ∀ l ∈ D.1, good (l.cod opposite PEmpty.elim).length) :
    R _ _ (D.evaluate one @conv cap cup cross) (D.evaluate one' @conv' cap' cup' cross') :=
  rel_pathValue R good hone hconv hcap hcup hcross u D.1 v D.2 hD

end CautisKamnitzer.TangleDiagram
