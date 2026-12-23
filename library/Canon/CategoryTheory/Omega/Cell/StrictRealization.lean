import Canon.CategoryTheory.Omega.Cell.StrictDisk
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The strict realization of a polygraph

The space obtained from a polygraph by gluing one topological disk for every atomic morphism along
its source and its target.

## Main definitions

* `ComplementaryLemmas.IsGlobe`, `ComplementaryLemmas.Follows`: maps from a disk to a space, and when such a map
  runs along a cell of a strict ω-category.
* `CategoryTheory.Polygraph.StrictRealization`: a strict realization of a polygraph.
-/

universe w u t

open CategoryTheory Metric Topology

namespace ComplementaryLemmas

/-- A map `f` from the cube `[-1, 1]ⁿ` to a space is a globe if on the faces `t i = ±1` it does not
depend on the coordinates after `i`, as if it were a map from the `n`-disk, whose boundary consists
of two `(n - 1)`-disks with a common boundary. Values outside the cube do not matter. -/
def IsGlobe {X : Type t} {n : ℕ} (f : (Fin n → ℝ) → X) : Prop :=
  ∀ i, ∀ s ∈ closedBall 0 1, ∀ t ∈ closedBall 0 1, |s i| = 1 → (∀ j ≤ i, s j = t j) → f s = f t

/-- Let `S` be a strict ω-category with chosen cells `cell n e`, and let `glob n e` be a map from
the cube `[-1, 1]ⁿ` to a space for each of them. A map from a cube follows a cell `a` if it runs
through the chosen maps in the way `a` is composed of the chosen cells. This is the smallest
relation with four properties: the chosen maps follow the chosen cells; a cell is also a cell,
namely a unit, of the next dimension, where the last coordinate is not used; the composite of two
cells along a `j`-cell is followed by two maps side by side in the direction `j`, at half the size;
and the parameters may be changed by a homeomorphism that keeps every face of the cube. -/
def Follows {C : Type u} {X : Type t} (S : OmegaStructure C) {E : ℕ → Type w}
    (cell : ∀ n, E n → C) (glob : ∀ n, E n → (Fin n → ℝ) → X) {n : ℕ} (f : (Fin n → ℝ) → X)
    (a : C) : Prop :=
  ∀ R : ∀ n, ((Fin n → ℝ) → X) → C → Prop,
    (∀ n e, R n (glob n e) (cell n e)) →
    (∀ n f a, R n f a → R (n + 1) (fun t => f (Fin.init t)) a) →
    (∀ n f g a b (j : Fin n), R n f a → R n g b → S.tgt j a = S.src j b →
      (∀ t ∈ closedBall 0 1, f (Function.update t j 1) = g (Function.update t j (-1))) →
      R n (fun t => if t j ≤ 0 then f (Function.update t j (2 * t j + 1))
        else g (Function.update t j (2 * t j - 1))) (S.comp j a b)) →
    (∀ n f g a (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)), R n f a →
      (∀ t ∈ closedBall 0 1, φ t ∈ closedBall 0 1 ∧ ∀ i, |t i| = 1 → φ t i = t i) →
      IsGlobe g → (∀ t ∈ closedBall 0 1, g t = f (φ t)) → R n g a) →
    R n f a

namespace Follows

variable {C : Type u} {X : Type t} {S : OmegaStructure C} {E : ℕ → Type w} {cell : ∀ n, E n → C}
  {glob : ∀ n, E n → (Fin n → ℝ) → X} {n : ℕ} {f g : (Fin n → ℝ) → X} {a b : C}

/-- The chosen maps follow the chosen cells. -/
theorem atom (e : E n) : Follows S cell glob (glob n e) (cell n e) :=
  fun _ h _ _ _ => h n e

/-- A cell is also a cell, namely a unit, of the next dimension. -/
theorem unit (hf : Follows S cell glob f a) :
    Follows S cell glob (fun t : Fin (n + 1) → ℝ => f (Fin.init t)) a :=
  fun R h₁ h₂ h₃ h₄ => h₂ n f a (hf R h₁ h₂ h₃ h₄)

/-- The composite along a `j`-cell: the two parts side by side in the direction `j`. -/
theorem comp (j : Fin n) (hf : Follows S cell glob f a) (hg : Follows S cell glob g b)
    (hab : S.tgt j a = S.src j b)
    (hfg : ∀ t ∈ closedBall 0 1, f (Function.update t j 1) = g (Function.update t j (-1))) :
    Follows S cell glob (fun t => if t j ≤ 0 then f (Function.update t j (2 * t j + 1))
      else g (Function.update t j (2 * t j - 1))) (S.comp j a b) :=
  fun R h₁ h₂ h₃ h₄ =>
    h₃ n f g a b j (hf R h₁ h₂ h₃ h₄) (hg R h₁ h₂ h₃ h₄) hab hfg

/-- A change of parameters. -/
theorem reparam (hf : Follows S cell glob f a) (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hφ : ∀ t ∈ closedBall 0 1, φ t ∈ closedBall 0 1 ∧ ∀ i, |t i| = 1 → φ t i = t i)
    (hg : IsGlobe g) (hgf : ∀ t ∈ closedBall 0 1, g t = f (φ t)) : Follows S cell glob g a :=
  fun R h₁ h₂ h₃ h₄ => h₄ n f g a φ (hf R h₁ h₂ h₃ h₄) hφ hg hgf

/-- What holds for the chosen cells and passes to units, composites and other parameters holds for
all cells that are followed. -/
theorem induction {motive : ∀ {n f a}, Follows (n := n) S cell glob f a → Prop}
    (atom : ∀ {n} e, motive (atom (n := n) e))
    (unit : ∀ {n f a} (hf : Follows (n := n) S cell glob f a), motive hf → motive hf.unit)
    (comp : ∀ {n f g a b} (j : Fin n) (hf : Follows S cell glob f a) (hg : Follows S cell glob g b)
      (hab : S.tgt j a = S.src j b)
      (hfg : ∀ t ∈ closedBall 0 1, f (Function.update t j 1) = g (Function.update t j (-1))),
      motive hf → motive hg → motive (comp j hf hg hab hfg))
    (reparam : ∀ {n f g a} (hf : Follows S cell glob f a) (φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
      (hφ : ∀ t ∈ closedBall 0 1, φ t ∈ closedBall 0 1 ∧ ∀ i, |t i| = 1 → φ t i = t i)
      (hg : IsGlobe g) (hgf : ∀ t ∈ closedBall 0 1, g t = f (φ t)),
      motive hf → motive (reparam hf φ hφ hg hgf))
    (h : Follows S cell glob f a) : motive h :=
  (h (fun _ f a => ∃ h : Follows S cell glob f a, motive h) (fun _ e => ⟨_, atom e⟩)
    (fun _ _ _ h => ⟨_, unit _ h.2⟩)
    (fun _ _ _ _ _ j hf hg h h' => ⟨_, comp j _ _ h h' hf.2 hg.2⟩)
    fun _ _ _ _ φ hf h h' h'' => ⟨_, reparam _ φ h h' h'' hf.2⟩).2

end Follows

end ComplementaryLemmas

namespace CategoryTheory.Polygraph

open ComplementaryLemmas

variable {O : OmegaCat.{u}}

/-- A strict realization `|O|` of a polygraph: a cell complex with one `n`-cell for every atomic
`n`-morphism, glued along the source and the target of the morphism. Two composable arrows give an
interval, a triangle gives a triangle.

The source glues the disks `|Dⁿ|` as `O` is glued from the disks `Dⁿ`, and prints no rule for maps
`∂Dⁿ → O` that pass through composites. Here such a map runs through the parts of the composite one
after the other (`ComplementaryLemmas.Follows`), at any speed. Two `2`-morphisms of a unit can be exchanged
in two ways, so that realizations may differ in their homotopy type once there are atomic
`4`-morphisms, and some polygraphs with atomic `5`-morphisms have none.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.1.1.
Catalogue: ht-con-strict-realization-of-a-polygraph.
See more: gepner-heine-street-roberts p.30
Convention: the source prints no rule for gluing along a composite: here the hemisphere runs through the parts of the composite one after the other, at any speed; so a polygraph may have different realizations once it has atomic 4-morphisms, or none once it has atomic 5-morphisms. -/
structure StrictRealization (P : Polygraph.{w} OmegaCat.diskIncl O) where
  /-- The space `|O|`. -/
  space : TopCat.{t}
  /-- The space is Hausdorff. -/
  t2Space : T2Space space
  /-- The cell structure. -/
  cwComplex : CWComplex (Set.univ : Set space)
  /-- The `n`-cells are the atomic `n`-morphisms. -/
  atomEquiv (n : ℕ) : P.atom n ≃ cwComplex.cell n
  /-- Every cell is a disk with two hemispheres. -/
  isGlobe (n : ℕ) (e : P.atom n) : IsGlobe (cwComplex.map n (atomEquiv n e))
  /-- The first hemisphere of a cell is glued along the source of the morphism. -/
  follows_src (n : ℕ) (e : P.atom (n + 1)) :
    Follows O.str P.atomCell (fun n e => cwComplex.map n (atomEquiv n e))
      (fun t => cwComplex.map (n + 1) (atomEquiv (n + 1) e) (Fin.snoc t (-1)))
      (O.str.src n (P.atomCell (n + 1) e))
  /-- The second hemisphere of a cell is glued along the target of the morphism. -/
  follows_tgt (n : ℕ) (e : P.atom (n + 1)) :
    Follows O.str P.atomCell (fun n e => cwComplex.map n (atomEquiv n e))
      (fun t => cwComplex.map (n + 1) (atomEquiv (n + 1) e) (Fin.snoc t 1))
      (O.str.tgt n (P.atomCell (n + 1) e))

end CategoryTheory.Polygraph
