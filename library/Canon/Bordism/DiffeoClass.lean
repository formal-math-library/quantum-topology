/-
Closed oriented manifolds up to orientation-preserving diffeomorphism.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Classes of closed oriented manifolds

The closed oriented smooth manifolds of dimension `n`, connected or not and with the empty one
allowed, up to orientation-preserving diffeomorphism.  Disjoint union and reversal of the
orientation pass to the classes.

## Main definitions

* `BordismB.DiffeoClass n`: the set of classes, with `BordismB.DiffeoClass.mk M` the class of `M`.
* `BordismB.DiffeoClass.reverse`, `BordismB.DiffeoClass.disjointUnion`: the two operations.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace DiffeoClass

/-- Orientation-preserving diffeomorphism, as an equivalence relation on the closed oriented
manifolds of dimension `n`. -/
def setoid (n : ℕ) : Setoid (ClosedOrientedManifold n) where
  r M N := M.orientation.Diffeomorphic N.orientation
  iseqv :=
    { refl := fun M => ⟨Diffeomorph.refl (𝓡 n) M.carrier ∞,
        M.orientation.preserves_diffeomorph_refl⟩
      symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩
      trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩ }

/-- Equivalent manifolds have equivalent reverses. -/
theorem reverse_congr {n : ℕ} {M N : ClosedOrientedManifold n} :
    (setoid n).r M N → (setoid n).r M.reverse N.reverse :=
  fun ⟨f, hf⟩ => ⟨f, Manifold.Orientation.preserves_neg_neg_iff.2 hf⟩

/-- Equivalent manifolds have equivalent disjoint unions. -/
theorem sum_congr {n : ℕ} {M M' N N' : ClosedOrientedManifold n} :
    (setoid n).r M M' → (setoid n).r N N' → (setoid n).r (M.sum N) (M'.sum N') :=
  fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨ClosedOrientedManifold.sumCongr f g,
    ClosedOrientedManifold.preserves_sumCongr hf hg⟩

end DiffeoClass

/-- The set of closed oriented smooth manifolds of dimension `n` up to orientation-preserving
diffeomorphism.  Disconnected manifolds are allowed, and the empty manifold gives one element.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3
Convention: this is the pages' abbreviation Ṁ = Ṁ(∅) for the closed manifolds, in any dimension `n` (the sources take 3); the classes with boundary marked by S are `SigmaManifold.Class S`, which for S = ∅ is this set; diffeomorphisms are smooth and preserve orientation. -/
def DiffeoClass (n : ℕ) : Type 1 :=
  Quotient (DiffeoClass.setoid n)

namespace DiffeoClass

variable {n : ℕ}

/-- The class of a closed oriented manifold: the basis element of the span of the closed
manifolds which it gives.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3 -/
def mk (M : ClosedOrientedManifold n) : DiffeoClass n :=
  Quotient.mk (setoid n) M

/-- Two manifolds have the same class exactly when some orientation-preserving diffeomorphism
carries one onto the other. -/
theorem mk_eq_mk {M N : ClosedOrientedManifold n} :
    mk M = mk N ↔ M.orientation.Diffeomorphic N.orientation :=
  Quotient.eq

/-- The class of the same manifold with the opposite orientation. -/
def reverse : DiffeoClass n → DiffeoClass n :=
  Quotient.map ClosedOrientedManifold.reverse fun _ _ => reverse_congr

/-- The class of the disjoint union of representatives of two classes. -/
def disjointUnion : DiffeoClass n → DiffeoClass n → DiffeoClass n :=
  Quotient.map₂ ClosedOrientedManifold.sum fun _ _ h _ _ h' => sum_congr h h'

/-- Reversal is computed on representatives. -/
theorem reverse_mk (M : ClosedOrientedManifold n) : reverse (mk M) = mk M.reverse :=
  rfl

/-- The disjoint union is computed on representatives. -/
theorem disjointUnion_mk (M N : ClosedOrientedManifold n) :
    disjointUnion (mk M) (mk N) = mk (M.sum N) :=
  rfl

end DiffeoClass

end BordismB
