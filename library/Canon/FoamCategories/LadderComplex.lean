/-
Complexes of ladder webs of coloured framed link diagrams, after Queffelec and Rose.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.FoamCategories.Foamation
import Canon.FoamCategories.LadderPiece
import Canon.KacMoody.DividedPower.Letter
import Canon.Lemmas.FoamCategories.FoamationBounded

/-!
# Complexes of coloured tangle diagrams in ladder form

At a stage `s` a word of strands of a diagram is a weight of `gl_{2s}`, that is an object of
`nFoam` under a foamation.  A layer of a diagram has a complex of webs between two of these
objects: at a crossing the image of a shifted Rickard complex or of its inverse, at a cup or a
cap one web in degree `0`, the image of a product of divided powers.  The complex of a diagram is
the horizontal composite of the complexes of its layers; this is the invariant of Queffelec and
Rose.

## Main definitions

* `FoamCat.stageWeight`: the weight of a word of strands at a stage.
* `FoamCat.shiftedRickard`: the shifted Rickard complexes.
* `FoamCat.layerUdotComplex`: the complex of webs of a layer.
* `FoamCat.ladderComplex`: the complex of a tangle diagram.
-/

noncomputable section

universe w v u

namespace FoamCat

open CategoryTheory CategoryTheory.Bicategory KacMoody
open scoped ZeroObject

variable {k : Type w} [CommRing k] {m : ℕ}

/-- A complex transported along equalities of its end points. -/
def castHomComplex {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {a a' b b' : B}
    (ha : a = a') (hb : b = b') (K : BoundedHomComplex a b) : BoundedHomComplex a' b' :=
  ha ▸ hb ▸ K

section Complexes

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)]

/-- The composite of the complexes of the layers of a diagram between two words. -/
def pathComplex [LocallyPreadditive B] {n : ℕ} (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)), IsTanglePath u ls v →
      BoundedHomComplex (o u) (o v)
  | [], u, _, h => castHomComplex rfl (congrArg o h) (identityComplex (o u))
  | l :: ls, _, v, h =>
    hcompComplex (castHomComplex (congrArg o h.1.symm) rfl (piece l))
      (pathComplex o piece ls _ v h.2)

end Complexes

/-- The weight of `gl_{2s}` of a word of strands at the stage `s`: its coordinates are the labels
of `FoamCat.stageObject`.

See more: queffelec-rose-athfraksl-n-foam p.181
Convention: a sequence of labels is the weight with these coordinates; the words of a diagram at a stage that fits it have even length at most `2 * s` and their sequences exactly `2 * s` labels, and for other words the sequence is cut or completed by zeros and the value is not used. -/
def stageWeight {n : ℕ} (s : ℕ) (u : List (Strand n)) : Fin (2 * s) → ℤ :=
  fun i => ((stageObject s u).getD i 0 : ℕ)

/-- A word of letters at nodes counted from `0`, read at the nodes of `gl_m`. -/
def nodeWord (m : ℕ) (w : List (ℤˣ × ℕ × ℕ)) : List (ℤˣ × Fin (m - 1) × ℕ) :=
  w.filterMap fun e => if h : e.2.1 < m - 1 then some (e.1, ⟨e.2.1, h⟩, e.2.2) else none

/-- The product of divided powers of a word at a weight. -/
def glDividedPower (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) : GlCompletedHom (k := k) lam mu :=
  KacMoody.U.dividedPower k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) w lam mu hw

/-- The Rickard complex `T_i 1_λ`, or its inverse when `inverse` is true, shifted by `[t]` in
homological and, in the source's convention, by `{-t}` in quantum degree. -/
def rickardShifted (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) (t : ℤ) :
    CochainComplex (GlCompletedHom (k := k) lam (glReflect i lam)) ℤ :=
  (shiftFunctor (CochainComplex (GlCompletedHom (k := k) lam (glReflect i lam)) ℤ)
      t).obj
    (((glShift lam (glReflect i lam) t).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (glRickard i lam inverse))

/-- The shifted Rickard complexes `T̃_i 1_λ` and, when `inverse` is true, `T̃_i^{-1} 1_λ`: with
`a` and `b` the coordinates `i` and `i + 1` of `λ`, the complex `T_i 1_λ` shifted by `[min a b]`
and, in the source's convention, by `{-min a b}`, and `T_i^{-1} 1_λ` by `[-min a b]` and
`{min a b}`.

See more: queffelec-rose-athfraksl-n-foam p.181
Convention: the source's `{-k}` is the shift `k` of `Shifted`; `[k]` multiplies the differential by `(-1)^k`; stated for every weight, the source's case being labels in `0, …, n`. -/
def shiftedRickard (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) :
    CochainComplex (GlCompletedHom (k := k) lam (glReflect i lam)) ℤ :=
  rickardShifted i lam inverse
    ((bif inverse then -1 else 1) * min (lam (leftUpright i)) (lam (rightUpright i)))

/-- A word of divided powers as a complex in degree `0` between two weights, zero when it does
not lead from the one to the other. -/
def glWordComplex (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ) :
    CochainComplex (GlCompletedHom (k := k) lam mu) ℤ :=
  (HomologicalComplex.single (GlCompletedHom (k := k) lam mu) (ComplexShape.up ℤ) 0).obj
    (if hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu then glDividedPower w lam mu hw
      else 0)

/-- The complex of a crossing at a node between two weights, zero when the second is not the
reflection of the first: the Rickard complex or, when `x` is in front, its inverse, shifted by
`FoamCat.crossingShift`.  At the weight of two forward strands this is the shifted Rickard
complex. -/
def glCrossingComplex {n : ℕ} (x y : Strand n) (over : Bool) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ :=
  if h : glReflect i lam = mu then h ▸ rickardShifted i lam over (crossingShift x y over)
  else (HomologicalComplex.single (GlCompletedHom (k := k) lam mu) (ComplexShape.up ℤ) 0).obj 0

/-- The argument of the 2-functor to foams in the complex of a layer at the stage `s`: at a
crossing the Rickard complex or its inverse at the node, shifted, and at a cup or a cap the
product of divided powers in degree `0`. -/
def glLayerComplex {n : ℕ} (s : ℕ) (l : LinkLayer n) :
    CochainComplex (GlCompletedHom (k := k) (stageWeight s (l.dom Strand.reverse PEmpty.elim))
      (stageWeight s (l.cod Strand.reverse PEmpty.elim))) ℤ :=
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl x) => glWordComplex (nodeWord (2 * s) (capWord s l.1 x l.2.2)) _ _
  | .inr (.inr (.inl x)) => glWordComplex (nodeWord (2 * s) (cupWord s l.1 x l.2.2)) _ _
  | .inr (.inr (.inr (x, y, over))) =>
    if hp : l.1.length < 2 * s - 1 then glCrossingComplex x y over ⟨l.1.length, hp⟩ _ _
    else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive C]

section Target

variable (Φ : Pseudofunctor (CategorifiedGl k m) C)
  (hΦ : ∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).Additive)

variable {n : ℕ} (hbd : RickardBounded Φ)

include hΦ in
/-- The image of a complex alone in degree `0` is bounded. -/
theorem finite_image_single (lam mu : Fin m → ℤ) (X : GlCompletedHom (k := k) lam mu) :
    {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ lam mu).obj
      (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj X).X p))}.Finite :=
  haveI := completedFunctor_additive Φ hΦ lam mu
  (Set.finite_singleton 0).subset fun p hp => by_contra fun h => hp (Functor.map_isZero _
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X p h))

include hΦ hbd in
/-- The image of the complex of a crossing is bounded. -/
theorem finite_image_crossing (x y : Strand n) (over : Bool) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) :
    {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ lam mu).obj
      ((glCrossingComplex (k := k) x y over i lam mu).X p))}.Finite := by
  unfold glCrossingComplex
  split
  · rename_i h
    subst h
    exact ((hbd i lam over (crossingShift x y over)).preimage
      (add_left_injective (crossingShift x y over)).injOn).subset fun _ hp => hp
  · exact finite_image_single Φ hΦ lam mu 0

end Target

section Ladder

variable {n s : ℕ} (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) C)
  (hΦ : ∀ a b : CategorifiedGl k (2 * s), (Φ.mapFunctor a b).Additive)
  (hbd : RickardBounded Φ)

include hΦ hbd in
/-- The image of the complex of a layer is bounded. -/
theorem finite_image_piece (l : LinkLayer n) :
    {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ _ _).obj
      ((glLayerComplex (k := k) s l).X p))}.Finite := by
  obtain ⟨u, f | x | x | ⟨x, y, over⟩, v⟩ := l
  · exact f.elim
  · exact finite_image_single Φ hΦ _ _ _
  · exact finite_image_single Φ hΦ _ _ _
  · change {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ _ _).obj
      ((if hp : u.length < 2 * s - 1 then glCrossingComplex (k := k) x y over ⟨u.length, hp⟩ _ _
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0).X p))}.Finite
    split
    · exact finite_image_crossing Φ hΦ hbd x y over _ _ _
    · exact finite_image_single Φ hΦ _ _ _

/-- The image of the complex of a layer, as a bounded complex. -/
def layerComplex (l : LinkLayer n) :
    BoundedHomComplex (completedObj Φ (stageWeight s (l.dom Strand.reverse PEmpty.elim)))
      (completedObj Φ (stageWeight s (l.cod Strand.reverse PEmpty.elim))) :=
  haveI := completedFunctor_additive Φ hΦ (stageWeight s (l.dom Strand.reverse PEmpty.elim))
    (stageWeight s (l.cod Strand.reverse PEmpty.elim))
  ⟨((completedFunctor Φ _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj (glLayerComplex s l),
    finite_image_piece Φ hΦ hbd l⟩

end Ladder

section Turning

open Diagram.Layered Diagram.Layered.Piece

variable {n : ℕ} (p : List (Strand n)) (x y : Strand n) (over : Bool) (q : List (Strand n))

/-- The layers that build the crossing of `x` and `y`, between the strands `p` above and `q` below,
from a left-directed crossing: a strand that runs to the right is led through a cup and a cap, so
that it crosses to the left. -/
def turnedCrossing : List (LinkLayer n) :=
  match x.forward, y.forward with
  | true, true => [(p, cross x y over, q)]
  | true, false => [(p, cup y, x :: y :: q), (p ++ [y], cross y.reverse x (!over), y :: q),
      (p ++ [y, x], cap y, q)]
  | false, true => [(p ++ [x, y], cup x.reverse, q),
      (p ++ [x], cross y x.reverse (!over), x :: q), (p, cap x.reverse, y :: x :: q)]
  | false, false => [(p, cup y, x :: y :: q), (p ++ [y], cup x, y.reverse :: x :: y :: q),
      (p ++ [y, x], cross x.reverse y.reverse over, x :: y :: q),
      (p ++ [y, x, y.reverse], cap x, y :: q), (p ++ [y, x], cap y, q)]

/-- These layers lead where the crossing leads. -/
theorem isTanglePath_turnedCrossing :
    IsTanglePath (p ++ [x, y] ++ q) (turnedCrossing p x y over q) (p ++ [y, x] ++ q) := by
  unfold turnedCrossing
  split <;> simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]

end Turning

section Foamation

variable {n s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The complex of webs of one layer of a diagram at the stage `s`, between the objects of the
words of strands before and after the layer.  Here `Φ` is the foamation 2-functor `Φ_n` of
`gl_{2s}`, given by its values: one with these values exists over every commutative ring, and any
two give isomorphic complexes.

* A crossing of two strands that run to the left gets the image under `Φ` of the shifted Rickard
  complex at its node, or of its inverse when the upper right strand is in front.
* Any other crossing is built from left-directed ones with cups and caps and has the composite of
  the complexes of these pieces.
* A cup or a cap gets one web in degree `0`, the image of its product of divided powers: the rung
  that splits `n` or merges into `n`, composed with the rungs that carry the labels `n` and `0` to
  and from their places in the canonical sequence.

See more: queffelec-rose-athfraksl-n-foam p.182
See more: queffelec-rose-athfraksl-n-foam p.184
See more: queffelec-rose-athfraksl-n-foam p.185
See more: queffelec-rose-athfraksl-n-foam p.183
Convention: `Φ` is `Φ_n`, fixed by `IsFoamation` (unique up to iso); `n`, `0` pass strands by p.184's webs, `Φ` of the one surviving term of unshifted `T^±1`; crossings: node = strands before, backward counts `n-a`, shift `crossingShift`; of the two ways to turn a rightward crossing one is used; `k` any commutative ring; idempotents split; unused at unfitting layers. -/
def layerUdotComplex (hΦ : IsFoamation n Φ) : ∀ l : LinkLayer n,
    BoundedHomComplex (completedObj Φ (stageWeight s (l.dom Strand.reverse PEmpty.elim)))
      (completedObj Φ (stageWeight s (l.cod Strand.reverse PEmpty.elim)))
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    if x.forward && y.forward then
      layerComplex Φ hΦ.additive hΦ.rickardBounded (p, .inr (.inr (.inr (x, y, over))), q)
    else pathComplex (fun w => completedObj Φ (stageWeight s w))
      (layerComplex Φ hΦ.additive hΦ.rickardBounded) (turnedCrossing p x y over q) _ _
      (isTanglePath_turnedCrossing p x y over q)
  | l => layerComplex Φ hΦ.additive hΦ.rickardBounded l

/-- The complex `⟦τ⟧` of a coloured diagram `τ` of a framed tangle at the stage `s`: a bounded
complex of webs from the object of the word `u` of its right ends to that of the word `v` of its
left ends, with foams as morphisms, the horizontal composite of the complexes that the foamation
2-functor `Φ_n` of `gl_{2s}` gives to its layers; `Φ` is this 2-functor, given by its values.
A link diagram is the case in which both words are empty.

See more: queffelec-rose-athfraksl-n-foam p.185
See more: queffelec-rose-athfraksl-n-foam p.186
Convention: `Φ` is any foamation, that is `Φ_n`: `IsFoamation` fixes its values (proved: one exists over every `k`, all give equivalent complexes); the first layer acts first; `k` any commutative ring; idempotents split; `s` is large enough when `FitsStage` holds for `s - 2`, else the value is not used. -/
def ladderComplex (hΦ : IsFoamation n Φ) {u v : List (Strand n)} (ls : List (LinkLayer n))
    (h : IsTanglePath u ls v) :
    BoundedHomComplex (completedObj Φ (stageWeight s u)) (completedObj Φ (stageWeight s v)) :=
  pathComplex (fun w => completedObj Φ (stageWeight s w)) (layerUdotComplex hΦ) ls u v h

end Foamation

end FoamCat

end
