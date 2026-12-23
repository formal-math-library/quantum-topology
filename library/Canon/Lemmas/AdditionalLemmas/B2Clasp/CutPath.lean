/-
Cut paths around the clasps of a web of the B2 spider.
-/
import Canon.FurtherNotions.B2Clasp
import Canon.Skein.Spider.B2Web

/-!
# Cut paths and partly convex clasps

A cut path joins the two ends of a clasp and separates the clasp from the rest of a web.  It is
transverse to the web, or cuts diagonally through tetravalent vertices.  It has the weight
`nλ₁ + (k + k')λ₂` if it crosses `n` strands `1` and `k` strands `2` and bisects `k'` vertices.
A clasp is partly convex if some cut path has a weight that is not greater than or equal to its own.

* `AdditionalLemmas.B2Clasp.pathEnds`, `AdditionalLemmas.B2Clasp.pathWeight`: what a path meets.
* `AdditionalLemmas.B2Clasp.HasCutPath`: the cut paths of a web up to isotopy.
* `AdditionalLemmas.B2Clasp.IsPartlyConvexAt`, `AdditionalLemmas.B2Clasp.HasPartlyConvexClasp`: webs with a
  partly convex clasp.
-/

namespace AdditionalLemmas.B2Clasp

open FurtherNotions.B2Clasp Skein.B2 Skein.PlanarWebSignature

open Strand

/-- The strands on either side of a cut path.  The list tells what the path meets from left to
right: `some c` is a strand `c`, which it crosses, and `none` is a tetravalent vertex, which it
bisects, so that two legs lie on either side. -/
def pathEnds (p : List (Option Strand)) : List Strand :=
  p.flatMap fun
    | some c => [c]
    | none => [single, single]

/-- The weight of a cut path: a bisected tetravalent vertex counts as a strand `2`. -/
def pathWeight (p : List (Option Strand)) : Fin 2 → ℕ :=
  weight (p.map fun c => c.getD double)

/-- A tetravalent vertex with two legs below and two above. -/
def crossingLayers : List extendedSignature.Layer :=
  [([single, single], .vertex none, []), ([single], .cap single, [single, single, single]),
    ([], .cap single, [single, single])]

/-- A thin strip along a cut path. -/
def strip : List (Option Strand) → List extendedSignature.Layer
  | [] => []
  | some c :: p => whiskLayers [c] [] (strip p)
  | none :: p =>
    whiskLayers [] (pathEnds p) crossingLayers ++ whiskLayers [single, single] [] (strip p)

/-- A web with strands drawn on its left. -/
theorem isWeb_whiskerLeft {s t : List Strand} {d : List extendedSignature.Layer}
    (a : List Strand) (h : extendedSignature.IsWeb s t d) :
    extendedSignature.IsWeb (a ++ s) (a ++ t) (whiskLayers a [] d) := by
  have := h.whisk (a := ()) a []
  rwa [List.append_nil, List.append_nil] at this

/-- A web with strands drawn on its right. -/
theorem isWeb_whiskerRight {s t : List Strand} {d : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb s t d) (b : List Strand) :
    extendedSignature.IsWeb (s ++ b) (t ++ b) (whiskLayers [] b d) :=
  h.whisk (a := ()) [] b

/-- The tetravalent vertex between two legs below and two above is a web. -/
theorem isWeb_crossingLayers :
    extendedSignature.IsWeb [single, single] [single, single] crossingLayers := by
  repeat' constructor

/-- A thin strip along a path is a web. -/
theorem isWeb_strip : ∀ p, extendedSignature.IsWeb (pathEnds p) (pathEnds p) (strip p)
  | [] => rfl
  | some c :: p => isWeb_whiskerLeft [c] (isWeb_strip p)
  | none :: p => (isWeb_whiskerRight isWeb_crossingLayers (pathEnds p)).append
      (isWeb_whiskerLeft [single, single] (isWeb_strip p))

/-- The web `c` has a cut path that meets `p` and cuts off the ends `s` between the ends `A` and
`B`: up to isotopy the web consists of a part `y` beyond the path, a thin strip along the path, and
a part `z` between the path and the ends `s`. -/
def HasCutPath (A s B : List Strand) (p : List (Option Strand)) {x : List Strand}
    (c : extendedSignature.WebClass [] x) : Prop :=
  ∃ (y z : List extendedSignature.Layer)
    (h : extendedSignature.IsWeb [] x (y ++ whiskLayers A B (strip p ++ z))),
    extendedSignature.IsWeb [] (A ++ pathEnds p ++ B) y ∧
      extendedSignature.IsWeb (pathEnds p) s z ∧ Quot.mk _ ⟨_, h⟩ = c

/-- The clasp `s` between the ends `A` and `B` of a web is partly convex: it has a cut path whose
weight is not greater than or equal to that of `s`. -/
def IsPartlyConvexAt (A s B : List Strand) {x : List Strand}
    (c : extendedSignature.WebClass [] x) : Prop :=
  ∃ p, HasCutPath A s B p c ∧ ¬ WeightLE (weight s) (pathWeight p)

/-- A web on the joined word of the clasps `C` has a partly convex clasp. -/
def HasPartlyConvexClasp (C : List (List Strand)) (c : extendedSignature.WebClass [] C.flatten) :
    Prop :=
  ∃ (A B : List (List Strand)) (s : List Strand), A ++ s :: B = C ∧
    IsPartlyConvexAt A.flatten s B.flatten c

/-- The basis webs with the ends `x`. -/
abbrev BasisWeb (x : List Strand) : Type :=
  {c : extendedSignature.WebClass [] x // IsNonElliptic c}

end AdditionalLemmas.B2Clasp
