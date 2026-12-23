/-
Statements on Milnor's invariants of links: well-definedness and invariance.
-/
import Canon.Knot.MilnorMu
import Canon.Knot.LinkConcordance
import Canon.Knot.LinkHomotopy
import Canon.Knot.OrderedLinkAmbient
import Canon.Knot.TameLink

/-!
# Milnor's invariants: statements
-/

open Metric
open scoped Manifold

namespace Knot

/-- The indeterminacy of Milnor's number of a tame link, and the number modulo it, do not depend
on the choices of base point, paths, tubes, truncation and words.

Catalogue: qt-thm-w-milnor-s-invariants-are-well-defined-modulo
First proved or stated (we believe): Milnor (1957), Isotopy of links. -/
theorem milnorMu_well_defined {m : ℕ}
    (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L)
    (I : List (Fin m)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin m → FreeGroup (Fin m)) (hw : IsMilnorWords L q w) (hw' : IsMilnorWords L q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] :=
  sorry

/-- Milnor's invariants of ambient isotopic ordered oriented tame links agree.

Catalogue: qt-thm-w-isotopy-invariance-of-milnor-s-invariants
First proved or stated (we believe): Milnor (1957), Isotopy of links. -/
theorem milnorMu_of_orderedLinkAmbientIsotopic {n : ℕ}
    (L L' : Fin n → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L)
    (hL' : IsTameLink L') (h : OrderedLinkAmbientIsotopic L L')
    (I : List (Fin n)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin n → FreeGroup (Fin n)) (hw : IsMilnorWords L q w) (hw' : IsMilnorWords L' q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] :=
  sorry

/-- Milnor's invariants of concordant smooth links agree.

Catalogue: qt-thm-w-concordance-invariance-of-milnor-s-invariants
First proved or stated (we believe): Stallings (1965), Homology and central series of groups [essentially this result]; Casson (1975), Link cobordism and Milnor's invariant [topological concordance invariance, from Stallings' theorem]. -/
theorem milnorMu_of_concordant {m : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (h : L.Concordant L')
    (I : List (Fin m)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin m → FreeGroup (Fin m)) (hw : IsMilnorWords (fun i => L i) q w)
    (hw' : IsMilnorWords (fun i => L' i) q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] :=
  sorry

/-- Milnor's invariants with pairwise distinct indices agree for link-homotopic smooth links.

Catalogue: qt-thm-w-link-homotopy-invariance-of-milnor-s-invariants
First proved or stated (we believe): Milnor (1957), Isotopy of links. -/
theorem milnorMu_of_linkHomotopic {m : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (h : LinkHomotopic (fun i => L i) (fun i => L' i))
    (I : List (Fin m)) (hI : 2 ≤ I.length) (hnd : I.Nodup) (q q' : ℕ) (hq : I.length ≤ q)
    (hq' : I.length ≤ q') (w w' : Fin m → FreeGroup (Fin m))
    (hw : IsMilnorWords (fun i => L i) q w) (hw' : IsMilnorWords (fun i => L' i) q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] :=
  sorry

end Knot
