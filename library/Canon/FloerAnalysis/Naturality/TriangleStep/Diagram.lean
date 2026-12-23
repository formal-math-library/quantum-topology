/-
Pointed Heegaard triple-diagrams and data for nearly symmetric structures on them.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# Triple-diagrams

Three families `α`, `β`, `γ` of attaching circles on a surface `Σ` and a basepoint `z` off them make
a pointed Heegaard triple-diagram `(Σ, α, β, γ, z)`.  Holomorphic triangles with their edges on the
three tori are counted for families of nearly symmetric almost complex structures, which need one
triple `(j, η, V)` for the three families.

## Main definitions

* `FloerAnalysis.IsTripleDiagram a b c z`: pointed Heegaard triple-diagrams.
* `FloerAnalysis.TripleData D`: a triple-diagram in general position that extends the diagram `D`,
  with the data of nearly symmetric structures.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

/-- The families `a`, `b`, `c` of `d` circles on the surface `S` and the point `z` are a *pointed
Heegaard triple-diagram* of genus `d`: `S` is a closed surface of genus `d`, each family is a
complete set of attaching circles for a handlebody, that is, its circles are smoothly embedded and
disjoint and their complement is connected, and the basepoint `z` lies off all the circles.

See more: ozsvath-szabo-holomorphic-disks p.60 ; ozsvath-szabo-holomorphic-disks p.59
Convention: the orientation of the surface is that of a complex structure; the circles are numbered and parametrised; no condition on how different families cross. -/
structure IsTripleDiagram {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} (a b c : Fin d → Circle → S) (z : S) : Prop where
  /-- The surface is closed of genus `d`. -/
  isOfType : Surface.IsOfType S d 0 0
  /-- The first family consists of attaching circles, off the basepoint. -/
  first : IsAttachingFamily a z
  /-- The second family consists of attaching circles, off the basepoint. -/
  second : IsAttachingFamily b z
  /-- The third family consists of attaching circles, off the basepoint. -/
  third : IsAttachingFamily c z

variable {X : BasedThreeManifold}

/-- A pointed triple-diagram `(Σ, α, β, γ, z)` in general position that extends the diagram `D`,
*with data* `(j, η, V)` *for its nearly symmetric structures*, from which its holomorphic triangles
take their almost complex structures: marked points, one at least in each region of the complement
of all the circles, the basepoint among them; an open set `V` about the diagonal and the tuples with
a marked point, whose closure misses the three tori; and the metric of the Kähler form `η`.  That
they have these properties, `V` being open and the marked points finitely many and off the circles,
is part of the existence of one structure that is nearly symmetric for them and each two of the
three families.

The families cross transversally, as the source always assumes (p. 86), and no point lies on all
three: at a common point of the tori a constant triangle is holomorphic for every structure.  The
closure of `V`, and not just `V`, misses the tori: were `V` all but the tori, then, as we formalise it, every structure would
be that of the symmetric product, and none could be generic, as Theorem 3.4 needs.  A marked point
lies in every region, so that a holomorphic triangle has no negative multiplicity, as in Lemma 3.2.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.19 ; ozsvath-szabo-holomorphic-disks p.59
Convention: three tori for two; a marked point in every region, one the basepoint; closure of `V`, not just `V`, off the tori; general position: transverse families, no triple points; surface, `j`, two families: those of a diagram embedded in a three-manifold; `J`, of which one exists, varies and is no field. In full: Def 3.1 for three tori, as triangles need it: a marked point in every region (pp. 19, 75), else Lemma 3.2, as we formalise it, fails in Lean, the basepoint being one; closure of `V`, not just `V`, off the tori, else Thm 3.4, as we formalise it, fails in Lean; general position, as the source always assumes (p. 86): transverse families, no triple points; `j` is `D`'s; `J` varies over these data, left to the uses, no field; that one exists makes `marked` finite, off the circles, `V` open; the surface and two of the families are those of a diagram embedded in a three-manifold. -/
structure TripleData (D : AnalyticDiagram X.orientation) where
  /-- The third family of circles. -/
  third : Fin (D.genus + 1 - 1) → Circle → D.Surface
  /-- With the circles and the basepoint of the diagram it makes a triple-diagram. -/
  isTripleDiagram : IsTripleDiagram D.lower D.upper third D.basepoint
  /-- Its circles cross the lower circles transversally. -/
  transverse_lower : ∀ i j s t, D.lower i s = third j t →
    ((starRingEnd ℂ) (velocity (D.lower i) s) * velocity (third j) t).im ≠ 0
  /-- Its circles cross the upper circles transversally. -/
  transverse_upper : ∀ i j s t, D.upper i s = third j t →
    ((starRingEnd ℂ) (velocity (D.upper i) s) * velocity (third j) t).im ≠ 0
  /-- No point lies on circles of the three families. -/
  no_triple_point : ∀ i j l,
    Set.range (D.lower i) ∩ Set.range (D.upper j) ∩ Set.range (third l) = ∅
  /-- The marked points. -/
  marked : Set D.Surface
  /-- The basepoint is marked. -/
  basepoint_mem : D.basepoint ∈ marked
  /-- The open set about the diagonal and the divisors of the marked points. -/
  nearDiagonal : Set (SymmetricProductSpace D.Surface (D.genus + 1 - 1))
  /-- The Hermitian metric of the Kähler form. -/
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p
  /-- Some structure is nearly symmetric for each two of the families. -/
  exists_isNearlySymmetric : ∃ J,
    HeegaardFloer.IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) marked nearDiagonal
      metric J ∧
    HeegaardFloer.IsNearlySymmetric (Set.range ∘ D.upper) (Set.range ∘ third) marked nearDiagonal
      metric J ∧
    HeegaardFloer.IsNearlySymmetric (Set.range ∘ third) (Set.range ∘ D.lower) marked nearDiagonal
      metric J
  /-- Every region of the three families contains a marked point. -/
  meetsEveryRegion : ∀ p ∉ ⋃ k, Set.range (D.lower k) ∪ Set.range (D.upper k) ∪ Set.range (third k),
    ∃ q ∈ marked, q ∈ connectedComponentIn
      (⋃ k, Set.range (D.lower k) ∪ Set.range (D.upper k) ∪ Set.range (third k))ᶜ p
  /-- The closure of the open set misses the three tori. -/
  disjoint_closure : Disjoint (closure nearDiagonal) (torus (Set.range ∘ D.lower) ∪
    torus (Set.range ∘ D.upper) ∪ torus (Set.range ∘ third))

namespace TripleData

variable {D : AnalyticDiagram X.orientation} (T : TripleData D)

/-- The circles of the third family are smoothly embedded. -/
theorem third_isSmoothEmbedding (i : Fin (D.genus + 1 - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (T.third i) :=
  T.isTripleDiagram.third.1 i

/-- The circles of the third family are disjoint from one another. -/
theorem third_disjoint :
    Pairwise fun i j => Disjoint (Set.range (T.third i)) (Set.range (T.third j)) :=
  T.isTripleDiagram.third.2.1

/-- The surface without the third family is connected and holds the basepoint. -/
theorem third_component (p : D.Surface) (hp : p ∉ ⋃ i, Set.range (T.third i)) :
    D.basepoint ∈ connectedComponentIn (⋃ i, Set.range (T.third i))ᶜ p :=
  T.isTripleDiagram.third.2.2.1.subset_connectedComponentIn hp subset_rfl
    T.isTripleDiagram.third.2.2.2

end TripleData

end FloerAnalysis
