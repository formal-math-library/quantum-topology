/-
Diagrams transverse to a pants decomposition in the state space of a handlebody.
-/
import Canon.Export.Skein.ColouredLink
import Canon.Export.TQFT.CollarFlatness
import Canon.Export.TQFT.CollarSign
import Canon.Manifold3.EssentialDisc
import Canon.Skein.CurveClass
import Canon.Surface.ClosedOriented
import Canon.Surface.PantsDecomposition
import Canon.TuraevViro.Admissible
import Canon.WRT.BHMVSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Diagrams transverse to a pants decomposition

* `Export.exists_vector_span_of_one_lt`: diagrams with given crossing numbers and signs span one
  line modulo fewer crossings.
* `Export.mem_crossingSpan_of_not_admissible`: an inadmissible pair of pants reduces crossings.
-/

open scoped Manifold ContDiff
open WRT

noncomputable section

namespace Export

/-- **Diagrams with given crossing numbers span one line.**  Let `F` be a closed connected
oriented surface and `s` a splitting of the 3-sphere along it, so that `F` bounds the first
handlebody.  Let the curves `P e` be a pants decomposition with at least two curves, each
bounding a properly embedded disc in that handlebody, let `m` give a number for each curve and
`σ` a sign pattern.  Over a field, with `A² + A⁻² ≠ 0`, some vector `w` has this property: the
vector of every flat link of the thickened surface whose shadow `C` crosses the curves
transversally, with signs `σ` and crossing numbers `m`, is a combination of `w` and of the
vectors of such diagrams of signs `σ` with crossing numbers smaller than `m` for the
componentwise order.

Catalogue: qt-thm-w-export-simplediagram-ispantsdecomposition-exists-vector-span-of-one-lt
Convention: a flat link is, up to vertical isotopy, the band over its shadow (`Skein.curveClass`), pushed through the collar onto the empty link of the handlebody in `WRT.BHMVSpace`; any genus `g` splitting along `F`, the standard one being a case; the sign pattern is the class mod 2 in the handlebody. -/
theorem exists_vector_span_of_one_lt {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    {g : ℕ} (S : Surface.ClosedOriented F g) (s : HeegaardSplitting S.orientation g)
    {K : Type*} [Field K] (A : Kˣ) (hA : (A : K) ^ 2 + (↑A⁻¹ : K) ^ 2 ≠ 0)
    {k : ℕ} (hk : 1 < k) (P : Knot.Link (𝓡 2) F k)
    (hP : Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
    (D : Fin k → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDP : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ =
      (fun x => s.bicollar (x, 0)) '' Set.range (P e))
    (m : Fin k → ℕ) (σ : C(s.lower, Circle) → ℤˣ) :
    ∃ w : BHMVSpace s K A, ∀ (n : ℕ) (C : Knot.Link (𝓡 2) F n),
      (∀ i e a b, C i a = P e b → LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) →
      collarSign s C = σ → (fun e => (C.carrier ∩ Set.range (P e)).ncard) = m →
      skeinOperator s K A (Skein.curveClass S.orientation K A C.carrier)
          (BHMVSpace.ofLink s K A ∅) ∈
        Submodule.span K {w} ⊔ Submodule.span K {v : BHMVSpace s K A |
          ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
            (∀ i e a b, C' i a = P e b → LinearIndependent ℝ
              ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
                mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) ∧
            collarSign s C' = σ ∧ (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
            skeinOperator s K A (Skein.curveClass S.orientation K A C'.carrier)
              (BHMVSpace.ofLink s K A ∅) = v} := sorry

/-- **An inadmissible pair of pants reduces the crossing numbers.**  Let `F`, `s` and the curves
`P e` be as in `Export.exists_vector_span_of_one_lt`, let `β e` be disjoint annular collars of
the curves, let `N ≥ 3` be odd and `A` a primitive `N`-th root of unity in a field.  Let `L` be
any framed link of `F × ℝ` which, over the collars, is vertically framed, has no double point in
its shadow and crosses the curves transversally, and let `m e` be the numbers of crossings, each
even and at most `N - 2`.  Let three distinct sides `q l` of curves lie in one component of the
complement of the curves, with a triple of crossing numbers not admissible at `N`.  Then the
vector of the skein class of `L` is a combination of vectors of diagrams with the same signs,
with at most as many crossings at every curve and fewer at some curve.

Catalogue: qt-thm-w-export-simplediagram-ispantsdecomposition-mem-crossingspan-of-not-isadmissibl
Convention: collar vector: the class pushed onto the empty link of the first handlebody in `WRT.BHMVSpace`; flat: vertically framed, no double point, read on given bands; collars may be topological, transversality at the curves; a side: curve and collar end; signs: class mod 2; combination by flat links. -/
theorem mem_crossingSpan_of_not_admissible {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    {g : ℕ} (S : Surface.ClosedOriented F g) (s : HeegaardSplitting S.orientation g)
    {K : Type*} [Field K] (A : Kˣ) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N)
    {k : ℕ} (hk : 1 < k) (P : Knot.Link (𝓡 2) F k)
    (hP : Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
    (D : Fin k → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDP : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ =
      (fun x => s.bicollar (x, 0)) '' Set.range (P e))
    (β : Fin k → Circle × ℝ → F) (hβ : ∀ e, Topology.IsOpenEmbedding (β e))
    (hβP : ∀ e t, β e (Circle.exp t, 0) = P e t)
    (hβd : Pairwise fun e e' => Disjoint (Set.range (β e)) (Set.range (β e')))
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandParametrisation L b)
    (hvert : IsVerticallyFramedOver b (⋃ e, Set.range (β e)))
    (hflat : ∀ i j t t', (b i (t, 0)).1 ∈ ⋃ e, Set.range (β e) →
      (b i (t, 0)).1 = (b j (t', 0)).1 → i = j ∧ ∃ z : ℤ, t' = t + z)
    (htrans : ∀ i e a c, (b i (a, 0)).1 = P e c → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => (b i (t, 0)).1) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)])
    (m : Fin k → ℕ)
    (hmL : ∀ e, m e = ((⋃ i, Set.range fun t => (b i (t, 0)).1) ∩ Set.range (P e)).ncard)
    (hm : ∀ e, Even (m e) ∧ m e ≤ N - 2)
    (q : Fin 3 → Fin k × Bool) (hq : Function.Injective q)
    (hqs : ∀ l, connectedComponentIn P.carrierᶜ (β (q l).1 (1, bif (q l).2 then 1 else -1)) =
      connectedComponentIn P.carrierᶜ (β (q 0).1 (1, bif (q 0).2 then 1 else -1)))
    (hadm : ¬ TuraevViro.Admissible N (m (q 0).1) (m (q 1).1) (m (q 2).1)) :
    skeinOperator s K A (Skein.SkeinModule.mk (Skein.thickenedOrientation S.orientation) K A L)
        (BHMVSpace.ofLink s K A ∅) ∈
      Submodule.span K {v : BHMVSpace s K A |
        ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
          (∀ i e a c, C' i a = P e c → LinearIndependent ℝ
            ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)]) ∧
          collarSign s C' = linkCollarSign s hb ∧
          (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
          skeinOperator s K A (Skein.curveClass S.orientation K A C'.carrier)
            (BHMVSpace.ofLink s K A ∅) = v} := sorry

end Export

end
