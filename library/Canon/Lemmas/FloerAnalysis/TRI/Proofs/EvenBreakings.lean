/-
The broken configurations of the classes of index one are evenly many.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BrokenConfigurations
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Even breakings of a regular family

For good paths and a family with regular triangles the classes of index zero have finitely many
triangles.  A class of index one has a curve of triangles, and a sequence of them without limit
breaks into one disc of index one at a vertex and a triangle of index zero.  So when all these
configurations can be glued they are evenly many (Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_triangleModuli_of_index_zero`,
  `FloerAnalysis.MultiAnalyticData.finite_trianglePoints_of_index_zero`,
  `FloerAnalysis.MultiAnalyticData.finite_configurations`: finiteness.
* `FloerAnalysis.MultiAnalyticData.exists_breaking_data`: a broken limit is a configuration.
* `FloerAnalysis.MultiAnalyticData.hasEvenBreakings_of_gluable`: the parity.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

omit hp hp' hfred hJij hJjl hJil in
/-- No triangle of a regular family has a `w`-free class of negative index. -/
theorem index_nonneg_of_mem_regular (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {c : D.TriClass x y v}
    (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ) :
    0 ≤ μ := by
  obtain ⟨hreg, T, hT, hfam⟩ := hK
  obtain ⟨u, hu⟩ := hne
  exact Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path
    (hindex T hT) hμ hreg hu

/-- **A class of index zero has finitely many triangles.** -/
theorem finite_triangleModuli_of_index_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {c : D.TriClass x y v} (hfree : IsWFreeTriangle D.w c)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0) :
    Finite (D.ModuliPoints K x y v c) := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  refine (Δ.finite_triangleModuli hij hjl hil hfam hJij.path hJjl.path hJil.path hJij.positive
    hJjl.positive hJil.positive (fun a b q c' ν _ hν hνi => ?_) hfree le_rfl hμ ?_).to_subtype
  · refine eq_empty_of_forall_notMem fun u hu => hν.not_ge ?_
    exact Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij.toIsRegularPath
      hJjl.toIsRegularPath hJil.toIsRegularPath ⟨u, hu⟩
      hνi
  · exact Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path
      hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T) (hfred T hT)
      (hindex T hT) hreg hμ

/-- **The counted rigid triangles under a bound are finitely many.** -/
theorem finite_trianglePoints_of_index_zero (b : ℕ) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) :
    Finite (D.TrianglePoints
      (fun _ _ _ ψ => ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)) 0
      (D.ModuliPoints K) x y v) := by
  obtain ⟨-, T, hT, hfam⟩ := id hK
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  exact Δ.finite_trianglePoints x y v ⟨b, fun ψ _ hψ _ => hψ⟩
    (fun ψ hψ => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hψ)
    (fun b => (Δ.finite_triangleClasses G hij hjl hil hJij.path hJjl.path hJil.path hfam x y v
      b).subset fun ψ hψ => ⟨hψ.1, hψ.2.2.2.1, hψ.2.2.2.2⟩)
    fun ψ hw hμ _ => Δ.finite_triangleModuli_of_index_zero hij hjl hil hp hp' hJij hJjl hJil
      hfred hindex hK hw hμ

omit hp hp' hfred in
/-- A holomorphic triangle of a regular family bounds the index of its class below by zero. -/
theorem hasIndexBound_of_mem_regular {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {c : D.TriClass x y v}
    (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty) : D.HasIndexBound c 0 := by
  obtain ⟨u, hu⟩ := id hne
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c
  exact ⟨fun o n hn => (Δ.multiplicity_nonneg_of_triangle hfam hu
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem o)) hn).1,
    fun _ => ⟨μ, hμ,
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hne hμ⟩⟩

omit hp hp' hfred in
/-- **A broken limit is a configuration.**  A disc spliced with a triangle of a regular family to
a `w`-free class of index one has index one, and the triangle index zero. -/
theorem exists_breaking_data {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {k : D.TriClass x y v} (hfree : IsWFreeTriangle D.w k)
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1) :
    (∀ x' (d : D.DiscClass x x') (c : D.TriClass x' y v),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 d, ∃ z, w z ≠ x'.1) →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty → spliceFirst d c = k →
      (IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w d ∧
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) d 1) ∧ IsWFreeTriangle D.w c ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0) ∧
    (∀ y' (d : D.DiscClass y y') (c : D.TriClass x y' v),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 d, ∃ z, w z ≠ y'.1) →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty → spliceSecond d c = k →
      (IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w d ∧
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) d 1) ∧ IsWFreeTriangle D.w c ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0) ∧
    ∀ v' (d : D.DiscClass v' v) (c : D.TriClass x y v'),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve l)) v'.1 v.1 d, ∃ z, w z ≠ v'.1) →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty → spliceThird c d = k →
      (IsWFree (range ∘ D.curve i) (range ∘ D.curve l) D.w d ∧
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) d 1) ∧ IsWFreeTriangle D.w c ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have huniq := Polygon.existsUnique_isTriangleIndex ha hb hc (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) k
  have hB := fun {p q m} {c : D.TriClass p q m}
      (h : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty) =>
    Δ.hasIndexBound_of_mem_regular hij hjl hil hJij hJjl hJil hindex hK h
  refine ⟨?_, ?_, ?_⟩ <;> intro q d c ⟨w, hw, z, hz⟩ hne hsp <;> subst hsp
  · obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceFirst hij hJij.path hw (hB hne).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB hne).2 hcf
    obtain ⟨ρ, hρ1, hρ⟩ := hJij.positive _ _ d w hw
      (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) ⟨z, hz⟩) hdf
    have hsum : ρ + ν = 1 := huniq.unique (Polygon.isTriangleIndex_spliceFirst ha hb hc
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    exact ⟨⟨hdf, hρ⟩, hcf, hν⟩
  · obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceSecond hjl hJjl.path hw (hB hne).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB hne).2 hcf
    obtain ⟨ρ, hρ1, hρ⟩ := hJjl.positive _ _ d w hw
      (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) ⟨z, hz⟩) hdf
    have hsum : ρ + ν = 1 := huniq.unique (Polygon.isTriangleIndex_spliceSecond ha hb hc
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    exact ⟨⟨hdf, hρ⟩, hcf, hν⟩
  · obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceThird hil hJil.path hw (hB hne).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB hne).2 hcf
    obtain ⟨ρ, hρ1, hρ⟩ := hJil.positive _ _ d w hw
      (exists_apply_ne_apply (Or.inl hw.2.choose.1) ⟨z, hz⟩) hdf
    have hsum : ν + ρ = 1 := huniq.unique (Polygon.isTriangleIndex_spliceThird ha hb hc
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hν hρ) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    exact ⟨⟨hdf, hρ⟩, hcf, hν⟩

omit hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK in
include Δ in
/-- No holomorphic disc has a negative multiplicity at a marked point. -/
private theorem disc_nonneg_marked {a b : Fin N} (hab : a ≠ b) {P : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {x y : D.Generator a b} (O : D.DiscPoints P x y) {q : D.Surface} (hq : q ∈ Δ.marked) {m : ℤ}
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      q O.1.1 m) : 0 ≤ m := by
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  refine hasClassMultiplicity_nonneg
    (fun k => (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed)
    (fun k => (isCompact_range ((D.isCurveFamily_curve b).continuous k)).isClosed)
    (Δ.pairData a b hab).meetsEveryRegion hV hBV hP.2.1 (D.discRep_spec O).1 ?_ hm
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun k => ⟨D.notMem_circle (Δ.marked_finite_and_off.2 q hq) a k,
    D.notMem_circle (Δ.marked_finite_and_off.2 q hq) b k⟩

/-- **The configurations over one class are finitely many**: the multiplicities of the class bound
those of their triangles, as no disc is negative at a marked point. -/
theorem finite_configurations {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (k : D.TriClass x y v) :
    Finite {t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) x y v //
        D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = k} := by
  have hoff := Δ.marked_finite_and_off
  have hc := fun (q : D.Surface) (hq : q ∈ Δ.marked) a => D.notMem_circle (hoff.2 q hq) a
  choose f hf using fun z : Δ.marked =>
    existsUnique_isTriangleMultiplicity (hc z z.2 i) (hc z z.2 j) (hc z z.2 l) k
  have := hoff.1.to_subtype
  obtain ⟨M, hM⟩ := (Set.finite_range fun z => (f z).toNat).bddAbove
  let S : ∀ p q m, D.TriClass (i := i) (j := j) (l := l) p q m → Prop :=
    fun _ _ _ ψ => ∀ q ∈ Δ.marked, ∀ n, IsTriangleMultiplicity q ψ n → n ≤ (M : ℤ)
  -- a part of `k` with a non-negative complement is under the bound
  have hpart : ∀ q (hq : q ∈ Δ.marked) (n r : ℤ), 0 ≤ r →
      (IsTriangleMultiplicity q k (r + n) ∨ IsTriangleMultiplicity q k (n + r)) → n ≤ (M : ℤ) :=
    fun q hq n r hr h => by
      have hle : f ⟨q, hq⟩ ≤ (M : ℤ) :=
        (Int.self_le_toNat _).trans (by exact_mod_cast hM ⟨⟨q, hq⟩, rfl⟩)
      rcases h with h | h <;> have := (hf ⟨q, hq⟩).2 _ h <;> omega
  have := hJij.finite
  have := hJjl.finite
  have := hJil.finite
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := fun p q m => Δ.finite_trianglePoints_of_index_zero hij hjl hil hp hp' hJij hJjl hJil
    hfred hindex hK M p q m
  -- forgetting the bound covers the configurations over `k`
  let forget : ∀ p q m, D.TrianglePoints S 0 (D.ModuliPoints K) p q m →
      D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K) p q m :=
    fun _ _ _ t => ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, trivial⟩, t.2⟩
  let G : D.TriangleBreakings (J i j) (J j l) (J i l) S 0 (D.ModuliPoints K) x y v →
      D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x y v :=
    Sum.map (Sum.map (fun t => ⟨t.1, t.2.1, forget _ _ _ t.2.2⟩)
      fun t => ⟨t.1, t.2.1, forget _ _ _ t.2.2⟩) fun t => ⟨t.1, forget _ _ _ t.2.1, t.2.2⟩
  suffices {t | D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) t = k} ⊆ range G from ((Set.finite_range G).subset this).to_subtype
  rintro ((⟨x', O, ⟨⟨c, h₁, h₂, _⟩, a⟩⟩ | ⟨y', O, ⟨⟨c, h₁, h₂, _⟩, a⟩⟩) |
    ⟨v', ⟨⟨c, h₁, h₂, _⟩, a⟩, O⟩) ht
  · refine ⟨.inl (.inl ⟨x', O, ⟨⟨c, h₁, h₂, fun q hq n hn => ?_⟩, a⟩⟩), rfl⟩
    obtain ⟨r, hr⟩ := CLS.exists_hasClassMultiplicity (hc q hq i) (hc q hq j) O.1.1
    exact hpart q hq n r (Δ.disc_nonneg_marked hij hJij.path O hq hr) (.inl (ht ▸
      isTriangleMultiplicity_spliceFirst (hc q hq i) (hc q hq j) (hc q hq l) hr hn))
  · refine ⟨.inl (.inr ⟨y', O, ⟨⟨c, h₁, h₂, fun q hq n hn => ?_⟩, a⟩⟩), rfl⟩
    obtain ⟨r, hr⟩ := CLS.exists_hasClassMultiplicity (hc q hq j) (hc q hq l) O.1.1
    exact hpart q hq n r (Δ.disc_nonneg_marked hjl hJjl.path O hq hr) (.inl (ht ▸
      isTriangleMultiplicity_spliceSecond (hc q hq i) (hc q hq j) (hc q hq l) hr hn))
  · refine ⟨.inr ⟨v', ⟨⟨c, h₁, h₂, fun q hq n hn => ?_⟩, a⟩, O⟩, rfl⟩
    obtain ⟨r, hr⟩ := CLS.exists_hasClassMultiplicity (hc q hq i) (hc q hq l) O.1.1
    exact hpart q hq n r (Δ.disc_nonneg_marked hil hJil.path O hq hr) (.inr (ht ▸
      isTriangleMultiplicity_spliceThird (hc q hq i) (hc q hq j) (hc q hq l) hn hr))

/-- **Even breakings.**  When the configurations of the classes of index one can all be glued,
read in a metric pulled back by an embedding, they are evenly many. -/
theorem hasEvenBreakings_of_gluable
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hglue : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
      ∀ t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
        x y v, D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
          t = k →
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (D.breakingVertex t) (D.breakingPoint (fun _ _ _ _ a => a.1) t) (D.breakingDisc t)) :
    HasEvenBreakings J i j l K := by
  refine ⟨fun x y v ψ hw hμ => Δ.finite_triangleModuli_of_index_zero hij hjl hil hp hp' hJij hJjl
    hJil hfred hindex hK hw hμ, fun x y v k hfree hk => ?_⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have := Δ.finite_configurations hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK k
  set A := triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k
  set ev : ∀ p q m c, D.ModuliPoints K p q m c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun _ _ _ _ a => a.1
  have hev : ∀ p q m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) p.1 q.1 m.1 (ev p q m c a),
      Quot.mk _ ⟨ev p q m c a, h⟩ = c := fun p q m c a => ⟨a.2.fst, a.2.snd.1⟩
  have hspec := fun t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) x y v => D.breakingDisc_spec ev hev hij hjl hil t
  refine natCast_card_eq_zero_of_configurations (A := A) (ev := Subtype.val)
    (fun a => ?_) continuous_subtype_val
    (k := fun t => D.breakingVertex t.1) (U := fun t => D.breakingPoint ev t.1)
    (D := fun t => D.breakingDisc t.1) (fun t => ?_) (fun t a => ?_) (fun t => (hspec t.1).2.2.1)
    (fun t a => ?_) (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_)
    (fun t => hglue x y v k hfree hk t.1 t.2) fun w => ?_
  · -- charts
    obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
      hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (hfred T hT) (hindex T hT) hreg (by exact_mod_cast hk) a
    let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)
    exact ⟨c.trans φ.toOpenPartialHomeomorph, by simpa using hc⟩
  · -- the triangle is not constant in the coordinates of its vertex
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (D.breakingPoint ev t.1)
      (D.breakingVertex t.1)).atTop _ (dist_pos.2 (hspec t.1).2.1)
    refine ⟨0, R, fun h => ?_⟩
    have h' := hR 0 R le_rfl
    rw [h] at h'
    exact lt_irrefl _ h'
  · rw [(hspec t.1).1, (a.2.fst).apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    exact Subtype.ext (D.eq_of_breaking_data ev hev (par := fun _ _ _ _ _ => 0)
      (fun _ _ _ _ a a' h _ => Subtype.ext h) hk' hU'
      (by rcases t.1 with ((_ | _) | _) <;> rcases t'.1 with ((_ | _) | _) <;> rfl)
      (GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ))
  -- a sequence without limit breaks once
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hJij.path hJjl.path hJil.path hfam
  have hoff := Δ.marked_finite_and_off
  choose f₀ hf₀ using fun z : Δ.marked => existsUnique_isTriangleMultiplicity
    (D.notMem_circle (hoff.2 z z.2) i) (D.notMem_circle (hoff.2 z z.2) j)
    (D.notMem_circle (hoff.2 z z.2) l) k
  have := hoff.1.to_subtype
  obtain ⟨M, hM⟩ := (Set.finite_range fun z => (f₀ z).toNat).bddAbove
  have hA : ∀ m, energy G (ball 0 1) (diskExtension (w m).1) ≤ ↑(C * (M : ℝ≥0)) := fun m => by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    refine hC x y v k (w m).1 (w m).2
      (Δ.triangle_energy_ne_top G hij hjl hil hJij.path hJjl.path hJil.path hfam (w m).2) M
      fun z hz n hn => ?_
    rw [(hf₀ ⟨z, hz⟩).2 n hn]
    exact (Int.self_le_toNat _).trans (by exact_mod_cast hM ⟨⟨z, hz⟩, rfl⟩)
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil (fun _ => hfam)
    hfam tendsto_const_nhds G (fun _ => hJij.path) (fun _ => hJjl.path) (fun _ => hJil.path)
    hJij.path hJjl.path hJil.path (u := fun m => (w m).1) (fun m => (w m).2) (fun _ => hfree) he
    hA
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b p q m c => D.HasIndexBound c b)
    (fun p q m c h => Nat.cast_zero (R := ℤ) ▸
      Δ.hasIndexBound_of_mem_regular hij hjl hil hJij hJjl hJil hindex hK h)
    (fun b p p' q m d c hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceFirst hij hjl hil hJij.path hJij.positive hd hc)
    (fun b p q q' m d c hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceSecond hij hjl hil hJjl.path hJjl.positive hd hc)
    (fun b p q m m' d c hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceThird hij hjl hil hJil.path hJil.positive hd hc)
    (fun b hb => by
      obtain ⟨ν, hν, hle⟩ := hb.2 hfree
      obtain rfl : ν = 1 := (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) k).unique hν hk
      exact_mod_cast hle)
  obtain ⟨hb₁, hb₂, hb₃⟩ :=
    Δ.exists_breaking_data hij hjl hil hJij hJjl hJil hindex hK hfree hk
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₁ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J i j) x q := ⟨⟨d, hd⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inl ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (Duality.halfTurn w') (Duality.halfTurn (D.discRep O)) from
        Duality.isTranslate_halfTurn (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
          show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ev, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨hd, hc, hc0⟩ := hb₂ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J j l) y q := ⟨⟨d, hd⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inr ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (Duality.halfTurn w') (Duality.halfTurn (D.discRep O)) from
        Duality.isTranslate_halfTurn (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
          show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ev, ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · obtain ⟨hd, hc, hc0⟩ := hb₃ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J i l) q v := ⟨⟨d, hd⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩, O⟩, hsp⟩, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
        show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _)
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ev, ← hτ, GLUB.translate_stripPointIn]
    exact hm

end FloerAnalysis.MultiAnalyticData
