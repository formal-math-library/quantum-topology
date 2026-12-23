/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.BrokenConfigurations
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings

/-!
# Even breakings of a regular family, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Based.MultiAnalyticData

open FloerAnalysis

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
        D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = k}
          := by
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
      D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x y v
        :=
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

end FarFloer.Based.MultiAnalyticData
