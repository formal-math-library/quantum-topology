/-
Limits and breakings of triangles in a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm
import Canon.Lemmas.FloerApplications.Signs.Triangle.NearVertices

/-!
# Breakings of triangles

Over a class of index one of a regular family of a based multi-diagram, a sequence of triangles has
a subsequence that converges or breaks into a disc of index one and a triangle of index zero.

## Main results

* `FarFloer.Based.exists_subseq_tendsto_or_breaking`: the ends of a class of index one.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

/-- The orbit of a counted disc holds the disc that represents it. -/
theorem isTranslate_discRep {a b : Fin n} {P : D.PathOn} {x y : D.Generator a b}
    {O : D.DiscPoints P x y} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : (O.2 : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) =
      {v | IsTranslate w v}) : IsTranslate w (D.discRep O) := by
  have hmem : D.discRep O ∈ (O.2 : Set _) := (D.discRep_spec O).2 ▸ IsTranslate.refl _
  rwa [h] at hmem

include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **The ends of a class of index one.**  A sequence of triangles of a `w`-free class of index one
has a convergent subsequence or one that comes near a configuration of the class. -/
theorem exists_subseq_tendsto_or_breaking {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hfree : IsWFreeTriangle D.w k)
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1)
    (w : ℕ → triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∃ P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 P)) ∨
      ∃ t : {t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
          (D.ModuliPoints K) x y v //
        D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = k},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ m in atTop,
        IsNearVertex
          (fun s r => D.breakingPoint (fun _ _ _ _ a => a.1) t.1
            (vertexReading (D.breakingVertex t.1) s r))
          (fun s r => D.breakingDisc t.1 (GLUB.stripPointIn s r)) ε
          fun s r => (w (φ m)).1 (vertexReading (D.breakingVertex t.1) s r) := by
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  -- the multiplicities of the class bound the energies
  obtain ⟨c₀, hc₀⟩ := Δ.exists_energy_le_triangle g hJij.path hJjl.path hJil.path hfam
  have hoff := fun (q : D.Surface) (hq : q ∈ Δ.marked) a =>
    D.notMem_circle (Δ.marked_finite_and_off.2 q hq) a
  choose μ hμ using fun q : Δ.marked => existsUnique_isTriangleMultiplicity (hoff q q.2 i)
    (hoff q q.2 j) (hoff q q.2 l) k
  have := Δ.marked_finite_and_off.1.to_subtype
  obtain ⟨M, hM⟩ := (finite_range fun q => (μ q).toNat).bddAbove
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil (fun _ => hfam)
    hfam tendsto_const_nhds g (fun _ => hJij.path) (fun _ => hJjl.path) (fun _ => hJil.path)
    hJij.path hJjl.path hJil.path (u := fun m => (w m).1) (fun m => (w m).2) (fun _ => hfree) he
    (A := c₀ * (M : ℝ≥0)) fun m => by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      refine hc₀ x y v k (w m).1 (w m).2 (Δ.triangle_energy_ne_top g hij hjl hil hJij.path
        hJjl.path hJil.path hfam (w m).2) M fun q hq r hr => ?_
      rw [(hμ ⟨q, hq⟩).2 r hr]
      exact (Int.self_le_toNat _).trans (by exact_mod_cast hM ⟨⟨q, hq⟩, rfl⟩)
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b _ _ _ c => D.HasIndexBound c b)
    (fun _ _ _ _ h => Nat.cast_zero (R := ℤ) ▸
      Δ.hasIndexBound_of_mem_regular hij hjl hil hJij hJjl hJil hindex hK h)
    (fun b _ _ _ _ _ _ hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceFirst hij hjl hil hJij.path hJij.positive hd hc)
    (fun b _ _ _ _ _ _ hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceSecond hij hjl hil hJjl.path hJjl.positive hd hc)
    (fun b _ _ _ _ _ _ hd hc => Nat.cast_succ (R := ℤ) b ▸
      Δ.hasIndexBound_spliceThird hij hjl hil hJil.path hJil.positive hd hc)
    (fun b hb => by
      obtain ⟨ν, hν, hle⟩ := hb.2 hfree
      rw [(Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) k).unique hν hk] at hle
      exact_mod_cast hle)
  obtain ⟨hb₁, hb₂, hb₃⟩ :=
    Δ.exists_breaking_data hij hjl hil hJij hJjl hJil hindex hK hfree hk
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₁ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J i j) x q := ⟨⟨d, hd⟩, ⟨{v | IsTranslate w' v}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inl ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      Signs.eventually_isNearVertex_of_isTranslate
        (Duality.isTranslate_halfTurn (isTranslate_discRep (O := O) rfl)) hnear hε⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₂ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J j l) y q := ⟨⟨d, hd⟩, ⟨{v | IsTranslate w' v}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inr ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      Signs.eventually_isNearVertex_of_isTranslate
        (Duality.isTranslate_halfTurn (isTranslate_discRep (O := O) rfl)) hnear hε⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₃ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : D.DiscPoints (J i l) q v := ⟨⟨d, hd⟩, ⟨{u | IsTranslate w' u}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩, O⟩, hsp⟩, φ, hφ, fun ε hε =>
      Signs.eventually_isNearVertex_of_isTranslate (isTranslate_discRep (O := O) rfl) hnear hε⟩

end FarFloer.Based

end
