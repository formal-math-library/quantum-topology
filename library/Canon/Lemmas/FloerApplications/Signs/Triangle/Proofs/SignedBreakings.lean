/-
Lemmas only: configurations glued with their signs give the signed breakings.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedEnds
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso
import Canon.Lemmas.FloerApplications.Signs.Triangle.NearVertices
import Canon.Lemmas.FloerApplications.Signs.Triangle.OrientedNecks
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Signed breakings from gluing with signs

Over a class of index one of a regular family the space of triangles is a curve whose ends are the
configurations of a disc of index one and a triangle of index zero.  If coordinates orient the
curve and each configuration is glued with a centred neck along which its sign times a coordinate
grows, the signs of the configurations over the class add up to zero (Ozsváth and Szabó, proof of
Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.IsGluedWithSign`: the gluing of one configuration, with its sign.
* `FarFloer.Signs.exists_subseq_tendsto_or_breaking`: the ends of a class of index one.
* `FarFloer.Signs.breakingSign_eq_one_or`: the configurations have signs.
* `FarFloer.Signs.hasSignedBreakings_of_oriented`: the signed breakings.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Signs

section Neck

variable {X A : Type*} [MetricSpace X] [TopologicalSpace A]

/-- The configuration of the triangle `U` and the disc `D` at the vertex `k` is glued with the
sign `σ`: it has a centre with one spliced map at every late time, and near it `σ` times one of
the coordinates `C` grows with that time. -/
def IsGluedWithSign (ev : A → C(closedBall (0 : ℂ) 1, X)) (k : Fin 3)
    (U D : C(closedBall (0 : ℂ) 1, X)) (C : Set (Set A × (A → ℝ))) (σ : ℤ) : Prop :=
  ∃ Φ : A → ℝ → ℝ,
    GLUB.IsCentre (fun a s t => ev a (vertexReading k s t)) (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) (fun _ b => b) Φ ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a (vertexReading k s t)) ∧ Φ a T = 0) ∧
    (∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a (vertexReading k s t)) → Φ a T = 0 →
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a' (vertexReading k s t)) → Φ a' T = 0 → a = a') ∧
    ∃ ε > 0, ∀ u,
      IsNearVertex (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t)) ε
        (fun s t => ev u (vertexReading k s t)) →
      ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V, ∀ T T', T < T' →
        GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T
          (fun s t => ev a (vertexReading k s t)) → Φ a T = 0 →
        GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
          (fun s t => D (GLUB.stripPointIn s t)) ε 0 T'
          (fun s t => ev b (vertexReading k s t)) → Φ b T' = 0 →
        (σ : ℝ) * c.2 a < σ * c.2 b

end Neck

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

/-- The orbit of a counted disc holds the disc that represents it. -/
theorem isTranslate_discRep {a b : Fin n} {P : N.PathOn} {x y : N.Generator a b}
    {O : N.DiscPoints P x y} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
    (h : (O.2 : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)) =
      {v | IsTranslate w v}) : IsTranslate w (N.discRep O) := by
  have hmem : N.discRep O ∈ (O.2 : Set _) := (N.discRep_spec O).2 ▸ IsTranslate.refl _
  rwa [h] at hmem

include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **The ends of a class of index one.**  A sequence of triangles of a `w`-free class of index one
has a convergent subsequence or one that comes near a configuration of the class. -/
theorem exists_subseq_tendsto_or_breaking {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {k : N.TriClass x y v}
    (hfree : IsWFreeTriangle N.w k)
    (hk : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1)
    (w : ℕ → triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∃ P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 P)) ∨
      ∃ t : {t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
          (N.ModuliPoints K) x y v //
        N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (N.ModuliPoints K) t = k},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ m in atTop,
        IsNearVertex
          (fun s r => N.breakingPoint (fun _ _ _ _ a => a.1) t.1
            (vertexReading (N.breakingVertex t.1) s r))
          (fun s r => N.breakingDisc t.1 (GLUB.stripPointIn s r)) ε
          fun s r => (w (φ m)).1 (vertexReading (N.breakingVertex t.1) s r) := by
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace N.Surface N.d)
    (E := Fin N.d → ℂ)
  -- the multiplicities of the class bound the energies
  obtain ⟨c₀, hc₀⟩ := Δ.exists_energy_le_triangle g hJij.path hJjl.path hJil.path hfam
  have hoff := fun (q : N.Surface) (hq : q ∈ Δ.marked) a =>
    N.notMem_circle (Δ.marked_finite_and_off.2 q hq) a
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
  obtain ⟨φ, hφ, halt⟩ := N.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b _ _ _ c => N.HasIndexBound c b)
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
      rw [(Polygon.existsUnique_isTriangleIndex (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
        (N.isCurveFamily_curve l) (N.transverse i j hij) (N.transverse j l hjl)
        (N.transverse i l hil) k).unique hν hk] at hle
      exact_mod_cast hle)
  obtain ⟨hb₁, hb₂, hb₃⟩ :=
    Δ.exists_breaking_data hij hjl hil hJij hJjl hJil hindex hK hfree hk
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₁ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : N.DiscPoints (J i j) x q := ⟨⟨d, hd⟩, ⟨{v | IsTranslate w' v}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inl ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate
        (Duality.isTranslate_halfTurn (isTranslate_discRep (O := O) rfl)) hnear hε⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₂ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : N.DiscPoints (J j l) y q := ⟨⟨d, hd⟩, ⟨{v | IsTranslate w' v}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inr ⟨q, O, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate
        (Duality.isTranslate_halfTurn (isTranslate_discRep (O := O) rfl)) hnear hε⟩
  · obtain ⟨hd, hc, hc0⟩ := hb₃ q d c ⟨w', hw', hne⟩ ⟨U, hU⟩ hsp
    let O : N.DiscPoints (J i l) q v := ⟨⟨d, hd⟩, ⟨{u | IsTranslate w' u}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hc, hc0, trivial⟩, ⟨U, hU⟩⟩, O⟩, hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate (isTranslate_discRep (O := O) rfl) hnear hε⟩

variable
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)}
  (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)

omit hij hjl hil hJij hJjl hJil hK in
/-- A counted disc of a good path has a sign. -/
private theorem diskSign_discPoint {a b : Fin n} (hab : a ≠ b) {P : N.PathOn}
    (hP : Δ.IsGoodPath p a b hab P)
    (os : CoherentOrientation {Q | (Δ.pairData a b hab).IsPath Q}
      (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b)))
    {x y : N.Generator a b} (O : N.DiscPoints P x y) :
    os.diskSign P O.1.1 O.2.1 = 1 ∨ os.diskSign P O.1.1 O.2.1 = -1 :=
  diskSign_eq_one_or_of_isRegularDisc (Δ.pairData a b hab) hp hp' (fun _ h => h) os hP.path
    O.1.2.2 (fun u hu => hP.regular hP.path x y u
      (TR.mem_moduliSpace_iff_isDisc (A := Δ.pairData a b hab) (J := ⟨P, hP.path⟩)
        |>.1 hu).1
      (GLUA.exists_ne_of_isMaslovIndex (N.isCurveFamily_curve a) (N.isCurveFamily_curve b)
        (N.transverse a b hab) x.2 O.1.2.2 one_ne_zero hu.2.1 hu.2.2.1)) O.2.2

omit hK in
/-- **The configurations have signs** when the triangles of index zero have them. -/
theorem breakingSign_eq_one_or
    (htri : ∀ (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l)
      (ψ : N.TriClass x y v), IsWFreeTriangle N.w ψ →
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
    (t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
      x y v) : breakingSign o K t = 1 ∨ breakingSign o K t = -1 := by
  have hunit : ∀ {m : ℤ}, m = 1 ∨ m = -1 ↔ IsUnit m := Int.isUnit_iff.symm
  have hA : ∀ {x y v} (A : N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v), IsUnit (o.triangleSign K A.1.1 A.2.1) := by
    intro x y v A
    exact hunit.1 (triangleSign_eq_one_or o (htri x y v A.1.1 A.1.2.1 A.1.2.2.1 A.2.1 A.2.2))
  refine hunit.2 ?_
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩) <;>
    simp only [breakingSign, configurationSign]
  · exact (hunit.1 (diskSign_discPoint Δ hp hp' hij hJij oab O)).mul (hA A)
  · exact (isUnit_one.neg.pow _).mul
      ((hunit.1 (diskSign_discPoint Δ hp hp' hjl hJjl obc O)).mul (hA A))
  · exact ((hA A).mul (hunit.1 (diskSign_discPoint Δ hp hp' hil hJil oac O))).neg

/-- **Signed breakings.**  If the classes of index one have coordinates that orient their triangles
and their configurations are glued with their signs, read in a metric pulled back by an embedding,
and the triangles of index zero have signs, then the signs of the ends add up to zero. -/
theorem hasSignedBreakings_of_oriented {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    (htri : ∀ (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l)
      (ψ : N.TriClass x y v), IsWFreeTriangle N.w ψ →
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε)
    (hglue : ∀ x y v (k : N.TriClass (i := i) (j := j) (l := l) x y v), IsWFreeTriangle N.w k →
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1 →
      letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      ∃ C : Set (Set ↥(triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) ×
          (↥(triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) → ℝ)), GLUB.IsOrientingFamily C ∧
        ∀ t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
            (N.ModuliPoints K) x y v,
          N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (N.ModuliPoints K) t
            = k →
          IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k →
              C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d))
            (N.breakingVertex t) (N.breakingPoint (fun _ _ _ _ a => a.1) t) (N.breakingDisc t) C
            (breakingSign o K t)) :
    HasSignedBreakings o K := by
  intro x y v k hfree hk
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have := Δ.finite_configurations hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK k
  obtain ⟨C, hC, hfam'⟩ := hglue x y v k hfree hk
  choose Φ hΦ hex huniq hdir using fun t : {t // N.breakingClass (J i j) (J j l) (J i l)
    (fun _ _ _ _ => True) 0 (N.ModuliPoints K) t = k} => hfam' t.1 t.2
  let ev : ∀ (q : N.Generator i j) (r : N.Generator j l) (m : N.Generator i l) c,
      N.ModuliPoints K q r m c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d) := fun _ _ _ _ a => a.1
  have hev : ∀ q r m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) q.1 r.1 m.1 (ev q r m c a),
      Quot.mk _ ⟨ev q r m c a, h⟩ = c := fun _ _ _ _ a => ⟨a.2.fst, a.2.snd.1⟩
  have hspec := fun t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
    (N.ModuliPoints K) x y v => N.breakingDisc_spec ev hev hij hjl hil t
  refine sum_sign_eq_zero_of_configurations
    (A := triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) (ev := Subtype.val) (fun a => ?_)
    continuous_subtype_val
    (k := fun t => N.breakingVertex t.1) (U := fun t => N.breakingPoint ev t.1)
    (D := fun t => N.breakingDisc t.1) (fun t => ?_) (fun t a => ?_) (fun t => (hspec t.1).2.2.1)
    (fun t a => ?_) (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_) hΦ hex huniq
    (exists_subseq_tendsto_or_breaking Δ hij hjl hil hp hp' hJij hJjl hJil hK he hfree hk) hC
    (fun t => breakingSign_eq_one_or Δ hij hjl hil hp hp' hJij hJjl hJil o htri t.1) hdir
  · -- the space is a curve
    obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
      hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (hfred T hT) (hindex T hT) hreg (by exact_mod_cast hk) a
    exact ⟨c.trans ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hc⟩
  · -- the triangle is not constant in the coordinates of its vertex
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (N.breakingPoint ev t.1)
      (N.breakingVertex t.1)).atTop _ (dist_pos.2 (hspec t.1).2.1)
    exact ⟨0, R, fun h => lt_irrefl _ (h ▸ hR 0 R le_rfl)⟩
  · rw [(hspec t.1).1, a.2.fst.apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, a.2.fst.apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    exact Subtype.ext (N.eq_of_breaking_data ev hev (par := fun _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ h _ => Subtype.ext h) hk' hU'
      (by rcases t.1 with ((_ | _) | _) <;> rcases t'.1 with ((_ | _) | _) <;> rfl)
      (GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ))

end FarFloer.Signs

end
