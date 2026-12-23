/-
Lemmas only: configurations glued with their signs give the signed breakings of based triples.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.SignedTriangles
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.Breakings
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings

/-!
# Signed breakings of based multi-diagrams

The results of `Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings` that concern the
diagram, for a based multi-diagram: coordinates that orient the triangles of each class of index
one, and configurations glued with their signs, give the signed ends of the hat triangle maps
(Ozsváth and Szabó, proof of Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.hasSignedBreakings_of_oriented`: the signed breakings.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hK

variable
  {oab : Systems (Δ.pairData i j hij)}
  {obc : Systems (Δ.pairData j l hjl)}
  {oac : Systems (Δ.pairData i l hil)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)

omit hij hjl hil hJij hJjl hJil hK in
/-- A counted disc of a good path has a sign. -/
private theorem diskSign_discPoint {a b : Fin n} (hab : a ≠ b) {P : D.PathOn}
    (hP : Δ.IsGoodPath p a b hab P)
    (os : Systems (Δ.pairData a b hab))
    {x y : D.Generator a b} (O : D.DiscPoints P x y) :
    os.diskSign P O.1.1 O.2.1 = 1 ∨ os.diskSign P O.1.1 O.2.1 = -1 :=
  diskSign_eq_one_or_of_isRegularDisc (Δ.pairData a b hab) hp hp' (fun _ h => h) os hP.path
    O.1.2.2 (fun u hu => hP.regular hP.path x y u
      (TR.mem_moduliSpace_iff_isDisc (A := Δ.pairData a b hab) (J := ⟨P, hP.path⟩)
        |>.1 hu).1
      (GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
        (D.transverse a b hab) x.2 O.1.2.2 one_ne_zero hu.2.1 hu.2.2.1)) O.2.2

omit hK in
/-- **The configurations have signs** when the triangles of index zero have them. -/
theorem breakingSign_eq_one_or
    (htri : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v), IsWFreeTriangle D.w ψ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      x y v) : breakingSign o K t = 1 ∨ breakingSign o K t = -1 := by
  have hunit : ∀ {m : ℤ}, m = 1 ∨ m = -1 ↔ IsUnit m := Int.isUnit_iff.symm
  have hA : ∀ {x y v} (A : D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v), IsUnit (o.triangleSign K A.1.1 A.2.1) := by
    intro x y v A
    exact hunit.1 (Signs.triangleSign_eq_one_or o (htri x y v A.1.1 A.1.2.1 A.1.2.2.1 A.2.1 A.2.2))
  refine hunit.2 ?_
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩) <;>
    simp only [breakingSign, Signs.configurationSign]
  · exact (hunit.1 (diskSign_discPoint Δ hp hp' hij hJij oab O)).mul (hA A)
  · exact (isUnit_one.neg.pow _).mul
      ((hunit.1 (diskSign_discPoint Δ hp hp' hjl hJjl obc O)).mul (hA A))
  · exact ((hA A).mul (hunit.1 (diskSign_discPoint Δ hp hp' hil hJil oac O))).neg

/-- **Signed breakings.**  If the classes of index one have coordinates that orient their triangles
and their configurations are glued with their signs, read in a metric pulled back by an embedding,
and the triangles of index zero have signs, then the signs of the ends add up to zero. -/
theorem hasSignedBreakings_of_oriented {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (htri : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v), IsWFreeTriangle D.w ψ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε)
    (hglue : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
      ∃ C : Set (Set ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) ×
          (↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) → ℝ)), GLUB.IsOrientingFamily C ∧
        ∀ t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
            (D.ModuliPoints K) x y v,
          D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t
            = k →
          Signs.IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k →
              C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
            (D.breakingVertex t) (D.breakingPoint (fun _ _ _ _ a => a.1) t) (D.breakingDisc t) C
            (breakingSign o K t)) :
    HasSignedBreakings o K := by
  intro x y v k hfree hk
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have := Δ.finite_configurations hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK k
  obtain ⟨C, hC, hfam'⟩ := hglue x y v k hfree hk
  choose Φ hΦ hex huniq hdir using fun t : {t // D.breakingClass (J i j) (J j l) (J i l)
    (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = k} => hfam' t.1 t.2
  let ev : ∀ (q : D.Generator i j) (r : D.Generator j l) (m : D.Generator i l) c,
      D.ModuliPoints K q r m c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun _ _ _ _ a => a.1
  have hev : ∀ q r m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) q.1 r.1 m.1 (ev q r m c a),
      Quot.mk _ ⟨ev q r m c a, h⟩ = c := fun _ _ _ _ a => ⟨a.2.fst, a.2.snd.1⟩
  have hspec := fun t : D.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
    (D.ModuliPoints K) x y v => D.breakingDisc_spec ev hev hij hjl hil t
  refine Signs.sum_sign_eq_zero_of_configurations
    (A := triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) (ev := Subtype.val) (fun a => ?_)
    continuous_subtype_val
    (k := fun t => D.breakingVertex t.1) (U := fun t => D.breakingPoint ev t.1)
    (D := fun t => D.breakingDisc t.1) (fun t => ?_) (fun t a => ?_) (fun t => (hspec t.1).2.2.1)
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
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (D.breakingPoint ev t.1)
      (D.breakingVertex t.1)).atTop _ (dist_pos.2 (hspec t.1).2.1)
    exact ⟨0, R, fun h => lt_irrefl _ (h ▸ hR 0 R le_rfl)⟩
  · rw [(hspec t.1).1, a.2.fst.apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, a.2.fst.apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    exact Subtype.ext (D.eq_of_breaking_data ev hev (par := fun _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ h _ => Subtype.ext h) hk' hU'
      (by rcases t.1 with ((_ | _) | _) <;> rcases t'.1 with ((_ | _) | _) <;> rfl)
      (GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ))

end FarFloer.Based

end
