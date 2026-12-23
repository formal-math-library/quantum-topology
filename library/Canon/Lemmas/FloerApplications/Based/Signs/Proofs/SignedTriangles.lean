/-
Lemmas only: the hat triangle map of a regular family, from signed ends.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.SignedEnds
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm

/-!
# Hat triangle maps of regular families

Over good paths regular families are generic, and on an admissible based multi-diagram their
counted triangles are finitely many.  So when their ends have signs that cancel and their rigid
triangles have signs, the hat triangle map through a cycle is a chain map with a unit where
exactly one rigid triangle is (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.HasHatSignedEnds`: the input on signs.
* `FarFloer.Based.holdsForGenericTriangleFamily_isRegularFamily`: regular families are generic.
* `FarFloer.Based.hatTriangleMap_of_regular`: the map.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

/-- Over good paths, for every system of orientations of triangles at a regular family of a based
multi-diagram the signs of the broken configurations add up to zero and the triangles of index
zero have signs. -/
def HasHatSignedEnds : Prop :=
  ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)] (n : ℕ) (D : MultiDiagram n) (Δ : MultiAnalyticData D) (i j l : Fin n)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (J : Fin n → Fin n → D.PathOn),
    Δ.IsGoodPath 4 i j hij (J i j) → Δ.IsGoodPath 4 j l hjl (J j l) →
    Δ.IsGoodPath 4 i l hil (J i l) → ∀ K, Δ.IsRegularFamily 4 J i j l K →
    ∀ (oab : Systems (Δ.pairData i j hij)) (obc : Systems (Δ.pairData j l hjl))
      (oac : Systems (Δ.pairData i l hil))
      (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      (G : Set (D.Generator i j))
      (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G), K ∈ 𝒦 →
      HasSignedBreakings o K ∧
        ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
          (ψ : D.TriClass x y v), IsWFreeTriangle D.w ψ →
          IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
          ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) [Fact ((1 : ℝ≥0∞) ≤ 4)] {J : Fin n → Fin n → D.PathOn}

/-- **Regular families are generic.** -/
theorem holdsForGenericTriangleFamily_isRegularFamily
    (hab : (Δ.pairData i j hij).IsPath (J i j)) (hbc : (Δ.pairData j l hjl).IsPath (J j l))
    (hac : (Δ.pairData i l hil).IsPath (J i l)) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l)
      (Δ.IsRegularFamily 4 J i j l) := fun T hT => by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hex, G, hGδ, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
    hab hbc hac hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) T hT
  exact ⟨hex, G, hGδ, hd, fun L hL => ⟨hG L hL, T, hT, L.2⟩⟩

/-- **The hat triangle map of a regular family.**  It commutes with the signed hat differentials
and is a unit where exactly one rigid triangle is. -/
theorem hatTriangleMap_of_regular (hends : HasHatSignedEnds) (hadm : D.IsAdmissible)
    (hJab : Δ.IsGoodPath 4 i j hij (J i j)) (hJbc : Δ.IsGoodPath 4 j l hjl (J j l))
    (hJac : Δ.IsGoodPath 4 i l hil (J i l))
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Δ.IsRegularFamily 4 J i j l K) {oab : Systems (Δ.pairData i j hij)}
    {obc : Systems (Δ.pairData j l hjl)} {oac : Systems (Δ.pairData i l hil)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)}
    (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hKmem : K ∈ 𝒦)
    {θ : D.Generator j l} (hθ : hatSigned obc (J j l) (single ⟨θ, mem_univ θ⟩ 1) = 0) :
    hatTriangleMap o K θ ∘ₗ hatSigned oab (J i j) =
        hatSigned oac (J i l) ∘ₗ hatTriangleMap o K θ ∧
      ∀ (x : ↥(univ : Set (D.Generator i j))) (v : ↥(univ : Set (D.Generator i l))),
        (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
          x.1.1 θ.1 v.1.1).ncard = 1 →
        IsUnit (hatTriangleMap o K θ (single x 1) v) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hbreak, hsign⟩ := hends n D Δ i j l hij hjl hil J hJab hJbc hJac K hK oab obc oac 𝒦 G o
    hKmem
  obtain ⟨-, T, -, hfam⟩ := id hK
  have := hJab.finite
  have := hJbc.finite
  have := hJac.finite
  have hfin := fun x y v ψ hw hμ => Δ.finite_triangleModuli_of_index_zero hij hjl hil hp hp'
    hJab hJbc hJac
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJab.path hJbc.path hJac.path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJab.path hJbc.path hJac.path hp hp' T)
    hK (x := x) (y := y) (v := v) (c := ψ) hw hμ
  have : ∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v) := fun x y v => by
    have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
      (E := Fin D.d → ℂ)
    obtain ⟨b, hb⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
    exact Δ.finite_trianglePoints x y v ⟨b, fun ψ hψ _ h0 => hb ψ hψ h0⟩
      (fun ψ hψ => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hψ)
      (fun b => (Δ.finite_triangleClasses g hij hjl hil hJab.path hJbc.path hJac.path hfam x y v
        b).subset fun ψ hψ => ⟨hψ.1, hψ.2.2.2.1, hψ.2.2.2.2⟩)
      fun ψ hw hμ _ => hfin x y v ψ hw hμ
  refine ⟨hatTriangleMap_comp_hatSigned hbreak hθ, fun x v hone => ?_⟩
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  exact isUnit_hatTriangleMap_single_apply hone fun ψ hψ u hu =>
    hsign x.1 θ v.1 ψ hψ.1 ((hψ.2 0).2 rfl) u hu

end FarFloer.Based

end
