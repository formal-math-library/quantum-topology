/-
Lemmas only: the blocked triangle map of a regular family, from signed ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedEnds
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Blocked triangle maps of regular families

Over good paths regular families are generic, and on an admissible multi-diagram their counted
triangles are finitely many.  So when their ends have signs that cancel and their rigid triangles
have signs, the blocked triangle map through a cycle is a chain map with a unit where exactly one
blocked triangle is (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.HasSignedEnds`: the input on signs.
* `FarFloer.Signs.holdsForGenericTriangleFamily_isRegularFamily`: regular families are generic.
* `FarFloer.Signs.blockedTriangleMap_of_regular`: the map.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy FarFloer.ContactIndependence
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- Over good paths, for every system of orientations of triangles at a regular family the signs
of the broken configurations add up to zero and the triangles of index zero have signs. -/
def HasSignedEnds : Prop :=
  ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)] (n : ℕ) (N : MultiDiagram n) (Δ : MultiAnalyticData N) (i j l : Fin n)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (J : Fin n → Fin n → N.PathOn),
    Δ.IsGoodPath 4 i j hij (J i j) → Δ.IsGoodPath 4 j l hjl (J j l) →
    Δ.IsGoodPath 4 i l hil (J i l) → ∀ K, Δ.IsRegularFamily 4 J i j l K →
    ∀ (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)))
      (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)))
      (G : Set (N.Generator i j))
      (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G), K ∈ 𝒦 →
      HasSignedBreakings o K ∧
        ∀ (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l)
          (ψ : N.TriClass x y v), IsWFreeTriangle N.w ψ →
          IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 →
          ∀ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) [Fact ((1 : ℝ≥0∞) ≤ 4)] {J : Fin n → Fin n → N.PathOn}

/-- **Regular families are generic.** -/
theorem holdsForGenericTriangleFamily_isRegularFamily
    (hab : (Δ.pairData i j hij).IsPath (J i j)) (hbc : (Δ.pairData j l hjl).IsPath (J j l))
    (hac : (Δ.pairData i l hil).IsPath (J i l)) :
    HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l)
      (Δ.IsRegularFamily 4 J i j l) := fun T hT => by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hex, G, hGδ, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
    hab hbc hac hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) T hT
  exact ⟨hex, G, hGδ, hd, fun L hL => ⟨hG L hL, T, hT, L.2⟩⟩

/-- **The blocked triangle map of a regular family.** -/
theorem blockedTriangleMap_of_regular (hends : HasSignedEnds) (hadm : N.IsAdmissible)
    {z : Finset N.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet (N.curve i) ∧ p ∉ circleSet (N.curve j) ∧
      p ∉ circleSet (N.curve l))
    (hJab : Δ.IsGoodPath 4 i j hij (J i j)) (hJbc : Δ.IsGoodPath 4 j l hjl (J j l))
    (hJac : Δ.IsGoodPath 4 i l hil (J i l))
    {K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hK : Δ.IsRegularFamily 4 J i j l K)
    {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
    {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
    {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {G : Set (N.Generator i j)}
    (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hKmem : K ∈ 𝒦)
    {θ : N.Generator j l}
    (hθ : blockedDifferential (D := N.pair j l hjl) z obc (J j l) (single θ 1) = 0) :
    (blockedTriangleMap (D := N.pair i l hil) (a := N.curve i) (b := N.curve j) (c := N.curve l)
          z o K θ : (N.Generator i j →₀ ℤ) →ₗ[ℤ] (N.Generator i l →₀ ℤ)) ∘ₗ
          blockedDifferential (D := N.pair i j hij) z oab (J i j) =
        blockedDifferential (D := N.pair i l hil) z oac (J i l) ∘ₗ
          blockedTriangleMap (D := N.pair i l hil) (a := N.curve i) (b := N.curve j)
            (c := N.curve l) z o K θ ∧
      ∀ x v, {u | ∃ ψ : N.TriClass x θ v,
          IsBlockedTriangle (N.pair i l hil) z (N.curve i) (N.curve j) (N.curve l) ψ ∧
            u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ}.ncard = 1 →
        IsUnit (blockedTriangleMap (D := N.pair i l hil) (a := N.curve i) (b := N.curve j)
          (c := N.curve l) z o K θ (single x 1) v) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hbreak, hsign⟩ := hends n N Δ i j l hij hjl hil J hJab hJbc hJac K hK oab obc oac 𝒦 G o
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
  have : ∀ x y v, Finite (N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v) := fun x y v => by
    have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace N.Surface N.d)
      (E := Fin N.d → ℂ)
    obtain ⟨b, hb⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
    exact Δ.finite_trianglePoints x y v ⟨b, fun ψ hψ _ h0 => hb ψ hψ h0⟩
      (fun ψ hψ => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hψ)
      (fun b => (Δ.finite_triangleClasses g hij hjl hil hJab.path hJbc.path hJac.path hfam x y v
        b).subset fun ψ hψ => ⟨hψ.1, hψ.2.2.2.1, hψ.2.2.2.2⟩)
      fun ψ hw hμ _ => hfin x y v ψ hw hμ
  refine ⟨blockedTriangleMap_comp_blockedDifferential Δ hij hjl hil hz hJab.path hJbc.path
    hJac.path hfam hbreak hθ, fun x v hone => ?_⟩
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  exact isUnit_blockedTriangleMap_single_apply hone fun ψ hψ u hu =>
    hsign x θ v ψ hψ.2.1 ((hψ.1 0).2 rfl) u hu

end FarFloer.Signs

end
