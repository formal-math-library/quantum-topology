/-
One rigid triangle from each generator to its translate in a band model.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandMeets
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandSmallCount
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The counts of a small translate

For a small wave every generator of the lower circles and the cores has, for paths near the
complex structure, exactly one rigid triangle to its translate through the top.  So the signed
triangle map has a unit there, whatever the signs.  With `exists_isBandModel_phase` this is the
small translate by a sine in given bands.

## Main results

* `FarFloer.Signs.exists_nhds_forall_ncard_translate`: one rigid triangle from one at the regions.
* `FarFloer.Signs.eventually_translateCounts`: the small translates of a band model.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **One triangle to each translate.**  For paths near the complex structure every generic set
holds a family with one rigid triangle from each generator to its translate, as soon as along
families that tend to the constant one there is one in the classes that vanish at its points. -/
theorem exists_nhds_forall_ncard_translate {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {E : Set Q.Surface} {θ'' : Q.Generator 1 3} {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HS.HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (D : Q.Generator 0 1 → Set Q.Surface) (hwD : ∀ x, range Q.w ⊆ D x)
    (hDoff : ∀ x, ∀ p ∈ D x,
      p ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪ circleSet (Q.curve 3))
    (hbase : ∀ x, ∃ (ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1)
      (u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace Q.Surface Q.d)),
      (∀ p ∈ D x, IsTriangleMultiplicity p ψ₀ 0) ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    (hone : ∀ x, ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ)
        (SymmetricProductSpace Q.Surface Q.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d),
        (∀ n, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace Q.Surface Q.d)) →
        ∀ᶠ n in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0))
            (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) x.1 θ''.1 (e x).1,
          (∀ p ∈ D x, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) ψ μ ↔
            μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K n) ψ}.ncard = 1) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
            (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard = 1 := by
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 3).1 fun J hJ hlim K hK hKlim => ?_
  refine eventually_all.2 fun x => ?_
  obtain ⟨ψ₀, u₀, hψ₀, hu₀⟩ := hbase x
  filter_upwards [hone x J hJ hlim K hK hKlim] with n hn
  rwa [HS.rigidTriangles_eq_of_translate Δ htr hu₀ (hwD x) (hDoff x) hψ₀ (hK n)]

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The counts of small translates.**  For all small waves a band model has a bijection of the
generators with their translates whose triangles avoid the marked points and form no cycle, and
for paths near the complex structure every generic set holds a family with one rigid triangle
from each generator to its translate. -/
theorem eventually_translateCounts {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∃ e : (bandQuadruple (h η hη)).Generator 0 1 ≃ (bandQuadruple (h η hη)).Generator 0 3,
          HS.HasTranslateTriangles ((bandQuadruple (h η hη)).curve 0)
            ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3) (range D.w)
            (z : Set D.Surface) (bandTop (h η hη) 0 2).1 e ∧
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3)
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3) D.w K
                x.1 (bandTop (h η hη) 0 2).1 (e x).1).ncard = 1 := by
  filter_upwards [eventually_translateRegions hη₀ hz h,
    eventually_meetsEveryRegion_bandQuadruple hη₀ h] with η hr hmeet hη
  set N := bandQuadruple (h η hη)
  intro Δ
  obtain ⟨e, hH, hreg⟩ := hr hη
  choose τ K E Φ Ψ χ P hR hband hd ho hx hy hv hw hdense hoff hK using hreg
  have hreg' := fun x => hmeet hη (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) (P x) (hR x) (hband x)
    (hdense x)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath (p := 4)
    (i := 0) (j := 1) (l := 3) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) 1
  obtain ⟨O, hO, hcount⟩ := exists_nhds_forall_ncard_translate Δ hH P hw hoff (fun x => by
      obtain ⟨u, hu, -, -, -, huniq⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve 0)
        (N.isCurveFamily_curve 1) (N.isCurveFamily_curve 3) (τ x) (hR x) (hd x) (ho x) (hx x)
        (hy x) (hv x) (hdense x) (hoff x) (hK x)
      obtain ⟨ψ, hψ, hmem⟩ : u ∈ _ := huniq.superset rfl
      exact ⟨ψ, u, hψ, hmem⟩)
    fun x J hJ hlim L hL hLlim => eventually_ncard_translateTriangle Δ (p := 4) (by norm_num)
      (by norm_num) hfred hindex (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) x (bandTop (h η hη) 0 2)
      (e x) (P x) (hR x) (hd x) (ho x) (hx x) (hy x) (hv x) (hw x) (hdense x) (hoff x) (hK x)
      (isAdmissible_bandQuadruple (h η hη)) (hreg' x).1 (hreg' x).2.1 (hreg' x).2.2 J hJ hlim L
      hL hLlim
  exact ⟨O, hO, e, hH, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ => hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃⟩

end FarFloer.Signs

end
