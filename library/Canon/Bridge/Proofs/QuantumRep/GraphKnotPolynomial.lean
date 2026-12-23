/-
Polynomials of coloured banded graph knots exist.
-/
import Canon.Lemmas.CyclicExpansion.LinkPolynomial
import Canon.Bridge.Proofs.QuantumRep.GraphKnotModel
import Canon.Bridge.Proofs.WRT.LinkTraceExistence
import Canon.CyclicExpansion.Proofs.Existence.Assembly
import Canon.CyclicExpansion.Proofs.Existence.RegionGraph
import Canon.CyclicExpansion.Proofs.Existence.RuleAssembly

/-!
# Polynomials of coloured banded graph knots

In the product of a closed oriented surface of genus at least two and the circle a banded graph
knot with a colour has a polynomial: its normalised traces are the threaded values of a graph knot
over the value on the empty link, and these have a cyclic expansion.

## Main results

* `Knot.Tube.IsGraphOf.exists_isLinkPolynomial`: the polynomial exists.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Knot.Tube.IsGraphOf

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The traces of a banded knot of an element of the fundamental group of a closed surface of
genus at least two, with a colour `n ≥ 1`, have a cyclic expansion. -/
theorem exists_hasCyclicExpansionWith {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    {x₀ : S} {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {n : ℕ}
    (hn : 0 < n) {tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (htr : ∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      WRT.IsColouredLinkTrace A r o TK (fun _ => n) (tr (2 * r))) :
    ∃ P : LaurentPolynomial ℤ, CyclicExpansion.HasCyclicExpansionWith tr P := by
  classical
  obtain ⟨X, _, N, _, e, x₁, γ₁, L, hX, he, hL, hval⟩ := hK.exists_isGraphKnot_model Sg hφ hn
  let A : ℕ → ℂˣ := fun r =>
    ((Complex.isPrimitiveRoot_exp (4 * (r - 1 + 1)) (by omega)).isUnit (by omega)).unit
  have hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r) := fun r hr => by
    have h := Complex.isPrimitiveRoot_exp (4 * (r - 1 + 1)) (by omega)
    rw [IsUnit.unit_spec]
    convert h using 1
    omega
  have hev : ∀ r, 3 ≤ r →
      (cyclotomic (2 * (2 * r)) ℚ).eval₂ (algebraMap ℚ ℂ) (A r : ℂ) = 0 := fun r hr => by
    have h := (hA r hr).isRoot_cyclotomic (by omega : 0 < 4 * r)
    rw [← map_cyclotomic _ (algebraMap ℚ ℂ), IsRoot, eval_map] at h
    rwa [← mul_assoc]
  let f : ∀ r : ℕ, 3 ≤ r → AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ := fun r hr =>
    AdjoinRoot.lift _ _ (hev r hr)
  have hf : ∀ r hr, f r hr (AdjoinRoot.root _) = A r := fun r hr => AdjoinRoot.lift_root _
  obtain ⟨P, hP⟩ := Canon.hasCyclicExpansion_of_isGraphKnot hg hX e he hL (n - 1)
    (fun C => C.exists_regionGraph X.orientation) A hA
    (fun r hr Φ hΦ => Canon.exists_colourRule X.orientation N e he hr (hA r hr) Φ hΦ) tr f hf
    fun r hr Φ hΦ => by
      obtain ⟨A₀, hA₀⟩ : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) :=
        (CyclicExpansion.isPrimitiveRoot_root_rat (2 * r) (by omega)).isUnit (by omega)
      exact hval _ A₀ r _ (htr r hr A₀ hA₀) (f r hr) (A r)
        (Units.ext (by rw [Units.coe_map, MonoidHom.coe_coe, hA₀, hf r hr]))
        (by rw [← mul_assoc]; exact hA r hr) Φ hΦ
  exact ⟨P, hP⟩

/-- A banded knot of an element of the fundamental group of a closed surface of genus at least
two, with a colour `n ≥ 1`, has a polynomial. -/
theorem exists_isLinkPolynomial {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) {x₀ : S}
    {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {n : ℕ}
    (hn : 0 < n) :
    ∃ P : LaurentPolynomial ℤ, CyclicExpansion.IsLinkPolynomial o TK (fun _ => n) P := by
  classical
  -- the generators, the complex roots and the values
  have hex : ∀ p, ∃ t : AdjoinRoot (cyclotomic (2 * p) ℚ), ∀ r : ℕ, p = 2 * r → 3 ≤ r →
      ∀ A : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * p) ℚ)) = AdjoinRoot.root _ →
        WRT.IsColouredLinkTrace A r o TK (fun _ => n) t := fun p => by
    by_cases h : ∃ r, p = 2 * r ∧ 3 ≤ r
    · obtain ⟨r, rfl, hr⟩ := h
      obtain ⟨A₀, hA₀⟩ : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) :=
        (CyclicExpansion.isPrimitiveRoot_root_rat (2 * r) (by omega)).isUnit (by omega)
      obtain ⟨t, ht⟩ := WRT.exists_isColouredLinkTrace_of_isProduct Sg hφ TK (fun _ => n) hr A₀ hA₀
      refine ⟨t, fun r' hr' _ A hA => ?_⟩
      obtain rfl : r = r' := by omega
      rwa [show A = A₀ from Units.ext (hA.trans hA₀.symm)]
    · exact ⟨0, fun r hp hr => absurd ⟨r, hp, hr⟩ h⟩
  choose tr htr using hex
  have htr' := fun r hr A hA => htr (2 * r) r rfl hr A hA
  obtain ⟨P, hP⟩ := hK.exists_hasCyclicExpansionWith Sg hg hφ hn htr'
  exact ⟨P, hP.isLinkPolynomial htr'⟩

end Knot.Tube.IsGraphOf
