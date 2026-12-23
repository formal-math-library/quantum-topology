/-
Regularity of all triangles for a generic family over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable

/-!
# Regularity for a generic family over the triangle

For each corner size the families over the triangle form a first countable Baire space.  If over
it the triangles are covered by countably many pieces that are sequentially compact over
convergent families, regularity persists in each piece, and near every triangle finitely many
directions make the singular parameters null, then every property that follows from regularity
of all triangles in all pieces holds for a generic family.

## Main results

* `FloerAnalysis.holdsForGenericTriangleFamily_of_pieces`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [RegularSpace M] [T0Space M]

/-- **Generic regularity of triangles.**  See the introduction of the file. -/
theorem holdsForGenericTriangleFamily_of_pieces
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    {P : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (pieces : ∀ T : ℝ, ℕ → {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T J} → Set M)
    (Reg : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → M → Prop)
    {Y : ℝ → Type*}
    (family : ∀ T : ℝ, {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T J} → ∀ {m : ℕ}, (Fin m → Y T) →
      EuclideanSpace ℝ (Fin m) →
        {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
          IsTriangleFamily a b c B V g Jab Jbc Jac T J})
    (hzero : ∀ T, 1 ≤ T → ∀ J {m : ℕ} (y : Fin m → Y T), family T J y 0 = J)
    (hcont : ∀ T, 1 ≤ T → ∀ J {m : ℕ} (y : Fin m → Y T), ContinuousAt (family T J y) 0)
    (hcpt : ∀ T, 1 ≤ T → ∀ k, TR.IsSeqCompactFamily (pieces T k))
    (hreg : ∀ T, 1 ≤ T → ∀ k, TR.IsRegularityOpen (pieces T k) fun J => Reg J.1)
    (hpert : ∀ T, 1 ≤ T → ∀ k J, ∀ u ∈ pieces T k J, ∃ Ys : Finset (Y T), ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (y : Fin m → Y T), (↑Ys ⊆ range y) → ∀ w ∈ pieces T k J ∩ N,
        TR.IsNullSingularAt (pieces T k) (fun J => Reg J.1) (family T J y) w)
    (hP : ∀ T, 1 ≤ T → ∀ J, (∀ k, ∀ u ∈ pieces T k J, Reg J.1 u) → P J.1) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P := fun T hT => by
  have := baireSpace_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T) hdab hdbc
  have := firstCountableTopology_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T)
    hdab hdbc
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular (family T) (hzero T hT) (hcont T hT)
    (hcpt T hT) (hreg T hT) (hpert T hT)
  exact ⟨exists_isTriangleFamily hdab hdbc hab hbc hac hT, G, hGδ, hGd,
    fun J hJ => hP T hT J (hG J hJ)⟩

end FloerAnalysis
