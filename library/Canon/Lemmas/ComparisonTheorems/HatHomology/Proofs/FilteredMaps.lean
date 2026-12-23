/-
Lemmas only: the signed hat complex and the maps of triangles are filtered on graded parts.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.TriangleGrading
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.IntegralAcyclic
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart

/-!
# Filtered maps on graded parts

Holomorphic disks and triangles have domains that are not negative.  So on a graded part the signed
hat differential, which counts disks of index one that avoid the basepoints, lowers the Maslov
grading by one and does not raise the Alexander grading, and a map whose entries have rigid
triangles keeps the Maslov grading and does not raise the Alexander grading either.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.isFilteredMap_hatSigned`: the differential.
* `ComparisonTheorems.HatHomology.AgreeAlongTriangles.exists_domain`: one rigid triangle.
* `ComparisonTheorems.HatHomology.AgreeAlongTriangles.isFilteredMap`: maps of triangles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Based
open Finsupp (single)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **The signed hat differential is filtered** on a graded part. -/
theorem GradedPart.isFilteredMap_hatSigned {D : BasedDiagram} {z : Finset D.Surface}
    (N : GradedPart D z)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) {A : AnalyticData D}
    (o : Systems A)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    IsFilteredMap 1 (hatSigned o J) {x | x.1 ∈ N.gens} (fun x => N.maslov x.1)
      (fun x => N.alexander x.1) {x | x.1 ∈ N.gens} (fun x => N.maslov x.1)
      fun x => N.alexander x.1 := fun x y hxy => by
  rw [FarFloer.Sutured.hatSigned_single] at hxy
  obtain ⟨φ, hφ, -, u, hu, -⟩ := FarFloer.SuturedNotTaut.exists_class_of_signedCount_ne_zero o hxy
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le D
  obtain ⟨f, hf, hf0, -⟩ := (hG A J hJ x.1 y.1 φ).1 u hu
  have hfw : ∀ i, f (D.w i) = 0 := fun i => (hφ.2 i _).1
    ((hf _ (FloerTheory.mem_offCurves_of_notMem
      (fun k h => D.w_notMem i (.inl (mem_iUnion.2 ⟨k, h⟩)))
      fun k h => D.w_notMem i (.inr (mem_iUnion.2 ⟨k, h⟩))) _).2 rfl)
  have hrev : y.1 ∈ N.gens → x.1 ∈ N.gens := fun hy => by
    obtain ⟨ψ, -, -⟩ := FarFloer.Signs.exists_inverse x.1.2 y.1.2 φ
    exact N.mem_of_class ψ hy
  refine ⟨⟨N.mem_of_class φ, hrev⟩, fun hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := N.sub_eq hx ((hφ.1 1).2 rfl) hf
  have h0 : 0 ≤ ∑ p ∈ z, f p := Finset.sum_nonneg fun p hp => hf0 p (hz p hp)
  simp only [hfw, Finset.sum_const_zero] at h₁ h₂
  constructor <;> linarith

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n} {i j l : Fin n} {hij : i ≠ j} {hil : i ≠ l}
  {z : Finset N.Surface} {θ : N.Generator j l} {P : GradedPart (N.pair i j hij) z}
  {P' : GradedPart (N.pair i l hil) z}

/-- The gradings along a rigid triangle that avoids the basepoints and has the values `f`. -/
theorem AgreeAlongTriangles.of_rigid (h : AgreeAlongTriangles θ P P') {x : N.Generator i j}
    {v : N.Generator i l} {ψ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 θ.1 v.1}
    (hμ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0)
    {f : N.Surface → ℤ}
    (hf : HS.IsTriangleMultiplicities (N.curve i) (N.curve j) (N.curve l) ψ f)
    (hw : ∀ m, f (N.w m) = 0) :
    (x ∈ P.gens ↔ v ∈ P'.gens) ∧ (x ∈ P.gens → P'.maslov v = P.maslov x ∧
      P'.alexander v = P.alexander x - ∑ p ∈ z, f p) := by
  obtain ⟨h₁, h₂⟩ := h x v ψ 0 f hμ hf
  refine ⟨h₁, fun hx => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₂ hx
  simp only [hw, Finset.sum_const_zero] at h₃ h₄
  constructor <;> linarith

/-- **The gradings at the ends of a rigid triangle** and its domain. -/
theorem AgreeAlongTriangles.exists_domain (h : AgreeAlongTriangles θ P P') (Δ : MultiAnalyticData N)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x}
    (hK : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) {x : N.Generator i j} {v : N.Generator i l}
    (hxv : (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
      x.1 θ.1 v.1).Nonempty) :
    ∃ f : N.Surface → ℤ, HS.IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) x.1 θ.1 v.1 f ∧
      (∀ p ∈ range N.w, f p = 0) ∧ (∀ p ∈ (univ \ (Manifold3.circleSet (N.curve i) ∪
        Manifold3.circleSet (N.curve j))) \ Manifold3.circleSet (N.curve l), 0 ≤ f p) ∧
      (x ∈ P.gens ↔ v ∈ P'.gens) ∧ (x ∈ P.gens → P'.maslov v = P.maslov x ∧
        P'.alexander v = P.alexander x - ∑ p ∈ z, f p) := by
  obtain ⟨u, ψ, hψ, hμ, hu⟩ := hxv
  obtain ⟨f, hdom, hfw, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hK hψ hu
  exact ⟨f, hdom, hfw, hnn, h.of_rigid ((hμ 0).2 rfl) (fun p h₁ h₂ h₃ =>
    (hf p (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂)
      (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl) fun m => hfw _ (mem_range_self m)⟩

/-- **A map of triangles is filtered** on graded parts that agree along the triangles. -/
theorem AgreeAlongTriangles.isFilteredMap (h : AgreeAlongTriangles θ P P')
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (N.curve i c)) (Δ : MultiAnalyticData N)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x}
    (hK : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {F : (↥(univ : Set (N.Generator i j)) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set (N.Generator i l)) →₀ ℤ)}
    (hF : ∀ x v, F (single x 1) v ≠ 0 → (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) N.w K x.1.1 θ.1 v.1.1).Nonempty) :
    IsFilteredMap 0 F {x | x.1 ∈ P.gens} (fun x => P.maslov x.1) (fun x => P.alexander x.1)
      {x | x.1 ∈ P'.gens} (fun x => P'.maslov x.1) fun x => P'.alexander x.1 := fun x v hxv => by
  obtain ⟨f, -, -, hnn, h₁, h₂⟩ := h.exists_domain Δ hK (hF x v hxv)
  have hoff : ∀ p ∈ z, ∀ a, p ∉ Manifold3.circleSet (N.curve a) := fun p hp a h =>
    hz p hp (mem_iUnion.2 ⟨a, h⟩)
  have h0 : 0 ≤ ∑ p ∈ z, f p := Finset.sum_nonneg fun p hp =>
    hnn p ⟨⟨trivial, fun h => h.elim (hoff p hp i) (hoff p hp j)⟩, hoff p hp l⟩
  exact ⟨h₁, fun hx => ⟨(h₂ hx).1.trans (sub_zero _).symm,
    (h₂ hx).2.le.trans (sub_le_self _ h0)⟩⟩

end ComparisonTheorems.HatHomology

end
