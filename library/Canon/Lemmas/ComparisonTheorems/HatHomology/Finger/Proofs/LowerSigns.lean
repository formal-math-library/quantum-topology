/-
Lemmas only: the signs of the polygons of a finger model at the lower new point.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.PolygonSquares
import Canon.Lemmas.FloerAnalysis.BP.FingerDifferential
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling

/-!
# Signs at the lower new point

In a finger model a polygon of the smaller diagram followed by the half moon and the half moon
followed by the polygon are the only two breakings of their sum.  So the sign of the polygon with
the lower new point appended is minus that with the upper one, up to the signs of the half moons.

## Main results

* `ComparisonTheorems.HatHomology.polygonSign_lower`: the relation.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.BP.PairData
open FarFloer.Based (Systems)
open FarFloer.Signs (toBasedDiagram toBasedData)
open FarFloer.Sutured (polygonSign)
open scoped Topology Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- A polygon of the smaller diagram vanishes on the half moon. -/
theorem eq_zero_of_mem_half (h : P.IsFingerModel H V L j x₀ y₀) {t t' : D.Generator}
    {g : D.Surface → ℤ} (hg : IsPolygonClass D t t' g) {q : D.Surface} (hq : q ∈ H) : g q = 0 := by
  obtain ⟨⟨φ, hφ, -⟩, hw, -⟩ := hg
  have hgc := eventually_domain_eq D hφ
  rw [h.apply_half h.mem_inter.1 hgc hq, ← (h.toIsFinger.apply_eq h.mem_inter.1 hgc).2, hw j]

/-- **The signs at the lower new point.** -/
theorem polygonSign_lower (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hnice' : IsNiceDiagram (univ : Set D.Surface) P.addPair.lower P.addPair.upper
      (range P.addPair.w)) (hadm : P.addPair.IsAdmissible)
    (hbigon : ∀ t : D.Generator, ∀ E ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (E.indicator 1))
    (A' : AnalyticData P.addPair) (o : Systems (toBasedData A'))
    {u v : ↥(range P.a ∩ range P.b)} (hu : (u : D.Surface) = x₀) (hv : (v : D.Surface) = y₀)
    {t t' : D.Generator} {g : D.Surface → ℤ} (hg : IsPolygonClass D t t' g) :
    polygonSign (toBasedData A') o (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
          (H.indicator 1) *
        polygonSign (toBasedData A') o (P.generatorEquiv (t, v)) (P.generatorEquiv (t', v)) g +
      polygonSign (toBasedData A') o (P.generatorEquiv (t, u)) (P.generatorEquiv (t', u)) g *
        polygonSign (toBasedData A') o (P.generatorEquiv (t', u)) (P.generatorEquiv (t', v))
          (H.indicator 1) = 0 := by
  have huv : u ≠ v := fun e => h.ne (hu.symm.trans ((congrArg Subtype.val e).trans hv))
  have hbig := fun t : D.Generator => h.isPolygonClass_bigons hu hv t (hbigon t H (Or.inl rfl))
    (hbigon t V (Or.inr rfl))
  obtain ⟨⟨q, -, hqH, hqoff⟩, -⟩ := h.toIsFinger.exists_mem_near h.mem_inter.1 univ_mem
  have hqV : q ∉ V := fun hV => disjoint_left.1 h.disjoint hqH hV
  refine polygonSign_mul_add_eq_zero (E := P.addPair) hnice' hadm A' o (hbig t).1
    (h.isPolygonClass_append v hg) (h.isPolygonClass_append u hg) (hbig t').1
    (fun e => huv (congrArg Prod.snd (P.generatorEquiv.injective e)).symm)
    (fun q _ => add_comm _ _) fun r a b ha hb hab => ?_
  obtain ⟨⟨s, w⟩, rfl⟩ := P.generatorEquiv.surjective r
  have hq := hab hqoff
  have hcases := fun {s s' : D.Generator} {w w' : ↥(range P.a ∩ range P.b)} {f : D.Surface → ℤ}
    (hf : IsPolygonClass P.addPair (P.generatorEquiv (s, w)) (P.generatorEquiv (s', w')) f) =>
      h.polygonClass_cases hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hf
  rcases hcases ha with ⟨rfl, g₁, hg₁, he⟩ | ⟨⟨rfl, -, hw⟩, he⟩
  · rcases hcases hb with ⟨e, -⟩ | ⟨⟨rfl, -, -⟩, he' | he'⟩
    · exact absurd e huv
    · refine Or.inr ⟨rfl, fun p hp => ?_⟩
      have := hab hp
      simp only [Pi.add_apply, he' hp] at this
      linarith
    · simp [he hqoff, he' hqoff, eq_zero_of_mem_half h hg₁ hqH, eq_zero_of_mem_half h hg hqH, hqH,
        hqV] at hq
  · obtain rfl : w = v := Subtype.ext (hw.trans hv.symm)
    rcases he with he | he
    · exact Or.inl ⟨rfl, he⟩
    · rcases hcases hb with ⟨-, g₂, hg₂, he'⟩ | ⟨⟨-, hw', -⟩, -⟩
      · simp [he hqoff, he' hqoff, eq_zero_of_mem_half h hg₂ hqH, eq_zero_of_mem_half h hg hqH, hqH,
          hqV] at hq
      · exact absurd (hw'.symm.trans hw) h.ne

end ComparisonTheorems.HatHomology

end
