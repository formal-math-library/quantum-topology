/-
Lemmas only: the signs of polygons in the two breakings of a domain.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCycles
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.NicePolygons
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential

/-!
# Signs of two breakings

In a nice admissible diagram let a domain be the sum of two polygons in exactly two ways, through
different generators.  Then the products of the signs of the two polygons cancel: near the complex
structure the polygons are the discs of index one, and the signed broken pairs over every class
cancel.

## Main results

* `ComparisonTheorems.HatHomology.polygonSign_mul_add_eq_zero`: the two products cancel.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
open FarFloer.Based (Systems HasPolygonCounts HasHatPairSums IsHatClass add_eq_zero_of_fibres
  isHatClass_of_isDomain)
open FarFloer.Signs (toBasedDiagram toBasedData HatOrbit Avoids hasEndDirections)
open FarFloer.Sutured (polygonSign polygonSign_eq)
open scoped Topology Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {E : PointedDiagram}

/-- At a path with the counts of a nice diagram a polygon has one orbit, in one class. -/
theorem exists_orbit_of_isPolygonClass
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    (hJ : HasPolygonCounts (toBasedDiagram E) J) {x y : E.Generator} {f : E.Surface → ℤ}
    (hf : IsPolygonClass E x y f) :
    ∃ (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace E.Surface E.d)),
      IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧ IsHatClass (toBasedDiagram E) x y φ ∧
        ∀ ψ, IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ f → ∀ O',
          O' ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
            (torus (range ∘ E.upper)) x.1 y.1 ψ ↔ ψ = φ ∧ O' = O := by
  obtain ⟨⟨φ₀, hφ₀, hμ₀⟩, hw, hp⟩ := hf
  obtain ⟨O, hO⟩ := ncard_eq_one.1 ((hJ x y φ₀ ((hφ₀.isWFree_iff E.w_notMem).2 hw) hμ₀).1 f hφ₀ hp)
  obtain ⟨φ, hφ, hOφ⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  refine ⟨φ, O, hφ, isHatClass_of_isDomain (D := toBasedDiagram E) hφ₀ hμ₀ hw hφ,
    fun ψ hψ O' => ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl : O' = O := mem_singleton_iff.1 (hO.le (mem_iUnion₂.2 ⟨ψ, hψ, h⟩))
    exact ⟨eq_of_mem_unparametrizedModuli h hOφ, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact hOφ

/-- At a path with the counts of a nice diagram the classes of index one off the basepoints that
have discs have polygons as domains. -/
theorem exists_isPolygonClass_of_nonempty
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    (hJ : HasPolygonCounts (toBasedDiagram E) J) {x y : E.Generator}
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1}
    (hφ : Avoids (D := toBasedDiagram E) 1 φ)
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) x.1 y.1 φ).Nonempty) :
    ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧ IsPolygonClass E x y f := by
  obtain ⟨hwf, hμ⟩ := hφ
  obtain ⟨f, hf, hp⟩ : ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
      (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f) := by
    by_contra hno
    exact hne.ne_empty ((hJ x y φ hwf hμ).2 hno)
  exact ⟨f, hf, ⟨φ, hf, hμ⟩, (hf.isWFree_iff E.w_notMem).1 hwf, hp⟩

/-- The sign of a polygon is a unit. -/
theorem isUnit_polygonSign (A : AnalyticData E) (o : Systems (toBasedData A)) {x y : E.Generator}
    {f : E.Surface → ℤ} (hf : IsPolygonClass E x y f) :
    IsUnit (polygonSign (toBasedData A) o x y f) := by
  obtain ⟨⟨φ, hφ, hμ⟩, -, hp⟩ := hf
  obtain ⟨ψ, u, hψ, hu, -⟩ :=
    FarFloer.Sutured.exists_class_of_isPolygonDomain (toBasedData A) hp
  exact (polygonSign_eq (toBasedData A) o hφ hμ hp hψ hu).2

/-- **Signs of two breakings.**  When the sum of two polygons breaks into polygons in one other way
only, through another generator, the products of the signs cancel. -/
theorem polygonSign_mul_add_eq_zero
    (hnice : IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w))
    (hadm : E.IsAdmissible) (A : AnalyticData E) (o : Systems (toBasedData A))
    {x m m' v : E.Generator} {f g f' g' : E.Surface → ℤ} (hf : IsPolygonClass E x m f)
    (hg : IsPolygonClass E m v g) (hf' : IsPolygonClass E x m' f') (hg' : IsPolygonClass E m' v g')
    (hm : m ≠ m') (hsum : EqOn (f' + g') (f + g) (offCurves (range ∘ E.lower) (range ∘ E.upper)))
    (hall : ∀ (r : E.Generator) (a b : E.Surface → ℤ), IsPolygonClass E x r a →
      IsPolygonClass E r v b →
      EqOn (a + b) (f + g) (offCurves (range ∘ E.lower) (range ∘ E.upper)) →
      r = m ∧ EqOn a f (offCurves (range ∘ E.lower) (range ∘ E.upper)) ∨
        r = m' ∧ EqOn a f' (offCurves (range ∘ E.lower) (range ∘ E.upper))) :
    polygonSign (toBasedData A) o x m f * polygonSign (toBasedData A) o m v g +
      polygonSign (toBasedData A) o x m' f' * polygonSign (toBasedData A) o m' v g' = 0 := by
  -- a generic path near the complex structure
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((((FarFloer.Based.eventually_hasPolygonCounts (toBasedData A) hnice).and
      (FarFloer.Sutured.eventually_diskSign_eq_polygonSign (toBasedData A) hnice x m f)).and
      (FarFloer.Sutured.eventually_diskSign_eq_polygonSign (toBasedData A) hnice m v g)).and
      ((FarFloer.Sutured.eventually_diskSign_eq_polygonSign (toBasedData A) hnice x m' f').and
      (FarFloer.Sutured.eventually_diskSign_eq_polygonSign (toBasedData A) hnice m' v g')))
  obtain ⟨J, hJV, hJp, hJP⟩ :=
    (toBasedData A).toNearlySymmetricData.exists_generic_near_complexStructure
      (FarFloer.Based.holdsForGenericPath_hasHatPairSums (toBasedData A) hadm
        (hasEndDirections _)) hV
  have hpairs : HasHatPairSums (D := toBasedDiagram E) (A := toBasedData A) o J := (hJP o).1
  obtain ⟨⟨⟨hJ, h1⟩, h2⟩, h3, h4⟩ := hVW ⟨hJV, hJp⟩
  obtain ⟨φ, O, hφ, hhat, hO⟩ := exists_orbit_of_isPolygonClass hJ hf
  obtain ⟨ψ, Q, hψ, hhatψ, hQ⟩ := exists_orbit_of_isPolygonClass hJ hg
  obtain ⟨φ', O', hφ', hhat', hO'⟩ := exists_orbit_of_isPolygonClass hJ hf'
  obtain ⟨ψ', Q', hψ', hhatψ', hQ'⟩ := exists_orbit_of_isPolygonClass hJ hg'
  have memO := (hO φ hφ O).2 ⟨rfl, rfl⟩
  have memQ := (hQ ψ hψ Q).2 ⟨rfl, rfl⟩
  have memO' := (hO' φ' hφ' O').2 ⟨rfl, rfl⟩
  have memQ' := (hQ' ψ' hψ' Q').2 ⟨rfl, rfl⟩
  rw [← h1 φ hhat hφ O memO o, ← h2 ψ hhatψ hψ Q memQ o, ← h3 φ' hhat' hφ' O' memO' o,
    ← h4 ψ' hhatψ' hψ' Q' memQ' o]
  have havoid : ∀ {a b : E.Generator} {χ : WhitneyClass (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) a.1 b.1}, IsHatClass (toBasedDiagram E) a b χ →
      Avoids (D := toBasedDiagram E) 1 χ := fun h => ⟨h.2, (h.1 1).2 rfl⟩
  let T := Σ y : (toBasedDiagram E).Generator,
    HatOrbit (D := toBasedDiagram E) J x y × HatOrbit (D := toBasedDiagram E) J y v
  let s : T := ⟨m, ⟨⟨φ, havoid hhat⟩, ⟨O, memO⟩⟩, ⟨⟨ψ, havoid hhatψ⟩, ⟨Q, memQ⟩⟩⟩
  let s' : T := ⟨m', ⟨⟨φ', havoid hhat'⟩, ⟨O', memO'⟩⟩, ⟨⟨ψ', havoid hhatψ'⟩, ⟨Q', memQ'⟩⟩⟩
  refine add_eq_zero_of_fibres (κ := fun t : T => juxtapose t.2.1.1.1 t.2.2.1.1)
    (f := fun t => o.diskSign (x := x) (y := t.1) J t.2.1.1.1 t.2.1.2.1 *
      o.diskSign (x := t.1) (y := v) J t.2.2.1.1 t.2.2.2.1)
    (hpairs x v) (a := s) (b := s') (fun h => hm (congrArg Sigma.fst h)) ?_ ?_
  · exact (h1 φ hhat hφ O memO o ▸ isUnit_polygonSign A o hf).mul
      (h2 ψ hhatψ hψ Q memQ o ▸ isUnit_polygonSign A o hg)
  · rintro ⟨r, ⟨⟨α, hα⟩, O₁, hO₁⟩, ⟨⟨β, hβ⟩, O₂, hO₂⟩⟩ ht
    obtain ⟨a, ha, hpa⟩ := exists_isPolygonClass_of_nonempty hJ hα ⟨O₁, hO₁⟩
    obtain ⟨b, hb, hpb⟩ := exists_isPolygonClass_of_nonempty hJ hβ ⟨O₂, hO₂⟩
    have hab : EqOn (a + b) (f + g) (offCurves (range ∘ E.lower) (range ∘ E.upper)) :=
      (isDomain_juxtapose x.2 r.2 v.2 ha hb).eqOn (ht ▸ isDomain_juxtapose x.2 m.2 v.2 hφ hψ)
    rcases hall r a b hpa hpb hab with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · have he' : EqOn b g (offCurves (range ∘ E.lower) (range ∘ E.upper)) := fun q hq => by
        simpa [he hq] using hab hq
      obtain ⟨rfl, rfl⟩ := (hO α (ha.congr he) O₁).1 hO₁
      obtain ⟨rfl, rfl⟩ := (hQ β (hb.congr he') O₂).1 hO₂
      exact Or.inl rfl
    · have he' : EqOn b g' (offCurves (range ∘ E.lower) (range ∘ E.upper)) := fun q hq => by
        simpa [he hq] using (hab hq).trans (hsum hq).symm
      obtain ⟨rfl, rfl⟩ := (hO' α (ha.congr he) O₁).1 hO₁
      obtain ⟨rfl, rfl⟩ := (hQ' β (hb.congr he') O₂).1 hO₂
      exact Or.inr rfl

end ComparisonTheorems.HatHomology

end
