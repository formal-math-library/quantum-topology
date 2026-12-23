/-
A thin slide matched by units is bijective in homology.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandWindows
import Canon.Lemmas.FloerApplications.Signs.Slide.Potential
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCensus

/-!
# Matched thin slides

Circles `a` miss the arc of a slide and are admissible with the circles before it.  For small
parameters the generators with the thin family are translates and pairs, and a chain map with
units on the translates, to a complex with units on the pairs, is bijective in homology as soon as
every other entry is carried by a triangle through a point of the torus of the circles before the
slide or by a disc, non-negative and zero at the basepoints.

## Main results

* `FarFloer.Signs.exists_matchedSlide`: the geometry of a thin slide in one statement.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- **A thin slide matched by units.**  There are windows and a neighbourhood `U` of the arc such
that for small parameters the translates and copies `T`, `T'` exist within given neighbourhoods
`N`, and with pairs `E` any chain map with units on the translates, to a complex with units on the
pairs, is bijective in homology when its entries and those of the differential are carried by
triangles and discs that are non-negative and zero on `w`. -/
theorem exists_matchedSlide {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    {w : Set S} (hw : w.Finite)
    (hwoff : w ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
    (hadm : IsAdmissibleDiagram univ a B.coreCurve w) {N : S → Set S}
    (hN : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p)
    (before : S → S → Prop)
    (htotal : ∀ u ∈ circleSet a ∩ range (B.coreCurve B.kept),
      ∀ v ∈ circleSet a ∩ range (B.coreCurve B.kept), u ≠ v → (before u v ↔ ¬ before v u)) :
    ∃ (Q Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ)
      (q : S → ZMod 4 → S) (U : Set ℂ),
      w ⊆ Q ∧ IsWindowData a B.coreCurve Q Kw circ lo hi ch q ∧ IsOpen U ∧
      segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧
      Disjoint (B.chart '' U) (circleSet a) ∧ Disjoint (B.chart '' U) Kw ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        ∃ T T', IsThinTranslates B ν η a Kw circ lo hi N T T' ∧
        ∃ (E : Type) (_ : Finite E)
          (pos : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ E → Fin d → S)
          (j₀ j₁ : E → Fin d)
          (e : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) ⊕ (E ⊕ E) ≃
            ↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η))),
          (∀ i j, pos i j ∈ range (a j) ∩ circleSet B.coreCurve) ∧
          (∀ x, SymmetricProductSpace.mk (pos (.inl x)) = x.1) ∧
          (∀ m, j₀ m ≠ j₁ m ∧ pos (.inr m) (j₀ m) ∈ range (B.coreCurve B.kept) ∧
            pos (.inr m) (j₁ m) ∈ range (B.coreCurve B.kept) ∧
            before (pos (.inr m) (j₀ m)) (pos (.inr m) (j₁ m))) ∧
          (∀ x, (e (.inl x)).1 = SymmetricProductSpace.mk (T ∘ pos (.inl x))) ∧
          (∀ m, (e (.inr (.inl m))).1 = SymmetricProductSpace.mk
            (update (T ∘ pos (.inr m)) (j₀ m) (T' (pos (.inr m) (j₀ m))))) ∧
          (∀ m, (e (.inr (.inr m))).1 = SymmetricProductSpace.mk
            (update (T ∘ pos (.inr m)) (j₁ m) (T' (pos (.inr m) (j₁ m))))) ∧
          ∀ (R : Type) [CommRing R]
            (dX : (↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) →₀ R) →ₗ[R]
              (↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) →₀ R))
            (dY : (↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η)) →₀ R) →ₗ[R]
              (↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η)) →₀ R))
            (F : (↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)) →₀ R) →ₗ[R]
              (↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η)) →₀ R)),
            dX ∘ₗ dX = 0 → dY ∘ₗ dY = 0 → F ∘ₗ dX = dY ∘ₗ F →
            (∀ x, IsUnit (F (Finsupp.single x 1) (e (.inl x)))) →
            (∀ m, IsUnit (dY (Finsupp.single (e (.inr (.inl m))) 1) (e (.inr (.inr m))))) →
            (∀ x y, F (Finsupp.single x 1) y ≠ 0 →
              ∃ z f, IsTriangleDomain a B.coreCurve (thinFamily B ν η) x.1 z y.1 f ∧
                z ∈ torus (range ∘ B.coreCurve) ∧ (∀ v ∈ w, f v = 0) ∧
                ∀ v ∈ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
                  circleSet (thinFamily B ν η), 0 ≤ f v) →
            (∀ y y', dY (Finsupp.single y 1) y' ≠ 0 →
              ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ thinFamily B ν η)) y.1 y'.1)
                (f : S → ℤ), IsDomain (range ∘ a) (range ∘ thinFamily B ν η) φ f ∧
                (∀ v ∈ w, f v = 0) ∧ ∀ v ∈ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
                  circleSet (thinFamily B ν η), 0 ≤ f v) →
            (∀ u, dX u = 0 → F u ∈ LinearMap.range dY → u ∈ LinearMap.range dX) ∧
              ∀ u, dY u = 0 → ∃ u', dX u' = 0 ∧ u - F u' ∈ LinearMap.range dY := by
  have : Nonempty S := ⟨a B.slid 1⟩
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, U, side, hwQ, hfar, hUo, hσU, haU, hKU, ν₁, hν₁, hband⟩ :=
    exists_bandWindows ha hb hab haA hw hwoff
  obtain ⟨ν₂, hν₂, hthin⟩ := exists_thinTranslates ha hae hab hUo hσU haU hfar hKU hN
  refine ⟨Q, Kw, circ, lo, hi, ch, q, U, hwQ, hfar, hUo, hσU, haU, hKU, min ν₁ ν₂,
    lt_min hν₁ hν₂, fun ν hν => ?_⟩
  filter_upwards [hthin ν ⟨hν.1, hν.2.trans_le (min_le_right _ _)⟩] with η ⟨P, T, T', H⟩
  obtain ⟨E, hE, pos, j₀, j₁, e, par, par', hX, hpos, hposx, hpair, hel, her₀, her₁, hpar, hpar',
    hwin, hinj, hκ, hκ'⟩ := exists_thinPairs P ha hb hab hfar H before htotal
  obtain ⟨hθ, hside⟩ := hband ν η P (hν.2.trans_le (min_le_left _ _)) H.isCurveFamily H.disjoint
  refine ⟨P, T, T', H, E, hE, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁,
    fun R _ dX dY F hdX hdY hF unit unit' htri hdisc => ?_⟩
  refine bijective_homology_of_band (a := a) (b := B.coreCurve) (c := thinFamily B ν η)
    (pX := Subtype.val) (pY := Subtype.val) (par := par) (par' := par')
    (κ := Sum.elim (fun _ => 0) (fun _ => 1)) ha hb H.isCurveFamily hfar hwQ H.disjoint hadm hθ
    hside e hpar hpar' hwin hκ hκ' hinj hdX hdY hF unit unit' (fun x y hxy => ?_) hdisc
  obtain ⟨z, f, hdom, ⟨p, hp, rfl⟩, hfw, hnn⟩ := htri x y hxy
  refine ⟨_, f, hdom, fun t ht => ?_, hfw, hnn⟩
  obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 ht.symm
  exact windowCount_of_mem_core P
    (mem_iUnion.2 ⟨σ B.slid, (congrFun hσ B.slid).symm ▸ hp (σ B.slid)⟩)

end FarFloer.Signs
