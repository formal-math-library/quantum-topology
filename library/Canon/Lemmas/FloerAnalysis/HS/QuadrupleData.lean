/-
Four families on the surface of a diagram make a quadruple for a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.UpperSlide
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# The quadruple of four families on one surface

Four families of circles on the surface of a diagram, each able to serve in a diagram, crossing
in pairs and without triple points, make a quadruple.  For a slide of upper circles read on one
surface, families isotopic to the lower circles and to the two upper families, away from the
marked points, give the pairs that are isotopic to the two diagrams.

## Main results

* `FloerAnalysis.HS.familiesQuadruple`: the quadruple of four families.
* `FloerAnalysis.HS.hasSlideQuadruple_of_families`: what remains is admissibility, filtering and
  the facts of the quadruple.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Manifold3 Set

namespace FloerAnalysis.HS

variable {D D' : PointedDiagram}

/-- The quadruple of four families of circles on the surface of a diagram, with its basepoints. -/
abbrev familiesQuadruple (D : PointedDiagram) (c : Fin 4 → Fin D.d → Circle → D.Surface)
    (hc : ∀ a, Isotopy.IsDiagramFamily D (c a))
    (hx : ∀ a b, a ≠ b → CurveFamily.Crosses (c a) (c b))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅) : MultiDiagram 4 where
  two_le := by norm_num
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := c
  w := D.w
  curve_isSmoothEmbedding a := (hc a).isSmoothEmbedding
  curve_disjoint a := (hc a).disjoint
  transverse := hx
  no_triple_point := h3
  w_injective := D.w_injective
  w_notMem m a h := (hc a).w_notMem m h
  component a := (hc a).component

/-- An isotopy depends on its first family only through the set of its circles. -/
theorem isSmoothCircleIsotopy_of_range_eq_left {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {A : Set S} {n n' m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin n' → Circle → S}
    {δ : Fin m → Circle → S} (h : IsSmoothCircleIsotopy A γ δ)
    (hr : range (range ∘ γ') = range (range ∘ γ))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hd' : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) :
    IsSmoothCircleIsotopy A γ' δ := by
  have inj : ∀ (k : ℕ) (ε : Fin k → Circle → S),
      (Pairwise fun i j => Disjoint (range (ε i)) (range (ε j))) →
        Function.Injective (range ∘ ε) := by
    intro k ε hε i j hij
    by_contra hne
    have hij' : range (ε i) = range (ε j) := hij
    have hdj : Disjoint (range (ε i)) (range (ε j)) := hε hne
    have hmem : ε i 1 ∈ range (ε j) := by
      rw [← hij']
      exact mem_range_self _
    exact Set.disjoint_left.1 hdj (mem_range_self (1 : Circle)) hmem
  obtain ⟨τ⟩ : Nonempty (Fin n' ≃ Fin n) :=
    ⟨(Equiv.ofInjective _ (inj _ γ' hd')).trans
      ((Equiv.setCongr hr).trans (Equiv.ofInjective _ (inj _ γ hd)).symm)⟩
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨fun i => F (τ i), fun i => hF (τ i),
    ((τ.surjective.range_comp fun j => range fun u => F j (0, u)).trans h0).trans hr.symm,
    (τ.surjective.range_comp fun j => range fun u => F j (1, u)).trans h1,
    fun t htt => ⟨fun i => (ht t htt).1 (τ i), fun i j hij => (ht t htt).2 (τ.injective.ne hij)⟩⟩

/-- **The quadruple of four families.**  On the surface of the second diagram, an admissible
quadruple whose families are isotopic to the lower and upper circles of the first diagram and to
the upper circles of the second is a quadruple for the slide as soon as the points that filter
its first pair filter all of it and it has its facts. -/
theorem hasSlideQuadruple_of_families {z : Finset D.Surface} {z' : Finset D'.Surface}
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (hw : e '' range D.w = range D'.w)
    (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    {c : Fin 4 → Fin D'.d → Circle → D'.Surface} {hc : ∀ a, Isotopy.IsDiagramFamily D' (c a)}
    {hx : ∀ a b, a ≠ b → CurveFamily.Crosses (c a) (c b)}
    {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅}
    (hlower : IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ D.lower i) (c 0))
    (hupper : IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ D.upper i) (c 1))
    (hupper' : IsSmoothCircleIsotopy (range D'.w ∪ z') D'.upper (c 2))
    (hadm : (familiesQuadruple D' c hc hx h3).IsAdmissible)
    (hvan : ((familiesQuadruple D' c hc hx h3).pair 0 1 (by decide)).VanishesOnPeriodic z' →
      ∀ φ, (familiesQuadruple D' c hc hx h3).IsMultiPeriodicDomain φ → ∑ p ∈ z', φ p = 0)
    (Δ : MultiAnalyticData (familiesQuadruple D' c hc hx h3))
    (hfacts : ∀ P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
        TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁ →
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂ →
        ∃ J K θ, P₁ (J 0 1) ∧ P₂ (J 0 2) ∧
          QuadrupleFacts (familiesQuadruple D' c hc hx h3) z' J K θ) :
    HasSlideQuadruple D z D' z' := by
  have hdis : Pairwise fun i j => Disjoint (range (e ∘ D.lower i)) (range (e ∘ D.lower j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (D.lower_disjoint hij)
  have hlower' : IsSmoothCircleIsotopy (range D'.w ∪ z') D'.lower (c 0) :=
    isSmoothCircleIsotopy_of_range_eq_left hlower hl.symm hdis D'.lower_disjoint
  exact ⟨familiesQuadruple D' c hc hx h3, Δ, z', ⟨⟨e, hw, hez, hlower, hupper⟩, hadm.pair _⟩,
    ⟨⟨Diffeomorph.refl 𝓘(ℂ) D'.Surface ∞, image_id _, image_id _, hlower', hupper'⟩, hadm.pair _⟩,
    fun h => (familiesQuadruple D' c hc hx h3).vanishesOnPeriodic_pair (hvan h) _, hfacts⟩

end FloerAnalysis.HS
