/-
Moduli spaces of index one on a diagram and on the connected sums of a stabilisation.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.ComplementaryLemmas.ModuliSplitting
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Lemmas.FloerAnalysis.TR.Transversality
import Canon.Lemmas.StatementNotions.SignedStepMap.CarriedSigns

/-!
# Moduli spaces of index one at a neck

The circles of the connected sums of a stabilisation are smooth, disjoint and cross transversally,
so the discs of a class of index one are not constant, as on the diagram.  When they are cut out
transversally on the diagram, the unparametrised ones are isolated.

## Main results

* `ComplementaryLemmas.NeckModuli.exists_curves`: the circles of the connected sum.
* `ComplementaryLemmas.NeckModuli.exists_ne`: discs of index one on the connected sum are not constant.
* `ComplementaryLemmas.NeckModuli.discreteTopology`: isolated unparametrised discs on the diagram.
-/

open Set Function Metric
open scoped Manifold ContDiff ENNReal

open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open StatementNotions.TorusSigns FloerTheory.NaturalityStabilisation

noncomputable section

namespace ComplementaryLemmas.NeckModuli

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}

/-- The circles of the connected sums of a stabilisation are families of smooth disjoint circles
that cross transversally. -/
theorem exists_curves (K : StabilisationDatum D J) (η : Ioo (0 : ℝ) (1 / 4)) :
    ∃ a b : Fin (D.genus + 1) → Circle → K.ConnectedSum η, IsCurveFamily a ∧ IsCurveFamily b ∧
      Crosses a b ∧ range ∘ a = K.lowerCurves η ∧ range ∘ b = K.upperCurves η := by
  have hal : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.lower i) := fun i =>
    PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding i)
  have hau : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.upper i) := fun i =>
    PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding i)
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hP := K.isPlumbing η
  have hL : ∀ i s, D.lower i s ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun i s => .inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hU : ∀ i s, D.upper i s ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun i s => .inr (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hk : KeepsCrossings (K.oldPart η) D.lower D.upper :=
    .of_piece hP.2.2.1 hal hau ha.disjoint hb.disjoint hab (fun i s => mem_oldPart_source (hL i s))
      fun i s => mem_oldPart_source (hU i s)
  have hk' : KeepsCrossings (K.newPart η) (fun _ : Fin 1 => K.lowerCircle) fun _ => K.upperCircle :=
    .of_piece hP.2.2.2.1 (fun _ => K.isSmoothEmbedding_lowerCircle)
      (fun _ => K.isSmoothEmbedding_upperCircle) (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ _ s t h => (K.positive s t h).ne')
      (fun _ s => mem_newPart_source (.inl ⟨s, rfl⟩)) fun _ s => mem_newPart_source (.inr ⟨s, rfl⟩)
  refine ⟨Fin.cons (K.newPart η ∘ K.lowerCircle) fun k => K.oldPart η ∘ D.lower k,
    Fin.cons (K.newPart η ∘ K.upperCircle) fun k => K.oldPart η ∘ D.upper k,
    isCurveFamily_cons hk'.left hk.left fun i s t =>
      (oldPart_ne_newPart (hL i t) (.inl ⟨s, rfl⟩)).symm,
    isCurveFamily_cons hk'.right hk.right fun i s t =>
      (oldPart_ne_newPart (hU i t) (.inr ⟨s, rfl⟩)).symm,
    fun i j => Fin.cases (Fin.cases (hk'.crosses 0 0)
        (fun j s t he => absurd he (oldPart_ne_newPart (hU j t) (.inl ⟨s, rfl⟩)).symm) j)
      (fun i => Fin.cases (fun s t he => absurd he (oldPart_ne_newPart (hL i s) (.inr ⟨t, rfl⟩)))
        (fun j => hk.crosses i j) j) i,
    funext (Fin.cases (range_comp (K.newPart η) K.lowerCircle) fun k =>
      range_comp (K.oldPart η) (D.lower k)),
    funext (Fin.cases (range_comp (K.newPart η) K.upperCircle) fun k =>
      range_comp (K.oldPart η) (D.upper k))⟩

/-- A holomorphic disc of a class of index one on the connected sum is not constant. -/
theorem exists_ne {K : StabilisationDatum D J} {η : Ioo (0 : ℝ) (1 / 4)}
    {x y : SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1)}
    {φ : WhitneyClass (torus (K.lowerCurves η)) (torus (K.upperCurves η)) x y}
    (hφ : IsMaslovIndex (K.lowerCurves η) (K.upperCurves η) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1) → ℂ) (K.path η) _ _ x y φ) :
    ∃ z z', u z ≠ u z' := by
  obtain ⟨a, b, ha, hb, hab, hl, hr⟩ := exists_curves K η
  revert φ
  rw [← hl, ← hr]
  rintro φ hφ ⟨-, hw, hc, -⟩
  have hi : ‖((⟨-Complex.I, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by simp
  have hx := hw.1 ⟨-Complex.I, by simp⟩ rfl
  exact GLUA.exists_ne_of_isMaslovIndex ha hb hab
    ⟨hx ▸ hw.2.2.1 _ hi (by simp), hx ▸ hw.2.2.2 _ hi (by simp)⟩ hφ one_ne_zero hw hc

section Diagram

open AnalyticBridge

variable (hd : 0 < D.genus + 1 - 1)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}

/-- The path of a diagram as one of the paths of its data. -/
def dataPath : (data D hd).PathsOf := ⟨J, hJ⟩

/-- **Discs that are cut out transversally form a manifold**: in a class of index at most zero all
are constant, and the moving discs of a class of index `n` have charts in `ℝ^n`. -/
theorem regular_moduli {μ : ℤ} (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hreg : IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J φ) :
    (μ ≤ 0 → TR.nonconstantDiscs (dataPath hd hJ) x y φ = ∅) ∧ ∀ n : ℕ, μ = n →
      ∀ u : TR.nonconstantDiscs (dataPath hd hJ) x y φ,
        ∃ e : OpenPartialHomeomorph (TR.nonconstantDiscs (dataPath hd hJ) x y φ)
          (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have h3 : (2 : ENNReal) < 3 := by norm_num
  have h3' : (3 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hs : TR.HasSmoothDiscs (data D hd) := fun _ _ J _ hv =>
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath _ J.2 hv.1 hv.2
  have hindex := TR.hasDiscIndex_of_smooth h3 h3' hs
  refine TR.regular_moduli (x := x) (y := y) (J := dataPath hd hJ) h3 h3' hindex (hs x y)
    (fun v hv => ?_) hφ
  obtain ⟨hv, -⟩ := hv
  obtain ⟨r, hr, hrm, hl, hsurj⟩ := hreg v hv
  have hv' := (TR.mem_moduliSpace_iff_isDisc.1 hv).1
  obtain ⟨hsm, hends⟩ := hs x y _ v hv'
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ :=
    GLUA.exists_sectionChart_diagram (data D hd) 3 (dataPath hd hJ) x y hv'.1 hsm hends
  obtain ⟨-, hw, hwφ, hhol⟩ := hv
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn h3 h3' hJ.1 hw hhol hsm hends hc
    (TR.isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) (dataPath hd hJ)) hξ
    (hindex _ x y v hv' Φ Ψ V W ρ R hc ξ hξ).1 (hwφ ▸ hr) hrm hl hsurj

/-- A holomorphic disc of a class of index one on the diagram is not constant. -/
theorem exists_ne_of_diagram (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J _ _ x.1 y.1 φ) :
    ∃ z z', u z ≠ u z' := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨-, hw, hc, -⟩ := hu
  exact GLUA.exists_ne_of_isMaslovIndex ha hb hab x.2 hφ one_ne_zero hw hc

include hJ in
/-- **The unparametrised discs of a class of index one are isolated** when the discs are cut out
transversally. -/
theorem discreteTopology (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J φ) :
    DiscreteTopology (UnparametrizedModuliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) := by
  have hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun u => exists_ne_of_diagram hφ
  refine ModuliSplitting.discreteTopology_of_charts hne fun u => ?_
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun k => by have := k.2; omega⟩
    obtain ⟨z, z', h⟩ := hne u.1 u.2
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u.1 z)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (u.1 z')
    exact absurd (by rw [← hp, ← hq, Subsingleton.elim p q]) h
  · have hs : TR.nonconstantDiscs (dataPath hd hJ) x y φ =
        moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ :=
      Set.ext fun u => ⟨fun h => h.1, fun h => ⟨h, hne u h⟩⟩
    have hc := (regular_moduli hd hJ hφ hreg).2 1 rfl
    rw [hs] at hc
    obtain ⟨e, he⟩ := hc u
    exact ⟨e.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using he⟩

end Diagram

end ComplementaryLemmas.NeckModuli
