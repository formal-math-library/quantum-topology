/-
Lemmas only: the signed hat counts of a diagram and of its model stabilisation.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ModelStabilisation
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge

/-!
# The hat counts of the model stabilisation

Two signed counts agree when the orbits that they count correspond with equal signs.  For a regular
path and its split path the discs of the model in classes of index one off the basepoints are the
discs of the diagram with the crossing of the new circles added, so the signed hat counts of the
two diagrams agree as soon as the two systems give corresponding orbits one sign (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 10.1).  The
diagram may have any number of basepoints.

## Main results

* `ComparisonTheorems.HatHomology.signedCount_eq_of_bijOn`: orbits that correspond.
* `ComparisonTheorems.HatHomology.signedCount_model`: the model.
-/

open Set Metric Topology Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Stab PointedDiagram FarFloer.Signs
open FarFloer.Based (IsHatClass)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

section Orbits

variable {d d' : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')}

/-- **Orbits that correspond.**  A bijection of the counted orbits that keeps their signs keeps the
signed count. -/
theorem signedCount_eq_of_bijOn (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')}
    {P : WhitneyClass Tα Tβ (x : X) y → Prop} {P' : WhitneyClass Tα' Tβ' (x' : X') y' → Prop}
    {g : Set C(closedBall (0 : ℂ) 1, X) → Set C(closedBall (0 : ℂ) 1, X')}
    (hg : BijOn g
      {O | ∃ φ, P φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}
      {O | ∃ φ, P' φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d' → ℂ) J' Tα' Tβ' (x' : X') y' φ})
    (hfin : {O | ∃ φ, P φ ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}.Finite)
    (hsign : ∀ φ φ' O, P φ → O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ →
      g O ∈ unparametrizedModuli 𝓘(ℝ, Fin d' → ℂ) J' Tα' Tβ' (x' : X') y' φ' →
        o'.diskSign J' φ' (g O) = o.diskSign J φ O) :
    o'.signedCount J' x' y' P' = o.signedCount J x y P := by
  let T := Σ φ : {φ // P φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ.1)
  have hex : ∀ t : T, ∃ t' : Σ φ : {φ // P' φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin d' → ℂ) J' Tα' Tβ' (x' : X') y' φ.1), t'.2.1 = g t.2.1 :=
    fun t => by
      obtain ⟨φ', hφ', hO⟩ := hg.mapsTo ⟨t.1.1, t.1.2, t.2.2⟩
      exact ⟨⟨⟨φ', hφ'⟩, _, hO⟩, rfl⟩
  choose e he using hex
  have hinj : ∀ t t' : T, t.2.1 = t'.2.1 → t = t' := by
    rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ (rfl : O = O')
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  have hebij : Bijective e := by
    refine ⟨fun t t' ht => hinj t t' (hg.injOn ⟨t.1.1, t.1.2, t.2.2⟩ ⟨t'.1.1, t'.1.2, t'.2.2⟩
      (((he t).symm.trans (congrArg (fun s => s.2.1) ht)).trans (he t'))), fun t' => ?_⟩
    obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
    obtain ⟨O, ⟨φ, hφ, hO⟩, hOO⟩ := hg.surjOn ⟨φ', hφ', hO'⟩
    refine ⟨⟨⟨φ, hφ⟩, O, hO⟩, ?_⟩
    have ht := he ⟨⟨φ, hφ⟩, O, hO⟩
    generalize e ⟨⟨φ, hφ⟩, O, hO⟩ = s at ht ⊢
    obtain ⟨⟨ψ, hψ⟩, Q, hQ⟩ := s
    obtain rfl : Q = O' := ht.trans hOO
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli hQ hO'
    rfl
  have := hfin.to_subtype
  have hT : Finite T := Finite.of_injective
    (fun t : T => (⟨t.2.1, t.1.1, t.1.2, t.2.2⟩ : ↥{O | ∃ φ, P φ ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}))
    fun t t' ht => hinj t t' (congrArg Subtype.val ht)
  rw [signedCount_eq_finsum o hT, signedCount_eq_finsum o' (Finite.of_surjective e hebij.2)]
  refine (finsum_eq_of_bijective e hebij fun t => ?_).symm
  exact ((congrArg (o'.diskSign J' (e t).1.1) (he t)).trans
    (hsign t.1.1 (e t).1.1 t.2.1 t.1.2 t.2.2 (he t ▸ (e t).2.2))).symm

end Orbits

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A : AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A' : AnalyticData (modelDiagram D c hc hdis)}
  {o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
  {o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper))}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- A hat class is a counted class for the basepoints. -/
theorem isHatClass_iff_isCounted {D : PointedDiagram} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} :
    IsHatClass (toBasedDiagram D) x y φ ↔
      Stab.IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ :=
  (isBlockedClass_empty_iff x y φ).symm.trans (isBlockedClass_iff_isCounted (by simp))

/-- **The signed hat counts of the model are those of the diagram**, when the split discs keep the
signs. -/
theorem signedCount_model (hp : 2 < p) (hp' : p ≠ ⊤) (hD : D.IsAdmissible)
    (h : IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w J')
    (hJ : A.IsPath J) (hJr : D.IsHatRegular p J)
    (hsign : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (φ' : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1)
      (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsHatClass (toBasedDiagram D) x y φ →
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ →
      (∀ u ∈ O, ∀ v, ∀ a ∈ points (u v), a ∈ (oldPiece c).source) →
      glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O ∈
        unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1 φ' →
      o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' φ'
          (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O) =
        o.diskSign (x := x) (y := y) J φ O)
    (x y : D.Generator) :
    o'.signedCount J' (modelGenerator hc hdis x) (modelGenerator hc hdis y)
        (IsHatClass (toBasedDiagram (modelDiagram D c hc hdis)) (modelGenerator hc hdis x)
          (modelGenerator hc hdis y)) =
      o.signedCount J x y (IsHatClass (toBasedDiagram D) x y) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hnew : newMap c (AngleTorus.mk 1 1) ∈
      range (newMap c ∘ torusLower) ∩ range (newMap c ∘ torusUpper) := ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  have hbij := h.isSplitAlong.bijOn_image_glueDisk hnew (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses (finRotate (D.d + 1)) h.lower_new hnew.1
      hnew.2 (range_modelCircles D.lower torusLower) (range_modelCircles D.upper torusUpper)
      hls hus hs hu hu' μ) x.2.1 y.2.1
  refine signedCount_eq_of_bijOn o o' (by simp only [isHatClass_iff_isCounted]; exact hbij) ?_
    fun φ φ' O hφ hO hO' => hsign x y φ φ' O hφ hO ?_ hO'
  · refine ((A.finite_classes_of_isPath hJ hD x y 1).biUnion fun φ hφ =>
      A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hJr hφ.1 hφ.2.1).subset ?_
    rintro O ⟨φ, hφ, hO⟩
    have hone := (isHatClass_iff_isCounted.1 hφ).1
    exact mem_biUnion (x := φ) ⟨hφ.2, hone, ⟨_, hO⟩⟩ hO
  · intro u hu
    obtain ⟨u₀, hu₀, rfl⟩ := id hO
    exact forall_mem_of_isTranslate
      (h.isSplitAlong.forall_mem_source (isHatClass_iff_isCounted.1 hφ) hu₀) hu

end ComparisonTheorems.HatHomology

end
