/-
The perturbation scheme of a discrete family of curves.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme

/-!
# Discrete families of curves

A discrete family of embedded curves which are transverse to the brane, with finitely many curves of
each topological type, is an adequate perturbation scheme with one parameter.

## Main result

* `SkeinsOnBranes.CurveFamily.isAdequate_of_discreteTopology`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A constant discrete set of points is a covering. -/
theorem isCoveringMap_of_const {Ω : Type*} [TopologicalSpace Ω] {Z : Set Ω} [DiscreteTopology Z]
    {m : unitInterval → Set Ω} (h : ∀ t, m t = Z) :
    IsCoveringMap fun q : {q : unitInterval × Ω | q.2 ∈ m q.1} => q.1.1 := by
  obtain rfl : m = fun _ => Z := funext h
  let e : {q : unitInterval × Ω | q.2 ∈ Z} ≃ₜ unitInterval × Z :=
    { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsFiberBundle.isCoveringMap fun t => ⟨{ e.toOpenPartialHomeomorph with
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := univ_prod_univ.symm
    proj_toFun := fun q _ => rfl }, mem_univ t⟩

namespace CurveFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}

/-- **A discrete family of embedded curves is adequate**, if it has finitely many curves of each
topological type. -/
theorem isAdequate_of_discreteTopology (D : CurveFamily B A) [DiscreteTopology D.Label]
    (hD : ∀ l, D.moduli l = univ) (hT : ∀ l q, (D.curve q).IsEmbedded ∧
      (D.curve q).IsTransverse B.toBraneFamily (D.time l))
    (hfin : ∀ p, {q | (D.curve q).topologicalType = p}.Finite) :
    D.scheme.IsAdequate univ fun _ _ => 1 := by
  have hZ (l) : D.scheme.moduli l = range D.point := by
    show D.point '' D.moduli l = _
    rw [hD, image_univ]
  have hdisc : DiscreteTopology (range D.point) :=
    D.isOpenEmbedding_point.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  have hT' (l) (q) : (D.map (D.point q)).IsEmbedded ∧
      (D.map (D.point q)).IsTransverse B.toBraneFamily (D.time l) := by
    rw [D.map_point]
    exact hT l q
  have hc (p) : IsCompact {c ∈ range D.point | (D.map c).topologicalType = p} := by
    convert ((hfin p).image D.point).isCompact using 1
    ext c
    constructor
    · rintro ⟨⟨q, rfl⟩, h⟩
      rw [D.map_point] at h
      exact ⟨q, h, rfl⟩
    · rintro ⟨q, h, rfl⟩
      refine ⟨mem_range_self q, ?_⟩
      rw [D.map_point]
      exact h
  refine ⟨D.coherence fun l q _ => ⟨(hT l q).1.1, (hT l q).1.2.1, fun p hp =>
    ((hT l q).2.2.2 p ⟨hp, notMem_empty p⟩).1⟩, fun l _ p => hZ l ▸ hc p,
    fun l _ => ⟨hZ l ▸ hdisc⟩, fun l _ c hc => ?_,
    fun a b γ _ => ⟨isCoveringMap_of_const fun t => hZ _, .const _⟩, fun a _ b _ => ?_⟩
  · obtain ⟨q, rfl⟩ := (hZ l).subset hc
    exact hT' l q
  obtain ⟨γ⟩ := D.scheme.pathConnected.joined a b
  have hO (i) : IsOpen {D.point i} := by
    simpa using D.isOpenEmbedding_point.isOpenMap {i} (isOpen_discrete _)
  have hsec (i) : ∀ t ∈ univ, {D.point i} ∩ D.scheme.moduli (γ.extend t) = {D.point i} :=
    fun t _ => inter_eq_left.2 (singleton_subset_iff.2 ((hZ _).symm ▸ mem_range_self i))
  have hq (q : D.scheme.over γ.extend) : ∃ i, q.1.2 = D.point i :=
    ((hZ _).subset q.2).imp fun _ h => h.symm
  have hcrit : D.scheme.criticalPoints γ.extend = ∅ := eq_empty_of_forall_notMem fun q hcon => by
    obtain ⟨i, hi⟩ := hq q
    exact hcon.2 (isLocalHomeomorphOn_of_section (m := fun t => D.scheme.moduli (γ.extend t))
      isOpen_univ continuousOn_const (hO i) (hsec i) (mem_univ _) hi)
  refine ⟨γ, .of_isEmbedded (fun q => ?_) (fun p => ?_) (fun q => ?_) ?_ ?_⟩
  · obtain ⟨i, hi⟩ := hq q
    rw [hi]
    exact hT' _ i
  · convert (isCompact_univ (X := unitInterval)).prod (hc p) using 1
    exact Set.ext fun q => (and_congr_left' ((hZ _).symm ▸ Iff.rfl)).trans
      (and_iff_right (mem_univ q.1)).symm
  · obtain ⟨i, hi⟩ := hq q
    exact .of_section isOpen_univ continuousOn_const (hO i) (hsec i) (mem_univ _) hi
      fun _ _ _ => rfl
  · rw [hcrit]
    exact injOn_empty _
  · rw [hcrit, image_empty]
    exact finite_empty

end CurveFamily

end SkeinsOnBranes
