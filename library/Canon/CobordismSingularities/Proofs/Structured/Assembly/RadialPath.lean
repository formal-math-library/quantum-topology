import Canon.Bordism.Higher.Postcompose
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Radial

/-!
# Moving structured bordisms to the radial coordinates one

A bordism without singular points of a datum with structures is a tuple of structured bordisms
whose radial coordinates are bounded below by a positive function. Such a tuple is joined,
through tuples of this kind, to the tuple shifted to the value one in all radial coordinates,
which is the position of the bordisms that come from the shorter data.

## Main definitions

* `CobordismSingularities.Structured.frontTuple`: the shifted tuple; it commutes with the
  structure maps.

## Main results

* `CobordismSingularities.Structured.exists_radialPath`: the path.
-/

open scoped ContDiff
open Bundle HigherBord CobordismSingularities.Constancy

noncomputable section

namespace CobordismSingularities.Structured

variable {n d l l' m m' : ℕ} {κ κ' : Fin d → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The tuple with `k` coordinates one put in front. -/
def frontTuple (k : ℕ) (p : StableStrTuple F E n d m κ l) : StableStrTuple F E n d m κ l :=
  ⟨(p.1.1, fun β => radialGraph k (fun _ => 1) '' p.1.2 β), by
    obtain ⟨q, hI, hG⟩ := exists_radialMove k (fun _ => (1 : ℝ)) p
    rw [← hI, show (fun β => radialGraph k (fun _ => 1) '' p.1.2 β) = q.1.2 from
      funext fun β => (hG β).symm]
    exact q.2⟩

/-- Shifting commutes with restriction along maps of extended simplices. -/
theorem frontTuple_spatial (k : ℕ) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n d m κ l) :
    frontTuple k (p.spatial f) = (frontTuple k p).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    (preimage_map_radialGraph k f (fun _ => 1) (p.1.2 β)).symm))

/-- Shifting commutes with the selection of intervals. -/
theorem frontTuple_reindex (k : ℕ) (g : ∀ i : Fin d, Fin (κ' i + 1) →o Fin (κ i + 1))
    (p : StableStrTuple F E n d m κ l) :
    frontTuple k (p.reindex g) = (frontTuple k p).reindex g :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    Set.image_inter_preimage (radialGraph k fun _ => 1) (p.1.2 β)
      {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}))

/-- Shifting commutes with the unions over the fibres of pointed maps. -/
theorem frontTuple_gamma (k : ℕ) (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple F E n d m κ l) :
    frontTuple k (p.gamma f) = (frontTuple k p).gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_iUnion₂ _ _))

/-- The first `k` coordinates of a shifted tuple are one. -/
theorem eq_one_of_mem_frontTuple (k : ℕ) (p : StableStrTuple F E n d m κ l) (β : Fin m)
    {z : GraphInf F E d l} (hz : z ∈ (frontTuple k p).1.2 β) {a : ℕ} (ha : a < k) :
    z.1.1.1 a = 1 := by
  obtain ⟨v, -, rfl⟩ := hz
  simp [radialGraph, ExtSimplex.stepTime_one, radialShift_one, frontShift, ha]

/-- **A tuple with positive first coordinates is joined to the shifted one through such
tuples.**  Both ends are given by the restrictions along the maps of vertices. -/
theorem exists_radialPath (k : ℕ) (p : StableStrTuple F E n d m κ 0)
    (hbound : ∀ β, ∃ δ : (Fin d → ℝ) × ExtSimplex 0 → ℝ, ContinuousOn δ (boxFamily p.1.1) ∧
      (∀ t ∈ boxFamily p.1.1, 0 < δ t) ∧ ∀ z ∈ p.1.2 β, ∀ a < k, δ z.1.1.2 ≤ z.1.1.1 a) :
    ∃ q : StableStrTuple F E n d m κ 1,
      (∀ β, ∃ δ : (Fin d → ℝ) × ExtSimplex 1 → ℝ, ContinuousOn δ (boxFamily q.1.1) ∧
        (∀ t ∈ boxFamily q.1.1, 0 < δ t) ∧ ∀ z ∈ q.1.2 β, ∀ a < k, δ z.1.1.2 ≤ z.1.1.1 a) ∧
      q.spatial (fun _ => 0) = p ∧ q.spatial (fun _ => 1) = frontTuple k p := by
  let c : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  let w : Fin (1 + 1) → ℝ := fun v => ((v : ℕ) : ℝ)
  obtain ⟨q, hqI, hqG⟩ := exists_radialMove k w (p.spatial c)
  have hface : ∀ v : Fin (0 + 1) → Fin (1 + 1), (q.spatial v).1 =
      (p.1.1, fun β => radialGraph k (w ∘ v) '' p.1.2 β) := fun v => by
    have hcv : c ∘ v = id := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    refine Prod.ext (funext fun i => ?_) (funext fun β => ?_)
    · show (q.1.1 i).spatial v = p.1.1 i
      rw [hqI]
      show ((p.1.1 i).spatial c).spatial v = _
      rw [← IntSimplex.spatial_comp, hcv, IntSimplex.spatial_id]
    · show GraphInf.map v ⁻¹' q.1.2 β = _
      rw [hqG, preimage_map_radialGraph]
      refine congrArg (radialGraph k (w ∘ v) '' ·) ?_
      ext z
      show GraphInf.map c (GraphInf.map v z) ∈ p.1.2 β ↔ z ∈ p.1.2 β
      rw [← GraphInf.map_comp, hcv, GraphInf.map_id]
  refine ⟨q, fun β => ?_, Subtype.ext ((hface _).trans (Prod.ext rfl (funext fun β => ?_))),
    Subtype.ext ((hface _).trans (Prod.ext rfl (funext fun β => ?_)))⟩
  · obtain ⟨δ, hc, hpos, hδ⟩ := hbound β
    have hmap : ∀ t ∈ boxFamily q.1.1, (t.1, ExtSimplex.map c t.2) ∈ boxFamily p.1.1 := by
      rw [hqI]
      exact fun t ht => ht
    refine ⟨fun t => min (δ (t.1, ExtSimplex.map c t.2)) 1, ?_,
      fun t ht => lt_min (hpos _ (hmap t ht)) one_pos, fun z hz a ha => ?_⟩
    · exact (hc.comp (continuous_fst.prodMk ((ExtSimplex.continuous_map c).comp
        continuous_snd)).continuousOn hmap).inf continuousOn_const
    · rw [hqG] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact radialShift_pos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ha
        (hδ _ hv a ha)
  · rw [show w ∘ (fun _ : Fin (0 + 1) => (0 : Fin (1 + 1))) = fun _ => 0 from
      funext fun i => by simp [w]]
    exact (Set.image_congr fun z _ => radialGraph_zero k z).trans (Set.image_id _)
  · rw [show w ∘ (fun _ : Fin (0 + 1) => (1 : Fin (1 + 1))) = fun _ => 1 from
      funext fun i => by simp [w]]
    rfl

end CobordismSingularities.Structured
