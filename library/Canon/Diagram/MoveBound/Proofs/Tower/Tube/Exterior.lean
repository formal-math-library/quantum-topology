/-
Homeomorphisms of space from maps between exteriors of tubes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ShiftMaps
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.TubeSet

/-!
# Exteriors of tubes

Two tubes over the same edges are given, and a fixed set `F` with bounded complement near which
they agree.  A piecewise affine bijection between the exteriors of the open tubes and `F` that
agrees on the frontier with the standard map, which keeps the parameters of the tube and fixes
everything else, extends by the standard map to a homeomorphism of space with bounded support and
boundedly many pieces.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.tubeExterior`: what is left off the open tube and `F`.
* `LowDimensionalTopology.Tower.Tube.AgreesOff`: the tubes agree near `F`.
* `LowDimensionalTopology.Tower.Tube.standardMap`: the standard map.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_homeomorph_of_exterior`.
-/

open Set Reidemeister Bornology

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} {next : ι → ι} {v v' : ι → EuclideanSpace ℝ (Fin 3)}
  {o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- What is left off the open tube and the fixed set `F`. -/
def tubeExterior (F : Set (EuclideanSpace ℝ (Fin 3))) (next : ι → ι)
    (v : ι → EuclideanSpace ℝ (Fin 3)) (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (openTube next v o ε ∪ F)ᶜ

/-- Corresponding points of the tubes are both off the closure of `F` or equal. -/
def AgreesOff (F : Set (EuclideanSpace ℝ (Fin 3))) (next : ι → ι)
    (v v' : ι → EuclideanSpace ℝ (Fin 3)) (o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (ε : ℝ) : Prop :=
  ∀ a, ∀ p ∈ PrismParam, (tubePoint next v o ε a p ∉ closure F ∧
    tubePoint next v' o' ε a p ∉ closure F) ∨
      tubePoint next v o ε a p = tubePoint next v' o' ε a p

/-- Agreement is symmetric. -/
theorem AgreesOff.symm (h : AgreesOff F next v v' o o' ε) : AgreesOff F next v' v o' o ε :=
  fun a p hp => (h a p hp).imp And.symm Eq.symm

open Classical in
/-- The standard map: the parameters are kept on the tube, and everything else is fixed. -/
def standardMap (next : ι → ι) (v v' : ι → EuclideanSpace ℝ (Fin 3))
    (o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if x ∈ tubeSet next v o ε then tubeMap next v v' o o' ε x else x

/-- The standard map on the tube. -/
theorem standardMap_tubePoint (htube : IsEmbeddedTube next v o ε) (a : ι) {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ PrismParam) :
    standardMap next v v' o o' ε (tubePoint next v o ε a p) = tubePoint next v' o' ε a p := by
  have h : tubePoint next v o ε a p ∈ tubeSet next v o ε := mem_iUnion.2 ⟨a, p, hp, rfl⟩
  rw [standardMap, if_pos h, tubeMap_tubePoint htube a hp]

/-- The standard map fixes the closure of `F`. -/
theorem standardMap_of_mem_closure (htube : IsEmbeddedTube next v o ε)
    (hoff : AgreesOff F next v v' o o' ε) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closure F) :
    standardMap next v v' o o' ε x = x := by
  by_cases h : x ∈ tubeSet next v o ε
  · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 h
    rcases hoff a p hp with ⟨h1, -⟩ | h1
    · exact absurd hx h1
    · rw [standardMap_tubePoint htube a hp, h1]
  · rw [standardMap, if_neg h]

/-- Off the exterior the standard map lands off the other exterior and is undone by the standard
map back. -/
theorem standardMap_mem_compl (htube : IsEmbeddedTube next v o ε)
    (htube' : IsEmbeddedTube next v' o' ε) (hoff : AgreesOff F next v v' o o' ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tubeExterior F next v o ε) :
    standardMap next v v' o o' ε x ∉ tubeExterior F next v' o' ε ∧
      standardMap next v' v o' o ε (standardMap next v v' o o' ε x) = x := by
  by_cases h : x ∈ openTube next v o ε
  · obtain ⟨a, p, ⟨hp, hsum⟩, rfl⟩ := mem_iUnion.1 h
    rw [standardMap_tubePoint htube a hp, standardMap_tubePoint htube' a hp]
    exact ⟨fun hM => hM (.inl ((mem_openTube_iff htube' hp).2 hsum)), rfl⟩
  · have hxF : x ∈ F := (not_not.1 hx).resolve_left h
    have hxi : x ∈ closure F := subset_closure hxF
    rw [standardMap_of_mem_closure htube hoff hxi, standardMap_of_mem_closure htube' hoff.symm hxi]
    exact ⟨fun hM => hM (.inr hxF), rfl⟩

/-- The standard map has boundedly many pieces. -/
theorem hasPieces_standardMap [Fintype ι] (htube : IsEmbeddedTube next v o ε)
    (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam) :
    HasPieces (Fintype.card ι * 81 + 1) (standardMap next v v' o o' ε) := by
  have h₁ : HasPiecesOn (Fintype.card ι * 81) (standardMap next v v' o o' ε)
      (tubeSet next v o ε) :=
    (hasPiecesOn_tubeMap htube hinj).congr fun x hx => by rw [standardMap, if_pos hx]
  have h₂ : HasPiecesOn 1 (standardMap next v v' o o' ε) (tubeSet next v o ε)ᶜ :=
    (hasPiecesOn_affine (AffineMap.id ℝ _) _).congr fun x hx => by
      rw [standardMap, if_neg hx]
      rfl
  have := h₁.union h₂
  rwa [union_compl_self] at this

/-- The standard map is continuous on the tube and the closure of `F`. -/
theorem continuousOn_standardMap [Finite ι] (htube : IsEmbeddedTube next v o ε)
    (hoff : AgreesOff F next v v' o o' ε) :
    ContinuousOn (standardMap next v v' o o' ε) (tubeSet next v o ε ∪ closure F) :=
  ((continuousOn_tubeMap (v' := v') (o' := o') htube).congr fun x hx => by
      rw [standardMap, if_pos hx]).union_of_isClosed
    (continuousOn_id.congr fun _ hx => standardMap_of_mem_closure htube hoff hx)
    isCompact_tubeSet.isClosed isClosed_closure

/-- The sides of the tube and the closure of `F` are in the frontier of the exterior. -/
theorem mem_frontier_tubeExterior {x : EuclideanSpace ℝ (Fin 3)}
    (hM : x ∈ tubeExterior F next v o ε)
    (hx : x ∈ tubeSet next v o ε ∪ closure F) :
    x ∈ frontier (tubeExterior F next v o ε) := by
  refine ⟨subset_closure hM, fun hi => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨y, hy, hy'⟩ :=
      mem_closure_iff.1 (tubeSet_subset_closure hx) _ isOpen_interior hi
    exact (interior_subset hy : y ∈ tubeExterior F next v o ε) (.inl hy')
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ isOpen_interior hi
    exact (interior_subset hy : y ∈ tubeExterior F next v o ε) (.inr hy')

/-- **A map between exteriors extends to space.** -/
theorem exists_homeomorph_of_exterior [Fintype ι]
    (hMc : IsClosed (tubeExterior F next v o ε)) (hFb : IsBounded Fᶜ)
    (htube : IsEmbeddedTube next v o ε) (htube' : IsEmbeddedTube next v' o' ε)
    (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam)
    (hoff : AgreesOff F next v v' o o' ε) {N : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : HasPiecesOn N f (tubeExterior F next v o ε))
    (hfc : ContinuousOn f (tubeExterior F next v o ε))
    (hfb : BijOn f (tubeExterior F next v o ε) (tubeExterior F next v' o' ε))
    (hfg : EqOn f (standardMap next v v' o o' ε) (frontier (tubeExterior F next v o ε))) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (N + (Fintype.card ι * 81 + 1)) h ∧ IsBounded {x | h x ≠ x} ∧
        ∀ a, ∀ p ∈ PrismParam, h (tubePoint next v o ε a p) = tubePoint next v' o' ε a p := by
  classical
  set M := tubeExterior F next v o ε
  set M' := tubeExterior F next v' o' ε
  set g := standardMap next v v' o o' ε
  set g' := standardMap next v' v o' o ε
  set Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => if x ∈ M then f x else g x
  have hg : ∀ x ∈ tubeSet next v o ε ∪ closure F, Φ x = g x := fun x hx => by
    simp only [Φ]
    split_ifs with h
    · exact hfg (mem_frontier_tubeExterior h hx)
    · rfl
  have hcont : Continuous Φ := by
    rw [← continuousOn_univ]
    refine ((hfc.congr fun x hx => if_pos hx).union_of_isClosed
      ((continuousOn_standardMap htube hoff).congr hg) hMc
      (isCompact_tubeSet.isClosed.union isClosed_closure)).mono fun x _ => ?_
    by_cases hx : x ∈ F
    · exact .inr (.inr (subset_closure hx))
    · by_cases h : x ∈ openTube next v o ε
      · exact .inr (.inl (openTube_subset_tubeSet h))
      · exact .inl fun h' => h'.elim h hx
  have hout : ∀ x, x ∉ M → Φ x = g x ∧ g x ∉ M' ∧ g' (g x) = x := fun x hx =>
    ⟨if_neg hx, standardMap_mem_compl htube htube' hoff hx⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
      · simp only [Φ, if_pos hx, if_pos hy] at hxy
        exact hfb.injOn hx hy hxy
      · obtain ⟨e, hM', -⟩ := hout y hy
        rw [e, show Φ x = f x from if_pos hx] at hxy
        exact absurd (hxy ▸ hfb.mapsTo hx) hM'
      · obtain ⟨e, hM', -⟩ := hout x hx
        rw [e, show Φ y = f y from if_pos hy] at hxy
        exact absurd (hxy ▸ hfb.mapsTo hy) hM'
      · rw [(hout x hx).1, (hout y hy).1] at hxy
        rw [← (hout x hx).2.2, hxy, (hout y hy).2.2]
    · by_cases hy : y ∈ M'
      · obtain ⟨x, hx, rfl⟩ := hfb.surjOn hy
        exact ⟨x, if_pos hx⟩
      · obtain ⟨hM, e⟩ := standardMap_mem_compl htube' htube hoff.symm hy
        exact ⟨g' y, (hout _ hM).1.trans e⟩
  obtain ⟨R, hR⟩ := hFb.exists_norm_le
  have hfix : ∀ x, x ∈ F → Φ x = x := fun x hx => by
    rw [hg x (.inr (subset_closure hx))]
    exact standardMap_of_mem_closure htube hoff (subset_closure hx)
  obtain ⟨h, hh⟩ := exists_homeomorph_of_id_near_infinity hcont hbij (R := R + 1)
    fun x hx => hfix x (by_contra fun hF => by linarith [hR x hF])
  refine ⟨h, ?_, hFb.subset fun x hx hF => ?_, fun a p hp => ?_⟩
  · rw [hh]
    have := (hf.congr (g := Φ) fun x hx => (if_pos hx).symm).union
      (((hasPieces_standardMap (v' := v') (o' := o') htube hinj).mono_set
        (subset_univ Mᶜ)).congr fun x hx => ((hout x hx).1).symm)
    rwa [union_compl_self] at this
  · exact hx (by rw [hh]; exact hfix x hF)
  · rw [hh, hg _ (.inl (mem_iUnion.2 ⟨a, p, hp, rfl⟩))]
    exact standardMap_tubePoint htube a hp

end LowDimensionalTopology.Tower.Tube
