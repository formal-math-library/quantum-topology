/-
The glued space placed among the weights on the vertices of its second subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RealisationSpace
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TwoThree
import Canon.Lemmas.Topology.TetrahedralGluing.DualSpine
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue

/-!
# The dual spine realised in the second subdivision

A point of a tetrahedron has weights at the vertices of the second subdivision, linear in its
coordinates where their order and that of its centred coordinates are fixed.  This puts the glued
space onto the polyhedron of the second subdivision, the vertices onto the original vertices and
the butterflies onto the dual spine.

## Main results

* `TetrahedralGluing.isSpineRealisation_secondWeights`: the realisation of the dual spine.
* `TetrahedralGluing.range_secondWeights`, `TetrahedralGluing.image_secondWeights_vertices`.
-/

open Equiv Set
open Canon Canon.BarycentricChamber

noncomputable section

namespace TetrahedralGluing

/-- Centred coordinates as a linear map. -/
def toCentredLinear : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun := toCentred
  map_add' y z := by funext j; fin_cases j <;> simp [toCentred] <;> ring
  map_smul' c y := by funext j; fin_cases j <;> simp [toCentred] <;> ring

/-- The cells with labels off `0` are those before it. -/
theorem zero_mem_cellLabels_iff : ∀ (p : Perm (Fin 4)) (i : Fin 4),
    (0 : Fin 4) ∈ cellLabels p i ↔ p.symm 0 ≤ i := by
  decide +kernel

/-- Sorted coordinates vanish from a place on exactly when the weights at the centres do. -/
theorem toCentred_eq_zero_from_iff {z : Fin 4 → ℝ} (hz : Antitone z) (h3 : 0 ≤ z 3) (p : Fin 4) :
    (∀ j, p ≤ j → toCentred z j = 0) ↔ z p = 0 := by
  have h01 : z 1 ≤ z 0 := hz (by decide)
  have h12 : z 2 ≤ z 1 := hz (by decide)
  have h23 : z 3 ≤ z 2 := hz (by decide)
  constructor
  · intro h
    have e := congrFun (ofCentred_toCentred z) p
    rw [← e]
    have a1 := h 1
    have a2 := h 2
    have a3 := h 3
    fin_cases p <;> simp_all [ofCentred] <;> linarith
  · intro h j hj
    fin_cases p <;> fin_cases j <;> simp [toCentred] at h hj ⊢ <;> linarith

variable {σ : Type} (K : TetrahedralGluing σ)
  [DecidableEq (secondSubdivision K).Vertices]

/-- The weights of a point at the vertices of the second subdivision. -/
def secondWeights : K.space → (secondSubdivision K).Vertices → ℝ := fun p =>
  Quot.lift (subdivision K).vertexWeights
    (fun _ _ h => (subdivision K).vertexWeights_eq_of_glued h)
    ((subdivision K).orderMap (K.orderMap p))

/-- The weights in a chamber of coordinates, as a linear map. -/
def chamberWeights (x : (σ × Perm (Fin 4)) × Perm (Fin 4)) :
    (Fin 4 → ℝ) →L[ℝ] (secondSubdivision K).Vertices → ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.pi fun v => ∑ i : Fin 4,
        if (secondSubdivision K).cornerVertex (x, i) = v then LinearMap.proj i else 0) ∘ₗ
      toCentredLinear ∘ₗ LinearMap.funLeft ℝ ℝ x.2 ∘ₗ toCentredLinear ∘ₗ
        LinearMap.funLeft ℝ ℝ x.1.2)

/-- The values of the weights in a chamber. -/
theorem chamberWeights_apply (x : (σ × Perm (Fin 4)) × Perm (Fin 4)) (y : Fin 4 → ℝ)
    (v : (secondSubdivision K).Vertices) :
    K.chamberWeights x y v = ∑ i, if (secondSubdivision K).cornerVertex (x, i) = v
      then toCentred (toCentred (y ∘ x.1.2) ∘ x.2) i else 0 := by
  simp only [chamberWeights, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- The point of the second subdivision in a chamber of coordinates. -/
theorem secondWeights_mk (t : σ) (y : stdSimplex ℝ (Fin 4)) {π ρ : Perm (Fin 4)}
    (hπ : Antitone ((y : Fin 4 → ℝ) ∘ π))
    (hρ : Antitone (toCentred ((y : Fin 4 → ℝ) ∘ π) ∘ ρ)) :
    K.secondWeights (Quot.mk _ ⟨t, y⟩) = K.chamberWeights ((t, π), ρ) y := by
  funext v
  rw [secondWeights, K.orderMap_mk ⟨t, y⟩ hπ, orderPoint,
    (subdivision K).orderMap_mk _ hρ, orderPoint, chamberWeights_apply]
  rfl

/-- The chamber of a point. -/
theorem exists_chamber (y : Fin 4 → ℝ) :
    ∃ π ρ : Perm (Fin 4), Antitone (y ∘ π) ∧ Antitone (toCentred (y ∘ π) ∘ ρ) :=
  let ⟨π, hπ⟩ := exists_antitone y
  let ⟨ρ, hρ⟩ := exists_antitone (toCentred (y ∘ π))
  ⟨π, ρ, hπ, hρ⟩

/-- The weights are injective. -/
theorem injective_secondWeights : Function.Injective K.secondWeights := by
  intro p q h
  apply (Function.LeftInverse.injective K.flagMap_orderMap)
  apply (Function.LeftInverse.injective (subdivision K).flagMap_orderMap)
  obtain ⟨a, ha⟩ := Quot.exists_rep ((subdivision K).orderMap (K.orderMap p))
  obtain ⟨b, hb⟩ := Quot.exists_rep ((subdivision K).orderMap (K.orderMap q))
  rw [secondWeights, secondWeights, ← ha, ← hb] at h
  rw [← ha, ← hb]
  exact (subdivision K).eq_of_vertexWeights_eq (fun _ => rfl) h

section Range

variable [Fintype (secondSubdivision K).Vertices]

/-- The weights fill the polyhedron of the second subdivision. -/
theorem range_secondWeights :
    range K.secondWeights = (SpineModels.realise
      (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space := by
  rw [← (subdivision K).range_vertexWeights fun _ => rfl,
    show K.secondWeights = Quot.lift (subdivision K).vertexWeights
      (fun _ _ h => (subdivision K).vertexWeights_eq_of_glued h) ∘
        ((subdivision K).orderMap ∘ K.orderMap) from rfl, range_comp,
    (Function.Surjective.comp (Function.RightInverse.surjective (subdivision K).orderMap_flagMap)
      (Function.RightInverse.surjective K.orderMap_flagMap)).range_eq, image_univ, range_quot_lift]

end Range

/-- A vertex goes to the unit vector of its name. -/
theorem secondWeights_vertex (t : σ) (π ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) :
    K.secondWeights (K.vertex t (π 0)) =
      SpineModels.corner ((secondSubdivision K).cornerVertex (((t, π), ρ), 0)) := by
  have e : ∀ q : Perm (Fin 4), (Pi.single (q 0) 1 : Fin 4 → ℝ) ∘ q = Pi.single 0 1 := fun q =>
    funext fun j => by simp [Pi.single_apply]
  have ea : Antitone (Pi.single 0 1 : Fin 4 → ℝ) := Fin.antitone_iff_succ_le.2 fun j => by
    fin_cases j <;> simp
  have ec : toCentred (Pi.single 0 1) = Pi.single 0 1 := by
    funext j; fin_cases j <;> simp [toCentred]
  have er : (Pi.single 0 1 : Fin 4 → ℝ) ∘ ρ = Pi.single 0 1 := by
    have := e ρ
    rwa [hρ] at this
  have key : toCentred (toCentred ((Pi.single (π 0) 1 : Fin 4 → ℝ) ∘ π) ∘ ρ) = Pi.single 0 1 := by
    rw [e π, ec, er, ec]
  rw [vertex, K.secondWeights_mk t _ (π := π) (ρ := ρ)
    (show Antitone ((Pi.single (π 0) 1 : Fin 4 → ℝ) ∘ π) by rw [e π]; exact ea)
    (show Antitone (toCentred ((Pi.single (π 0) 1 : Fin 4 → ℝ) ∘ π) ∘ ρ) by
      rw [e π, ec, er]; exact ea)]
  funext v
  rw [chamberWeights_apply]
  show (∑ i, if (secondSubdivision K).cornerVertex (((t, π), ρ), i) = v
    then toCentred (toCentred ((Pi.single (π 0) 1 : Fin 4 → ℝ) ∘ π) ∘ ρ) i else 0) = _
  rw [key]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp [SpineModels.corner, Pi.single_apply, eq_comm]

/-- The vertices go onto the original vertices. -/
theorem image_secondWeights_vertices :
    K.secondWeights '' range (fun x : σ × Fin 4 => K.vertex x.1 x.2) =
      SpineModels.corner '' K.originalVertices := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨t, a⟩, rfl⟩, rfl⟩
    refine ⟨(secondSubdivision K).cornerVertex (((t, swap 0 a), 1), 0),
      ⟨(((t, swap 0 a), 1), 0), ⟨rfl, rfl, trivial⟩, rfl⟩, ?_⟩
    have h := K.secondWeights_vertex t (swap 0 a) 1 rfl
    rw [swap_apply_left] at h
    exact h.symm
  · rintro _ ⟨v, ⟨⟨⟨⟨t, π⟩, ρ⟩, i⟩, ⟨hi, hρ, -⟩, hc⟩, rfl⟩
    simp only at hi hρ
    subst hi
    refine ⟨_, ⟨(t, π 0), rfl⟩, (K.secondWeights_vertex t π ρ hρ).trans ?_⟩
    exact congrArg SpineModels.corner (Subtype.ext hc)

/-- A point of a butterfly has its two largest coordinates equal. -/
theorem isSpinePoint_iff {y : Fin 4 → ℝ} {π : Perm (Fin 4)} (hπ : Antitone (y ∘ π)) :
    IsSpinePoint y ↔ toCentred (y ∘ π) 0 = 0 := by
  have hle : ∀ c, y c ≤ y (π 0) := fun c => by
    simpa using hπ (Fin.zero_le (π.symm c))
  have h10 : y (π 1) ≤ y (π 0) := hle _
  simp only [toCentred, Function.comp_apply, Matrix.cons_val_zero, sub_eq_zero]
  constructor
  · rintro ⟨a, b, hab, he, hmax⟩
    have : ∀ c, c ≠ π 0 → y c ≤ y (π 1) := fun c hc => by
      have hne : π.symm c ≠ 0 := fun h => hc (by rw [← h, apply_symm_apply])
      simpa using hπ (show (1 : Fin 4) ≤ π.symm c by omega)
    rcases eq_or_ne a (π 0) with rfl | ha
    · exact le_antisymm (he.trans_le (this b hab.symm)) h10
    · exact le_antisymm ((hmax _).trans (this a ha)) h10
  · exact fun h => ⟨π 0, π 1, π.injective.ne (by decide), h, hle⟩

variable [Fintype (secondSubdivision K).Vertices]

/-- The weights of a point lie in the dual spine exactly on the butterflies. -/
theorem secondWeights_mem_dualSpineComplex_iff (p : K.space) :
    K.secondWeights p ∈ K.dualSpineComplex.space ↔ p ∈ K.spineSet := by
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_chamber (y : Fin 4 → ℝ)
  rw [K.mk_mem_spineSet_iff, isSpinePoint_iff hπ, K.mem_space_dualSpineComplex_iff,
    and_iff_right (K.range_secondWeights ▸ mem_range_self _), K.secondWeights_mk t y hπ hρ]
  set z := toCentred ((y : Fin 4 → ℝ) ∘ π)
  set w := toCentred (z ∘ ρ) with hw
  have hz : z ∈ stdSimplex ℝ (Fin 4) := toCentred_mem (isSorted_comp_perm y π hπ)
  have hzero := toCentred_eq_zero_from_iff hρ (hz.1 _) (ρ.symm 0)
  simp only [Function.comp_apply, apply_symm_apply] at hzero
  rw [← hzero]
  have hval : ∀ i, K.chamberWeights ((t, π), ρ) y
      ((secondSubdivision K).cornerVertex (((t, π), ρ), i)) = w i := fun i => by
    rw [chamberWeights_apply, Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj
      ((subdivision K).cellLabels_eq (fun _ => rfl)
        ((subdivision K).cornerVertex_eq_iff.1 h)).1) (by simp), if_pos rfl]
  constructor
  · intro h j hj
    by_contra hne
    obtain ⟨x', j', hj', he⟩ := h _ ((hval j).trans_ne hne)
    obtain ⟨rfl, hcl⟩ := (subdivision K).cellLabels_eq (fun _ => rfl)
      ((subdivision K).cornerVertex_eq_iff.1 he)
    have h0 : (0 : Fin 4) ∈ cellLabels x'.2 j' :=
      hcl ▸ (zero_mem_cellLabels_iff ρ j').2 hj
    exact absurd ((zero_mem_cellLabels_iff _ _).1 h0) hj'.not_ge
  · intro h v hv
    rw [chamberWeights_apply] at hv
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [ite_ne_right_iff] at hi
    exact ⟨((t, π), ρ), i, lt_of_not_ge fun hle => hi.2 (h i hle), hi.1⟩

/-- On each tetrahedron the weights are piecewise affine. -/
theorem isPiecewiseAffineOn_secondWeights (t : σ) :
    IsPiecewiseAffineOn (fun y => K.secondWeights (K.pointIn t y)) (stdSimplex ℝ (Fin 4)) := by
  let C : Perm (Fin 4) × Perm (Fin 4) → Set (Fin 4 → ℝ) := fun q =>
    {y | Antitone (y ∘ q.1)} ∩ (fun y => toCentredLinear (y ∘ q.1)) ⁻¹' {z | Antitone (z ∘ q.2)}
  have hclosed : ∀ π : Perm (Fin 4), IsClosed {y : Fin 4 → ℝ | Antitone (y ∘ π)} := fun π => by
    simp only [antitone_iff_forall_lt, Set.ofPred_forall, Function.comp_apply]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  have hlin : ∀ π : Perm (Fin 4), Continuous fun y : Fin 4 → ℝ => toCentredLinear (y ∘ π) :=
    fun π => toCentredLinear.continuous_of_finiteDimensional.comp
      (continuous_pi fun j => continuous_apply (π j))
  refine isPiecewiseAffineOn_of_finite_cover (s := C)
    (fun q => (hclosed q.1).inter ((hclosed q.2).preimage (hlin q.1))) (fun y _ => ?_) fun q => ?_
  · obtain ⟨π, ρ, hπ, hρ⟩ := exists_chamber y
    exact mem_iUnion.2 ⟨(π, ρ), hπ, hρ⟩
  · refine (isPiecewiseAffineOn_continuousAffineMap
      (K.chamberWeights ((t, q.1), q.2)).toContinuousAffineMap _).congr fun y hy => ?_
    show K.secondWeights (K.pointIn t y) = _
    rw [K.pointIn_of_mem t hy.1]
    exact K.secondWeights_mk t ⟨y, hy.1⟩ hy.2.1 hy.2.2

/-- The weights are continuous on the glued space. -/
theorem continuous_secondWeights : Continuous K.secondWeights := by
  refine isQuotientMap_quot_mk.continuous_iff.2 (continuous_sigma fun t => ?_)
  refine ((K.isPiecewiseAffineOn_secondWeights t).1.comp_continuous continuous_subtype_val
    fun y => y.2).congr fun y => ?_
  exact congrArg K.secondWeights (K.pointIn_of_mem t y.2)

/-- The weights realise the dual spine. -/
theorem isSpineRealisation_secondWeights :
    K.IsSpineRealisation K.secondWeights K.dualSpineComplex where
  injOn := K.injective_secondWeights.injOn
  isPiecewiseAffineOn t := (K.isPiecewiseAffineOn_secondWeights t).mono fun _ hy => hy.1
  image_eq := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (K.secondWeights_mem_dualSpineComplex_iff p).2 hp
    · obtain ⟨p, rfl⟩ : z ∈ range K.secondWeights :=
        K.range_secondWeights.symm.subset ((K.mem_space_dualSpineComplex_iff).1 hz).1
      exact ⟨p, (K.secondWeights_mem_dualSpineComplex_iff p).1 hz, rfl⟩

end TetrahedralGluing
