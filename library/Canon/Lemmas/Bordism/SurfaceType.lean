/-
The topological type of the components of a two-dimensional bordism: definitions, the boundary
circles, invariance, and the types of the elementary pieces.
-/
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.StandardModel

/-!
# Typed bordisms

A two-dimensional oriented bordism `W` is *typed* when each of its connected components is, as
a topological space, a compact orientable surface of finite type (`Surface.IsOfType`) whose
genus is the genus `BordismB.genus W c` read off the maps to the circle and whose number of
boundary circles is the number of circles of the two ends in it.

## Main definitions

* `BordismB.endCount W c`: the number of circles of the two ends of `W` in the component `c`.
* `BordismB.IsTyped W`: every component `c` of `W` has type `(genus W c, endCount W c, 0)`.

## Main results

* `BordismB.not_isPlanarAt_iff`, `BordismB.not_isPlanarAt_endCircles`,
  `BordismB.exists_endCircles_eq`, `BordismB.injective_endCircles`: the points of a
  two-dimensional bordism without a planar neighbourhood are the points of its end circles,
  which are embedded and pairwise disjoint.
* `BordismB.card_connectedComponents_not_isPlanarAt_fibre`, `BordismB.endCount_eq_of_isOfType`:
  the number of boundary circles in the type of a component is its number of end circles;
  `BordismB.IsTyped.of_exists`: so a bordism is typed as soon as each component has some type
  with the right genus.
* `BordismB.IsTyped.of_equiv`: equivalent bordisms are typed together.
* `BordismB.isTyped_ofDiffeo`: mapping cylinders are typed, their components are annuli.
* `BordismB.isOfType_disc`, `BordismB.isOfType_cap`, `BordismB.isOfType_pants`,
  `BordismB.isOfType_copants`: the disc has type `(0, 1, 0)` and the pair of pants `(0, 3, 0)`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 1}

/-- The number of circles of the two ends of a two-dimensional bordism in the component `c`. -/
def endCount (W : BordismB M N) (c : ConnectedComponents W.carrier) : ℕ :=
  Nat.card {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
    ConnectedComponents.mk (endCircles W e 1) = c}

/-- Every component of the two-dimensional bordism `W` is a compact orientable surface of finite
type: of genus `BordismB.genus W c`, with one boundary circle for each end circle in it. -/
def IsTyped (W : BordismB M N) : Prop :=
  ∀ c : ConnectedComponents W.carrier,
    Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) (genus W c)
      (endCount W c) 0

/-! ### The boundary circles -/

/-- The points of a two-dimensional bordism without a planar neighbourhood are the points of its
boundary, the images of the two ends. -/
theorem not_isPlanarAt_iff (W : BordismB M N) (x : W.carrier) :
    ¬ Surface.IsPlanarAt x ↔
      (∃ a : M.carrier, x = Colouring.inMap W a) ∨ ∃ b : N.carrier, x = Colouring.outMap W b := by
  have h := Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (S := W.carrier)
    finrank_euclideanSpace_fin
  have hx : ¬ Surface.IsPlanarAt x ↔ x ∈ (𝓡∂ 2).boundary W.carrier := by
    rw [h]
    rfl
  rw [hx, W.boundary_eq, mem_union, mem_image_collar_zero_iff, mem_image_collar_zero_iff]
  rfl

/-- The points of the end circles of a two-dimensional bordism have no planar neighbourhood. -/
theorem not_isPlanarAt_endCircles (W : BordismB M N)
    (e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) (z : Circle) :
    ¬ Surface.IsPlanarAt (endCircles W e z) := by
  rw [not_isPlanarAt_iff]
  rcases e with i | j
  · exact Or.inl ⟨M.param i z, rfl⟩
  · exact Or.inr ⟨N.param j z, rfl⟩

/-- A point of a two-dimensional bordism without a planar neighbourhood lies on an end
circle. -/
theorem exists_endCircles_eq (W : BordismB M N) {x : W.carrier} (hx : ¬ Surface.IsPlanarAt x) :
    ∃ e z, endCircles W e z = x := by
  rcases (not_isPlanarAt_iff W x).1 hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := M.bijective_param.2 a
    exact ⟨Sum.inl i, z, rfl⟩
  · obtain ⟨⟨j, z⟩, rfl⟩ := N.bijective_param.2 b
    exact ⟨Sum.inr j, z, rfl⟩

/-- The end circles of a two-dimensional bordism are embedded and pairwise disjoint. -/
theorem injective_endCircles (W : BordismB M N) :
    Injective fun p : (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) × Circle =>
      endCircles W p.1 p.2 := by
  rintro ⟨i | j, z⟩ ⟨i' | j', z'⟩ h
  · have h1 : M.param i z = M.param i' z' := (Prod.ext_iff.1 (W.injective_inCollar h)).2
    have h2 := M.bijective_param.1 (a₁ := (i, z)) (a₂ := (i', z')) h1
    rw [Prod.ext_iff] at h2
    exact Prod.ext (congrArg Sum.inl h2.1) h2.2
  · exact absurd h (fun h' => W.disjoint_range.le_bot ⟨⟨_, h'⟩, ⟨_, rfl⟩⟩)
  · exact absurd h (fun h' => W.disjoint_range.le_bot ⟨⟨_, h'.symm⟩, ⟨_, rfl⟩⟩)
  · have h1 : N.param j z = N.param j' z' := (Prod.ext_iff.1 (W.injective_outCollar h)).2
    have h2 := N.bijective_param.1 (a₁ := (j, z)) (a₂ := (j', z')) h1
    rw [Prod.ext_iff] at h2
    exact Prod.ext (congrArg Sum.inr h2.1) h2.2

/-- The components of a bordism are open. -/
theorem isOpen_fibre (W : BordismB M N) (c : ConnectedComponents W.carrier) :
    IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isOpen_connectedComponent

/-- Planarity at a point of a component of a bordism may be tested in the bordism. -/
theorem isPlanarAt_fibre_iff (W : BordismB M N) (c : ConnectedComponents W.carrier)
    (x : ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier)) :
    Surface.IsPlanarAt x ↔ Surface.IsPlanarAt (x : W.carrier) :=
  (Surface.isPlanarAt_subtype_iff (W.isOpen_fibre c)).symm

/-- All the points of an end circle of a bordism lie in one component. -/
theorem mk_endCircles (W : BordismB M N)
    (e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) (z : Circle) :
    ConnectedComponents.mk (endCircles W e z) = ConnectedComponents.mk (endCircles W e 1) := by
  rcases e with i | j
  · rw [mk_endCircles_inl, mk_endCircles_inl]
  · rw [mk_endCircles_inr, mk_endCircles_inr]

/-- In a component of a two-dimensional bordism, the subspace of the points without a planar
neighbourhood has one connected component for each end circle in the component. -/
theorem card_connectedComponents_not_isPlanarAt_fibre (W : BordismB M N)
    (c : ConnectedComponents W.carrier) :
    Nat.card (ConnectedComponents
      {x : ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) // ¬ Surface.IsPlanarAt x}) =
      endCount W c := by
  have := Circle.connectedSpace
  set ι := {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
    ConnectedComponents.mk (endCircles W e 1) = c} with hι
  let f : ι → Circle → ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) := fun i z =>
    ⟨endCircles W i.1 z, (mk_endCircles W i.1 z).trans i.2⟩
  have hf : ∀ i, Continuous (f i) := fun i => (endCircles W i.1).continuous.subtype_mk _
  have hC : ∀ i, IsConnected (range (f i)) := fun i => isConnected_range (hf i)
  have hCcl : ∀ i, IsClosed (range (f i)) := fun i => (isCompact_range (hf i)).isClosed
  have hCd : Pairwise (Disjoint on fun i => range (f i)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have h1 : endCircles W j.1 z' = endCircles W i.1 z := congrArg Subtype.val hz'
    have h2 := W.injective_endCircles (a₁ := (j.1, z')) (a₂ := (i.1, z)) h1
    exact hij (Subtype.ext (Prod.ext_iff.1 h2).1.symm)
  have hU : (⋃ i, range (f i)) = {x | ¬ Surface.IsPlanarAt x} := by
    ext x
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨i, z, rfl⟩
      rw [isPlanarAt_fibre_iff]
      exact W.not_isPlanarAt_endCircles i.1 z
    · intro hx
      rw [isPlanarAt_fibre_iff] at hx
      obtain ⟨e, z, hez⟩ := W.exists_endCircles_eq hx
      have he : ConnectedComponents.mk (endCircles W e 1) = c := by
        rw [← mk_endCircles W e z, hez]
        exact x.2
      exact ⟨⟨e, he⟩, z, Subtype.ext hez⟩
  have key := FinitePieces.card_connectedComponents hC hCcl hCd
  rw [hU] at key
  exact key

/-- **The number of boundary circles.**  If a component of a two-dimensional bordism has type
`(g, n, 0)`, then `n` is the number of end circles in it. -/
theorem endCount_eq_of_isOfType (W : BordismB M N) (c : ConnectedComponents W.carrier) {g n : ℕ}
    (h : Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) g n 0) :
    n = endCount W c := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  rw [← card_connectedComponents_not_isPlanarAt_fibre W c]
  have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
    Surface.StandardModel.exists_chart g x
  exact (Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph (M := Surface.standard g)
    D (P : Set (Surface.standard g)) hM (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e).symm

/-- A bordism is typed as soon as each component has a type of the right genus with some number
of boundary circles. -/
theorem IsTyped.of_exists {W : BordismB M N}
    (h : ∀ c : ConnectedComponents W.carrier, ∃ n,
      Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) (genus W c) n 0) :
    IsTyped W := fun c => by
  obtain ⟨n, hn⟩ := h c
  rwa [← endCount_eq_of_isOfType W c hn]

/-! ### Invariance -/

/-- A bordism equivalent to a typed bordism is typed. -/
theorem IsTyped.of_equiv {W W' : BordismB M N} (h : W.Equiv W') (hW : IsTyped W) : IsTyped W' := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  refine IsTyped.of_exists fun c' => ?_
  obtain ⟨c, rfl⟩ := ψ.connectedComponentsEquiv.surjective c'
  refine ⟨endCount W c, ?_⟩
  rw [genus_homeomorph ψ hin hout c]
  refine (hW c).of_homeomorph (ψ.subtype fun x => ?_)
  show ConnectedComponents.mk x = c ↔
    ConnectedComponents.mk (ψ x) = ψ.connectedComponentsEquiv c
  rw [← Homeomorph.connectedComponentsEquiv_mk, ψ.connectedComponentsEquiv.apply_eq_iff_eq]

/-! ### The pieces -/

/-- A component of a Hausdorff space homeomorphic to the product of the unit interval with a
closed one-manifold is homeomorphic to the product of the circle with the unit interval. -/
theorem nonempty_homeomorph_fibre_of_homeomorph_prod {X : Type*} [TopologicalSpace X]
    [T2Space X] (M : ClosedOrientedManifold 1) (Φ : X ≃ₜ unitInterval × M.carrier)
    (c : ConnectedComponents X) :
    Nonempty (↥(ConnectedComponents.mk ⁻¹' {c} : Set X) ≃ₜ Circle × unitInterval) := by
  have := Circle.connectedSpace
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  set i : ConnectedComponents M.carrier := ConnectedComponents.mk (Φ w).2 with hi
  have hφ := M.isParam_param i
  set F : Circle × unitInterval → X := fun q => Φ.symm (q.2, M.param i q.1) with hF
  have hFc : Continuous F :=
    Φ.symm.continuous.comp (continuous_snd.prodMk ((M.param i).continuous.comp continuous_fst))
  have hΦF : ∀ q, Φ (F q) = (q.2, M.param i q.1) := fun q => Φ.apply_symm_apply _
  have hFi : Injective F := by
    intro q q' h
    have h2 : (q.2, M.param i q.1) = (q'.2, M.param i q'.1) := by rw [← hΦF, ← hΦF, h]
    exact Prod.ext (hφ.injective (Prod.ext_iff.1 h2).2) (Prod.ext_iff.1 h2).1
  have hw : w ∈ range F := by
    have hx : (Φ w).2 ∈ range (M.param i) := by
      rw [hφ.range_eq]
      rfl
    obtain ⟨z, hz⟩ := hx
    refine ⟨(z, (Φ w).1), ?_⟩
    show Φ.symm ((Φ w).1, M.param i z) = w
    rw [hz]
    exact Φ.symm_apply_apply w
  have hmem : ∀ q, F q ∈ (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk w} : Set X) := by
    intro q
    rw [connectedComponents_preimage_singleton]
    exact (isPreconnected_range hFc).subset_connectedComponent hw (mem_range_self q)
  have hsurj : ∀ x : X, ConnectedComponents.mk x = ConnectedComponents.mk w → x ∈ range F := by
    intro x hx
    have hp : Continuous fun y : X => (Φ y).2 := continuous_snd.comp Φ.continuous
    have h2 : ConnectedComponents.mk (Φ x).2 = i := congrArg hp.connectedComponentsMap hx
    have hx' : (Φ x).2 ∈ range (M.param i) := by
      rw [hφ.range_eq]
      exact h2
    obtain ⟨z, hz⟩ := hx'
    refine ⟨(z, (Φ x).1), ?_⟩
    show Φ.symm ((Φ x).1, M.param i z) = x
    rw [hz]
    exact Φ.symm_apply_apply x
  let G : Circle × unitInterval →
      ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk w} : Set X) := fun q => ⟨F q, hmem q⟩
  have hGc : Continuous G := hFc.subtype_mk _
  have hGb : Bijective G := by
    refine ⟨fun q q' h => hFi (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨q, hq⟩ := hsurj x.1 x.2
    exact ⟨q, Subtype.ext hq⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb) hGc).symm⟩

/-- Mapping cylinders are typed: their components are annuli. -/
theorem isTyped_ofDiffeo (ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hψ : M.orientation.Preserves N.orientation ψ) : IsTyped (ofDiffeo ψ hψ) := by
  refine IsTyped.of_exists fun c => ⟨2, ?_⟩
  obtain ⟨e⟩ := nonempty_homeomorph_fibre_of_homeomorph_prod (X := (cylinder M).carrier) M
    (cylinderDiffeomorph M).toHomeomorph c
  rw [genus_ofDiffeo]
  exact Surface.isOfType_cylinder.of_homeomorph e.symm

/-- The disc is a surface of genus zero with one boundary circle. -/
theorem isOfType_disc : Surface.IsOfType disc.carrier 0 1 0 := by
  obtain ⟨ι, hι⟩ := disc_spec
  exact Surface.isOfType_closedBall_complex.of_homeomorph
    (hι.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.2.1)).symm

/-- The cap is a surface of genus zero with one boundary circle. -/
theorem isOfType_cap : Surface.IsOfType cap.carrier 0 1 0 :=
  isOfType_disc

/-- The closed unit disc of the complex plane minus the open discs of radius `1 / 12` about
the points `-1 / 4` and `1 / 4` is a surface of genus zero with three boundary circles. -/
theorem isOfType_pantsRegion :
    Surface.IsOfType ↥{z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} 0 3 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hL
  set a : Fin 2 → ℂ := ![-1 / 4, 1 / 4] with ha
  have hnorm : ∀ i, ‖a i‖ = 1 / 4 := fun i => by
    fin_cases i <;> norm_num [ha]
  have hsub : ∀ i, Metric.closedBall (L (a i)) (1 / 12) ⊆ Metric.ball 0 1 := fun i => by
    refine Metric.closedBall_subset_ball' ?_
    rw [dist_zero_right, L.norm_map, hnorm]
    norm_num
  have hdisj : Pairwise fun i j : Fin 2 => Disjoint (Metric.closedBall (L (a i)) (1 / 12))
      (Metric.closedBall (L (a j)) (1 / 12)) := by
    intro i j hij
    refine Metric.closedBall_disjoint_closedBall ?_
    rw [L.dist_map, dist_eq_norm]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · norm_num [ha]
    · norm_num [ha]
    · exact (hij rfl).elim
  have h := Surface.isOfType_closedBall_diff_balls (k := 2) (fun i => L (a i))
    (fun _ => 1 / 12) (fun _ => by norm_num) hsub hdisj
  refine h.of_homeomorph (L.toHomeomorph.subtype fun z => ?_).symm
  show (‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖) ↔
    L z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, Metric.ball (L (a i)) (1 / 12)
  simp only [mem_sdiff, Metric.mem_closedBall, mem_iUnion, Metric.mem_ball, L.dist_map,
    not_exists, not_lt, Fin.forall_fin_two, dist_eq_norm]
  have e0 : z - a 0 = z + 1 / 4 := by
    simp only [ha, Matrix.cons_val_zero]
    ring
  have e1 : z - a 1 = z - 1 / 4 := by
    simp only [ha, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [e0, e1, sub_zero, L.norm_map]

/-- The pair of pants is a surface of genus zero with three boundary circles. -/
theorem isOfType_pants : Surface.IsOfType pants.carrier 0 3 0 := by
  obtain ⟨ι, hι⟩ := pants_spec
  exact isOfType_pantsRegion.of_homeomorph
    (hι.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.2.1)).symm

/-- The reversed pair of pants is a surface of genus zero with three boundary circles. -/
theorem isOfType_copants : Surface.IsOfType copants.carrier 0 3 0 :=
  isOfType_pants

end BordismB
