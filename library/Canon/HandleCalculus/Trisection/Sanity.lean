/-
Tests for trisections of four-manifolds.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Trisection
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.DiagramOf
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.HandleCalculus.Trisection.Collapse
import Canon.Lemmas.HandleCalculus.Trisection.Connected
import Canon.Lemmas.HandleCalculus.Trisection.Invariants
import Canon.Lemmas.HandleCalculus.Trisection.OfDiagram
import Canon.Lemmas.HandleCalculus.Trisection.StabilisationChoices
import Canon.Lemmas.HandleCalculus.Trisection.StabilisationExistence
import Canon.Lemmas.HandleCalculus.Trisection.StabilisationParameters
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Models.HandleCalculus.SphereStabilisation

/-!
# Tests for trisections

* Example: the three sectors cut the 4-sphere into a trisection of genus zero, and the largest
  homogeneous coordinate cuts the complex projective plane into one of genus one, its least genus.
* Values: the Euler characteristic is `2 + g - k 0 - k 1 - k 2`; the second Betti number and the
  parameters are at most the genus; the faces of a piece are a Heegaard splitting of its boundary.
* Laws: a trisected manifold is compact and connected; the triple intersection is a nonempty
  connected set with a sector chart at each point; the interior of a piece meets no other piece,
  and its frontier consists of its two faces; the genus and the parameters are determined by the
  three sets.
* Non-examples: three copies of the whole manifold, a decomposition with an empty piece,
  any decomposition of `ℝ⁴`, wrong genus or parameters on the sphere.
* Values: the sector blocks, the closing of the half space and the inversion.
* Link: the pieces of a diagram of `X` form a trisection once their faces are smooth handlebodies.
* A stabilisation is an oriented connected sum with the 4-sphere, and the genus zero trisection
  of the sphere stabilises to those of genus one, of which there are three, changing the genus;
  no stabilisation has all parameters zero.  Every trisection has a stabilisation and none is its
  own.
* The piece `c` has free fundamental group of rank `k c` and the triple intersection is the surface
  of genus `g`; a stabilisation raises the genus and one parameter by one, and is determined up to
  orientation preserving diffeomorphisms by the summand.
* Link to diagrams: on the surface a stabilisation is the sum along two discs glued by `z ↦ z⁻¹`,
  each face is the sum of the faces, so discs of either summand away from the centre give discs of
  the sum; the standard summand exists over every trisection and its surface carries the diagram
  of genus one, two parallel curves and one which crosses both once.
-/

namespace HandleCalculus.TrisectionSanity

open Set Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

open Trisection.SphereTrisection (S4 piece)

/-- Example: the genus zero trisection of the 4-sphere. -/
theorem isTrisection_sphere : IsTrisection 0 0 piece :=
  SphereExample.isTrisection_piece

/-- Example: the complex projective plane has a trisection of genus one with all parameters zero.
The points of the piece `c` are those whose homogeneous coordinate `-c` is the largest. -/
theorem isTrisection_projectivePlane :
    ∃ T : Fin 3 → Set Kirby.ProjectivePlane, IsTrisection 1 0 T ∧
      ∀ c v, Kirby.ProjectivePlane.mk v ∈ T c ↔ ∀ l, ‖v.1 l‖ ≤ ‖v.1 (-c)‖ := by
  refine ⟨_, ProjectiveTrisection.isTrisection_piece, fun c v => forall_congr' fun l => ?_⟩
  rw [ProjectiveTrisection.weight_mk, ProjectiveTrisection.weight_mk,
    div_le_div_iff_of_pos_right (ProjectiveTrisection.sum_normSq_pos v), Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

section Invariants

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- Value: the Euler characteristic of a trisected manifold is `2 + g - k 0 - k 1 - k 2`. -/
theorem eulerCharacteristic_eq (h : IsTrisection g k T) :
    AlgebraicTopology.eulerCharacteristic M = 2 + g - k 0 - k 1 - k 2 :=
  h.eulerCharacteristic_eq

/-- Law: the second Betti number of a trisected manifold is at most the genus. -/
theorem bettiNumber_two_le_genus (h : IsTrisection g k T) :
    AlgebraicTopology.bettiNumber 2 M ≤ g :=
  h.bettiNumber_two_le

/-- Law: no parameter of a trisection exceeds the genus. -/
theorem parameter_le_genus (h : IsTrisection g k T) (c : Fin 3) : k c ≤ g :=
  h.parameter_le_genus c

/-- Law: the two faces of a piece are a Heegaard splitting of genus `g` of the boundary of the
piece, which is that of the boundary connected sum of `k c` copies of `S¹ × B³`. -/
theorem exists_isHeegaardSplitting (h : IsTrisection g k T) (c : Fin 3) :
    ∃ ε : frontier (Trisection.model (k c)) → M, IsEmbedding ε ∧
      range ε = T c ∩ (T (c + 1) ∪ T (c + 2)) ∧
      Manifold3.IsHeegaardSplitting g (ε ⁻¹' T (c + 1)) (ε ⁻¹' T (c + 2)) :=
  h.exists_isHeegaardSplitting c

end Invariants

/-- Law: the genus of every trisection of the complex projective plane is one more than the sum of
its parameters, so it has none of genus zero. -/
theorem genus_projectivePlane {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set Kirby.ProjectivePlane}
    (h : IsTrisection g k T) : g = k 0 + k 1 + k 2 + 1 := by
  have h' := h.eulerCharacteristic_eq
  rw [ProjectiveTrisection.isTrisection_piece.eulerCharacteristic_eq] at h'
  simp only [Pi.zero_apply] at h'
  omega

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g g' : ℕ} {k k' : Fin 3 → ℕ} {T T' : Fin 3 → Set M}

omit [T2Space M] in
/-- Law: at every point of the triple intersection the sets are the three sector blocks. -/
theorem exists_chart (h : IsTrisection g k T) {p : M} (hp : p ∈ ⋂ c, T c) :
    ∃ φ : EuclideanSpace ℝ (Fin 4) → M, IsTrisectionChart T φ ∧ φ 0 = p := by
  obtain ⟨f, -, -, himg, -, hcorner⟩ := h.piece 0
  obtain ⟨q, hq, rfl⟩ : p ∈ f '' Trisection.model (k 0) := himg ▸ mem_iInter.1 hp 0
  obtain ⟨a, φ, -, -, ha0, -, hφ, he⟩ := hcorner q hq hp
  refine ⟨φ, hφ, ?_⟩
  have e : cornerMap 0 0 = 0 := by
    ext i
    fin_cases i <;>
      simp [cornerMap, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have h0 := he 0 (by simp)
  rw [e, ha0] at h0
  exact h0.symm

omit [T2Space M] in
/-- Law: the triple intersection is nonempty and connected. -/
theorem isConnected_surface (h : IsTrisection g k T) : IsConnected (⋂ c, T c) := by
  obtain ⟨f, U, -, hsub, hf, -, -, -, hfr⟩ := h.inter 0
  rw [← hfr, Manifold3.frontier_smoothHandlebody]
  refine (Surface.StandardModel.isPathConnected_carrier g).isConnected.image f
    (hf.continuousOn.mono fun x hx => hsub ?_)
  rw [← Manifold3.frontier_smoothHandlebody] at hx
  exact (Manifold3.isClosed_smoothHandlebody g).frontier_subset hx

omit [T2Space M] in
/-- Law: a trisected manifold is compact. -/
theorem compactSpace_of_isTrisection (h : IsTrisection g k T) : CompactSpace M :=
  h.compactSpace

omit [T2Space M] in
/-- Law: a trisected manifold is connected. -/
theorem connectedSpace_of_isTrisection (h : IsTrisection g k T) : ConnectedSpace M :=
  h.connectedSpace

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- An injective continuous map on a compact set is a homeomorphism onto its image. -/
theorem nonempty_homeomorph_image {X : Type*} [TopologicalSpace X] {f : X → M} {K : Set X}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    Nonempty (K ≃ₜ f '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact ⟨((hf.domRestrict.isClosedEmbedding hi.injective).toIsEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (by rw [range_domRestrict]))⟩

/-- Models of homotopy equivalent handlebodies have equally many handles. -/
theorem rank_eq_of_homotopyEquiv {a b : ℕ}
    (e : ContinuousMap.HomotopyEquiv (Trisection.model a) (Trisection.model b)) : a = b := by
  obtain ⟨x, hx⟩ := Model.interior_model_nonempty a
  let x' : Trisection.model a := ⟨x, interior_subset hx⟩
  obtain ⟨u⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup a x'
  obtain ⟨v⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup b (e x')
  exact OneHandlebody.rank_unique
    ((u.symm.trans (FundamentalGroup.mulEquivOfHomotopyEquiv e x')).trans v)

/-- Law: the parameters of a trisection are determined by its three sets. -/
theorem parameters_unique (h : IsTrisection g k T) (h' : IsTrisection g' k' T) : k = k' := by
  funext c
  obtain ⟨f, hf, hi, he, -, -⟩ := h.piece c
  obtain ⟨f', hf', hi', he', -, -⟩ := h'.piece c
  obtain ⟨u⟩ := nonempty_homeomorph_image (Model.isCompact_model _) hf hi
  obtain ⟨v⟩ := nonempty_homeomorph_image (Model.isCompact_model _) hf' hi'
  exact rank_eq_of_homotopyEquiv
    ((u.trans ((Homeomorph.setCongr (he.trans he'.symm)).trans v.symm)).toHomotopyEquiv)

/-- Law: the genus of a trisection is determined by its three sets. -/
theorem genus_unique (h : IsTrisection g k T) (h' : IsTrisection g' k' T) : g = g' := by
  obtain ⟨f, U, -, hU, hf, -, hi, he, -⟩ := h.inter 0
  obtain ⟨f', U', -, hU', hf', -, hi', he', -⟩ := h'.inter 0
  obtain ⟨u⟩ := nonempty_homeomorph_image (Manifold3.isCompact_smoothHandlebody g)
    (hf.continuousOn.mono hU) hi
  obtain ⟨v⟩ := nonempty_homeomorph_image (Manifold3.isCompact_smoothHandlebody g')
    (hf'.continuousOn.mono hU') hi'
  exact rank_eq_of_homotopyEquiv (((OneHandlebody.homotopyEquiv g).trans
    (u.trans ((Homeomorph.setCongr (he.trans he'.symm)).trans v.symm)).toHomotopyEquiv).trans
      (OneHandlebody.homotopyEquiv g').symm)

/-- Law: the fundamental group of the piece `c` is free of rank `k c`. -/
theorem nonempty_mulEquiv_piece (h : IsTrisection g k T) (c : Fin 3) (x : T c) :
    Nonempty (FundamentalGroup (T c) x ≃* FreeGroup (Fin (k c))) :=
  h.nonempty_mulEquiv_piece c x

/-- Law: the triple intersection is the closed surface of genus `g`. -/
theorem nonempty_homeomorph_surface (h : IsTrisection g k T) :
    Nonempty (Surface.StandardModel.carrier g ≃ₜ ↥(⋂ c, T c)) :=
  h.nonempty_homeomorph_surface

/-- Law: a stabilisation that is a trisection has genus one more and one parameter one more. -/
theorem genus_parameters_of_isStabilisation {o : Manifold.Orientation (𝓡 4) M}
    (h : IsStabilisation o T T') (hT : IsTrisection g k T) (hT' : IsTrisection g' k' T') :
    g' = g + 1 ∧ ∃ i, k' = k + Pi.single i 1 :=
  h.genus_parameters_eq hT hT'

omit [T2Space M] in
/-- Law: an orientation preserving diffeomorphism carries a stabilisation to a stabilisation of
the same trisection. -/
theorem isStabilisation_image {o : Manifold.Orientation (𝓡 4) M} (h : IsStabilisation o T T')
    {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M} (hF : o.Preserves o F) :
    IsStabilisation o T fun c => F '' T' c :=
  h.image_target hF

/-- Law: the point, the balls and the gluing maps of a stabilisation do not matter.  A
stabilisation is a sum with a trisection `T₀` of genus one, and two sums of `T` with one `T₀`
differ by an orientation preserving diffeomorphism. -/
theorem isStabilisation_choices {o : Manifold.Orientation (𝓡 4) M} :
    (IsStabilisation o T T' ↔ ∃ i T₀ φ ψ j j₀, IsTrisection 1 (Pi.single i 1) T₀ ∧
        IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀) ∧
      ∀ {T₀ : Fin 3 → Set S4} {k₀ : Fin 3 → ℕ} {T'' : Fin 3 → Set M} {φ φ' ψ ψ' j j' j₀ j₀'},
        IsTrisection g k T → IsTrisection 1 k₀ T₀ →
        IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀ →
        IsSumData o (Manifold.sphereOrientation 4) T T₀ T'' φ' ψ' j' j₀' →
        ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T' c = T'' c :=
  ⟨isStabilisation_iff, fun hT h₀ h h' =>
    h.exists_diffeomorph_of_locallyTrisected hT.isLocallyTrisected h₀.isLocallyTrisected h'⟩

/-- Non-example: the sphere's genus zero trisection has no other genus or parameters; in
particular it is no trisection of genus one. -/
theorem not_isTrisection_sphere_one (i : Fin 3) :
    ¬ IsTrisection 1 (Pi.single i 1) piece ∧ ¬ IsTrisection 0 (Pi.single i 1) piece :=
  ⟨fun h => absurd (genus_unique isTrisection_sphere h) zero_ne_one, fun h => by
    simpa using congrFun (parameters_unique isTrisection_sphere h) i⟩

/-- Law: the interiors of the pieces are disjoint from the other pieces, and the frontier of a
piece consists of its two faces. -/
theorem frontier_piece_and_disjoint_interior (h : IsTrisection g k T) (c : Fin 3) :
    frontier (T c) = T c ∩ (T (c + 1) ∪ T (c + 2)) ∧
      ∀ d, c ≠ d → Disjoint (interior (T c)) (T d) :=
  ⟨h.frontier_piece c, fun _ hd => h.disjoint_interior hd⟩

omit [T2Space M] in
/-- Non-example: three copies of the whole manifold. -/
theorem not_isTrisection_const_univ : ¬ IsTrisection g k (fun _ => (univ : Set M)) := by
  intro h
  obtain ⟨f, U, hU, hsub, hf, -, -, he, -⟩ := h.inter 0
  obtain ⟨x, hx⟩ := Model.interior_model_nonempty (k 0)
  obtain ⟨F, -, -, -, -, -⟩ := h.piece 0
  have h0 := interior_image_eq_empty hU hf hsub
  rw [he, univ_inter, interior_univ] at h0
  exact (eq_empty_iff_forall_notMem.1 h0) (F x) trivial

omit [T2Space M] in
/-- Non-example: no piece is empty, so two pieces do not make a trisection. -/
theorem not_isTrisection_of_empty {c : Fin 3} (hc : T c = ∅) : ¬ IsTrisection g k T := by
  intro h
  obtain ⟨x, hx⟩ := Model.interior_model_nonempty (k c)
  obtain ⟨f, -, -, he, -, -⟩ := h.piece c
  exact (eq_empty_iff_forall_notMem.1 (he.trans hc)) (f x) ⟨x, interior_subset hx, rfl⟩

/-- Non-example: four-space has no trisection. -/
theorem not_isTrisection_euclidean (g : ℕ) (k : Fin 3 → ℕ)
    (T : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) : ¬ IsTrisection g k T := fun h =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 4))) h.compactSpace

/-- Value: the sector block `c` begins at the angle `2π c / 3` and is a cone. -/
theorem sectorBlock_values :
    (!₂[(5 : ℝ), -7, 1, 0] : EuclideanSpace ℝ (Fin 4)) ∈ sectorBlock 0 ∧
      (!₂[(5 : ℝ), -7, 1, 0] : EuclideanSpace ℝ (Fin 4)) ∉ sectorBlock 1 ∧
      (!₂[(5 : ℝ), -7, -1, 0] : EuclideanSpace ℝ (Fin 4)) ∈ sectorBlock 1 ∧
      (!₂[(5 : ℝ), -7, -1, 0] : EuclideanSpace ℝ (Fin 4)) ∉ sectorBlock 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := Trisection.SphereTrisection.sin_cos_third
  have hs : 0 < √3 := by positivity
  have e : (2 : ℝ) * π * 2 / 3 = 4 * π / 3 := by ring
  simp only [sectorBlock, mem_ofPred_eq, Trisection.SphereTrisection.mem_sector_iff]
  simp [Trisection.SphereTrisection.side, Trisection.SphereTrisection.startAngle, h1, h2, e, h3,
    h4]
  linarith

/-- Value: the closing of the half space carries it onto the sector block, fixing the first two
coordinates. -/
theorem cornerMap_mem (c : Fin 3) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 ≤ x 3) :
    cornerMap c x ∈ sectorBlock c ∧ cornerMap c x 0 = x 0 ∧ cornerMap c x 1 = x 1 := by
  refine ⟨⟨‖(⟨x 2, x 3⟩ : ℂ)‖, 2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3,
    norm_nonneg _, ?_, ?_, ?_⟩, by simp [cornerMap], by simp [cornerMap]⟩
  · have := Complex.arg_nonneg_iff.2 (show 0 ≤ (⟨x 2, x 3⟩ : ℂ).im from hx)
    linarith
  · have := Complex.arg_le_pi (⟨x 2, x 3⟩ : ℂ)
    linarith [show 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring]
  · ext i
    fin_cases i <;> simp [cornerMap, Trisection.polar]

/-- Value: the angle `π` closes to the end `2π/3` of the first sector, and `π/2` to its middle. -/
theorem cornerMap_values :
    cornerMap 0 !₂[5, -7, -2, 0] = !₂[5, -7, -1, √3] ∧
      cornerMap 0 !₂[5, -7, 0, 2] = !₂[5, -7, 1, √3] := by
  obtain ⟨h1, h2, -, -⟩ := Trisection.SphereTrisection.sin_cos_third
  have a2 : Complex.arg ⟨-2, 0⟩ = π := Complex.arg_eq_pi_iff.2 (by norm_num)
  have a3 : Complex.arg ⟨0, 2⟩ = π / 2 := Complex.arg_eq_pi_div_two_iff.2 (by norm_num)
  have n2 : ‖(⟨-2, 0⟩ : ℂ)‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have n3 : ‖(⟨0, 2⟩ : ℂ)‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  constructor
  · ext i
    fin_cases i <;> simp [cornerMap, a2, n2, h1, h2]
    ring
  · have e4 : (2 : ℝ) * (π / 2) / 3 = π / 3 := by ring
    ext i
    fin_cases i <;> simp [cornerMap, a3, n3, e4]
    ring

/-- Value: the inversion in the unit sphere carries each sector block to itself. -/
theorem inversion_mem_sectorBlock_iff (c : Fin 3) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    EuclideanGeometry.inversion 0 1 x ∈ sectorBlock c ↔ x ∈ sectorBlock c := by
  have ht : 0 < (1 / ‖x‖) ^ 2 := by positivity
  have e : EuclideanGeometry.inversion 0 1 x = (1 / ‖x‖) ^ 2 • x := by
    simp [EuclideanGeometry.inversion]
  rw [e]
  simp only [sectorBlock, mem_ofPred_eq]
  refine (Eq.to_iff (congrArg (· ∈ Trisection.sector c) ?_)).trans
    (Trisection.SphereTrisection.smul_mem_sector ht c !₂[x 2, x 3])
  ext i
  fin_cases i <;> simp

omit [T2Space M] in
/-- Link: a stabilisation exhibits the manifold as an oriented connected sum of itself and the
4-sphere, in the sense of `Manifold3.IsConnectedSum`. -/
theorem isConnectedSum_of_isStabilisation {o : Manifold.Orientation (𝓡 4) M}
    (h : IsStabilisation o T T') :
    Manifold3.IsConnectedSum o (Manifold.sphereOrientation 4) o := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, -, hφ, hψ, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact Manifold3.isConnectedSum_of_mapsInto hφ.2.1 hφ.1.injective hψ.2.1 hψ.1.injective ho h1 h2 h3
    h4 h5 h6 h7 h8 h9

omit [T2Space M] in
/-- Law: a stabilisation of sets covering the manifold covers it again. -/
theorem iUnion_of_isStabilisation {o : Manifold.Orientation (𝓡 4) M}
    (h : IsStabilisation o T T') (hT : ⋃ c, T c = univ) : ⋃ c, T' c = univ := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h₀, -, -, -, -, -, -, -, -, -, hu, -, -, he⟩ := h
  simp only [he, iUnion_union_distrib, ← image_iUnion, ← iUnion_sdiff, hT, h₀.iUnion_eq,
    ← compl_eq_univ_sdiff, hu]

omit [T2Space M] in
/-- Non-example: three copies of the whole manifold have no stabilisation, as the sum needs a
point where the three sets are sectors. -/
theorem not_isStabilisation_const_univ {o : Manifold.Orientation (𝓡 4) M} :
    ¬ IsStabilisation o (fun _ => (univ : Set M)) T' := by
  rintro ⟨i, T₀, φ, ψ, j, j₀, -, hφ, -⟩
  have h : (!₂[(5 : ℝ), -7, 1, 0] : EuclideanSpace ℝ (Fin 4)) ∈ sectorBlock 1 := by
    rw [← hφ.2.2 1]
    trivial
  exact sectorBlock_values.2.1 h

/-- Link: the pieces of a manifold with a diagram are a trisection with
the genus and parameters of the diagram, once their common faces, which the diagram gives as
topological handlebodies, are smooth handlebodies with boundary the surface. -/
theorem exists_isTrisection_of_isDiagramOf {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (h : Trisection.IsDiagramOf T X) :
    ∃ piece : Fin 3 → Set X.carrier,
      (∀ c, Nonempty (↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody T.genus)) ∧
      ((∀ c : Fin 3, ∃ (h : EuclideanSpace ℝ (Fin 3) → X.carrier)
          (U : Set (EuclideanSpace ℝ (Fin 3))),
        IsOpen U ∧ Manifold3.smoothHandlebody T.genus ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U ∧
        (∀ x ∈ Manifold3.smoothHandlebody T.genus,
          Function.Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
        InjOn h (Manifold3.smoothHandlebody T.genus) ∧
        h '' Manifold3.smoothHandlebody T.genus = piece (c + 2) ∩ piece c ∧
        h '' frontier (Manifold3.smoothHandlebody T.genus) = ⋂ c', piece c') →
        IsTrisection T.genus T.k piece) := by
  obtain ⟨piece, hf, hp⟩ := exists_piece_of_isDiagramOf h
  exact ⟨piece, fun c => ⟨(hf c).choose⟩, hp⟩

/-- Example: the genus zero trisection of the 4-sphere stabilises to every trisection of genus
one of the sphere with parameters `(1, 0, 0)`, `(0, 1, 0)` or `(0, 0, 1)`. -/
theorem isStabilisation_sphere {i : Fin 3} {T₀ : Fin 3 → Set S4}
    (h₀ : IsTrisection 1 (Pi.single i 1) T₀) :
    IsStabilisation (Manifold.sphereOrientation 4) piece T₀ := by
  obtain ⟨p, hp⟩ := (isConnected_surface h₀).nonempty
  obtain ⟨ψ, hψ, -⟩ := exists_chart h₀ hp
  exact SphereExample.isStabilisation_piece h₀ hψ

/-- A local diffeomorphism maps the neighbourhoods of a point onto those of its value. -/
theorem map_nhds_of_isLocalDiffeomorphAt {A B : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) B] {f : A → B} {x : A}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, he⟩ := h
  rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)), he hx]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx

/-- A retract of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (i : C(B, A)) (r : C(A, B)) (h : ∀ b, r (i b) = b) :
    SimplyConnectedSpace B := by
  have hs : Function.Surjective r := fun b => ⟨i b, h b⟩
  refine simply_connected_iff_paths_homotopic'.2
    ⟨hs.pathConnectedSpace r.continuous, fun {x y} p q => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
  have e : ∀ p : Path x y, p =
      ((p.map i.continuous).map r.continuous).cast (h x).symm (h y).symm := fun p => by
    ext t
    simp [h]
  rw [e p, e q]
  exact ⟨(H.map r).cast (by simp) (by simp)⟩

/-- The model without handles is simply connected. -/
theorem simplyConnectedSpace_model_zero : SimplyConnectedSpace (Trisection.model 0) := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 (Model.isPathConnected_model 0), fun x p => ?_⟩
  obtain ⟨e⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup 0 x
  have : Subsingleton (FundamentalGroup (Trisection.model 0) x) := e.toEquiv.subsingleton
  exact Path.Homotopic.Quotient.exact (Subsingleton.elim
    (α := FundamentalGroup (Trisection.model 0) x) _ _)

/-- Law: a stabilisation never has all parameters equal to zero. -/
theorem not_isTrisection_zero_of_isStabilisation {o : Manifold.Orientation (𝓡 4) M}
    (h : IsStabilisation o T T') : ¬ IsTrisection g' 0 T' := by
  intro h'
  obtain ⟨i, T₀, φ, ψ, j, j₀, h₀, hφ, hψ, -, hj, hi, hj₀, hi₀, -, -, hcov, hinter, hmatch, he⟩ := h
  obtain ⟨r, hrc, hr, hmaps⟩ := exists_collapse hφ.1.continuous hψ.1
    (fun x hx => map_nhds_of_isLocalDiffeomorphAt (hj ⟨x, hx⟩)) hi
    (fun y hy => map_nhds_of_isLocalDiffeomorphAt (hj₀ ⟨y, hy⟩)) hi₀ hφ.1.injective hcov hinter
    hmatch
  have h0 : ψ 0 ∈ T₀ i := by
    rw [← mem_preimage, hψ.2.2]
    exact ⟨0, 2 * π * (i : ℝ) / 3, le_rfl, le_rfl, by linarith [Real.pi_pos,
      show 2 * π * ((i : ℝ) + 1) / 3 = 2 * π * (i : ℝ) / 3 + 2 * π / 3 by ring],
      by ext l; fin_cases l <;> simp [Trisection.polar]⟩
  have hrT : MapsTo r (T' i) (T₀ i) := by
    rw [he i]
    refine hmaps _ _ h0 fun x hx hxA => ?_
    rw [← mem_preimage, hψ.2.2, inversion_mem_sectorBlock_iff i hx, ← hφ.2.2]
    exact hxA
  obtain ⟨f₀, hc₀, hi₁, he₀, -, -⟩ := h₀.piece i
  rw [Pi.single_eq_same] at hc₀ hi₁ he₀
  obtain ⟨u₀⟩ := nonempty_homeomorph_image (Model.isCompact_model 1) hc₀ hi₁
  obtain ⟨w⟩ := OneHandlebody.nonempty_homeomorph_model_one
  let e := (w.trans u₀).trans (Homeomorph.setCongr he₀)
  -- a circle of the piece which avoids the centre
  obtain ⟨b, hb⟩ : ∃ b, ∀ t, (e (t, b) : S4) ≠ ψ 0 := by
    obtain ⟨b, hb⟩ : ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        b ≠ (e.symm ⟨ψ 0, h0⟩).2 := by
      by_contra! hall
      have h := congrArg Subtype.val
        ((hall ⟨0, by simp⟩).trans (hall ⟨EuclideanSpace.single 0 1, by simp⟩).symm)
      simpa using congrArg (fun v => v.ofLp 0) h
    refine ⟨b, fun t h => hb ?_⟩
    rw [← show e (t, b) = ⟨ψ 0, h0⟩ from Subtype.ext h, Homeomorph.symm_apply_apply]
  obtain ⟨f', hc', hi', he', -, -⟩ := h'.piece i
  obtain ⟨u'⟩ := nonempty_homeomorph_image (Model.isCompact_model _) hc' hi'
  have := simplyConnectedSpace_model_zero
  have : SimplyConnectedSpace (T' i) :=
    (u'.trans (Homeomorph.setCongr he')).symm.toHomotopyEquiv.simplyConnectedSpace
  have hmem : ∀ t : Circle, j₀ (e (t, b) : S4) ∈ T' i := fun t => by
    rw [he i]
    exact Or.inr (mem_image_of_mem j₀ ⟨(e (t, b)).2, hb t⟩)
  have hc : Continuous fun t : Circle => j₀ (e (t, b) : S4) :=
    continuous_iff_continuousAt.2 fun t =>
      ((hj₀ ⟨_, hb t⟩).contMDiffAt.continuousAt).comp (f := fun t => (e (t, b) : S4))
        (by fun_prop)
  let γ : C(Circle, T' i) := ⟨fun t => ⟨_, hmem t⟩, hc.subtype_mk hmem⟩
  let ρ : C(T' i, Circle) :=
    ⟨fun y => (e.symm ⟨r y, hrT y.2⟩).1,
      continuous_fst.comp (e.symm.continuous.comp
        ((hrc.comp continuous_subtype_val).subtype_mk fun y => hrT y.2))⟩
  refine Circle.not_simplyConnectedSpace (simplyConnectedSpace_of_retract γ ρ fun t => ?_)
  simp [γ, ρ, hr _ (hb t)]

/-- Example: the genus zero trisection of the 4-sphere has a stabilisation with each of the three
parameters `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`, and it has genus one. -/
theorem exists_isStabilisation_sphere (i : Fin 3) :
    ∃ T₀ : Fin 3 → Set S4, IsStabilisation (Manifold.sphereOrientation 4) piece T₀ ∧
      IsTrisection 1 (Pi.single i 1) T₀ := by
  obtain ⟨T₀, ψ, h₀, -⟩ := Stabilising.exists_isTrisection_single i
  exact ⟨T₀, isStabilisation_sphere h₀, h₀⟩

/-- Example: every trisection of an oriented four-manifold has a stabilisation. -/
theorem exists_isStabilisation_of_isTrisection (h : IsTrisection g k T)
    (o : Manifold.Orientation (𝓡 4) M) : ∃ T', IsStabilisation o T T' :=
  h.isLocallyTrisected.exists_isStabilisation o

/-- Non-example: no trisection is a stabilisation of itself. -/
theorem not_isStabilisation_self (h : IsTrisection g k T) (o : Manifold.Orientation (𝓡 4) M) :
    ¬ IsStabilisation o T T := fun hs => by
  have := (hs.genus_parameters_eq h h).1
  omega

/-- Value: the three stabilising trisections of the 4-sphere differ: no homeomorphism carries the
three sets of one to those of another, piece by piece. -/
theorem eq_of_homeomorph_single {i j : Fin 3} {T₀ T₁ : Fin 3 → Set S4}
    (h₀ : IsTrisection 1 (Pi.single i 1) T₀) (h₁ : IsTrisection 1 (Pi.single j 1) T₁)
    (F : S4 ≃ₜ S4) (hF : ∀ c, F '' T₀ c = T₁ c) : i = j := by
  obtain ⟨u⟩ := h₀.nonempty_homeomorph_piece i
  obtain ⟨v⟩ := h₁.nonempty_homeomorph_piece i
  have e := rank_eq_of_homotopyEquiv
    (u.trans ((F.image (T₀ i)).trans ((Homeomorph.setCongr (hF i)).trans v.symm))).toHomotopyEquiv
  by_contra hne
  simp [hne] at e

omit [T2Space M] in
/-- Link: on the surface a stabilisation is the connected sum of diagrams.  There are discs `e`
and `e₀` on the two surfaces with `j (e z) = j₀ (e₀ z⁻¹)`, the surface and the faces of the sum
consist of those of the summands without the centres, and the two maps carry a subset of a face,
such as a compressing disc, to one of the sum with the same points on the surface. -/
theorem surface_sum_of_isStabilisation {o : Manifold.Orientation (𝓡 4) M}
    (h : IsStabilisation o T T') :
    ∃ (i : Fin 3) (T₀ : Fin 3 → Set S4) (e : ℂ → M) (e₀ : ℂ → S4) (j : M → M) (j₀ : S4 → M),
      IsTrisection 1 (Pi.single i 1) T₀ ∧
      IsEmbedding e ∧ range e ⊆ ⋂ c, T c ∧ IsEmbedding e₀ ∧ range e₀ ⊆ ⋂ c, T₀ c ∧
      InjOn j {e 0}ᶜ ∧ InjOn j₀ {e₀ 0}ᶜ ∧
      (∀ z : ℂ, z ≠ 0 → j (e z) = j₀ (e₀ z⁻¹)) ∧
      (⋂ c, T' c) = j '' ((⋂ c, T c) \ {e 0}) ∪ j₀ '' ((⋂ c, T₀ c) \ {e₀ 0}) ∧
      (∀ c, T' (c + 2) ∩ T' c = j '' ((T (c + 2) ∩ T c) \ {e 0}) ∪
        j₀ '' ((T₀ (c + 2) ∩ T₀ c) \ {e₀ 0})) ∧
      (∀ c D, D ⊆ (T (c + 2) ∩ T c) \ {e 0} → j '' D ⊆ T' (c + 2) ∩ T' c ∧
        j '' D ∩ T' (c + 1) = j '' (D ∩ T (c + 1))) ∧
      ∀ c D, D ⊆ (T₀ (c + 2) ∩ T₀ c) \ {e₀ 0} → j₀ '' D ⊆ T' (c + 2) ∩ T' c ∧
        j₀ '' D ∩ T' (c + 1) = j₀ '' (D ∩ T₀ (c + 1)) := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h₀, hd⟩ := isStabilisation_iff.1 h
  let u : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => !₂[z.re, z.im, 0, 0]
  let u₀ : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => !₂[z.re, -z.im, 0, 0]
  have hu : IsEmbedding u :=
    IsEmbedding.of_leftInverse (f := fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 0, x 1⟩ : ℂ))
      (fun z => Complex.ext (by simp [u]) (by simp [u]))
      (Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : EuclideanSpace ℝ (Fin 4) =>
        (x 0, x 1)) (by fun_prop)) (by fun_prop)
  have hu₀ : IsEmbedding u₀ :=
    IsEmbedding.of_leftInverse (f := fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 0, -x 1⟩ : ℂ))
      (fun z => Complex.ext (by simp [u₀]) (by simp [u₀]))
      (Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : EuclideanSpace ℝ (Fin 4) =>
        (x 0, -x 1)) (by fun_prop)) (by fun_prop)
  have hzero : u 0 = 0 ∧ u₀ 0 = 0 := by
    constructor <;> ext l <;> fin_cases l <;> simp [u, u₀]
  have hsplit : ∀ z, (splitPlane (u z)).2 = 0 ∧ (splitPlane (u₀ z)).2 = 0 := fun z => by
    constructor <;> ext l <;> fin_cases l <;> simp [splitPlane, u, u₀]
  have hinter : (⋂ c, T' c) = j '' ((⋂ c, T c) \ {φ 0}) ∪ j₀ '' ((⋂ c, T₀ c) \ {ψ 0}) := by
    ext p
    refine ⟨fun hp => ?_, ?_⟩
    · rcases hd.cover.symm.subset (mem_univ p) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨x, ⟨mem_iInter.2 fun c => (hd.apply_mem_iff hx c).1 (mem_iInter.1 hp c),
          hx⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨mem_iInter.2 fun c => (hd.apply₀_mem_iff hy c).1 (mem_iInter.1 hp c),
          hy⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hx0⟩, rfl⟩ | ⟨y, ⟨hy, hy0⟩, rfl⟩)
      · exact mem_iInter.2 fun c => (hd.apply_mem_iff hx0 c).2 (mem_iInter.1 hx c)
      · exact mem_iInter.2 fun c => (hd.apply₀_mem_iff hy0 c).2 (mem_iInter.1 hy c)
  refine ⟨i, T₀, φ ∘ u, ψ ∘ u₀, j, j₀, h₀, hd.left.1.isEmbedding.comp hu, ?_,
    hd.right.1.isEmbedding.comp hu₀, ?_, ?_, ?_, fun z hz => ?_, ?_, fun c => ?_,
    fun c D hD => ?_, fun c D hD => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hd.left.apply_mem_iInter_iff _).2 (hsplit z).1
  · rintro _ ⟨z, rfl⟩
    exact (hd.right.apply_mem_iInter_iff _).2 (hsplit z).2
  · simpa only [Function.comp_apply, hzero.1] using hd.injOn
  · simpa only [Function.comp_apply, hzero.2] using hd.injOn₀
  · have hne : u z ≠ 0 := fun e => hz (hu.injective (e.trans hzero.1.symm))
    have e : inv₄ (u z) = u₀ z⁻¹ := by
      have hn : ‖u z‖ ^ 2 = Complex.normSq z := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.normSq_apply]
        simp [u]
        ring
      rw [inv₄_eq_smul, hn]
      ext l
      fin_cases l <;> simp [u, u₀, Complex.inv_re, Complex.inv_im] <;> ring
    simp only [Function.comp_apply, hd.glue _ hne, e]
  · simpa only [Function.comp_apply, hzero.1, hzero.2] using hinter
  · simpa only [Function.comp_apply, hzero.1, hzero.2] using hd.inter_eq (c + 2) c
  · simp only [Function.comp_apply, hzero.1] at hD
    refine ⟨image_subset_iff.2 fun x hx => ⟨(hd.apply_mem_iff (hD hx).2 _).2 (hD hx).1.1,
      (hd.apply_mem_iff (hD hx).2 _).2 (hD hx).1.2⟩, ?_⟩
    rw [← image_inter_preimage]
    exact congrArg (j '' ·) (Set.ext fun x => and_congr_right fun hx =>
      hd.apply_mem_iff (hD hx).2 (c + 1))
  · simp only [Function.comp_apply, hzero.2] at hD
    refine ⟨image_subset_iff.2 fun x hx => ⟨(hd.apply₀_mem_iff (hD hx).2 _).2 (hD hx).1.1,
      (hd.apply₀_mem_iff (hD hx).2 _).2 (hD hx).1.2⟩, ?_⟩
    rw [← image_inter_preimage]
    exact congrArg (j₀ '' ·) (Set.ext fun x => and_congr_right fun hx =>
      hd.apply₀_mem_iff (hD hx).2 (c + 1))

/-- Link: the standard summand.  Every trisection has a stabilisation by the standard trisection
of genus one with parameters `(0, 1, 0)`, which is itself a stabilisation of the genus zero
trisection of the sphere, and on its surface the curves of the standard stabilising diagram of
genus one bound discs in the faces of their colours: the second and third are parallel and the
first crosses them. -/
theorem exists_isStabilisation_standard (h : IsTrisection g k T)
    (o : Manifold.Orientation (𝓡 4) M) :
    (∃ T' φ ψ j j₀,
      IsSumData o (Manifold.sphereOrientation 4) T Stabilising.piece T' φ ψ j j₀ ∧
        IsStabilisation o T T') ∧
    IsStabilisation (Manifold.sphereOrientation 4) piece Stabilising.piece ∧
    IsOpenEmbedding Stabilising.tube ∧
    (∀ c, Stabilising.tube ⁻¹' Stabilising.piece c = univ ×ˢ Trisection.sector c) ∧
    (∀ a b, Disjoint (range (Stabilising.diagramCurve 1 a))
      (range (Stabilising.diagramCurve 2 b))) ∧
    ∀ (c : Fin 3) (a : Fin 1), ∃ F : closedBall (0 : ℂ) 1 → S4, IsEmbedding F ∧
      range F ⊆ Stabilising.piece (c + 2) ∩ Stabilising.piece c ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ Stabilising.piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = Stabilising.tube (Stabilising.diagramCurve c a u, 0) := by
  have h₁ : IsTrisection 1 (Pi.single 1 1) Stabilising.piece := Stabilising.isTrisection_piece
  refine ⟨?_, isStabilisation_sphere h₁, Stabilising.isOpenEmbedding_tube,
    Stabilising.preimage_piece_tube, Stabilising.disjoint_parallel, Stabilising.exists_disc⟩
  obtain ⟨x, hx⟩ := h.isLocallyTrisected.isConnected.nonempty
  obtain ⟨φ, hφ, -, -, hφo⟩ :=
    h.isLocallyTrisected.exists_chart_subset o stdOrientation hx Filter.univ_mem
  obtain ⟨y, hy⟩ := h₁.isLocallyTrisected.isConnected.nonempty
  obtain ⟨ψ, hψ, hψy, hψr, hψo⟩ := h₁.isLocallyTrisected.exists_chart_subset
    (-Manifold.sphereOrientation 4) stdOrientation hy (O := {-y}ᶜ)
    (isOpen_compl_singleton.mem_nhds fun e => ne_neg_of_mem_unit_sphere ℝ y e)
  obtain ⟨K, hK, hKi, hKr, hKψ⟩ := exists_complementEmbedding_of_range_subset hψ.2.1
    hψ.1.injective (hψy ▸ hψr) hψo
  obtain ⟨j, j₀, hd, -, -⟩ := exists_sumData_localReplace hφ hψ hφo hψo hK hKi hKr hKψ
  exact ⟨_, φ, ψ, j, j₀, hd, isStabilisation_iff.2 ⟨1, _, φ, ψ, j, j₀, h₁, hd⟩⟩

/-- Non-example: the genus zero trisection of the 4-sphere is no stabilisation of anything, in
particular not of itself. -/
theorem not_isStabilisation_sphere (o : Manifold.Orientation (𝓡 4) S4) (T : Fin 3 → Set S4) :
    ¬ IsStabilisation o T piece := fun h =>
  not_isTrisection_zero_of_isStabilisation h isTrisection_sphere

end

end HandleCalculus.TrisectionSanity
