/-
Recognition of the disc by its Euler characteristic.
-/
import Canon.Lemmas.BarNatan.DiscSystem.SurfaceType
import Canon.Lemmas.NormalEfficiency.SurfaceTypes
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Recognition of the disc

A compact connected orientable surface with boundary whose Euler characteristic is one is a disc:
when its boundary circle is capped by a disc, a closed surface of Euler characteristic two arises,
a sphere, and the circle bounds discs on both sides.

## Main results

* `BarNatan.DiscSystem.nonempty_homeomorph_closedBall_of_eulerCharacteristic`: surfaces.
* `BarNatan.DiscSystem.nonempty_homeomorph_closedBall_iff`: components of cobordisms.
-/

open Set Metric Topology Function TopManifold FurtherNotions AlgebraicTopology
open ComparisonTheorems.NormalEfficiency

noncomputable section

namespace BarNatan.DiscSystem

/-- A connected surface with one boundary circle whose capped surface is a sphere is a disc. -/
theorem nonempty_homeomorph_closedBall_of_capped {S κ : Type*} [TopologicalSpace S] [Fintype κ]
    [CompactSpace S] [ConnectedSpace S] (B : Port.CircleBoundary S κ)
    (h : Port.IsTopologicalManifoldWithBoundary 2 S)
    (φ : B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {j : κ} (hκ : ∀ k, k = j) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  have := h.t2Space
  obtain ⟨ψ, χ, hψ, hχ, hχψ⟩ := Port.exists_plane_of_homeomorph_sphere φ (B.apex j)
  have hne := fun x => B.inclusion_ne_apex j x
  -- the surface in the plane
  set E : S → ℂ := fun x => ψ (B.inclusion x)
  have hE : Continuous E := hψ.comp_continuous B.inclusion.continuous hne
  have hχE : ∀ x, χ (E x) = B.inclusion x := fun x => hχψ _ (hne x)
  have hEi : Injective E := fun x y hxy => B.isEmbedding_inclusion.injective
    ((hχE x).symm.trans ((congrArg χ hxy).trans (hχE y)))
  set γ := E ∘ B.circle j
  have hγ : Continuous γ := hE.comp (B.circle j).continuous
  -- the cap covers the rest of the plane and meets the surface in the circle
  let Q : Set ℂ := {w | χ w ∈ range (B.cap j)}
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hQ : IsOpen Qᶜ :=
    (isCompact_range (B.cap j).continuous).isClosed.isOpen_compl.preimage χ.continuous
  have hK : IsCompact (range E) := isCompact_range hE
  have hKQ (x : S) (hx : E x ∈ Q) : E x ∈ range γ := by
    obtain ⟨d, hd⟩ : χ (E x) ∈ range (B.cap j) := hx
    exact ⟨_, congrArg E
      (B.capPoint_eq_surfacePoint (Subtype.ext_iff.1 (hd.trans (hχE x)))).2.symm⟩
  have hcov : (range E)ᶜ ⊆ Q := fun w hw => by
    obtain ⟨x, hx⟩ | ⟨k, hk⟩ := B.exists_inclusion_or_cap (χ w)
    · exact (hw ⟨x, (congrArg ψ hx).trans (hχ w).2⟩).elim
    · rwa [hκ k] at hk
  have hbd : ∀ x, x ∈ range (B.circle j) ↔ x ∉ Port.manifoldInterior 2 S := fun x => by
    have h1 : x ∈ ⋃ i, range (B.circle i) ↔ x ∉ Port.manifoldInterior 2 S := by
      rw [B.iUnion_circle]
      rfl
    rw [← h1, mem_iUnion]
    exact ⟨fun hx => ⟨j, hx⟩, fun ⟨k, hk⟩ => hκ k ▸ hk⟩
  have hγi : ∀ x, E x ∈ range γ ↔ x ∉ Port.manifoldInterior 2 S := fun x => by
    rw [← hbd]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hEi hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg E hz⟩⟩
  obtain ⟨x₀, hx₀⟩ : (Port.manifoldInterior 2 S).Nonempty := h.dense_manifoldInterior.nonempty
  have ha : E x₀ ∉ range γ := fun h' => (hγi x₀).1 h' hx₀
  -- the inside of the circle is the inside of the surface
  have hin : connectedComponentIn (range γ)ᶜ (E x₀) = E '' Port.manifoldInterior 2 S := by
    refine Subset.antisymm (fun w hw => ?_)
      ((h.isPreconnected_manifoldInterior.image E hE.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem E hx₀) ?_)
    · have hwQ : w ∈ Qᶜ := isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hQ hK.isClosed.isOpen_compl (disjoint_compl_left_iff_subset.2 hcov)
        (fun w hw => (em (w ∈ range E)).imp (fun ⟨x, hx⟩ hw' =>
          connectedComponentIn_subset _ _ hw (hx ▸ hKQ x (hx ▸ hw'))) id)
        ⟨_, mem_connectedComponentIn ha, fun h' => ha (hKQ x₀ h')⟩ hw
      obtain ⟨x, rfl⟩ : w ∈ range E := not_not.1 fun h' => hwQ (hcov h')
      exact mem_image_of_mem E (not_not.1 fun hx =>
        connectedComponentIn_subset _ _ hw ((hγi x).2 hx))
    · rintro _ ⟨x, hx, rfl⟩ h'
      exact (hγi x).1 h' hx
  obtain ⟨F, hF, hFi, hFS, hFB, -⟩ := Port.exists_jordan_disc_centred hγ
    (hEi.comp (B.circle_injective j)) ha (hin ▸ hK.isBounded.subset (image_subset_range _ _))
  have hFE : range ((closedBall (0 : ℂ) 1).domRestrict F) = range E := by
    rw [range_domRestrict, ← ball_union_sphere, image_union, hFB, hFS, hin]
    refine Subset.antisymm (union_subset (image_subset_range _ _) (range_comp_subset_range _ _)) ?_
    rintro _ ⟨x, rfl⟩
    exact (em (x ∈ Port.manifoldInterior 2 S)).imp (mem_image_of_mem E) (hγi x).2
  let e₁ := (hE.isClosedEmbedding hEi).isEmbedding.toHomeomorph
  let e₂ := (hF.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hFi)).isEmbedding.toHomeomorph
  exact ⟨(e₁.trans (.setCongr hFE.symm)).trans e₂.symm⟩

/-- **A compact connected orientable surface of Euler characteristic one is a disc.** -/
theorem nonempty_homeomorph_closedBall_of_eulerCharacteristic {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : Port.IsOrientableManifold 2 S)
    (hχ : eulerCharacteristic S = 1) : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  have := h.1.t2Space
  -- there is one boundary circle
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨g, b, hT, -⟩ := h.exists_isSurfaceOfType x
  obtain ⟨σ⟩ := hT.boundaryComponents
  have hb : Nat.card (ConnectedComponents (Port.manifoldBoundary 2 S)) = b := by
    rw [Nat.card_congr σ, Nat.card_fin]
  obtain ⟨g', hg'⟩ := exists_genus_of_isOrientableManifold h
  have hT' := hT.hasEulerChar (by omega)
  have h1 := Manifold3.SeifertIsotopy.eulerCharacteristic_eq_of_hasEulerChar hT'
  rw [← h1, hχ] at hT'
  rw [hχ, Port.surfaceEulerChar] at h1
  obtain ⟨κ, _, ⟨B⟩⟩ := h.1.nonempty_circleBoundary
  obtain ⟨q⟩ := B.nonempty_connectedComponents_equiv
  have hκ : Fintype.card κ = 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr q, hb]
    omega
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hκ
  have : Nonempty κ := ⟨j⟩
  -- the capped surface is a sphere
  have : ConnectedSpace B.cappedSet := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hint := B.manifoldInterior_cappedSet h.1
  obtain ⟨c⟩ := B.nonempty_homotopyEquiv_puncturedSet
  have h2 := Manifold3.SeifertIsotopy.eulerCharacteristic_eq_of_hasEulerChar
    (B.hasEulerChar_cappedSet (hT'.of_homotopyEquiv c))
  rw [hκ] at h2
  have hsphere : Nonempty (B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rcases (eulerCharacteristic_nonneg_iff (S := B.cappedSet)
      fun y => by
        obtain ⟨e, he⟩ := hint.symm.subset (mem_univ y)
        exact ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.transOpenPartialHomeomorph e.symm,
          by simpa using he⟩).1 (by omega) with h' | h' | h' | h'
    · exact h'
    · have := eulerCharacteristic_of_isProjectivePlane h'
      omega
    · have := eulerCharacteristic_of_torus h'
      omega
    · have := eulerCharacteristic_of_kleinBottle h'
      omega
  obtain ⟨φ⟩ := hsphere
  exact nonempty_homeomorph_closedBall_of_capped B h.1 φ hj

/-- **A component of a cobordism is a disc** if and only if its Euler characteristic is one. -/
theorem nonempty_homeomorph_closedBall_iff {B : Set ℂ} (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    {S S' : DiskCob3 B} {C P : Set (ℂ × ℝ)} (hC : DiskCob3.IsCobordism S S' C)
    (hP : P ∈ pieces C) :
    Nonempty (P ≃ₜ closedBall (0 : ℂ) 1) ↔ eulerCharacteristic P = 1 := by
  constructor
  · rintro ⟨e⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    rw [eulerCharacteristic_eq_of_homeomorph e,
      Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace]
  · intro h
    have hsub := subset_of_mem_pieces hP
    have : CompactSpace P := isCompact_iff_compactSpace.1 <|
      ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
        (isClosed_of_mem_pieces hC.isCompact.isClosed hP) (hsub.trans hC.subset_solidCylinder)
    have : ConnectedSpace P := by
      obtain ⟨x, hx, rfl⟩ := hP
      exact isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    let e := preimageHomeomorph (hsub.trans hC.subset_solidCylinder)
    have : CompactSpace ↥(incl ⁻¹' P) := e.symm.compactSpace
    have : ConnectedSpace ↥(incl ⁻¹' P) := e.symm.surjective.connectedSpace e.symm.continuous
    obtain ⟨f⟩ := nonempty_homeomorph_closedBall_of_eulerCharacteristic
      (isOrientableManifold_of_mem_pieces hB hC hP hB1)
      ((eulerCharacteristic_eq_of_homeomorph e).trans h)
    exact ⟨e.symm.trans f⟩

end BarNatan.DiscSystem
