/-
Restriction and extension between a bordered surface and its capping.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Complex.Isometry

/-!
# A surface with one boundary circle and the surface capped by a disc

The map of a bordered surface into its capping is an immersion, so a map into the bordered surface
is smooth when its composite with it is.  Diffeomorphisms of the capped surface that keep the
bordered surface and fix the circle restrict, isotopic ones to the same mapping class, and a
diffeomorphism that is the identity near the boundary extends by the identity.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_restrict`: restriction.
* `FiniteTypeFoundations.MoritaCore.mk_eq_of_family`: isotopies restrict.
* `FiniteTypeFoundations.MoritaCore.exists_extend`: extension.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] (κ : QuantumRep.Capping S X 1) {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡 2) X}

/-- The disc of a capping by one disc in the complex coordinate. -/
def planeDisc : ℂ → X := κ.disc 0 ∘ Complex.orthonormalBasisOneI.repr

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The disc is injective. -/
theorem injective_planeDisc : Injective (planeDisc κ) :=
  (κ.injective_disc 0).comp Complex.orthonormalBasisOneI.repr.injective

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The disc is smooth. -/
theorem contMDiff_planeDisc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeDisc κ) :=
  (κ.contMDiff_disc 0).comp
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The disc has bijective differentials. -/
theorem bijective_mfderiv_planeDisc (z : ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (planeDisc κ) z) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) Complex.orthonormalBasisOneI.repr z
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  rw [planeDisc, mfderiv_comp z ((κ.contMDiff_disc 0).mdifferentiableAt (by simp))
    hd.mdifferentiableAt, hd.mfderiv]
  exact (κ.bijective_mfderiv_disc 0 _).comp
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.bijective

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The disc is an open embedding. -/
theorem isOpenEmbedding_planeDisc : IsOpenEmbedding (planeDisc κ) :=
  .of_continuous_injective_isOpenMap (contMDiff_planeDisc κ).continuous (injective_planeDisc κ)
    (Manifold.isOpenMap_of_bijective_mfderiv ((contMDiff_planeDisc κ).of_le (by simp))
      (bijective_mfderiv_planeDisc κ))

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The image of a set under the disc. -/
theorem image_planeDisc (A : Set (EuclideanSpace ℝ (Fin 2))) :
    planeDisc κ '' (Complex.orthonormalBasisOneI.repr ⁻¹' A) = κ.disc 0 '' A := by
  rw [planeDisc, image_comp, image_preimage_eq _ Complex.orthonormalBasisOneI.repr.surjective]

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The bordered surface is the complement of the open disc. -/
theorem range_map_eq : range κ.map = (planeDisc κ '' ball 0 1)ᶜ := by
  rw [κ.range_map, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0],
    ← image_planeDisc κ (ball 0 1)]
  simp

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The boundary is the circle of the disc. -/
theorem image_boundary_eq : κ.map '' (𝓡∂ 2).boundary S = planeDisc κ '' sphere 0 1 := by
  rw [κ.image_boundary, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0],
    ← image_planeDisc κ (sphere 0 1)]
  simp

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The points of the disc in the bordered surface. -/
theorem planeDisc_mem_range_iff {z : ℂ} : planeDisc κ z ∈ range κ.map ↔ 1 ≤ ‖z‖ := by
  rw [range_map_eq, mem_compl_iff, (injective_planeDisc κ).mem_set_image, mem_ball_zero_iff,
    not_lt]

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- A point of the bordered surface over the circle is on the boundary. -/
theorem mem_boundary_of_map_eq {x : S} {z : ℂ} (hz : ‖z‖ = 1) (h : κ.map x = planeDisc κ z) :
    x ∈ (𝓡∂ 2).boundary S :=
  κ.injective_map.mem_set_image.1 <| by
    rw [image_boundary_eq, h]
    exact mem_image_of_mem _ (by simpa using hz)

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- A homeomorphism fixing the open disc pointwise keeps the bordered surface. -/
theorem image_range_map_of_eqOn {F : X ≃ₜ X} {r : ℝ} (hr : 1 ≤ r)
    (hF : ∀ z ∈ ball (0 : ℂ) r, F (planeDisc κ z) = planeDisc κ z) :
    F '' range κ.map = range κ.map := by
  rw [range_map_eq, image_compl_eq F.bijective]
  congr 1
  rw [← image_comp]
  exact image_congr fun z hz => hF z (ball_subset_ball hr hz)

variable [CompactSpace S] [T2Space X]

/-- **Smoothness of maps into the bordered surface** is read in the capped surface. -/
theorem contMDiff_of_comp_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {h : M → S} (hs : ContMDiff J (𝓡 2) ∞ (κ.map ∘ h)) :
    ContMDiff J (𝓡∂ 2) ∞ h :=
  (ContMDiff.iff_comp_isImmersion (Manifold.HalfSpace.isImmersion_of_injective_mfderiv
    (le_of_eq finrank_euclideanSpace_fin.symm) κ.contMDiff_map
    fun x => (κ.bijective_mfderiv_map x).1)).2
    ⟨κ.isClosedEmbedding_map.isInducing.continuous_iff.2 hs.continuous, hs⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- A homeomorphism keeping the bordered surface restricts to it. -/
theorem exists_homeomorph_restrict (F : X ≃ₜ X) (hF : F '' range κ.map = range κ.map) :
    ∃ d : S ≃ₜ S, ∀ x, κ.map (d x) = F (κ.map x) := by
  let e := κ.isClosedEmbedding_map.isEmbedding.toHomeomorph
  let R : range κ.map ≃ₜ range κ.map := (F.image (range κ.map)).trans (Homeomorph.setCongr hF)
  refine ⟨(e.trans R).trans e.symm, fun x => ?_⟩
  simp only [Homeomorph.trans_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (R (e x)))

variable {κ}

/-- **Restriction.** A diffeomorphism keeping the bordered surface and fixing its circle
restricts to a diffeomorphism fixing the boundary. -/
theorem exists_restrict (hκ : o.Preserves o' κ.map) {F : X ≃ₜ X}
    (hFd : F ∈ Surface.diffeoGroup o' (∅ : Set X)) (hF : F '' range κ.map = range κ.map)
    (hfix : ∀ b ∈ (𝓡∂ 2).boundary S, F (κ.map b) = κ.map b) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S), ∀ x, κ.map ((f : S ≃ₜ S) x) = F (κ.map x) := by
  obtain ⟨d, hd⟩ := exists_homeomorph_restrict κ F hF
  have hd' : ∀ x, κ.map (d.symm x) = F.symm (κ.map x) := fun x => by
    rw [Homeomorph.eq_symm_apply, ← hd, d.apply_symm_apply]
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ d := contMDiff_of_comp_map κ <| by
    rw [show κ.map ∘ d = F ∘ κ.map from funext hd]
    exact (Surface.contMDiff_of_mem_diffeoGroup hFd).comp κ.contMDiff_map
  have hs' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ d.symm := contMDiff_of_comp_map κ <| by
    rw [show κ.map ∘ d.symm = F.symm ∘ κ.map from funext hd']
    exact (Surface.contMDiff_symm_of_mem_diffeoGroup hFd).comp κ.contMDiff_map
  refine ⟨⟨d, ⟨⟨hs, hs', fun x => ?_⟩, fun b hb => κ.injective_map ((hd b).trans (hfix b hb))⟩,
    image_empty _⟩, hd⟩
  have hFs := Surface.contMDiff_of_mem_diffeoGroup hFd
  exact (hκ (d x)).of_comp_left
    (((hFd.1.1.2.2 (κ.map x)).comp (hκ x) (hFs.mdifferentiableAt (by simp))
      (κ.contMDiff_map.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (hd y).symm))
    (κ.contMDiff_map.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))

/-- **Restriction of isotopies.** The ends of an isotopy that keeps the bordered surface and fixes
its circle restrict to one mapping class. -/
theorem mk_eq_of_family (hκ : o.Preserves o' κ.map) {F : ℝ → X ≃ₜ X}
    (hFd : ∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set X))
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => F q.1 q.2)
    (hF : ∀ t, F t '' range κ.map = range κ.map)
    (hfix : ∀ t, ∀ b ∈ (𝓡∂ 2).boundary S, F t (κ.map b) = κ.map b)
    {f₀ f₁ : Surface.diffeoGroup o (∅ : Set S)}
    (h₀ : ∀ x, κ.map ((f₀ : S ≃ₜ S) x) = F 0 (κ.map x))
    (h₁ : ∀ x, κ.map ((f₁ : S ≃ₜ S) x) = F 1 (κ.map x)) :
    (QuotientGroup.mk f₀ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f₁ := by
  choose d hd using fun t => exists_restrict hκ (hFd t) (hF t) (hfix t)
  refine Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => d t, fun t => (d t).2, ?_,
    Homeomorph.ext fun x => κ.injective_map ((hd 0 x).trans (h₀ x).symm),
    Homeomorph.ext fun x => κ.injective_map ((hd 1 x).trans (h₁ x).symm)⟩
  refine contMDiff_of_comp_map κ ?_
  rw [show κ.map ∘ (fun q : ℝ × S => (d q.1 : S ≃ₜ S) q.2) =
    (fun q : ℝ × X => F q.1 q.2) ∘ Prod.map id κ.map from funext fun q => hd q.1 q.2]
  exact hFs.comp (contMDiff_id.prodMap κ.contMDiff_map)

/-- **Extension.** A diffeomorphism which is the identity near the boundary extends to the capped
surface by the identity on a larger disc. -/
theorem exists_extend (hκ : o.Preserves o' κ.map) (f : Surface.diffeoGroup o (∅ : Set S))
    {U : Set S} (hU : IsOpen U) (hUb : (𝓡∂ 2).boundary S ⊆ U)
    (hfU : ∀ x ∈ U, (f : S ≃ₜ S) x = x) :
    ∃ F ∈ Surface.diffeoGroup o' (∅ : Set X),
      (∀ x, κ.map ((f : S ≃ₜ S) x) = F (κ.map x)) ∧
      ∃ r : ℝ, 1 < r ∧ ∀ z ∈ ball (0 : ℂ) r, F (planeDisc κ z) = planeDisc κ z := by
  set F := κ.extendDiffeoHom o f with hFdef
  have hFmap : ∀ x, F (κ.map x) = κ.map ((f : S ≃ₜ S) x) := fun x => κ.extendMap_map _ x
  set V : Set X := (κ.map '' Uᶜ)ᶜ with hVdef
  have hV : IsOpen V := ((hU.isClosed_compl.isCompact).image
    κ.contMDiff_map.continuous).isClosed.isOpen_compl
  have hFV : ∀ y ∈ V, F y = y := fun y hy => by
    by_cases hr : y ∈ range κ.map
    · obtain ⟨x, rfl⟩ := hr
      rw [hFmap, hfU x (not_not.1 fun h => hy (mem_image_of_mem _ h))]
    · exact κ.extendMap_of_notMem _ hr
  have hlocal : ∀ y ∉ V, ∀ g : Surface.diffeoGroup o (∅ : Set S), ∀ G : X ≃ₜ X,
      (∀ x, G (κ.map x) = κ.map ((g : S ≃ₜ S) x)) → ContMDiffAt (𝓡 2) (𝓡 2) ∞ G y ∧
        ((∀ x, κ.map ((g : S ≃ₜ S) x) = G (κ.map x)) → o'.PreservesAt o' G y) := by
    intro y hy g G hG
    obtain ⟨x, hx, rfl⟩ := not_not.1 hy
    have hint : (𝓡∂ 2).IsInteriorPoint x := by
      by_contra h
      exact hx (hUb (by rw [← (𝓡∂ 2).compl_interior]; exact h))
    let hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
      (Eventually.of_forall fun z => κ.contMDiff_map z) (κ.bijective_mfderiv_map x)
    have heq : G =ᶠ[𝓝 (κ.map x)] (κ.map ∘ (g : S ≃ₜ S)) ∘ hloc.localInverse := by
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with z hz
      rw [comp_apply, comp_apply, ← hG, hloc.localInverse_right_inv hz]
    have hgs := κ.contMDiff_map.comp (Surface.contMDiff_of_mem_diffeoGroup g.2)
    have hGs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ G (κ.map x) :=
      (hgs.contMDiffAt.comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq heq
    refine ⟨hGs, fun hg => ?_⟩
    exact (hκ x).of_comp_right
      (((hκ ((g : S ≃ₜ S) x)).comp (g.2.1.1.2.2 x) (κ.contMDiff_map.mdifferentiableAt (by simp))
        ((Surface.contMDiff_of_mem_diffeoGroup g.2).mdifferentiableAt (by simp)))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun z => hg z))
      (hGs.mdifferentiableAt (by simp)) (κ.contMDiff_map.mdifferentiableAt (by simp))
  have hinv : ∀ x, F.symm (κ.map x) = κ.map (((f⁻¹ : _) : S ≃ₜ S) x) := fun x => by
    rw [Homeomorph.symm_apply_eq, hFmap]
    exact congrArg κ.map ((f : S ≃ₜ S).apply_symm_apply x).symm
  have hid : ∀ y ∈ V, (F =ᶠ[𝓝 y] id) ∧ (F.symm =ᶠ[𝓝 y] id) := fun y hy => by
    constructor <;> filter_upwards [hV.mem_nhds hy] with z hz
    · exact hFV z hz
    · exact F.injective (by rw [id, F.apply_symm_apply, hFV z hz])
  refine ⟨F, ⟨⟨⟨fun y => ?_, fun y => ?_, fun y => ?_⟩, fun y hy => ?_⟩, image_empty _⟩,
    fun x => (hFmap x).symm, ?_⟩
  · by_cases hy : y ∈ V
    · exact contMDiffAt_id.congr_of_eventuallyEq (hid y hy).1
    · exact (hlocal y hy f F hFmap).1
  · by_cases hy : y ∈ V
    · exact contMDiffAt_id.congr_of_eventuallyEq (hid y hy).2
    · exact (hlocal y hy f⁻¹ F.symm hinv).1
  · by_cases hy : y ∈ V
    · exact (o'.preservesAt_id y).congr_of_eventuallyEq (hid y hy).1.symm
    · exact (hlocal y hy f F hFmap).2 fun x => (hFmap x).symm
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim
  · have hball : closedBall (0 : ℂ) 1 ⊆ planeDisc κ ⁻¹' V := fun z hz ⟨x, hx, hxz⟩ => hx (hUb
      (mem_boundary_of_map_eq κ (le_antisymm (mem_closedBall_zero_iff.1 hz)
        ((planeDisc_mem_range_iff κ).1 ⟨x, hxz⟩)) hxz))
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hV.preimage (contMDiff_planeDisc κ).continuous) hball
    rw [thickening_closedBall hδ zero_le_one] at hsub
    exact ⟨δ + 1, by linarith, fun z hz => hFV _ (hsub hz)⟩

end FiniteTypeFoundations.MoritaCore
