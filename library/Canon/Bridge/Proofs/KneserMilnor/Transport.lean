/-
Sphere systems and their good pieces under diffeomorphisms, and general position with a mesh.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.GeneralPosition

/-!
# Moving a system of spheres

* `KneserMilnor.piece_comp`, `KneserMilnor.IsSphereSystem.comp`.
* `KneserMilnor.preimage_mem_goodPieces`: a good piece moved inside the mesh stays good.
* `KneserMilnor.IsSphereSystem.exists_transverse`: a system inside a mesh is moved into general
  position with it, keeping finitely many given good pieces good.
-/

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

section Space

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pieces of a function read through a homeomorphism are the preimages of its pieces. -/
theorem piece_comp (Φ : X ≃ₜ Y) (h : Y → ℝ) {x : X} (hx : 0 ≤ h (Φ x)) :
    piece (h ∘ Φ) x = Φ ⁻¹' piece h (Φ x) := by
  unfold piece
  have h1 := Φ.image_connectedComponentIn (show x ∈ {y | 0 ≤ (h ∘ Φ) y} from hx)
  rw [show Φ '' {y | 0 ≤ (h ∘ Φ) y} = {y | 0 ≤ h y} from
    Φ.image_preimage {y | 0 ≤ h y}] at h1
  rw [← h1, Φ.preimage_image]

/-- Planarity is kept by homeomorphisms. -/
theorem IsPlanar.preimage (Φ : X ≃ₜ Y) {P : Set Y} (hP : IsPlanar P) : IsPlanar (Φ ⁻¹' P) := by
  obtain ⟨U, hU, hPU, f, hf⟩ := hP
  refine ⟨Φ ⁻¹' U, hU.preimage Φ.continuous, preimage_mono hPU, f ∘ Φ, ?_⟩
  exact hf.comp (Φ.subtype (p := fun x => x ∈ Φ ⁻¹' U) (q := fun y => y ∈ U)
    fun _ => Iff.rfl).isOpenEmbedding

/-- Two-triviality is kept by homeomorphisms. -/
theorem IsTwoTrivial.preimage (Φ : X ≃ₜ Y) {P : Set Y} (hP : IsTwoTrivial P) :
    IsTwoTrivial (Φ ⁻¹' P) := fun x => by
  let e : Φ ⁻¹' P ≃ₜ P :=
    Φ.subtype (p := fun z => z ∈ Φ ⁻¹' P) (q := fun y => y ∈ P) fun _ => Iff.rfl
  let a : C(Φ ⁻¹' P, P) := ⟨e, e.continuous⟩
  let b : C(P, Φ ⁻¹' P) := ⟨e.symm, e.symm.continuous⟩
  have := hP (e x)
  refine ⟨fun u v => MonoidHom.ext fun p => ?_⟩
  have huv : u.comp (FundamentalGroup.mapOfEq b (e.symm_apply_apply x)) =
      v.comp (FundamentalGroup.mapOfEq b (e.symm_apply_apply x)) := Subsingleton.elim _ _
  have hp : FundamentalGroup.mapOfEq b (e.symm_apply_apply x)
      (FundamentalGroup.map a x p) = p := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction p using Quotient.ind with
    | _ γ =>
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => e.symm_apply_apply (γ t)))
  have h := DFunLike.congr_fun huv (FundamentalGroup.map a x p)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hp] at h
  exact h

end Space

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A diffeomorphism carries a sphere system to a sphere system. -/
theorem IsSphereSystem.comp (hh : IsSphereSystem h)
    (Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : IsSphereSystem (h ∘ Φ) := by
  refine ⟨hh.contMDiff.comp Φ.contMDiff, fun x hx h0 => hh.regular (Φ x) hx ?_,
    Φ.toHomeomorph.isCompact_preimage.2 hh.isCompact_zeros, fun x hx => ?_⟩
  · have h1 : h = (h ∘ Φ) ∘ Φ.symm := funext fun y => by simp
    have h2 := ((hh.contMDiff.comp Φ.contMDiff).mdifferentiableAt
      (x := Φ.symm (Φ x)) (by simp)).hasMFDerivAt.comp (Φ x)
      (Φ.symm.contMDiff.mdifferentiableAt (x := Φ x) (by simp)).hasMFDerivAt
    rw [← h1] at h2
    rw [h2.mfderiv, Φ.symm_apply_apply, h0]
    exact ContinuousLinearMap.zero_comp _
  · obtain ⟨q⟩ := hh.nonempty_homeomorph_sphere (Φ x) hx
    let e := Φ.toHomeomorph
    refine ⟨((e.image _).trans (Homeomorph.setCongr ?_)).trans q⟩
    rw [e.image_connectedComponentIn (show x ∈ {y | (h ∘ Φ) y = 0} from hx)]
    exact congrArg (connectedComponentIn · (Φ x)) (e.image_preimage {y | h y = 0})

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A good piece is closed. -/
theorem isClosed_of_mem_goodPieces (hh : Continuous h) {P : Set N}
    (hP : P ∈ goodPieces K φ h) : IsClosed P := by
  obtain ⟨x, -, rfl⟩ := hP.1
  refine isClosed_of_closure_subset fun y hy => ?_
  rcases eq_empty_or_nonempty (connectedComponentIn {y | 0 ≤ h y} x) with he | ⟨z, hz⟩
  · rw [piece, he, closure_empty] at hy
    exact hy.elim
  have hcl : closure (piece h x) ⊆ {y | 0 ≤ h y} :=
    closure_minimal (connectedComponentIn_subset _ _) (isClosed_le continuous_const hh)
  have hz' : z ∈ closure (piece h x) := subset_closure hz
  rw [piece, connectedComponentIn_eq hz]
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hz' hcl hy

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The preimage of a good piece inside the mesh is a good piece. -/
theorem preimage_mem_goodPieces (Φ : N ≃ₜ N) {P : Set N} (hP : P ∈ goodPieces K φ h)
    (hin : Φ ⁻¹' P ⊆ interior (φ '' K.space)) : Φ ⁻¹' P ∈ goodPieces K φ (h ∘ Φ) := by
  obtain ⟨⟨x, hx, rfl⟩, -, htwo, hplanar⟩ := hP
  refine ⟨⟨Φ.symm x, by simpa using hx, ?_⟩, hin, htwo.preimage Φ, fun hp => hplanar ?_⟩
  · rw [piece_comp Φ h (by simpa using hx), Φ.apply_symm_apply]
  · simpa [← preimage_comp] using hp.preimage Φ.symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- Finitely many good pieces moved inside the mesh give as many good pieces. -/
theorem encard_le_goodPieces_comp (Φ : N ≃ₜ N) {F : Set (Set N)} (hF : F ⊆ goodPieces K φ h)
    (hin : ∀ P ∈ F, Φ ⁻¹' P ⊆ interior (φ '' K.space)) :
    F.encard ≤ (goodPieces K φ (h ∘ Φ)).encard := by
  rw [← (preimage_injective.2 Φ.surjective).injOn.encard_image (s := F)]
  exact encard_le_encard (image_subset_iff.2 fun P hP =>
    preimage_mem_goodPieces Φ (hF hP) (hin P hP))

/-- A sphere system inside a mesh is moved by a diffeomorphism into general position with it,
with finitely many given good pieces still inside. -/
theorem IsSphereSystem.exists_transverse [T2Space N] [FiniteDimensional ℝ E]
    (hh : IsSphereSystem h) (hK : Canon.IsMesh K φ)
    (hin : {x | h x = 0} ⊆ interior (φ '' K.space)) {F : Set (Set N)} (hFfin : F.Finite)
    (hF : F ⊆ goodPieces K φ h) :
    ∃ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, {x | h (Φ x) = 0} ⊆ interior (φ '' K.space) ∧
      Canon.Chartwise.IsTransverseTo K ((h ∘ Φ) ∘ φ) ∧
      F.encard ≤ (goodPieces K φ (h ∘ Φ)).encard := by
  obtain ⟨U, hU, hKU, hφ⟩ := hK.contMDiffOn
  have himg : IsCompact (φ '' K.space) :=
    (hK.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull
      (𝕜 := ℝ)).image_of_continuousOn (hφ.continuousOn.mono hKU)
  have hC : IsCompact ({x | h x = 0} ∪ ⋃₀ F) := hh.isCompact_zeros.union <| by
    rw [sUnion_eq_biUnion]
    exact hFfin.isCompact_biUnion fun P hP => himg.of_isClosed_subset
      (isClosed_of_mem_goodPieces hh.contMDiff.continuous (hF hP))
      ((hF hP).2.1.trans interior_subset)
  obtain ⟨Φ, -, hΦC, hΦ⟩ := Canon.exists_diffeomorph_transverse hK.finite hU hKU hφ isOpen_univ
    (subset_univ _) (ι := Unit) (h := fun _ => h) (fun _ => hh.contMDiff) (fun _ => hh.regular)
    hC isOpen_interior (union_subset hin (sUnion_subset fun P hP => (hF hP).2.1))
  exact ⟨Φ, fun x hx => hΦC x (.inl hx), (hΦ ()).1, encard_le_goodPieces_comp Φ.toHomeomorph hF
    fun P hP x hx => hΦC x (.inr ⟨P, hP, hx⟩)⟩

end Manifold

end KneserMilnor
