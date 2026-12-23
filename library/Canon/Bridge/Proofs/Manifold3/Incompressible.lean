/-
Incompressible surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible.Proofs

/-!
# Incompressibility in the two parts of the library

`Canon.IsIncompressible` asks for injectivity on fundamental groups and
`Manifold3.IsIncompressible` for the loop condition; for two-sided surfaces these agree, by the
loop theorem and by the disc bounded by a null-homotopic circle of a surface.

## Main results

* `Manifold3.IsIncompressible.toOther`: from the loop condition to fundamental groups.
* `Canon.IsIncompressible.toManifold3`: back, for connected surfaces that are no disc isotopic
  into the boundary.
-/

open Set Topology Metric

noncomputable section

namespace Canon

/-- The projective plane of the other part of the library maps homeomorphically to every quotient of the
sphere by the antipodal map. -/
theorem nonempty_homeomorph_realProjectivePlane_iff {X : Type*} [TopologicalSpace X] :
    Nonempty (X ≃ₜ RealProjectivePlane) ↔
      ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
        IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  have hequiv : Equivalence AntipodalRel :=
    ⟨fun x => Or.inl rfl,
      fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg]),
      fun h h' => by rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [AntipodalRel]⟩
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ∘ Quot.mk _, e.symm.isQuotientMap.comp isQuotientMap_quot_mk, fun v w => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e.symm.injective.eq_iff, Quot.eq,
      hequiv.eqvGen_iff]
    rfl
  · rintro ⟨q, hq, hqq⟩
    let F : RealProjectivePlane → X := Quot.lift q fun v w h => (hqq v w).2 h
    have hF : Function.Bijective F :=
      ⟨fun a b => Quot.induction_on₂ a b fun v w h => Quot.sound ((hqq v w).1 h),
        fun x => (hq.surjective x).elim fun v hv => ⟨Quot.mk _ v, hv⟩⟩
    have hopen : IsOpenMap F := fun U hU => hq.isOpen_preimage.1 <| by
      convert hU.preimage continuous_quot_mk using 1
      ext v
      refine ⟨fun ⟨u, hu, huv⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
      obtain rfl : u = Quot.mk _ v := hF.1 huv
      exact hu
    exact ⟨((Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen
      (continuous_quot_lift _ hq.continuous) hopen).symm⟩

/-- A disc that bounds in a subset, read in the subspace or in the whole space. -/
theorem boundsDisk_preimage_iff_boundsDiscIn {M : Type*} [TopologicalSpace M] {S γ : Set M}
    (hγ : γ ⊆ S) : Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' γ) ↔ BoundsDiscIn S γ := by
  let e := Complex.closedBallHomeomorphEuclidean
  have he : ∀ p, ‖(e.symm p : ℂ)‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ := fun p => by
    rw [← Complex.norm_closedBallHomeomorphEuclidean, e.apply_symm_apply]
  constructor
  · rintro ⟨f, hf, hfγ⟩
    refine ⟨Subtype.val ∘ f ∘ e.symm, IsEmbedding.subtypeVal.comp (hf.comp e.symm.isEmbedding),
      by rintro _ ⟨p, rfl⟩; exact (f (e.symm p)).2, ?_⟩
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hfγ.subset ⟨e.symm p, (he p).trans hp, rfl⟩
    · intro hy'
      obtain ⟨z, hz, hzy⟩ := hfγ.superset
        (show (⟨y, hγ hy'⟩ : S) ∈ Subtype.val ⁻¹' γ from hy')
      refine ⟨e z, (Complex.norm_closedBallHomeomorphEuclidean z).trans hz, ?_⟩
      simp [hzy]
  · rintro ⟨f, hf, hfS, hfγ⟩
    have hmem : ∀ z, f (e z) ∈ S := fun z => hfS ⟨_, rfl⟩
    refine ⟨fun z => ⟨f (e z), hmem z⟩,
      IsEmbedding.of_comp ((hf.continuous.comp e.continuous).subtype_mk _) continuous_subtype_val
        (hf.comp e.isEmbedding), ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hfγ.subset ⟨e z, (Complex.norm_closedBallHomeomorphEuclidean z).trans hz, rfl⟩
    · intro hy
      obtain ⟨p, hp, hpy⟩ := hfγ.superset hy
      exact ⟨e.symm p, (he p).trans hp, Subtype.ext (by simpa using hpy)⟩

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- For a connected set every component is the whole set. -/
theorem connectedComponentIn_eq_self (hS : IsPreconnected S) {x : M} (hx : x ∈ S) :
    connectedComponentIn S x = S :=
  hS.connectedComponentIn hx

omit [TopologicalSpace M] in
/-- The boundary circle of a compressing disc lies on the surface. -/
theorem image_norm_eq_one_subset {X : Type*} {d : X → M} {P : Set X} (h : d ⁻¹' S = P) :
    d '' P ⊆ S := by
  rw [← h]
  exact image_preimage_subset d S

/-- A surface that is boundary parallel in the other part of the library is isotopic into the boundary. -/
theorem IsBoundaryParallel.isIsotopicIntoBoundary (h : IsBoundaryParallel S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsTopologicalManifoldWithBoundary 2 S) :
    Manifold3.IsIsotopicIntoBoundary S := by
  obtain ⟨g, hg, h0, h1, hside⟩ := h
  refine ⟨g, hg.continuous, fun t => hg.isEmbedding.comp (isEmbedding_prodMkLeft t), h0,
    fun s => hM.boundary_eq_other.symm ▸ h1 s, fun s hs t => hM.boundary_eq_other.symm ▸
      hside s (TopManifold.boundary_eq_other_of_other hS ▸ hs) t⟩

/-- A connected two-sided surface that is incompressible in the other part of the library, and no disc
isotopic into the boundary, is incompressible. -/
theorem IsIncompressible.toManifold3 (h : IsIncompressible S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (h2 : IsTwoSided S) (hc : IsConnected S)
    (hiso : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) → ¬ Manifold3.IsIsotopicIntoBoundary S) :
    Manifold3.IsIncompressible S := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hcomp := connectedComponentIn_eq_self hc.isPreconnected hx
  have hloop := (isLoopIncompressible_iff_isPi1Injective_proved hM.toOther h.properlyEmbedded h2
    h.not_sphere h.not_projectivePlane h.not_boundaryParallel_disc).2 h.isPi1Injective
  refine (Manifold3.isIncompressible_iff_of_isConnected hc).2
    ⟨⟨hM, .ofOther h.properlyEmbedded.isSurface,
    fun s hs => ?_, h.properlyEmbedded.isClosed⟩, ?_, ?_, fun ⟨he, hi⟩ => hiso he hi,
    fun d hd hdS => ?_⟩
  · rw [hM.boundary_eq_other]
    exact (h.properlyEmbedded.boundary_eq.subset
      ⟨s, TopManifold.boundary_eq_other_of_other h.properlyEmbedded.isSurface ▸ hs, rfl⟩).2
  · rintro ⟨e⟩
    have := h.not_sphere x hx
    rw [hcomp] at this
    exact this.false e
  · intro hq
    obtain ⟨e⟩ := nonempty_homeomorph_realProjectivePlane_iff.2 hq
    have := h.not_projectivePlane x hx
    rw [hcomp] at this
    exact this.false e
  · let e := Complex.closedBallHomeomorphEuclidean
    have he : ∀ p, ‖(e.symm p : ℂ)‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ := fun p => by
      rw [← Complex.norm_closedBallHomeomorphEuclidean, e.apply_symm_apply]
    have himg : (d ∘ e.symm) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      rw [image_comp]
      refine congrArg _ (Set.ext fun z => ⟨?_, fun hz => ⟨e z, ?_, e.symm_apply_apply z⟩⟩)
      · rintro ⟨p, hp, rfl⟩
        exact (he p).trans hp
      · exact (Complex.norm_closedBallHomeomorphEuclidean z).trans hz
    refine (boundsDisk_preimage_iff_boundsDiscIn (image_norm_eq_one_subset hdS)).2 ?_
    by_contra hno
    refine hloop.not_isCompressingDisc (d ∘ e.symm) ⟨hd.comp e.symm.isEmbedding, ?_, ?_⟩
    · rw [preimage_comp, hdS]
      exact Set.ext fun p => by simp [he p]
    · rwa [himg]

end Canon

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A connected incompressible two-sided surface is incompressible in the other part of the library, by the
loop theorem. -/
theorem IsIncompressible.toOther (h : IsIncompressible S) (h2 : IsTwoSided S)
    (hc : IsConnected S) : Canon.IsIncompressible S := by
  obtain ⟨hsurf, hsph, hproj, hdisc, hloop⟩ := (isIncompressible_iff_of_isConnected hc).1 h
  have hM := hsurf.isTopologicalManifold
  have hS := hsurf.isTopologicalManifold_coe
  have hprop := h2.isProperlyEmbeddedSurface hM hS hsurf.isClosed
  have hcomp := fun x hx => Canon.connectedComponentIn_eq_self hc.isPreconnected (x := x) hx
  let e := Complex.closedBallHomeomorphEuclidean
  have hns : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => by
    rw [hcomp x hx]
    exact ⟨fun φ => hsph ⟨φ⟩⟩
  have hnp : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ Canon.RealProjectivePlane) :=
    fun x hx => by
      rw [hcomp x hx]
      exact ⟨fun φ => hproj (Canon.nonempty_homeomorph_realProjectivePlane_iff.1 ⟨φ⟩)⟩
  have hnd : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ Canon.IsBoundaryParallel (connectedComponentIn S x) := fun x hx => by
    rw [hcomp x hx]
    exact fun ⟨φ⟩ hp => hdisc ⟨⟨φ.trans e.symm⟩, hp.isIsotopicIntoBoundary hM hS.toOther⟩
  refine ⟨hprop, (Canon.isLoopIncompressible_iff_isPi1Injective_proved hM.toOther hprop
    (h2.toOther hM hS) hns hnp hnd).1 ⟨hprop, ?_, hns, hnp, hnd⟩, hns, hnp, hnd⟩
  rintro f ⟨hf, hfS, hno⟩
  have hd : (f ∘ e) ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [preimage_comp, hfS]
    exact Set.ext fun z => by simp [e, Complex.norm_closedBallHomeomorphEuclidean]
  have himg : (f ∘ e) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    rw [← hd, ← hfS, preimage_comp, image_comp, image_preimage_eq _ e.surjective]
  have := hloop (f ∘ e) (hf.comp e.isEmbedding) hd
  rw [himg] at this
  exact hno
    ((Canon.boundsDisk_preimage_iff_boundsDiscIn (Canon.image_norm_eq_one_subset hfS)).1 this)

end Manifold3
