/-
Capped manifolds of tangles carried to each other.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.Capped

/-!
# The homeomorphism of two capped manifolds

A homeomorphism of two tangles that keeps the parametrised boundary and the unit tubes extends to
the capped manifolds as the one that commutes with the exterior maps outside the box.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsCappedGluing.exists_homeomorph`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree SpatialFramedLink toSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f : ℕ}

/-- A point outside the open cube is seen in the exterior of the box. -/
theorem cubeSphere_mem_boxExterior {x : Space} (hx : x ∉ openCube) :
    cubeSphere x ∈ boxExterior 2 2 := by
  rw [boxExterior_two]
  rintro ⟨y, hy, e⟩
  exact hx (cubeSphere_injective e ▸ hy)

/-- The outside of the closed cube is in the exterior of the box. -/
theorem compl_image_standardCube_subset : (cubeSphere '' standardCube)ᶜ ⊆ boxExterior 2 2 := by
  rw [boxExterior_two]
  exact compl_subset_compl.2 (image_mono openCube_subset_standardCube)

namespace IsCappedGluing

variable {T T' : BottomTopTangle g f} {K K' : ArcIndex g f → ℝ × ℂ → Space}
  {L L' : SpatialFramedLink} {M M' : Canon.ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {ψ' : SphereThree → M'.carrier} {j : C(T.carrier, M.carrier)} {j' : C(T'.carrier, M'.carrier)}

/-- The exterior map is a local diffeomorphism and one to one off the link. -/
theorem exterior_spec (h : IsCappedGluing T K L M ψ j) :
    (∀ q ∉ L.toLink.sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) M.orientation ψ q) ∧
    InjOn ψ L.toLink.sphereImageᶜ := by
  obtain ⟨_, _, -, hg⟩ := h.glued
  exact ⟨fun q hq => ⟨hg.exterior_localDiffeomorph q hq,
    hg.preservesOrientationAt_exterior hq L.toLink.isClosed_sphereImage⟩, hg.exterior_injective⟩

/-- The tangle and the exterior of the box fill the capped manifold. -/
theorem mem_range_or (h : IsCappedGluing T K L M ψ j) (x : M.carrier) :
    x ∈ range j ∨ ∃ q ∈ boxExterior 2 2, ψ q = x := by
  refine or_iff_not_imp_left.2 fun hx => ?_
  rw [h.range_eq, notMem_compl_iff] at hx
  obtain ⟨q, hq, e⟩ := hx
  exact ⟨q, compl_image_standardCube_subset hq, e⟩

/-- The tangle meets the exterior of the box in its parametrised boundary only. -/
theorem exists_param_of_eq (h : IsCappedGluing T K L M ψ j) {y : T.carrier} {x : SphereThree}
    (hx : x ∈ boxExterior 2 2) (e : j y = ψ x) :
    ∃ q : modelSurface 0 0, x = cubeSphere q ∧ y = T.param q := by
  obtain ⟨z, hz, rfl⟩ : x ∈ cubeSphere '' standardCube := by
    by_contra hn
    exact (h.range_eq.subset ⟨y, rfl⟩) ⟨x, hn, e.symm⟩
  have hz' : z ∉ openCube := fun hm => by
    rw [boxExterior_two] at hx
    exact hx ⟨z, hm, rfl⟩
  let q : modelSurface 0 0 := ⟨z, mem_modelSurface_zero.2 ⟨hz, hz'⟩⟩
  exact ⟨q, rfl, h.embedding.injective (e.trans (h.param q).symm)⟩

/-- **The homeomorphism of the capped manifolds.** -/
theorem exists_homeomorph (h : IsCappedGluing T K L M ψ j) (h' : IsCappedGluing T' K' L' M' ψ' j')
    (F : T.carrier ≃ₜ T'.carrier) (hp : ∀ q, F (T.param q) = T'.param q)
    (ht : ∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p) :
    ∃ Θ : M'.carrier ≃ₜ M.carrier, (∀ q ∈ boxExterior 2 2, Θ (ψ' q) = ψ q) ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 1 →
        Θ (ψ' (cubeSphere (K' a (t, w)))) = ψ (cubeSphere (K a (t, w))) := by
  have := T.compactSpace
  have : CompactSpace ↥(boxExterior 2 2) :=
    isCompact_iff_compactSpace.1 (isCompact_boxExterior 2 2).1
  let P : T.carrier ⊕ ↥(boxExterior 2 2) → M'.carrier := Sum.elim (j' ∘ F) fun q => ψ' q
  let Q : T.carrier ⊕ ↥(boxExterior 2 2) → M.carrier := Sum.elim j fun q => ψ q
  have hQ : Continuous Q := continuous_sum_dom.2 ⟨j.continuous,
    continuousOn_iff_continuous_domRestrict.1 fun q hq =>
      (h.exterior_spec.1 q (h.exterior_off q hq)).1.contMDiffAt.continuousAt.continuousWithinAt⟩
  have hP : Continuous P := continuous_sum_dom.2 ⟨j'.continuous.comp F.continuous,
    continuousOn_iff_continuous_domRestrict.1 fun q hq =>
      (h'.exterior_spec.1 q (h'.exterior_off q hq)).1.contMDiffAt.continuousAt.continuousWithinAt⟩
  have hPs : Surjective P := fun x => by
    rcases h'.mem_range_or x with ⟨y, hy⟩ | ⟨q, hq, e⟩
    · exact ⟨.inl (F.symm y), (congrArg j' (F.apply_symm_apply y)).trans hy⟩
    · exact ⟨.inr ⟨q, hq⟩, e⟩
  have hQs : Surjective Q := fun x => by
    rcases h.mem_range_or x with ⟨y, hy⟩ | ⟨q, hq, e⟩
    · exact ⟨.inl y, hy⟩
    · exact ⟨.inr ⟨q, hq⟩, e⟩
  have hmix : ∀ (y : T.carrier) (x : ↥(boxExterior 2 2)), j' (F y) = ψ' x ↔ j y = ψ x :=
    fun y x => by
      constructor
      · intro e
        obtain ⟨q, hx, hy⟩ := h'.exists_param_of_eq x.2 e
        rw [F.injective (hy.trans (hp q).symm), hx]
        exact h.param q
      · intro e
        obtain ⟨q, hx, rfl⟩ := h.exists_param_of_eq x.2 e
        rw [hp, hx]
        exact h'.param q
  have hfib : ∀ y y', P y = P y' ↔ Q y = Q y' := by
    rintro (y | x) (y' | x')
    · exact (h'.embedding.injective.comp F.injective).eq_iff.trans h.embedding.injective.eq_iff.symm
    · exact hmix y x'
    · exact eq_comm.trans ((hmix y' x).trans eq_comm)
    · exact (h'.exterior_spec.2.eq_iff (h'.exterior_off _ x.2) (h'.exterior_off _ x'.2)).trans
        (h.exterior_spec.2.eq_iff (h.exterior_off _ x.2) (h.exterior_off _ x'.2)).symm
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_of_fibres_eq hP hPs hQ hQs hfib
  refine ⟨Θ, fun q hq => hΘ (.inr ⟨q, hq⟩), fun a t ht' w hw => ?_⟩
  have e := hΘ (.inl (T.tube a (⟨t, ht'⟩, ⟨w, mem_closedBall_zero_iff.2 (hw.trans one_le_two)⟩)))
  rw [show P (.inl _) = j' (F _) from rfl, ht a _ hw, h'.tube] at e
  exact e.trans (h.tube a _)

end IsCappedGluing

end FiniteTypeFoundations.RelativeKirby

end
