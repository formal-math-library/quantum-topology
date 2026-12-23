/-
Pointed diagrams placed on a side of a three-manifold together with the shadows of a knot.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Diagrams placed with the shadows of a knot

A diagram with any number of pairs of basepoints is arc placed for a knot when it is placed at a
side off the knot, the knot crosses the frontier exactly at the basepoints, and each of its arcs
in the two sides is homotopic rel ends, off the rest of the knot, to a path on the surface which
misses the circles of that side.  Only paths and homotopies enter, so the property is carried
along the moves of diagrams and does not see the choice of the shadows.

This is bookkeeping of the proof that extra pairs of basepoints are free stabilisations.

## Main definitions

* `FloerAnalysis.BP.HasShadow K A e avoid θ θ'`: the arc over `[θ, θ']` has a shadow off `avoid`.
* `FloerAnalysis.BP.IsArcPlaced D z K U e`: arc placed diagrams.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.change`: another diagram on the same surface.
* `FloerAnalysis.BP.IsArcPlaced.of_areDiffeomorphic`: diffeomorphic diagrams.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3}

/-- The arc of `K` over the angles from `θ` to `θ'` has a shadow off `avoid` on the surface
mapped by `e`, inside `A`: a path `σ` which misses `avoid`, and a homotopy `G` rel ends inside
`A` from the image of the path to the arc which meets the knot only in the arc itself. -/
def HasShadow {S : Type*} [TopologicalSpace S] (K : Circle → M.carrier) (A : Set M.carrier)
    (e : S → M.carrier) (avoid : Set S) (θ θ' : ℝ) : Prop :=
  ∃ (σ : ℝ → S) (G : ℝ × ℝ → M.carrier), ContinuousOn σ (Icc 0 1) ∧
    ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      G (s, 0) = e (σ s) ∧ G (s, 1) = K (Circle.exp ((1 - s) * θ + s * θ'))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (Circle.exp θ) ∧ G (1, t) = K (Circle.exp θ')) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K

/-- The diagram `D` with the further points `z` is *arc placed* at `U` for the knot `K` by `e`:
it is placed at the side `U` off the knot, which meets the frontier exactly in the images of
`w` and `z`, leaving `U` at the former and coming back at the latter, and the arc that ends at
a basepoint has a shadow off the lower circles, the arc that begins there one off the upper
circles. -/
structure IsArcPlaced (D : PointedDiagram) (z : Set D.Surface) (K : Circle → M.carrier)
    (U : Set M.carrier) (e : D.Surface → M.carrier) : Prop extends IsPlaced D (range K) U e where
  isSide : IsSide U
  crossesOut : ∀ i, CrossesOut K U (e (D.w i))
  crossesIn : ∀ x ∈ z, CrossesIn K U (e x)
  inter_eq : range K ∩ frontier U = e '' (range D.w ∪ z)
  lower_arc : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ) ∈ e '' z ∧
    K (Circle.exp θ') = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U) ∧
    HasShadow K (closure U) e (⋃ j, range (D.lower j)) θ θ'
  upper_arc : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ') ∈ e '' z ∧
    K (Circle.exp θ) = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ closure U) ∧
    HasShadow K Uᶜ e (⋃ j, range (D.upper j)) θ θ'

/-- A shadow off a set is one off every smaller set. -/
theorem HasShadow.mono {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid avoid' : Set S} {θ θ' : ℝ}
    (h : HasShadow K A e avoid θ θ') (hs : avoid' ⊆ avoid) : HasShadow K A e avoid' θ θ' :=
  let ⟨σ, G, hσ, hG, hav, h⟩ := h
  ⟨σ, G, hσ, hG, fun s hs' hm => hav s hs' (hs hm), h⟩

/-- A homeomorphism of surfaces carries shadows. -/
theorem HasShadow.transfer {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {K : Circle → M.carrier} {A : Set M.carrier} {e : S → M.carrier} {e' : S' → M.carrier}
    {avoid : Set S} {θ θ' : ℝ} (h : HasShadow K A e avoid θ θ') (φ : S ≃ₜ S')
    (he : ∀ x, e' (φ x) = e x) : HasShadow K A e' (φ '' avoid) θ θ' := by
  obtain ⟨σ, G, hσ, hG, hav, hends, hrest⟩ := h
  exact ⟨φ ∘ σ, G, φ.continuous.comp_continuousOn hσ, hG,
    fun s hs hm => hav s hs (φ.injective.mem_set_image.1 hm),
    fun s hs => ⟨(hends s hs).1.trans (he _).symm, (hends s hs).2⟩, hrest⟩

/-- A side is open. -/
theorem isOpen_of_isSide {U : Set M.carrier} (h : IsSide U) : IsOpen U := by
  obtain ⟨N, hN⟩ := h
  induction hN with
  | refl => exact N.middle.isOpen_lowSide
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hAB
    exact (hψ.timeDiffeo 1).toHomeomorph.isOpenMap A ih

/-- Another diagram on a surface identified with that of a placed one is placed there when its
circles bound in the two sides off the set. -/
theorem _root_.FloerAnalysis.MOV.IsPlaced.change {D D' : PointedDiagram} {K U : Set M.carrier}
    {e : D.Surface → M.carrier} (h : IsPlaced D K U e)
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hl : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U \ K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (φ.symm (D'.lower i u)))
    (hu : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ \ K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (φ.symm (D'.upper i u))) :
    IsPlaced D' K U (e ∘ φ.symm) := by
  refine { isEmbedding := h.isEmbedding.comp φ.symm.toHomeomorph.isEmbedding
           contMDiff := h.contMDiff.comp φ.symm.contMDiff
           injective_mfderiv := fun x => ?_
           range_eq := ?_
           oriented := fun x v hv => ?_
           lower_null := hl
           upper_null := hu }
  · rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (φ.symm.contMDiff.mdifferentiable (by simp) x)]
    exact (h.injective_mfderiv _).comp (MOV.injective_mfderiv φ.symm x)
  · rw [(show Surjective φ.symm from φ.symm.surjective).range_comp]
    exact h.range_eq
  · have f1 := h.oriented (φ.symm x) v hv
    set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      differential 𝓘(ℝ, ℂ) (𝓡 3) e (φ.symm x) with hA
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm x with hL
    have hde : differential 𝓘(ℝ, ℂ) (𝓡 3) (e ∘ φ.symm) x = A.comp L :=
      differential_comp (h.contMDiff.mdifferentiable (by simp) _)
        (φ.symm.contMDiff.mdifferentiable (by simp) _)
    have hsplit : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [hde]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hsplit (L 1), hsplit (L Complex.I)]
    obtain ⟨f, hf, ho, hf1⟩ := f1
    refine ⟨f, hf, ho, ?_⟩
    rw [alternating_pair_eq]
    refine mul_pos (lt_of_lt_of_eq (det_mfderiv_symm_pos φ (fun y => hφ y (mem_univ y)) x)
      ((det_eq_im_conj_mul L).trans ?_)) hf1
    simp [Complex.mul_im]
    ring

/-- A map which carries the circles of one family to those of another carries their union to the
union. -/
theorem image_iUnion_range_eq {S S' : Type*} {ι κ : Type*} (φ : S → S')
    (c : ι → Circle → S) (c' : κ → Circle → S')
    (hr : (range fun i => range (φ ∘ c i)) = range (range ∘ c')) :
    φ '' (⋃ i, range (c i)) = ⋃ i, range (c' i) := by
  rw [image_iUnion, ← sUnion_range, ← sUnion_range]
  exact congrArg sUnion ((congrArg range (funext fun i => (range_comp φ (c i)).symm)).trans hr)

/-- The preimage of a circle of the new family is a circle of the old one. -/
theorem exists_symm_range_subset {S S' : Type*} {ι κ : Type*} (φ : S ≃ S')
    (c : ι → Circle → S) (c' : κ → Circle → S')
    (hr : (range fun i => range (φ ∘ c i)) = range (range ∘ c')) (i : κ) :
    ∃ j, range (φ.symm ∘ c' i) ⊆ range (c j) := by
  obtain ⟨j, hj⟩ := hr.ge (mem_range_self i)
  refine ⟨j, ?_⟩
  rw [range_comp, ← show range (φ ∘ c j) = range (c' i) from hj, range_comp, image_image]
  exact (image_congr fun x _ => φ.symm_apply_apply x).trans (image_id _) |>.le

namespace IsArcPlaced

variable {D : PointedDiagram} {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- The marked points go to the knot. -/
theorem mark_mem_range (h : IsArcPlaced D z K U e) {x : D.Surface} (hx : x ∈ range D.w ∪ z) :
    e x ∈ range K :=
  (h.inter_eq.ge (mem_image_of_mem e hx)).1

/-- A point of the surface goes to the knot only when it is marked. -/
theorem mark_of_mem_range (h : IsArcPlaced D z K U e) {x : D.Surface} (hx : e x ∈ range K) :
    x ∈ range D.w ∪ z :=
  h.isEmbedding.injective.mem_set_image.1
    (h.inter_eq.le ⟨hx, h.range_eq.le (mem_range_self x)⟩)

/-- The lower circles go off the knot. -/
theorem lower_notMem_range (h : IsArcPlaced D z K U e) (i : Fin D.d) (u : Circle) :
    e (D.lower i u) ∉ range K := by
  obtain ⟨F, hF, hFu⟩ := h.lower_null i
  rw [← hFu ⟨u, circle_mem_closedBall u⟩ u rfl]
  exact (hF (mem_range_self _)).2

/-- The upper circles go off the knot. -/
theorem upper_notMem_range (h : IsArcPlaced D z K U e) (i : Fin D.d) (u : Circle) :
    e (D.upper i u) ∉ range K := by
  obtain ⟨F, hF, hFu⟩ := h.upper_null i
  rw [← hFu ⟨u, circle_mem_closedBall u⟩ u rfl]
  exact (hF (mem_range_self _)).2

/-- The further points are off all circles. -/
theorem notMem_circles (h : IsArcPlaced D z K U e) {x : D.Surface} (hx : x ∈ z) :
    x ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) := by
  rintro (hm | hm) <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hm
  · exact h.lower_notMem_range i u (h.mark_mem_range (Or.inr hx))
  · exact h.upper_notMem_range i u (h.mark_mem_range (Or.inr hx))

/-- Another diagram on a surface identified with that of an arc placed one is arc placed when
its circles bound in the two sides off the knot and every shadow gives one off them. -/
theorem change (h : IsArcPlaced D z K U e) {D' : PointedDiagram} {z' : Set D'.Surface}
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hw : φ '' range D.w = range D'.w) (hz : φ '' z = z')
    (hl : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U \ range K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (φ.symm (D'.lower i u)))
    (hu : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ \ range K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (φ.symm (D'.upper i u)))
    (hls : ∀ θ θ', HasShadow K (closure U) e (⋃ j, range (D.lower j)) θ θ' →
      HasShadow K (closure U) (e ∘ φ.symm) (⋃ j, range (D'.lower j)) θ θ')
    (hus : ∀ θ θ', HasShadow K Uᶜ e (⋃ j, range (D.upper j)) θ θ' →
      HasShadow K Uᶜ (e ∘ φ.symm) (⋃ j, range (D'.upper j)) θ θ') :
    IsArcPlaced D' z' K U (e ∘ φ.symm) := by
  have hsymm : ∀ x, e (φ.symm (φ x)) = e x := fun x => by rw [φ.symm_apply_apply]
  have hmarkw : ∀ i, ∃ j, (e ∘ φ.symm) (D'.w i) = e (D.w j) := fun i => by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw.ge (mem_range_self i)
    exact ⟨j, by rw [← hj]; exact hsymm _⟩
  have hzimg : (e ∘ φ.symm) '' z' = e '' z := by
    rw [← hz, image_image]
    exact image_congr fun x _ => hsymm x
  refine { toIsPlaced := h.toIsPlaced.change φ hφ hl hu
           isSide := h.isSide
           crossesOut := fun i => ?_
           crossesIn := fun x hx => ?_
           inter_eq := ?_
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · obtain ⟨j, hj⟩ := hmarkw i
    exact hj ▸ h.crossesOut j
  · obtain ⟨y, hy, hyx⟩ := hzimg.le (mem_image_of_mem _ hx)
    exact hyx ▸ h.crossesIn y hy
  · rw [h.inter_eq, ← hw, ← hz, ← image_union, image_image]
    exact image_congr fun x _ => (hsymm x).symm
  · obtain ⟨j, hj⟩ := hmarkw i
    obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.lower_arc j
    exact ⟨θ, θ', hlt, hzimg.ge h0, h1.trans hj.symm, hopen, hls θ θ' hsh⟩
  · obtain ⟨j, hj⟩ := hmarkw i
    obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.upper_arc j
    exact ⟨θ, θ', hlt, hzimg.ge h0, h1.trans hj.symm, hopen, hus θ θ' hsh⟩

/-- The same circle, parametrised again, bounds where the old one does. -/
theorem exists_disc_of_range (h : IsArcPlaced D z K U e) {A : Set M.carrier}
    {c g : Circle → D.Surface} (hc : IsEmbedding c) (hg : Continuous g) (hr : range g ⊆ range c)
    (hd : ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u)) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (g u) :=
  exists_disc_of_range_eq (f := e ∘ c) (g := e ∘ g) (h.isEmbedding.comp hc)
    (h.isEmbedding.continuous.comp hg) (by rw [range_comp, range_comp]; exact image_mono hr) hd

/-- A diagram diffeomorphic to an arc placed one is arc placed at the same side. -/
theorem of_areDiffeomorphic (h : IsArcPlaced D z K U e) {D' : PointedDiagram}
    {z' : Set D'.Surface} (hd : D.AreDiffeomorphic z D' z') :
    ∃ e', IsArcPlaced D' z' K U e' := by
  obtain ⟨φ, ⟨hφ, hlo, hup, hw⟩, hz⟩ := hd
  refine ⟨e ∘ φ.symm, h.change φ hφ hw hz (fun i => ?_) (fun i => ?_) (fun θ θ' hs => ?_)
    (fun θ θ' hs => ?_)⟩
  · obtain ⟨j, hj⟩ := exists_symm_range_subset φ.toEquiv _ _ hlo i
    exact h.exists_disc_of_range (D.lower_isSmoothEmbedding j).isEmbedding
      (φ.symm.continuous.comp (D'.lower_isSmoothEmbedding i).isEmbedding.continuous) hj
      (h.lower_null j)
  · obtain ⟨j, hj⟩ := exists_symm_range_subset φ.toEquiv _ _ hup i
    exact h.exists_disc_of_range (D.upper_isSmoothEmbedding j).isEmbedding
      (φ.symm.continuous.comp (D'.upper_isSmoothEmbedding i).isEmbedding.continuous) hj
      (h.upper_null j)
  · rw [← image_iUnion_range_eq φ _ _ hlo]
    exact hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)
  · rw [← image_iUnion_range_eq φ _ _ hup]
    exact hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)

end IsArcPlaced

end FloerAnalysis.BP

end
