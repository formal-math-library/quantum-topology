/-
Parts of the boundary of a sutured manifold bordered by circles of the collars.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Surface.DiscOfLoop
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Port.Topology.CircleInjective
import Canon.Lemmas.Sutured.SideSurface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# Bordered parts of the boundary

A compact connected part of the boundary of a sutured manifold which is one half `a ≤ σ t` of
some of the collars and is a neighbourhood in the boundary of its points off the circles `t = σ a`
is a compact surface of some type `(g, n, 0)` with these circles as boundary.  If such a circle is
null homotopic in the part then the part is an embedded disc with that circle as rim.

## Main results

* `Sutured.SuturedManifold.IsBorderedPart.exists_isOfType`: the type.
* `Sutured.SuturedManifold.IsBorderedPart.exists_disc`: the disc.
* `Sutured.SuturedManifold.IsBorderedPart.eq_of_homeomorph_closedBall`: a disc has one circle.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

/-- The half plane as a product. -/
private def halfPlane : EuclideanSpace ℝ (Fin 1) × Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![(p.2 : ℝ), p.1 0], p.2.2⟩
  invFun x := (WithLp.toLp 2 fun _ => x.1 1, ⟨x.1 0, x.2⟩)
  left_inv p := Prod.ext (PiLp.ext fun i => by
    obtain rfl := Subsingleton.elim i 0
    rfl) rfl
  right_inv x := Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  continuous_toFun := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × Ici (0 : ℝ) => (p.2 : ℝ) := by
      fun_prop
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × Ici (0 : ℝ) => p.1 0 := by
      fun_prop
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × Ici (0 : ℝ) =>
        ![(p.2 : ℝ), p.1 0] := continuous_pi (Fin.forall_fin_two.2 ⟨h0, h1⟩)
    exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp h2) _
  continuous_invFun := by
    have hv : Continuous fun x : EuclideanHalfSpace 2 => x.1 := continuous_subtype_val
    have hi : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i =>
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i).comp hv
    have h1 : Continuous fun (x : EuclideanHalfSpace 2) (_ : Fin 1) => x.1 1 :=
      continuous_pi fun _ => hi 1
    have h2 : Continuous fun x : EuclideanHalfSpace 2 => (⟨x.1 0, x.2⟩ : Ici (0 : ℝ)) :=
      (hi 0).subtype_mk _
    exact ((PiLp.continuous_toLp 2 fun _ : Fin 1 => ℝ).comp h1).prodMk h2

/-- A chart of a space embedded as an open part of `Q` is a chart of `Q`. -/
private theorem exists_chart {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace H] {Q : Set Y} {κ : X → Y} (hκ : IsEmbedding κ) (hQ : ∀ x, κ x ∈ Q)
    (hn : ∀ x, range κ ∈ 𝓝[Q] (κ x)) (e : OpenPartialHomeomorph X H) {x : X}
    (hx : x ∈ e.source) {y : Q} (hy : κ x = y) :
    ∃ c : OpenPartialHomeomorph Q H, y ∈ c.source := by
  have hj : IsOpenEmbedding (codRestrict κ Q hQ) := by
    refine ⟨hκ.codRestrict Q hQ, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [mem_nhds_subtype_iff_nhdsWithin, ← range_comp]
    exact hn x
  obtain rfl : codRestrict κ Q hQ x = y := Subtype.ext hy
  have : Nonempty X := ⟨x⟩
  let E := hj.toOpenPartialHomeomorph _
  have hE : x ∈ E.source := mem_univ x
  refine ⟨E.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨E.map_source hE, ?_⟩
  show E.symm (E x) ∈ e.source
  rw [E.left_inv hE]
  exact hx

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- A collar of an annulus is an open embedding into the boundary. -/
theorem isOpenEmbedding_collar (i : Fin γ.numAnnuli) :
    IsOpenEmbedding fun p : Circle × ℝ =>
      (⟨γ.collar i p, γ.collar_subset i (mem_range_self p)⟩ : (𝓡∂ 3).boundary M) := by
  refine γ.isOpenEmbedding_collars.comp (g := fun q : (Fin γ.numAnnuli × Circle) × ℝ => _)
    (f := fun p : Circle × ℝ => ((i, p.1), p.2)) ?_
  refine .of_continuous_injective_isOpenMap (by fun_prop)
    (fun a b h => Prod.ext (congrArg (fun r : (Fin γ.numAnnuli × Circle) × ℝ => r.1.2) h)
      (congrArg (fun r : (Fin γ.numAnnuli × Circle) × ℝ => r.2) h)) fun V hV => ?_
  rw [show (fun p : Circle × ℝ => ((i, p.1), p.2)) '' V =
      (fun q : (Fin γ.numAnnuli × Circle) × ℝ => (q.1.1, (q.1.2, q.2))) ⁻¹' ({i} ×ˢ V) by
    ext ⟨⟨j, z⟩, t⟩
    simp [eq_comm, and_comm]]
  exact ((isOpen_discrete _).prod hV).preimage (by fun_prop)

/-- A part of the boundary which in the collars of `I` is the half `a ≤ σ t` and is a neighbourhood
in the boundary of its other points. -/
structure IsBorderedPart (σ a : ℝ) (I : Set (Fin γ.numAnnuli)) (Q : Set M) : Prop where
  sq_eq_one : σ * σ = 1
  isCompact : IsCompact Q
  isConnected : IsConnected Q
  subset_boundary : Q ⊆ (𝓡∂ 3).boundary M
  mem_iff : ∀ i ∈ I, ∀ p, γ.collar i p ∈ Q ↔ a ≤ σ * p.2
  mem_nhds_or : ∀ y ∈ Q,
    Q ∈ 𝓝[(𝓡∂ 3).boundary M] y ∨ ∃ i ∈ I, ∃ z, y = γ.collar i (z, σ * a)

namespace IsBorderedPart

variable {γ} {σ a : ℝ} {I : Set (Fin γ.numAnnuli)} {Q : Set M} (h : γ.IsBorderedPart σ a I Q)

include h

theorem mem_circle {i : Fin γ.numAnnuli} (hi : i ∈ I) (z : Circle) :
    γ.collar i (z, σ * a) ∈ Q :=
  (h.mem_iff i hi _).2 (by rw [← mul_assoc, h.sq_eq_one, one_mul])

/-- The circle of a bordered part in the collar `i`. -/
def circle {i : Fin γ.numAnnuli} (hi : i ∈ I) : C(Circle, Q) :=
  ⟨fun z => ⟨γ.collar i (z, σ * a), h.mem_circle hi z⟩,
    ((γ.collar i).contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩

theorem circle_injective {i : Fin γ.numAnnuli} (hi : i ∈ I) : Injective (h.circle hi) :=
  fun _ _ e => congrArg Prod.fst ((γ.collar_isEmbedding i).injective (congrArg Subtype.val e))

/-- **The type of a bordered part.** -/
theorem exists_isOfType :
    ∃ g n, Surface.IsOfType ↥Q g n 0 ∧ (I.Nonempty → 1 ≤ n) ∧
      ∀ y : Q, ¬ Surface.IsPlanarAt y ↔ ∃ i ∈ I, ∃ z, (y : M) = γ.collar i (z, σ * a) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have horO : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩
  obtain ⟨x₀, hx₀⟩ := h.isConnected.nonempty
  let B : Set M := (𝓡∂ 3).boundary M
  let b₀ : B := ⟨x₀, h.subset_boundary hx₀⟩
  -- the component of the boundary
  have hcomp : ∀ S : Set M, Canon.manifoldBoundary 3 M = S → ∀ x : S,
      Canon.IsClosedTopologicalManifold 2 (connectedComponent x) ∧
      Canon.IsOrientableManifold 2 (connectedComponent x) ∧ LocallyConnectedSpace S := by
    rintro S rfl
    have := (horO.1.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    exact fun x => ⟨horO.isClosedTopologicalManifold_boundaryComponent x,
      horO.isOrientableManifold_boundaryComponent x, inferInstance⟩
  obtain ⟨hYc, hYo, hlc⟩ := hcomp B Canon.manifoldBoundary_eq_boundary b₀
  have := hYc.secondCountable
  have hopen : IsOpen (connectedComponent b₀) := isOpen_connectedComponent
  have hQY : ∀ (y : B), (y : M) ∈ Q → y ∈ connectedComponent b₀ := fun y hy => by
    have hpre : IsPreconnected (Subtype.val ⁻¹' Q : Set B) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
      · exact h.isConnected.isPreconnected
      · exact fun w hw => ⟨⟨w, h.subset_boundary hw⟩, rfl⟩
    exact hpre.subset_connectedComponent hx₀ hy
  -- the collars
  let G : I → Circle × ℝ → B := fun i p =>
    ⟨γ.collar i (p.1, σ * (a + p.2)), γ.collar_subset _ (mem_range_self _)⟩
  have hσ : σ ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one
  have hG : ∀ i, IsOpenEmbedding (G i) := fun i => (γ.isOpenEmbedding_collar i).comp
    (g := fun p : Circle × ℝ => (⟨γ.collar i p, γ.collar_subset _ (mem_range_self p)⟩ : B))
    ((Homeomorph.refl Circle).prodCongr
      ((Homeomorph.addLeft a).trans (Homeomorph.mulLeft₀ σ hσ))).isOpenEmbedding
  have hGQ : ∀ i p, (G i p : M) ∈ Q ↔ 0 ≤ p.2 := fun i p => by
    refine (h.mem_iff i i.2 _).trans ?_
    show a ≤ σ * (σ * (a + p.2)) ↔ _
    rw [← mul_assoc, h.sq_eq_one, one_mul, le_add_iff_nonneg_right]
  have hGY : ∀ i p, G i p ∈ connectedComponent b₀ := fun i p => by
    rw [connectedComponent_eq (hQY (G i (1, 0)) ((hGQ i _).2 le_rfl))]
    exact (isPreconnected_range (hG i).continuous).subset_connectedComponent
      (mem_range_self _) (mem_range_self _)
  let κ : I → Circle × ℝ → connectedComponent b₀ := fun i p => ⟨G i p, hGY i p⟩
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun i =>
    .of_comp _ hopen.isOpenEmbedding_subtypeVal (hG i)
  let f : connectedComponent b₀ → M := fun y => ((y : B) : M)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hfQ : f '' (f ⁻¹' Q) = Q := image_preimage_eq_of_subset fun w hw =>
    ⟨⟨⟨w, h.subset_boundary hw⟩, hQY _ hw⟩, rfl⟩
  obtain ⟨g, n, htype, hpl⟩ := BordismPresentation.Markings.exists_isOfType_of_collars
    (Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hYc.interior_eq_univ) hYo hκ
    (fun i j hij => disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1
      (γ.collar_disjoint (Subtype.coe_ne_coe.2 hij)) (mem_range_self (p.1, σ * (a + p.2)))
      ⟨(q.1, σ * (a + q.2)), congrArg f (hq.trans hp.symm)⟩)
    (Q := f ⁻¹' Q) (hf.isCompact_iff.2 (by rw [hfQ]; exact h.isCompact))
    ⟨⟨⟨b₀, mem_connectedComponent⟩, hx₀⟩,
      hf.isInducing.isPreconnected_image.1 (by rw [hfQ]; exact h.isConnected.isPreconnected)⟩
    hGQ fun y hy => (h.mem_nhds_or _ hy).imp
      (fun hn => mem_interior_iff_mem_nhds.2 (continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((preimage_coe_mem_nhds_subtype (s := B) (a := y.1)).2 hn)))
      fun ⟨i, hi, z, hz⟩ => ⟨⟨i, hi⟩, z, hf.injective (by
        show γ.collar i (z, σ * (a + 0)) = f y
        rw [add_zero]
        exact hz.symm)⟩
  let e : ↥(f ⁻¹' Q) ≃ₜ ↥Q := (hf.homeomorphImage _).trans (Homeomorph.setCongr hfQ)
  have he : ∀ y, (e y : M) = f y := fun _ => rfl
  have hiff : ∀ y : Q,
      ¬ Surface.IsPlanarAt y ↔ ∃ i ∈ I, ∃ z, (y : M) = γ.collar i (z, σ * a) := fun y => by
    rw [← e.apply_symm_apply y, Surface.isPlanarAt_homeomorph_iff, hpl, he]
    refine ⟨fun ⟨i, z, hz⟩ => ⟨i, i.2, z, ?_⟩, fun ⟨i, hi, z, hz⟩ => ⟨⟨i, hi⟩, z, hf.injective ?_⟩⟩
    · rw [← hz]
      show γ.collar i (z, σ * (a + 0)) = _
      rw [add_zero]
    · rw [hz]
      show γ.collar i (z, σ * (a + 0)) = _
      rw [add_zero]
  refine ⟨g, n, htype.of_homeomorph e, fun ⟨i, hi⟩ => Nat.one_le_iff_ne_zero.2 fun hn => ?_,
    hiff⟩
  exact (hiff (h.circle hi 1)).2 ⟨i, hi, 1, rfl⟩
    ((htype.of_homeomorph e).forall_isPlanarAt_iff.2 hn _)

theorem isTopologicalManifoldWithBoundary :
    Canon.IsTopologicalManifoldWithBoundary 2 Q := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have horO : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩
  let B : Set M := (𝓡∂ 3).boundary M
  have hB : ∀ S : Set M, Canon.manifoldBoundary 3 M = S →
      Canon.IsTopologicalManifoldWithBoundary 2 S := by
    rintro S rfl
    exact (horO.1.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary
  obtain ⟨_, _, hch⟩ := hB B Canon.manifoldBoundary_eq_boundary
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  rcases h.mem_nhds_or y y.2 with hn | ⟨i, hi, z, hz⟩
  · -- a chart of the boundary
    let b : B := ⟨y, h.subset_boundary y.2⟩
    obtain ⟨e, he⟩ := hch b
    let U : TopologicalSpace.Opens B := ⟨interior (Subtype.val ⁻¹' Q), isOpen_interior⟩
    have hb : b ∈ interior (Subtype.val ⁻¹' Q : Set B) :=
      mem_interior_iff_mem_nhds.2 ((preimage_coe_mem_nhds_subtype (s := B) (a := b)).2 hn)
    let u₀ : U := ⟨b, hb⟩
    have hne : Nonempty U := ⟨u₀⟩
    let κ : U → M := fun u => ((u : B) : M)
    have hκ : IsEmbedding κ := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hκQ : ∀ u, κ u ∈ Q := fun u => by
      have hu : u.1 ∈ (Subtype.val ⁻¹' Q : Set B) := interior_subset u.2
      exact hu
    have hκn : ∀ u, range κ ∈ 𝓝[Q] (κ u) := fun u => by
      have h1 := mem_nhds_subtype_iff_nhdsWithin.1 (U.isOpen.mem_nhds u.2)
      refine Filter.mem_of_superset (nhdsWithin_mono _ h.subset_boundary h1) ?_
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    have he' : u₀ ∈ (e.subtypeRestr hne).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact he
    exact exists_chart hκ hκQ hκn (e.subtypeRestr hne) he' rfl
  · -- a chart of the half collar
    have hσ : σ ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one
    let κ : Circle × Ici (0 : ℝ) → M := fun p => γ.collar i (p.1, σ * (a + (p.2 : ℝ)))
    have h0 : IsEmbedding (Prod.map id Subtype.val : Circle × Ici (0 : ℝ) → Circle × ℝ) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    have h1 := (γ.collar_isEmbedding i).comp (((Homeomorph.refl Circle).prodCongr
      ((Homeomorph.addLeft a).trans (Homeomorph.mulLeft₀ σ hσ))).isEmbedding.comp h0)
    have hκ : IsEmbedding κ := h1
    have hκQ : ∀ p, κ p ∈ Q := fun p => (h.mem_iff i hi _).2 (by
      show a ≤ σ * (σ * (a + (p.2 : ℝ)))
      rw [← mul_assoc, h.sq_eq_one, one_mul]
      exact le_add_of_nonneg_right p.2.2)
    have hκn : ∀ p, range κ ∈ 𝓝[Q] (κ p) := fun p => by
      have h2 := (γ.isOpenEmbedding_collar i).isOpen_range.mem_nhds
        (mem_range_self (p.1, σ * (a + (p.2 : ℝ))))
      filter_upwards [nhdsWithin_mono _ h.subset_boundary
        (mem_nhds_subtype_iff_nhdsWithin.1 h2), self_mem_nhdsWithin] with x hx hxQ
      obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hx
      have hq : a ≤ σ * q.2 := (h.mem_iff i hi q).1 hxQ
      exact ⟨(q.1, ⟨σ * q.2 - a, sub_nonneg.2 hq⟩), by
        show γ.collar i (q.1, σ * (a + (σ * q.2 - a))) = γ.collar i q
        rw [add_sub_cancel, ← mul_assoc, h.sq_eq_one, one_mul]⟩
    let p₀ : Circle × Ici (0 : ℝ) := (z, ⟨0, le_refl (0 : ℝ)⟩)
    let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (Ici (0 : ℝ))) p₀
    have he : p₀ ∈ e.source := mem_chart_source _ _
    have hy : κ p₀ = y := by
      show γ.collar i (z, σ * (a + 0)) = (y : M)
      rw [add_zero]
      exact hz.symm
    exact exists_chart hκ hκQ hκn (e.transHomeomorph halfPlane) (x := p₀) he hy

/-- A bordered part that is a disc has only one circle. -/
theorem eq_of_homeomorph_closedBall (e : Q ≃ₜ closedBall (0 : ℂ) 1) {i j : Fin γ.numAnnuli}
    (hi : i ∈ I) (hj : j ∈ I) : i = j := by
  obtain ⟨g, n, -, -, hiff⟩ := h.exists_isOfType
  have hnorm : ∀ (k : Fin γ.numAnnuli) (hk : k ∈ I) z, ‖(e (h.circle hk z) : ℂ)‖ = 1 :=
    fun k hk z => by
    have h1 : ‖(e (h.circle hk z) : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (e _).2
    refine h1.antisymm (not_lt.1 fun hlt => ?_)
    exact (hiff _).2 ⟨k, hk, z, rfl⟩
      ((Surface.isPlanarAt_homeomorph_iff e).1 ((Knot.isPlanarAt_complex_closedBall_iff _).2 hlt))
  let r : ∀ k ∈ I, Circle → Circle := fun k hk z =>
    ⟨(e (h.circle hk z) : ℂ), mem_sphere_zero_iff_norm.2 (hnorm k hk z)⟩
  have hr : Continuous (r i hi) :=
    (continuous_subtype_val.comp (e.continuous.comp (h.circle hi).continuous)).subtype_mk _
  obtain ⟨w, hw⟩ := Port.surjective_of_injective_circle hr (fun u v huv => h.circle_injective hi
    (e.injective (Subtype.ext (congrArg Subtype.val huv :)))) (r j hj 1)
  by_contra hij
  have := congrArg Subtype.val (e.injective (Subtype.ext (congrArg Subtype.val hw :)))
  exact disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self (w, σ * a)) ⟨(1, σ * a), this.symm⟩

/-- **The disc.**  If a circle of a bordered part is null homotopic in it then the part is an
embedded disc with that circle as rim. -/
theorem exists_disc {i : Fin γ.numAnnuli} (hi : i ∈ I) (hnull : (h.circle hi).Nullhomotopic) :
    ∃ f : closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧ range f = Q ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = range fun z => γ.collar i (z, σ * a) := by
  classical
  obtain ⟨d, hd, hrim⟩ := Manifold3.boundsDisk_range_of_nullhomotopic
    h.isTopologicalManifoldWithBoundary (h.circle_injective hi) hnull
  let f : closedBall (0 : ℂ) 1 → M := fun z => d z
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp hd
  have hfrim : f '' {z | ‖(z : ℂ)‖ = 1} = range fun z => γ.collar i (z, σ * a) := by
    rw [show f = Subtype.val ∘ d from rfl, image_comp, hrim, ← range_comp]
    rfl
  refine ⟨f, hf, ?_, hfrim⟩
  let B : Set M := (𝓡∂ 3).boundary M
  have hQB : Q ⊆ B := h.subset_boundary
  -- the open disc is open in the boundary
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin (3 - 1))) B :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have : Nonempty B := ⟨⟨f ⟨0, by simp⟩, hQB (d _).2⟩⟩
  let F : ℂ → B := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨f ⟨z, hz⟩, hQB (d _).2⟩
    else Classical.arbitrary B
  have hFf : ∀ z : closedBall (0 : ℂ) 1, (F z : M) = f z := fun z => by
    simp only [F, dif_pos z.2]
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk hf.continuous fun z => hQB (d z).2).congr fun z =>
      Subtype.ext (hFf z).symm
  have hFi : InjOn F (ball 0 1) := fun u hu v hv huv => by
    have := congrArg Subtype.val huv
    rw [hFf ⟨u, ball_subset_closedBall hu⟩, hFf ⟨v, ball_subset_closedBall hv⟩] at this
    exact congrArg Subtype.val (hf.injective this)
  have hO : IsOpen (F '' ball 0 1) :=
    Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3 - 1) (by simp) isOpen_ball
      (hFc.mono ball_subset_closedBall) hFi
  set O : Set B := F '' ball 0 1
  set C : Set B := F '' closedBall 0 1
  have hC : IsClosed C := ((isCompact_closedBall 0 1).image_of_continuousOn hFc).isClosed
  have hCf : Subtype.val '' C = range f := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, (hFf ⟨z, hz⟩).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨F z, ⟨z, z.2, rfl⟩, hFf z⟩
  have hCmem : ∀ y : B, y ∈ C ↔ (y : M) ∈ range f := fun y => by
    rw [← hCf, Subtype.val_injective.mem_set_image]
  -- the collar above the circle lies in the disc
  have hσ := h.sq_eq_one
  let κ : Circle × ℝ → B := fun p => ⟨γ.collar i p, γ.collar_subset i (mem_range_self p)⟩
  have hκ : IsOpenEmbedding κ := γ.isOpenEmbedding_collar i
  have hin : ∀ p, κ p ∈ C → κ p ∉ O → σ * p.2 = a := fun p ⟨z, hz, hzp⟩ hpO => by
    have hn : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun hlt =>
      hpO ⟨z, mem_ball_zero_iff.2 hlt, hzp⟩)
    obtain ⟨w, hw⟩ := hfrim.subset ⟨⟨z, hz⟩, hn, rfl⟩
    have e := (γ.collar_isEmbedding i).injective
      (hw.trans ((hFf ⟨z, hz⟩).symm.trans (congrArg Subtype.val hzp)))
    rw [← e]
    show σ * (σ * a) = a
    rw [← mul_assoc, hσ, one_mul]
  let A : Set (Circle × ℝ) := univ ×ˢ ((fun t => σ * t) ⁻¹' Ioi a)
  have hA : IsPreconnected (κ '' A) :=
    (isPreconnected_univ.prod ((convex_Ioi a).linear_preimage
      (σ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).isPreconnected).image _ hκ.continuous.continuousOn
  have hAC : κ '' A ⊆ C := by
    rcases hA.subset_or_subset hO hC.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (by
        rintro _ ⟨p, hp, rfl⟩
        by_cases hpC : κ p ∈ C
        · exact .inl (by_contra fun hpO => (ne_of_gt hp.2) (hin p hpC hpO))
        · exact .inr hpC) with hsub | hsub
    · exact hsub.trans (image_mono ball_subset_closedBall)
    -- otherwise the disc misses the collar near its rim
    obtain ⟨z₀, hz₀, hz₀e⟩ := hfrim.superset ⟨1, rfl⟩
    have hr : (z₀ : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact z₀.2
    have hnhds : F ⁻¹' range κ ∈ 𝓝[ball 0 1] (z₀ : ℂ) :=
      nhdsWithin_mono _ ball_subset_closedBall (hFc _ z₀.2 (hκ.isOpen_range.mem_nhds
        ⟨(1, σ * a), Subtype.ext (hz₀e.symm.trans (hFf z₀).symm)⟩))
    have := mem_closure_iff_nhdsWithin_neBot.1 hr
    obtain ⟨v, ⟨p, hp⟩, hv⟩ := Filter.nonempty_of_mem (Filter.inter_mem hnhds self_mem_nhdsWithin)
    have hvf : (F v : M) = f ⟨v, ball_subset_closedBall hv⟩ := hFf ⟨v, _⟩
    have hge : a ≤ σ * p.2 := (h.mem_iff i hi p).1 (by
      rw [show γ.collar i p = (F v : M) from congrArg Subtype.val hp, hvf]
      exact (d _).2)
    rcases hge.lt_or_eq with hgt | heq
    · exact absurd (hp ▸ mem_image_of_mem F (ball_subset_closedBall hv) : κ p ∈ C)
        (hsub ⟨p, ⟨trivial, hgt⟩, rfl⟩)
    · exfalso
      have hp2 : p.2 = σ * a := by rw [heq, ← mul_assoc, hσ, one_mul]
      obtain ⟨u, hu, hue⟩ := hfrim.superset ⟨p.1, rfl⟩
      have : u = ⟨v, ball_subset_closedBall hv⟩ := hf.injective (hue.trans (by
        show γ.collar i (p.1, σ * a) = _
        rw [← hp2, ← hvf, ← hp]))
      subst this
      exact absurd (mem_ball_zero_iff.1 hv) (by rw [show ‖v‖ = 1 from hu]; exact lt_irrefl _)
  -- so the disc is clopen in the part
  have hop : IsOpen (Subtype.val ⁻¹' range f : Set Q) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rw [preimage_coe_mem_nhds_subtype]
    obtain ⟨z, hz⟩ := hy
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | heq
    · have h1 : C ∈ 𝓝 (⟨y, hQB y.2⟩ : B) := Filter.mem_of_superset
        (hO.mem_nhds ⟨z, mem_ball_zero_iff.2 hlt, Subtype.ext ((hFf z).trans hz)⟩)
        (image_mono ball_subset_closedBall)
      have h2 := mem_nhds_subtype_iff_nhdsWithin.1 h1
      rw [hCf] at h2
      exact nhdsWithin_mono _ hQB h2
    · obtain ⟨w, hw⟩ := hfrim.subset ⟨z, heq, rfl⟩
      have h1 : range κ ∈ 𝓝 (⟨y, hQB y.2⟩ : B) :=
        hκ.isOpen_range.mem_nhds ⟨(w, σ * a), Subtype.ext (hw.trans hz)⟩
      filter_upwards [nhdsWithin_mono _ hQB (mem_nhds_subtype_iff_nhdsWithin.1 h1),
        self_mem_nhdsWithin] with x hx hxQ
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hx
      rcases ((h.mem_iff i hi p).1 hxQ).lt_or_eq with hgt | heq'
      · exact (hCmem _).1 (hAC ⟨p, ⟨trivial, hgt⟩, rfl⟩)
      · obtain ⟨u, -, hu⟩ := hfrim.superset ⟨p.1, rfl⟩
        exact ⟨u, hu.trans (by
          show γ.collar i (p.1, σ * a) = γ.collar i p
          rw [heq', ← mul_assoc, hσ, one_mul])⟩
  have hcl : IsClosed (Subtype.val ⁻¹' range f : Set Q) :=
    (isCompact_range hf.continuous).isClosed.preimage continuous_subtype_val
  have : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.1 h.isConnected.isPreconnected
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨d ⟨0, by simp⟩, mem_range_self _⟩
  refine subset_antisymm (range_subset_iff.2 fun z => (d z).2) fun y hy => ?_
  have : (⟨y, hy⟩ : Q) ∈ (Subtype.val ⁻¹' range f : Set Q) := huniv ▸ mem_univ _
  exact this

end IsBorderedPart

end Sutured.SuturedManifold
