/-
Invariant surfaces over injective surfaces of the orbit space of an exterior.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.LoopKernel
import Canon.Bridge.Proofs.SmithConjecture.Core.Model
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# The invariant surface over a surface of the orbit space

A two-sided surface of the orbit space of the exterior of an invariant tube, missing the image of
the boundary torus, lifts to the regular zero level of an invariant function off the knot, and so
to an invariant surface of a periodic polyhedron, covering the given surface with the orbits as
fibres.  If the surface is injective on fundamental groups, the invariant one is injective off
the axis: the exterior is a retract of the complement of the knot, and null-homotopies lift.  The
homeomorphism onto the polyhedron carries the preimage of the surface exactly onto the invariant
surface, so the sides correspond.

## Main results

* `SmithConjecture.isInjectiveOffAxis_of_homeomorph`: injectivity off the axis of a model.
* `SmithConjecture.exists_lifted_surface`: the invariant surface over a surface.
-/

open Set Function Filter Geometry
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SmithConjecture

open Canon

/-- A closed curve in the total space of a covering whose projection is null-homotopic is
null-homotopic. -/
theorem nullhomotopic_of_covering {A X Y : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [Nonempty A] [TopologicalSpace X] [TopologicalSpace Y] {q : C(X, Y)} (hq : IsCoveringMap q)
    {γ : C(A, X)} (h : (q.comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  obtain ⟨y, ⟨F⟩⟩ := h
  have h0 : ∀ a, F (0, a) = q (γ a) := fun a ↦ F.apply_zero a
  let G := hq.liftHomotopy F.toContinuousMap γ h0
  let a₀ := Classical.arbitrary A
  have hG : ∀ a, G (1, a) = G (1, a₀) := fun a ↦
    hq.const_of_comp (G.continuous.comp (Continuous.prodMk_right 1))
      (fun b b' ↦ by
        have h1 := fun c ↦ (congr_fun (hq.liftHomotopy_lifts F.toContinuousMap γ h0) (1, c)).trans
          (F.apply_one c)
        exact (h1 b).trans (h1 b').symm) a a₀
  exact ⟨G (1, a₀), ⟨⟨G, hq.liftHomotopy_zero _ _ h0, hG⟩⟩⟩

variable {M : Type*} [TopologicalSpace M] {g : M → M} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} {L : E ≃L[ℝ] E}

/-- A surface off the fixed points carried onto a subset by an equivariant homeomorphism makes
this injective off the axis when each closed curve of the surface that is null-homotopic off the
fixed points is null-homotopic in it. -/
theorem isInjectiveOffAxis_of_homeomorph (Φ : M ≃ₜ K.space)
    (hΦ : ∀ x, L (Φ x : E) = Φ (g x)) {S₀ : Set M} {S : Set E} (hSK : S ⊆ K.space)
    (hoff : ∀ x ∈ S₀, g x ≠ x) (e : S₀ ≃ₜ S) (he : ∀ x, (e x : E) = Φ x)
    (hcurve : ∀ γ : C(Circle, S₀), (⟨fun z ↦ ⟨γ z, hoff _ (γ z).2⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩ :
        C(Circle, ↥(fixedPoints g)ᶜ)).Nullhomotopic → γ.Nullhomotopic) :
    IsInjectiveOffAxis K.space L S := by
  refine isInjectiveOffAxis_of_forall_nullhomotopic hSK fun γ hγ hnull ↦ ?_
  let c : C(Circle, S) := ⟨fun z ↦ ⟨γ z, (hγ z).1⟩, γ.continuous.subtype_mk _⟩
  let d : C(Circle, S₀) := (e.symm : C(S, S₀)).comp c
  -- back from the space off the axis
  let j : C(↥(K.space \ axis K.space L), ↥(fixedPoints g)ᶜ) :=
    ⟨fun x ↦ ⟨Φ.symm ⟨x, x.2.1⟩, fun hfx ↦ x.2.2 ⟨x.2.1, by
      have := hΦ (Φ.symm ⟨x, x.2.1⟩)
      rwa [hfx, Φ.apply_symm_apply] at this⟩⟩,
      (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hd : d.Nullhomotopic := hcurve d (by
    convert hnull.comp_right j using 1
    refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
    have hz := he (d z)
    rw [show e (d z) = c z from e.apply_symm_apply _] at hz
    simp [j, show (⟨γ z, hSK (hγ z).1⟩ : K.space) = Φ (d z) from Subtype.ext hz])
  convert hd.comp_right (e : C(S₀, S)) using 1
  refine ContinuousMap.ext fun z ↦ ?_
  simp [d, c]

end SmithConjecture

namespace SmithConjecture

open Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {g : N → N} {p : ℕ}
  {k : Knot.Link (𝓡 3) N 1} {ζ : ℂ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [CompactSpace N] [SimplyConnectedSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Off the closed tube the inclusion of the exterior reads, in a chart, as a map from the model
space with bijective differential. -/
theorem exists_interior_parametrisation (T : Knot.Tube k)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (hvs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → N))
    (hvb : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → N) x))
    {x : ↥T.exterior} (hx : (x : N) ∉ T.closedTube) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → ↥T.exterior) (z : EuclideanSpace ℝ (Fin 3)),
      ψ z = x ∧ ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ ψ z ∧
      Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ψ z) ∧
      Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
        ((Subtype.val : ↥T.exterior → N) ∘ ψ) z) := by
  classical
  have hint : (𝓡∂ 3).IsInteriorPoint x := by
    rw [Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph]
    have hO : IsOpen (Subtype.val ⁻¹' T.closedTubeᶜ : Set ↥T.exterior) :=
      T.isClosed_closedTube.isOpen_compl.preimage continuous_subtype_val
    let j : (Subtype.val ⁻¹' T.closedTubeᶜ : Set ↥T.exterior) → N := fun a ↦ a.1.1
    have hj : Topology.IsOpenEmbedding j := by
      refine ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩
      rw [show range j = T.closedTubeᶜ from ?_]
      · exact T.isClosed_closedTube.isOpen_compl
      refine subset_antisymm (range_subset_iff.2 fun a ↦ a.2) fun y hy ↦ ⟨⟨⟨y, ?_⟩, hy⟩, rfl⟩
      exact fun hy' ↦ hy (by rw [T.closedTube_eq]; exact .inl hy')
    have : Nonempty (Subtype.val ⁻¹' T.closedTubeᶜ : Set ↥T.exterior) := ⟨⟨x, hx⟩⟩
    exact ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      ((hj.toOpenPartialHomeomorph _).trans (chartAt (EuclideanSpace ℝ (Fin 3)) (x : N))),
      by
        have e : (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x = ⟨x, hx⟩ :=
          hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val
            (x := ⟨x, hx⟩)
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
          Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
          Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, Subtype.range_coe_subtype,
          mem_inter_iff, mem_preimage, mem_univ, true_and]
        exact ⟨hx, (congrArg j e).symm ▸ mem_chart_source _ (x : N)⟩⟩
  set φ := extChartAt (𝓡∂ 3) x
  have hrange : range (𝓡∂ 3) ∈ 𝓝 (φ x) := mem_interior_iff_mem_nhds.1 hint
  have htarget : φ.target ∈ 𝓝 (φ x) :=
    nhdsWithin_eq_nhds.2 hrange ▸ extChartAt_target_mem_nhdsWithin x
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt htarget
  have hd : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) φ.symm (φ x)) := by
    rw [← mfderivWithin_of_mem_nhds hrange]
    exact (isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target x)).bijective
  refine ⟨φ.symm, φ x, φ.left_inv (mem_extChartAt_source x), hs, hd, ?_⟩
  rw [mfderiv_comp _ (hvs.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  exact (hvb _).comp hd

/-- **The invariant surface over a surface**: over a two-sided surface of the orbit space that
misses the image of the boundary torus and is injective on fundamental groups there is an
invariant surface, injective off the axis and off it, covering it with the orbits as fibres. -/
theorem exists_lifted_surface (T : Knot.Tube k) (hp : p.Prime) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hper : g^[p] = id) (hfix : fixedPoints g = k.carrier) (hζ : ζ ^ p = 1)
    (hT : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) (hgX : MapsTo g T.exterior T.exterior)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (hvs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → N))
    (hvb : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → N) x))
    {π : C(↥T.exterior, M)} (hcov : IsCoveringMap π) (hsurj : Surjective π)
    (hfib : ∀ a b, π a = π b ↔ ∃ i, g^[i] (a : N) = b)
    (hπ : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ π) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hSb : ∀ a, π a ∈ S → (a : N) ∉ T.closedTube)
    (hinj : IsPi1Injective S) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (Φ : N ≃ₜ K.space) (P : (Fin m → ℝ) → ℝ) (S' : Set (Fin m → ℝ)) (ρ : C(S', S)),
      IsInvariantSurface K L p P S' ∧ (∀ x, L (Φ x) = Φ (g x)) ∧
        (fun a : ↥T.exterior ↦ (Φ a : Fin m → ℝ)) '' (π ⁻¹' S) = S' ∧
        IsInjectiveOffAxis K.space L S' ∧ (∀ x ∈ S', L x ≠ x) ∧
        IsCoveringMap ρ ∧ Surjective ρ ∧
        ∀ a b : S', ρ a = ρ b ↔ ∃ i, L^[i] (a : Fin m → ℝ) = b := by
  classical
  obtain ⟨hScl, U, f, hU, hf, hSeq, hreg⟩ := hS
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hp.pos.ne'
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hU.preimage π.continuous)
  set W := O ∩ T.closedTubeᶜ
  have hWX : W ⊆ T.exterior := fun y hy h ↦ hy.2 (by rw [T.closedTube_eq]; exact .inl h)
  have hπg : ∀ (y : N) (hy : y ∈ T.exterior), π ⟨g y, hgX hy⟩ = π ⟨y, hy⟩ := fun y hy ↦
    ((hfib _ _).2 ⟨1, rfl⟩).symm
  have hOU : ∀ a : ↥T.exterior, (a : N) ∈ O ↔ π a ∈ U := fun a ↦ (Set.ext_iff.1 hOeq a)
  have hoff : ∀ y ∈ T.exterior, g y ≠ y := fun y hy e ↦ by
    have : y ∈ k.carrier := hfix ▸ e
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 this
    exact ((k.mem_complement y).1 (T.exterior_subset_coe_complement hy)) i t ht
  have hclosed : ∀ y, g y ∈ T.closedTube → y ∈ T.closedTube := by
    intro y hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hy' : y = g^[p - 1] (g y) := by
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le, hper]
      rfl
    have hrot : ∀ j, g^[j] (T 0 (t, w)) = T 0 (t, ζ ^ j * w) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply', ih, hT, pow_succ', mul_assoc]
    refine mem_iUnion.2 ⟨0, (t, ζ ^ (p - 1) * w), ⟨trivial, ?_⟩, ?_⟩
    · simpa [mem_closedBall_zero_iff, norm_mul, hζ1] using hw
    · rw [hy', ← he, hrot]
  have hWg : MapsTo g W W := fun y hy ↦ by
    refine ⟨(hOU ⟨g y, hgX (hWX hy)⟩).2 ?_, fun h ↦ hy.2 (hclosed y h)⟩
    rw [hπg y (hWX hy)]
    exact (hOU ⟨y, hWX hy⟩).1 hy.1
  let F : N → ℝ := fun y ↦ if h : y ∈ T.exterior then f (π ⟨y, h⟩) else 0
  have hFX : ∀ a : ↥T.exterior, F a = f (π a) := fun a ↦ dif_pos a.2
  -- the function in a chart about a point of the open set
  have hlocal : ∀ y ∈ W, ∃ (ψ : EuclideanSpace ℝ (Fin 3) → ↥T.exterior)
      (z : EuclideanSpace ℝ (Fin 3)), (ψ z : N) = y ∧
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (π ∘ ψ) z ∧
      Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (π ∘ ψ) z) ∧
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (Subtype.val ∘ ψ) z ∧
      Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Subtype.val ∘ ψ) z) := by
    intro y hy
    obtain ⟨ψ, z, hz, hψ, hψd, hd⟩ :=
      exists_interior_parametrisation T hvs hvb (x := ⟨y, hWX hy⟩) hy.2
    refine ⟨ψ, z, congrArg Subtype.val hz, hπ.contMDiff.contMDiffAt.comp z hψ, ?_,
      hvs.contMDiffAt.comp z hψ, hd⟩
    rw [mfderiv_comp z (hπ.contMDiff.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))]
    rw [← (hπ (ψ z)).mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.coe_comp]
    exact ((hπ (ψ z)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp hψd
  have hfU : ∀ y ∈ W, ∀ (a : ↥T.exterior), (a : N) = y →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (π a) := fun y hy a ha ↦
    hf.contMDiffAt (hU.mem_nhds ((hOU a).1 (ha ▸ hy.1)))
  have hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F W := fun y hy ↦ by
    obtain ⟨ψ, z, hz, hπψ, -, hv, hvd⟩ := hlocal y hy
    refine (ContMDiffAt.contMDiffWithinAt ?_)
    rw [← hz]
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (f := Subtype.val ∘ ψ) (x := z) (by simp) hv hvd
      ((hfU y hy _ hz).comp z hπψ) (Eventually.of_forall fun w ↦ hFX (ψ w))
  have hFg : ∀ y ∈ W, F (g y) = F y := fun y hy ↦ by
    rw [hFX ⟨g y, hgX (hWX hy)⟩, hFX ⟨y, hWX hy⟩, hπg y (hWX hy)]
  have hS₀ : {y | y ∈ W ∧ F y = 0} = Subtype.val '' (π ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      refine ⟨⟨y, hWX hy⟩, ?_, rfl⟩
      rw [mem_preimage, hSeq]
      exact ⟨(hOU _).1 hy.1, (hFX ⟨y, hWX hy⟩).symm.trans hy0⟩
    · rintro ⟨a, ha, rfl⟩
      rw [mem_preimage] at ha
      refine ⟨⟨(hOU a).2 ?_, hSb a ha⟩, ?_⟩ <;> rw [hSeq] at ha
      exacts [ha.1, (hFX a).trans ha.2]
  have hSc : IsCompact {y | y ∈ W ∧ F y = 0} := hS₀ ▸ by
    have := isCompact_iff_compactSpace.1 T.isCompact_exterior
    exact (hScl.preimage π.continuous).isCompact.image continuous_subtype_val
  have hregF : ∀ y ∈ W, F y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y ≠ 0 := fun y hy hy0 h0 ↦ by
    obtain ⟨ψ, z, rfl, hπψ, hπd, hv, -⟩ := hlocal y hy
    obtain ⟨v, -, hv0⟩ := hreg (π (ψ z)) (hSeq ▸ ⟨(hOU _).1 hy.1, (hFX _).symm.trans hy0⟩)
    obtain ⟨w, rfl⟩ := hπd.2 v
    have h1 := mfderiv_comp z ((hfU _ hy _ rfl).mdifferentiableAt (by simp))
      (hπψ.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp z (g := F) (f := Subtype.val ∘ ψ)
      ((hF.contMDiffAt ((hO.inter T.isClosed_closedTube.isOpen_compl).mem_nhds
        hy)).mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    rw [show F ∘ (Subtype.val ∘ ψ) = f ∘ (π ∘ ψ) from funext fun a ↦ hFX (ψ a), h1] at h2
    refine hv0 ((DFunLike.congr_fun h2 w).trans ?_)
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (ψ z : N) _ = 0
    rw [h0]
    rfl
  obtain ⟨m, K, L, Φ, P, S', hIS, hΦ, himg⟩ := exists_model T hp hg hper hfix hζ hT
    (hO.inter T.isClosed_closedTube.isOpen_compl) hWg hF hFg hSc hregF
    fun y hy _ ↦ hoff y (hWX hy)
  have hSK : S' ⊆ K.space := fun x hx ↦ by
    obtain ⟨V, -, hV⟩ := hIS.exists_isOpen
    exact (hV ▸ hx : x ∈ V ∩ _).2.1
  have hΦS : ∀ x : S', Φ.symm ⟨x, hSK x.2⟩ ∈ {y | y ∈ W ∧ F y = 0} := fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := himg.superset x.2
    rwa [← show Φ y = ⟨x, hSK x.2⟩ from Subtype.ext hyx, Φ.symm_apply_apply]
  let e : {y | y ∈ W ∧ F y = 0} ≃ₜ S' :=
    { toFun := fun y ↦ ⟨Φ y, himg.subset ⟨y, y.2, rfl⟩⟩
      invFun := fun x ↦ ⟨Φ.symm ⟨x, hSK x.2⟩, hΦS x⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp
        (Φ.continuous.comp continuous_subtype_val)).subtype_mk fun y ↦ himg.subset ⟨y, y.2, rfl⟩
      continuous_invFun := (Φ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun x ↦ hSK x.2)).subtype_mk hΦS }
  have heq : ∀ x y : {y | y ∈ W ∧ F y = 0}, g x = y → L (e x) = e y := fun x y hxy ↦
    (hΦ x).trans (by rw [hxy]; rfl)
  -- the level is the preimage
  have hιS : ∀ y : {y | y ∈ W ∧ F y = 0}, (⟨y, hWX y.2.1⟩ : ↥T.exterior) ∈ π ⁻¹' S := fun y ↦ by
    obtain ⟨a, ha, hay⟩ := hS₀.subset y.2
    rwa [show (⟨y, hWX y.2.1⟩ : ↥T.exterior) = a from Subtype.ext hay.symm]
  let ι : {y | y ∈ W ∧ F y = 0} ≃ₜ π ⁻¹' S :=
    { toFun := fun y ↦ ⟨⟨y, hWX y.2.1⟩, hιS y⟩
      invFun := fun a ↦ ⟨a.1.1, hS₀.superset ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk fun y ↦ hWX y.2.1).subtype_mk hιS
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let q : C(π ⁻¹' S, S) := ⟨S.restrictPreimage π, π.continuous.restrictPreimage⟩
  have hq : IsCoveringMap q :=
    (hcov.isCoveringMapOn.mono (subset_univ S)).isCoveringMap_restrictPreimage
  let ρ : C(S', S) := q.comp (((e.symm.trans ι : S' ≃ₜ π ⁻¹' S) : C(S', π ⁻¹' S)))
  have hiter : ∀ i (x : {y | y ∈ W ∧ F y = 0}), ∃ hx : g^[i] x.1 ∈ W ∧ F (g^[i] x.1) = 0,
      L^[i] (e x : Fin m → ℝ) = e ⟨g^[i] x.1, hx⟩ := fun i x ↦ by
    induction i with
    | zero => exact ⟨x.2, rfl⟩
    | succ i ih =>
      obtain ⟨hx, hxe⟩ := ih
      refine ⟨by rw [iterate_succ_apply']; exact ⟨hWg hx.1, (hFg _ hx.1).trans hx.2⟩, ?_⟩
      rw [iterate_succ_apply', hxe]
      exact heq _ _ (iterate_succ_apply' g i x.1).symm
  refine ⟨m, K, L, Φ, P, S', ρ, hIS, hΦ, ?_,
    isInjectiveOffAxis_of_homeomorph Φ hΦ hSK (fun x hx ↦ hoff x (hWX hx.1)) e (fun _ ↦ rfl)
      fun γ hγ ↦ ?_,
    fun x hx hfx ↦ ?_, hq.comp_homeomorph (e.symm.trans ι), fun s ↦ ?_, fun a b ↦ ?_⟩
  · rw [← himg, hS₀, image_image]
  · -- push into the exterior, project, and lift back
    let toC : C(↥(fixedPoints g)ᶜ, ↥k.complement) :=
      ⟨fun x ↦ ⟨x, (k.mem_complement _).2 fun i t e ↦ x.2 (hfix.superset
        (mem_iUnion.2 ⟨i, t, e⟩))⟩, continuous_subtype_val.subtype_mk _⟩
    let c : C(Circle, π ⁻¹' S) := (ι : C(_, π ⁻¹' S)).comp γ
    have h1 : (π.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C(π ⁻¹' S, ↥T.exterior))).comp c |>.Nullhomotopic := by
      convert (hγ.comp_right (T.exteriorRetraction.comp toC)).comp_right π using 1
      refine ContinuousMap.ext fun z ↦ congrArg π ?_
      exact (T.exteriorRetraction_exteriorInclusion ⟨(γ z).1, hWX (γ z).2.1⟩).symm
    have h2 : (q.comp c).Nullhomotopic :=
      Canon.nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ _ (hinj _) h1
    convert (nullhomotopic_of_covering hq h2).comp_right ⟨ι.symm, ι.symm.continuous⟩ using 1
    exact ContinuousMap.ext fun z ↦ (ι.symm_apply_apply (γ z)).symm
  · obtain ⟨x₀, hx₀⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨hx', he⟩ := hiter 1 x₀
    rw [hx₀, iterate_one] at he
    exact hoff _ (hWX x₀.2.1) (congrArg Subtype.val
      (e.injective (Subtype.ext ((he.symm.trans hfx).trans (congrArg Subtype.val hx₀).symm))))
  · obtain ⟨a, ha⟩ := hsurj s
    exact ⟨e ⟨a, hS₀.superset ⟨a, show π a ∈ S from ha ▸ s.2, rfl⟩⟩,
      Subtype.ext (by simp [ρ, q, ι, ha])⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have h1 : ρ (e a) = ρ (e b) ↔ π (ι a).1 = π (ι b).1 := by
      simp [ρ, q, Subtype.ext_iff]
    rw [h1, hfib]
    refine exists_congr fun i ↦ ?_
    obtain ⟨hx, he⟩ := hiter i a
    rw [he]
    exact ⟨fun h ↦ congrArg (fun x ↦ (e x : Fin m → ℝ)) (Subtype.ext h),
      fun h ↦ congrArg Subtype.val (e.injective (Subtype.ext h))⟩

end SmithConjecture
