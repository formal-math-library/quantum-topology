/-
Closed Haken manifolds that are homotopy equivalent and not homeomorphic, not being connected.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.Haken
import Canon.Manifold3.LensSpace.Proofs.Homeomorph
import Canon.Manifold3.LensSpace.Proofs.HomotopyEquiv
import Canon.Manifold3.Models.TorusTorusSum

/-!
# Haken manifolds that are not connected

Waldhausen's theorem that closed Haken 3-manifolds are determined by their homotopy type is about
connected manifolds.  The lens spaces `L(7, 1)` and `L(7, 2)` are homotopy equivalent and not
homeomorphic.  They are irreducible, so the disjoint union of either with the 3-torus is irreducible
and contains an incompressible torus: it is a Haken manifold, which is not connected.

* `ContinuousMap.HomotopyEquiv.nonempty_sum`: homotopy equivalences of two pairs of spaces give one
  of the disjoint unions.
* `Homeomorph.nonempty_of_sum_left`: connected spaces can be cancelled in disjoint unions.
* `Manifold3.isHaken_threeTorus_sum`: the disjoint union of the 3-torus and a closed orientable
  irreducible 3-manifold is a Haken manifold.
* `Manifold3.IsLensSpaceProjection.isIrreducible`: lens spaces are irreducible.
* `Manifold3.not_forall_nonempty_homeomorph_of_homotopyEquiv_of_isHaken`: for manifolds that are
  not connected the rigidity theorem fails.
-/

open Manifold Set Topology
open scoped ContDiff ContinuousMap

section Sum

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y']

/-- Homotopies on two spaces give one on their disjoint union. -/
theorem ContinuousMap.Homotopic.sumMap {f f' : C(X, X')} {g g' : C(Y, Y')} (hf : f.Homotopic f')
    (hg : g.Homotopic g') : (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ :
      C(X ⊕ Y, X' ⊕ Y')).Homotopic ⟨Sum.map f' g', f'.continuous.sumMap g'.continuous⟩ := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  refine ⟨⟨⟨Sum.map F G ∘ Homeomorph.prodSumDistrib,
    (F.continuous.sumMap G.continuous).comp (Homeomorph.continuous _)⟩, ?_, ?_⟩⟩ <;>
  · rintro (x | y)
    · exact congrArg Sum.inl (by simp)
    · exact congrArg Sum.inr (by simp)

/-- Homotopy equivalences of two pairs of spaces give one of the disjoint unions. -/
theorem ContinuousMap.HomotopyEquiv.nonempty_sum (e : X ≃ₕ X') (f : Y ≃ₕ Y') :
    Nonempty (X ⊕ Y ≃ₕ X' ⊕ Y') := by
  refine ⟨⟨⟨Sum.map e f, e.continuous.sumMap f.continuous⟩,
    ⟨Sum.map e.symm f.symm, e.symm.continuous.sumMap f.symm.continuous⟩, ?_, ?_⟩⟩
  · convert e.left_inv.sumMap f.left_inv using 1 <;> ext (x | y) <;> rfl
  · convert e.right_inv.sumMap f.right_inv using 1 <;> ext (x | y) <;> rfl

/-- **Cancellation**: if `X ⊕ Y` and `X ⊕ Y'` are homeomorphic, with `X` and `Y'` connected, then
`Y` and `Y'` are homeomorphic. -/
theorem Homeomorph.nonempty_of_sum_left [ConnectedSpace X] [ConnectedSpace Y']
    (h : X ⊕ Y ≃ₜ X ⊕ Y') : Nonempty (Y ≃ₜ Y') := by
  have hl : IsEmbedding (h ∘ Sum.inl) := h.isEmbedding.comp .inl
  have hr : IsEmbedding (h ∘ Sum.inr) := h.isEmbedding.comp .inr
  have hc : range (h ∘ Sum.inr) = (range (h ∘ Sum.inl))ᶜ := by
    rw [range_comp, range_comp, ← compl_range_inl, image_compl_eq h.bijective]
  have hclo : IsClopen (range (h ∘ Sum.inl)) := by
    rw [range_comp, ← h.preimage_symm]
    exact isClopen_range_inl.preimage h.symm.continuous
  have hpre : IsPreconnected (range (h ∘ Sum.inl)) := isPreconnected_range hl.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  rcases hx : h (Sum.inl x) with y | y
  · have h₁ : range (h ∘ Sum.inl) = range Sum.inl :=
      (hpre.subset_isClopen isClopen_range_inl ⟨_, ⟨x, hx⟩, ⟨y, rfl⟩⟩).antisymm
        ((isPreconnected_range continuous_inl).subset_isClopen hclo ⟨_, ⟨y, rfl⟩, ⟨x, hx⟩⟩)
    exact ⟨(hr.toHomeomorph.trans (.setCongr (by rw [hc, h₁, compl_range_inl]))).trans
      IsEmbedding.inr.toHomeomorph.symm⟩
  · have h₁ : range (h ∘ Sum.inl) = range Sum.inr :=
      (hpre.subset_isClopen isClopen_range_inr ⟨_, ⟨x, hx⟩, ⟨y, rfl⟩⟩).antisymm
        ((isPreconnected_range continuous_inr).subset_isClopen hclo ⟨_, ⟨y, rfl⟩, ⟨x, hx⟩⟩)
    exact ⟨((hr.toHomeomorph.trans (.setCongr (by rw [hc, h₁, compl_range_inr]))).trans
      IsEmbedding.inl.toHomeomorph.symm).trans ((hl.toHomeomorph.trans (.setCongr h₁)).trans
        IsEmbedding.inr.toHomeomorph.symm)⟩

end Sum

namespace Manifold3

/-- The disjoint union of the 3-torus and a closed orientable irreducible 3-manifold is a Haken
manifold, whether the second piece is one or not. -/
theorem isHaken_threeTorus_sum {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] [BoundarylessManifold (𝓡∂ 3) N] (ho : IsOrientableB (𝓡∂ 3) N)
    (hN : IsIrreducible N) : IsHaken (ThreeTorus ⊕ N) := by
  have hM : TopManifold.IsTopologicalManifold 3 (ThreeTorus ⊕ N) :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  obtain ⟨e⟩ := ThreeTorus.nonempty_homeomorph_slice
  refine ⟨inferInstance, ho.elim fun o => ⟨ThreeTorus.orientation.sum o⟩,
    ThreeTorus.isIrreducible.sum hN, Sum.inl '' ThreeTorus.slice,
    ThreeTorus.isCompact_slice.image continuous_inl,
    ThreeTorus.isConnected_slice.image _ continuous_inl.continuousOn,
    ThreeTorus.isProperSubmanifold_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
      isClosed_range_inl, ThreeTorus.isTwoSided_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl,
    (ThreeTorus.isLoopIncompressible_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
      isClosed_range_inl).isIncompressible_of_torus hM
        ⟨(IsOpenEmbedding.inl.isEmbedding.homeomorphImage ThreeTorus.slice).symm.trans e⟩,
    isBoundaryIncompressible_of_boundary_eq_empty (TopManifold.boundary_sum_eq_empty
      (TopManifold.boundary_eq_modelBoundary.trans ThreeTorus.boundary_eq_empty)
      (TopManifold.boundary_eq_modelBoundary.trans
        (ModelWithCorners.Boundaryless.boundary_eq_empty))) _⟩

attribute [local instance] ComplexSphere.fact_finrank_real

/-- The lens spaces `L(p, q)`, `p ≥ 1`, are irreducible, being covered by the 3-sphere. -/
theorem IsLensSpaceProjection.isIrreducible {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ} {q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (h : IsLensSpaceProjection I p q π) (hp : 0 < p) : IsIrreducible M := by
  have := h.t2Space hp
  have := ComplexSphere.connectedSpace
  refine isIrreducible_of_regular_covering (h.isCoveringMap hp) h.2.1 (fun a b hab => ?_)
    (forall_bicollar_exists_ball_of_homeomorph coordSphere.symm.toHomeomorph
      fun _ hc => exists_ball_of_bicollar_sphere hc)
  obtain ⟨k, h₀, h₁⟩ := (h.eq_iff_exists_zpow a b).1 hab
  exact ⟨ComplexSphere.rot _ _, funext ((h.apply_rot_eq_iff _ _).2 ⟨k, rfl, rfl⟩),
    ComplexSphere.rot_eq_iff.2 ⟨h₀, h₁⟩⟩

/-- The disjoint union of the 3-torus and the lens space `L(p, q)`, for `q` coprime to `p ≥ 1`, is
a closed Haken manifold for a smooth structure. -/
theorem exists_isHaken_threeTorus_sum_lensSpace {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanHalfSpace 3) N) (_ : IsManifold (𝓡∂ 3) ∞ N)
      (_ : CompactSpace N) (_ : BoundarylessManifold (𝓡∂ 3) N),
      IsHaken N ∧ Nonempty (N ≃ₜ ThreeTorus ⊕ LensSpace p q) := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  let e := OverHalfSpace.diffeomorph 3 (LensSpace p q) ∞
  have h := IsLensSpaceProjection.comp_diffeomorph (I := 𝓡 3) (p := p) (q := q)
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩ e
  have := h.t2Space hp
  have := h.compactSpace
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3)
    (OverHalfSpace 3 (LensSpace p q))
  obtain ⟨o, -⟩ := h.exists_orientation
  exact ⟨ThreeTorus ⊕ OverHalfSpace 3 (LensSpace p q), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    isHaken_threeTorus_sum ⟨o⟩ (h.isIrreducible hp),
    ⟨(Homeomorph.refl _).sumCongr e.toHomeomorph.symm⟩⟩

/-- **Haken manifolds have to be connected** in the rigidity theorem: two closed Haken 3-manifolds
that are homotopy equivalent need not be homeomorphic. -/
theorem not_forall_nonempty_homeomorph_of_homotopyEquiv_of_isHaken :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] (N : Type) [TopologicalSpace N] [T2Space N]
      [SecondCountableTopology N] [ChartedSpace (EuclideanHalfSpace 3) N]
      [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [BoundarylessManifold (𝓡∂ 3) N],
      IsHaken M → IsHaken N → Nonempty (M ≃ₕ N) → Nonempty (M ≃ₜ N) := by
  intro h
  have h₁ : IsCoprime ((7 : ℕ) : ℤ) 1 := isCoprime_one_right
  have h₂ : IsCoprime ((7 : ℕ) : ℤ) 2 := ⟨1, -3, by norm_num⟩
  obtain ⟨M, _, _, _, _, _, _, _, hM, ⟨a⟩⟩ :=
    exists_isHaken_threeTorus_sum_lensSpace (p := 7) (by norm_num) h₁
  obtain ⟨N, _, _, _, _, _, _, _, hN, ⟨b⟩⟩ :=
    exists_isHaken_threeTorus_sum_lensSpace (p := 7) (by norm_num) h₂
  obtain ⟨e⟩ := (LensSpace.nonempty_homotopyEquiv_iff_proved 7 (by norm_num) 1 2 h₁ h₂).2
    ⟨3, Or.inl (by decide)⟩
  obtain ⟨f⟩ := (ContinuousMap.HomotopyEquiv.refl ThreeTorus).nonempty_sum e
  obtain ⟨g⟩ := h M N hM hN ⟨(a.toHomotopyEquiv.trans f).trans b.symm.toHomotopyEquiv⟩
  have : ConnectedSpace (LensSpace 7 2) :=
    ComplexSphere.connectedSpace_of_isQuotientMap isQuotientMap_quotient_mk'
  have := (LensSpace.nonempty_homeomorph_iff_proved 7 (by norm_num) 1 2 h₁ h₂).1
    ((a.symm.trans (g.trans b)).nonempty_of_sum_left)
  revert this
  decide

end Manifold3
