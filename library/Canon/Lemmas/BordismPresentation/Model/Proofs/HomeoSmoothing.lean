/-
Homeomorphisms of compact three-manifolds with corners made smooth away from the boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FactorizationHomology.OpensEmbedding

/-!
# Smoothing a homeomorphism relative to a neighbourhood of the boundary

A homeomorphism of compact three-manifolds with any model, which matches interior points and is a
local diffeomorphism near the boundary, agrees near the boundary with a diffeomorphism: in the
interior it is corrected in finitely many balls by the straightening of handles.

## Main results

* `BordismPresentation.exists_diffeomorph_eqOn_of_boundary`: the diffeomorphism.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

variable (I) (M) in
/-- The interior points of a manifold, as an open subset. -/
def interiorOpens : Opens M :=
  ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩

variable (I) (M) in
/-- The open interior, as a type of its own: it will be given charts in space. -/
abbrev InteriorSpace : Type _ := ULift.{0} (interiorOpens I M)

variable (I) (M) in
/-- The inclusion of the interior. -/
def interiorIncl (x : InteriorSpace I M) : M := x.down.1

omit [FiniteDimensional ℝ E] in
/-- The inclusion of the interior is an open embedding. -/
theorem isOpenEmbedding_interiorIncl : IsOpenEmbedding (interiorIncl I M) :=
  (interiorOpens I M).isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding

omit [FiniteDimensional ℝ E] in
/-- Every point of the interior is an interior point of it. -/
theorem isInteriorPoint_interiorOpens (x : interiorOpens I M) : I.IsInteriorPoint x :=
  x.2

/-- The charts in space of the interior. -/
abbrev interiorCharts (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InteriorSpace I M) :=
  Canon.rechartedSpace (I := I) Homeomorph.ulift isInteriorPoint_interiorOpens L

omit [FiniteDimensional ℝ E] in
/-- For its charts in space the inclusion of the interior is a local diffeomorphism. -/
theorem isLocalDiffeomorph_interiorIncl (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    letI := interiorCharts (M := M) (I := I) L
    IsLocalDiffeomorph (𝓡 3) I ∞ (interiorIncl I M) := by
  let := interiorCharts (M := M) (I := I) L
  obtain ⟨h₁, h₂⟩ := Canon.contMDiff_rechartedSpace (I := I)
    (Homeomorph.ulift : InteriorSpace I M ≃ₜ interiorOpens I M) isInteriorPoint_interiorOpens L
  let u : InteriorSpace I M ≃ₘ^∞⟮𝓡 3, I⟯ interiorOpens I M :=
    { toEquiv := (Homeomorph.ulift : InteriorSpace I M ≃ₜ interiorOpens I M).toEquiv
      contMDiff_toFun := h₁
      contMDiff_invFun := h₂ }
  exact fun x => IsLocalDiffeomorphAt.comp I M (u.isLocalDiffeomorph x)
    (FactorizationHomology.isLocalDiffeomorph_opens_val _ _)

variable [CompactSpace M] [T2Space M]

/-- **Smoothing relative to the boundary.**  A homeomorphism of compact three-manifolds which
matches interior points and is a local diffeomorphism at every point of a closed set containing
all boundary points agrees on that set with a diffeomorphism. -/
theorem exists_diffeomorph_eqOn_of_boundary (hdim : Module.finrank ℝ E = 3) (F : M ≃ₜ N)
    (hF : ∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (F x)) {P : Set M} (hP : IsClosed P)
    (hbd : ∀ x, ¬ I.IsInteriorPoint x → x ∈ P)
    (hreg : ∀ x ∈ P, IsLocalDiffeomorphAt I I ∞ F x) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ N, EqOn Φ F P := by
  classical
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let := interiorCharts (M := M) (I := I) L
  let := interiorCharts (M := N) (I := I) L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I M) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I N) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have : T2Space (InteriorSpace I M) := (isOpenEmbedding_interiorIncl (M := M)).isEmbedding.t2Space
  have hκ := isLocalDiffeomorph_interiorIncl (M := M) (I := I) L
  have hκ' := isLocalDiffeomorph_interiorIncl (M := N) (I := I) L
  -- a closed neighbourhood of `P` which needs no correction
  have hR : IsOpen {x | IsLocalDiffeomorphAt I I ∞ F x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, he⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩
  obtain ⟨V, hVo, hPV, hVR⟩ := normal_exists_closure_subset hP hR hreg
  choose ι hι hιd hι0 using fun x : InteriorSpace I M =>
    Canon.Smoothing.exists_isOpenEmbedding_apply_zero x
  -- finitely many balls cover the rest
  have hopen : ∀ x, IsOpen (interiorIncl I M '' (ι x '' Metric.ball 0 (1 / 2))) := fun x =>
    isOpenEmbedding_interiorIncl.isOpenMap _ ((hι x).isOpenMap _ Metric.isOpen_ball)
  obtain ⟨t, ht⟩ := (hVo.isClosed_compl.isCompact).elim_finite_subcover
    (fun x => interiorIncl I M '' (ι x '' Metric.ball 0 (1 / 2))) hopen fun x hx => by
      have hint : I.IsInteriorPoint x := by_contra fun h => hx (hPV (hbd x h))
      let x' : InteriorSpace I M := ⟨⟨x, hint⟩⟩
      exact mem_iUnion.2 ⟨x', _, ⟨0, Metric.mem_ball_self (by norm_num), hι0 x'⟩, rfl⟩
  -- one ball at a time
  have key : ∀ t : Finset (InteriorSpace I M), ∃ G : M ≃ₜ N, EqOn G F (closure V) ∧
      (∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (G x)) ∧
      ∀ y ∈ closure V ∪ ⋃ x ∈ t, interiorIncl I M '' (ι x '' Metric.closedBall 0 (1 / 2)),
        IsLocalDiffeomorphAt I I ∞ G y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨F, fun _ _ => rfl, hF, fun y hy => hVR (by simpa using hy)⟩
    | @insert a t _ ih =>
      obtain ⟨G, hGF, hGi, hG⟩ := ih
      let G₀ : InteriorSpace I M ≃ₜ InteriorSpace I N :=
        Homeomorph.ulift.trans ((G.subtype fun x => hGi x).trans Homeomorph.ulift.symm)
      have hcomm : ∀ x, interiorIncl I N (G₀ x) = G (interiorIncl I M x) := fun _ => rfl
      have hiff : ∀ x, x ∈ Canon.Smoothing.regularSet G₀ ↔
          IsLocalDiffeomorphAt I I ∞ G (interiorIncl I M x) := by
        intro x
        constructor
        · intro h
          exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ x)
            (IsLocalDiffeomorphAt.comp I N h (hκ' (G₀ x)))
            (Eventually.of_forall fun y => (hcomm y).symm)
        · intro h
          exact IsLocalDiffeomorphAt.of_comp_left G₀.continuous.continuousAt (hκ' (G₀ x))
            (IsLocalDiffeomorphAt.comp I N (hκ x) h)
      let P' : Set M :=
        closure V ∪ ⋃ x ∈ t, interiorIncl I M '' (ι x '' Metric.closedBall 0 (1 / 2))
      have hP' : IsClosed P' := isClosed_closure.union (t.finite_toSet.isClosed_biUnion fun x _ =>
        (((isCompact_closedBall _ _).image (hι x).continuous).image
          isOpenEmbedding_interiorIncl.continuous).isClosed)
      obtain ⟨T, τ, -, -, hTout, hTP, hT⟩ := Canon.Smoothing.exists_regular_union (hι a) (hιd a)
        G₀ (hP'.preimage (isOpenEmbedding_interiorIncl (M := M)).continuous)
        (fun x hx => (hiff x).2 (hG _ hx)) (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨T', hT', hT'out⟩ := Canon.exists_homeomorph_extend
        (isOpenEmbedding_interiorIncl (M := M)) T
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image (hι a).continuous) hTout
      have hT'P : EqOn T' id P' := fun p hp => by
        by_cases hp' : p ∈ interiorIncl I M '' (ι a '' Metric.closedBall 0 1)
        · obtain ⟨x, -, rfl⟩ := hp'
          rw [hT', hTP hp, id, id]
        · exact hT'out p hp'
      have hT'i : ∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (T' x) := fun x => by
        by_cases hx : x ∈ interiorIncl I M '' (ι a '' Metric.closedBall 0 1)
        · obtain ⟨z, -, rfl⟩ := hx
          rw [hT']
          exact iff_of_true z.down.2 (T z).down.2
        · rw [hT'out x hx]
      refine ⟨T'.trans G, fun p hp => (congrArg G (hT'P (Or.inl hp))).trans (hGF hp),
        fun x => (hT'i x).trans (hGi _), fun y hy => ?_⟩
      by_cases hin : I.IsInteriorPoint y
      · have hmem : (⟨⟨y, hin⟩⟩ : InteriorSpace I M) ∈
            interiorIncl I M ⁻¹' P' ∪ ι a '' Metric.closedBall 0 (1 / 2) := by
          rw [Finset.set_biUnion_insert] at hy
          rcases hy with hy | ⟨z, hz, hzy⟩ | hy
          · exact Or.inl (Or.inl hy)
          · exact Or.inr ((isOpenEmbedding_interiorIncl.injective
              (hzy.trans rfl : interiorIncl I M z = interiorIncl I M ⟨⟨y, hin⟩⟩)) ▸ hz)
          · exact Or.inl (Or.inr hy)
        have h := hT hmem
        exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ ⟨⟨y, hin⟩⟩)
          (IsLocalDiffeomorphAt.comp I N h (hκ' _))
          (Eventually.of_forall fun z => congrArg G (hT' z))
      · have hout : y ∉ interiorIncl I M '' (ι a '' Metric.closedBall 0 1) :=
          fun ⟨z, _, hz⟩ => hin (hz ▸ z.down.2)
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hG y (Or.inl (subset_closure (hPV (hbd y hin))))) ?_
        filter_upwards [((((isCompact_closedBall _ _).image (hι a).continuous).image
          isOpenEmbedding_interiorIncl.continuous).isClosed.isOpen_compl).mem_nhds hout] with z hz
        exact (congrArg G (hT'out z hz)).symm
  obtain ⟨G, hGF, -, hG⟩ := key t
  have hloc : IsLocalDiffeomorph I I ∞ G := fun p => hG p <| by
    by_cases hp : p ∈ V
    · exact Or.inl (subset_closure hp)
    · obtain ⟨x, hx, hp'⟩ := mem_iUnion₂.1 (ht hp)
      exact Or.inr (mem_iUnion₂.2
        ⟨x, hx, image_mono (image_mono Metric.ball_subset_closedBall) hp'⟩)
  exact ⟨hloc.diffeomorphOfBijective G.bijective, fun p hp => hGF (subset_closure (hPV hp))⟩

end BordismPresentation
