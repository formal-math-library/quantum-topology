/-
The two sides of a middle surface as sides with smooth bicollars.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides

/-!
# The sides of a middle surface

The collar of a middle surface is a smooth bicollar of the frontier of the closed side below it
and, with the height reversed, of the side above. A side with a bicollar is a locally flat
submanifold of codimension zero: a chart of the surface times the negated height is adapted to it.

## Main results

* `Bridge.IsSideBicollar.of_interior`: a criterion for a bicollar.
* `Bridge.IsSideBicollar.isSubmanifold`: a side with a bicollar is a submanifold.
* `Bridge.isSideBicollar_closure_lowSide`, `Bridge.isSideBicollar_compl_lowSide`: the two sides of
  a middle surface.
* `Bridge.closure_lowSide_inter_compl`, `Bridge.frontier_closure_lowSide`: they meet in their
  common frontier.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P] {A : Set P} {u : S × ℝ → P}

/-- A closed set is a side of a bicollar which meets it in the non-positive heights if all its
other points are interior. -/
theorem IsSideBicollar.of_interior (hA : IsClosed A)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (hinj : Injective u)
    (hmem : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0)
    (hint : A \ range (fun p => u (p, 0)) ⊆ interior A) : IsSideBicollar A u := by
  refine ⟨hA, hu, hinj, hmem, ?_⟩
  rw [hA.frontier_eq]
  refine subset_antisymm (fun x hx => by_contra fun h => hx.2 (hint ⟨hx.1, h⟩)) ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨(hmem p 0).2 le_rfl, fun h => ?_⟩
  have h1 : IsOpen ((fun t : ℝ => u (p, t)) ⁻¹' interior A) :=
    isOpen_interior.preimage (hu.contMDiff.continuous.comp (Continuous.prodMk_right p))
  have h2 : (fun t : ℝ => u (p, t)) ⁻¹' interior A ⊆ Iic 0 := fun t ht =>
    (hmem p t).1 (interior_subset (s := A) ht)
  have h3 := interior_maximal h2 h1 (show (0 : ℝ) ∈ (fun t : ℝ => u (p, t)) ⁻¹' interior A from h)
  rw [interior_Iic] at h3
  exact lt_irrefl (0 : ℝ) h3

/-- The plane times the line, the height negated and put first, is space. -/
private def negHeightFirst : E2 × ℝ ≃ₜ E3 where
  toFun z := !₂[-z.2, z.1 0, z.1 1]
  invFun v := (!₂[v 1, v 2], -(v 0))
  left_inv z := by
    obtain ⟨q, t⟩ := z
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
    fin_cases i <;> simp
  right_inv v := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (by fun_prop)
    fin_cases i <;> simp <;> fun_prop

/-- A side with a bicollar is a submanifold of codimension zero. -/
theorem IsSideBicollar.isSubmanifold [T2Space P] [SecondCountableTopology P]
    (h : IsSideBicollar A u) :
    TopManifold.IsSubmanifold 3 3 A := by
  refine ⟨⟨inferInstance, inferInstance, fun x => Or.inl ⟨chartAt E3 x, mem_chart_source E3 x⟩⟩,
    le_rfl, fun x hx => ?_⟩
  by_cases hi : x ∈ interior A
  · left
    refine ⟨(chartAt E3 x).restrOpen (interior A) isOpen_interior,
      ⟨mem_chart_source E3 x, hi⟩, ?_⟩
    rw [TopManifold.coordPlane_self, inter_univ,
      inter_eq_left.2 fun y hy => interior_subset (s := A) hy.2,
      ← OpenPartialHomeomorph.image_source_eq_target]
  · refine Or.inr ⟨inferInstance, Or.inr ?_⟩
    obtain ⟨p, rfl⟩ : x ∈ range fun p => u (p, 0) := by
      rw [← h.frontier_eq, h.isClosed.frontier_eq]
      exact ⟨hx, hi⟩
    have hu : IsOpenEmbedding u :=
      .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
        h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
    refine TopManifold.HasInteriorBoundaryChartAt.of_isOpenEmbedding hu ?_
    refine ⟨by norm_num, ((chartAt E2 p).prod (OpenPartialHomeomorph.refl ℝ)).trans
      negHeightFirst.toOpenPartialHomeomorph, ⟨⟨mem_chart_source E2 p, mem_univ _⟩, mem_univ _⟩,
      by simp [negHeightFirst], ?_⟩
    set Φ := ((chartAt E2 p).prod (OpenPartialHomeomorph.refl ℝ)).trans
      negHeightFirst.toOpenPartialHomeomorph
    have h0 : ∀ z : S × ℝ, Φ z 0 = -z.2 := fun z => by simp [Φ, negHeightFirst]
    rw [← OpenPartialHomeomorph.image_source_eq_target]
    ext v
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq, TopManifold.coordPlane_self, mem_univ,
      true_and, mem_preimage]
    constructor
    · rintro ⟨⟨q, t⟩, ⟨hz, hA⟩, rfl⟩
      exact ⟨⟨_, hz, rfl⟩, by rw [h0]; simpa using (h.mem_iff q t).1 hA⟩
    · rintro ⟨⟨⟨q, t⟩, hz, rfl⟩, ht⟩
      refine ⟨(q, t), ⟨hz, (h.mem_iff q t).2 ?_⟩, rfl⟩
      rw [h0] at ht
      simpa using ht

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- A point of the collar is below exactly at a negative time. -/
theorem collar_mem_lowSide_iff (p : m.surface.carrier) (t : ℝ) :
    m.collar (p, t) ∈ m.lowSide ↔ t < 0 := by
  have := m.connectedSpace
  have hn := m.mem_range_iff.1 (mem_range_self (f := m.collar) (p, t))
  simp [HeegaardFlow.MiddleSurface.lowSide, hn.1, m.injective.eq_iff]

/-- A point of the collar is in the closed side below exactly at a non-positive time. -/
theorem collar_mem_closure_lowSide_iff (p : m.surface.carrier) (t : ℝ) :
    m.collar (p, t) ∈ closure m.lowSide ↔ t ≤ 0 := by
  have := m.connectedSpace
  have hn := m.mem_range_iff.1 (mem_range_self (f := m.collar) (p, t))
  rw [← not_iff_not, ← mem_compl_iff, m.closure_lowSide.2]
  simp [HeegaardFlow.MiddleSurface.highSide, hn.2, m.injective.eq_iff]

/-- The closed side below time zero is the closure of the side below. -/
theorem sideBelow_zero : m.sideBelow 0 = closure m.lowSide := by
  rw [m.sideBelow_eq, neg_zero]
  ext x
  rw [mem_preimage, H.isFlow.map_zero]

/-- The closed side below time zero of the reversed flow is the complement of the side below. -/
theorem reverse_sideBelow_zero : m.reverse.sideBelow (-0) = m.lowSideᶜ := by
  rw [m.reverse_sideBelow, m.compl_lowSide, HeegaardFlow.MiddleSurface.highSide,
    ← union_left_comm, ← image_union, ← prod_union, singleton_union, Ioi_insert]

/-- The collar is a smooth bicollar of the closed side below. -/
theorem isSideBicollar_closure_lowSide : IsSideBicollar (closure m.lowSide) m.collar :=
  .of_interior isClosed_closure m.isLocalDiffeomorph m.injective (collar_mem_closure_lowSide_iff m)
    fun x hx => by
      refine interior_maximal subset_closure m.isOpen_lowSide ?_
      by_contra h
      have hfr : x ∈ frontier m.lowSide := ⟨hx.1, by rwa [m.isOpen_lowSide.interior_eq]⟩
      rw [m.closure_lowSide.1] at hfr
      obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hfr
      exact hx.2 ⟨p, rfl⟩

/-- The negation of the height of a product with the line. -/
private def negHeight (X : ClosedOrientedManifold 2) :
    (X.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (X.carrier × ℝ) :=
  (Diffeomorph.refl (𝓡 2) X.carrier ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph

/-- The collar with its time reversed is a smooth bicollar of the side above. -/
theorem isSideBicollar_compl_lowSide :
    IsSideBicollar m.lowSideᶜ fun z => m.collar (z.1, -z.2) := by
  refine .of_interior m.isOpen_lowSide.isClosed_compl
    (fun z => IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((negHeight m.surface).isLocalDiffeomorph z) (m.isLocalDiffeomorph _))
    (fun z w h => ?_) (fun p t => ?_) fun x hx => ?_
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (m.injective h)
    exact Prod.ext h1 (neg_inj.1 h2)
  · rw [mem_compl_iff, collar_mem_lowSide_iff, not_lt, neg_nonneg]
  · refine interior_maximal (t := (closure m.lowSide)ᶜ) (fun y hy => ?_)
      isClosed_closure.isOpen_compl ?_
    · exact fun h => hy (subset_closure h)
    · rw [m.closure_lowSide.2]
      rcases (m.compl_lowSide ▸ hx.1 :) with ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ | h
      · exact absurd ⟨p, by simp⟩ hx.2
      · exact h

/-- The closed sides of a middle surface meet in the frontier of the side below. -/
theorem closure_lowSide_inter_compl : closure m.lowSide ∩ m.lowSideᶜ = frontier m.lowSide := by
  rw [← sdiff_eq, m.isOpen_lowSide.frontier_eq]

/-- The closed side below has the frontier of the open one. -/
theorem frontier_closure_lowSide : frontier (closure m.lowSide) = frontier m.lowSide := by
  rw [(isSideBicollar_closure_lowSide m).frontier_eq, m.closure_lowSide.1, prod_singleton,
    image_image, image_univ]

end Bridge

end
