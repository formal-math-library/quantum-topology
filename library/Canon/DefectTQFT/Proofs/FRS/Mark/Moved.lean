/-
Planar parts of networks moved by isotopies supported in them.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.FreeCut
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Level

/-!
# Moved planar parts

An isotopy supported in a planar part of a network in the region moves it to a network with the
same vectors which is planar there, has the moved points and agrees with it elsewhere.

## Main results

* `DefectTQFT.FRS.Network.exists_moved`: the moved network.
-/

open CategoryTheory Set
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A moved planar part.** -/
theorem Network.exists_moved (N : Network X) (hN : N.IsInRegion D)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {U : Set X.carrier} (hψ : ψ.support ⊆ U)
    (hU : U ⊆ (𝓡∂ 2).interior X.carrier) (hpl : N.IsPlanarIn U) :
    ∃ N₂ : Network X, HaveEqualVectors Z.map Z.unit D N N₂ ∧ N₂.IsPlanarIn U ∧
      (∀ e, (N₂.strand e.1 (level e.2)).1 ∈ U → ∃ c top, e ∈ N₂.graph.legs c top) ∧
      N₂.trace = ψ.toFun 1 '' N.trace ∧
      (∀ c, ∃ c', N₂.plaque c '' unitSquare = ψ.toFun 1 '' (N.plaque c' '' unitSquare)) ∧
      (∀ r, ∃ r', ∀ s ∈ Icc (0 : ℝ) 1, (N₂.strand r' s).1 = ψ.toFun 1 (N.strand r s).1) ∧
      ∀ S, Disjoint ψ.support S → (∀ c, ∀ q ∈ unitSquare, N.plaque c q ∈ S →
        Disjoint (N.plaque c '' unitSquare) ψ.support) → Network.AgreeOn D.height N₂ N S := by
  have hpos : ∀ x ∈ U, 0 < D.height x := fun x hx => by
    refine (D.isBoundaryDefining.nonneg x).lt_of_ne' fun e => ?_
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hU hx)
      ((D.isBoundaryDefining.eq_zero_iff x).1 e)
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ x ∈ ψ.support, c ^ 2 < D.height x := by
    rcases ψ.support.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := ψ.isCompact_support.exists_isMinOn hne
      D.isBoundaryDefining.contMDiff.continuous.continuousOn
    have h0 := hpos x₀ (hψ hx₀)
    refine ⟨Real.sqrt (D.height x₀) / 2, by positivity, fun x hx => ?_⟩
    have h1 : D.height x₀ ≤ D.height x := hmin hx
    rw [div_pow, Real.sq_sqrt h0.le]
    linarith
  set F := N.slabMotion ψ (half_pos hc0) (half_lt_self hc0)
  have hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ ψ.support → (N.strand r s).2 = 0 :=
    fun r s hs hx => hpl.slice r s hs (hψ hx)
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      F.moved.strand r s = (ψ.toFun 1 (N.strand r s).1, (N.strand r s).2) :=
    fun r s hs => N.slabMotion_strand_of_slice ψ _ _ hslice r hs
  have hiff : ∀ x, ψ.toFun 1 x ∈ U ↔ x ∈ U := fun x => ψ.toFun_mem_iff (Or.inl hψ) 1 x
  refine ⟨F.moved, N.haveEqualVectors_slabMotion Z ψ _ _ hc, ⟨?_, ?_, ?_, ?_, ?_⟩, fun e he => ?_,
    N.trace_slabMotion ψ _ _ hslice, fun c =>
      ⟨c, (image_image (ψ.toFun 1) (N.plaque c) unitSquare).symm⟩,
    fun r => ⟨r, fun s hs => congrArg Prod.fst (hstrand r s hs)⟩, fun S hS hcS => ?_⟩
  · intro c q hq hx
    rintro _ ⟨q', hq', rfl⟩
    exact (hiff _).2 (hpl.coupon_subset c q hq ((hiff _).1 hx) (mem_image_of_mem _ hq'))
  · exact fun c q hq hx => hpl.coupon c q hq ((hiff _).1 hx)
  · intro r s hs hx
    rw [hstrand r s hs] at hx ⊢
    exact hpl.slice r s hs ((hiff _).1 hx)
  · intro r s hs hx
    rw [hstrand r s hs] at hx
    have hz := hpl.slice r s hs ((hiff _).1 hx)
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s)
      (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
    rw [hpl.framing r s hs ((hiff _).1 hx)]
    exact (mfderiv_slabLift_one ψ (contDiff_heightCutoff _ _)
      (heightCutoff_eventuallyEq (half_pos hc0).le (half_lt_self hc0)
        (by rw [hz, abs_zero]; exact half_pos hc0)) _).trans
      (Prod.ext (ContinuousLinearMap.map_zero _) rfl)
  · intro r s hs hx
    rw [hstrand r s hs] at hx
    exact hpl.colour r s hs ((hiff _).1 hx)
  · have hl : level e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [level]
    rw [hstrand _ _ hl] at he
    exact hN.exists_legs hpl.isLevelIn hpos e ((hiff _).1 he)
  · refine N.agreeOn_slabMotion ψ _ _ (fun x hx => ?_) hS hcS
    exact hc x hx

end DefectTQFT.FRS

end
