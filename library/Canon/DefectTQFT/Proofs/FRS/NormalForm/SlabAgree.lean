/-
Agreeing networks moved by isotopies supported in an open set.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion

/-!
# Agreement and slab motions

An isotopy of the world sheet supported in a set, cut off at low heights, moves networks agreeing
over the set to such networks and keeps a network over the complement.

## Main results

* `DefectTQFT.FRS.Network.AgreeOn.slabMotion`: the moved networks agree over the set.
* `DefectTQFT.FRS.Network.agreeOn_slabMotion_compl`: the moved network agrees with the old one
  off it.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {O : Set X.carrier} {a b : ℝ} {ha : 0 < a}
  {hab : a < b} {N N' : Network X}

omit [RightRigidCategory C] in
/-- A slab lift whose cut-off is below the double keeps the region of the double. -/
theorem slabLift_mem_region_iff (ha : 0 < a) (hab : a < b)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) (p : X.carrier × ℝ) :
    (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 p).2 ^ 2 <
        D.height (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 p).1 ↔
      p.2 ^ 2 < D.height p.1 := by
  by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
  · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
    rw [slabLift_apply]
    exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))) (hlt.trans (hb _ hp.1))
  · rw [slabLift_eq_self]
    rcases not_and_or.1 hp with h' | h'
    exacts [Or.inl h', Or.inr (heightCutoff_of_le_abs ha.le hab (not_lt.1 h'))]

omit [RightRigidCategory C] in
/-- A slab lift keeps the points over a set which contains the support. -/
theorem slabLift_fst_mem_iff (hS : ψ.support ⊆ O) (p : X.carrier × ℝ) :
    (slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1 p).1 ∈ O ↔ p.1 ∈ O := by
  rw [slabLift_apply]
  exact ψ.toFun_mem_iff (Or.inl hS) _ _

/-- **Networks agreeing over a set are moved to such networks.** -/
theorem AgreeOn.slabMotion (e : AgreeOn D.height N N' O) (hS : ψ.support ⊆ O)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) :
    AgreeOn D.height (N.slabMotion ψ ha hab).moved (N'.slabMotion ψ ha hab).moved O := by
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  have hfig : ∀ K : Network X, {z ∈ (K.slabMotion ψ ha hab).moved.strandFigure D.height | z.1.1 ∈ O}
      = movePoint Φ '' {z ∈ K.strandFigure D.height | z.1.1 ∈ O} := fun K => by
    rw [(K.slabMotion ψ ha hab).strandFigure_moved (slabLift_mem_region_iff ha hab hb)]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨y, ⟨hy, (slabLift_fst_mem_iff hS _).1 hz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (slabLift_fst_mem_iff hS _).2 hy'⟩
  have hcp : ∀ K : Network X,
      {w ∈ (K.slabMotion ψ ha hab).moved.couponFigure | ∃ q, (w.1 q).1 ∈ O} =
        (fun w => ((Φ : _ → _) ∘ w.1, w.2)) '' {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ O} :=
    fun K => by
    rw [(K.slabMotion ψ ha hab).couponFigure_moved]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, q, hq⟩
      exact ⟨y, ⟨hy, q, (slabLift_fst_mem_iff hS _).1 hq⟩, rfl⟩
    · rintro ⟨y, ⟨hy, q, hq⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, q, (slabLift_fst_mem_iff hS _).2 hq⟩
  exact ⟨by rw [hfig, hfig, e.1], by rw [hcp, hcp, e.2]⟩

/-- **The moved network is the old one off a set which contains the support**, if every square
is in the set or disjoint from it. -/
theorem agreeOn_slabMotion_compl (hS : ψ.support ⊆ O)
    (hc : ∀ c, N.plaque c '' unitSquare ⊆ O ∨ Disjoint (N.plaque c '' unitSquare) O)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) :
    AgreeOn D.height (N.slabMotion ψ ha hab).moved N Oᶜ := by
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  refine ⟨?_, ?_⟩
  · rw [(N.slabMotion ψ ha hab).strandFigure_moved (slabLift_mem_region_iff ha hab hb)]
    have key : ∀ z ∈ N.strandFigure D.height, z.1.1 ∉ O → movePoint Φ z = z := fun z _ hz => by
      have hev : (Φ : X.carrier × ℝ → X.carrier × ℝ) =ᶠ[𝓝 z.1] id := by
        filter_upwards [(ψ.isCompact_support.isClosed.isOpen_compl.preimage
          continuous_fst).mem_nhds (show z.1 ∈ Prod.fst ⁻¹' ψ.supportᶜ from fun h => hz (hS h))]
          with p hp
        exact slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl hp)
      have hid : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ z.1 v :
            EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun v => by
        rw [hev.mfderiv_eq, mfderiv_id]
        rfl
      exact figurePoint_ext hev.self_of_nhds (hid _) (hid _)
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      have hy' : y.1.1 ∉ O := fun h => hz ((slabLift_fst_mem_iff hS _).2 h)
      exact ⟨(key y hy hy').symm ▸ hy, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨⟨z, hy, key z hy hz⟩, hz⟩
  · rw [(N.slabMotion ψ ha hab).couponFigure_moved]
    have key : ∀ w ∈ N.couponFigure, (∃ q, (w.1 q).1 ∉ O) → (Φ : _ → _) ∘ w.1 = w.1 := by
      rintro w ⟨c, -, ρ, hρ, -⟩ ⟨q, hq⟩
      rw [hρ q] at hq
      have hd := (hc c).resolve_left fun h => hq (h (mem_image_of_mem _ (ρ q).2))
      funext q'
      refine slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl fun h => ?_)
      rw [hρ q'] at h
      exact disjoint_left.1 hd (mem_image_of_mem _ (ρ q').2) (hS h)
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, q, hq⟩
      have e := key y hy ⟨q, fun h => hq ((slabLift_fst_mem_iff hS _).2 h)⟩
      change ((Φ : _ → _) ∘ y.1, y.2) ∈ {w ∈ N.couponFigure | _}
      rw [e]
      exact ⟨hy, q, show (y.1 q).1 ∈ Oᶜ from congrFun e q ▸ hq⟩
    · rintro ⟨hy, hq⟩
      exact ⟨⟨w, hy, Prod.ext (key w hy hq) rfl⟩, hq⟩

end DefectTQFT.FRS.Network

end
