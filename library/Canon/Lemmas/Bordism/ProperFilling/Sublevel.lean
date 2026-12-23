/-
Regular sublevel sets of a proper function as bordisms.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.ProperFilling.LevelBicollar
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Surface.PositiveFaceMap

/-!
# Sublevel sets as bordisms

The compact sublevel sets `f ≤ c` of a smooth function at regular values are bordisms from the
empty manifold to the level sets, and the part between two levels glues the smaller to the larger.

## Main definitions

* `BordismB.Sublevel o f c`: the sublevel set as a bordism, with its inclusion.

## Main results

* `BordismB.Sublevel.exists_slab`: the part between two levels.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The sublevel set `f ≤ c` as a bordism from the empty manifold to the level set, whose collar
is one side of a bicollar `β` of the level on which `f` is the level plus the first coordinate. -/
structure Sublevel (o : Manifold.Orientation (𝓡∂ (m + 1)) X) (f : X → ℝ) (c : ℝ) where
  /-- The level set. -/
  level : ClosedOrientedManifold m
  /-- The half-width of the bicollar. -/
  δ : ℝ
  /-- The bicollar of the level set. -/
  β : ℝ × level.carrier → X
  /-- The sublevel set. -/
  part : BordismB (ClosedOrientedManifold.empty m) level
  /-- The inclusion of the sublevel set. -/
  incl : part.carrier → X
  δ_pos : 0 < δ
  δ_lt : δ < 1
  isLocalDiffeomorphAt_β : ∀ p : ℝ × level.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p
  injOn_β : InjOn β {p | |p.1| < δ}
  preservesAt_β : ∀ p : ℝ × level.carrier, |p.1| < δ →
    (Manifold.lineOrientation.prod level.orientation).PreservesAt o β p
  f_β : ∀ p : ℝ × level.carrier, |p.1| < δ → f (β p) = c + p.1
  cover : ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ}
  contMDiff_incl : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ incl
  injective_incl : Injective incl
  range_incl : range incl = {x | f x ≤ c}
  isLocalDiffeomorphAt_incl : ∀ w, w ∉ part.outCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ incl w
  preservesAt_incl : ∀ w, w ∉ part.outCollar '' {p | p.1.1 0 = 0} →
    part.orientation.PreservesAt o incl w
  mem_interior_iff : ∀ w, f (incl w) < c ↔ w ∈ (𝓡∂ (m + 1)).interior part.carrier
  incl_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × level.carrier, p.1.1 0 < ε →
    incl (part.outCollar p) = β (-(p.1.1 0), p.2)

/-- **Regular sublevel sets of a proper function are bordisms.** -/
theorem nonempty_sublevel [SigmaCompactSpace X] [BoundarylessManifold (𝓡∂ (m + 1)) X]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) X) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hfc : ∀ c, IsCompact (f ⁻¹' Iic c)) {c : ℝ}
    (hreg : ∀ x, f x = c → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) : Nonempty (Sublevel o f c) := by
  obtain ⟨L, δ, β, hδ, hδ1, hβd, hβi, hβo, hβf, hβc⟩ := exists_bicollar_of_isCompact o hf one_pos
    ((hfc (c + 1)).of_isClosed_subset
      (isClosed_le (hf.continuous.sub continuous_const).abs continuous_const)
      fun x hx => by
        have := (abs_le.1 (show |f x - c| ≤ 1 from hx)).2
        show f x ≤ c + 1
        linarith)
    (fun x _ => BoundarylessManifold.isInteriorPoint) hreg
  have hσ : ∀ p : ℝ × L.carrier, |(-p.1, p.2).1| = |p.1| := fun p => abs_neg p.1
  let σ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × L.carrier) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hσ' : ∀ p : ℝ × L.carrier, |(σ p).1| = |p.1| := fun p => abs_neg p.1
  have habs : ∀ q : EuclideanHalfSpace 1, |-(q.1 0)| = q.1 0 := fun q => by
    rw [abs_neg, abs_of_nonneg q.2]
  obtain ⟨W, j, hj, hji, hjr, hjl, hjint, hjc⟩ :=
    exists_outgoing_of_bicollar o L (ClosedOrientedManifold.empty m) (β ∘ σ)
    (fun x => c - f x) hδ (continuous_const.sub hf.continuous)
    (by simpa [Set.preimage, sub_nonneg] using hfc c)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (fun p hp => (σ.isLocalDiffeomorph p).comp _ _ (hβd _ ((hσ' p).trans_lt hp)))
    (fun p hp q hq h => σ.injective (hβi (show |(σ p).1| < δ from (hσ' p).trans_lt hp)
      (show |(σ q).1| < δ from (hσ' q).trans_lt hq) h))
    (fun p hp => (hβo (-(p.1.1 0), p.2) ((habs p.1).trans_lt hp)).halfCollar_neg
      ((hβd _ ((habs p.1).trans_lt hp)).mdifferentiableAt (by simp)))
    (fun p hp => by
      show c - f (β (σ p)) = p.1
      rw [hβf _ ((hσ' p).trans_lt hp)]
      show c - (c + -p.1) = p.1
      ring)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hβc x (by rwa [abs_sub_comm])
      exact ⟨σ p, (hσ' p).trans_lt hp, congrArg β (Prod.ext (neg_neg p.1) rfl)⟩)
  exact ⟨{
    level := L
    δ := δ
    β := β
    part := W
    incl := j
    δ_pos := hδ
    δ_lt := hδ1
    isLocalDiffeomorphAt_β := hβd
    injOn_β := hβi
    preservesAt_β := hβo
    f_β := hβf
    cover := hβc
    contMDiff_incl := hj
    injective_incl := hji
    range_incl := hjr.trans (Set.ext fun x => show 0 ≤ c - f x ↔ f x ≤ c from sub_nonneg)
    isLocalDiffeomorphAt_incl := fun w hw => (hjl w hw).1
    preservesAt_incl := fun w hw => (hjl w hw).2
    mem_interior_iff := fun w => sub_pos.symm.trans (hjint w)
    incl_outCollar := hjc }⟩

namespace Sublevel

variable {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {f : X → ℝ} {c c' : ℝ}

/-- **The part between two levels** glues the smaller sublevel set to the larger one. -/
theorem exists_slab (S : Sublevel o f c) (S' : Sublevel o f c') (hf : Continuous f)
    (hc : c + 2 ≤ c') :
    ∃ (D : BordismB S.level S'.level) (a : S.part.carrier → S'.part.carrier)
      (b : D.carrier → S'.part.carrier), IsGluing S.part D S'.part a b ∧
      (∀ w, S'.incl (a w) = S.incl w) ∧ ∀ w, c ≤ f (S'.incl (b w)) := by
  have hemb : Topology.IsClosedEmbedding S'.incl :=
    S'.contMDiff_incl.continuous.isClosedEmbedding S'.injective_incl
  have hmem : ∀ {x}, f x ≤ c' → ∃ w, S'.incl w = x := fun {x} hx => S'.range_incl.ge hx
  -- the points below the upper level are off the boundary
  have hoff : ∀ w, f (S'.incl w) < c' → w ∉ S'.part.outCollar '' {p | p.1.1 0 = 0} :=
    fun w hw h => (Set.disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary)
      ((S'.mem_interior_iff w).1 hw) (by rw [S'.part.boundary_eq]; exact Or.inr h)
  -- the smaller sublevel set in the larger one
  choose a ha using fun w : S.part.carrier => hmem (x := S.incl w)
    ((show f (S.incl w) ≤ c from S.range_incl.le (mem_range_self w)).trans (by linarith))
  have hac : Continuous a := hemb.isInducing.continuous_iff.2 (by
    rw [show S'.incl ∘ a = S.incl from funext ha]
    exact S.contMDiff_incl.continuous)
  -- the bicollar in the larger sublevel set
  have hβle : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ → f (S.β p) < c' := fun p hp => by
    rw [S.f_β p hp]
    linarith [(abs_lt.1 hp).2, S.δ_lt]
  have hβex : ∀ p : ℝ × S.level.carrier, ∃ w, |p.1| < S.δ → S'.incl w = S.β p := fun p => by
    by_cases hp : |p.1| < S.δ
    · exact (hmem (hβle p hp).le).imp fun w hw _ => hw
    · exact ⟨a (S.part.outCollar (Manifold.halfLineMk 0, p.2)), fun h => absurd h hp⟩
  choose γ hγ using hβex
  have hopen : IsOpen {p : ℝ × S.level.carrier | |p.1| < S.δ} :=
    isOpen_lt continuous_fst.abs continuous_const
  have hγoff : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ →
      γ p ∉ S'.part.outCollar '' {p | p.1.1 0 = 0} := fun p hp =>
    hoff _ (by rw [hγ p hp]; exact hβle p hp)
  have hγc : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ → ContinuousAt γ p := fun p hp => by
    refine hemb.isInducing.continuousAt_iff.2 ?_
    refine (S.isLocalDiffeomorphAt_β p hp).contMDiffAt.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (hγ q hq).symm
  have hγev : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ → S'.incl ∘ γ =ᶠ[nhds p] S.β :=
    fun p hp => by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact hγ q hq
  have hγd : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ γ p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (S'.isLocalDiffeomorphAt_incl _ (hγoff p hp))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (S.isLocalDiffeomorphAt_β p hp)
        (hγev p hp).symm) (hγc p hp)
  have hγo : ∀ p : ℝ × S.level.carrier, |p.1| < S.δ →
      (Manifold.lineOrientation.prod S.level.orientation).PreservesAt S'.part.orientation γ p :=
    fun p hp => Manifold.Orientation.PreservesAt.of_comp_left
      (S'.preservesAt_incl _ (hγoff p hp)) ((S.preservesAt_β p hp).congr_of_eventuallyEq
        (hγev p hp).symm)
      ((S'.isLocalDiffeomorphAt_incl _ (hγoff p hp)).mdifferentiableAt (by simp))
      ((hγd p hp).mdifferentiableAt (by simp))
  have hnn : ∀ q : EuclideanHalfSpace 1, |q.1 0| = q.1 0 := fun q => abs_of_nonneg q.2
  have hneg : ∀ q : EuclideanHalfSpace 1, |-(q.1 0)| = q.1 0 := fun q => (abs_neg _).trans (hnn q)
  have haoff : ∀ w, a w ∉ S'.part.outCollar '' {p | p.1.1 0 = 0} := fun w => hoff _ (by
    rw [ha]
    exact (show f (S.incl w) ≤ c from S.range_incl.le (mem_range_self w)).trans_lt (by linarith))
  obtain ⟨D, b, -, -, hbr, -, -, -, hglue⟩ := exists_isGluing_of_bicollar S'.part γ
    (fun w => f (S'.incl w) - c) S.δ_pos
    ((hf.comp S'.contMDiff_incl.continuous).sub continuous_const) hγd
    (fun p hp q hq h => S.injOn_β hp hq (by rw [← hγ p hp, h, hγ q hq]))
    (fun p hp => (hγo (p.1.1 0, p.2) ((hnn p.1).trans_lt hp)).halfCollar
      ((hγd _ ((hnn p.1).trans_lt hp)).mdifferentiableAt (by simp)))
    (fun p hp => by rw [hγ p hp, S.f_β p hp, add_sub_cancel_left])
    (fun w hw => by
      obtain ⟨p, hp, hpw⟩ := S.cover _ hw
      exact ⟨p, hp, S'.injective_incl ((hγ p hp).trans hpw)⟩)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩
    (by
      obtain ⟨ε, hε, h⟩ := S'.incl_outCollar
      refine ⟨min ε S'.δ, lt_min hε S'.δ_pos, fun p hp => ?_⟩
      have hp' := (hneg p.1).trans_lt (hp.trans_le (min_le_right _ _))
      rw [h p (hp.trans_le (min_le_left _ _)), S'.f_β _ hp']
      linarith [(abs_lt.1 hp').1, S'.δ_lt, S.δ_lt])
  refine ⟨D, a, b, hglue S.part a hac (fun w w' h => S.injective_incl (by rw [← ha, h, ha])) ?_
    (fun w hw => ?_) ?_ ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ha, fun w =>
      sub_nonneg.1 (hbr.le (mem_range_self w))⟩
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      show f (S'.incl (a v)) - c ≤ 0
      rw [ha]
      exact sub_nonpos.2 (S.range_incl.le (mem_range_self v))
    · intro hw
      obtain ⟨v, hv⟩ := S.range_incl.ge (sub_nonpos.1 (show f (S'.incl w) - c ≤ 0 from hw))
      exact ⟨v, S'.injective_incl ((ha v).trans hv)⟩
  · have hd : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ a w :=
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (S'.isLocalDiffeomorphAt_incl _ (haoff w))
        (by rw [show S'.incl ∘ a = S.incl from funext ha]; exact S.isLocalDiffeomorphAt_incl w hw)
        hac.continuousAt
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_left (S'.preservesAt_incl _ (haoff w))
      (by rw [show S'.incl ∘ a = S.incl from funext ha]; exact S.preservesAt_incl w hw)
      ((S'.isLocalDiffeomorphAt_incl _ (haoff w)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))⟩
  · obtain ⟨ε, hε, h⟩ := S.incl_outCollar
    refine ⟨min ε S.δ, lt_min hε S.δ_pos, fun p hp => S'.injective_incl ?_⟩
    rw [ha, h p (hp.trans_le (min_le_left _ _)),
      hγ _ ((hneg p.1).trans_lt (hp.trans_le (min_le_right _ _)))]

end Sublevel

end BordismB

end
