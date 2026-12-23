/-
Ribbons parametrised anew, with turned framings.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Rewound ribbons

The ribbons of a network may be parametrised anew by increasing changes of parameter, and their
framings changed by positive multiples and multiples of the velocities, as long as the framings at
attached ends stay.  The figures stay, so do the vectors.

## Main definitions

* `DefectTQFT.FRS.Network.Rewind N`: new parameters and framings for the ribbons of `N`.
* `DefectTQFT.FRS.Network.Rewind.net`: the network with these ribbons.

## Main results

* `DefectTQFT.FRS.Network.Rewind.haveEqualVectors`: equal vectors.
-/

open CategoryTheory Set
open RibbonGraphB (level)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The velocity of a curve after a change of parameter. -/
theorem curveVelocity_comp_time {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {f : ℝ → X × ℝ} {ρ : ℝ → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (hρ : ContDiff ℝ ∞ ρ)
    (hm : MapsTo ρ (Icc 0 1) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun t => f (ρ t)) s = deriv ρ s • curveVelocity f (ρ s) := by
  have h1 := ((hf (ρ s) (hm hs)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp s
    ((hρ.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt)
    hm
  refine (congrArg (fun L => L (1 : ℝ)) (h1.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt))).trans ?_
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (Icc 0 1) (ρ s)
  show L ((1 : ℝ) • deriv ρ s) = deriv ρ s • L 1
  rw [one_smul, ← map_smul, smul_eq_mul, mul_one]

namespace Network

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

/-- New parameters and framings for the ribbons of `N`, the framings positive multiples of the
old ones up to multiples of the velocities, and the old ones at attached ends. -/
structure Rewind (N : Network X) where
  /-- The old parameter of a new one. -/
  time : Fin N.graph.ribbons → ℝ → ℝ
  /-- The new framings. -/
  turned : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ
  contDiff : ∀ r, ContDiff ℝ ∞ (time r)
  deriv_pos : ∀ r t, 0 < deriv (time r) t
  zero : ∀ r, time r 0 = 0
  one : ∀ r, time r 1 = 1
  continuousOn : ∀ r, ContinuousOn (fun s => (⟨N.strand r (time r s), turned r s⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1)
  turn : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ γ : ℝ,
    turned r s = c • N.framing r (time r s) + γ • curveVelocity (N.strand r) (time r s)
  attached : ∀ r e, ¬ N.graph.IsFree (r, e) → turned r (level e) = N.framing r (level e)

namespace Rewind

variable (R : N.Rewind) (r : Fin N.graph.ribbons)

/-- The changes of parameter increase. -/
theorem strictMono : StrictMono (R.time r) :=
  strictMono_of_deriv_pos (R.deriv_pos r)

/-- They keep the interval. -/
theorem mapsTo : MapsTo (R.time r) (Icc 0 1) (Icc 0 1) := fun _ hs =>
  ⟨(R.zero r).ge.trans ((R.strictMono r).monotone hs.1),
    ((R.strictMono r).monotone hs.2).trans (R.one r).le⟩

/-- They keep the open interval. -/
theorem mapsTo_Ioo : MapsTo (R.time r) (Ioo 0 1) (Ioo 0 1) := fun _ hs =>
  ⟨(R.zero r).ge.trans_lt (R.strictMono r hs.1), (R.strictMono r hs.2).trans_le (R.one r).le⟩

/-- They are onto the interval. -/
theorem image_Icc : R.time r '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm (R.mapsTo r).image_subset ?_
  have h := intermediate_value_Icc zero_le_one (R.contDiff r).continuous.continuousOn
  rwa [R.zero r, R.one r] at h

/-- They fix the ends. -/
theorem time_level (e : Bool) : R.time r (level e) = level e := by
  cases e <;> simp [RibbonGraphB.level, R.zero r, R.one r]

/-- The new velocity. -/
theorem curveVelocity_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun t => N.strand r (R.time r t)) s =
      deriv (R.time r) s • curveVelocity (N.strand r) (R.time r s) :=
  curveVelocity_comp_time (N.strand_contMDiffOn r) (R.contDiff r) (R.mapsTo r) hs

/-- **The network with the new ribbons.** -/
def net : Network X where
  graph := N.graph
  colouring := N.colouring
  kind := N.kind
  strand r s := N.strand r (R.time r s)
  framing := R.turned
  plaque := N.plaque
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn r :=
    (N.strand_contMDiffOn r).comp (R.contDiff r).contMDiff.contMDiffOn (R.mapsTo r)
  framing_continuousOn := R.continuousOn
  framing_independent r s hs := by
    obtain ⟨c, hc, γ, e⟩ := R.turn r s hs
    rw [R.curveVelocity_eq r hs, e, LinearIndependent.pair_iff]
    intro x y h
    have h' : (x * deriv (R.time r) s + y * γ) • curveVelocity (N.strand r) (R.time r s) +
        (y * c) • N.framing r (R.time r s) = 0 := by
      rw [← h]; module
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
      (N.framing_independent r _ (R.mapsTo r hs)) _ _ h'
    obtain rfl : y = 0 := (mul_eq_zero.1 h2).resolve_right hc.ne'
    rw [zero_mul, add_zero] at h1
    exact ⟨(mul_eq_zero.1 h1).resolve_right (R.deriv_pos r s).ne', rfl⟩
  plaque_contMDiffOn := N.plaque_contMDiffOn
  plaque_interior := N.plaque_interior
  plaque_positive := N.plaque_positive
  plaque_injective := N.plaque_injective
  strand_injective r r' s hs s' hs' h := by
    obtain ⟨rfl, e⟩ := N.strand_injective r r' _ (R.mapsTo r hs) _ (R.mapsTo r' hs') h
    exact ⟨rfl, (R.strictMono r).injective e⟩
  strand_plaque r c s hs q hq h := by
    obtain ⟨e, top, hmem, ht, hq2⟩ := N.strand_plaque r c _ (R.mapsTo r hs) q hq h
    exact ⟨e, top, hmem, (R.strictMono r).injective (ht.trans (R.time_level r e).symm), hq2⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    obtain ⟨hp, ⟨a, β, hβ, hv⟩, hν⟩ := h3.2 hbx
    have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [RibbonGraphB.level]
    refine ⟨(congrArg (N.strand b.1) (R.time_level b.1 b.2)).trans hp,
      ⟨deriv (R.time b.1) (level b.2) * a,
      deriv (R.time b.1) (level b.2) * β, mul_pos (R.deriv_pos _ _) hβ, ?_⟩,
      (R.attached b.1 b.2 fun h => h.2 c top (List.of_mem_zip hbx).1).trans hν⟩
    rw [R.curveVelocity_eq _ hl, R.time_level, smul_comm, hv, Prod.smul_mk, smul_zero,
      smul_add, smul_smul, smul_smul, mul_assoc]

/-- The figures of the ribbons stay. -/
theorem strandFigure_net (h : X.carrier → ℝ) : R.net.strandFigure h = N.strandFigure h := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, hlt, a, ha, b, hb, c', rfl⟩
    obtain ⟨c, hc, γ, e⟩ := R.turn r s hs
    refine ⟨r, R.time r s, R.mapsTo r hs, hlt, a * deriv (R.time r) s,
      mul_pos ha (R.deriv_pos r s), b * c, mul_pos hb hc, b * γ + c' * deriv (R.time r) s, ?_⟩
    show (⟨N.strand r (R.time r s), a • curveVelocity (fun t => N.strand r (R.time r t)) s,
      b • R.turned r s + c' • curveVelocity (fun t => N.strand r (R.time r t)) s,
      N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = _
    refine congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show a • curveVelocity (fun t => N.strand r (R.time r t)) s = _
      rw [R.curveVelocity_eq r hs, smul_smul]
    · show b • R.turned r s + c' • curveVelocity (fun t => N.strand r (R.time r t)) s =
        (b * c) • N.framing r (R.time r s) +
          (b * γ + c' * deriv (R.time r) s) • curveVelocity (N.strand r) (R.time r s)
      rw [R.curveVelocity_eq r hs, e]
      module
  · rintro ⟨r, x, hx, hlt, a, ha, b, hb, c', rfl⟩
    obtain ⟨s, hs, rfl⟩ := (R.image_Icc r).symm ▸ hx
    obtain ⟨c, hc, γ, e⟩ := R.turn r s hs
    refine ⟨r, s, hs, hlt, a / deriv (R.time r) s, div_pos ha (R.deriv_pos r s), b / c,
      div_pos hb hc, (c' - b / c * γ) / deriv (R.time r) s, ?_⟩
    show _ = (⟨N.strand r (R.time r s), (a / deriv (R.time r) s) •
      curveVelocity (fun t => N.strand r (R.time r t)) s,
      (b / c) • R.turned r s + ((c' - b / c * γ) / deriv (R.time r) s) •
        curveVelocity (fun t => N.strand r (R.time r t)) s,
      N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)
    have hd := (R.deriv_pos r s).ne'
    refine congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show a • curveVelocity (N.strand r) (R.time r s) = (a / deriv (R.time r) s) •
        curveVelocity (fun t => N.strand r (R.time r t)) s
      rw [R.curveVelocity_eq r hs, smul_smul, div_mul_cancel₀ _ hd]
    · show b • N.framing r (R.time r s) + c' • curveVelocity (N.strand r) (R.time r s) =
        (b / c) • R.turned r s + ((c' - b / c * γ) / deriv (R.time r) s) •
          curveVelocity (fun t => N.strand r (R.time r t)) s
      rw [R.curveVelocity_eq r hs, e, smul_add, smul_smul, smul_smul, smul_smul,
        div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hc.ne']
      module

/-- The ribbons stay in the region. -/
theorem isInRegion {D : Double X} (h : N.IsInRegion D) : R.net.IsInRegion D := by
  refine ⟨fun r s hs => h.inner r _ (R.mapsTo_Ioo r hs), fun b hb => ?_⟩
  have e : R.net.strand b.1 (level b.2) = N.strand b.1 (level b.2) :=
    congrArg (N.strand b.1) (R.time_level b.1 b.2)
  rw [e]
  exact h.free_end b hb

/-- The ribbons have the old places. -/
theorem image_strand (r : Fin N.graph.ribbons) :
    (fun s => (R.net.strand r s).1) '' Icc 0 1 = (fun s => (N.strand r s).1) '' Icc 0 1 := by
  conv_rhs => rw [← R.image_Icc r, image_image]
  rfl

/-- The new network has the same shadow. -/
theorem shadow_net : R.net.shadow = N.shadow :=
  congrArg₂ (· ∪ ·) rfl (iUnion_congr fun r => iUnion_congr fun _ => R.image_strand r)

end Rewind

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {N : Network X}

/-- **Rewound ribbons do not change the vectors.** -/
theorem Rewind.haveEqualVectors (R : N.Rewind) :
    HaveEqualVectors Z.map Z.unit D N R.net := by
  have e : AgreeOn D.height N R.net univ := ⟨by rw [R.strandFigure_net], rfl⟩
  exact ⟨⟨fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ e⟩,
    fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ e.symm⟩⟩,
    fun M M' hM hM' => (hM.of_agreeOn_univ e).fillingVector_eq Z hM'⟩

end Network

end DefectTQFT.FRS

end
