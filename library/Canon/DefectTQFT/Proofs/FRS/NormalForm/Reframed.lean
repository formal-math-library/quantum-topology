/-
Networks with other framings.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Move

/-!
# Networks with other framings

A network keeps being one if its framings are replaced by continuous ones, nowhere tangent to the
ribbons and upright at the attached ends.  If a diffeomorphism of `X × ℝ` fixed on the double and
on all points of the network carries the old classes of framings to the new ones, both networks
have the same vectors.

## Main definitions

* `DefectTQFT.FRS.Network.reframed`: the network with other framings.

## Main results

* `DefectTQFT.FRS.Network.haveEqualVectors_reframed`: equal vectors.
-/

open CategoryTheory MonoidalCategory Set DGGPR Manifold
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The network with the framings `ν`.** -/
def reframed (N : Network X) (ν : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (hcont : ∀ r, ContinuousOn (fun s => (⟨N.strand r s, ν r s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity (N.strand r) s, ν r s])
    (hend : ∀ r e, ¬ N.graph.IsFree (r, e) → ν r (level e) = (0, 1)) : Network X where
  graph := N.graph
  colouring := N.colouring
  kind := N.kind
  strand := N.strand
  framing := ν
  plaque := N.plaque
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn := N.strand_contMDiffOn
  framing_continuousOn := hcont
  framing_independent := hind
  plaque_contMDiffOn := N.plaque_contMDiffOn
  plaque_interior := N.plaque_interior
  plaque_positive := N.plaque_positive
  plaque_injective := N.plaque_injective
  strand_injective := N.strand_injective
  strand_plaque := N.strand_plaque
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    exact ⟨h3.1, fun {b x} hbx => ⟨(h3.2 hbx).1, (h3.2 hbx).2.1,
      hend b.1 b.2 fun hf => hf.2 c top (List.of_mem_zip hbx).1⟩⟩

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **Reframing keeps the vectors**, if a diffeomorphism fixed on the double, the ribbons and the
coupons, which preserves the orientation and the region, carries the classes of framings. -/
theorem haveEqualVectors_reframed (N : Network X)
    {ν : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hcont : ∀ r, ContinuousOn (fun s => (⟨N.strand r s, ν r s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity (N.strand r) s, ν r s])
    (hend : ∀ r e, ¬ N.graph.IsFree (r, e) → ν r (level e) = (0, 1))
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (hΦ : (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) Φ)
    (hregion : ∀ p, (Φ p).2 ^ 2 ≤ D.height (Φ p).1 ↔ p.2 ^ 2 ≤ D.height p.1)
    (hfix : ∀ p, p.2 ^ 2 = D.height p.1 → Φ p = p)
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Φ (N.strand r s) = N.strand r s)
    (hplaque : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, Φ (N.plaque c q, 0) = (N.plaque c q, 0))
    (hframe : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 →
      ∃ β γ : ℝ, 0 < β ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (N.strand r s) (N.framing r s) :
          EuclideanSpace ℝ (Fin 2) × ℝ) = β • ν r s + γ • curveVelocity (N.strand r) s) :
    HaveEqualVectors Z.map Z.unit D N (N.reframed ν hcont hind hend) := by
  set N' := N.reframed ν hcont hind hend
  let L : ∀ p, EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := fun p =>
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      L (N.strand r s) (curveVelocity (N.strand r) s) = curveVelocity (N.strand r) s := by
    intro r s hs
    have h1 := congrArg (fun T => T (1 : ℝ)) (mfderiv_comp_mfderivWithin s
      (Φ.mdifferentiable (by simp) _)
      ((N.strand_contMDiffOn r s hs).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt))
    have h2 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (f₁ := Φ ∘ N.strand r) (f := N.strand r) (s := Icc (0 : ℝ) 1) (x := s)
      (fun t ht => hstrand r t ht) (hstrand r s hs)
    exact h1.symm.trans (congrArg (fun T => T (1 : ℝ)) h2)
  have hcoupon : (fun w => (Φ ∘ w.1, w.2)) '' N.couponFigure = N'.couponFigure := by
    refine Eq.trans (image_congr (g := id) fun w hw => ?_) (image_id _)
    obtain ⟨c, -, ρ, hρ, -⟩ := hw
    exact Prod.ext (funext fun q => by
      show Φ (w.1 q) = w.1 q
      rw [hρ q]
      exact hplaque c _ (ρ q).2) rfl
  have hstrands : movePoint Φ '' N.strandFigure D.height = N'.strandFigure D.height := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨β, γ, hβ, hν⟩ := hframe r s hs hin
      refine ⟨r, s, hs, hin, a, ha, b * β, mul_pos hb hβ, b * γ + c, ?_⟩
      obtain ⟨h1, h2⟩ := map_combination (L (N.strand r s)) a b c
        (curveVelocity (N.strand r) s) (N.framing r s)
      refine figurePoint_ext (hstrand r s hs) (h1.trans (congrArg (a • ·) (hvel r s hs)))
        (h2.trans ((congrArg₂ (b • · + c • ·) hν (hvel r s hs)).trans ?_))
      show b • (β • ν r s + γ • curveVelocity (N.strand r) s) + c • curveVelocity (N.strand r) s =
        (b * β) • ν r s + (b * γ + c) • curveVelocity (N.strand r) s
      module
    · rintro ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩
      obtain ⟨β, γ, hβ, hν⟩ := hframe r s hs hin
      refine ⟨_, ⟨r, s, hs, hin, a, ha, b / β, div_pos hb hβ, c - b / β * γ, rfl⟩, ?_⟩
      obtain ⟨h1, h2⟩ := map_combination (L (N.strand r s)) a (b / β) (c - b / β * γ)
        (curveVelocity (N.strand r) s) (N.framing r s)
      refine figurePoint_ext (hstrand r s hs) (h1.trans (congrArg (a • ·) (hvel r s hs)))
        (h2.trans ((congrArg₂ ((b / β) • · + (c - b / β * γ) • ·) hν (hvel r s hs)).trans ?_))
      show (b / β) • (β • ν r s + γ • curveVelocity (N.strand r) s) +
        (c - b / β * γ) • curveVelocity (N.strand r) s =
          b • ν r s + c • curveVelocity (N.strand r) s
      match_scalars <;> field_simp
      ring
  have hincl : ∀ t, Φ (D.incl t) = D.incl t := fun t =>
    hfix _ (D.range_incl.subset (mem_range_self t))
  have himage : Φ '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1} := by
    ext q
    refine ⟨?_, fun hq => ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hregion p).2 hp
    · exact (hregion _).1 (by rwa [Φ.apply_symm_apply])
  refine ⟨⟨fun ⟨M, hM⟩ => ⟨M, hM.of_movePoint Φ hΦ himage hincl hstrands hcoupon⟩,
    fun ⟨M, hM⟩ => ⟨M, hM.of_movePoint Φ.symm ?_ ?_ ?_ ?_ ?_⟩⟩,
    fun M M' hM hM' =>
      hM.fillingVector_eq_of_movePoint Z hM' Φ hΦ himage hincl hstrands hcoupon⟩
  · exact hΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))
  · conv_lhs => rw [← himage]
    rw [image_image]
    simp
  · intro t
    conv_lhs => rw [← hincl t]
    exact Φ.symm_apply_apply _
  · rw [← hstrands, image_image]
    refine (image_congr fun z _ => ?_).trans (image_id _)
    exact figurePoint_ext (Φ.symm_apply_apply _) (mfderiv_symm_mfderiv Φ z.1 z.2.1)
      (mfderiv_symm_mfderiv Φ z.1 z.2.2.1)
  · rw [← hcoupon, image_image]
    refine Eq.trans (image_congr (g := id) fun w _ => ?_) (image_id _)
    exact Prod.ext (funext fun q => Φ.symm_apply_apply (w.1 q)) rfl

end DefectTQFT.FRS.Network

end
