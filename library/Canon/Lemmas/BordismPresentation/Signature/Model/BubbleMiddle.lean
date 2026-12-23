/-
The three classes on the closed-up surface of the middle of a bubble.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleDegree

/-!
# The middle of a bubble

Let the surface of the middle of a bubble be made of two surfaces read in a standard pair of
pants `W`: the second by an orientation preserving diffeomorphism, the first by a map which sends
its ends to the matching ends.  The winding map of `W` gives on the closed-up surface a map `q`,
turning the second surface by `i` and `j` on the legs changes its class by `-(i + j)` times that of
a map `a` over the bounding 3-manifold, and the cup product of `a` and `q` takes the value `1`.

## Main results

* `BordismPresentation.Signature.exists_middle_classes`.
-/

open Set Function Manifold AlgebraicTopology BordismB BordismB.CSig BordismB.PlanarBalance
open scoped Manifold ContDiff Topology
open BordismPresentation.SignatureLayer BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Signature

variable {A A₂ : Obj} {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A}
  {a₁ : R.bordism.carrier → S.bordism.carrier} {a₂ : P.bordism.carrier → S.bordism.carrier}
  {k₁ : R.bounding.carrier → S.bounding.carrier} {k₂ : P.bounding.carrier → S.bounding.carrier}

/-- The points of the ends of a standard pair of pants, seen from the centre of the first leg. -/
theorem norm_sub_left_centre {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (h : IsStandardPants W ι) (v : Circle) :
    ‖ι (W.inEnd (Sum.inl v)) - -1 / 4‖ = 1 / 12 ∧
      1 / 8 ≤ ‖ι (W.inEnd (Sum.inr v)) - -1 / 4‖ ∧ 1 / 8 ≤ ‖ι (W.outEnd v) - -1 / 4‖ := by
  have eL : ι (W.inEnd (Sum.inl v)) = -1 / 4 + ((1 / 12 : ℝ) : ℂ) * v :=
    (h.2.2.1 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  have eR : ι (W.inEnd (Sum.inr v)) = 1 / 4 + ((1 / 12 : ℝ) : ℂ) * v :=
    (h.2.2.2.1 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  have eO : ι (W.outEnd v) = v := (h.2.2.2.2 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  have hv : ‖((1 / 12 : ℝ) : ℂ) * (v : ℂ)‖ = 1 / 12 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  refine ⟨by rw [eL, add_sub_cancel_left, hv], ?_, ?_⟩
  · rw [eR]
    have h2 : ‖(1 / 4 + ((1 / 12 : ℝ) : ℂ) * v) - 1 / 4‖ ≤ 1 / 12 := by
      rw [add_sub_cancel_left, hv]
    linarith [far_of_near' h2]
  · rw [eO]
    have hv1 : (1 : ℝ) / 2 ≤ ‖(v : ℂ)‖ := by
      rw [Circle.norm_coe]
      norm_num
    have := le_norm_sub_centre (Or.inl rfl) hv1
    linarith

/-- A planar embedding read through an orientation preserving diffeomorphism of the surfaces of
bordisms with any ends is a planar embedding. -/
theorem isPlanarEmbedding_comp {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N}
    {W' : BordismB M' N'} {ι : W'.carrier → ℂ} (h : W'.IsPlanarEmbedding ι)
    (e : W.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ W'.carrier)
    (he : W.orientation.Preserves W'.orientation e) : W.IsPlanarEmbedding (ι ∘ e) :=
  ⟨h.1.comp e.injective, h.2.1.comp e.contMDiff, fun {_} _ _ {_} _ J {_} _ _ f x hf =>
    ((e.symm.contMDiff.contMDiffAt.comp x (h.2.2.1 J (e ∘ f) x hf)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (e.symm_apply_apply (f y)).symm)),
    fun x => Manifold.Orientation.PreservesAt.comp (h.2.2.2 (e x)) (he x)
      (h.2.1.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)⟩

/-- **The classes of the middle of a bubble.** -/
theorem exists_middle_classes (hS : R.IsGluing P S a₁ a₂ k₁ k₂)
    {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} (h : IsStandardPants W ι)
    {G : ℝ → ℝ} (hG₀ : Continuous G) (h0 : G (1 / 12) = 0) (h1 : ∀ r, 1 / 8 ≤ r → G r = 1)
    (i j : ℤ) (e : P.bordism.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ W.carrier)
    (he : P.bordism.orientation.Preserves W.orientation e)
    (r : C(R.bordism.carrier, W.carrier)) (π : A₂.manifold.carrier → Circle ⊕ Circle)
    (hei : ∀ y, e (P.bordism.inEnd y) = W.inEnd (π y))
    (heo : ∀ y, ∃ v, e (P.bordism.outEnd y) = W.outEnd v)
    (hri : ∀ y, ∃ v, r (R.bordism.inEnd y) = W.outEnd v)
    (hro : ∀ y, r (R.bordism.outEnd y) = W.inEnd (π y))
    (χ : C(A₂.bounding.carrier, ℝ)) (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2)
    (hχπ : ∀ y, χ (A₂.bounding.outEnd y) = Sum.elim (fun _ => 0) (fun _ => 1 / 2) (π y))
    (L : C(W.carrier, W.carrier))
    (hL : ∀ p, ι (L p) = radialTurn (-1 / 4) G (2 * Real.pi * i,
      radialTurn (1 / 4) G (2 * Real.pi * j, ι p))) :
    ∃ u : C(W.carrier, UnitAddCircle), (∀ v, u (W.outEnd v) = 0) ∧
      ∃ q q' a : C(S.closed.carrier, UnitAddCircle),
        ((∀ p, q (S.inclIn p) = 0) ∧ (∀ p, q (S.inclOut p) = 0) ∧
          (∀ p, q (S.inclBordism (a₁ p)) = u (r p)) ∧
          ∀ p, q (S.inclBordism (a₂ p)) = u (e p)) ∧
        ((∀ p, q' (S.inclIn p) = 0) ∧ (∀ p, q' (S.inclOut p) = 0) ∧
          (∀ p, q' (S.inclBordism (a₁ p)) = u (r p)) ∧
          ∀ p, q' (S.inclBordism (a₂ p)) = u (L (e p))) ∧
        circleClass q' = circleClass ((1 : ℤ) • q + (-i - j) • a) ∧
        circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap S)) ∧
        ∀ {σ : singularChain S.closed.carrier 2}, IsFundamentalCycle S.closed.orientation σ →
          singularChainBoundary S.closed.carrier 2 σ = 0 →
          ∀ {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.closed.carrier ℝ 1)},
            (∀ φ ψ : singularCocyclesB ℝ S.closed.carrier ℝ 1,
              B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
                Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
            B (circleClass a) (circleClass q) = 1 := by
  obtain ⟨u, ℓ, hu0, hu, hl0, hlL, hlR, hch⟩ := exists_pants_maps h hG₀ h0 h1 i j
  have hmid : ∀ y, ℓ (e (P.bordism.inEnd y)) =
      ((-i - j : ℤ) : ℝ) * (1 - 2 * χ (A₂.bounding.outEnd y)) + j := fun y => by
    rw [hei, hχπ]
    rcases π y with v | v
    · refine (hlL v).trans ?_
      simp only [Sum.elim_inl]
      push_cast
      ring
    · refine (hlR v).trans ?_
      simp only [Sum.elim_inr]
      push_cast
      ring
  have hint : ∀ y, (ℓ (e (P.bordism.inEnd y)) : UnitAddCircle) = 0 := fun y => by
    rw [hei]
    rcases π y with v | v
    · refine (congrArg _ (hlL v)).trans ?_
      rw [← Int.cast_neg, coe_intCast_unitAddCircle]
    · exact (congrArg _ (hlR v)).trans (coe_intCast_unitAddCircle j)
  have hseam : ∀ y, u (r (R.bordism.outEnd y)) = u (e (P.bordism.inEnd y)) := fun y => by
    rw [hro, hei]
  obtain ⟨q, qI, qO, qR, qP⟩ := exists_compositeMap hS (vI := fun _ => (0 : UnitAddCircle))
    (vR := fun p => u (r p)) (vP := fun p => u (e p)) (vO := fun _ => (0 : UnitAddCircle))
    continuous_const (u.continuous.comp r.continuous) (u.continuous.comp e.continuous)
    continuous_const (fun y => by obtain ⟨v, hv⟩ := hri y; rw [hv, hu0]) hseam
    fun y => by obtain ⟨v, hv⟩ := heo y; rw [hv, hu0]
  obtain ⟨q', q'I, q'O, q'R, q'P⟩ := exists_compositeMap hS (vI := fun _ => (0 : UnitAddCircle))
    (vR := fun p => u (r p)) (vP := fun p => u (L (e p))) (vO := fun _ => (0 : UnitAddCircle))
    continuous_const (u.continuous.comp r.continuous)
    (u.continuous.comp (L.continuous.comp e.continuous))
    continuous_const (fun y => by obtain ⟨v, hv⟩ := hri y; rw [hv, hu0])
    (fun y => by rw [hch _ _ (hL _), hint, add_zero, hseam])
    fun y => by
      obtain ⟨v, hv⟩ := heo y
      rw [hch _ _ (hL _), hv, hu0, hl0, AddCircle.coe_zero, add_zero]
  obtain ⟨a, rI, rR, rP, rO, ha, hl, hIR, hRm, hPm, hPO⟩ := exists_bubble_lifts hS χ hχ
  refine ⟨u, hu0, q, q', a, ⟨qI, qO, qR, qP⟩, ⟨q'I, q'O, q'R, q'P⟩,
    circleClass_change hS χ rI rR rP rO hl hIR hRm hPm hPO
      (fun p => by rw [q'I, qI]) (fun p => by rw [q'O, qO]) (fun p => by rw [q'R, qR])
      (ℓ.comp ⟨e, e.continuous⟩) (fun p => by rw [q'P, qP, hch _ _ (hL _)]; rfl) (-i - j) j
      (fun y => by obtain ⟨v, hv⟩ := heo y; simp [hv, hl0]) hmid,
    ha, fun hσ hc _ hB => ?_⟩
  have hn := norm_sub_left_centre h
  refine cupValue_bubble hS χ hχ (isPlanarEmbedding_comp h.1 e he) ?_ ?_ ?_ ?_ q a
    (fun p => (qP p).trans (hu _)) rI rR rP rO hl hIR hRm hPm hPO hσ hc hB
  · rw [range_comp, show range e = univ from e.surjective.range_eq, image_univ]
    exact h.2.1.trans (Set.ext fun z => mem_pants_iff)
  · intro y
    obtain ⟨v, hv⟩ := heo y
    exact (hn v).2.2.trans_eq (congrArg (fun p => ‖ι p - -1 / 4‖) hv).symm
  · intro y hy
    rw [hχπ] at hy
    show ‖ι (e _) - -1 / 4‖ = _
    rw [hei]
    rcases hp : π y with v | v
    · exact (hn v).1
    · rw [hp] at hy
      norm_num at hy
  · intro y hy
    rw [hχπ] at hy
    show _ ≤ ‖ι (e _) - -1 / 4‖
    rw [hei]
    rcases hp : π y with v | v
    · rw [hp] at hy
      norm_num at hy
    · exact (hn v).2.1

end BordismPresentation.Signature
