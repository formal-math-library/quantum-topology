/-
Bordisms with equal models in space are equivalent, and their figures correspond.
-/
import Canon.CGP.Pants
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Bordisms recognised in space

A bordism between two surfaces which a map `ι` identifies with a region of space is equivalent to
every other one which a map `ι'` identifies with the same region, as soon as `ι` and `ι'` agree on
the collars near the ends.  The equivalence is the map `ψ` with `ι' ∘ ψ = ι`: at an interior point
it is smooth by the inverse function theorem, and near an end it carries one collar to the other.
It carries a figure to the figure with the same image in space.

## Main results

* `CGP.exists_isBordismEquiv_of_isSpaceModel`: the diffeomorphism `ψ`.
* `CGP.ManifoldFigure.map_eq_of_image_eq`: it carries figures with one image in space to each
  other.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP

variable {M N : ClosedOrientedManifold 2} {W W' : BordismB M N}
  {ι : W.carrier → ℝ × ℝ × ℝ} {ι' : W'.carrier → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)} {ε : ℝ}

/-- The map `q ↦ ι'⁻¹ (ι q)` between two bordisms with the same model in space and the same
collars near the ends is smooth. -/
theorem contMDiff_of_comp_eq_of_isSpaceModel (hι : IsSpaceModel W ι K)
    (hι' : IsSpaceModel W' ι' K) (hε : 0 < ε)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ι (W.inCollar p) = ι' (W'.inCollar p))
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ι (W.outCollar p) = ι' (W'.outCollar p))
    {f : W.carrier → W'.carrier} (hf : ∀ q, ι' (f q) = ι q) :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f := by
  obtain ⟨hs, hinj, -, -⟩ := hι
  obtain ⟨hs', hinj', -, ho'⟩ := hι'
  intro w
  -- near an end the map carries one collar to the other
  have hend : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
      {c' : EuclideanHalfSpace 1 × F.carrier → W'.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c → Function.Injective c →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' →
      (∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 < ε → ι (c p) = ι' (c' p)) →
      ∀ z, z.1.1 0 = 0 → c z = w → ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f w := by
    intro F c c' hc hcinj hc' hcc z hz hzw
    subst hzw
    have hd := hc z
    have hi : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ hd.localInverse (c z) :=
      hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
    refine ((hc'.contMDiff _).comp (c z) hi).congr_of_eventuallyEq ?_
    have hsrc : ∀ᶠ q in 𝓝 (c z), q ∈ hd.localInverse.source :=
      hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source
    have hLz : hd.localInverse (c z) = z :=
      hcinj (hd.localInverse_right_inv hd.localInverse_mem_source)
    have hcont : Continuous fun a : EuclideanHalfSpace 1 × F.carrier => a.1.1 0 := by fun_prop
    have hsmall : ∀ᶠ q in 𝓝 (c z), (hd.localInverse q).1.1 0 < ε :=
      (hcont.continuousAt.comp hi.continuousAt).eventually_lt_const
        (by rw [Function.comp_apply, hLz, hz]; exact hε)
    filter_upwards [hsrc, hsmall] with q hq hlt
    refine hinj' ((hf q).trans ?_)
    conv_lhs => rw [← hd.localInverse_right_inv hq]
    exact hcc _ hlt
  rcases (𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint w with hw | hw
  · have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (f w) := by
      rcases (𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint (f w) with h | h
      · exact h
      · refine absurd ?_ ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw)
        show w ∈ (𝓡∂ (2 + 1)).boundary W.carrier
        have h' : f w ∈ (𝓡∂ (2 + 1)).boundary W'.carrier := h
        rw [W.boundary_eq]
        rw [W'.boundary_eq] at h'
        rcases h' with ⟨z, hz, hq⟩ | ⟨z, hz, hq⟩
        · exact Or.inl ⟨z, hz, hinj ((hin z (lt_of_eq_of_lt hz hε)).trans (hq ▸ hf w))⟩
        · exact Or.inr ⟨z, hz, hinj ((hout z (lt_of_eq_of_lt hz hε)).trans (hq ▸ hf w))⟩
    obtain ⟨L, hL, -⟩ := ho' (f w)
    have hbij : Function.Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' (f w)) := by
      have e : ⇑L = ⇑(mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' (f w)) := funext hL
      exact e ▸ L.bijective
    have hd := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
      (Eventually.of_forall fun y => hs' y) hbij
    have hi : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ hd.localInverse (ι w) := by
      rw [← hf w]
      exact hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
    refine (hi.comp w (hs w)).congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ q in 𝓝 w, ι q ∈ hd.localInverse.source :=
      hs.continuous.continuousAt.preimage_mem_nhds
        (hd.localInverse.open_source.mem_nhds (hf w ▸ hd.localInverse_mem_source))
    filter_upwards [hmem] with q hq
    exact hinj' ((hf q).trans (hd.localInverse_right_inv hq).symm)
  · have hw' : w ∈ (𝓡∂ (2 + 1)).boundary W.carrier := hw
    rw [W.boundary_eq] at hw'
    rcases hw' with ⟨z, hz, hzw⟩ | ⟨z, hz, hzw⟩
    · exact hend W.isLocalDiffeomorph_inCollar W.injective_inCollar
        W'.isLocalDiffeomorph_inCollar hin z hz hzw
    · exact hend W.isLocalDiffeomorph_outCollar W.injective_outCollar
        W'.isLocalDiffeomorph_outCollar hout z hz hzw

/-- **Bordisms with the same model in space are equivalent**, when the collars agree near the
ends, by the diffeomorphism which commutes with the identifications. -/
theorem exists_isBordismEquiv_of_isSpaceModel (hι : IsSpaceModel W ι K)
    (hι' : IsSpaceModel W' ι' K) (hε : 0 < ε)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ι (W.inCollar p) = ι' (W'.inCollar p))
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ι (W.outCollar p) = ι' (W'.outCollar p)) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier,
      IsBordismEquiv W W' ψ ∧ ∀ q, ι' (ψ q) = ι q := by
  have hmem : ∀ q, ∃ p, ι' p = ι q := fun q => by
    have h : ι q ∈ range ι' := by rw [hι'.2.2.1, ← hι.2.2.1]; exact mem_range_self q
    exact h
  have hmem' : ∀ q, ∃ p, ι p = ι' q := fun q => by
    have h : ι' q ∈ range ι := by rw [hι.2.2.1, ← hι'.2.2.1]; exact mem_range_self q
    exact h
  choose f hf using hmem
  choose g hg using hmem'
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier :=
    { toFun := f
      invFun := g
      left_inv := fun q => hι.2.1 ((hg _).trans (hf q))
      right_inv := fun q => hι'.2.1 ((hf _).trans (hg q))
      contMDiff_toFun := contMDiff_of_comp_eq_of_isSpaceModel hι hι' hε hin hout hf
      contMDiff_invFun := contMDiff_of_comp_eq_of_isSpaceModel hι' hι hε
        (fun p hp => (hin p hp).symm) (fun p hp => (hout p hp).symm) hg }
  refine ⟨ψ, ⟨fun q => ?_, ⟨ε, hε, fun p hp => hι'.2.1 ((hf _).trans (hin p hp))⟩,
    ⟨ε, hε, fun p hp => hι'.2.1 ((hf _).trans (hout p hp))⟩⟩, hf⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (hι'.2.2.2 _) ?_
    (hι'.1.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) q)
  have e : ι' ∘ ψ = ι := funext hf
  exact e ▸ hι.2.2.2 q

/-- A map which commutes with the identifications with space carries a figure to the figure with
the same image in space. -/
theorem ManifoldFigure.map_eq_of_image_eq {r : ℕ} [NeZero r] (hι' : IsSpaceModel W' ι' K)
    {ψ : W.carrier → W'.carrier} (hψ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ)
    (he : ∀ q, ι' (ψ q) = ι q) {T : ManifoldFigure r W.carrier}
    {T' : ManifoldFigure r W'.carrier} (hT : T.image ι = T'.image ι') : T.map ψ = T' := by
  have hfun : ι' ∘ ψ = ι := funext he
  have hG : Function.Injective fun z : (Σ q : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) q ×
      TangentSpace (𝓡∂ (2 + 1)) q × WeightModuleB r) =>
      ((ι' z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' z.1 z.2.2.1, z.2.2.2) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) := by
    rintro ⟨q, a, b, c⟩ ⟨q', a', b', c'⟩ h
    obtain rfl : q = q' := hι'.2.1 (congrArg Prod.fst h)
    obtain ⟨L, hL, -⟩ := hι'.2.2.2 q
    have ha : a = a' :=
      L.injective ((hL a).trans ((congrArg (fun z => z.2.1) h).trans (hL a').symm))
    have hb : b = b' :=
      L.injective ((hL b).trans ((congrArg (fun z => z.2.2.1) h).trans (hL b').symm))
    have hc : c = c' := congrArg (fun z => z.2.2.2) h
    rw [ha, hb, hc]
  refine Prod.ext (hG.image_injective ?_) ?_
  · refine Eq.trans ?_ (congrArg Prod.fst hT)
    show _ '' (_ '' T.1) = _ '' T.1
    rw [image_image]
    refine image_congr fun z _ => ?_
    dsimp only
    rw [← hfun, mfderiv_comp z.1 (hι'.1.mdifferentiable (by simp) _) (hψ z.1)]
    rfl
  · have hH : Function.Injective fun w : (unitSquare → W'.carrier) ×
        CategoryTheory.Arrow (WeightModuleB r) => (ι' ∘ w.1, w.2) :=
      fun w w' h => Prod.ext (funext fun q => hι'.2.1 (congrFun (congrArg Prod.fst h) q))
        (congrArg Prod.snd h :)
    refine hH.image_injective (Eq.trans ?_ (congrArg Prod.snd hT))
    show _ '' (_ '' T.2) = _ '' T.2
    rw [image_image]
    refine image_congr fun w _ => ?_
    exact Prod.ext (funext fun q => he (w.1 q)) rfl

end CGP
