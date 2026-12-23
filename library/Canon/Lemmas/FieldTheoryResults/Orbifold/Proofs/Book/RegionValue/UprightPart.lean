/-
The coupons of a graph of a filling in a part made upright inside that part.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Reading

/-!
# Coupons made upright in a part

Let some coupons of a graph of a filling lie in an open part of a chart of space and let the others
stay off it and be upright there already.  A diffeomorphism of the filling that follows the collars
and moves only a compact subset of the part makes all of them upright, so that the graph can then
be read exactly, and what is off the part stays as it is.

## Main results

* `FieldTheoryResults.Orbifold.exists_upright_part`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing RibbonGraphB
  RibbonGraphB.Diagram Set Filter Function

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
  {β : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}

/-- **Coupons made upright in a part.**  When each coupon is either inside the image of the open
part `O₀` or off it and upright, a diffeomorphism that follows the collars and fixes what is off a
compact subset of the part makes every coupon upright. -/
theorem exists_upright_part (hU : IsOpen U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U) (hβi : InjOn β U)
    (hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation β p)
    {O₀ : Set (ℝ × ℝ × ℝ)} (hO₀ : IsOpen O₀) (hsub : O₀ ⊆ U)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)
    (hsplit : ∀ w ∈ T.figure.2, (∀ q, w.1 q ∈ β '' O₀) ∨ (∀ q, w.1 q ∉ β '' O₀) ∧
      ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ q ∈ unitSquare, f q ∈ U ∧ Function.Injective (fderiv ℝ f q) ∧
          0 < (fderiv ℝ f q (0, 1)).2.2) ∧ IsSameCoupon (fun q => β (f q)) w.1) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (hψ : CGP.IsBordismEquiv W W ψ)
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ O₀ ∧ (∀ x ∉ β '' K, ψ x = x) ∧
      ∀ w ∈ (T.map ψ hψ).figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ q ∈ unitSquare, f q ∈ U ∧ Function.Injective (fderiv ℝ f q) ∧
          0 < (fderiv ℝ f q (0, 1)).2.2) ∧ IsSameCoupon (fun q => β (f q)) w.1 := by
  classical
  by_cases h : T.nhd.Nonempty
  swap
  · refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ∅, isCompact_empty, empty_subset _,
      fun _ _ => rfl, fun w hw => ?_⟩
    rw [T.figure_map] at hw
    obtain ⟨w₀, hw₀, -⟩ := hw
    exact absurd ((CobordismGraph.mem_figure_snd_iff _ _).1 hw₀).1 h
  set D := T.diagram
  -- the canonical coupons
  have hcan : ∀ c, ((fun q : unitSquare => T.chart h (D.plaque c q),
      Arrow.mk (D.colouring.coupon c)) : (unitSquare → W.carrier) × Arrow C) ∈ T.figure.2 :=
    fun c =>
    (CobordismGraph.mem_figure_snd_iff _ _).2
      ⟨h, _, mem_range_self c, rfl, IsSameCoupon.refl _⟩
  -- the lift of the chart at the coupons in the part
  obtain ⟨hO, L, hL, hLs⟩ := exists_spaceLift hO₀ (hβ.mono hsub) (hβi.mono hsub)
    (fun p hp => hβo p (hsub hp)) T h
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' O₀)
  let In : Finset _ := Finset.univ.filter fun c =>
    ∀ q : unitSquare, T.chart h (D.plaque c q) ∈ β '' O₀
  have hmem : ∀ c ∈ In, ∀ q ∈ unitSquare, D.plaque c q ∈ O := fun c hc q hq =>
    ⟨⟨T.support_subset_nhd ⟨D.plaque_mem_support c hq, D.plaque_mem_openCube c q hq⟩,
      D.plaque_mem_openCube c q hq⟩, (Finset.mem_filter.1 hc).2 ⟨q, hq⟩⟩
  have hPc : IsCompact (⋃ c ∈ In, D.plaque c '' unitSquare) :=
    In.finite_toSet.isCompact_biUnion fun c _ =>
      (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
  obtain ⟨χ, hχ, -, hχ1, Q, hQ, hQO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hPc hO
    (iUnion₂_subset fun c hc => image_subset_iff.2 fun q hq => hmem c hc q hq)
  set Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => χ x • L x
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Q
    · exact hχ.contDiffAt.smul (hL.contDiffAt (hO.mem_nhds (hQO hx)))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [Θ, hχ0 y hy]
  have hev : ∀ c ∈ In, ∀ q ∈ unitSquare, Θ =ᶠ[𝓝 (D.plaque c q)] L := fun c hc q hq => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 _
      (mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hq⟩)] with y hy
    simp [Θ, hy]
  have hΘq : ∀ c ∈ In, ∀ q ∈ unitSquare,
      Θ (D.plaque c q) ∈ O₀ ∧ β (Θ (D.plaque c q)) = T.chart h (D.plaque c q) :=
    fun c hc q hq => by
    rw [(hev c hc q hq).self_of_nhds]
    exact ⟨(hLs _ (hmem c hc q hq)).1, (hLs _ (hmem c hc q hq)).2.1⟩
  -- these coupons made upright
  let e := In.equivFin
  set f : Fin In.card → ℝ × ℝ → ℝ × ℝ × ℝ := fun i q => Θ (D.plaque (e.symm i) q)
  have hfc : ∀ i, ContDiff ℝ ∞ (f i) := fun i => hΘ.comp (D.plaque_contDiff _)
  have hfi : ∀ i, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (f i) q) := fun i q hq => by
    intro x y hxy
    have hc := (e.symm i).2
    rw [fderiv_comp_space (hΘ.differentiable (by simp) _)
        ((D.plaque_contDiff _).differentiable (by simp) q),
      fderiv_comp_space (hΘ.differentiable (by simp) _)
        ((D.plaque_contDiff _).differentiable (by simp) q), (hev _ hc q hq).fderiv_eq] at hxy
    exact D.plaque_immersion _ q hq
      (injective_of_det3_pos _ (hLs _ (hmem _ hc q hq)).2.2 hxy)
  obtain ⟨g, K, hK, hKO, hfix, hgdet, hup⟩ :=
    SkeinStructure.GraphBasis.exists_upright_diffeomorph (f := f) hfc hfi
      (fun i i' q hq q' hq' e' => by
        have e₁ : T.chart h (D.plaque (e.symm i) q) = T.chart h (D.plaque (e.symm i') q') := by
          rw [← (hΘq _ (e.symm i).2 q hq).2, ← (hΘq _ (e.symm i').2 q' hq').2]
          exact congrArg β e'
        obtain ⟨hc, hq⟩ := D.plaque_injective _ _ q q' hq hq'
          (T.injOn_chart h (hmem _ (e.symm i).2 q hq).1.1 (hmem _ (e.symm i').2 q' hq').1.1 e₁)
        exact ⟨e.symm.injective (Subtype.ext hc), hq⟩)
      hO₀ fun i q hq => (hΘq _ (e.symm i).2 q hq).1
  obtain ⟨H, hH, happ, hgU, hHout⟩ :=
    exists_chartDiffeo hU hβ hβi hβo g hgdet hK (hKO.trans hsub) hfix
  refine ⟨H, hH, K, hK, hKO, hHout, fun w hw => ?_⟩
  rw [T.figure_map] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨_, _, ⟨c, rfl⟩, -, hs⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw₀
  have hs' : IsSameCoupon (fun q : unitSquare => H (T.chart h (D.plaque c q)))
      (fun q => H (w₀.1 q)) :=
    IsSameCoupon.comp_left hs H
  rcases hsplit _ (hcan c) with hin | ⟨hout, f₀, hf₀, hfq₀, hsame⟩
  · have hc : c ∈ In := Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩
    obtain ⟨i, hi⟩ := e.symm.surjective ⟨c, hc⟩
    have hci : (e.symm i : _) = c := congrArg Subtype.val hi
    have hgd : ∀ x, DifferentiableAt ℝ g x := fun x =>
      g.contMDiff.contDiff.differentiable (by simp) x
    refine ⟨fun q => g (f i q), g.contMDiff.contDiff.comp (hfc i), fun q hq => ⟨hgU _ (hsub ?_),
      ?_, hup i q hq⟩, ?_⟩
    · exact (hΘq _ (e.symm i).2 q hq).1
    · intro x y hxy
      rw [fderiv_comp_space (hgd _) ((hfc i).differentiable (by simp) q),
        fderiv_comp_space (hgd _) ((hfc i).differentiable (by simp) q)] at hxy
      exact hfi i q hq (injective_of_det3_pos _ (hgdet _) hxy)
    · show IsSameCoupon _ (fun q => H (w₀.1 q))
      convert hs' using 1
      funext q
      show β (g (Θ (D.plaque (e.symm i) q))) = _
      rw [hci, ← happ _ (hsub (hΘq c hc q q.2).1), (hΘq c hc q q.2).2]
  · refine ⟨f₀, hf₀, hfq₀, hsame.trans ?_⟩
    show IsSameCoupon _ (fun q => H (w₀.1 q))
    convert hs' using 1
    funext q
    exact (hHout _ fun hm => hout q (image_mono hKO hm)).symm

end FieldTheoryResults.Orbifold

end
