/-
The signs of trajectories do not depend on the multiple of the complex structure.
-/
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.Terms
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms

/-!
# Exchanging the reference operators

Let two choices `A` and `A'` of operators orient the critical points, both complex linear early on.
Each border that orients a point for `A` has a partner for `A'` which orients it in the same way.
With these partners every trajectory has the same signs for both choices.  So the multiple of the
complex structure in the official operators does not matter.

## Main definitions

* `ComplementaryLemmas.MonopoleReference.HasPointSign`: the sign of a border that orients a point.
* `ComplementaryLemmas.MonopoleReference.IsPartner`: borders for two choices that orient a point alike.

## Main results

* `ComplementaryLemmas.MonopoleReference.isSign_iff_of_isPartner`: the signs of a path for two choices.
* `ComplementaryLemmas.MonopoleReference.exists_isGluingSign_iff`: the official signs for another multiple
  of the complex structure.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FloerAnalysis.Orientation (stabilise stabilise_level isFraming_stabilise relSign_trans
  relSign_stabilise)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border relSign)
open Supplements (IsGluingSign)
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

private theorem tendsto_coe_add_bot {l : Filter ℝ} :
    Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
  tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm

/-- Terms in other coordinates with a weight. -/
private theorem termCongr_congr {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    {b c : Completion S →L[ℝ] Completion S} (h : b = c) (η : ℝ) :
    termCongr U (b - η • .id ℝ _) = termCongr U (c - η • .id ℝ _) := by
  rw [h]

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {A A' : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice}
  {γ γ' : EReal → BlownUp D.Slice}
  {K K' N N' : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B B' : C(EReal × EReal, D.TripleTerm)}

private theorem spinor_ne_zero {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    c.spinor ≠ 0 := fun h => by simpa [h] using hc.2.2

section Terms

/-- The terms of a path at an end depend on the point only. -/
theorem AreTerms.apply_eq_apply (h : AreTerms hT A γ K N k B) (h' : AreTerms hT A γ' K' N' k' B')
    {a a' : EReal} (ha : γ a = γ' a') (t : EReal) : B (t, a) = B' (t, a') := by
  refine eq_of_forall_coe fun v => ?_
  rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe]
  have h1 := (h.apply_eq (switchTime t) a v).symm.trans
    ((congrArg (fun c => extendedSection (A (switchTime t) c (extendedSection.symm ⇑v))) ha).trans
      (h'.apply_eq (switchTime t) a' v))
  exact congrArg _ (sub_left_injective (DFunLike.coe_injective h1))

/-- The late terms depend on the operators for the parameter zero only. -/
theorem AreTerms.apply_top_eq (h : AreTerms hT A γ K N k B) (h' : AreTerms hT A' γ K' N' k' B')
    (hA : A 0 = A' 0) (a : EReal) : B (⊤, a) = B' (⊤, a) := by
  refine eq_of_forall_coe fun v => ?_
  rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe]
  have h1 := (h.apply_eq 0 a v).symm.trans
    ((congrArg (fun A => extendedSection (A (γ a) (extendedSection.symm ⇑v))) hA).trans
      (h'.apply_eq 0 a v))
  exact congrArg _ (sub_left_injective (DFunLike.coe_injective h1))

theorem sliceTerms_congr {z z' : EReal × EReal} (h : B z = B' z') (δ : ℝ) :
    D.sliceTerms B δ z = D.sliceTerms B' δ z' := by
  have h1 (B : C(EReal × EReal, D.TripleTerm)) (z) :
      D.sliceTerms B δ z = termCongr D.sectionEquiv (B z - δ • .id ℝ _) :=
    weightedTerms_apply (Ψ := D.metric.earlyEnd) (F := D.pairs) δ z
  exact (h1 B z).trans ((termCongr_congr D.sectionEquiv h δ).trans (h1 B' z').symm)

theorem cylinderOperator_congr {a b a' b' : EReal}
    (h : ∀ t : ℝ, B (t + a, t + b) = B' (t + a', t + b')) (δ : ℝ) :
    D.cylinderOperator B δ a b = D.cylinderOperator B' δ a' b' := by
  rw [cylinderOperator_eq, cylinderOperator_eq]
  exact congrArg (fun b => D.pairs.evolution slicePairSymbol (weightedTerm D.sectionEquiv
    (hasRates_mul δ) b)) (BoundedContinuousFunction.ext h)

end Terms

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {U : Ultrafilter ℝ} {c : BlownUp D.Slice}
  {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}

variable (ρ B) in
/-- For the signs `ρ` of the operators over the cylinder, the border `f` of the operator that
orients the point `c` has the sign `m` after the small weights which belong to `U`. -/
def HasPointSign (U : Ultrafilter ℝ) (c : BlownUp D.Slice)
    (f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) (m : ℤ) : Prop :=
  ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (z : D.PlacedTerm × D.ComplexTerm),
    (z.1.1, z.2.1) = ((c, D.sliceTerms B δ (⊤, ⊥)), D.sliceTerms B δ (⊥, ⊥)) →
      IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
        ((ρ (.inl z.1) (.inr z.2)).carried D.pairJets D.pairLp) f m

/-- The limits of the operators after small weights. -/
theorem AreTerms.eventually_exists_limits (h : AreTerms hT A γ K N k B) (hA : IsComplexLinear A γ)
    (hc : c.spinor ≠ 0) (a : EReal) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ z : D.PlacedTerm × D.ComplexTerm,
      (z.1.1, z.2.1) = ((c, D.sliceTerms B δ (⊤, a)), D.sliceTerms B δ (⊥, a)) := by
  filter_upwards [eventually_isInvertible_sliceTerms h.isSquareTerm h.adjoint_apply (⊤, a),
    eventually_isInvertible_sliceTerms h.isSquareTerm h.adjoint_apply (⊥, a)] with δ h1 h2
  exact ⟨⟨⟨(c, _), hc, (isInvertible_line_iff _).2 h1⟩,
    ⟨_, h.isComplexTerm_sliceTerms hA δ a, (isInvertible_line_iff _).2 h2⟩⟩, rfl⟩

/-- **The sign of a border that orients a point** is the same for all weights which belong to an
ultrafilter. -/
theorem AreTerms.exists_hasPointSign (hρ : D.IsLimitLine ρ)
    (h : AreTerms hT A (fun _ => c) K N k B) (hA : IsComplexLinear A fun _ => c)
    (hc : c.spinor ≠ 0) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (hf : f.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) : ∃ m : ℤ, m * m = 1 ∧ HasPointSign B ρ U c f m := by
  rw [← switched_zero_bot (γ := fun _ => c)] at hf
  refine exists_sign_of_eventually (C := D.PlacedTerm × D.ComplexTerm)
    (c := fun z => (z.1.1, z.2.1)) (v := fun δ => ((c, D.sliceTerms B δ (⊤, ⊥)),
      D.sliceTerms B δ (⊥, ⊥))) (fun z z' hz => ?_) ?_ (h.eventually_exists_limits hA hc ⊥) hU
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst hz)) (Subtype.ext (congrArg Prod.snd hz))
  · filter_upwards [h.eventually_exists_isSigned 0 ⊥ hf] with δ h1 hδ z hz
    obtain ⟨m, hm⟩ := h1 hδ ((ρ (.inl z.1) (.inr z.2)).carried D.pairJets D.pairLp)
    refine ⟨m, ?_, hm⟩
    have h2 := areSigns_carried (β := Limit.term) Limit.isInvertible_line hρ
    exact hm.hasSign.mul_self (h2.orients (.inl z.1) (.inr z.2)) (cylinderOperator_mem
      (tendsto_coe_add_atTop EReal.zero_ne_bot) tendsto_coe_add_bot
      (tendsto_coe_add_atBot EReal.zero_ne_top) tendsto_coe_add_bot
      (congrArg (fun z => z.1.2) hz) (congrArg Prod.snd hz))

/-- The sign of a border that orients an end of a path. -/
theorem HasPointSign.eventually {m : ℤ} (hf : HasPointSign B ρ U c f m)
    (h : AreTerms hT A (fun _ => c) K N k B) (h' : AreTerms hT A γ K' N' k' B') {a : EReal}
    (ha : ∀ t : ℝ, t + a = a) (hγ : γ a = c) :
    ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (z : D.PlacedTerm × D.ComplexTerm),
      (z.1.1, z.2.1) = ((c, D.sliceTerms B' δ (⊤, a)), D.sliceTerms B' δ (⊥, a)) →
        IsSigned hδ (D.cylinderOperator B' δ 0 a)
          ((ρ (.inl z.1) (.inr z.2)).carried D.pairJets D.pairLp) f m := by
  have h1 (t : EReal) : B' (t, a) = B (t, ⊥) := h'.apply_eq_apply h hγ t
  filter_upwards [hf] with δ hf hδ z hz
  rw [sliceTerms_congr (h1 ⊤) δ, sliceTerms_congr (h1 ⊥) δ] at hz
  rw [cylinderOperator_congr (B := B') (B' := B) (a' := 0) (b' := ⊥) (fun t => by
    rw [ha, EReal.add_bot, h1]) δ]
  exact hf hδ z hz

/-- **The parity of a border** that orients a point is the degree of the late limit. -/
theorem AreTerms.eventually_parity {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)
    (h : AreTerms hT A (fun _ => c) K N k B)
    (hf : f.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : D.PlacedTerm × D.ComplexTerm,
      (z.1.1, z.2.1) = ((c, D.sliceTerms B δ (⊤, ⊥)), D.sliceTerms B δ (⊥, ⊥)) →
        ((f.m + f.n : ℕ) : ZMod 2) = d ⟨z.1.1.2, z.1.2.2⟩ := by
  rw [← switched_zero_bot (γ := fun _ => c)] at hf
  filter_upwards [h.eventually_exists_isSigned 0 ⊥ hf, self_mem_nhdsWithin] with δ h1 hδ z hz
  obtain ⟨_, -, S, hS, -⟩ := h1 hδ ⟨fun _ => 0⟩
  have h2 := hS.toHasVectors.corner_eq.trans ((cylinderOperator_eq D B δ 0 ⊥).trans
    (congrArg (D.pairs.evolution slicePairSymbol) (weightedTerm_diagonal
      (Ψ := D.metric.earlyEnd) (F := D.pairs) (U := D.sectionEquiv) (B := B) δ 0 ⊥)))
  have h3 {l : Filter ℝ} {z : EReal × EReal}
      (h : Tendsto (fun t : ℝ => ((t : EReal) + 0, (t : EReal) + ⊥)) l (𝓝 z)) :
      Tendsto (diagonal (D.sliceTerms B δ) 0 ⊥) l (𝓝 (D.sliceTerms B δ z)) :=
    ((D.sliceTerms B δ).continuous.tendsto z).comp h
  have h4 := h3 ((tendsto_coe_add_atBot EReal.zero_ne_top).prodMk_nhds tendsto_coe_add_bot)
  have h5 := h3 ((tendsto_coe_add_atTop EReal.zero_ne_bot).prodMk_nhds tendsto_coe_add_bot)
  have hz1 : z.1.1.2 = D.sliceTerms B δ (⊤, ⊥) := congrArg (fun z => z.1.2) hz
  have hz2 : z.2.1 = D.sliceTerms B δ (⊥, ⊥) := congrArg Prod.snd hz
  rw [← hz2] at h4
  rw [← hz1] at h5
  refine (hd.eq_of_corner_eq (s := ⟨z.2.1, z.2.2.2⟩) (t := ⟨z.1.1.2, z.1.2.2⟩) h4 h5 h2
    hS.isInvertible).trans ?_
  rw [hd.eq_zero ⟨z.2.1, z.2.2.2⟩ (line_comp_jetsI z.2.2.1), zero_add]

/-- **Borders with the opposite sign** exist, of the same parity. -/
theorem AreTerms.exists_neg (hρ : D.IsLimitLine ρ) (h : AreTerms hT A (fun _ => c) K N k B)
    (hA : IsComplexLinear A fun _ => c) (hc : c.spinor ≠ 0) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (hf : f.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) {m : ℤ} (hm : m * m = 1) (hs : HasPointSign B ρ U c f m) :
    ∃ g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      g.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
        (evalForms D.Slice) ∧ HasPointSign B ρ U c g (-m) := by
  have hP := (h.switched_eq_iff (δ := 0) 0 ⊥).1
  rw [switched_zero_bot] at hP
  have h0 := isFraming_stabilise (U0 := slowPaths D.Slice 0) (T0 := slowPaths D.Slice 0)
    zero_mem_evalForms hf 1
  let i : Fin (stabilise f 1).n := ⟨f.n, by rw [(stabilise_level f 1).2]; exact Nat.lt_succ_self _⟩
  have h1 := h0.negRow neg_mem_evalForms i
  have h2 : relSign (operatorAt A c) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
      (evalForms D.Slice) ((stabilise f 1).negRow i) f = -1 := by
    rw [← relSign_trans hP h1 h0 hf, relSign_stabilise hP zero_mem_evalForms hf, mul_one]
    exact SingularInstanton.relSign_negRow h0 neg_mem_evalForms (slowPaths D.Slice 0).zero_mem
      (slowPaths D.Slice 0).zero_mem hP.map_zero _
  obtain ⟨m', hm', hs'⟩ := h.exists_hasPointSign hρ hA hc hU h1
  obtain ⟨δ, ⟨h3, h4⟩, h5, ⟨z, hz⟩, hδ⟩ := ((hs.and hs').and (hU (h.eventually_realises.and
    ((h.eventually_exists_limits hA hc ⊥).and self_mem_nhdsWithin)))).exists
  have h6 := (h5 hδ 0 ⊥).2
  rw [switched_zero_bot] at h6
  have h7 := areSigns_carried (β := Limit.term) Limit.isInvertible_line hρ
  have h8 := (h3 hδ z hz).mul_eq_relSign (h5 hδ 0 ⊥).1 h6 (h7.orients (.inl z.1) (.inr z.2))
    (cylinderOperator_mem (tendsto_coe_add_atTop EReal.zero_ne_bot) tendsto_coe_add_bot
      (tendsto_coe_add_atBot EReal.zero_ne_top) tendsto_coe_add_bot
      (congrArg (fun z => z.1.2) hz) (congrArg Prod.snd hz)) hf h1 (h4 hδ z hz)
  have h9 : m' * m = -1 := h8.trans h2
  obtain rfl : m' = -m := by linear_combination m * h9 - m' * hm
  exact ⟨_, h1, hs'⟩

/-- **Borders that orient a point** have the same parity for other reference operators. -/
theorem AreTerms.even_iff (h : AreTerms hT A (fun _ => c) K N k B)
    (hA : IsComplexLinear A fun _ => c) (h' : AreTerms hT A' (fun _ => c) K' N' k' B')
    (hA' : IsComplexLinear A' fun _ => c) (h0 : A 0 = A' 0) (hc : c.spinor ≠ 0)
    (hf : f.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice))
    (hg : g.IsFraming (operatorAt A' c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) : Even (g.m + g.n) ↔ Even (f.m + f.n) := by
  obtain ⟨d, hd⟩ := D.exists_isDegree
  obtain ⟨δ, ⟨h1, h2⟩, ⟨z, hz⟩, z', hz'⟩ := ((h.eventually_parity hd hf).and
    (h'.eventually_parity hd hg)).and ((h.eventually_exists_limits hA hc ⊥).and
      (h'.eventually_exists_limits hA' hc ⊥)) |>.exists
  have h3 : z.1.1.2 = z'.1.1.2 := (congrArg (fun z => z.1.2) hz).trans
    ((sliceTerms_congr (h.apply_top_eq h' h0 ⊥) δ).trans (congrArg (fun z => z.1.2) hz').symm)
  have h4 : ((g.m + g.n : ℕ) : ZMod 2) = (f.m + f.n : ℕ) :=
    (h2 z' hz').trans ((congrArg d (Subtype.ext h3.symm)).trans (h1 z hz).symm)
  rw [← ZMod.natCast_eq_zero_iff_even, h4, ZMod.natCast_eq_zero_iff_even]

/-- The border `g` of other reference operators orients the point `c` as the border `f` does. -/
def IsPartner (hT : SolvableOperator (freeOperator hn)) (ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (U : Ultrafilter ℝ) (A A' : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice)
    (c : BlownUp D.Slice) (f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) : Prop :=
  g.IsFraming (operatorAt A' c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice) ∧
    (Even (g.m + g.n) ↔ Even (f.m + f.n)) ∧ ∃ K N k B K' N' k' B',
      AreTerms hT A (fun _ => c) K N k B ∧ AreTerms hT A' (fun _ => c) K' N' k' B' ∧
        ∃ m : ℤ, HasPointSign B ρ U c f m ∧ HasPointSign B' ρ U c g m

/-- **Borders of other reference operators** that orient a point in the same way exist. -/
theorem AreTerms.exists_isPartner (hρ : D.IsLimitLine ρ) (h : AreTerms hT A (fun _ => c) K N k B)
    (hA : IsComplexLinear A fun _ => c) (h' : AreTerms hT A' (fun _ => c) K' N' k' B')
    (hA' : IsComplexLinear A' fun _ => c) (h0 : A 0 = A' 0) (hc : c.spinor ≠ 0)
    (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (hf : f.IsFraming (operatorAt A c) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) : ∃ g, IsPartner hT ρ U A A' c f g := by
  obtain ⟨m, hm, hs⟩ := h.exists_hasPointSign hρ hA hc hU hf
  obtain ⟨g, hg⟩ := h'.exists_isFraming 0 ⊥
  rw [switched_zero_bot] at hg
  obtain ⟨m', hm', hs'⟩ := h'.exists_hasPointSign hρ hA' hc hU hg
  have h1 := h.even_iff hA h' hA' h0 hc hf (g := g)
  rcases mul_self_eq_mul_self_iff.1 (hm.trans hm'.symm) with rfl | rfl
  · exact ⟨g, hg, h1 hg, K, N, k, B, K', N', k', B', h, h', m, hs, hs'⟩
  · obtain ⟨g, hg, hs'⟩ := h'.exists_neg hρ hA' hc hU hg hm' hs'
    exact ⟨g, hg, h.even_iff hA h' hA' h0 hc hf hg, K, N, k, B, K', N', k', B', h, h', _, hs, hs'⟩

/-- The sign of a path is the product of the signs of its border and of the borders of its ends. -/
private theorem eventually_isSign_iff (hρ : D.IsLimitLine ρ) (h : AreTerms hT A γ K N k B)
    (hA : IsComplexLinear A γ)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (operatorAlong A (fun t : ℝ => γ t) fun _ => 0) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (operatorAt A (γ ⊥)) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice))
    (hg : g.IsFraming (operatorAt A (γ ⊤)) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) {N₀ N₁ K₀ K₁ : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {k₀ k₁ : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₀ B₁ : C(EReal × EReal, D.TripleTerm)} (h₀ : AreTerms hT A (fun _ => γ ⊥) K₀ N₀ k₀ B₀)
    (h₁ : AreTerms hT A (fun _ => γ ⊤) K₁ N₁ k₁ B₁) {mf mg : ℤ}
    (hmf : HasPointSign B₀ ρ U (γ ⊥) f mf) (hmg : HasPointSign B₁ ρ U (γ ⊤) g mg)
    (hc : ∀ a, (γ a).spinor ≠ 0) :
    ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (p p' : D.PlacedTerm),
      p.1 = (γ ⊥, D.sliceTerms B δ (⊤, ⊥)) → p'.1 = (γ ⊤, D.sliceTerms B δ (⊤, ⊤)) →
      ∀ m, IsSigned hδ (D.cylinderOperator B δ ⊤ 0)
          ((ρ (.inl p') (.inl p)).carried D.pairJets D.pairLp) b m → ∀ s,
        IsSign A D.isLocalFrameOn D.field (fun t : ℝ => γ t) b f g s ↔
          s = (-1) ^ (b.m * (f.m + f.n)) * (m * mf * mg) := by
  filter_upwards [hU (h.eventually_isSign_iff.{0} hA hgap hb hf hg),
    hU (h.eventually_exists_limits hA (hc ⊥) ⊥), hU (h.eventually_exists_limits hA (hc ⊤) ⊤),
    hmf.eventually h₀ h (fun t => EReal.add_bot _) rfl,
    hmg.eventually h₁ h (fun t => EReal.coe_add_top t) rfl]
    with δ h1 h2 h3 h4 h5 hδ p p' hp hp' m hm
  obtain ⟨⟨q, β⟩, hβ⟩ := h2
  obtain ⟨⟨q', β'⟩, hβ'⟩ := h3
  obtain rfl : q = p := Subtype.ext ((congrArg Prod.fst hβ).trans hp.symm)
  obtain rfl : q' = p' := Subtype.ext ((congrArg Prod.fst hβ').trans hp'.symm)
  exact h1 hδ (areSigns_carried (β := Limit.term) Limit.isInvertible_line hρ) (x := .inl q)
    (x' := .inr β) (y := .inl q') (y' := .inr β') (congrArg Prod.snd hp) (congrArg Prod.snd hβ)
    (congrArg Prod.snd hp') (congrArg Prod.snd hβ') (isMultiple_carried_complexSigns β'.2.1 β.2.1
      (hρ.eq_given ⟨β', rfl⟩ ⟨β, rfl⟩)) hm (h4 hδ (q, β) hβ) (h5 hδ (q', β') hβ')

/-- **Other reference operators** give a path the same signs, if its ends are oriented in the same
way. -/
theorem isSign_iff_of_isPartner (hρ : D.IsLimitLine ρ) (h : AreTerms hT A γ K N k B)
    (hA : IsComplexLinear A γ)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (h' : AreTerms hT A' γ K' N' k' B') (hA' : IsComplexLinear A' γ)
    (hgap' : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (h0 : A 0 = A' 0) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {b f' g' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (operatorAlong A (fun t : ℝ => γ t) fun _ => 0) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (operatorAt A (γ ⊥)) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice))
    (hg : g.IsFraming (operatorAt A (γ ⊤)) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) (hf' : IsPartner hT ρ U A A' (γ ⊥) f f')
    (hg' : IsPartner hT ρ U A A' (γ ⊤) g g') (hc : ∀ a, (γ a).spinor ≠ 0) (s : ℤ) :
    IsSign A D.isLocalFrameOn D.field (fun t : ℝ => γ t) b f g s ↔
      IsSign A' D.isLocalFrameOn D.field (fun t : ℝ => γ t) b f' g' s := by
  obtain ⟨hf', heven, _, _, _, B₀, _, _, _, B₀', h₀, h₀', mf, hmf, hmf'⟩ := hf'
  obtain ⟨hg', -, _, _, _, B₁, _, _, _, B₁', h₁, h₁', mg, hmg, hmg'⟩ := hg'
  have hb' : b.IsFraming (operatorAlong A' (fun t : ℝ => γ t) fun _ => 0) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice) := by
    have h1 : operatorAlong A (fun t : ℝ => γ t) (fun _ => 0) =
        operatorAlong A' (fun t : ℝ => γ t) fun _ => 0 :=
      funext fun v => funext fun t => congrArg (fun P => extendedTimeDeriv v t + P (γ t) (v t)) h0
    rwa [← h1]
  have h2 := eventually_isSign_iff hρ h hA hgap hU hb hf hg h₀ h₁ hmf hmg hc
  have h3 := eventually_isSign_iff hρ h' hA' hgap' hU hb' hf' hg' h₀' h₁' hmf' hmg' hc
  rw [← switched_top_zero] at hb
  obtain ⟨δ, ⟨h2, h3⟩, h4, ⟨⟨p, β⟩, hp⟩, ⟨⟨p', β'⟩, hp'⟩, hδ⟩ := ((h2.and h3).and (hU
    ((h.eventually_exists_isSigned ⊤ 0 hb).and ((h.eventually_exists_limits hA (hc ⊥) ⊥).and
      ((h.eventually_exists_limits hA (hc ⊤) ⊤).and self_mem_nhdsWithin))))).exists
  obtain ⟨m, hm⟩ := h4 hδ ((ρ (.inl p') (.inl p)).carried D.pairJets D.pairLp)
  have h5 (a : EReal) := sliceTerms_congr (h.apply_top_eq h' h0 a) δ
  have h6 := cylinderOperator_congr (B := B) (B' := B') (a := ⊤) (b := 0) (a' := ⊤) (b' := 0)
    (fun t => by rw [EReal.coe_add_top]; exact h.apply_top_eq h' h0 _) δ
  have hp := congrArg Prod.fst hp
  have hp' := congrArg Prod.fst hp'
  rw [h2 hδ p p' hp hp' m hm, h3 hδ p p' (hp.trans (by rw [h5])) (hp'.trans (by rw [h5])) m
    (h6 ▸ hm), neg_one_pow_congr (Nat.even_mul.trans ((or_congr_right heven).trans
      Nat.even_mul.symm))]

/-- **Borders of critical points** for another multiple of the complex structure, which orient them
in the same way. -/
private theorem exists_isPartner_multiple (hT : SolvableOperator (freeOperator hn))
    (hρ : D.IsLimitLine ρ) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) (κ κ' : ℝ)
    (hc : IsConfiguration D.frame c)
    (hf : f.IsFraming (operatorAt (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∃ g, IsPartner hT ρ U (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
      (multipleHessian D.isLocalFrameOn D.field D.perturbation κ') c f g := by
  obtain ⟨hA, K, N, k, B, h⟩ := exists_areTerms_point hT hc κ
  obtain ⟨hA', K', N', k', B', h'⟩ := exists_areTerms_point hT hc κ'
  exact h.exists_isPartner hρ hA h' hA' (by simp only [multipleHessian_zero]) (spinor_ne_zero hc)
    hU hf

/-- Trajectories have the same signs for another multiple of the complex structure. -/
private theorem isSign_multiple_iff (hT : SolvableOperator (freeOperator hn))
    (hρ : D.IsLimitLine ρ) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) (κ κ' : ℝ)
    {x y : CriticalClass D.isLocalFrameOn D.field D.perturbation} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation x y γ) {c' : BlownUp D.Slice}
    (h₀ : TendsToPoint D.frame atBot γ c) (h₁ : TendsToPoint D.frame atTop γ c')
    (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
    (hc' : MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation c')
    {b f' g' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (operatorAlong (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) γ
      fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (operatorAt (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (operatorAt (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c')
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf' : IsPartner hT ρ U (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
      (multipleHessian D.isLocalFrameOn D.field D.perturbation κ') c f f')
    (hg' : IsPartner hT ρ U (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
      (multipleHessian D.isLocalFrameOn D.field D.perturbation κ') c' g g') (s : ℤ) :
    IsSign (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) D.isLocalFrameOn D.field γ b
        f g s ↔
      IsSign (multipleHessian D.isLocalFrameOn D.field D.perturbation κ') D.isLocalFrameOn D.field γ
        b f' g' s := by
  obtain ⟨hA, K, N, k, B, h, hgap⟩ := exists_areTerms_trajectory hT hγ hc hc' h₀ h₁ κ
  obtain ⟨hA', K', N', k', B', h', hgap'⟩ := exists_areTerms_trajectory hT hγ hc hc' h₀ h₁ κ'
  have h1 (a : EReal) : BlownUp.spinor (EReal.rec c γ c' a) ≠ 0 := by
    induction a with
    | bot => exact spinor_ne_zero hc.1
    | coe t => exact spinor_ne_zero (hγ.2.1 t)
    | top => exact spinor_ne_zero hc'.1.1
  exact isSign_iff_of_isPartner hρ h hA hgap h' hA' hgap' (by simp only [multipleHessian_zero]) hU
    hb hf hg hf' hg' h1 s

/-- The orientations of the critical points are carried over. -/
private theorem exists_isGluingSign_iff_slice (D : SliceDatum) (κ : ℝ) :
    ∃ Φ : BlownUp D.Slice → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) →
        Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      ∀ {x y : CriticalClass D.isLocalFrameOn D.field D.perturbation} {γ : ℝ → BlownUp D.Slice}
        {c c' : BlownUp D.Slice} {b f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
        IsTrajectory D.isLocalFrameOn D.field D.perturbation x y γ →
        TendsToPoint D.frame atBot γ c → TendsToPoint D.frame atTop γ c' →
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation c →
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation c' →
        b.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) →
        f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c)
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) →
        g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c')
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) →
        (Φ c f).IsFraming
            (operatorAt (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c)
            (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) ∧
          (Φ c' g).IsFraming
            (operatorAt (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c')
            (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) ∧
          ∀ σ, IsGluingSign D.isLocalFrameOn D.field D.perturbation γ b f g σ ↔
            IsSign (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) D.isLocalFrameOn
              D.field γ b (Φ c f) (Φ c' g) σ := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
  have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  have h0 : multipleHessian D.isLocalFrameOn D.field D.perturbation 1 = _ := multipleHessian_one
  have key (c : BlownUp D.Slice) (f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) :
      ∃ g, IsConfiguration D.frame c →
        f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c) (weightedPaths D.Slice)
          (weightedPaths D.Slice) (evalForms D.Slice) →
        IsPartner hT ρ (Ultrafilter.of (𝓝[>] (0 : ℝ)))
          (multipleHessian D.isLocalFrameOn D.field D.perturbation 1)
          (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) c f g := by
    by_cases h : IsConfiguration D.frame c ∧
        f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c) (weightedPaths D.Slice)
          (weightedPaths D.Slice) (evalForms D.Slice)
    · exact (exists_isPartner_multiple hT hρ hU 1 κ h.1 (by rw [h0]; exact h.2)).imp
        fun g hg _ _ => hg
    · exact ⟨f, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose Φ hΦ using key
  refine ⟨Φ, fun {x y γ c c' b f g} hγ h₀ h₁ hc hc' hb hf hg => ?_⟩
  have hf' := hΦ c f hc.1.1 hf
  have hg' := hΦ c' g hc'.1.1 hg
  refine ⟨hf'.1, hg'.1, fun σ => (isSign_deformedHessian _ _).symm.trans ?_⟩
  rw [← h0]
  exact isSign_multiple_iff hT hρ hU 1 κ hγ h₀ h₁ hc.1 hc' (by rw [h0]; exact hb)
    (by rw [h0]; exact hf) (by rw [h0]; exact hg) hf' hg' σ

section Official

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **The multiple of the complex structure does not matter.**  Let the operators that orient the
critical points be, early on, complex linear parts plus `κ J` instead of `J`.  Then the orientations
of the non-degenerate critical points can be carried over so that gluing along every trajectory
between them has the same sign.  For `κ = 0` the structure `J` is left out. -/
theorem exists_isGluingSign_iff
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (κ : ℝ) :
    ∃ Φ : BlownUp Y → Border (ExtendedPath Y) (ExtendedPath Y) →
        Border (ExtendedPath Y) (ExtendedPath Y),
      ∀ {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y} {c c' : BlownUp Y}
        {b f g : Border (ExtendedPath Y) (ExtendedPath Y)},
        IsTrajectory he u q x y γ → TendsToPoint e atBot γ c → TendsToPoint e atTop γ c' →
        IsNondegenerate he u q c → IsNondegenerate he u q c' →
        b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
          (evalForms Y) →
        f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) →
        g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) →
        (Φ c f).IsFraming (operatorAt (multipleHessian he u q κ) c) (weightedPaths Y)
            (weightedPaths Y) (evalForms Y) ∧
          (Φ c' g).IsFraming (operatorAt (multipleHessian he u q κ) c') (weightedPaths Y)
            (weightedPaths Y) (evalForms Y) ∧
          ∀ σ, IsGluingSign he u q γ b f g σ ↔
            IsSign (multipleHessian he u q κ) he u γ b (Φ c f) (Φ c' g) σ := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact exists_isGluingSign_iff_slice
    ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩ κ

end Official

end ComplementaryLemmas.MonopoleReference
