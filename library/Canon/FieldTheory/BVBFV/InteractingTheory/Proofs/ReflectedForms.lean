/-
Forms on pairs of points less their images under a reflection.
-/
import Canon.Lemmas.Manifold.CutAlongGluing
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue

/-!
# Forms on pairs of points less their reflections

Near the seam of a gluing the propagator of a piece is that of the whole less its image under the
reflection of one point, up to a smooth form.  Whether two forms differ by a smooth form near a
compact set is decided near each pair of its points, and of the propagator of the whole only the
singularity matters.

## Main definitions

* `StatementNotions.BVBFV.pullPair`: the pullback by a map on each of the two points.

## Main results

* `StatementNotions.BVBFV.exists_smooth_sub_nhdsSet`: one smooth form near a compact set.
* `StatementNotions.BVBFV.exists_smooth_sub_reflected_nhdsSet`: the singularity alone matters.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Near

variable {n : ℕ} {P : PolarisedManifold n} {η κ : P.PairForm n}

/-- **One smooth form near a compact set**: two forms on the pairs of points that near every pair
of points of a compact set differ by a smooth form, at pairs of different points, differ by one
smooth form at all pairs near the set. -/
theorem exists_smooth_sub_nhdsSet {S : Type*} [TopologicalSpace S] [CompactSpace S] {j : S → P.M}
    (hj : Continuous j)
    (h : ∀ s s', ∃ (O : Set (P.M × P.M)) (γ : P.PairForm n), IsOpen O ∧ (j s, j s') ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O γ ∧
      ∀ q ∈ O, q.1 ≠ q.2 → η q = κ q + γ q) :
    ∃ U ∈ 𝓝ˢ (range j), ∃ γ : P.PairForm n,
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → η x = κ x + γ x := by
  classical
  choose O γ hO hs hγ he using fun a : S × S => h a.1 a.2
  have hagree : ∀ a b q, q ∈ O a → q ∈ O b → γ a q = γ b q := fun a b q hq hq' =>
    FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hO a).inter (hO b)) ((hγ a).mono inter_subset_left)
      ((hγ b).mono inter_subset_right) (fun z hz hne => add_left_cancel
        ((he a z hz.1 hne).symm.trans (he b z hz.2 hne))) ⟨hq, hq'⟩
  set D : P.PairForm n := fun q => if h : ∃ a, q ∈ O a then γ h.choose q else 0
  have hD : ∀ a, ∀ q ∈ O a, D q = γ a q := fun a q hq => by
    have h : ∃ a, q ∈ O a := ⟨a, hq⟩
    simp only [D, dif_pos h]
    exact hagree _ _ _ h.choose_spec hq
  have hDs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (⋃ a, O a) D := fun q hq => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hq
    exact (hγ a).congr (hO a) (hD a) q ha
  have hU : IsOpen (⋃ a, O a) := isOpen_iUnion hO
  have hK : IsCompact (range j) := isCompact_range hj
  have hKO : range j ×ˢ range j ⊆ ⋃ a, O a := by
    rintro ⟨_, _⟩ ⟨⟨s, rfl⟩, s', rfl⟩
    exact mem_iUnion.2 ⟨(s, s'), hs (s, s')⟩
  obtain ⟨f, hf, hfO, hf1⟩ := FieldTheoryResults.BV.exists_cutoff (hK.prod hK) hU hKO
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK
    (hU.inter (isOpen_interior (s := {y | f y = 1})))
    fun z hz => ⟨hKO hz, mem_interior_iff_mem_nhds.2 (hf1 z hz)⟩
  refine ⟨u ∩ v, (hu.inter hv).mem_nhdsSet.2 (subset_inter hKu hKv), fun q => f q • D q,
    (Manifold.IsSmoothFormOn.fun_smul (W := univ) (hDs.mono inter_subset_right) hf
      hfO).isSmoothForm, fun x hx hne => ?_⟩
  obtain ⟨hxO, hx1⟩ := huv ⟨hx.1.1, hx.2.2⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 hxO
  have h1 : f x = 1 := interior_subset (s := {y | f y = 1}) hx1
  rw [he a x ha hne]
  exact congrArg _ ((hD a x ha).symm.trans ((congrArg (· • D x) h1).trans (one_smul ℝ _)).symm)

end Near

section Pair

variable {n : ℕ} {Q C : PolarisedManifold n}

/-- **The pullback of a form on the pairs of points** by a map on each of the two points. -/
def pullPair (p q : Q.M → C.M) (κ : C.PairForm n) : Q.PairForm n := fun x =>
  (κ (p x.1, q x.2)).compContinuousLinearMap
    ((mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) p x.1).prodMap
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) q x.2))

/-- It is the pullback by the product of the two maps. -/
theorem pullPair_apply {p q : Q.M → C.M} {x : Q.M × Q.M}
    (hp : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) p x.1)
    (hq : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) q x.2) (κ : C.PairForm n) :
    pullPair p q κ x = pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map p q) κ x :=
  congrArg (κ (p x.1, q x.2)).compContinuousLinearMap (mfderiv_prodMap hp hq).symm

/-- **A form less its reflection depends on its singularity alone**, up to smooth forms: let `θ` be
`θ₀` and a smooth form near a pair of equal points fixed by `a` and `b`. -/
theorem exists_smooth_sub_reflected {f : Q.M → C.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    {a b : C.M → C.M} {W : Set C.M} (hW : IsOpen W)
    (ha : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a W)
    (hb : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ b W) {θ θ₀ μ : C.PairForm n}
    {O : Set (C.M × C.M)} (hO : IsOpen O)
    (hμ : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O μ) (hθ : ∀ q ∈ O, θ q = θ₀ q + μ q)
    {y : Q.M} (hyW : f y ∈ W) (hyO : (f y, f y) ∈ O) (hya : a (f y) = f y) (hyb : b (f y) = f y) :
    ∃ (X : Set (Q.M × Q.M)) (δ : Q.PairForm n), IsOpen X ∧ (y, y) ∈ X ∧
      (∀ q ∈ X, f q.1 ∈ W ∧ f q.2 ∈ W) ∧
      IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) X δ ∧
      ∀ q ∈ X, pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f f) θ q -
          pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map (a ∘ f) (b ∘ f)) θ q =
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f f) (θ₀ - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
              ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map a b) θ₀) q + δ q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hff : ContMDiff II II ∞ (Prod.map f f) := hf.prodMap hf
  set V : Set (Q.M × Q.M) := Prod.map f f ⁻¹' (W ×ˢ W)
  have hV : IsOpen V := (hW.prod hW).preimage hff.continuous
  have hab : ∀ q ∈ V, ContMDiffAt II II ∞ (Prod.map a b) (Prod.map f f q) := fun q hq =>
    (ha.contMDiffAt (hW.mem_nhds hq.1)).prodMap (hb.contMDiffAt (hW.mem_nhds hq.2))
  have hd : ∀ q ∈ V, ContMDiffAt II II ∞ (Prod.map a b ∘ Prod.map f f) q := fun q hq =>
    (hab q hq).comp q (hff q)
  refine ⟨Prod.map f f ⁻¹' O ∩ (V ∩ (Prod.map a b ∘ Prod.map f f) ⁻¹' O),
    pullback II II (Prod.map f f) μ - pullback II II (Prod.map a b ∘ Prod.map f f) μ, ?_,
    ⟨hyO, ⟨hyW, hyW⟩, ?_⟩, fun q hq => hq.2.1, ?_, fun q hq => ?_⟩
  · exact (hO.preimage hff.continuous).inter (ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt) hV hO)
  · show (a (f y), b (f y)) ∈ O
    rwa [hya, hyb]
  · have hX := (hO.preimage hff.continuous).inter (ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt) hV hO)
    exact (hμ.pullback hX (fun q _ => hff q) fun q hq => hq.1).sub
      (hμ.pullback hX (fun q hq => hd q hq.2.1) fun q hq => hq.2.2)
  · have h1 : pullback II II (Prod.map f f) θ q = pullback II II (Prod.map f f) (θ₀ + μ) q :=
      BoundaryKernel.pullback_congr_apply (hθ _ hq.1)
    have h2 : pullback II II (Prod.map (a ∘ f) (b ∘ f)) θ q =
        pullback II II (Prod.map a b ∘ Prod.map f f) (θ₀ + μ) q :=
      BoundaryKernel.pullback_congr_apply (f := Prod.map a b ∘ Prod.map f f) (hθ _ hq.2.2)
    have h3 : pullback II II (Prod.map a b ∘ Prod.map f f) θ₀ q =
        pullback II II (Prod.map f f) (pullback II II (Prod.map a b) θ₀) q :=
      pullback_comp_apply ((hab q hq.2.1).mdifferentiableAt (by simp))
        (hff.mdifferentiableAt (by simp)) _
    rw [h1, h2, pullback_add, pullback_add, pullback_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [h3]
    abel

end Pair

section Seam

variable {n : ℕ} {Q C : PolarisedManifold n}

/-- **A gauge fixing with image charges of the propagator of another manifold.**  The propagator of
`g` is near the points of a compact set the form `θ₀` less its reflection, as a germ and up to a
smooth form, and that of `k` has the singularity of `θ₀`; then so is it with `k` for `θ₀`. -/
theorem exists_smooth_sub_reflected_nhdsSet {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {j : S → Q.M} (hj : Continuous j) {f : Q.M → C.M} (hfj : Injective (f ∘ j))
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {a b : C.M → C.M} {W : Set C.M} (hW : IsOpen W)
    (ha : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a W)
    (hb : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ b W)
    (hs : ∀ s, f (j s) ∈ W ∧ a (f (j s)) = f (j s) ∧ b (f (j s)) = f (j s))
    {k : GaugeFixing C} {θ₀ μ : C.PairForm n} {O : Set (C.M × C.M)} (hO : IsOpen O)
    (hμ : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O μ)
    (hk : ∀ q ∈ O, k.propagator q = θ₀ q + μ q) (hsO : ∀ s, (f (j s), f (j s)) ∈ O)
    {g : GaugeFixing Q} {γ : Q.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hg : ∀ s, ∀ᶠ q in 𝓝 (j s, j s), g.propagator q =
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (θ₀ - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map a b) θ₀) q - γ q) :
    ∃ U ∈ 𝓝ˢ (range j), ∃ δ : Q.PairForm n,
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → g.propagator x =
        (pullPair f f k.propagator - pullPair (a ∘ f) (b ∘ f) k.propagator) x + δ x := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hff : ContMDiff II II ∞ (Prod.map f f) := hf.prodMap hf
  have haf : ∀ q : Q.M × Q.M, f q.1 ∈ W → ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (a ∘ f) q.1 :=
    fun q hq => (ha.contMDiffAt (hW.mem_nhds hq)).comp _ (hf _)
  have hbf : ∀ q : Q.M × Q.M, f q.2 ∈ W → ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (b ∘ f) q.2 :=
    fun q hq => (hb.contMDiffAt (hW.mem_nhds hq)).comp _ (hf _)
  -- the two pullbacks, in both forms
  have hpull : ∀ q : Q.M × Q.M, f q.1 ∈ W → f q.2 ∈ W →
      (pullPair f f k.propagator - pullPair (a ∘ f) (b ∘ f) k.propagator) q =
        pullback II II (Prod.map f f) k.propagator q -
          pullback II II (Prod.map (a ∘ f) (b ∘ f)) k.propagator q := fun q h₁ h₂ => by
    rw [Pi.sub_apply, pullPair_apply (hf.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), pullPair_apply ((haf q h₁).mdifferentiableAt (by simp))
        ((hbf q h₂).mdifferentiableAt (by simp))]
  refine exists_smooth_sub_nhdsSet hj fun s s' => ?_
  rcases eq_or_ne s s' with rfl | hne
  · obtain ⟨X, δ, hX, hsX, hXW, hδ, he⟩ := exists_smooth_sub_reflected hf hW ha hb hO hμ hk
      (hs s).1 (hsO s) (hs s).2.1 (hs s).2.2
    refine ⟨X ∩ interior {q | g.propagator q = _}, (-1 : ℝ) • (δ + γ), hX.inter isOpen_interior,
      ⟨hsX, mem_interior_iff_mem_nhds.2 (hg s)⟩,
      ((hδ.add (hγ.isSmoothFormOn _)).smul _).mono inter_subset_left, fun q hq _ => ?_⟩
    have h1 : g.propagator q = _ := interior_subset (s := {q | g.propagator q = _}) hq.2
    rw [hpull q (hXW q hq.1).1 (hXW q hq.1).2, he q hq.1, h1, neg_one_smul, Pi.neg_apply,
      Pi.add_apply]
    abel
  · set V : Set (Q.M × Q.M) := Prod.map f f ⁻¹' (W ×ˢ W ∩ {z | z.1 ≠ z.2})
    have hD : IsOpen {z : C.M × C.M | z.1 ≠ z.2} := isClosed_diagonal.isOpen_compl
    have hV : IsOpen V := ((hW.prod hW).inter hD).preimage hff.continuous
    have hd : ∀ q ∈ V, ContMDiffAt II II ∞ (Prod.map (a ∘ f) (b ∘ f)) q := fun q hq =>
      (haf q hq.1.1).prodMap (hbf q hq.1.2)
    have hX : IsOpen (V ∩ Prod.map (a ∘ f) (b ∘ f) ⁻¹' {z | z.1 ≠ z.2}) :=
      ContinuousOn.isOpen_inter_preimage
        (fun q hq => (hd q hq).continuousAt.continuousWithinAt) hV hD
    have hne' : f (j s) ≠ f (j s') := fun h => hne (hfj h)
    have hks := (isSmoothOnTwoPointsIn_univ_iff.2 k.isPropagator.1).1.mono
      (subset_inter (subset_univ _) Subset.rfl)
    have hgs := (isSmoothOnTwoPointsIn_univ_iff.2 g.isPropagator.1).1.mono
      (subset_inter (subset_univ _) Subset.rfl)
    refine ⟨V ∩ Prod.map (a ∘ f) (b ∘ f) ⁻¹' {z | z.1 ≠ z.2}, g.propagator -
      (pullback II II (Prod.map f f) k.propagator -
        pullback II II (Prod.map (a ∘ f) (b ∘ f)) k.propagator), hX,
      ⟨⟨⟨(hs s).1, (hs s').1⟩, hne'⟩, ?_⟩, ?_, fun q hq _ => ?_⟩
    · show a (f (j s)) ≠ b (f (j s'))
      rwa [(hs s).2.1, (hs s').2.2]
    · exact (hgs.mono fun q hq h => hq.1.2 (congrArg f h)).sub
        ((hks.pullback hX (fun q _ => hff q) fun q hq => hq.1.2).sub
          (hks.pullback hX (fun q hq => hd q hq.1) fun q hq => hq.2))
    · rw [hpull q hq.1.1.1 hq.1.1.2, Pi.sub_apply, Pi.sub_apply]
      abel

/-- The condition near a compact set, at one of its points and in terms of pullbacks. -/
theorem eventually_eq_sub_reflected {n : ℕ} {Q C : PolarisedManifold n} {S : Type*} {j : S → Q.M}
    {f : Q.M → C.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {a b : C.M → C.M} {W : Set C.M}
    (hW : IsOpen W) (ha : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a W)
    (hb : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ b W) {η : Q.PairForm n} {κ : C.PairForm n}
    (h : ∃ U ∈ 𝓝ˢ (range j), ∃ δ : Q.PairForm n,
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ ∧ ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 →
        η x = (pullPair f f κ - pullPair (a ∘ f) (b ∘ f) κ) x + δ x) {s : S} (hs : f (j s) ∈ W) :
    ∃ δ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ ∧
      ∀ᶠ q in 𝓝 (j s, j s), q.1 ≠ q.2 → η q =
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f f) κ q -
          pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map (a ∘ f) (b ∘ f)) κ q + δ q := by
  obtain ⟨U, hU, δ, hδ, he⟩ := h
  have hU' : U ∈ 𝓝 (j s) := nhds_le_nhdsSet (mem_range_self s) hU
  have hW' : f ⁻¹' W ∈ 𝓝 (j s) := (hW.preimage hf.continuous).mem_nhds hs
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [prod_mem_nhds (inter_mem hU' hW') (inter_mem hU' hW')] with q hq hne
  have haf : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (a ∘ f) q.1 :=
    (ha.contMDiffAt (hW.mem_nhds hq.1.2)).comp _ (hf _)
  have hbf : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (b ∘ f) q.2 :=
    (hb.contMDiffAt (hW.mem_nhds hq.2.2)).comp _ (hf _)
  rw [he q ⟨hq.1.1, hq.2.1⟩ hne, Pi.sub_apply, pullPair_apply (hf.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), pullPair_apply (haf.mdifferentiableAt (by simp))
      (hbf.mdifferentiableAt (by simp))]

end Seam

end StatementNotions.BVBFV
