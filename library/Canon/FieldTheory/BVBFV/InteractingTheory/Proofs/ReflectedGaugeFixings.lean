/-
Gauge fixings of the pieces of a gluing made from one of the whole by image charges.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ImageCharges
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReflectedForms
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SymmetricPropagator

/-!
# Gauge fixings of the pieces made from one of the whole

For every gluing there are a gauge fixing of the whole and a reflection at the seam that give gauge
fixings of the pieces: near the seam their propagators are, up to smooth forms, that of the whole
less its image under the reflection of one point.  All such gauge fixings have image charges, so
their states glue.

## Main results

* `StatementNotions.BVBFV.exists_reflected_gaugeFixings`
* `StatementNotions.BVBFV.exists_hasImageCharges_of_nonempty`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Singularity

variable {m : ℕ} {A B C : PolarisedManifold (m + 1)} {G : BoundaryGluing A B C}
  {g₁ : GaugeFixing A} {g₂ : GaugeFixing B}

/-- **Image charges of a form with the singularity of the angular form.**  Near the seam and up to
smooth forms let `θ` be the mean of the angular form of a geometry of the seam, and the propagators
of the pieces the form `θ` less its image under the reflection of one point.  Then the gauge fixings
have image charges. -/
theorem hasImageCharges_of_singularity {N : ℕ} {A' : AngularForm.Data (𝓡∂ (m + 2)) C.M N}
    {es : C.M → EuclideanSpace ℝ (Fin N)} {t : C.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
    {r : C.M → C.M} {W : Set C.M} {p : C.M → G.S} (hS : IsSeamGeometry G A' es t ν r W p)
    {θ μ : C.PairForm (m + 1)} {O : Set (C.M × C.M)} (hO : IsOpen O)
    (hGO : ∀ s, (G.seam s, G.seam s) ∈ O)
    (hμ : IsSmoothFormOn ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) O μ)
    (hθ : ∀ q ∈ O, θ q = meanPullback A' A'.e A'.e q + μ q)
    (h₁ : ∀ s, ∃ γ : A.PairForm (m + 1), IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) γ ∧
      ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), q.1 ≠ q.2 → g₁.propagator q =
        pullback ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2)))
            (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) θ q -
          pullback ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2)))
            (Prod.map (G.fold ∘ Sum.inl) (r ∘ G.fold ∘ Sum.inl)) θ q + γ q)
    (h₂ : ∀ s, ∃ γ : B.PairForm (m + 1), IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) γ ∧
      ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), q.1 ≠ q.2 → g₂.propagator q =
        pullback ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2)))
            (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) θ q -
          pullback ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2)))
            (Prod.map (r ∘ G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) θ q + γ q) :
    (⟨N, A', es, t, ν, r, W, p, hS⟩ : SeamGeometry G).HasImageCharges g₁ g₂ := by
  set II := (𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))
  have hW := hS.frame.isOpen
  have key : ∀ {Q : PolarisedManifold (m + 1)} {j : G.S → Q.M} (hj : Continuous j)
      {f : Q.M → C.M} (hf : ContMDiff (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ f)
      (hfj : ∀ s, f (j s) = G.seam s) {a b : C.M → C.M}
      (ha : ContMDiffOn (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ a W)
      (hb : ContMDiffOn (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ b W)
      (hab : ∀ s, a (G.seam s) = G.seam s ∧ b (G.seam s) = G.seam s) {g : GaugeFixing Q}
      (_ : ∀ s, ∃ γ : Q.PairForm (m + 1), IsSmoothForm II γ ∧ ∀ᶠ q in 𝓝 (j s, j s), q.1 ≠ q.2 →
        g.propagator q = pullback II II (Prod.map f f) θ q -
          pullback II II (Prod.map (a ∘ f) (b ∘ f)) θ q + γ q),
      ∃ η : Q.PairForm (m + 1), (∀ q : Q.M × Q.M, q.1 ≠ q.2 → η q = g.propagator q) ∧
        ∃ γ : Q.PairForm (m + 1), IsSmoothForm II γ ∧ ∀ s, ∀ᶠ q in 𝓝 (j s, j s), η q =
          pullback II II (Prod.map f f) (meanPullback A' A'.e A'.e -
            pullback II II (Prod.map a b) (meanPullback A' A'.e A'.e)) q - γ q := by
    intro Q j hj f hf hfj a b ha hb hab g hg
    refine exists_changeDiagonal_germ hj fun s => ?_
    obtain ⟨γ, hγ, he⟩ := hg s
    obtain ⟨U, hU, hUo, hsU⟩ := _root_.mem_nhds_iff.1 he
    have hff : ContMDiff II II ∞ (Prod.map f f) := hf.prodMap hf
    set V : Set (Q.M × Q.M) := Prod.map f f ⁻¹' (W ×ˢ W)
    have hV : IsOpen V := (hW.prod hW).preimage hff.continuous
    have hab' : ∀ q ∈ V, ContMDiffAt II II ∞ (Prod.map a b) (Prod.map f f q) := fun q hq =>
      (ha.contMDiffAt (hW.mem_nhds hq.1)).prodMap (hb.contMDiffAt (hW.mem_nhds hq.2))
    have hd : ∀ q ∈ V, ContMDiffAt II II ∞ (Prod.map a b ∘ Prod.map f f) q := fun q hq =>
      (hab' q hq).comp q (hff q)
    have hsW := hS.range_subset (mem_range_self s)
    set X : Set (Q.M × Q.M) := U ∩ Prod.map f f ⁻¹' O ∩
      (V ∩ (Prod.map a b ∘ Prod.map f f) ⁻¹' O)
    have hX : IsOpen X := (hUo.inter (hO.preimage hff.continuous)).inter
      (ContinuousOn.isOpen_inter_preimage
        (fun q hq => (hd q hq).continuousAt.continuousWithinAt) hV hO)
    have hO₁ : (f (j s), f (j s)) ∈ O := by rw [hfj s]; exact hGO s
    have hO₂ : (a (f (j s)), b (f (j s))) ∈ O := by
      rw [hfj s, (hab s).1, (hab s).2]; exact hGO s
    have hsX : (j s, j s) ∈ X := ⟨⟨hsU, hO₁⟩, by rw [← hfj s] at hsW; exact ⟨hsW, hsW⟩, hO₂⟩
    refine ⟨X, pullback II II (Prod.map a b ∘ Prod.map f f) μ -
      (γ + pullback II II (Prod.map f f) μ), hX, hsX, ?_, fun q hq hne => ?_⟩
    · exact (hμ.pullback hX (fun q hq => hd q hq.2.1) fun q hq => hq.2.2).sub
        ((hγ.isSmoothFormOn _).add (hμ.pullback hX (fun q _ => hff q) fun q hq => hq.1.2))
    · have h1 : pullback II II (Prod.map f f) θ q =
          pullback II II (Prod.map f f) (meanPullback A' A'.e A'.e + μ) q :=
        BoundaryKernel.pullback_congr_apply (hθ _ hq.1.2)
      have h2 : pullback II II (Prod.map (a ∘ f) (b ∘ f)) θ q =
          pullback II II (Prod.map a b ∘ Prod.map f f) (meanPullback A' A'.e A'.e + μ) q :=
        BoundaryKernel.pullback_congr_apply (f := Prod.map a b ∘ Prod.map f f) (hθ _ hq.2.2)
      have h3 : pullback II II (Prod.map a b ∘ Prod.map f f) (meanPullback A' A'.e A'.e) q =
          pullback II II (Prod.map f f) (pullback II II (Prod.map a b)
            (meanPullback A' A'.e A'.e)) q :=
        pullback_comp_apply ((hab' q hq.2.1).mdifferentiableAt (by simp))
          (hff.mdifferentiableAt (by simp)) _
      rw [hU hq.1.1 hne, h1, h2, pullback_add, pullback_add, pullback_sub]
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [h3]
      abel
  have hid : ContMDiffOn (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ (id : C.M → C.M) W := contMDiff_id.contMDiffOn
  have hr := fun s => (hS.seam_mem s).2.2
  obtain ⟨η₁, e₁, hη₁⟩ := key (contMDiff_seamPointFst G).continuous G.contMDiff_fold_inl
    (fold_seamPointFst G) hid hS.contMDiffOn_reflection (fun s => ⟨rfl, hr s⟩) h₁
  obtain ⟨η₂, e₂, hη₂⟩ := key (contMDiff_seamPointSnd G).continuous G.contMDiff_fold_inr
    (fold_seamPointSnd G) hS.contMDiffOn_reflection hid (fun s => ⟨hr s, rfl⟩) h₂
  exact ⟨η₁, e₁, η₂, e₂, hη₁, hη₂⟩

end Singularity

section GaugeFixings

variable {n N : ℕ} {P : PolarisedManifold n}

/-- **A gauge fixing with a given angular form as singularity inside**: at the interior points of
the diagonal its propagator is the mean of the angular form up to a smooth form. -/
theorem exists_gaugeFixing_meanPullback (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)
    (hA : A.orientation = P.orientation) :
    ∃ k : GaugeFixing P, IsSymmetricUpToSmooth k.propagator ∧
      ∃ (W : Set (P.M × P.M)) (γ : P.PairForm n), IsOpen W ∧
        (∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ W) ∧
        IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W γ ∧
        ∀ q ∈ W, k.propagator q = meanPullback A A.e A.e q + γ q := by
  obtain ⟨er, hers, her, hed⟩ := FieldTheoryResults.BVBFV.exists_reflectedMap A.contMDiff_e
  obtain ⟨h₁, h₂⟩ := isReflectedPair_of_reflection A fun z hz => ⟨her z hz, hed z hz⟩
  obtain ⟨c, U, hU, hbU, hc, hcb, hfix⟩ := exists_boundaryRetraction P
  choose repA hA' hA0 _ using fun p =>
    exists_collarRepresentatives hU hbU hc hcb hfix P.isClopen_aPart p
  choose repB hB' hB0 _ using fun p =>
    exists_collarRepresentatives hU hbU hc hcb hfix P.isClopen_aPart.compl p
  obtain ⟨η, γ, D, W, _, _, hη, h0, hlim, hD, hDd, hdη, hD0, ⟨hW, hWd, hWs, hγ, heW⟩, -⟩ :=
    exists_meanImageParametrix A hA hers h₁ h₂
  obtain ⟨μ, hμ, hμv, hprop⟩ :=
    exists_isPropagator_sub hA' hB' hA0 hB0 hη h0 hlim hD hDd hdη hD0
  have he : ∀ q ∈ W, (η - μ) q = meanPullback A A.e A.e q + (γ - μ) q := fun q hq => by
    rw [Pi.sub_apply, heW q hq, Pi.sub_apply, add_sub_assoc]
  exact ⟨⟨repA, hA', repB, hB', η - μ, hprop⟩,
    isSymmetricUpToSmooth_of_eq_meanPullback_add A hW hWd (fun q hq => hWs (mem_image_of_mem _ hq))
      (hγ.sub (hμ.isSmoothFormOn W)) he,
    W, γ - μ, hW, hWd, hγ.sub (hμ.isSmoothFormOn W), he⟩

end GaugeFixings

variable {m : ℕ} {A B C : PolarisedManifold (m + 1)}

/-- **Gauge fixings of two pieces made from one of the whole.**  For every gluing there are a gauge
fixing of the whole and a reflection at the seam such that the gauge fixings of the pieces whose
propagators near the seam are, up to smooth forms, that of the whole less its image under the
reflection of one point exist and have image charges. -/
theorem exists_reflected_gaugeFixings (G : BoundaryGluing A B C) :
    ∃ k : GaugeFixing C, IsSymmetricUpToSmooth k.propagator ∧ ∃ r : C.M → C.M,
      (∀ᶠ x in 𝓝ˢ (range G.seam), ContMDiffAt (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ r x ∧ r (r x) = x ∧
        (r x = x ↔ x ∈ range G.seam)) ∧
      (∃ g₁ : GaugeFixing A, IsSymmetricUpToSmooth g₁.propagator ∧
        ∃ U ∈ 𝓝ˢ (range (seamPointFst G)), ∃ δ : A.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) δ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → g₁.propagator x =
            (pullPair (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) k.propagator -
              pullPair (G.fold ∘ Sum.inl) (r ∘ G.fold ∘ Sum.inl) k.propagator) x + δ x) ∧
      (∃ g₂ : GaugeFixing B, IsSymmetricUpToSmooth g₂.propagator ∧
        ∃ U ∈ 𝓝ˢ (range (seamPointSnd G)), ∃ δ : B.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) δ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → g₂.propagator x =
            (pullPair (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) k.propagator -
              pullPair (r ∘ G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) k.propagator) x + δ x) ∧
      (Nonempty G.S → ∃ K : SeamGeometry G, ∀ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B),
        (∃ U ∈ 𝓝ˢ (range (seamPointFst G)), ∃ δ : A.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) δ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → g₁.propagator x =
            (pullPair (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) k.propagator -
              pullPair (G.fold ∘ Sum.inl) (r ∘ G.fold ∘ Sum.inl) k.propagator) x + δ x) →
        (∃ U ∈ 𝓝ˢ (range (seamPointSnd G)), ∃ δ : B.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 2)).prod (𝓡∂ (m + 2))) δ ∧
          ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → g₂.propagator x =
            (pullPair (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) k.propagator -
              pullPair (r ∘ G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr) k.propagator) x + δ x) →
        K.HasImageCharges g₁ g₂) := by
  rcases isEmpty_or_nonempty G.S with hne | hne
  · obtain ⟨k, hk⟩ := exists_gaugeFixing_isSymmetricUpToSmooth C
    obtain ⟨g₁, h₁⟩ := exists_gaugeFixing_isSymmetricUpToSmooth A
    obtain ⟨g₂, h₂⟩ := exists_gaugeFixing_isSymmetricUpToSmooth B
    have hs : range G.seam = ∅ := range_eq_empty _
    have h₁s : range (seamPointFst G) = ∅ := range_eq_empty _
    have h₂s : range (seamPointSnd G) = ∅ := range_eq_empty _
    refine ⟨k, hk, id, by simp [hs], ⟨g₁, h₁, ∅, by simp [h₁s], 0, isSmoothForm_zero,
      fun x hx => hx.1.elim⟩, ⟨g₂, h₂, ∅, by simp [h₂s], 0, isSmoothForm_zero,
      fun x hx => hx.1.elim⟩, fun h => (not_isEmpty_iff.2 h hne).elim⟩
  · obtain ⟨N, A', es, t, ν, r, W, p, hS⟩ := exists_isSeamGeometry G
    obtain ⟨f₁, -⟩ := exists_gaugeFixing_isSymmetricUpToSmooth A
    obtain ⟨f₂, -⟩ := exists_gaugeFixing_isSymmetricUpToSmooth B
    obtain ⟨g₁, g₂, hg, -, -⟩ := hS.exists_hasSeamGerms_matching f₁ f₂
    obtain ⟨k, hk, O, μ, hO, hOi, hμ, hkO⟩ := exists_gaugeFixing_meanPullback A' hS.orientation
    have hint : ∀ s, (𝓡∂ (m + 2)).IsInteriorPoint (G.seam s) := fun s =>
      G.isCutAlong.2.1.2.2.2 (mem_range_self s)
    have hsO := fun s => hOi _ (hint s)
    have hW := hS.frame.isOpen
    have hsW := hS.range_subset
    have hid : ContMDiffOn (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ (id : C.M → C.M) W :=
      contMDiff_id.contMDiffOn
    have hsm := fun s => And.intro (hS.seam_mem s).1 (hS.seam_mem s).2.2
    have hseam := G.isCutAlong.2.1.2.1.injective
    have he₁ : ∀ s, (G.fold ∘ Sum.inl) (seamPointFst G s) = G.seam s := fold_seamPointFst G
    have he₂ : ∀ s, (G.fold ∘ Sum.inr) (seamPointSnd G s) = G.seam s := fold_seamPointSnd G
    have hf₁ : (G.fold ∘ Sum.inl) ∘ seamPointFst G = G.seam := funext he₁
    have hf₂ : (G.fold ∘ Sum.inr) ∘ seamPointSnd G = G.seam := funext he₂
    obtain ⟨γ₁, hγ₁, e₁⟩ := hg.germ_fst
    obtain ⟨γ₂, hγ₂, e₂⟩ := hg.germ_snd
    refine ⟨k, hk, r, ?_, ⟨g₁, hg.symmetric_fst, ?_⟩, ⟨g₂, hg.symmetric_snd, ?_⟩,
      fun _ => ⟨⟨N, A', es, t, ν, r, W, p, hS⟩, fun g₁ g₂ h₁ h₂ => ?_⟩⟩
    · filter_upwards [hW.mem_nhdsSet.2 hsW] with x hx
      obtain ⟨-, h2, -, h3⟩ := hS.reflection x hx
      have h0 := hS.height_eq_zero x hx
      refine ⟨hS.contMDiffOn_reflection.contMDiffAt (hW.mem_nhds hx), h2, fun h => h0.1.1 ?_,
        fun h => h0.2 (h0.1.2 h)⟩
      rw [h] at h3
      linarith
    · refine exists_smooth_sub_reflected_nhdsSet (a := id) (b := r)
        (contMDiff_seamPointFst G).continuous ?_ G.contMDiff_fold_inl hW hid
        hS.contMDiffOn_reflection ?_ hO hμ hkO ?_ hγ₁ e₁
      · rw [hf₁]
        exact hseam
      · exact fun s => by rw [he₁ s]; exact ⟨hsm s |>.1, rfl, hsm s |>.2⟩
      · exact fun s => by rw [he₁ s]; exact hsO s
    · refine exists_smooth_sub_reflected_nhdsSet (a := r) (b := id)
        (contMDiff_seamPointSnd G).continuous ?_ G.contMDiff_fold_inr hW
        hS.contMDiffOn_reflection hid ?_ hO hμ hkO ?_ hγ₂ e₂
      · rw [hf₂]
        exact hseam
      · exact fun s => by rw [he₂ s]; exact ⟨hsm s |>.1, hsm s |>.2, rfl⟩
      · exact fun s => by rw [he₂ s]; exact hsO s
    · exact hasImageCharges_of_singularity hS hO hsO hμ hkO
        (fun s => eventually_eq_sub_reflected (a := id) (b := r) G.contMDiff_fold_inl hW hid
          hS.contMDiffOn_reflection h₁ (by rw [he₁ s]; exact (hsm s).1))
        fun s => eventually_eq_sub_reflected (a := r) (b := id) G.contMDiff_fold_inr hW
          hS.contMDiffOn_reflection hid h₂ (by rw [he₂ s]; exact (hsm s).1)

/-- **Gauge fixings with image charges at a seam with points exist**, with the values of given ones
on the boundary and symmetric up to smooth forms if these are. -/
theorem exists_hasImageCharges_of_nonempty (G : BoundaryGluing A B C) (f₁ : GaugeFixing A)
    (f₂ : GaugeFixing B) :
    ∃ (k₁ : GaugeFixing A) (k₂ : GaugeFixing B), (Nonempty G.S → HasImageCharges G k₁ k₂) ∧
      (IsSymmetricUpToSmooth f₁.propagator → IsSymmetricUpToSmooth k₁.propagator) ∧
      (IsSymmetricUpToSmooth f₂.propagator → IsSymmetricUpToSmooth k₂.propagator) ∧
      HasBoundaryValuesOf k₁ f₁ ∧ HasBoundaryValuesOf k₂ f₂ := by
  rcases isEmpty_or_nonempty G.S with hS | hS
  · exact ⟨f₁, f₂, fun h => (not_isEmpty_iff.2 h hS).elim, id, id,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  · obtain ⟨k₁, k₂, h, ⟨s₁, s₂⟩, hb₁, hb₂⟩ := exists_hasImageCharges (G := G) f₁ f₂
    exact ⟨k₁, k₂, fun _ => h, fun _ => s₁, fun _ => s₂, hb₁, hb₂⟩

end StatementNotions.BVBFV
