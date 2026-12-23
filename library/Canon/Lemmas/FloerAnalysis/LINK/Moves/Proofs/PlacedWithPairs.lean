/-
A diagram of a link is placed once the further points are paired along the lower arcs.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedBands
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedOfDiagram

/-!
# Diagrams of links with any number of pairs are placed

A compatibility of a diagram with a link does not say which further point starts the lower arc
at a basepoint.  Some permutation of the further points inside the components does, and with it
the diagram is placed for the link at the interior of the lower handlebody, by the map of its
surface.

## Main results

* `FloerAnalysis.Link.LinkPointed.exists_perm_isPlacedFor`: the pairing and the placed diagram.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {H₁ H₂ : Set M.carrier} {P : LinkPointed k} {comp : Fin k → Fin r}

/-- **A diagram of a link is placed, its further points paired along the lower arcs.** -/
theorem exists_perm_isPlacedFor [ConnectedSpace M.carrier] {ι : P.D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      P.D.genus k H₁ H₂ (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) ι)
    (hL : Manifold3.IsLinkDiagram P.D.genus k H₁ H₂
      (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) (ι ∘ P.z) L)
    (hwz : ∀ i, ι (P.w i) ∈ range (L (comp i)) ∧ ι (P.z i) ∈ range (L (comp i))) :
    ∃ τ : Equiv.Perm (Fin k), (∀ i, comp (τ i) = comp i) ∧
      (P.withZ (P.z ∘ τ)).IsPlacedFor L comp (interior H₁) ι := by
  have hc := hD.complexStructure
  have hs := hc.isHeegaardSplitting
  obtain ⟨hcl, hfr⟩ := closure_interior_fst hs
  have hU : interior H₁ = H₂ᶜ := interior_fst_eq hs
  have hUc : (interior H₁)ᶜ = H₂ := by rw [hU, compl_compl]
  obtain ⟨N, -, hN₁, hN₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hs hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hc.range_eq)
  obtain ⟨hlower, hupper⟩ := exists_discs_of_isLinkDiagram N hN₁ hN₂ hL
  have hwK : ∀ i, ι (P.w i) ∈ range (L.toCircle (comp i)) := fun i => by
    rw [Knot.Link.range_toCircle]; exact (hwz i).1
  have hzK : ∀ i, ι (P.z i) ∈ range (L.toCircle (comp i)) := fun i => by
    rw [Knot.Link.range_toCircle]; exact (hwz i).2
  have hwH : ∀ i, ι (P.w i) ∈ H₁ ∧ ι (P.w i) ∈ H₂ := fun i =>
    (hL.carrier_inter.ge (Or.inl (mem_range_self i))).2
  have hmark : ∀ {i : Fin k} {v : Circle}, L.toCircle (comp i) v ∈ H₁ →
      L.toCircle (comp i) v ∈ H₂ → ∃ l, comp l = comp i ∧
        (L.toCircle (comp i) v = ι (P.w l) ∨ L.toCircle (comp i) v = ι (P.z l)) :=
    fun {i v} h1 h2 => by
    have hcomp : ∀ {l : Fin k} {q : M.carrier}, q ∈ range (L.toCircle (comp l)) →
        q = L.toCircle (comp i) v → comp l = comp i := fun {l q} hl he => by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range_toCircle hne) hl ⟨v, he.symm⟩
    rcases hL.carrier_inter.le
        ⟨range_toCircle_subset_carrier _ (mem_range_self v), h1, h2⟩ with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨l, hcomp (hwK l) hl, Or.inl hl.symm⟩
    · exact ⟨l, hcomp (hzK l) hl, Or.inr hl.symm⟩
  have hcross : ∀ i, ∃ s t ε : ℝ, 0 < ε ∧ L.toCircle (comp i) (Circle.exp s) = ι (P.w i) ∧
      L.toCircle (comp i) (Circle.exp t) = ι (P.z i) ∧ ∀ u ∈ Ioo 0 ε,
        L.toCircle (comp i) (Circle.exp (s - u)) ∉ H₂ ∧
        L.toCircle (comp i) (Circle.exp (s + u)) ∉ H₁ ∧
        L.toCircle (comp i) (Circle.exp (t - u)) ∉ H₁ ∧
        L.toCircle (comp i) (Circle.exp (t + u)) ∉ H₂ := fun i => by
    obtain ⟨c, d, s, t, ε, hε, hws, hzt, hu⟩ := hL.crosses i
    obtain rfl : c = comp i := by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range hne) ⟨s, hws⟩ (hwz i).1
    obtain rfl : d = comp i := by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range hne) ⟨t, hzt⟩ (hwz i).2
    simp only [Knot.Link.toCircle_exp]
    exact ⟨s, t, ε, hε, hws, hzt, hu⟩
  have hnear : ∀ {i : Fin k} {θ : ℝ}, L.toCircle (comp i) (Circle.exp θ) = ι (P.w i) →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), L.toCircle (comp i) (Circle.exp (θ - u)) ∉ H₂ ∧
        L.toCircle (comp i) (Circle.exp (θ + u)) ∉ H₁ := fun {i θ} hθ => by
    obtain ⟨s, _, ε, hε, hs', -, hu⟩ := hcross i
    have he : Circle.exp θ = Circle.exp s := L.injective_toCircle _ (hθ.trans hs'.symm)
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, he, ← Circle.exp_add, ← Circle.exp_add,
      ← sub_eq_add_neg]
    exact ⟨(hu u hu').1, (hu u hu').2.1⟩
  have hinside : ∀ {θ θ' : ℝ}, θ < θ' →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), θ + u ∈ Icc θ θ' ∧ θ' - u ∈ Icc θ θ' := fun {θ θ'} hlt => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with u hu'
    exact ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, by linarith [hu'.2], by linarith [hu'.1]⟩
  have hcirc : ∀ c : Fin P.D.d → Circle → P.D.Surface,
      ι '' (⋃ j, range (c j)) ⊆ Manifold3.circleSet
        fun i => ι ∘ c (Fin.cast P.genus_add_sub_one i) := fun c => by
    rintro - ⟨x, hx, rfl⟩
    obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨Fin.cast P.genus_add_sub_one.symm j, v, by simp⟩
  -- the lower arc at each basepoint and the further point at which it starts
  have hlow : ∀ i, ∃ (l : Fin k) (θ θ' : ℝ), θ < θ' ∧ comp l = comp i ∧
      L.toCircle (comp i) (Circle.exp θ) = ι (P.z l) ∧
      L.toCircle (comp i) (Circle.exp θ') = ι (P.w i) ∧
      (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∈ interior H₁) ∧
      BP.HasShadow (L.toCircle (comp i)) (closure (interior H₁) ∩ offOthers L (comp i)) ι
        (⋃ j, range (P.D.lower j)) θ θ' := fun i => by
    obtain ⟨F, hF, -, hFB, hFL, hcov⟩ := hL.lower_arcs
    obtain ⟨θ, θ', hlt, hor, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_arcs hc.isEmbedding
      hc.range_eq.ge (hcirc P.D.lower) hF hFB hFL hcov (hwK i) (hwH i).1 (hwH i).2
    have hfirst : ∀ l, comp l = comp i → L.toCircle (comp i) (Circle.exp θ) ≠ ι (P.w l) :=
      fun l hl he => by
      rw [← hl] at he
      obtain ⟨u, hu, hu'⟩ := ((hnear he).and (hinside hlt)).exists
      rw [hl] at hu
      exact hu.2 (hA _ hu'.1)
    obtain ⟨l, hl, hwl | hzl⟩ := hmark (hA θ (left_mem_Icc.2 hlt.le)) hendsB.1
    · exact absurd hwl (hfirst l hl)
    · exact ⟨l, θ, θ', hlt, hl, hzl, (hor.resolve_left (Ne.symm (hfirst i rfl))).symm,
        fun s hs' => hU.ge (hB s hs'), hcl.symm ▸ hsh⟩
  choose τ aL bL hlt hτc hzτ hwτ hin hshL using hlow
  have hnotin : ∀ i, ι (P.w i) ∉ interior H₁ := fun i h => (hU.le h) (hwH i).2
  -- two arcs from one further point are one
  have hτ : Injective τ := by
    intro i j hij
    by_contra hne
    have key : ∀ {i j : Fin k}, i ≠ j → τ i = τ j → bL j - aL j ≤ bL i - aL i → False := by
      intro i j hne hij hle
      have hci : comp j = comp i := by rw [← hτc j, ← hij, hτc i]
      have hzj := hzτ j
      have hwj := hwτ j
      rw [hci] at hzj hwj
      rw [← hij] at hzj
      have he : L.toCircle (comp i) (Circle.exp (aL i + (bL j - aL j))) = ι (P.w j) := by
        rw [Circle.exp_add, L.injective_toCircle _ ((hzτ i).trans hzj.symm), ← Circle.exp_add,
          add_sub_cancel, hwj]
      rcases hle.eq_or_lt with h | h
      · rw [h, add_sub_cancel, hwτ i] at he
        exact hne (P.w_injective (hc.isEmbedding.injective he))
      · exact hnotin j (he ▸ hin i _ ⟨by linarith [hlt j], by linarith⟩)
    rcases le_total (bL j - aL j) (bL i - aL i) with h | h
    · exact key hne hij h
    · exact key (Ne.symm hne) hij.symm h
  set π : Equiv.Perm (Fin k) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have hzr : range (P.z ∘ π) = range P.z := π.surjective.range_comp P.z
  refine ⟨π, hτc,
    { isEmbedding := hc.isEmbedding
      contMDiff := hc.contMDiff
      injective_mfderiv := hc.injective_mfderiv
      range_eq := hc.range_eq.trans hfr.symm
      oriented := isPositiveFrame_of_isSurfaceComplexStructure hc
      lower_null := fun j => by
        rw [hcl]; simpa using hlower (Fin.cast P.genus_add_sub_one.symm j)
      upper_null := fun j => by
        rw [hUc]; simpa using hupper (Fin.cast P.genus_add_sub_one.symm j)
      isSide := BP.isSide_interior_fst hs hc.contMDiff hc.isEmbedding hc.injective_mfderiv
        hc.range_eq
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := ?_
      z_injective := fun i j hij =>
        π.injective (hL.isPointed.2.basepoint_injective (congrArg ι hij))
      lower_arc := fun i => ⟨aL i, bL i, hlt i, hzτ i, hwτ i, hin i, hshL i⟩
      upper_arc := fun i => ?_ }⟩
  · obtain ⟨s, _, ε, hε, hs', -, hu⟩ := hcross i
    refine ⟨s, hs', ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl]
    exact ⟨(hu u hu').2.1, hU.ge (hu u hu').1⟩
  · show CrossesIn (L.toCircle (comp i)) (interior H₁) (ι (P.z (τ i)))
    obtain ⟨_, t, ε, hε, -, ht, hu⟩ := hcross (τ i)
    rw [hτc i] at ht hu
    refine ⟨t, ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl]
    exact ⟨hU.ge (hu u hu').2.2.2, (hu u hu').2.2.1⟩
  · show L.carrier ∩ frontier (interior H₁) = ι '' (range P.w ∪ range (P.z ∘ π))
    rw [hzr, hfr, hL.carrier_inter, image_union, ← range_comp, ← range_comp]
  · obtain ⟨F, hF, -, hFB, hFL, hcov⟩ := hL.upper_arcs
    obtain ⟨θ, θ', hlt, hor, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_arcs hc.isEmbedding
      (show H₂ ∩ H₁ ⊆ range ι by rw [inter_comm]; exact hc.range_eq.ge)
      (hcirc P.D.upper) hF hFB hFL hcov (hwK i) (hwH i).2 (hwH i).1
    have hlast : ∀ l, comp l = comp i → L.toCircle (comp i) (Circle.exp θ') ≠ ι (P.w l) :=
      fun l hl he => by
      rw [← hl] at he
      obtain ⟨u, hu, hu'⟩ := ((hnear he).and (hinside hlt)).exists
      rw [hl] at hu
      exact hu.1 (hA _ hu'.2)
    refine ⟨θ, θ', hlt, ?_, (hor.resolve_right (Ne.symm (hlast i rfl))).symm,
      fun s hs' => hcl.symm ▸ hB s hs', hUc.symm ▸ hsh⟩
    obtain ⟨l, hl, hwl | hzl⟩ := hmark hendsB.2 (hA θ' (right_mem_Icc.2 hlt.le))
    · exact absurd hwl (hlast l hl)
    · show L.toCircle (comp i) (Circle.exp θ') ∈ ι '' range (P.z ∘ π)
      rw [hzr, hzl]
      exact mem_image_of_mem ι (mem_range_self l)

end FloerAnalysis.Link.LinkPointed

end
