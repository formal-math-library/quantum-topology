import Canon.Bridge.Proofs.Kirby.BandedSlide
import Canon.Bridge.Proofs.Kirby.ParallelTube
import Canon.Kirby.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.NormalForm

/-!
# A handle slide of framed links of period one is a handle slide in the sphere

A band slide becomes, up to isotopy, a band sum by straight caps of a normal form. Lowering the
second component across the annulus below it and taking the tube that has the second curve as
parallel gives a handle slide `Kirby.IsHandleSlide` of the images in the sphere of links in space.

## Main results

* `Canon.SpatialFramedLink.IsHandleSlide.eqvGen_isMove`: the chain of isotopies in space and one
  move of the images in the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Metric

namespace Canon.SpatialFramedLink

open Skein.Slide

/-- Three-space. -/
private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Framed links isotopic component by component are isotopic as unoriented framed links. -/
theorem IsIsotopicVia.isIsotopicUnoriented {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e) :
    F.IsIsotopicUnoriented G :=
  ⟨fun _ => false, by rw [reverseComponents_false]; exact h.isIsotopic⟩

/-- Band data in normal form whose spectators are the other components give, up to isotopy, a
slide of the component `i` over `j`, in the direction of `i`, of the images in the sphere of the
framed link and of the band sum, isotopic component by component. -/
theorem exists_isHandleSlideAt_of_isSumLink {L M : SpatialFramedLink} {i j : Fin L.numComponents}
    {D : SlideData (spectators L i j)} {c d : ℝ → R3}
    {f : Fin L.numComponents ≃ Fin M.numComponents} (hM : D.IsSumLink L i j c d M f)
    (hc : IsBandCap c) (hd : IsBandCap d) (ha : D.a = L.curve i) (hva : D.va = L.framing i)
    (hb : D.b = L.curve j) (hvb : D.vb = L.framing j) :
    ∃ (N M' : SpatialFramedLink) (g : Fin L.numComponents ≃ Fin N.numComponents)
      (f' : Fin L.numComponents ≃ Fin M'.numComponents),
      L.IsIsotopicVia N g ∧ M.IsIsotopicVia M' (f.symm.trans f') ∧
      Kirby.IsHandleSlideAt (Equiv.refl _) i j (Knot.IntFramedLink.ofPeriodOne N g).toSphere
          (Knot.IntFramedLink.ofPeriodOne M' f').toSphere ∧
        Kirby.Codirected ((Knot.IntFramedLink.ofPeriodOne M' f').toSphere.toLink.component i)
          ((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.component i) := by
  classical
  have hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ spectators L i j := fun k hi hj =>
    subset_iUnion (fun k : {k // k ≠ i ∧ k ≠ j} => range (L.curve k)) ⟨k, hi, hj⟩
  obtain ⟨M', f', hM', hMM'⟩ := hM.exists_isSumLink_caps hS ha hva hb hvb hc isBandCap_bandCap hd
    isBandCap_bandCap
  -- the second component lowered across the annulus
  have hmem : ∀ u, smoothTransition u * D.width ∈ Icc 0 D.width := fun u =>
    ⟨mul_nonneg (smoothTransition.nonneg u) D.width_pos.le,
      mul_le_of_le_one_left D.width_pos.le (smoothTransition.le_one u)⟩
  have hann : ∀ s ∈ Icc 0 D.width, ∀ k, k ≠ j → ∀ t u,
      D.b t - s • D.vb t ≠ L.curve k u := fun s hs k hk t u e => by
    by_cases hki : k = i
    · exact D.annulus_ne_a s hs t u (by rw [ha]; exact hki ▸ e)
    · exact D.spectators_annulus s hs t (e ▸ hS k hki hk (mem_range_self u))
  have hfit : ∀ u, FitsAt L j (fun t => D.b t - (smoothTransition u * D.width) • D.vb t) D.vb :=
    fun u =>
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
      periodic := fun t => by simp only [D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (D.independent_b _ (hmem u) t).ne_zero 0
      eq_imp := fun s t e => (D.injective_annulus _ (hmem u) _ (hmem u) s t e).2
      ne_curve := fun k hk => hann _ (hmem u) k hk
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t a h => by
        have := (LinearIndependent.pair_iff.1 (D.independent_b _ (hmem u) t) a (-1)
          (by rw [h]; module)).2
        norm_num at this⟩ }
  have hLN := isIsotopicVia_replace_family (F := L) (i := j)
    (C := fun u t => D.b t - (smoothTransition u * D.width) • D.vb t) (W := fun _ => D.vb)
    ((D.smooth_b.comp contDiff_snd).sub
      (((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        (D.smooth_vb.comp contDiff_snd)))
    (D.smooth_vb.comp contDiff_snd) hfit
    (funext fun t => by simp [smoothTransition.zero, hb]) hvb
  have hNj : (replace (hfit 1)).curve j = fun t => D.b t - D.width • D.vb t := by
    rw [replace_curve_self]
    simp [smoothTransition.one]
  obtain ⟨T, hpar, hlk, hmiss⟩ := D.exists_tube_parallel (N := replace (hfit 1)) hNj
    (replace_framing_self (hfit 1))
    (fun k hk s hs t u => by rw [replace_curve_of_ne (hfit 1) hk]; exact hann s hs k hk t u)
    (Equiv.refl _)
  have hmove := hM'.isHandleSlideAt_toSphere hS ha hva hb hvb hLN hNj
    (fun k hk => replace_curve_of_ne (hfit 1) hk) T hpar hlk fun q h0 h1 h2 p hp =>
      hmiss q p h0 h1 h2 hp
  exact ⟨_, M', _, f', hLN, hMM', hmove⟩

/-- Band data in normal form give, up to isotopy, a handle slide. -/
theorem exists_isHandleSlide_of_isSumLink {L M : SpatialFramedLink} {i j : Fin L.numComponents}
    {D : SlideData (spectators L i j)} {c d : ℝ → R3}
    {f : Fin L.numComponents ≃ Fin M.numComponents} (hM : D.IsSumLink L i j c d M f)
    (hc : IsBandCap c) (hd : IsBandCap d) (ha : D.a = L.curve i) (hva : D.va = L.framing i)
    (hb : D.b = L.curve j) (hvb : D.vb = L.framing j) :
    ∃ (N M' : SpatialFramedLink) (g : Fin L.numComponents ≃ Fin N.numComponents)
      (f' : Fin L.numComponents ≃ Fin M'.numComponents),
      L.IsIsotopicUnoriented N ∧ M.IsIsotopicUnoriented M' ∧
      Kirby.IsHandleSlide (Knot.IntFramedLink.ofPeriodOne N g).toSphere
        (Knot.IntFramedLink.ofPeriodOne M' f').toSphere :=
  let ⟨N, M', g, f', hLN, hMM', h, _⟩ :=
    exists_isHandleSlideAt_of_isSumLink hM hc hd ha hva hb hvb
  ⟨N, M', g, f', hLN.isIsotopicUnoriented, hMM'.isIsotopicUnoriented, _, i, j, h⟩

/-- A handle slide of framed links of period one joins their integer-framed links by isotopies in
space and one move of the images in the sphere. -/
theorem IsHandleSlide.eqvGen_isMove {F G : SpatialFramedLink} (h : F.IsHandleSlide G) {m n : ℕ}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    Relation.EqvGen (fun x y : Σ k, Knot.IntFramedLink (𝓡 3) R3 k =>
        x.2.IsotopicB y.2 ∨ Kirby.IsMove x.2.toSphere y.2.toSphere)
      ⟨m, Knot.IntFramedLink.ofPeriodOne F a⟩ ⟨n, Knot.IntFramedLink.ofPeriodOne G b⟩ := by
  classical
  obtain ⟨A, B, hFA, ⟨eB, i₀, j₀, ε, φ, hAB⟩, hBG⟩ := h
  obtain ⟨L, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
    hAB.exists_sumLink_via
  obtain ⟨N, M', g, f', hLN, hMM', hmove⟩ :=
    exists_isHandleSlide_of_isSumLink hM hc hd ha hva hb hvb
  -- the chain
  have iso : ∀ {X Y : SpatialFramedLink} {k l : ℕ} (x : Fin k ≃ Fin X.numComponents)
      (y : Fin l ≃ Fin Y.numComponents), X.IsIsotopicUnoriented Y →
      Relation.EqvGen (fun x y : Σ k, Knot.IntFramedLink (𝓡 3) R3 k =>
          x.2.IsotopicB y.2 ∨ Kirby.IsMove x.2.toSphere y.2.toSphere)
        ⟨k, Knot.IntFramedLink.ofPeriodOne X x⟩ ⟨l, Knot.IntFramedLink.ofPeriodOne Y y⟩ :=
    fun x y h => .rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented h x y))
  refine .trans _ _ _ (iso a (Equiv.refl _) hFA) <| .trans _ _ _
    (iso _ (Equiv.refl _) ⟨r, eA, hAL⟩) <| .trans _ _ _
    (iso _ g hLN) <| .trans _ _ _
    (.rel _ _ (.inr (Or.inr hmove))) <| .trans _ _ _
    (.symm _ _ (iso (Equiv.refl _) f' hMM')) <| .trans _ _ _
    (.symm _ _ (iso (Equiv.refl _) _ ⟨r', _, hBM⟩)) (iso _ b hBG)

end Canon.SpatialFramedLink

end
