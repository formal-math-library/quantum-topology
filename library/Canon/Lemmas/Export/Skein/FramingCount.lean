/-
The number of half twists of a framing: uniqueness, existence, and inserted half twists.
-/
import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.InsertedTwists

/-!
# The number of half twists of a framing

The half twists of a framing against the surface are counted after a deformation with fixed cores.
The number does not depend on the deformation, for annuli and Möbius bands alike.  Framings in tubes
about their cores have a number of half twists, and `k` further right-handed half turns of a band
add `k`.

## Main results

* `Export.IsFramingHalfTwists.unique`: the number is unique.
* `Export.exists_isFramingHalfTwists`: it exists for framings in tubes.
* `Export.IsFramingHalfTwists.eq_add`: **the law of inserted half twists**.
* `Export.isFramingHalfTwists_tubeBand`: the number of half turns against the surface.
-/

open Set
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Export

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}

/-- Vertical coordinates are fibre charts. -/
private theorem isVerticalChart_iff {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} : IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F] {n : ℕ} {b : Fin n → ℝ × ℝ → M} {h h' : ℤ}

/-- A smoothly fibred map is vertically fibred. -/
theorem _root_.Skein.Fibred.IsSmoothlyFibred.isVerticallyFibred (hp : IsSmoothlyFibred o p) :
    IsVerticallyFibred o p := by
  simpa only [IsVerticallyFibred, IsSmoothlyFibred, IsFibred, isVerticalChart_iff] using hp

/-- A vertically fibred map has fibre charts. -/
private theorem IsVerticallyFibred.isFibred (hp : IsVerticallyFibred o p) : IsFibred o p :=
  fun x hx => by
    obtain ⟨e, ψ, h, hx⟩ := hp.1 x hx
    exact ⟨e, ψ, isVerticalChart_iff.1 h, hx⟩

/-- The half twists of a framing are counted at the end of a family of closed bands which turn about
the cores. -/
theorem IsFramingHalfTwists.hasHalfTwists (hh : IsFramingHalfTwists o p b h) :
    HasHalfTwists o p b h := by
  obtain ⟨hp, G, hG, h0, hfix, hreg, hs, V, σ, hV, hσ, hsum⟩ := hh
  have hfix' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) = G 0 i (s, 0) := fun u hu i s => by
    rw [hfix u hu, h0]
  refine ⟨G, .of_contMDiff hG.1 (fun u hu => ⟨fun i => ?_, (hG.2 u hu).2.1,
    (hG.2 u hu).1.2.2.2.2, fun e ψ h i s hsrc => ?_⟩) hfix', fun u hu => (hG.2 u hu).2.2, h0,
    fun e ψ h => hs e ψ (isVerticalChart_iff.2 h), V, σ, fun x => (hV x).trans ?_,
    fun x hx e ψ h => hσ x hx e ψ (isVerticalChart_iff.2 h), hsum⟩
  · exact contMDiff_of_contMDiff_family hG.1 u i
  · simp only [hfix u hu] at hsrc ⊢
    exact hreg.1 e ψ (isVerticalChart_iff.2 h) i s hsrc
  · simp only [IsVerticalPoint, IsVerticalAt, isVerticalChart_iff]

/-- **The number of half twists of a framing does not depend on the deformation.** -/
theorem IsFramingHalfTwists.unique (hh : IsFramingHalfTwists o p b h)
    (hh' : IsFramingHalfTwists o p b h') : h = h' :=
  hh.hasHalfTwists.unique hh'.hasHalfTwists hh.1.isFibred

/-! ### Framings in tubes -/

variable {B : Fin n → EuclideanSpace ℝ (Fin 3) → M} {θ θ' : Fin n → ℝ → ℝ} {k k' : Fin n → ℤ}

/-- **A framing in tubes about its cores has a number of half twists**, if the shadows of the cores
are regular. -/
theorem exists_isFramingHalfTwists (hp : IsVerticallyFibred o p) (hB : IsTube o B)
    (hc : IsCoreSystem I fun i s => B i !₂[s, 0, 0])
    (hreg : HasRegularShadows o p fun i s => B i !₂[s, 0, 0]) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hk : ∀ i s, θ i (s + 1) = θ i s + k i * π) :
    ∃ h, IsFramingHalfTwists o p (tubeBand B θ) h := by
  have hcore : ∀ (θ : Fin n → ℝ → ℝ) i s, tubeBand B θ i (s, 0) = B i !₂[s, 0, 0] :=
    fun θ i s => by simp [tubeBand]
  have him : ∀ θ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → IsImmersedBands o p (tubeBand B θ) :=
    fun θ => hB.isImmersedBands_of_core hc.2.2.2.2
      fun e ψ h => hreg.1 e ψ (isVerticalChart_iff.2 h)
  obtain ⟨c, hs⟩ := hB.exists_hasSimpleVertical hp.isFibred (him θ hθ) hθ
  have hθc : ∀ u : ℝ, ∀ i, ContDiff ℝ ∞ fun s => θ i s + u * c := fun u i =>
    (hθ i).add contDiff_const
  have hs' : HasSimpleVertical o p (tubeBand B fun i s => θ i s + 1 * c) := by simpa using hs
  obtain ⟨h, V, σ, hV, hσ, hsum⟩ := (him _ (hθc 1)).exists_isHalfTwistNumber hp.isFibred hs'
  refine ⟨h, hp, fun u => tubeBand B fun i s => θ i s + u * c, ⟨hB.contMDiff_family
    (Θ := fun u i s => θ i s + u * c) fun i => ((hθ i).comp contDiff_snd).add
      (contDiff_fst.mul contDiff_const), fun u _ => ⟨by simpa only [hcore] using hc,
        (him _ (hθc u)).injective, fun i => hB.isClosedBand (k := k i) fun s => ?_⟩⟩, by simp,
    fun u _ i s => by simp only [hcore], by simpa only [hcore] using hreg,
    fun e ψ h => hs' e ψ (isVerticalChart_iff.1 h), V, σ, fun x => (hV x).trans ?_,
    fun x hx e ψ h => hσ x hx e ψ (isVerticalChart_iff.1 h), hsum⟩
  · rw [hk]
    ring
  · simp only [IsVerticalPoint, IsVerticalAt, isVerticalChart_iff]

/-- **The law of inserted half twists.**  Turning the bands of a framing in tubes about their cores
by `k i` right-handed half turns adds the sum of the `k i` to the number of half twists. -/
theorem IsFramingHalfTwists.eq_add (hB : IsTube o B) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hθ' : ∀ i, ContDiff ℝ ∞ (θ' i)) (hk : ∀ i s, θ i (s + 1) = θ i s + k i * π)
    (hk' : ∀ i s, θ' i (s + 1) = θ' i s + k' i * π) (hh : IsFramingHalfTwists o p (tubeBand B θ) h)
    (hh' : IsFramingHalfTwists o p (tubeBand B θ') h') : h = h' + ∑ i, (k i - k' i) :=
  hB.hasHalfTwists_eq_add hh.1.isFibred hθ hθ' hk hk' hh.hasHalfTwists hh'.hasHalfTwists

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The axes of tubes with vertical third direction have regular shadows if their shadows are simple
and disjoint. -/
theorem hasRegularShadows_of_vertical (hB : IsTube o B)
    (hint : ∀ i s, I.IsInteriorPoint (B i !₂[s, 0, 0]))
    (hv : ∀ i s y, p (B i !₂[s, 0, y]) = p (B i !₂[s, 0, 0]))
    (hinj : ∀ i j s s', p (B i !₂[s, 0, 0]) = p (B j !₂[s', 0, 0]) → i = j ∧ ∃ k : ℤ, s' = s + k) :
    HasRegularShadows o p fun i s => B i !₂[s, 0, 0] :=
  ⟨fun _ _ h i s hs => (hB.deriv_core_ne_zero_of_vertical (isVerticalChart_iff.1 h)
    ((isVerticalChart_iff.1 h).mem_range _ (hint i s) hs) (hv i s)).1,
    fun _ _ _ i j s s' _ h hne => (hne (hinj i j s s' h)).elim,
    fun i j _ s s' _ h _ => .inl (hinj i j s s' h)⟩

/-- **Half twists against the surface.**  If the third direction of the tubes is vertical, bands
which make `k i` right-handed half turns have the sum of the `k i` as number of half twists. -/
theorem isFramingHalfTwists_tubeBand (hp : IsVerticallyFibred o p) (hB : IsTube o B)
    (hc : IsCoreSystem I fun i s => B i !₂[s, 0, 0])
    (hreg : HasRegularShadows o p fun i s => B i !₂[s, 0, 0])
    (hv : ∀ i s y, p (B i !₂[s, 0, y]) = p (B i !₂[s, 0, 0])) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hk : ∀ i s, θ i (s + 1) = θ i s + k i * π) :
    IsFramingHalfTwists o p (tubeBand B θ) (∑ i, k i) := by
  have hcore : ∀ i s, tubeBand B 0 i (s, 0) = B i !₂[s, 0, 0] := fun i s => by simp [tubeBand]
  have hne : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (tubeBand B 0 i (s, 0)) ∈ e.source →
      twistDet p e (tubeBand B 0) i s ≠ 0 := fun e ψ h i s hs =>
    (hB.deriv_core_ne_zero_of_vertical h (h.mem_range _ (hc.2.2.2.2 i s) (by rwa [← hcore]))
      (hv i s)).2
  have h0 : IsFramingHalfTwists o p (tubeBand B 0) 0 := by
    refine ⟨hp, fun _ => tubeBand B 0,
      ⟨hB.contMDiff_family (Θ := fun _ => 0) fun _ => contDiff_const,
      fun _ _ => ⟨by simpa only [hcore] using hc, (hB.isImmersedBands_of_core hc.2.2.2.2
        (fun e ψ h => hreg.1 e ψ (isVerticalChart_iff.2 h)) fun _ => contDiff_const).injective,
        fun i => hB.isClosedBand (k := 0) fun s => by simp⟩⟩, rfl, fun _ _ _ _ => rfl,
      by simpa only [hcore] using hreg, fun e ψ h i s hs h0 =>
        (hne e ψ (isVerticalChart_iff.1 h) i s hs h0).elim, ∅, 0, fun x => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    rintro - ⟨e, ψ, h, hs, h0⟩
    exact hne e ψ (isVerticalChart_iff.1 h) _ _ hs h0
  obtain ⟨h, hh⟩ := exists_isFramingHalfTwists hp hB hc hreg hθ hk
  have h1 := hh.eq_add hB hθ (θ' := 0) (k' := 0) (fun _ => contDiff_const) hk (by simp) h0
  simpa [h1] using hh

end Export
