/-
Cuts and pull-backs of bordisms realised as domains of a manifold.
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Cutting domains in their ambient manifold

A domain is cut along a bicollared level of a function on the ambient manifold, and both pieces
are again domains of that manifold.  So composites are compared inside one manifold, by images
and boundary parametrisations alone.

## Main results

* `BordismB.IsDomain.exists_cut_level`: the cut of a domain along a level of the ambient manifold.
* `BordismB.IsDomain.pull`: a domain is pulled back along an embedding of an open set.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N L : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  {W : BordismB M N} {ι : W.carrier → X}

/-- A domain is cut along a level of a function of the ambient manifold into two domains of that
manifold whose composite it is. -/
theorem IsDomain.exists_cut_level [T2Space X] (h : IsDomain o W ι) (β : ℝ × L.carrier → X)
    (g : X → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg : ContinuousOn g (range ι))
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β p)
    (hβinj : InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p)
    (hβr : ∀ p : ℝ × L.carrier, |p.1| < δ → range ι ∈ 𝓝 (β p))
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x ∈ range ι, |g x| < δ → x ∈ β '' {p | |p.1| < δ})
    (hin : ∀ a, g (ι (W.inEnd a)) < -δ) (hout : ∀ b, δ < g (ι (W.outEnd b))) :
    ∃ (W₁ : BordismB M L) (W₂ : BordismB L N) (ι₁ : W₁.carrier → X) (ι₂ : W₂.carrier → X),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W ∧ IsDomain o W₁ ι₁ ∧ IsDomain o W₂ ι₂ ∧
      range ι₁ = range ι ∩ {x | g x ≤ 0} ∧ range ι₂ = range ι ∩ {x | 0 ≤ g x} ∧
      (∀ y, ι₁ (W₁.outEnd y) = β (0, y)) ∧ (∀ y, ι₂ (W₂.inEnd y) = β (0, y)) ∧
      (∀ a, ι₁ (W₁.inEnd a) = ι (W.inEnd a)) ∧ ∀ b, ι₂ (W₂.outEnd b) = ι (W.outEnd b) := by
  have hne : L.carrier → Nonempty W.carrier := fun y =>
    ⟨(mem_of_mem_nhds (hβr (0, y) (by simpa using hδ)) : β (0, y) ∈ range ι).choose⟩
  let βW : ℝ × L.carrier → W.carrier := fun p => @invFun _ _ (hne p.2) ι (β p)
  have hβW : ∀ {p : ℝ × L.carrier}, |p.1| < δ → ι (βW p) = β p := fun {p} hp =>
    @invFun_eq _ _ (hne p.2) ι (β p) (mem_of_mem_nhds (hβr p hp) : _ ∈ range ι)
  have hband : IsOpen {p : ℝ × L.carrier | |p.1| < δ} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hιd : ∀ {p : ℝ × L.carrier}, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ ι (βW p) := fun {p} hp =>
    h.isLocalDiffeomorphAt (by rw [hβW hp]; exact hβr p hp)
  have hβWd : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ βW p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left h.1 (hιd hp) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hβ p hp) ?_
    filter_upwards [hband.mem_nhds hp] with q hq
    exact (hβW hq).symm
  have hcol : ∀ {C : ClosedOrientedManifold m} (c : EuclideanHalfSpace 1 × C.carrier → W.carrier),
      Continuous c → ∀ {U : Set ℝ}, IsOpen U → (∀ y, g (ι (c (Manifold.halfLineMk 0, y))) ∈ U) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × C.carrier, p.1.1 0 < ε → g (ι (c p)) ∈ U :=
    fun {C} c hc {U} hU h0 => exists_collar_mapsTo W hc
      (hU.preimage (hg.comp_continuous h.2.1.continuous fun w => mem_range_self w)) h0
  obtain ⟨εi, hεi, hi⟩ := hcol W.inCollar W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    isOpen_Iio hin
  obtain ⟨εo, hεo, ho⟩ := hcol W.outCollar W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    isOpen_Ioi hout
  obtain ⟨W₁, W₂, j₁, j₂, hW, h₁, h₂, hr₁, hr₂, he₁, he₂, hi₁, ho₂⟩ :=
    exists_cut W βW (g ∘ ι) hδ
      (hg.comp_continuous h.2.1.continuous fun w => mem_range_self w) hβWd
      (fun p hp q hq e => hβinj hp hq (by rw [← hβW hp, ← hβW hq, e]))
      (fun p hp => by
        refine Manifold.Orientation.PreservesAt.of_comp_left (h.2.2.2 _) ?_
          ((hιd hp).mdifferentiableAt (by simp)) ((hβWd p hp).mdifferentiableAt (by simp))
        refine (hβo p hp).congr_of_eventuallyEq ?_
        filter_upwards [hband.mem_nhds hp] with q hq
        exact (hβW hq).symm)
      (fun p hp => by rw [comp_apply, hβW hp, hgβ p hp])
      (fun x hx => by
        obtain ⟨p, hp, hpx⟩ := hcover (ι x) (mem_range_self x) hx
        exact ⟨p, hp, h.1 ((hβW hp).trans hpx)⟩)
      ⟨εi, hεi, fun p hp => le_of_lt (hi p hp)⟩ ⟨εo, hεo, fun p hp => le_of_lt (ho p hp)⟩
  refine ⟨W₁, W₂, ι ∘ j₁, ι ∘ j₂, hW, h₁.comp_left h.1 h.2.1 h.2.2.1 h.2.2.2,
    h₂.comp_left h.1 h.2.1 h.2.2.1 h.2.2.2, ?_, ?_, fun y => ?_, fun y => ?_,
    fun a => congrArg ι (hi₁ a), fun b => congrArg ι (ho₂ b)⟩
  · rw [range_comp, hr₁]
    exact image_preimage_eq_range_inter (f := ι) (t := {x | g x ≤ 0})
  · rw [range_comp, hr₂]
    exact image_preimage_eq_range_inter (f := ι) (t := {x | 0 ≤ g x})
  · exact (congrArg ι (he₁ y)).trans (hβW (by simpa using hδ))
  · exact (congrArg ι (he₂ y)).trans (hβW (by simpa using hδ))

/-- A domain inside the image of an open set under an orientation-preserving embedding is pulled
back to a domain of the source. -/
theorem IsDomain.pull {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type} [TopologicalSpace X₂]
    [ChartedSpace H₂ X₂] [IsManifold I₂ 1 X₂] [Nonempty X₂] {o₂ : Manifold.Orientation I₂ X₂}
    {F : X₂ → X} {U : Set X₂} (h : IsDomain o W ι) (hU : IsOpen U) (hFi : InjOn F U)
    (hF : ∀ x ∈ U, IsLocalDiffeomorphAt I₂ I ∞ F x ∧ o₂.PreservesAt o F x)
    (hr : range ι ⊆ F '' U) : IsDomain o₂ W (invFunOn F U ∘ ι) := by
  have hev : ∀ x (hx : x ∈ U), ∀ᶠ y in 𝓝 (F x),
      y ∈ F '' U ∧ invFunOn F U y = (hF x hx).1.localInverse y := fun x hx => by
    let d := (hF x hx).1
    have h1 : d.localInverse (F x) = x := d.localInverse_left_inv d.localInverse_mem_target
    have h2 : ∀ᶠ y in 𝓝 (F x), d.localInverse y ∈ U :=
      d.localInverse_contMDiffAt.continuousAt.eventually (by rw [h1]; exact hU.mem_nhds hx)
    filter_upwards [h2, d.localInverse.open_source.mem_nhds d.localInverse_mem_source]
      with y hy hy'
    have h3 : F (d.localInverse y) = y := d.localInverse_right_inv hy'
    have h4 : y ∈ F '' U := ⟨_, hy, h3⟩
    exact ⟨h4, hFi (invFunOn_mem h4) hy ((invFunOn_eq h4).trans h3.symm)⟩
  have hopen : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    filter_upwards [hev x hx] with y hy
    exact hy.1
  refine IsDomain.comp_left_on h hopen hr (invFunOn_injOn_image F U) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hd, hox⟩ := hF x hx
  have hi : invFunOn F U =ᶠ[𝓝 (F x)] hd.localInverse := by
    filter_upwards [hev x hx] with y hy
    exact hy.2
  have hd' : IsLocalDiffeomorphAt I I₂ ∞ (invFunOn F U) (F x) :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd.localInverse_isLocalDiffeomorphAt
      hi.symm
  refine ⟨hd', Manifold.Orientation.PreservesAt.of_comp_right hox ?_
    (hd'.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  refine (o₂.preservesAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with z hz
  exact (hFi.leftInvOn_invFunOn hz).symm

end BordismB
