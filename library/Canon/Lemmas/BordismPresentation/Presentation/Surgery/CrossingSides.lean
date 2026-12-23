/-
The circles of one of two critical points at a change of their order.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.AboveValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.CrossingCircles
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Family
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueTransport
import Canon.Lemmas.Bordism.Dagger

/-!
# One side of a change of order

Two cuts of a bordism, for functions close to a Morse function `f` with two critical points on one
level, put a point `p` of index one below, respectively above, the middle level.  Its two belt
circles are then the same as an embedded circle of the middle level and as the image of one of a
level of `f` just above `f p`, both inside a given neighbourhood of `p`.

## Main results

* `BordismPresentation.Surgery.IsCut.reverse`: cuts of the reversed bordism.
* `BordismPresentation.IsMorseFunctionOn.exists_levelTransport`: levels above the critical values
  map injectively to the outgoing end.
* `BordismPresentation.Surgery.exists_isRadialDisc`: radial discs.
* `BordismPresentation.Surgery.exists_sideCircles`: one side of a change of order.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BordismB

noncomputable section

namespace BordismPresentation

section Levels

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Where every critical value is below a level, the level maps injectively into the outgoing
end, and above it every circle of the level is the same as the circle of its image. -/
theorem IsMorseFunctionOn.exists_levelTransport {W : BordismB M N} {f : W.carrier → ℝ}
    {a b d : ℝ} (h : IsMorseFunctionOn W f a b) (hdb : d < b)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → f x < d) :
    ∃ Θ : C({x // f x = d}, N.carrier), Injective Θ ∧
      ∀ σ : C(Circle, {x // f x = d}), Surgery.SameCircleOn {x | d ≤ f x}
        ((⟨Subtype.val, continuous_subtype_val⟩ : C({x // f x = d}, W.carrier)).comp σ)
        (W.outEnd.comp (Θ.comp σ)) := by
  obtain ⟨r, -, hinj, G, hG₀, hG₁⟩ := h.exists_retraction_above hdb hreg
  let i : C({x // f x = d}, {x // d ≤ f x}) :=
    ⟨fun x => ⟨x.1, x.2.ge⟩, continuous_subtype_val.subtype_mk _⟩
  exact ⟨r.comp i, fun x x' e => Subtype.ext (Subtype.mk.inj (hinj (i x) (i x') x.2 x'.2 e)),
    fun σ => .of_homotopy ⟨fun q => (G (q.1, i (σ q.2))).1, by fun_prop⟩
      (fun q => (G (q.1, i (σ q.2))).2) (fun u => congrArg Subtype.val (hG₀ (i (σ u))))
      fun u => hG₁ (i (σ u))⟩

end Levels

namespace Surgery

/-- A cut is, reversed, a cut of the opposite function. -/
theorem IsCut.reverse {M N L : ClosedOrientedManifold 2} {W : BordismB M N} {F : W.carrier → ℝ}
    {a c b : ℝ} {V : BordismB M L} {V₂ : BordismB L N} {j : V.carrier → W.carrier}
    {j₂ : V₂.carrier → W.carrier} (h : IsCut W F a c b V V₂ j j₂) :
    IsCut W.reverse (fun x => a + b - F x) a (a + b - c) b V₂.reverse V.reverse j₂ j where
  isPart_left := by simpa using h.isPart_right.reverse (a + b)
  isPart_right := by simpa using h.isPart_left.reverse (a + b)
  apply_inEnd := h.apply_outEnd
  apply_outEnd := h.apply_inEnd
  seam z := (h.seam z).symm
  mk_comp_mk := by rw [← Hom.reverse_mk, ← Hom.reverse_mk, ← Hom.reverse_comp, h.mk_comp_mk,
    Hom.reverse_mk]

section Discs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] {f : W → ℝ} {p : W}

omit [FiniteDimensional ℝ E] in
/-- At an interior critical point with an up disc of dimension two there is a radial disc inside
every neighbourhood. -/
theorem exists_isRadialDisc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : I.IsInteriorPoint p)
    (hc : Manifold.IsCriticalPoint I f p) {δ : EuclideanSpace ℝ (Fin 2) → W}
    (hδ : IsUpDisc I f p δ) {U : Set W} (hU : U ∈ 𝓝 p) :
    ∃ (δ' : EuclideanSpace ℝ (Fin 2) → W) (R : ℝ), IsRadialDisc I f p U δ' R := by
  obtain ⟨Δ, h0, -, T, hT, r, hr, κ, -, hcont, hup, -⟩ := exists_upDisc_family
    (K := fun _ : ℝ => f) (a := 0) (c := fun _ => p) (hf.comp contMDiff_snd) rfl
    (Eventually.of_forall fun _ => continuousAt_const) hp (Eventually.of_forall fun _ => hc) hδ
  obtain ⟨hud, hinj, hmono⟩ := hup 0 (mem_of_mem_nhds hT)
  have hc' : ContinuousOn (Δ 0) (closedBall 0 r) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨mem_of_mem_nhds hT, hv⟩
  have h1 : ∀ᶠ v in 𝓝 0, Δ 0 v ∈ U :=
    ((hc'.continuousAt (closedBall_mem_nhds 0 hr)).eventually (by rw [h0]; exact hU))
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  have hle : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (min R r) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (min_le_right _ _)
  exact ⟨Δ 0, min R r, hud, lt_min hR hr, hc'.mono hle, hinj.mono hle,
    fun v hv => hball (closedBall_subset_closedBall (min_le_left _ _) hv),
    hf.continuous.continuousOn, fun θ hθ => (hmono θ hθ).mono (Icc_subset_Icc_right
      (min_le_right _ _))⟩

end Discs

variable {M N : ClosedOrientedManifold 2} {W : BordismB M N} {f : W.carrier → ℝ}
  {a b : ℝ} {p q : W.carrier}

/-- The index of a point of a part is that of its image for a function which differs from it by
a constant there. -/
theorem hasIndexAt_of_isPart {A B : ClosedOrientedManifold 2} {V : BordismB A B}
    {j : V.carrier → W.carrier} {F : W.carrier → ℝ} {c d s : ℝ} {v : V.carrier} {k l : ℕ}
    (hV : IsPart W F c d V j) (h : HasIndexAt (𝓡∂ (2 + 1)) (F ∘ j) v k l) (hv : j v = p)
    (hF : ∀ᶠ x in 𝓝 p, F x = f x + s) : HasIndexAt (𝓡∂ (2 + 1)) f p k l := by
  obtain ⟨⟨δ, hδ⟩, δ', hδ'⟩ := hv ▸ h.comp ((hV.contMDiff v).mdifferentiableAt (by simp))
    hV.contMDiff.continuous
  exact ⟨⟨δ, (hδ.add_const (-s)).congr (hF.mono fun x hx =>
      show f x = F x + -s by rw [hx]; ring)⟩,
    δ', (hδ'.add_const s).congr (hF.mono fun x hx => show -f x = -F x + s by rw [hx]; ring)⟩

/-- The only critical point below the level of a part of a function with two of them. -/
theorem criticalPoints_part {A B : ClosedOrientedManifold 2} {V : BordismB A B}
    {j : V.carrier → W.carrier} {F : W.carrier → ℝ} {c d : ℝ} {v : V.carrier}
    (hV : IsPart W F c d V j) (hF : IsMorseFunctionOn W F a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) F x} = {p, q}) (hv : j v = p)
    (hq : F q ∉ Icc c d) :
    {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (F ∘ j) x} = {v} := by
  rw [(hV.isMorseFunctionOn hF).2, hC]
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (Or.inl hv))
  rcases hx with e | e
  · exact hV.injective (e.trans hv.symm)
  · exact absurd (hV.apply_mem_Icc x) (by rw [show j x = q from e]; exact hq)

/-- **One side of a change of order.**  For every neighbourhood `U` of the critical point `p` of
`f` and every small `η`, functions `F` and `G` close to `f`, differing from it by constants on
`U`, with `p` below the cut of `F` and above that of `G`, have their belt circles `γ` and `γ'` of
`p` homotopic above the cut of `F`, `γ` the same as an embedded circle of that cut in `U` and
`γ'` the same as the image of an embedded circle of the level `y + η` in `U`, with `y = f p`. -/
theorem exists_sideCircles (h : IsMorseFunctionOn W f a b)
    (hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p) {y : ℝ} (hy : f p = y)
    {U : Set W.carrier} (hU : U ∈ 𝓝 p) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ Θ : C({x // f x = y + η}, N.carrier), Injective Θ →
      (∀ σ : C(Circle, {x // f x = y + η}), SameCircleOn {x | y + η ≤ f x}
        ((⟨Subtype.val, continuous_subtype_val⟩ : C({x // f x = y + η}, W.carrier)).comp σ)
        (W.outEnd.comp (Θ.comp σ))) →
      ∀ (F G : W.carrier → ℝ) (s s' κ c c' : ℝ) {L L' : ClosedOrientedManifold 2}
        {V : BordismB M L} {V₂ : BordismB L N} {j : V.carrier → W.carrier}
        {j₂ : V₂.carrier → W.carrier} {V' : BordismB M L'} {V₃ : BordismB L' N}
        {k : V'.carrier → W.carrier} {k₃ : V₃.carrier → W.carrier}
        {v : V.carrier} {v₃ : V₃.carrier},
        IsMorseFunctionOn W F a b → {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) F x} = {p, q} →
        IsMorseFunctionOn W G a b → {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G x} = {p, q} →
        (∀ x ∈ U, F x = f x + s) → (∀ x ∈ U, G x = f x + s') →
        (∀ x, |F x - f x| ≤ κ) → (∀ x, |G x - f x| ≤ κ) →
        IsCut W F a c b V V₂ j j₂ → IsCut W G a c' b V' V₃ k k₃ → j v = p → k₃ v₃ = p →
        F p < c → c - F p < η → c < F q → G q < c' → c ≤ y + η - κ → G p < y + η - κ →
      ∀ (γ : C(Circle, L.carrier)) (γ' : C(Circle, N.carrier)),
        HasIndexAt (𝓡∂ (2 + 1)) (F ∘ j) v 1 2 →
        IsUpperCircle (𝓡∂ (2 + 1)) (F ∘ j) v (V.outEnd.comp γ) →
        HasIndexAt (𝓡∂ (2 + 1)) (G ∘ k₃) v₃ 1 2 →
        IsUpperCircle (𝓡∂ (2 + 1)) (G ∘ k₃) v₃ (V₃.outEnd.comp γ') →
      ∃ (σ : C(Circle, L.carrier)) (A : C(Circle, {x // f x = y + η})),
        Topology.IsEmbedding σ ∧ (∀ u, j (V.outEnd (σ u)) ∈ U) ∧
        Topology.IsEmbedding (Θ.comp A) ∧ (∀ u, (A u).1 ∈ U) ∧
        SameCircle γ σ ∧ SameCircle γ' (Θ.comp A) ∧
        SameCircle (V₂.inEnd.comp γ) (V₂.outEnd.comp γ') := by
  subst hy
  by_cases hi : ∃ δ : EuclideanSpace ℝ (Fin 2) → W.carrier, IsUpDisc (𝓡∂ (2 + 1)) f p δ
  · obtain ⟨δ₁, hδ₁⟩ := hi
    obtain ⟨δ, R, D⟩ := exists_isRadialDisc h.contMDiff (h.isInteriorPoint hp) hp hδ₁ hU
    obtain ⟨η₀, hη₀, hlev⟩ := D.exists_levelRadius
    refine ⟨η₀, hη₀, fun η hη hηη₀ Θ hΘ htr F G s s' κ c c' L L' V V₂ j j₂ V' V₃ k k₃ v v₃ hMF hCF
      hMG hCG hFU hGU hF hG cF cG hv hv₃ hFp hcη₀ hFq hGq hcη hGη γ γ' hind hγ hind' hγ' => ?_⟩
    subst hv
    obtain ⟨ρ, hρ, hρ₀, hρc⟩ := hlev (c - F (j v)) (sub_pos.2 hFp) (hcη₀.trans hηη₀)
    obtain ⟨ρ', hρ', hρ'₀, hρ'c⟩ := hlev η hη hηη₀
    let A : C(Circle, {x // f x = f (j v) + η}) :=
      ⟨fun u => ⟨D.rimCircle ρ' hρ' u, hρ'c u⟩, (D.rimCircle ρ' hρ').continuous.subtype_mk _⟩
    obtain ⟨σ, hσ, hγσ, hγT, hcar⟩ := exists_crossingCircles D hFU hGU hF hG
      (fun x => (hMF.apply_mem_Icc x).2) (fun x => (hMG.apply_mem_Icc x).2) cF.isPart_left
        cF.isPart_right
      cG.isPart_right cF.seam cF.apply_outEnd cG.apply_outEnd
        (cF.isPart_left.isMorseFunctionOn hMF).1
      (criticalPoints_part cF.isPart_left hMF hCF rfl fun hq => hq.2.not_gt hFq)
      (cG.isPart_right.isMorseFunctionOn hMG).1
      (criticalPoints_part cG.isPart_right hMG hCG hv₃ fun hq => hq.1.not_gt hGq) hv₃ hcη hGη hρ hρ₀
      (fun u => by rw [hFU _ (D.rimCircle_mem hρ u), hρc u, hFU _ D.mem]; ring)
      hρ' hρ'₀ hρ'c (T := Θ.comp A) (htr A) hind hγ hind' hγ'
    have hσ' : ∀ u, j (V.outEnd (σ u)) = D.rimCircle ρ hρ u := DFunLike.congr_fun hσ
    refine ⟨σ, A, (σ.continuous.isClosedEmbedding fun u u' e => ?_).isEmbedding,
      fun u => hσ' u ▸ D.rimCircle_mem hρ u,
      ((Θ.comp A).continuous.isClosedEmbedding fun u u' e => ?_).isEmbedding,
      fun u => D.rimCircle_mem hρ' u, hγσ, hγT, hcar⟩
    · refine (D.isEmbedding_rimCircle hρ hρ₀).injective ?_
      rw [← hσ' u, ← hσ' u', e]
    · exact (D.isEmbedding_rimCircle hρ' hρ'₀).injective (congrArg Subtype.val (hΘ e))
  · exact ⟨1, one_pos, fun η _ _ Θ _ _ F G s s' κ c c' L L' V V₂ j j₂ V' V₃ k k₃ v v₃ _ _ _ _ hFU
      _ _ _ cF _ hv _ _ _ _ _ _ _ γ γ' hind =>
      (hi (hasIndexAt_of_isPart cF.isPart_left hind hv (eventually_of_mem hU hFU)).1).elim⟩

end Surgery

end BordismPresentation
