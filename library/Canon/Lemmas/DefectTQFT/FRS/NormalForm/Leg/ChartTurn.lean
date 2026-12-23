/-
Motions of a thickened surface which keep the depths of a collar map.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.ImplantDiffeotopy

/-!
# Motions along a line of a collar map

A collar map `C` and an arc `γ` of its bottom give coordinates `(u, y, t)` on a part of `X × ℝ`
around the line `y = t = 0`.  A family of diffeomorphisms of the `(y, t)`-plane, one for each
height `u`, with compact support gives a diffeomorphism of `X × ℝ`; where it fixes the line its
differential acts on the `(y, t)`-parts of tangent vectors by its plane derivative.

## Main definitions

* `DefectTQFT.FRS.linePoint C γ u w`: the point with the coordinates `(u, w)`.
* `DefectTQFT.FRS.planePart Y x`: the parts along `Y` and the height of tangent vectors.

## Main results

* `DefectTQFT.FRS.exists_chartTurn`: the diffeomorphism.
* `DefectTQFT.FRS.planePart_mfderiv`: its differential on the line.
* `DefectTQFT.FRS.exists_lineBox`: boxes around the line.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]

/-- The point of `X × ℝ` with the height `u` in the collar map and the coordinates `w`, the first
along the arc, the second along the line. -/
def linePoint (C : EuclideanHalfSpace 1 × M → X) (γ : ℝ → M) (u : ℝ) (w : ℝ × ℝ) : X × ℝ :=
  (C (halfLineMk u, γ w.1), w.2)

/-- The parts of a tangent vector of `X × ℝ` at a point over `x`: the rate of `Y` and the
vertical one. -/
def planePart (Y : X → ℝ) (x : X) : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ :=
  ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

/-- A family of bijections which fixes what is outside a set keeps the set. -/
theorem mem_of_fixed_outside {α : Type*} {f : α → α} (hf : Injective f) {B : Set α}
    (hout : ∀ x ∉ B, f x = x) {x : α} (hx : x ∈ B) : f x ∈ B :=
  by_contra fun h => h (by rwa [hf (hout _ h)])

/-- **A plane motion for each height gives a motion of the thickened surface**, which preserves
the orientation and fixes what is outside the image of the box. -/
theorem exists_chartTurn [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] (o : Manifold.Orientation (𝓡∂ 2) X)
    {C : EuclideanHalfSpace 1 × M → X}
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C) (hCi : Injective C) {γ : ℝ → M}
    (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) (hγi : Injective γ)
    {F G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2)
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => G z.1 z.2.1 z.2.2)
    (hFG : ∀ s u w, F s u (G s u w) = w) (hGF : ∀ s u w, G s u (F s u w) = w)
    (hF0 : ∀ u w, F 0 u w = w) {B : Set (ℝ × (ℝ × ℝ))} (hB : IsCompact B)
    (hout : ∀ s u w, (u, w) ∉ B → F s u w = w) :
    ∃ Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ),
      (o.prod realLine).Preserves (o.prod realLine) Φ ∧
      (∀ u, 0 ≤ u → ∀ w, Φ (linePoint C γ u w) = linePoint C γ u (F 1 u w)) ∧
      ∀ p, (∀ q ∈ B, 0 ≤ q.1 → linePoint C γ q.1 q.2 ≠ p) → Φ p = p := by
  set q : (EuclideanHalfSpace 1 × ℝ) × ℝ → X × ℝ := Prod.map (C ∘ Prod.map id γ) id
  have hid₁ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (id : EuclideanHalfSpace 1 → _) :=
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  have hid₂ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hCγ : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (C ∘ Prod.map id γ) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ ((hid₁.prodMap hγ) z) (hC _)
  have hq : IsLocalDiffeomorph (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ q :=
    hCγ.prodMap hid₂
  have hqi : Injective q := (hCi.comp (injective_id.prodMap hγi)).prodMap injective_id
  have hqline : ∀ z, q z = linePoint C γ (halfLineCoord z.1.1) (z.1.2, z.2) := fun z => by
    simp [q, linePoint]
    rfl
  let k : (ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → (EuclideanHalfSpace 1 × ℝ) × ℝ →
      (EuclideanHalfSpace 1 × ℝ) × ℝ := fun F s z =>
    ((z.1.1, (F s (halfLineCoord z.1.1) (z.1.2, z.2)).1),
      (F s (halfLineCoord z.1.1) (z.1.2, z.2)).2)
  have hksm : ∀ {F : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ},
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ((EuclideanHalfSpace 1 × ℝ) × ℝ) => k F p.1 p.2 := fun {F} hF => by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ((EuclideanHalfSpace 1 × ℝ) × ℝ) =>
          F p.1 (halfLineCoord p.2.1.1) (p.2.1.2, p.2.2) :=
      hF.contMDiff.comp (contMDiff_fst.prodMk_space ((contMDiff_halfLineCoord.comp
        (contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd))).prodMk_space
          ((contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
            (contMDiff_snd.comp contMDiff_snd))))
    exact ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contDiff_fst.contMDiff.comp h2)).prodMk (contDiff_snd.contMDiff.comp h2)
  set B' : Set ((EuclideanHalfSpace 1 × ℝ) × ℝ) :=
    (fun q : ℝ × (ℝ × ℝ) => ((halfLineMk q.1, q.2.1), q.2.2)) '' B
  have hB' : IsCompact B' := hB.image (((continuous_halfLineMk.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  have hfix : ∀ s, ∀ z ∉ B', k F s z = z := fun s z hz => by
    have h : F s (halfLineCoord z.1.1) (z.1.2, z.2) = (z.1.2, z.2) :=
      hout _ _ _ fun hmem => hz ⟨_, hmem, by simp⟩
    simp [k, h]
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := exists_diffeomorph_family_implant hqi hq
    (hB'.inter_right (isClosed_univ (X := (EuclideanHalfSpace 1 × ℝ) × ℝ))) (k := k F) (l := k G)
    (hksm hF) (hksm hG) (fun s z => by simp [k, hFG]) (fun s z => by simp [k, hGF])
    (fun z => by simp [k, hF0]) (fun s z hz => hfix s z fun h => hz ⟨h, mem_univ _⟩)
  refine ⟨Ξ 1, (o.prod realLine).preserves_of_diffeomorph_family Ξ hΞ (Diffeomorph.ext hΞ0) 1,
    fun u hu w => ?_, fun p hp => ?_⟩
  · have h := hΞq 1 ((halfLineMk u, w.1), w.2)
    rw [hqline, hqline] at h
    simpa [k, halfLineCoord_mk_of_nonneg hu] using h
  · by_cases hr : p ∈ range q
    · obtain ⟨z, rfl⟩ := hr
      rw [hΞq]
      congr 1
      have h : F 1 (halfLineCoord z.1.1) (z.1.2, z.2) = (z.1.2, z.2) := hout _ _ _ fun hmem =>
        hp _ hmem (halfLineCoord_nonneg _) (hqline z).symm
      simp [k, h]
    · exact hΞout 1 p fun ⟨z, _, hz⟩ => hr ⟨z, hz⟩

omit [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] in
/-- **Boxes around the line.** -/
theorem exists_lineBox {C : EuclideanHalfSpace 1 × M → X} (hC : Continuous C) {γ : ℝ → M}
    (hγ : Continuous γ) {O : Set (X × ℝ)} (hO : IsOpen O) {a b : ℝ}
    (h : ∀ u ∈ Icc a b, linePoint C γ u 0 ∈ O) :
    ∃ r > (0 : ℝ), ∀ u ∈ Icc a b, ∀ w : ℝ × ℝ, |w.1| ≤ r → |w.2| ≤ r →
      linePoint C γ u w ∈ O := by
  have hc : Continuous fun p : ℝ × (ℝ × ℝ) => linePoint C γ p.1 p.2 :=
    (hC.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
      (hγ.comp (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := a) (b := b))
    (isCompact_singleton (x := (0 : ℝ × ℝ))) (hO.preimage hc)
    (by rintro ⟨u, w⟩ ⟨hu, rfl⟩; exact h u hu)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  refine ⟨r / 2, half_pos hr, fun u hu w h1 h2 =>
    hUV (show (u, w) ∈ U ×ˢ V from ⟨hU hu, hball ?_⟩)⟩
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact lt_of_le_of_lt (max_le h1 h2) (half_lt_self hr)

/-- **The differential on the line.**  If near the point `(x, 0)` the motion reads as `F` in the
coordinates `(ρ, Y, t)` and `F` fixes the line, its differential acts on the plane parts by the
derivative of `F` along the plane. -/
theorem planePart_mfderiv [IsManifold (𝓡∂ 2) ∞ X] {Φ : X × ℝ → X × ℝ} {ρ Y : X → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {x : X}
    (hΦ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0))
    (hρ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ρ x) (hY : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x)
    (hF : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (hY0 : Y x = 0)
    (hfix : Φ (x, 0) = (x, 0)) (hF0 : ∀ u, F u 0 = 0)
    (hev : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), (Y (Φ z).1, (Φ z).2) = F (ρ z.1) (Y z.1, z.2))
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : HasFDerivAt (F (ρ x)) L 0)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planePart Y x (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0) v) =
      L (planePart Y x v) := by
  set I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  let P : X × ℝ → ℝ × ℝ := fun z => (Y z.1, z.2)
  have hP : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) P (x, 0) (planePart Y x) :=
    have h := hY.hasMFDerivAt.comp (x, (0 : ℝ)) (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) _)
    have h' := hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) ((x, (0 : ℝ)) : X × ℝ)
    ⟨h.1.prodMk h'.1, h.2.prodMk h'.2⟩
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) (P ∘ Φ) (x, 0)
      ((planePart Y x).comp (mfderiv I I Φ (x, 0))) := by
    refine HasMFDerivAt.comp (x, (0 : ℝ)) ?_ hΦ.hasMFDerivAt
    rw [hfix]
    exact hP
  set T : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (ρ x, 0)
  have hT : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) T (ρ x, 0) :=
    (hF.differentiable (by simp) _).hasFDerivAt
  let Q : X × ℝ → ℝ × (ℝ × ℝ) := fun z => (ρ z.1, P z)
  have hQ : HasMFDerivAt I 𝓘(ℝ, ℝ × (ℝ × ℝ)) Q (x, 0)
      (((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ρ x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).prod (planePart Y x)) :=
    have h := hρ.hasMFDerivAt.comp (x, (0 : ℝ)) (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) _)
    ⟨h.1.prodMk hP.1, h.2.prodMk hP.2⟩
  have h2 := (show HasMFDerivAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (Q (x, 0)) T by
    rw [show Q (x, 0) = (ρ x, 0) by simp [Q, P, hY0]]
    exact hT.hasMFDerivAt).comp (x, (0 : ℝ)) hQ
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq hev)
  refine (DFunLike.congr_fun h3 v :).trans ?_
  suffices h : ∀ c : ℝ, T (c, planePart Y x v) = L (planePart Y x v) from h _
  intro c
  have hu : ∀ c : ℝ, T (c, 0) = 0 := fun c => by
    have h4 : HasDerivAt (fun u : ℝ => F u 0) (T ((1 : ℝ), (0 : ℝ × ℝ))) (ρ x) :=
      hT.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ × ℝ))) (ρ x)
        ((hasDerivAt_id (ρ x)).prodMk (hasDerivAt_const (ρ x) (0 : ℝ × ℝ)))
    have h5 : T ((1 : ℝ), (0 : ℝ × ℝ)) = 0 :=
      h4.unique ((hasDerivAt_const (ρ x) (0 : ℝ × ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall hF0))
    rw [show ((c, 0) : ℝ × (ℝ × ℝ)) = c • ((1 : ℝ), (0 : ℝ × ℝ)) by simp, map_smul, h5, smul_zero]
  have hw : ∀ w, T ((0 : ℝ), w) = L w := fun w =>
    DFunLike.congr_fun ((hT.comp (0 : ℝ × ℝ) ((hasFDerivAt_const (ρ x) _).prodMk
      (hasFDerivAt_id _))).unique hL) w
  rw [show (c, planePart Y x v) = ((c, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) + ((0 : ℝ), planePart Y x v) by
    simp, map_add, hu, hw, zero_add]

end DefectTQFT.FRS

end
