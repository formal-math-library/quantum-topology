/-
Isotopic presentations with normal tubes.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Class
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Compare
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Component
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Normal
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.TubesExist
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Moves of normal tubes

When a framed tangle with normal tubes is carried inside a smaller box to another one, a
homeomorphism of space fixed outside the open cube carries the unit tubes of the one to those of
the other: the final stage of the ambient isotopy gives tubes along the second tangle, and the
deformation of the framing compares them with the tubes given there.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsNormalTubes.cobordism_equivalent`
-/

open Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The coordinates of the box of width and height two, seen in the cube. -/
private def cubeMap : (ℝ × ℝ × ℝ) ≃ₜ Space :=
  TangleB.spaceEquiv.toHomeomorph.trans (Homeomorph.addRight !₂[-1, 0, -1])

private theorem boxToCube_two {T : TangleB (g + f) k} (hw : T.width = 2) (hh : T.height = 2)
    (q : ℝ × ℝ × ℝ) : boxToCube T q = cubeMap q := by
  ext i
  fin_cases i <;> simp [boxToCube, cubeMap, hw, hh, sub_eq_add_neg]

private theorem linear_two {T : TangleB (g + f) k} (hw : T.width = 2) (hh : T.height = 2)
    (v : ℝ × ℝ × ℝ) : boxToCubeLinear T v = TangleB.spaceEquiv v := by
  rw [boxToCubeLinear_two hw hh]
  ext i
  fin_cases i <;> simp

/-- A diffeomorphism of the box read in the cube. -/
private theorem exists_conj {H G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : ContDiff ℝ ∞ H)
    (hG : ContDiff ℝ ∞ G) (hl : LeftInverse G H) (hr : Function.RightInverse G H) :
    ∃ Hs : Space ≃ₜ Space, ContDiff ℝ ∞ Hs ∧ (∀ y, Bijective (fderiv ℝ Hs y)) ∧
      (∀ y, Hs y = cubeMap (H (cubeMap.symm y))) ∧ ∀ x v,
      fderiv ℝ Hs (cubeMap x) (TangleB.spaceEquiv v) = TangleB.spaceEquiv (fderiv ℝ H x v) := by
  let Hs : Space ≃ₜ Space := cubeMap.symm.trans
    ((⟨⟨H, G, hl, hr⟩, hH.continuous, hG.continuous⟩ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ).trans cubeMap)
  have hc : ContDiff ℝ ∞ cubeMap := (TangleB.spaceEquiv.contDiff.add contDiff_const :)
  have hc' : ContDiff ℝ ∞ cubeMap.symm :=
    (TangleB.spaceEquiv.symm.contDiff.comp (contDiff_id.add contDiff_const) :)
  have hs : ContDiff ℝ ∞ Hs := hc.comp (hH.comp hc')
  have hs' : ContDiff ℝ ∞ Hs.symm := hc.comp (hG.comp hc')
  refine ⟨Hs, hs, fun y => ?_, fun y => rfl, fun x v => ?_⟩
  · have h1 := (((hs'.differentiable (by simp)) (Hs y)).hasFDerivAt.comp y
      ((hs.differentiable (by simp)) y).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Hs.symm_apply_apply z).symm)
    have h2 := h1.unique (hasFDerivAt_id y)
    have hinj : Injective (fderiv ℝ Hs y) := fun a b e => by
      have ha := DFunLike.congr_fun h2 a
      have hb := DFunLike.congr_fun h2 b
      simp only [ContinuousLinearMap.comp_apply, e] at ha
      exact (ha.symm.trans hb :)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · have hd : ∀ z, HasFDerivAt cubeMap (TangleB.spaceEquiv : ℝ × ℝ × ℝ →L[ℝ] Space) z :=
      fun z => TangleB.spaceEquiv.hasFDerivAt.add_const _
    have h1 := ((hs.differentiable (by simp)) (cubeMap x)).hasFDerivAt.comp x (hd x)
    have h2 : HasFDerivAt (fun z => cubeMap (H z))
        ((TangleB.spaceEquiv : ℝ × ℝ × ℝ →L[ℝ] Space).comp (fderiv ℝ H x)) x :=
      (hd _).comp x ((hH.differentiable (by simp)) x).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      show Hs (cubeMap z) = cubeMap (H z) by
        show cubeMap (H (cubeMap.symm (cubeMap z))) = _
        rw [cubeMap.symm_apply_apply]))) v

/-- The set of the points of the box of width and height two farther than `ρ` from the faces. -/
private def innerBox (ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo ρ (2 - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (2 - ρ))

/-- What is straight and near a face is not in the inner box. -/
private theorem straightEnd_notMem {c ρ t : ℝ} (ht : c * t ≤ ρ) (x : ArcIndex g f × Bool) (w : ℂ) :
    cubeMap.symm (straightEnd c x (t, w)) ∉ innerBox ρ := by
  rintro ⟨-, -, h1, h2⟩
  have e : (cubeMap.symm (straightEnd c x (t, w))).2.2 = straightEnd c x (t, w) 2 + 1 := by
    conv_rhs => rw [← cubeMap.apply_symm_apply (straightEnd c x (t, w))]
    generalize cubeMap.symm (straightEnd c x (t, w)) = q
    simp [cubeMap]
  rw [e, straightEnd_eq] at h1 h2
  cases hT : ArcIndex.isTop x.1 <;> simp [flatEnd, inward, faceHeight, hT] at h1 h2 <;> linarith

/-- A parameter near the ends is read from one of them. -/
private theorem exists_endParam {θ s : ℝ} (hs : s ∈ Icc 0 θ ∪ Icc (1 - θ) 1) (w : ℂ) :
    ∃ (b : Bool) (r : ℝ), r ∈ Icc 0 θ ∧ ((s, w) : ℝ × ℂ) = endParam b (r, w) := by
  rcases hs with hs | hs
  · exact ⟨false, s, hs, rfl⟩
  · exact ⟨true, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [endParam]⟩

variable {S S' : FramedTangleB (g + f) k} {B B' : BottomTopTangle g f}
  {K K' : ArcIndex g f → ℝ × ℂ → Space} {J J' : Fin k → ℝ × ℂ → Space} {c η : ℝ}

namespace IsNormalTubes

/-- Near the ends the tubes of two presentations are the same and outside the inner box. -/
private theorem eq_near_ends (h : IsNormalTubes S B K J c η) (h' : IsNormalTubes S' B' K' J' c η)
    {θ ρ : ℝ} (hθ : θ ≤ η) (hθρ : c * θ ≤ ρ) (a : ArcIndex g f) {s : ℝ}
    (hs : s ∈ Icc 0 θ ∪ Icc (1 - θ) 1) {w : ℂ} (hw : ‖w‖ ≤ 3 / 2) :
    K a (s, w) = K' a (s, w) ∧ cubeMap.symm (K a (s, w)) ∉ innerBox ρ := by
  obtain ⟨b, r, hr, e⟩ := exists_endParam hs w
  rw [e, h.straight a b r w ⟨hr.1, hr.2.trans hθ⟩ hw, h'.straight a b r w ⟨hr.1, hr.2.trans hθ⟩ hw]
  exact ⟨rfl, straightEnd_notMem ((mul_le_mul_of_nonneg_left hr.2 h.speed_pos.le).trans hθρ) _ _⟩

/-- The cores are the arcs, in the coordinates of the box. -/
private theorem symm_core (h : IsSoftTubes S B K J) (a : ArcIndex g f) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : cubeMap.symm (K a (s, 0)) = S.arc (finSumFinEquiv a) s := by
  rw [(h.arc_core a s hs).2.1]
  simp only [boxToCube_two h.width h.height, cubeMap.symm_apply_apply]

/-- The component on which the stage of an ambient isotopy puts a component, and the change of
parameter. -/
private theorem exists_matching (h : IsNormalTubes S B K J c η)
    (h' : IsNormalTubes S' B' K' J' c η) {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : 0 < θ) (hθη : θ ≤ η) (hθρ : c * θ ≤ ρ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H)
    (off : ∀ u x, x ∉ innerBox ρ → H u x = x)
    (img : TangleB.pushPair (H 1) '' S.orientedCarrier = S'.orientedCarrier) :
    ∃ (τ : Equiv.Perm (Fin k)) (φ : ArcIndex g f → ℝ → ℝ) (ψ : Fin k → ℝ → ℝ),
      (∀ a, TangleB.IsIncrDiffeo (φ a) ∧ φ a 0 = 0 ∧ φ a 1 = 1 ∧
        (∀ t ∈ Icc 0 θ ∪ Icc (1 - θ) 1, φ a t = t) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          H 1 (S.arc (finSumFinEquiv a) t) = S'.arc (finSumFinEquiv a) (φ a t)) ∧
      ∀ j, TangleB.IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
        ∀ t, H 1 (S.circle (τ j) t) = S'.circle j (ψ j t) := by
  have hw := h.soft.width
  have hh := h.soft.height
  have hB : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox S.width S.height) H := by
    refine hH.of_fixed_off off ?_
    rw [TangleB.interior_closedBox, hw, hh]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨σ, τ, φ, ψ, -, -, hA, hC⟩ := TangleB.isReparam_of_orientedCarrier_eq
    (T := S'.toTangleB) (T' := S.toTangleB.stageImage H hB 1)
    (h'.soft.width.trans hw.symm) (h'.soft.height.trans hh.symm)
    ((TangleB.orientedCarrier_stageImage S.toTangleB H hB 1).trans img).symm
  have hz : ∀ a : ArcIndex g f, ∀ s ∈ Icc 0 θ ∪ Icc (1 - θ) 1,
      S.arc (finSumFinEquiv a) s = S'.arc (finSumFinEquiv a) s ∧
        H 1 (S.arc (finSumFinEquiv a) s) = S.arc (finSumFinEquiv a) s := by
    intro a s hs
    have hθ4 := hθη.trans h.length_le
    have h01 : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with hs | hs <;> constructor <;> linarith [hs.1, hs.2]
    obtain ⟨e, hn⟩ := eq_near_ends h h' hθη hθρ a hs (w := 0) (by norm_num)
    rw [symm_core h.soft a h01] at hn
    refine ⟨?_, off 1 _ hn⟩
    rw [← symm_core h.soft a h01, e, symm_core h'.soft a h01]
  have hσ : ∀ i, σ i = i := fun i => by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨a', ha'⟩ := finSumFinEquiv.surjective (σ (finSumFinEquiv a))
    have e : H 1 (S.arc (σ (finSumFinEquiv a)) 0) =
        S'.arc (finSumFinEquiv a) (φ (finSumFinEquiv a) 0) :=
      (hA _).2.2.2 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨e1, e2⟩ := hz a' 0 (Or.inl (left_mem_Icc.2 hθ.le))
    rw [ha'] at e1 e2
    rw [e2, e1, (hA _).2.1] at e
    exact (S'.arc_injective _ _ 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) e).1
  refine ⟨τ, fun a => φ (finSumFinEquiv a), ψ, fun a => ?_,
    fun j => ⟨(hC j).1, (hC j).2.1, fun t => (hC j).2.2 t⟩⟩
  obtain ⟨hd, h0, h1, he⟩ := hA (finSumFinEquiv a)
  rw [hσ] at he
  refine ⟨hd, h0, h1, fun t ht => ?_, he⟩
  have h01 : t ∈ Icc (0 : ℝ) 1 := by
    have hθ4 := hθη.trans h.length_le
    rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
  obtain ⟨e1, e2⟩ := hz a t ht
  have e : H 1 (S.arc (finSumFinEquiv a) t) = _ := he t h01
  rw [e2, e1] at e
  exact (S'.arc_injective _ _ t h01 _ (hd.mem_Icc h0 h1 h01) e).2.symm

end IsNormalTubes

/-- At each point of an arc the framing vector is unique. -/
private theorem eq_arcFrame_of_mem_framing {a c : ℕ} (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) {i : Fin a} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : q.1 = T.arc i t) : q.2 = T.arcFrame i t := by
  rcases hq with ⟨i', s, hs, rfl⟩ | ⟨j, s, rfl⟩
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i' i s hs t ht h
    rfl
  · exact absurd h.symm (T.arc_ne_circle i j t ht s)

/-- Periodic tubes have periodic differentials along the cores. -/
private theorem fderiv_add_one {ι : Type*} {F : ι → ℝ × ℂ → Space} {T : ι → Set ℝ}
    (h : IsPeriodicTubes F T 2) (i : ι) {t : ℝ} (ht : t ∈ T i) :
    fderiv ℝ (F i) (t + 1, 0) = fderiv ℝ (F i) (t, 0) := by
  have he : (fun p : ℝ × ℂ => F i (p + (1, 0))) =ᶠ[𝓝 (t, 0)] F i := by
    filter_upwards [((h.isOpen i).prod isOpen_ball).mem_nhds
      (show ((t, 0) : ℝ × ℂ) ∈ T i ×ˢ ball (0 : ℂ) 2 from ⟨ht, mem_ball_self two_pos⟩)] with p hp
    rw [← h.periodic i p hp]
    congr 1
    ext <;> simp
  rw [← he.fderiv_eq, fderiv_comp_add_right]
  simp

/-- The isometry of the discs under which a component is read. -/
private def discIsometry (r : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if r then Complex.conjLIE else LinearIsometryEquiv.refl ℝ ℂ

private theorem discIsometry_apply (r : Bool) (w : ℂ) : discIsometry r w = reflectIf r w := by
  cases r <;> simp [discIsometry, reflectIf]

/-- **Normal tubes along tangles carried to one another inside the box give one cobordism.** -/
theorem IsNormalTubes.cobordism_equivalent (h : IsNormalTubes S B K J c η)
    (h' : IsNormalTubes S' B' K' J' c η) (hiso : S.IsInnerIsotopic S') {M M' : Cobordism g f}
    (hM : B.Presents M) (hM' : B'.Presents M') : M.Equivalent M' := by
  classical
  have hw := h.soft.width
  have hh := h.soft.height
  have hw' := h'.soft.width
  have hh' := h'.soft.height
  obtain ⟨-, -, H, V, ρ, hρ, hH, hV, hoff, img, hnt, hV0, hV1⟩ := hiso
  rw [hw, hh] at hoff
  obtain ⟨⟨G, hG, hGl, hGr⟩, -⟩ := hH.2.2 1
  have hHc : ContDiff ℝ ∞ (H 1) := hH.1.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Hs, hHs, hHsb, hHsa, hHsd⟩ := exists_conj hHc hG hGl hGr
  set θ := min η (ρ / c)
  have hθ : 0 < θ := lt_min h.length_pos (div_pos hρ h.speed_pos)
  have hθη : θ ≤ η := min_le_left _ _
  have hθ4 : θ ≤ 1 / 4 := hθη.trans h.length_le
  have hθρ : c * θ ≤ ρ := by
    rw [mul_comm, ← le_div_iff₀ h.speed_pos]
    exact min_le_right _ _
  obtain ⟨τ, φ, ψ, hφ, hψ⟩ := exists_matching h h' hρ hθ hθη hθρ hH
    (fun u x hx => (hoff u x hx).1) img
  choose φe hφe hφe1 hφef hφeid using fun a =>
    exists_periodic_extension (hφ a).1 (hφ a).2.1 hθ hθ4 (hφ a).2.2.2.1
  let Aarc : Set ℝ := {t | ‖(t : AddCircle (1 : ℝ))‖ < θ}
  have hAo : IsOpen Aarc :=
    isOpen_lt (continuous_norm.comp (AddCircle.continuous_mk' 1)) continuous_const
  have hA1 : ∀ t, t + 1 ∈ Aarc ↔ t ∈ Aarc := fun t => by
    simp [Aarc]
  have hTA : (range ((↑) : ℤ → ℝ))ᶜᶜ ⊆ Aarc := fun t ht => by
    obtain ⟨n, rfl⟩ := not_not.1 ht
    simpa [Aarc, UnitAddCircle.norm_eq] using hθ
  have hzone : ∀ t ∈ Aarc, Int.fract t ∈ Icc 0 θ ∪ Icc (1 - θ) 1 := fun t ht =>
    (fract_lt_of_norm_lt ht).imp (fun h => ⟨Int.fract_nonneg t, h.le⟩)
      fun h => ⟨h.le, (Int.fract_lt_one t).le⟩
  let U : ℝ × Space → Space := fun p => TangleB.spaceEquiv (V (p.1, cubeMap.symm p.2))
  have hU : Continuous U := TangleB.spaceEquiv.continuous.comp (hV.continuous.comp
    (continuous_fst.prodMk (cubeMap.symm.continuous.comp continuous_snd)))
  have hpt : ∀ x, Hs (cubeMap x) = cubeMap (H 1 x) := fun x => by
    rw [hHsa, cubeMap.symm_apply_apply]
  -- the deformation at one point
  have hpush : ∀ {x v : ℝ × ℝ × ℝ}, (x, v) ∈ S.framing →
      ∀ {y d : ℝ × ℝ × ℝ}, H 1 x = y → (y, d) ∈ S'.orientedCarrier →
      (∀ s, ∀ r : ℝ, fderiv ℝ Hs (cubeMap x) (TangleB.spaceEquiv v) + U (s, cubeMap y) ≠
        r • TangleB.spaceEquiv d) ∧ U (0, cubeMap y) = 0 ∧
      (y, fderiv ℝ (H 1) x v + V (1, y)) ∈ S'.framing := by
    intro x v hxv y d hy hd
    have hq : TangleB.pushPair (H 1) (x, v) ∈ TangleB.pushPair (H 1) '' S.framing :=
      mem_image_of_mem _ hxv
    refine ⟨fun s r e => hnt s _ hd _ hq hy.symm r (TangleB.spaceEquiv.injective ?_), ?_, ?_⟩
    · rw [map_add, map_smul, ← e, hHsd]
      simp [U, TangleB.pushPair]
    · have := hV0 _ hq
      simp only [TangleB.pushPair, hy] at this
      simp [U, this]
    · rw [← hV1]
      exact ⟨_, hq, by simp [TangleB.pushPair, hy]⟩
  -- the two families
  let π : ArcIndex g f ⊕ Fin k → ArcIndex g f ⊕ Fin k := Sum.map id τ
  have hπT : ∀ i, tubeTimes (π i) = tubeTimes i := fun i => by cases i <;> rfl
  let F₀ : ArcIndex g f ⊕ Fin k → ℝ × ℂ → Space := fun i p => Hs (tubeFamily K J (π i) p)
  have hper' := h'.soft.isPeriodicTubes
  -- the arcs
  have harc : ∀ a, (∀ t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k),
        ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (F₀ (.inl a)) p) ∧
      (∀ t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k),
        (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (tubeFamily K' J' (.inl a)) p) ∧
          Bijective (fderiv ℝ (tubeFamily K' J' (.inl a)) (t, 0))) ∧
      (∀ t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k), φe a t ∈ (range ((↑) : ℤ → ℝ))ᶜ ∧
        F₀ (.inl a) (t, 0) = tubeFamily K' J' (.inl a) (φe a t, 0)) ∧
      (∀ t ∈ Aarc ∩ (range ((↑) : ℤ → ℝ))ᶜ, ∀ w : ℂ, ‖w‖ < 3 / 2 →
        F₀ (.inl a) (t, w) = tubeFamily K' J' (.inl a) (t, w)) ∧
      (∀ t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k),
        0 < frameDet (fderiv ℝ (F₀ (.inl a)) (t, 0))
          (fderiv ℝ (tubeFamily K' J' (.inl a)) (φe a t, 0))) ∧
      ∃ Z : ℝ → ℝ → ℂ, ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
        (∀ u t, u ∈ Icc (0 : ℝ) 1 → Z u t ≠ 0) ∧ (∀ u, Periodic (Z u) 1) ∧
        (∀ t, ∃ c : ℝ, 0 < c ∧ Z 0 t = c) ∧
        (∀ t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k), ∃ c : ℝ, 0 < c ∧ Z 1 t =
          c • ((fderiv ℝ (tubeFamily K' J' (.inl a)) (φe a t, 0)).inverse
            (fderiv ℝ (F₀ (.inl a)) (t, 0) (0, 1))).2) ∧
        ∀ t ∈ Aarc, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ Z u t = c := by
    intro a
    set i := finSumFinEquiv a
    set T : Set ℝ := (range ((↑) : ℤ → ℝ))ᶜ
    obtain ⟨hK, hKD⟩ := IsCoreAlong.fract (h.soft.arc_core a)
    obtain ⟨hK', hK'D⟩ := IsCoreAlong.fract (h'.soft.arc_core a)
    have hKb : ∀ t ∈ T, Bijective (fderiv ℝ (fun p : ℝ × ℂ => K a (Int.fract p.1, p.2)) (t, 0)) :=
      fun t ht => hKD t ht ▸ h.arc_immersed a _ (Ioo_subset_Icc_self (fract_mem_Ioo ht))
    have hK'b : ∀ t ∈ T, Bijective (fderiv ℝ (fun p : ℝ × ℂ => K' a (Int.fract p.1, p.2)) (t, 0)) :=
      fun t ht => hK'D t ht ▸ h'.arc_immersed a _ (Ioo_subset_Icc_self (fract_mem_Ioo ht))
    have hTo : IsOpen T := isOpen_tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k)
    have hvel : ∀ t ∈ T, deriv (fun s => boxToCube S'.toTangleB (S'.arc i (Int.fract s))) t =
        TangleB.spaceEquiv (deriv (S'.arc i) (Int.fract t)) := fun t ht => by
      rw [(hK'.hasDerivAt hTo ht).deriv, hK'D t ht,
        h'.soft.fderiv_arc a (Ioo_subset_Icc_self (fract_mem_Ioo ht)), linear_two hw' hh']
    have hfr : ∀ t ∈ T, Int.fract (φe a t) = φ a (Int.fract t) ∧ φe a t ∈ T := fun t ht => by
      have hI := (hφ a).1.mem_Ioo (hφ a).2.1 (hφ a).2.2.1 (fract_mem_Ioo ht)
      have e : Int.fract (φe a t) = φ a (Int.fract t) := by
        rw [hφef, Int.fract_intCast_add, Int.fract_eq_self]
        exact ⟨hI.1.le, hI.2⟩
      exact ⟨e, fun ⟨n, hn⟩ => hI.1.ne' (by rw [← e, ← hn, Int.fract_intCast])⟩
    have hmem : ∀ t ∈ T, ∀ s, s = Int.fract t →
        (S'.arc i (φ a s), (1 : ℝ) • deriv (S'.arc i) (φ a s)) ∈ S'.orientedCarrier ∧
          (S.arc i s, S.arcFrame i s) ∈ S.framing ∧ H 1 (S.arc i s) = S'.arc i (φ a s) :=
      fun t ht s hs => by
        have h01 : s ∈ Icc (0 : ℝ) 1 := hs ▸ Ioo_subset_Icc_self (fract_mem_Ioo ht)
        exact ⟨Or.inl ⟨i, _, (hφ a).1.mem_Icc (hφ a).2.1 (hφ a).2.2.1 h01, 1, one_pos, rfl⟩,
          S.mem_framing_arc i h01, (hφ a).2.2.2.2 s h01⟩
    have heq : ∀ t ∈ Aarc ∩ T, ∀ w : ℂ, ‖w‖ < 3 / 2 →
        F₀ (.inl a) (t, w) = tubeFamily K' J' (.inl a) (t, w) := fun t ht w hwn => by
      obtain ⟨e, hn⟩ := eq_near_ends h h' hθη hθρ a (hzone t ht.1) hwn.le
      show Hs (K a (Int.fract t, w)) = K' a (Int.fract t, w)
      rw [hHsa, (hoff 1 _ hn).1, cubeMap.apply_symm_apply, e]
    have hvc : ContinuousOn
        (fun t => boxToCubeLinear S.toTangleB (S.arcFrame i (Int.fract t))) T := by
      simp only [linear_two hw hh]
      exact TangleB.spaceEquiv.continuous.comp_continuousOn
        ((S.arcFrame_contDiff i).continuous.comp_continuousOn
          fun t ht => (continuousAt_fract fun e => ht ⟨_, e.symm⟩).continuousWithinAt)
    obtain ⟨hd, hdc, hdne, hZ⟩ := exists_component hTo hAo hTA
      (mem_tubeTimes_add_one (Sum.inl a : ArcIndex g f ⊕ Fin k)) hK hKb hK' hK'b
      (fun t ht => fderiv_add_one hper' (.inl a) ht)
      hvc
      (fun t _ => by simp only [Int.fract_add_one]) (fun t _ => by simp only [Int.fract_add_one])
      (fun t _ => by simp only [Int.fract_add_one]) (hφe a) (hφe1 a) (fun t ht => (hfr t ht).2)
      hHs hHsb
      (fun t ht => by
        rw [(hfr t ht).1, boxToCube_two hw hh, boxToCube_two hw' hh', hpt,
          (hmem t ht _ rfl).2.2])
      hU
      (fun t ht => by
        obtain ⟨hd', hf, he⟩ := hmem t ht _ rfl
        rw [(hfr t ht).1, boxToCube_two hw hh, boxToCube_two hw' hh', linear_two hw hh,
          linear_two hw' hh', hHsd, ← eq_arcFrame_of_mem_framing S' (hpush hf he hd').2.2
            ((hφ a).1.mem_Icc (hφ a).2.1 (hφ a).2.2.1 (Ioo_subset_Icc_self (fract_mem_Ioo ht)))
            rfl, map_add]
        simp [U, i])
      (fun t ht => by
        obtain ⟨hd', hf, he⟩ := hmem t ht _ rfl
        rw [(hfr t ht).1, boxToCube_two hw' hh']
        exact (hpush hf he hd').2.1)
      (fun s t ht r => by
        obtain ⟨hd', hf, he⟩ := hmem t ht _ rfl
        rw [hvel _ (hfr t ht).2, (hfr t ht).1, boxToCube_two hw hh, boxToCube_two hw' hh',
          linear_two hw hh]
        simpa only [one_smul] using (hpush hf he hd').1 s r)
      (fun t ht s => by
        obtain ⟨e, hn⟩ := eq_near_ends h h' hθη hθρ a (hzone t ht.1) (w := 0) (by norm_num)
        rw [e, symm_core h'.soft a (Ioo_subset_Icc_self (fract_mem_Ioo ht.2))] at hn
        rw [(hfr t ht.2).1, (hφ a).2.2.2.1 _ (hzone t ht.1), boxToCube_two hw' hh']
        simp [U, (hoff s _ hn).2])
      (ρ := LinearIsometryEquiv.refl ℝ ℂ) rfl (F := F₀ (.inl a)) fun p => rfl
    refine ⟨hd, fun t ht => ⟨(hK' t ht).1, hK'b t ht⟩, fun t ht => ⟨(hfr t ht).2, ?_⟩, heq,
      fun t ht => ?_, hZ⟩
    · show Hs (K a (Int.fract t, 0)) = K' a (Int.fract (φe a t), 0)
      refine ((congrArg Hs (hK t ht).2.1).trans ?_).trans (hK' _ (hfr t ht).2).2.1.symm
      simp only [(hfr t ht).1, boxToCube_two hw hh, boxToCube_two hw' hh', hpt, (hmem t ht _ rfl).2.2, i]
    · have hm : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
        ⟨(Int.floor_le t).lt_of_ne fun e => ht ⟨_, e⟩, Int.lt_floor_add_one t⟩
      have hsub : Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) ⊆ T := fun s hs => by
        rintro ⟨n, rfl⟩
        have h1 : ⌊t⌋ < n := by exact_mod_cast hs.1
        have h2 : n < ⌊t⌋ + 1 := by exact_mod_cast hs.2
        omega
      have ha₀ : (⌊t⌋ : ℝ) + θ / 2 ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) := ⟨by linarith, by linarith⟩
      have haA : (⌊t⌋ : ℝ) + θ / 2 ∈ Aarc := by
        show ‖_‖ < θ
        rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, Int.fract_intCast_add,
          Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
        exact (min_le_left _ _).trans_lt (by linarith)
      refine pos_of_isPreconnected isPreconnected_Ioo (hdc.mono hsub)
        (fun s hs => hdne s (hsub hs)) ha₀ ?_ hm
      have he : F₀ (.inl a) =ᶠ[𝓝 ((⌊t⌋ : ℝ) + θ / 2, (0 : ℂ))] tubeFamily K' J' (.inl a) := by
        filter_upwards [((hAo.inter hTo).prod isOpen_ball).mem_nhds
          (show ((⌊t⌋ : ℝ) + θ / 2, (0 : ℂ)) ∈ (Aarc ∩ T) ×ˢ ball (0 : ℂ) (3 / 2) from
            ⟨⟨haA, hsub ha₀⟩, mem_ball_self (by norm_num)⟩)] with p hp
        exact heq p.1 hp.1 p.2 (mem_ball_zero_iff.1 hp.2)
      rw [hφeid a _ haA, he.fderiv_eq]
      refine (frameDet_self ?_).symm ▸ one_pos
      exact hK'b _ (hsub ha₀)
  -- the circles
  have hcirc : ∀ j, ∃ r : Bool,
      (∀ t, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ),
        ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry r q.2)) p) ∧
      (∀ t, F₀ (.inr j) (t, 0) = J' j (ψ j t, 0)) ∧
      (∀ t, 0 < frameDet (fderiv ℝ (fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry r q.2)) (t, 0))
        (fderiv ℝ (J' j) (ψ j t, 0))) ∧
      ∃ Z : ℝ → ℝ → ℂ, ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
        (∀ u t, u ∈ Icc (0 : ℝ) 1 → Z u t ≠ 0) ∧ (∀ u, Periodic (Z u) 1) ∧
        (∀ t, ∃ c : ℝ, 0 < c ∧ Z 0 t = c) ∧
        ∀ t, ∃ c : ℝ, 0 < c ∧ Z 1 t = c • ((fderiv ℝ (J' j) (ψ j t, 0)).inverse
          (fderiv ℝ (fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry r q.2)) (t, 0) (0, 1))).2 := by
    intro j
    have hmem : ∀ t, (S'.circle j (ψ j t), (1 : ℝ) • deriv (S'.circle j) (ψ j t)) ∈
        S'.orientedCarrier := fun t => Or.inr ⟨j, _, 1, one_pos, rfl⟩
    have hvel : ∀ t, deriv (fun s => boxToCube S'.toTangleB (S'.circle j s)) t =
        TangleB.spaceEquiv (deriv (S'.circle j) t) := fun t => by
      rw [(hasDerivAt_boxToCube ((S'.circle_contDiff j).differentiable (by simp) t)).deriv,
        linear_two hw' hh']
    have hvc : ContinuousOn
        (fun t => boxToCubeLinear S.toTangleB (S.circleFrame (τ j) t)) univ := by
      simp only [linear_two hw hh]
      exact (TangleB.spaceEquiv.continuous.comp
        (S.circleFrame_contDiff (τ j)).continuous).continuousOn
    have key := fun r : Bool => exists_component (A := (∅ : Set ℝ)) isOpen_univ isOpen_empty
      (by simp) (fun _ => Iff.rfl) (h.soft.circle_core (τ j))
      (fun t _ => h.circle_immersed (τ j) t) (h'.soft.circle_core j)
      (fun t _ => h'.circle_immersed j t) (fun t _ => fderiv_add_one hper' (.inr j) (mem_univ t))
      hvc
      (fun t _ => by simp only [S.circle_periodic (τ j) t])
      (fun t _ => by simp only [S.circleFrame_periodic (τ j) t])
      (fun t _ => by simp only [S'.circle_periodic j t]) (hψ j).1 (hψ j).2.1 (fun _ _ => trivial)
      hHs hHsb
      (fun t _ => by rw [boxToCube_two hw hh, boxToCube_two hw' hh', hpt, (hψ j).2.2])
      hU
      (fun t _ => by
        rw [boxToCube_two hw hh, boxToCube_two hw' hh', linear_two hw hh, linear_two hw' hh',
          hHsd, ← S'.eq_circleFrame_of_mem_framing
            (hpush (S.mem_framing_circle (τ j) t) ((hψ j).2.2 t) (hmem t)).2.2 rfl, map_add]
        simp [U])
      (fun t _ => by
        rw [boxToCube_two hw' hh']
        exact (hpush (S.mem_framing_circle (τ j) t) ((hψ j).2.2 t) (hmem t)).2.1)
      (fun s t _ q => by
        rw [hvel, boxToCube_two hw hh, boxToCube_two hw' hh', linear_two hw hh]
        simpa only [one_smul] using
          (hpush (S.mem_framing_circle (τ j) t) ((hψ j).2.2 t) (hmem t)).1 s q)
      (fun t ht _ => absurd ht.1 (notMem_empty t))
      (ρ := discIsometry r) (by cases r <;> simp [discIsometry])
      (F := fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry r q.2)) fun p => rfl
    have hdiff : DifferentiableAt ℝ (F₀ (.inr j)) (0, 0) :=
      ((hHs.differentiable (by simp)) _).comp _
        ((h.soft.circle_core (τ j) 0 trivial).1.self_of_nhds.differentiableAt (by simp))
    obtain ⟨r, hr⟩ : ∃ r : Bool, 0 < frameDet
        (fderiv ℝ (fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry r q.2)) (0, 0))
        (fderiv ℝ (J' j) (ψ j 0, 0)) := by
      rcases lt_or_gt_of_ne ((key false).2.2.1 0 trivial) with hlt | hgt
      · refine ⟨true, ?_⟩
        rw [fderiv_comp_reflect _ hdiff,
          show ((discIsometry true).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) =
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) from rfl, frameDet_comp_conj]
        have e : (fun q : ℝ × ℂ => F₀ (.inr j) (q.1, discIsometry false q.2)) = F₀ (.inr j) := rfl
        rw [e] at hlt
        linarith
      · exact ⟨false, hgt⟩
    obtain ⟨hd, hdc, hdne, Z, hZ, hZ0, hZp, hZs, hZe, -⟩ := key r
    exact ⟨r, fun t => hd t trivial,
      fun t => by
        show Hs (J (τ j) (t, 0)) = _
        rw [(h.soft.circle_core (τ j) t trivial).2.1, (h'.soft.circle_core j _ trivial).2.1]
        simp only [boxToCube_two hw hh, boxToCube_two hw' hh', hpt, (hψ j).2.2],
      fun t => pos_of_isPreconnected isPreconnected_univ hdc (fun s _ => hdne s trivial) trivial hr
        trivial,
      Z, hZ, hZ0, hZp, hZs, fun t => hZe t trivial⟩
  choose ha₁ ha₂ ha₃ ha₄ ha₅ Za hZa hZa0 hZap hZas hZae hZaA using harc
  choose r hc₁ hc₂ hc₃ Zc hZc hZc0 hZcp hZcs hZce using hcirc
  let ρI : ArcIndex g f ⊕ Fin k → ℂ ≃ₗᵢ[ℝ] ℂ :=
    Sum.elim (fun _ => LinearIsometryEquiv.refl ℝ ℂ) fun j => discIsometry (r j)
  let κ : ℝ → ℝ := fun t => max 0 (min 1 (2 - 4 * ‖(t : AddCircle (1 : ℝ))‖ / θ))
  obtain ⟨Θ, hΘfix, hΘ⟩ := (h.soft.isPeriodicTubes.transform Hs
      (Sum.map_injective.2 ⟨injective_id, τ.injective⟩) hπT ρI).exists_homeomorph_compare hper'
    (A := Sum.elim (fun _ => Aarc) fun _ => ∅)
    (κ := Sum.elim (fun _ => κ) fun _ _ => 0)
    (φ := Sum.elim φe ψ) (Z := Sum.elim Za Zc)
    (fun i => by cases i; exacts [hAo, isOpen_empty])
    (fun i t => by cases i; exacts [hA1 t, Iff.rfl])
    (fun i => by cases i; exacts [hTA, by simp [tubeTimes]])
    (fun i => by
      cases i
      · exact continuous_const.max (continuous_const.min (continuous_const.sub
          ((continuous_const.mul (continuous_norm.comp (AddCircle.continuous_mk' 1))).div_const θ)))
      · exact continuous_const)
    (fun i t => by
      cases i
      · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · exact ⟨le_rfl, zero_le_one⟩)
    (fun i t => by cases i <;> simp [κ])
    (fun i => by
      cases i
      · refine fun t ht => mem_interior.2 ⟨{s | ‖(s : AddCircle (1 : ℝ))‖ < θ / 4}, fun s hs => ?_,
          isOpen_lt (continuous_norm.comp (AddCircle.continuous_mk' 1)) continuous_const, ?_⟩
        · have h1 : 4 * ‖(s : AddCircle (1 : ℝ))‖ / θ ≤ 1 := by
            rw [div_le_one hθ]
            linarith [show ‖(s : AddCircle (1 : ℝ))‖ < θ / 4 from hs]
          show κ s = 1
          simp only [κ]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        · obtain ⟨n, rfl⟩ := not_not.1 ht
          simpa [UnitAddCircle.norm_eq] using div_pos hθ (by norm_num : (0 : ℝ) < 4)
      · simp [tubeTimes])
    (fun i t ht => by
      cases i
      · have h1 : θ ≤ ‖(t : AddCircle (1 : ℝ))‖ := not_lt.1 ht
        have h4 : 2 ≤ 4 * ‖(t : AddCircle (1 : ℝ))‖ / θ := by
          rw [le_div_iff₀ hθ]; linarith
        show κ t = 0
        simp only [κ]
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      · rfl)
    (fun i t ht w hwn => by
      cases i with
      | inl a => exact ha₄ a t ht w hwn
      | inr j => exact absurd ht.1 (notMem_empty t))
    (fun i t ht => by cases i with | inl a => exact ha₁ a t ht | inr j => exact hc₁ j t)
    (fun i t ht => by
      cases i with
      | inl a => exact ha₂ a t ht
      | inr j => exact ⟨(h'.soft.circle_core j t trivial).1, h'.circle_immersed j t⟩)
    (fun i => by cases i; exacts [hφe _, (hψ _).1])
    (fun i => by cases i; exacts [hφe1 _, (hψ _).2.1])
    (fun i t ht => by
      cases i with
      | inl a => exact hφeid a t ht
      | inr j => exact absurd ht (notMem_empty t))
    (fun i t ht => by cases i; exacts [(ha₃ _ t ht).1, trivial])
    (fun i t ht => by
      cases i with
      | inl a => exact (ha₃ a t ht).2
      | inr j =>
        show F₀ (.inr j) (t, discIsometry (r j) 0) = _
        rw [map_zero]
        exact hc₂ j t)
    (fun i t ht => by cases i; exacts [ha₅ _ t ht, hc₃ _ t])
    (fun i => by cases i; exacts [hZa _, hZc _])
    (fun i => by cases i; exacts [hZa0 _, hZc0 _])
    (fun i => by cases i; exacts [hZap _, hZcp _])
    (fun i => by cases i; exacts [hZas _, hZcs _])
    (fun i t ht => by cases i; exacts [hZae _ t ht, hZce _ t])
    (fun i t ht => by
      cases i with
      | inl a => exact hZaA a t ht
      | inr j => exact absurd ht (notMem_empty t))
  -- what is outside the open cube stays
  have hHso : ∀ y ∉ openCube, Hs y = y := fun y hy => by
    rw [hHsa, (hoff 1 _ fun hm => hy ?_).1, cubeMap.apply_symm_apply]
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hm
    have hb : cubeMap.symm y ∈ TangleB.openBox S.width S.height := by
      rw [hw, hh]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    simpa [boxToCube_two hw hh] using boxToCube_mem_openCube S.toTangleB hb
  have hΘo : ∀ y ∉ openCube, Θ y = y := fun y hy => hΘfix y fun i p hp => by
    have hp2 : ‖p.2‖ ≤ 2 := (mem_ball_zero_iff.1 hp.2).le
    refine ⟨fun e => hy (e ▸ (IsSoftTubes.homeomorph_mem_openCube hHso).2 ?_),
      fun e => hy (e ▸ h'.soft.tubeFamily_mem_openCube i hp.1 hp2)⟩
    exact h.soft.tubeFamily_mem_openCube (π i) ((hπT i).symm ▸ hp.1) (by simpa using hp2)
  refine h.soft.cobordism_equivalent h'.soft (Hs.trans Θ) (fun y hy => ?_) τ.symm
    (fun j => r (τ.symm j)) (fun a t w ht hwn => ?_) (fun j t w hwn => ?_) hM hM'
  · show Θ (Hs y) = y
    rw [hHso y hy, hΘo y hy]
  · have hw2 : ‖w‖ ≤ 2 := hwn.trans one_le_two
    have hend : ∀ b, Θ (Hs (endPoint a b w : Space)) = (endPoint a b w : Space) := fun b => by
      have hout := (mem_modelSurface_zero.1 (endPoint a b w).2).2
      rw [hHso _ hout, hΘo _ hout]
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      show Θ (Hs (K a (0, w))) = K' a (0, w)
      rw [(h.soft.arc_ends a w hw2).1, (h'.soft.arc_ends a w hw2).1]
      exact hend false
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      show Θ (Hs (K a (1, w))) = K' a (1, w)
      rw [(h.soft.arc_ends a w hw2).2, (h'.soft.arc_ends a w hw2).2]
      exact hend true
    have hf : Int.fract t = t := Int.fract_eq_self.2 ⟨h0.le, h1⟩
    have hT : t ∈ tubeTimes (Sum.inl a : ArcIndex g f ⊕ Fin k) := fun ⟨n, hn⟩ => by
      rw [← hn, Int.fract_intCast] at hf
      linarith [hn]
    have e := hΘ (.inl a) (t, w) ⟨hT, mem_closedBall_zero_iff.2 hwn⟩
    simpa [ρI, π, tubeFamily, hf] using e
  · have e := hΘ (.inr (τ.symm j)) (t, reflectIf (r (τ.symm j)) w)
      ⟨trivial, mem_closedBall_zero_iff.2 ((norm_reflectIf _ w).trans_le hwn)⟩
    simpa [ρI, π, tubeFamily, discIsometry_apply, reflectIf_reflectIf] using e

end FiniteTypeFoundations.RelativeKirby

end
