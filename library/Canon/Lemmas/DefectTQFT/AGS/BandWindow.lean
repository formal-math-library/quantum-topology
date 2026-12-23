import Canon.Lemmas.DefectTQFT.AGS.BandCoordinates
import Canon.Lemmas.DefectTQFT.AGS.BandLoops
import Canon.Lemmas.DefectTQFT.AGS.PlaneLoop
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PeripheralAroundChart
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The window of a band and pushes inside embedded planes

The window of a band is the plane around the point `(1, 1)` that reaches the core in one segment.
The small circle of the band runs once around the centre of its window, and every simple loop
inside the core runs once around the band.

## Main definitions

* `DefectTQFT.AGS.bandWindow`: the window.

## Main results

* `DefectTQFT.AGS.isLoopAbout_bandRimLoop`
* `DefectTQFT.AGS.eq_bandCoreLoop_or_inv`
* `DefectTQFT.AGS.exists_homeomorph_push_column`, `DefectTQFT.AGS.exists_homeomorph_push_upper`:
  pushes inside a plane.
-/

open Set Function Metric Topology FundamentalGroup
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open BandCoordinates (squeeze abs_squeeze_lt strictMono_squeeze continuous_squeeze)

/-- The squeeze takes every value between `-1` and `1`. -/
theorem exists_squeeze_eq {x : ℝ} (hx : |x| < 1) : ∃ t, squeeze t = x := by
  refine ⟨x / (1 - |x|), ?_⟩
  have h : 0 < 1 - |x| := by linarith
  rw [squeeze, abs_div, abs_of_pos h]
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M]

/-- The window of a band: a plane around the point `(1, 1)`. -/
def bandWindow (Ψ : Circle × ℝ → M) (u : EuclideanSpace ℝ (Fin 2)) : M :=
  Ψ (Circle.exp (3 * squeeze (u 0)), 1 + 2 * squeeze (u 1))

variable {Ψ : Circle × ℝ → M}

omit [TopologicalSpace M] in
theorem bandWindow_zero : bandWindow Ψ 0 = Ψ (1, 1) := by
  simp [bandWindow, BandCoordinates.squeeze_zero]

omit [TopologicalSpace M] in
/-- The window of an injective band is injective. -/
theorem injective_bandWindow (hinj : Injective Ψ) : Injective (bandWindow Ψ) := by
  intro u u' h
  obtain ⟨h0, h1⟩ := Prod.mk.injEq .. ▸ hinj h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
  have hb := abs_lt.1 (abs_squeeze_lt (u 0))
  have hb' := abs_lt.1 (abs_squeeze_lt (u' 0))
  obtain rfl : m = 0 := by
    by_contra hm0
    have hπ := Real.pi_gt_three
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
      nlinarith
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact strictMono_squeeze.injective (by simpa using hm)
  · show u 1 = u' 1
    exact strictMono_squeeze.injective (by linarith)

/-- The window of a band on a surface is an open embedding. -/
theorem isOpenEmbedding_bandWindow (hM : ∀ x : M, Surface.IsPlanarAt x) (hΨ : Continuous Ψ)
    (hinj : Injective Ψ) : IsOpenEmbedding (bandWindow Ψ) := by
  have hc : Continuous (bandWindow Ψ) := by
    have := continuous_squeeze
    exact hΨ.comp (by fun_prop)
  let κ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have h := Surface.isOpenEmbedding_of_injective_of_isPlanarAt hM
    (E := bandWindow Ψ ∘ κ) (hc.comp κ.continuous)
    ((injective_bandWindow hinj).comp κ.injective)
  simpa [Function.comp_def] using h.comp κ.symm.isOpenEmbedding

omit [TopologicalSpace M] in
/-- The points of the band over the arc and the heights of the window lie in the window. -/
theorem mem_range_bandWindow {θ s : ℝ} (hθ : |θ| < 3) (hs : |s - 1| < 2) :
    Ψ (Circle.exp θ, s) ∈ range (bandWindow Ψ) := by
  obtain ⟨a, ha⟩ := exists_squeeze_eq (x := θ / 3) (by
    rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]; linarith)
  obtain ⟨b, hb⟩ := exists_squeeze_eq (x := (s - 1) / 2) (by
    rw [abs_div, abs_two]; linarith)
  exact ⟨!₂[a, b], by simp [bandWindow, ha, hb, mul_div_cancel₀]⟩

theorem squeeze_neg_one : squeeze (-1) = -(1 / 2) := by norm_num [squeeze]

omit [TopologicalSpace M] in
/-- The window meets the core in one line. -/
theorem bandWindow_mem_core (hinj : Injective Ψ) {u : EuclideanSpace ℝ (Fin 2)}
    (h : bandWindow Ψ u ∈ Ψ '' {p | p.2 = 0}) : u 1 = -1 := by
  obtain ⟨p, hp, he⟩ := h
  have h2 := congrArg Prod.snd (hinj he)
  rw [show p.2 = 0 from hp] at h2
  exact strictMono_squeeze.injective (by rw [squeeze_neg_one]; linarith)

/-- **The small circle runs once around the centre of the window.** -/
theorem isLoopAbout_bandRimLoop (hM : ∀ x : M, Surface.IsPlanarAt x) (hΨ : Continuous Ψ)
    (hinj : Injective Ψ) :
    IsLoopAbout (bandWindow Ψ) (fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hΨ hinj))) := by
  let A : I → ℝ := fun t => 2 * Real.pi * t
  let a : I → ℝ := fun t => Real.sin (A t) / 3 / (1 - |Real.sin (A t) / 3|)
  let b : I → ℝ := fun t => -Real.cos (A t) / 2 / (1 - |-Real.cos (A t) / 2|)
  have hda : ∀ t, 0 < 1 - |Real.sin (A t) / 3| := fun t => by
    rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith [Real.abs_sin_le_one (A t)]
  have hdb : ∀ t, 0 < 1 - |-Real.cos (A t) / 2| := fun t => by
    rw [abs_div, abs_two, abs_neg]
    linarith [Real.abs_cos_le_one (A t)]
  have hinv : ∀ x : ℝ, 0 < 1 - |x| → squeeze (x / (1 - |x|)) = x := fun x h => by
    rw [squeeze, abs_div, abs_of_pos h]
    field_simp
    ring
  have hne : ∀ t, (!₂[a t, b t] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t h => by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp [a, b, (hda t).ne', (hdb t).ne'] at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq (A t)]
  let u : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} :=
    planeCircle 1 one_pos (Circle.exp (-(Real.pi / 2)))
  have hu : (u : EuclideanSpace ℝ (Fin 2)) = !₂[0, -1] := by
    show (1 : ℝ) • Surface.circlePlane _ = _
    simp [Surface.circlePlane, Circle.coe_exp]
  have hend : ∀ t : I, Real.sin (A t) = 0 → Real.cos (A t) = 1 →
      (⟨!₂[a t, b t], hne t⟩ : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) = u :=
    fun t h h' => Subtype.ext (by simp [hu, a, b, h, h']; norm_num)
  have hca : Continuous a := Continuous.div (by fun_prop) (by fun_prop) fun t => (hda t).ne'
  have hcb : Continuous b := Continuous.div (by fun_prop) (by fun_prop) fun t => (hdb t).ne'
  let L : Path u u :=
    { toFun := fun t => ⟨!₂[a t, b t], hne t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := hend 0 (by simp [A]) (by simp [A])
      target' := hend 1 (by simp [A]) (by simp [A]) }
  let K : Path u u :=
    { toFun := fun t => planeCircle 1 one_pos (Circle.exp (-(Real.pi / 2) + A t))
      continuous_toFun := (planeCircle 1 one_pos).continuous.comp (by fun_prop)
      source' := by simp [u, A]
      target' := by simp [u, A, Circle.exp_add] }
  have hLK : L.Homotopic K := by
    refine Path.homotopic_of_segment_ne_zero _ _ fun t s h => ?_
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp [L, K, planeCircle, Surface.circlePlane, Circle.coe_exp, Complex.exp_re,
      Complex.exp_im] at h0 h1
    set k₁ := 1 / 3 / (1 - |Real.sin (A t) / 3|) with hk₁
    set k₂ := 1 / 2 / (1 - |-Real.cos (A t) / 2|) with hk₂
    have e1 : a t = k₁ * Real.sin (A t) := by simp only [a, hk₁]; ring
    have e2 : b t = -(k₂ * Real.cos (A t)) := by simp only [b, hk₂]; ring
    rw [e1] at h0
    rw [e2] at h1
    have p1 : 0 < k₁ := div_pos (by norm_num) (hda t)
    have p2 : 0 < k₂ := div_pos (by norm_num) (hdb t)
    have q : ∀ k : ℝ, 0 < k → (1 - (s : ℝ)) * k + s ≠ 0 := fun k hk e => by
      rcases s.2.1.lt_or_eq with hs | hs
      · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) hk.le]
      · rw [← hs] at e; linarith
    have z0 : Real.sin (A t) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (q k₁ p1)
      linarith
    have z1 : Real.cos (A t) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (q k₂ p2)
      linarith
    nlinarith [Real.sin_sq_add_cos_sq (A t)]
  refine IsLoopAbout.of_path (isOpenEmbedding_bandWindow hM hΨ hinj) bandWindow_zero L ?_ _
    fun t => ?_
  · rw [Path.Homotopic.Quotient.eq.2 hLK]
    refine planeWinding_mk K (-(Real.pi / 2)) fun t => planeTurn_of_eq_smul one_pos ?_
    rfl
  · show Ψ _ = bandWindow Ψ !₂[a t, b t]
    simp [bandWindow, a, b, A, hinv _ (hda t), hinv _ (hdb t)]
    ring_nf

/-- A loop that does not return before its end is an injective circle. -/
theorem exists_circleMap_of_injOn {X : Type*} [TopologicalSpace X] {x : X} (l : Path x x)
    (hl : InjOn l (Ico 0 1)) : ∃ η : C(Circle, X), Injective η ∧
      ∀ t : I, η (Circle.exp (2 * Real.pi * t)) = l t := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let φ : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let F : AddCircle (1 : ℝ) → X := AddCircle.liftIco 1 0 l.extend
  have hF : Continuous F := AddCircle.liftIco_zero_continuous (by simp)
    l.continuous_extend.continuousOn
  have hFI : ∀ t : I, F ((t : ℝ) : AddCircle (1 : ℝ)) = l t := by
    intro t
    rcases t.2.2.lt_or_eq with h | h
    · rw [show F _ = _ from AddCircle.liftIco_zero_coe_apply ⟨t.2.1, h⟩, Path.extend_apply]
    · have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
        rw [h, AddCircle.coe_period]
        rfl
      rw [← h0, show F _ = _ from AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩,
        show t = 1 from Subtype.ext h]
      simp
  have hφ : ∀ r : ℝ, φ r = Circle.exp (2 * Real.pi * r) := fun r => by
    simp [φ, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  refine ⟨⟨F ∘ φ.symm, hF.comp φ.symm.continuous⟩, ?_, fun t => ?_⟩
  · intro z z' h
    refine φ.symm.injective ?_
    obtain ⟨r, hr, e⟩ := AddCircle.eq_coe_Ico (φ.symm z)
    obtain ⟨r', hr', e'⟩ := AddCircle.eq_coe_Ico (φ.symm z')
    simp only [ContinuousMap.coe_mk, comp_apply, ← e, ← e'] at h
    rw [show F _ = _ from AddCircle.liftIco_zero_coe_apply hr,
      show F _ = _ from AddCircle.liftIco_zero_coe_apply hr',
      Path.extend_apply _ ⟨hr.1, hr.2.le⟩, Path.extend_apply _ ⟨hr'.1, hr'.2.le⟩] at h
    have := hl (show (⟨r, hr.1, hr.2.le⟩ : I) ∈ Ico 0 1 from ⟨hr.1, hr.2⟩)
      (show (⟨r', hr'.1, hr'.2.le⟩ : I) ∈ Ico 0 1 from ⟨hr'.1, hr'.2⟩) h
    rw [← e, ← e', show r = r' from congrArg Subtype.val this]
  · show F (φ.symm _) = _
    rw [← hφ, Homeomorph.symm_apply_apply, hFI]

/-- **A simple loop inside the core runs once around the band.** -/
theorem eq_bandCoreLoop_or_inv (he : IsEmbedding Ψ)
    (l : Path (bandBase he.injective) (bandBase he.injective))
    (hcore : ∀ t, (l t : M) ∈ Ψ '' {p | p.2 = 0}) (hl : InjOn l (Ico 0 1)) :
    fromPath (Path.Homotopic.Quotient.mk l) =
        fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop he.continuous he.injective)) ∨
      fromPath (Path.Homotopic.Quotient.mk l) =
        (fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop he.continuous he.injective)))⁻¹ := by
  choose z hz0 hz using hcore
  have hzc : Continuous z := he.isInducing.continuous_iff.2
    (by simpa [funext hz, Function.comp_def] using continuous_subtype_val.comp l.continuous)
  have hend : ∀ t, (t = (0 : I) ∨ t = 1) → (z t).1 = 1 := by
    rintro t ht
    refine congrArg Prod.fst (he.injective (a₂ := (1, 0)) ((hz t).trans ?_))
    rcases ht with rfl | rfl
    · rw [l.source]; rfl
    · rw [l.target]; rfl
  let m : Path (1 : Circle) 1 :=
    ⟨⟨fun t => (z t).1, continuous_fst.comp hzc⟩, hend 0 (.inl rfl), hend 1 (.inr rfl)⟩
  have hzm : ∀ t, Ψ (m t, 0) = (l t : M) := fun t => by
    rw [← hz t]
    exact congrArg Ψ (Prod.ext rfl (hz0 t).symm)
  have hmi : InjOn m (Ico 0 1) := fun t ht t' ht' h => hl ht ht' (Subtype.ext (by
    rw [← hzm, ← hzm, h]))
  obtain ⟨η, hη, hηm⟩ := exists_circleMap_of_injOn m hmi
  let K : C(Circle, ↥({Ψ (1, 1)}ᶜ : Set M)) :=
    ⟨fun w => ⟨Ψ (w, 0), fun h => zero_ne_one (congrArg Prod.snd (he.injective h))⟩,
      (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  let c : Path (1 : Circle) 1 := (FundamentalGroup.circleLoop (ContinuousMap.id Circle))
  have hc : Circle.fundamentalGroupEquiv 1 (fromPath (Path.Homotopic.Quotient.mk c)) =
      Multiplicative.ofAdd 1 := Circle.fundamentalGroupEquiv_circleClass_id
  have hη1 : η 1 = 1 := by
    have := hηm 0
    rw [m.source] at this
    simpa using this
  have hm : Circle.fundamentalGroupEquiv 1 (fromPath (Path.Homotopic.Quotient.mk m)) =
      Multiplicative.ofAdd (Circle.degree η) := by
    have key : ∀ w (h : η 1 = w) (p : Path w w), (∀ t : I, p t = η (Circle.exp (2 * Real.pi * t))) →
        Circle.fundamentalGroupEquiv w (fromPath (Path.Homotopic.Quotient.mk p)) =
          Multiplicative.ofAdd (Circle.degree η) := by
      rintro w rfl p hp
      rw [← Circle.fundamentalGroupEquiv_circleClass η]
      refine congrArg _ (congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q)) ?_)
      ext t
      exact congrArg _ (hp t)
    exact key 1 hη1 m fun t => (hηm t).symm
  have hK : ∀ (p : Path (1 : Circle) 1) (p' : Path (bandBase he.injective) (bandBase he.injective)),
      (∀ t, (p' t : M) = Ψ (p t, 0)) →
        fromPath (Path.Homotopic.Quotient.mk p') =
          map K 1 (fromPath (Path.Homotopic.Quotient.mk p)) := fun p p' h =>
    congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun t => Subtype.ext (h t)))
  rw [hK m l fun t => (hzm t).symm,
    hK c (bandCoreLoop he.continuous he.injective) fun t => rfl]
  rcases Circle.degree_eq_one_or_neg_one_of_injective η hη with hd | hd <;> rw [hd] at hm
  · exact Or.inl (congrArg _ ((Circle.fundamentalGroupEquiv 1).injective (hm.trans hc.symm)))
  · refine Or.inr ((congrArg _ ((Circle.fundamentalGroupEquiv 1).injective (hm.trans ?_))).trans
      (map_inv _ _))
    rw [map_inv, hc]
    rfl

/-- A homeomorphism fixing everything outside the image of a map keeps the image. -/
theorem range_comp_eq_of_fixed {X : Type*} {P : X → M} (h : M ≃ₜ M)
    (hfix : ∀ m, m ∉ range P → h m = m) : range (h ∘ P) = range P := by
  ext m
  rw [range_comp]
  constructor
  · rintro ⟨m', hm', rfl⟩
    by_contra hh
    rw [h.injective (hfix _ hh)] at hh
    exact hh hm'
  · intro hm
    refine ⟨h.symm m, ?_, h.apply_symm_apply m⟩
    by_contra hh
    have := hfix _ hh
    rw [h.apply_symm_apply] at this
    exact hh (this ▸ hm)

variable [T2Space M] {j : EuclideanSpace ℝ (Fin 2) → M}

/-- Inside an ellipse of a plane any point is pushed to any other, and nothing outside moves. -/
theorem exists_homeomorph_push_ellipse (hj : IsOpenEmbedding j) (c : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ((a 0 - c 0) / r₀) ^ 2 + ((a 1 - c 1) / r₁) ^ 2 < 1)
    (hb : ((b 0 - c 0) / r₀) ^ 2 + ((b 1 - c 1) / r₁) ^ 2 < 1) :
    ∃ h : M ≃ₜ M, h (j a) = j b ∧
      ∀ m, (∀ u, j u = m → 1 < ((u 0 - c 0) / r₀) ^ 2 + ((u 1 - c 1) / r₁) ^ 2) → h m = m := by
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => !₂[c 0 + r₀ * v 0, c 1 + r₁ * v 1]
      invFun := fun v => !₂[(v 0 - c 0) / r₀, (v 1 - c 1) / r₁]
      left_inv := fun v => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [h₀.ne', h₁.ne']
      right_inv := fun v => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [mul_div_cancel₀, h₀.ne', h₁.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hnorm : ∀ v, ‖ψ.symm v‖ ^ 2 = ((v 0 - c 0) / r₀) ^ 2 + ((v 1 - c 1) / r₁) ^ 2 := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hlt : ∀ v, ((v 0 - c 0) / r₀) ^ 2 + ((v 1 - c 1) / r₁) ^ 2 < 1 → ‖ψ.symm v‖ < 1 :=
    fun v hv => (sq_lt_one_iff₀ (norm_nonneg _)).1 (hnorm v ▸ hv)
  obtain ⟨h, hh, hfix⟩ := Surface.exists_homeomorph_push (hj.comp ψ.isOpenEmbedding)
    (hlt a ha) (hlt b hb)
  refine ⟨h, by simpa using hh, fun m hm => hfix m ?_⟩
  rintro ⟨v, hv, rfl⟩
  have := hm (ψ v) rfl
  rw [← hnorm, Homeomorph.symm_apply_apply] at this
  nlinarith [mem_closedBall_zero_iff.1 hv, norm_nonneg v]

/-- A point is pushed down the middle column of a plane, away from a closed set. -/
theorem exists_homeomorph_push_column (hj : IsOpenEmbedding j) {K : Set M} (hK : IsClosed K)
    {p q : ℝ} (hpq : p ≤ q) (hseg : ∀ s ∈ Icc p q, j !₂[0, s] ∉ K) :
    ∃ h : M ≃ₜ M, h (j !₂[0, q]) = j !₂[0, p] ∧ (∀ m ∈ K, h m = m) ∧
      ∀ m, m ∉ range j → h m = m := by
  have hseg' : (fun s : ℝ => (!₂[0, s] : EuclideanSpace ℝ (Fin 2))) '' Icc p q ⊆ (j ⁻¹' K)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hseg s hs
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_Icc.image (by fun_prop)).exists_cthickening_subset_open
    (hK.preimage hj.continuous).isOpen_compl hseg'
  set R := (q - p) / 2 + δ / 2 with hR
  have hR0 : 0 < R := by linarith
  have hlt : ((q - p) / 2 / R) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨h, hh, hfix⟩ := exists_homeomorph_push_ellipse hj !₂[0, (p + q) / 2]
    (half_pos hδ) hR0 (a := !₂[0, q]) (b := !₂[0, p])
    (by simpa [show (q - (p + q) / 2) = (q - p) / 2 by ring] using hlt)
    (by simpa [show (p - (p + q) / 2) = -((q - p) / 2) by ring, neg_div] using hlt)
  refine ⟨h, hh, fun m hm => hfix m fun u hu => ?_,
    fun m hm => hfix m fun u hu => absurd ⟨u, hu⟩ hm⟩
  by_contra hle
  rw [not_lt] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at hle
  have h0 : |u 0| ≤ δ / 2 := by
    have : (u 0 / (δ / 2)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((u 1 - (p + q) / 2) / R)]
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (half_pos hδ), div_le_one (half_pos hδ)]
      at this
    exact this
  have h1 : |u 1 - (p + q) / 2| ≤ R := by
    have : ((u 1 - (p + q) / 2) / R) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0 / (δ / 2))]
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hR0, div_le_one hR0] at this
    exact this
  refine hδK (Metric.mem_cthickening_of_dist_le u !₂[0, max p (min (u 1) q)] δ _
    ⟨_, ⟨le_max_left _ _, max_le hpq (min_le_right _ _)⟩, rfl⟩ ?_) (show j u ∈ K from hu ▸ hm)
  have h1' : |u 1 - max p (min (u 1) q)| ≤ δ / 2 := by
    rw [abs_le] at h1 ⊢
    rcases le_total (u 1) p with hp | hp
    · rw [max_eq_left ((min_le_left _ _).trans hp)]
      constructor <;> linarith
    · rw [max_eq_right (le_min hp hpq)]
      rcases le_total (u 1) q with hq | hq
      · rw [min_eq_left hq]; constructor <;> linarith
      · rw [min_eq_right hq]; constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hδ.le, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero]
  rw [← sq_abs, ← sq_abs (u 1 - _)]
  nlinarith [abs_nonneg (u 0), abs_nonneg (u 1 - max p (min (u 1) q))]

/-- A point above the height `-1` of a plane is pushed to the centre, and nothing at or below this
height moves. -/
theorem exists_homeomorph_push_upper (hj : IsOpenEmbedding j) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : -1 < a 1) : ∃ h : M ≃ₜ M, h (j a) = j 0 ∧ (∀ u, u 1 ≤ -1 → h (j u) = j u) ∧
      ∀ m, m ∉ range j → h m = m := by
  have hp : 0 < a 1 + 1 := by linarith
  set K := (a 0 ^ 2 + a 1 ^ 2) / (a 1 + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKe : K * (a 1 + 1) = a 0 ^ 2 + a 1 ^ 2 := div_mul_cancel₀ _ hp.ne'
  set d := a 0 ^ 2 + (a 1 - K) ^ 2 with hd
  have hd' : d < (K + 1) ^ 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  obtain ⟨r, hr₁, hr₂⟩ := exists_between
    (show max K (Real.sqrt d) < K + 1 from max_lt (by linarith)
      ((Real.sqrt_lt' (by linarith)).2 hd'))
  have hr0 : 0 < r := lt_of_le_of_lt (hK0.trans (le_max_left _ _)) hr₁
  have hrd : d < r ^ 2 :=
    (Real.sqrt_lt' hr0).1 (lt_of_le_of_lt (le_max_right _ _) hr₁)
  have hrK : K < r := lt_of_le_of_lt (le_max_left _ _) hr₁
  obtain ⟨h, hh, hfix⟩ := exists_homeomorph_push_ellipse hj !₂[0, K] hr0 hr0 (a := a) (b := 0)
    (by simpa [div_pow, ← add_div, div_lt_one (pow_pos hr0 2)] using hrd)
    (by simpa [div_pow, div_lt_one (pow_pos hr0 2)] using pow_lt_pow_left₀ hrK hK0 two_ne_zero)
  refine ⟨h, hh, fun u hu => hfix _ fun u' hu' => ?_,
    fun m hm => hfix m fun u hu => absurd ⟨u, hu⟩ hm⟩
  obtain rfl := hj.injective hu'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
    div_pow, ← add_div, one_lt_div (pow_pos hr0 2)]
  nlinarith [sq_nonneg (u' 0)]

end DefectTQFT.AGS
