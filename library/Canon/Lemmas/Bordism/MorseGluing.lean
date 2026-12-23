/-
The flow bicollar of a regular level of an adapted Morse function, and the lowest critical point
step of the proof that two-dimensional bordisms are generated.
-/
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Bordism.FlowCollar
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Bordism.FlowLineGlobal
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Bordism.MorseEmbedding

/-!
# The flow bicollar of a regular level

Let `f` be an adapted Morse function on a two-dimensional bordism `W`, with gradient-like field
`X`, and let `t` be a level with no critical value in `[t - δ, t + δ]`.  A *lower collar* of the
level is a map `c : [0, ∞) × L → W` which parametrises the part `t - δ < f ≤ t` by the flow lines
of `X` run backwards.  Flowing on from the points `c (0, y)` extends it to a bicollar
`ℝ × L → W` of the level, which is what is needed to cut `W` along the level.

## Main definitions

* `BordismB.IsLowerCollar W f X a b t δ c`: the map `c` is a lower collar of the level `t`.
* `BordismB.flowBicollar W f X c`: the bicollar `(s, y) ↦ c (-s, y)` for `s ≤ 0`, continued for
  `s > 0` by the flow of `X`.

## Main results

* `BordismB.IsLowerCollar.apply_flowBicollar`, `BordismB.IsLowerCollar.injOn_flowBicollar`,
  `BordismB.IsLowerCollar.mem_image_flowBicollar`,
  `BordismB.IsLowerCollar.isLocalDiffeomorphAt_flowBicollar`,
  `BordismB.IsLowerCollar.preservesAt_flowBicollar_halfLine`: for `|s| < δ` the flow bicollar is
  an injective local diffeomorphism with `f = t + s`, it covers the set `|f - t| < δ`, and its
  restriction to `[0, δ) × L` preserves orientation.
* `BordismB.IsElementary.exists_isGluing_of_embedding`: if a bordism `E` is embedded onto the
  part `f ≤ t` of `W`, compatibly with the flow near its outgoing end, and `f` has exactly one
  critical point at or below the level `t`, then `W` is the gluing of `E` with a bordism which
  carries an adapted Morse function with one critical point fewer.
* `BordismB.IsElementary.exists_isGluing`: the same for an elementary model `E` with the same
  Morse data as `W` below the level `t`, by the embedding theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

section Flip

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y]

/-- The map `(s, y) ↦ (c₀ - s, y)` from `ℝ × Y` to `[0, ∞) × Y` is a local diffeomorphism at the
points with `s < c₀`. -/
theorem isLocalDiffeomorphAt_halfLineMk_sub_prod (c₀ : ℝ) {p : ℝ × Y} (hp : p.1 < c₀) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : ℝ × Y => (halfLineMk (c₀ - q.1), q.2)) p :=
  isRealCoord_real.isLocalDiffeomorphAt_prod (I := J) (N := Y) isRealCoord_halfLine
    (U := Iio c₀) (V := Ioi 0) isOpen_Iio isOpen_Ioi (φ := fun s => c₀ - s)
    (ψ := fun u => c₀ - u) (contDiff_const.sub contDiff_id).contDiffOn
    (contDiff_const.sub contDiff_id).contDiffOn
    (fun s hs _ => ⟨sub_pos.2 (show s < c₀ from hs),
      show (0 : ℝ) ≤ c₀ - s from (sub_pos.2 (show s < c₀ from hs)).le⟩)
    (fun u hu _ => ⟨sub_lt_self c₀ (show (0 : ℝ) < u from hu), mem_univ _⟩)
    (fun s _ _ => sub_sub_cancel c₀ s) (fun u _ _ => sub_sub_cancel c₀ u) (p := p) hp

/-- The differential of the map `(s, y) ↦ (s, y)` from `[0, ∞) × Y` to `ℝ × Y` is bijective, at
boundary points too. -/
theorem bijective_mfderiv_prodMap_halfLineCoord (p : EuclideanHalfSpace 1 × Y) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J)
      (Prod.map halfLineCoord (id : Y → Y)) p) := by
  have hcoord : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt.comp p.1
      (𝓡∂ 1).hasMFDerivAt
  have hk1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1 := hcoord.mdifferentiableAt
  have hk2 : MDifferentiableAt J J (id : Y → Y) p.2 := mdifferentiableAt_id
  have hproj : Function.Bijective
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    refine ⟨fun x y hxy => ?_, fun u => ⟨EuclideanSpace.single 0 u, by simp⟩⟩
    ext i
    rw [Subsingleton.elim i 0]
    exact hxy
  rw [mfderiv_prodMap hk1 hk2, hcoord.mfderiv, mfderiv_id]
  exact Function.Bijective.prodMap hproj Function.bijective_id

end Flip

end Manifold

namespace BordismB

section Bicollar

variable {M N L : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b t δ : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
  {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}

/-- The coordinate of the point `(0, y)` of a half collar. -/
theorem halfLineMk_zero_coord (y : L.carrier) :
    ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = 0 :=
  halfLineCoord_mk_of_nonneg le_rfl

/-- The coordinate of the point `(s, y)`, `s ≥ 0`, of a half collar. -/
theorem halfLineMk_coord_of_nonneg {s : ℝ} (hs : 0 ≤ s) (y : L.carrier) :
    ((halfLineMk s, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = s :=
  halfLineCoord_mk_of_nonneg hs

/-- A lower collar of the level `t` of an adapted Morse function `f` with gradient-like field
`X`: a map `c` of `[0, ∞) × L` into the bordism such that, for `s < δ`, the function is `t - s`
at `c (s, y)`, the map is injective, covers the points with values in `(t - δ, t]`, its lines
`s ↦ c (s, y)`, run backwards, are flow lines of `X`, and off the level `t` it is a local
diffeomorphism which reverses orientation.  The function has no critical value in
`[t - δ, t + δ]`, an interval strictly between the extreme values. -/
structure IsLowerCollar (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x) (a b t δ : ℝ)
    (c : EuclideanHalfSpace 1 × L.carrier → W.carrier) : Prop where
  /-- The function is an adapted Morse function. -/
  isMorseOn : IsMorseOn W f a b
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike W f X
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The lower level is above the incoming end. -/
  lt_sub : a < t - δ
  /-- The upper level is below the outgoing end. -/
  add_lt : t + δ < b
  /-- There is no critical value between the lower and the upper level. -/
  crit : ∀ x ∈ criticalSet W f, f x < t - δ ∨ t + δ < f x
  /-- The function is `t` minus the collar coordinate. -/
  apply_eq : ∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < δ → f (c q) = t - q.1.1 0
  /-- The collar is injective. -/
  injOn : InjOn c {q | q.1.1 0 < δ}
  /-- The collar covers the points between the lower level and the level `t`. -/
  cover : ∀ x, t - δ < f x → f x ≤ t → ∃ y : L.carrier, c (halfLineMk (t - f x), y) = x
  /-- The lines of the collar, run backwards, are flow lines. -/
  flowsTo : ∀ (s : ℝ) (y : L.carrier), 0 ≤ s → s < δ →
    FlowsTo W f X s (c (halfLineMk s, y)) (c (halfLineMk 0, y))
  /-- Off the level `t` the collar is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ q : EuclideanHalfSpace 1 × L.carrier, 0 < q.1.1 0 → q.1.1 0 < δ →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c q
  /-- Off the level `t` the collar reverses orientation. -/
  preservesAt : ∀ q : EuclideanHalfSpace 1 × L.carrier, 0 < q.1.1 0 → q.1.1 0 < δ →
    (halfLine.prod L.orientation).PreservesAt (-W.orientation) c q

open Classical in
/-- The flow bicollar of a lower collar `c`: the point `c (-s, y)` for `s ≤ 0`, and for `s > 0`
the point reached in time `s` from the point `c (0, y)` along the field `X`, when there is
one. -/
noncomputable def flowBicollar (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x)
    (c : EuclideanHalfSpace 1 × L.carrier → W.carrier) (p : ℝ × L.carrier) : W.carrier :=
  if p.1 ≤ 0 then c (halfLineMk (-p.1), p.2)
  else if h : ∃ x', FlowsTo W f X p.1 (c (halfLineMk 0, p.2)) x' then h.choose
  else c (halfLineMk 0, p.2)

/-- Below the level, the flow bicollar is the lower collar. -/
theorem flowBicollar_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : L.carrier) :
    flowBicollar W f X c (s, y) = c (halfLineMk (-s), y) :=
  if_pos hs

namespace IsLowerCollar

variable (h : IsLowerCollar W f X a b t δ c)
include h

/-- The function takes the value `t` on the end of a lower collar. -/
theorem apply_seam (y : L.carrier) : f (c (halfLineMk 0, y)) = t := by
  rw [h.apply_eq (halfLineMk 0, y) (by rw [halfLineMk_zero_coord]; exact h.pos),
    halfLineMk_zero_coord, sub_zero]

/-- The points of the end of a lower collar are not critical. -/
theorem seam_notMem_criticalSet (y : L.carrier) : c (halfLineMk 0, y) ∉ criticalSet W f := by
  intro hc
  rcases h.crit _ hc with h1 | h1 <;> rw [h.apply_seam] at h1 <;> linarith [h.pos]

/-- The points with values between the lower and the upper level are not critical. -/
theorem notMem_criticalSet {x : W.carrier} (hx : |f x - t| < δ) : x ∉ criticalSet W f := by
  intro hc
  rw [abs_lt] at hx
  rcases h.crit _ hc with h1 | h1 <;> linarith

/-- The set of points below the lower level or above the upper level is open. -/
theorem isOpen_outside : IsOpen ({x | f x < t - δ} ∪ {x | t + δ < f x}) :=
  (isOpen_lt h.isMorseOn.contMDiff.continuous continuous_const).union
    (isOpen_lt continuous_const h.isMorseOn.contMDiff.continuous)

/-- From every point of the end of a lower collar there is a flow line of every duration less
than the width. -/
theorem exists_flowsTo_seam (y : L.carrier) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < δ) :
    ∃ x', FlowsTo W f X s (c (halfLineMk 0, y)) x' := by
  rcases h.isGradientLike.exists_flowsTo_of_isOpen' h.isMorseOn h.isOpen_outside
    (fun x hx => h.crit x hx) (h.seam_notMem_criticalSet y) with ⟨y', hy'⟩ | ⟨τ, x₁, hx₁, hτ⟩
  · obtain ⟨z, hz, -⟩ := hy'.exists_split (σ := s)
      ⟨hs0, by rw [h.apply_seam]; linarith [h.add_lt]⟩
    exact ⟨z, hz⟩
  · have hfx := hτ.apply_eq h.isGradientLike
    rw [h.apply_seam] at hfx
    have hτ0 : 0 ≤ τ := hτ.1
    have hδτ : δ < τ := by
      rcases hx₁ with h1 | h1
      · have h1' : f x₁ < t - δ := h1
        linarith [h.pos]
      · have h1' : t + δ < f x₁ := h1
        linarith
    obtain ⟨z, hz, -⟩ := hτ.exists_split (σ := s) ⟨hs0, by linarith⟩
    exact ⟨z, hz⟩

/-- The flow bicollar at a time `s ≥ 0` is reached in time `s` from the end of the lower
collar. -/
theorem flowsTo_flowBicollar (y : L.carrier) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < δ) :
    FlowsTo W f X s (c (halfLineMk 0, y)) (flowBicollar W f X c (s, y)) := by
  rcases hs0.eq_or_lt with rfl | hpos
  · rw [flowBicollar_of_nonpos le_rfl, neg_zero]
    exact FlowsTo.refl (h.seam_notMem_criticalSet y)
  · have hex := h.exists_flowsTo_seam y hs0 hs
    have hval : flowBicollar W f X c (s, y) = hex.choose := by
      unfold flowBicollar
      rw [if_neg (not_le.2 hpos), dif_pos hex]
    rw [hval]
    exact hex.choose_spec

/-- The flow bicollar at a time `s ≤ 0` flows to the end of the lower collar in time `-s`. -/
theorem flowBicollar_flowsTo (y : L.carrier) {s : ℝ} (hs0 : s ≤ 0) (hs : -δ < s) :
    FlowsTo W f X (-s) (flowBicollar W f X c (s, y)) (c (halfLineMk 0, y)) := by
  rw [flowBicollar_of_nonpos hs0]
  exact h.flowsTo (-s) y (by linarith) (by linarith)

/-- The function is `t + s` at the point `(s, y)` of the flow bicollar. -/
theorem apply_flowBicollar {p : ℝ × L.carrier} (hp : |p.1| < δ) :
    f (flowBicollar W f X c p) = t + p.1 := by
  obtain ⟨s, y⟩ := p
  rw [abs_lt] at hp
  rcases le_or_gt s 0 with hs | hs
  · rw [flowBicollar_of_nonpos hs, h.apply_eq _ (by
      rw [halfLineMk_coord_of_nonneg (by linarith)]; linarith [hp.1]),
      halfLineMk_coord_of_nonneg (by linarith)]
    ring
  · rw [(h.flowsTo_flowBicollar y hs.le hp.2).apply_eq h.isGradientLike, h.apply_seam]

/-- The lines of the flow bicollar are flow lines. -/
theorem flowsTo_flowBicollar_flowBicollar (y : L.carrier) {s₁ s₂ : ℝ} (h1 : -δ < s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ < δ) :
    FlowsTo W f X (s₂ - s₁) (flowBicollar W f X c (s₁, y)) (flowBicollar W f X c (s₂, y)) := by
  rcases le_or_gt s₂ 0 with hs₂ | hs₂
  · have hs₁ : s₁ ≤ 0 := h12.trans hs₂
    obtain ⟨z, hz, hz'⟩ := (h.flowBicollar_flowsTo y hs₁ h1).exists_split (σ := s₂ - s₁)
      ⟨by linarith, by linarith⟩
    have hz'' : FlowsTo W f X (-s₂) z (c (halfLineMk 0, y)) := hz'.congr_time (by ring)
    rw [← FlowsTo.unique_left h.isMorseOn h.isGradientLike hz''
      (h.flowBicollar_flowsTo y hs₂ (by linarith))]
    exact hz
  · rcases le_or_gt s₁ 0 with hs₁ | hs₁
    · exact ((h.flowBicollar_flowsTo y hs₁ h1).trans
        (h.flowsTo_flowBicollar y hs₂.le h2)).congr_time (by ring)
    · obtain ⟨z, hz, hz'⟩ := (h.flowsTo_flowBicollar y hs₂.le h2).exists_split (σ := s₁)
        ⟨hs₁.le, h12⟩
      rw [← FlowsTo.unique_right h.isMorseOn h.isGradientLike hz
        (h.flowsTo_flowBicollar y hs₁.le (by linarith))]
      exact hz'

/-- The flow bicollar is injective. -/
theorem injOn_flowBicollar : InjOn (flowBicollar W f X c) {p | |p.1| < δ} := by
  rintro ⟨s, y⟩ hp ⟨s', y'⟩ hp' heq
  have hp1 : |s| < δ := hp
  have hp1' : |s'| < δ := hp'
  have hs : s = s' := by
    have e1 := h.apply_flowBicollar (p := (s, y)) hp1
    have e2 := h.apply_flowBicollar (p := (s', y')) hp1'
    rw [heq] at e1
    have e3 : t + s = t + s' := e1.symm.trans e2
    linarith
  subst hs
  rw [abs_lt] at hp1
  have hseam : c (halfLineMk 0, y) = c (halfLineMk 0, y') → y = y' := by
    intro e
    have := h.injOn (show (halfLineMk 0, y) ∈ {q : EuclideanHalfSpace 1 × L.carrier | q.1.1 0 < δ}
      by change _ < δ; rw [halfLineMk_zero_coord]; exact h.pos)
      (show (halfLineMk 0, y') ∈ {q : EuclideanHalfSpace 1 × L.carrier | q.1.1 0 < δ}
      by change _ < δ; rw [halfLineMk_zero_coord]; exact h.pos) e
    exact (Prod.mk.inj this).2
  rcases le_or_gt s 0 with hs | hs
  · rw [flowBicollar_of_nonpos hs, flowBicollar_of_nonpos hs] at heq
    have hmem : ∀ y'' : L.carrier, (halfLineMk (-s), y'') ∈
        {q : EuclideanHalfSpace 1 × L.carrier | q.1.1 0 < δ} := fun y'' => by
      change _ < δ
      rw [halfLineMk_coord_of_nonneg (by linarith)]
      linarith
    have := h.injOn (hmem y) (hmem y') heq
    rw [(Prod.mk.inj this).2]
  · have e1 := h.flowsTo_flowBicollar y hs.le hp1.2
    have e2 := h.flowsTo_flowBicollar y' hs.le hp1.2
    rw [heq] at e1
    rw [hseam (FlowsTo.unique_left h.isMorseOn h.isGradientLike e1 e2)]

/-- The flow bicollar covers the points with values between the lower and the upper level. -/
theorem mem_image_flowBicollar {x : W.carrier} (hx : |f x - t| < δ) :
    x ∈ flowBicollar W f X c '' {p | |p.1| < δ} := by
  have hx' := abs_lt.1 hx
  rcases le_or_gt (f x) t with hle | hgt
  · obtain ⟨y, hy⟩ := h.cover x (by linarith) hle
    refine ⟨(f x - t, y), hx, ?_⟩
    rw [flowBicollar_of_nonpos (by linarith), neg_sub]
    exact hy
  · -- a point of the level `t` from which `x` is reached
    have key : ∃ z, f z = t ∧ FlowsTo W f X (f x - t) z x := by
      rcases h.isGradientLike.exists_flowsTo_of_isOpen h.isMorseOn h.isOpen_outside
        (fun x hx => h.crit x hx) (h.notMem_criticalSet hx) with ⟨y₀, hy₀⟩ | ⟨τ, x₀, hx₀, hτ⟩
      · have e0 := hy₀.apply_eq h.isGradientLike
        obtain ⟨z, hz, hz'⟩ := hy₀.exists_split (σ := t - a)
          ⟨by linarith [h.lt_sub, h.pos], by linarith⟩
        have e1 := hz.apply_eq h.isGradientLike
        exact ⟨z, by linarith, hz'.congr_time (by ring)⟩
      · have e0 := hτ.apply_eq h.isGradientLike
        have hτ0 : 0 ≤ τ := hτ.1
        have hx₀' : f x₀ < t - δ := by
          rcases hx₀ with h1 | h1
          · exact h1
          · have h1' : t + δ < f x₀ := h1
            linarith
        obtain ⟨z, hz, hz'⟩ := hτ.exists_split (σ := t - f x₀)
          ⟨by linarith [h.pos], by linarith⟩
        have e1 := hz.apply_eq h.isGradientLike
        exact ⟨z, by linarith, hz'.congr_time (by linarith)⟩
    obtain ⟨z, hzt, hzx⟩ := key
    obtain ⟨y, hy⟩ := h.cover z (by linarith [h.pos]) hzt.le
    rw [hzt, sub_self] at hy
    refine ⟨(f x - t, y), hx, ?_⟩
    rw [← hy] at hzx
    exact FlowsTo.unique_right h.isMorseOn h.isGradientLike
      (h.flowsTo_flowBicollar y (by linarith) hx'.2) hzx

end IsLowerCollar

end Bicollar

section BicollarDiffeo

variable {M N L : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b t δ : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
  {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}

namespace IsLowerCollar

variable (h : IsLowerCollar W f X a b t δ c)
include h

/-- The points of the flow bicollar are interior points. -/
theorem flowBicollar_notMem_boundary {p : ℝ × L.carrier} (hp : |p.1| < δ) :
    flowBicollar W f X c p ∉ (𝓡∂ 2).boundary W.carrier := by
  have hp' := abs_lt.1 hp
  refine h.isMorseOn.notMem_boundary_of_mem_Ioo ?_
  rw [h.apply_flowBicollar hp]
  exact ⟨by linarith [h.lt_sub], by linarith [h.add_lt]⟩

/-- The flow bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_flowBicollar {p : ℝ × L.carrier} (hp : |p.1| < δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (flowBicollar W f X c) p := by
  obtain ⟨s₀, y₀⟩ := p
  have hp' : |s₀| < δ := hp
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (|s₀| + δ) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith [abs_nonneg s₀, h.pos]
  have hdδ : d < δ := by rw [hd]; linarith
  have hsd : |s₀| < d := by rw [hd]; linarith
  have hs₀ := abs_lt.1 hsd
  have hs₀δ := abs_lt.1 hp'
  -- the flow line from the level `t - d` to the level `t + s₀`
  have hline := h.flowsTo_flowBicollar_flowBicollar y₀ (s₁ := -d) (s₂ := s₀) (by linarith)
    (by linarith) hs₀δ.2
  obtain ⟨Θ, U, δ', hΘ, hΘ0, hΘadd, hU, hxU, hδ', hflow⟩ := hline.exists_flow h.isMorseOn
    h.isGradientLike
    (h.flowBicollar_notMem_boundary (p := (-d, y₀)) (by
      change |(-d)| < δ
      rw [abs_neg, abs_of_pos hd0]
      exact hdδ))
    (h.flowBicollar_notMem_boundary (p := (s₀, y₀)) hp')
  rw [flowBicollar_of_nonpos (by linarith), neg_neg] at hxU
  -- the three factors
  have hκ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun q : ℝ × L.carrier => (halfLineMk (d + s₀ - q.1), q.2)) (s₀, y₀) :=
    isLocalDiffeomorphAt_halfLineMk_sub_prod (d + s₀) (by change s₀ < d + s₀; linarith)
  have hcoord : ((halfLineMk (d + s₀ - s₀), y₀) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = d := by
    rw [add_sub_cancel_right]
    exact halfLineMk_coord_of_nonneg hd0.le y₀
  have hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c (halfLineMk (d + s₀ - s₀), y₀) :=
    h.isLocalDiffeomorphAt _ (by rw [hcoord]; exact hd0) (by rw [hcoord]; exact hdδ)
  have hcκ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (c ∘ fun q : ℝ × L.carrier => (halfLineMk (d + s₀ - q.1), q.2)) (s₀, y₀) :=
    IsLocalDiffeomorphAt.comp _ _ hκ hc
  have hcomp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (Θ (s₀ + d) ∘ c ∘ fun q : ℝ × L.carrier => (halfLineMk (d + s₀ - q.1), q.2)) (s₀, y₀) :=
    IsLocalDiffeomorphAt.comp _ _ hcκ (isLocalDiffeomorph_of_flow hΘ hΘ0 hΘadd (s₀ + d) _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp ?_
  -- near `(s₀, y₀)` the bicollar is the composite
  have hU' : ∀ᶠ q : ℝ × L.carrier in 𝓝 (s₀, y₀), c (halfLineMk (d + s₀ - q.1), q.2) ∈ U := by
    refine hcκ.contMDiffAt.continuousAt.eventually (hU.mem_nhds ?_)
    change c (halfLineMk (d + s₀ - s₀), y₀) ∈ U
    rw [add_sub_cancel_right]
    exact hxU
  have hρ : ∀ᶠ q : ℝ × L.carrier in 𝓝 (s₀, y₀), |q.1 - s₀| < min d (δ - d) := by
    have hcont : Continuous fun q : ℝ × L.carrier => |q.1 - s₀| :=
      (continuous_fst.sub continuous_const).abs
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    change |s₀ - s₀| < min d (δ - d)
    rw [sub_self, abs_zero]
    exact lt_min hd0 (by linarith)
  filter_upwards [hU', hρ] with q hqU hqρ
  obtain ⟨s, y⟩ := q
  have hqρ' : |s - s₀| < min d (δ - d) := hqρ
  rw [abs_lt, lt_min_iff] at hqρ'
  have hlow1 : -d < s - s₀ := by
    have := min_le_left d (δ - d)
    linarith [hqρ'.1]
  have hlow2 : -(δ - d) < s - s₀ := by
    have := min_le_right d (δ - d)
    linarith [hqρ'.1]
  have hz : flowBicollar W f X c (-(d + s₀ - s), y) = c (halfLineMk (d + s₀ - s), y) := by
    rw [flowBicollar_of_nonpos (by linarith [hqρ'.2.1]), neg_neg]
  have e1 : FlowsTo W f X (s₀ + d) (c (halfLineMk (d + s₀ - s), y))
      (Θ (s₀ + d) (c (halfLineMk (d + s₀ - s), y))) :=
    hflow _ hqU (s₀ + d) (by linarith) (by linarith)
  have e2 : FlowsTo W f X (s₀ + d) (c (halfLineMk (d + s₀ - s), y))
      (flowBicollar W f X c (s, y)) := by
    have h3 := h.flowsTo_flowBicollar_flowBicollar y (s₁ := -(d + s₀ - s)) (s₂ := s)
      (by linarith [hqρ'.2.2]) (by linarith) (by linarith [hqρ'.2.2])
    rw [hz] at h3
    exact h3.congr_time (by ring)
  exact FlowsTo.unique_right h.isMorseOn h.isGradientLike e1 e2

end IsLowerCollar

end BicollarDiffeo

section BicollarOrientation

variable {M N L : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b t δ : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
  {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}

namespace IsLowerCollar

variable (h : IsLowerCollar W f X a b t δ c)
include h

/-- For an orientation of the tube `ℝ × L` for which the parametrisation `(s, y) ↦ (-s, y)` of
the half collar by `s < 0` reverses orientation, the flow bicollar preserves orientation. -/
theorem preservesAt_flowBicollar
    {oT : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × L.carrier)}
    (hneg : ∀ p : ℝ × L.carrier, p.1 < 0 → oT.PreservesAt (-(halfLine.prod L.orientation))
      (fun q : ℝ × L.carrier => (halfLineMk (-q.1), q.2)) p)
    {p : ℝ × L.carrier} (hp : |p.1| < δ) :
    oT.PreservesAt W.orientation (flowBicollar W f X c) p := by
  obtain ⟨s, y⟩ := p
  have hp' : |s| < δ := hp
  have hδ := h.pos
  -- the base point, below the level
  have h₀ : oT.PreservesAt W.orientation (flowBicollar W f X c) (-(δ / 2), y) := by
    have hq : ((halfLineMk (- -(δ / 2)), y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = δ / 2 := by
      rw [neg_neg]
      exact halfLineMk_coord_of_nonneg (by linarith) y
    have hlt : ((-(δ / 2), y) : ℝ × L.carrier).1 < 0 := by
      change -(δ / 2) < 0
      linarith
    have h1 := hneg (-(δ / 2), y) hlt
    have h2 : (-(halfLine.prod L.orientation)).PreservesAt W.orientation c
        (halfLineMk (- -(δ / 2)), y) :=
      Orientation.preservesAt_neg_left_iff.2
        (h.preservesAt _ (by rw [hq]; linarith) (by rw [hq]; linarith))
    have h3 := Orientation.PreservesAt.comp
      (f := fun q : ℝ × L.carrier => (halfLineMk (-q.1), q.2)) (g := c) h2 h1
      ((h.isLocalDiffeomorphAt _ (by rw [hq]; linarith)
        (by rw [hq]; linarith)).contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_halfLineMk_neg_prod hlt)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with q hq'
    exact (flowBicollar_of_nonpos (le_of_lt hq') q.2).symm
  have hU : IsPreconnected ((fun u : ℝ => ((u, y) : ℝ × L.carrier)) '' Ioo (-δ) δ) :=
    isPreconnected_Ioo.image _ (Continuous.prodMk continuous_id continuous_const).continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU (fun x hx => ?_)
    ⟨-(δ / 2), ⟨by linarith, by linarith⟩, rfl⟩ ⟨s, abs_lt.1 hp', rfl⟩
  obtain ⟨u, hu, rfl⟩ := hx
  exact h.isLocalDiffeomorphAt_flowBicollar (abs_lt.2 hu)

/-- The flow bicollar, restricted to `[0, δ) × L`, is smooth. -/
theorem contMDiffAt_flowBicollar_halfLine {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : p.1.1 0 < δ) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2)) p := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => (halfLineCoord q.1, q.2)) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : |halfLineCoord p.1| < δ := by
    rw [abs_of_nonneg (halfLineCoord_nonneg p.1)]
    exact hp
  exact (h.isLocalDiffeomorphAt_flowBicollar (p := (halfLineCoord p.1, p.2)) h2).contMDiffAt.comp
    p (h1 p)

/-- The differential of the flow bicollar, restricted to `[0, δ) × L`, is bijective. -/
theorem bijective_mfderiv_flowBicollar_halfLine {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : p.1.1 0 < δ) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2)) p) := by
  have h2 : |halfLineCoord p.1| < δ := by
    rw [abs_of_nonneg (halfLineCoord_nonneg p.1)]
    exact hp
  have hβ := h.isLocalDiffeomorphAt_flowBicollar (p := (halfLineCoord p.1, p.2)) h2
  have hk : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map halfLineCoord (id : L.carrier → L.carrier)) p :=
    ((contMDiff_halfLineCoord (n := 1) p.1).mdifferentiableAt one_ne_zero).prodMap'
      mdifferentiableAt_id
  have hcomp : mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (flowBicollar W f X c ∘ Prod.map halfLineCoord (id : L.carrier → L.carrier)) p =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) (flowBicollar W f X c)
        (Prod.map halfLineCoord (id : L.carrier → L.carrier) p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
          (Prod.map halfLineCoord (id : L.carrier → L.carrier)) p) :=
    mfderiv_comp p (hβ.contMDiffAt.mdifferentiableAt (by simp)) hk
  change Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (flowBicollar W f X c ∘ Prod.map halfLineCoord (id : L.carrier → L.carrier)) p)
  rw [hcomp, ContinuousLinearMap.coe_comp]
  exact Function.Bijective.comp (hβ.bijective_mfderiv (by simp))
    (bijective_mfderiv_prodMap_halfLineCoord p)

/-- The flow bicollar, restricted to `[0, δ) × L`, preserves orientation. -/
theorem preservesAt_flowBicollar_halfLine {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : p.1.1 0 < δ) :
    (halfLine.prod L.orientation).PreservesAt W.orientation
      (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2)) p := by
  obtain ⟨oT, hpos, hneg⟩ := exists_orientation_tube L.orientation
  -- interior points
  have hint : ∀ q : EuclideanHalfSpace 1 × L.carrier, 0 < q.1.1 0 → q.1.1 0 < δ →
      (halfLine.prod L.orientation).PreservesAt W.orientation
        (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2)) q := by
    intro q hq0 hqδ
    have hw : |((q.1.1 0, q.2) : ℝ × L.carrier).1| < δ := by
      change |q.1.1 0| < δ
      rw [abs_of_pos hq0]
      exact hqδ
    have hβw := h.preservesAt_flowBicollar hneg hw
    have hlt : (0 : ℝ) < ((q.1.1 0, q.2) : ℝ × L.carrier).1 := hq0
    have hj := hpos (q.1.1 0, q.2) hlt
    have hjw : ((halfLineMk (q.1.1 0), q.2) : EuclideanHalfSpace 1 × L.carrier) = q :=
      Prod.ext (halfLineMk_coord q.1) rfl
    have hψd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
        (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2))
        ((fun r : ℝ × L.carrier => ((halfLineMk r.1, r.2) : EuclideanHalfSpace 1 × L.carrier))
          (q.1.1 0, q.2)) := by
      change MDifferentiableAt _ _ _ ((halfLineMk (q.1.1 0), q.2) :
        EuclideanHalfSpace 1 × L.carrier)
      rw [hjw]
      exact (h.contMDiffAt_flowBicollar_halfLine hqδ).mdifferentiableAt (by simp)
    have hev : flowBicollar W f X c =ᶠ[𝓝 ((q.1.1 0, q.2) : ℝ × L.carrier)]
        (fun q : EuclideanHalfSpace 1 × L.carrier => flowBicollar W f X c (q.1.1 0, q.2)) ∘
          fun r : ℝ × L.carrier => ((halfLineMk r.1, r.2) : EuclideanHalfSpace 1 × L.carrier) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hlt] with r hr
      have hr' : (0 : ℝ) < r.1 := hr
      change flowBicollar W f X c r = flowBicollar W f X c ((halfLineMk r.1).1 0, r.2)
      rw [show (halfLineMk r.1).1 0 = r.1 from halfLineCoord_mk_of_nonneg hr'.le]
    have key := Orientation.PreservesAt.of_comp_right hj (hβw.congr_of_eventuallyEq hev) hψd
      (mdifferentiableAt_halfLineMk_prod hlt)
    change (halfLine.prod L.orientation).PreservesAt W.orientation _
      ((halfLineMk (q.1.1 0), q.2) : EuclideanHalfSpace 1 × L.carrier) at key
    rw [hjw] at key
    exact key
  rcases (halfLineCoord_nonneg p.1).eq_or_lt with h0 | hpos'
  · -- a boundary point is a limit of interior points
    refine Orientation.preservesAt_of_mem_closure
      ((h.contMDiffAt_flowBicollar_halfLine hp).of_le (by simp))
      (h.bijective_mfderiv_flowBicollar_halfLine hp) ?_
    have hγ : Continuous (fun u : ℝ => ((halfLineMk u, p.2) : EuclideanHalfSpace 1 × L.carrier)) :=
      continuous_halfLineMk.prodMk continuous_const
    have hp0 : ((halfLineMk 0, p.2) : EuclideanHalfSpace 1 × L.carrier) = p :=
      Prod.ext (by rw [h0]; exact halfLineMk_coord p.1) rfl
    have hmem : ((halfLineMk 0, p.2) : EuclideanHalfSpace 1 × L.carrier) ∈ closure
        ((fun u : ℝ => ((halfLineMk u, p.2) : EuclideanHalfSpace 1 × L.carrier)) '' Ioo 0 δ) :=
      mem_closure_image hγ.continuousAt
        (by rw [closure_Ioo h.pos.ne]; exact ⟨le_rfl, h.pos.le⟩)
    rw [hp0] at hmem
    refine closure_mono ?_ hmem
    rintro _ ⟨u, hu, rfl⟩
    exact hint _ (by rw [halfLineMk_coord_of_nonneg hu.1.le]; exact hu.1)
      (by rw [halfLineMk_coord_of_nonneg hu.1.le]; exact hu.2)
  · exact hint p hpos' hp

end IsLowerCollar

end BicollarOrientation

section Gluing

variable {M N L : ClosedOrientedManifold 1}

/-- **The lowest critical point step, given the embedding.**  Let `f` be an adapted Morse
function on `W` with gradient-like field `X` whose only critical point at or below the regular
level `t` is `p`, and let `j₁` embed a bordism `E` with an adapted Morse function `F` onto the
part `f ≤ t` of `W`, with `f ∘ j₁ = F`, as an orientation-preserving local diffeomorphism off
the outgoing end of `E`, compatibly with the incoming collars, and so that the lines of the
outgoing collar of `E` go to flow lines of `X`.  Then `W` is the gluing of `E` with a bordism
`W'`, embedded by `j₂` onto the part `t ≤ f`, on which `f ∘ j₂` is an adapted Morse function
whose critical points are the points over the critical points of `f`: it has one critical point
fewer, and distinct critical values if `f` has. -/
theorem IsElementary.exists_isGluing_of_embedding {E : BordismB M L} {F : E.carrier → ℝ}
    {W : BordismB M N} {f : W.carrier → ℝ} {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier} {a t b r ε₁ ε₂ : ℝ}
    (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) (hE : IsMorseOn E F a t) (htb : t < b)
    {j₁ : E.carrier → W.carrier} (hjc : Continuous j₁) (hji : Function.Injective j₁)
    (hjr : range j₁ = {x | f x ≤ t}) (hjf : ∀ z, f (j₁ z) = F z)
    (hjl : ∀ w, w ∉ E.outCollar '' {q | q.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₁ w ∧ E.orientation.PreservesAt W.orientation j₁ w)
    (hjin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      j₁ (E.inCollar q) = W.inCollar q)
    (hjflow : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : L.carrier), 0 ≤ s → s < ε →
      FlowsTo W f X s (j₁ (E.outCollar (halfLineMk s, y))) (j₁ (E.outCollar (halfLineMk 0, y)))) :
    ∃ (W' : BordismB L N) (j₂ : W'.carrier → W.carrier), IsGluing E W' W j₁ j₂ ∧
      IsMorseOn W' (f ∘ j₂) t b ∧ range j₂ = {x | t ≤ f x} ∧
      criticalSet W' (f ∘ j₂) = j₂ ⁻¹' criticalSet W f ∧
      (∀ n : ℕ, (criticalSet W f).ncard = n + 1 → (criticalSet W' (f ∘ j₂)).ncard = n) ∧
      (InjOn f (criticalSet W f) → InjOn (f ∘ j₂) (criticalSet W' (f ∘ j₂))) := by
  obtain ⟨εJ, hεJ, hjflow⟩ := hjflow
  obtain ⟨εE, hεE, hEout⟩ := hE.outCollar
  obtain ⟨ε0, hε0, hEcov⟩ := hE.exists_outCollar_eq
  have hap : a < f p := (hW.isMorseOn.mem_Ioo p
    (hW.isMorseOn.not_mem_boundary_of_mem_criticalSet hW.mem_criticalSet)).1
  -- the critical values above the level stay away from it
  obtain ⟨g, hg, hgap⟩ : ∃ g : ℝ, 0 < g ∧ ∀ x ∈ criticalSet W f, x ≠ p → t + g < f x := by
    obtain ⟨g, hg, hgap⟩ := exists_pos_forall_add_lt
      (hW.isMorseOn.finite_criticalSet.subset sdiff_subset) (C := criticalSet W f \ {p})
      (g := f) (a := t) (b := b + 1) (by
        rintro x ⟨hx, hxp⟩
        refine ⟨?_, by linarith [(hW.isMorseOn.apply_mem_Icc x).2]⟩
        by_contra hcon
        exact hxp (hW.eq_of_le x hx (not_lt.1 hcon)))
    exact ⟨g, hg, fun x hx hxp => (hgap x ⟨hx, hxp⟩).1⟩
  -- the width of the bicollar
  obtain ⟨δ, hδ, hδJ, hδE, hδ0, hδb, hδp, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < εJ ∧ δ < εE ∧ δ < ε0 ∧
      δ < b - t ∧ δ < t - f p ∧ δ < g := by
    have hbt : 0 < b - t := sub_pos.2 htb
    have htp : 0 < t - f p := sub_pos.2 hW.lt
    have hm : 0 < min (min εJ εE) (min (min ε0 (b - t)) (min (t - f p) g)) :=
      lt_min (lt_min hεJ hεE) (lt_min (lt_min hε0 hbt) (lt_min htp hg))
    have h1 := min_le_left (min εJ εE) (min (min ε0 (b - t)) (min (t - f p) g))
    have h2 := min_le_right (min εJ εE) (min (min ε0 (b - t)) (min (t - f p) g))
    have h3 := min_le_left (min ε0 (b - t)) (min (t - f p) g)
    have h4 := min_le_right (min ε0 (b - t)) (min (t - f p) g)
    refine ⟨min (min εJ εE) (min (min ε0 (b - t)) (min (t - f p) g)) / 2, by linarith, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left εJ εE]
    · linarith [min_le_right εJ εE]
    · linarith [min_le_left ε0 (b - t)]
    · linarith [min_le_right ε0 (b - t)]
    · linarith [min_le_left (t - f p) g]
    · linarith [min_le_right (t - f p) g]
  -- the lower collar of the level
  have hnot : ∀ q : EuclideanHalfSpace 1 × L.carrier, 0 < q.1.1 0 →
      E.outCollar q ∉ E.outCollar '' {q | q.1.1 0 = 0} := by
    rintro q hq ⟨q', hq', he⟩
    have hq0 : q'.1.1 0 = 0 := hq'
    rw [← E.injective_outCollar he, hq0] at hq
    exact lt_irrefl _ hq
  have hcollar : IsLowerCollar W f X a b t δ (fun q => j₁ (E.outCollar q)) :=
    { isMorseOn := hW.isMorseOn
      isGradientLike := hW.isGradientLike
      pos := hδ
      lt_sub := by linarith
      add_lt := by linarith
      crit := fun x hx => by
        by_cases hxp : x = p
        · rw [hxp]
          exact Or.inl (by linarith)
        · exact Or.inr (by linarith [hgap x hx hxp])
      apply_eq := fun q hq => by rw [hjf, hEout q (hq.trans hδE)]
      injOn := (hji.comp E.injective_outCollar).injOn
      cover := fun x hx hxt => by
        obtain ⟨z, rfl⟩ : x ∈ range j₁ := by rw [hjr]; exact hxt
        rw [hjf] at hx ⊢
        obtain ⟨y, hy⟩ := hEcov z (by linarith)
        exact ⟨y, congrArg j₁ hy⟩
      flowsTo := fun s y hs hsδ => hjflow s y hs (hsδ.trans hδJ)
      isLocalDiffeomorphAt := fun q hq _ =>
        IsLocalDiffeomorphAt.comp _ _ (E.isLocalDiffeomorph_outCollar q) (hjl _ (hnot q hq)).1
      preservesAt := fun q hq _ =>
        Orientation.PreservesAt.comp (g := j₁) (f := E.outCollar) (hjl _ (hnot q hq)).2.neg
          (E.reverses_outCollar q)
          ((hjl _ (hnot q hq)).1.contMDiffAt.mdifferentiableAt (by simp))
          ((E.isLocalDiffeomorph_outCollar q).contMDiffAt.mdifferentiableAt (by simp)) }
  -- the cut
  obtain ⟨W', j₂, hMorse, hcrit, -, hj₂i, hj₂r, -, -, -, hglue⟩ :=
    hW.isMorseOn.exists_isGluing_of_bicollar hδ (by linarith) (by linarith)
      (flowBicollar W f X fun q => j₁ (E.outCollar q))
      (fun _ hp => hcollar.isLocalDiffeomorphAt_flowBicollar hp) hcollar.injOn_flowBicollar
      (fun _ hp => hcollar.preservesAt_flowBicollar_halfLine hp)
      (fun _ hp => hcollar.apply_flowBicollar hp) (fun _ hx => hcollar.mem_image_flowBicollar hx)
  refine ⟨W', j₂, ?_, hMorse, hj₂r, hcrit, fun n hn => ?_, fun hinj => ?_⟩
  · refine hglue E j₁ hjc hji hjr hjl ⟨1, one_pos, fun q _ => ?_⟩ hjin
    have hq : -(q.1.1 0) ≤ 0 := neg_nonpos.2 (halfLineCoord_nonneg q.1)
    rw [flowBicollar_of_nonpos hq, neg_neg]
    change j₁ (E.outCollar q) = j₁ (E.outCollar (halfLineMk (halfLineCoord q.1), q.2))
    rw [halfLineMk_coord]
  · have hpr : p ∉ range j₂ := by
      rw [hj₂r]
      exact not_le.2 hW.lt
    have hall : ∀ x ∈ criticalSet W f, x ≠ p → x ∈ range j₂ := fun x hx hxp => by
      rw [hj₂r]
      exact le_of_lt (by linarith [hgap x hx hxp] : t < f x)
    have hcount := hW.isMorseOn.ncard_preimage_criticalSet_add_one hj₂i hW.mem_criticalSet hpr
      hall
    rw [hcrit]
    omega
  · rw [hcrit]
    intro x hx x' hx' he
    exact hj₂i (hinj hx hx' he)

/-- GLUE: the lowest critical point step, given the model.  If an elementary model `E` has the
same Morse data as `W` below a regular level `t`, then `W` is the gluing of `E` with a bordism
`W'` which carries an adapted Morse function with one critical point fewer. -/
theorem IsElementary.exists_isGluing {E : BordismB M L} {F : E.carrier → ℝ}
    {XE : (x : E.carrier) → TangentSpace (𝓡∂ 2) x} {χE : OpenPartialHomeomorph E.carrier ℂ}
    {pE : E.carrier} {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a t b r ε₁ ε₂ η ζ : ℝ}
    (hE : IsElementary E F XE χE pE a t r ε₁ ε₂ t) (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (htb : t < b) (hc : F pE = f p) (hη : 0 < η) (hζ : 0 < ζ) (haη : a < f p - η)
    (hηt : f p + η < t)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ)
    (hatt : ∀ (y : M.carrier) (z : E.carrier), z ∈ chartSlab F χE pE η ζ → F z = F pE - η →
      FlowsTo E F XE (F pE - η - a) (E.inCollar (halfLineMk 0, y)) z →
      FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y)) (χ.symm (χE z))) :
    ∃ (W' : BordismB L N) (j₁ : E.carrier → W.carrier) (j₂ : W'.carrier → W.carrier)
      (f' : W'.carrier → ℝ), IsGluing E W' W j₁ j₂ ∧ IsMorseOn W' f' t b ∧
      (∀ n : ℕ, (criticalSet W f).ncard = n + 1 → (criticalSet W' f').ncard = n) ∧
      (InjOn f (criticalSet W f) → InjOn f' (criticalSet W' f')) := by
  obtain ⟨j₁, hjc, hji, hjr, hjf, hjl, hjin, hjflow⟩ :=
    hE.exists_embedding hW htb hc hη hζ haη hηt hH hdef hatt
  obtain ⟨W', j₂, hglue, hMorse, -, -, hn, hinj⟩ :=
    hW.exists_isGluing_of_embedding hE.isMorseOn htb hjc hji hjr hjf hjl hjin hjflow
  exact ⟨W', j₁, j₂, f ∘ j₂, hglue, hMorse, hn, hinj⟩

end Gluing

end BordismB
