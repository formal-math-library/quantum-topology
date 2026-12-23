/-
A link with dots as a spatial framed link with round dotted circles and the same signature.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.CircleLink
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Bridge.Proofs.Kirby.DotTorusWinding
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Knot.TubeOffset
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The framed link of a link with dots

The dotted components of a link with dots are only known up to their solid tori.  Replacing them
by the round circles of these solid tori, and the other components by nearby parallels that miss
the pole, gives a framed link of space.  Its linking matrix is congruent over the rationals to
that of the link: a dotted core winds a non-zero number of times about its circle.

## Main results

* `Kirby.exists_dottedFramedLink`
-/

open scoped Manifold ContDiff
open Set Metric Function Matrix

noncomputable section

namespace Kirby

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)} {c : Fin n → ℂ} {ε : ℝ}

/-- A shrunk point lies in the disc of radius `1 / √s`. -/
private theorem norm_radialShrink_lt {s r : ℝ} (hr : 0 < r) (hs : s * r ^ 2 = 1) (b : ℂ) :
    ‖Knot.radialShrink s b‖ < r := by
  have hs0 : 0 < s := pos_of_mul_pos_left (hs ▸ one_pos) (sq_nonneg r)
  have h := Knot.mul_normSq_radialShrink_lt hs0.le b
  rw [Complex.normSq_eq_norm_sq, ← hs] at h
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (lt_of_mul_lt_mul_left h hs0.le)

/-- The centres of the dots are distinct. -/
private theorem injOn_dots (T : Knot.Tube L.toLink)
    (hdot : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : EuclideanSpace ℝ (Fin 4)) - c i‖ ≤ ε}) : InjOn c d := by
  intro i hi j hj e
  have h := (hdot i hi).2
  rw [e, ← (hdot j hj).2] at h
  obtain ⟨⟨t, b⟩, -, h'⟩ := h.subset ⟨(0, 0), ⟨trivial, by simp⟩, rfl⟩
  exact (T.injective h').1.symm

/-- Some parallels off the dotted components miss the pole, with tubes about them. -/
private theorem exists_offset_ne_spherePole (T : Knot.Tube L.toLink) :
    ∃ z₀ : ℂ, ‖z₀‖ ≤ 1 / 2 ∧ ∀ i t b, T i (t, z₀ + Knot.radialShrink 16 b) ≠ Knot.spherePole := by
  by_contra! h
  obtain ⟨i, t, b, h1⟩ := h (1 / 2) (by norm_num)
  obtain ⟨j, s, b', h2⟩ := h (-1 / 2) (by norm_num)
  have e : (1 : ℂ) = Knot.radialShrink 16 b' - Knot.radialShrink 16 b := by
    linear_combination (T.injective (h1.trans h2.symm)).2.1
  have hn := congrArg (fun w : ℂ => ‖w‖) e
  simp only [norm_one] at hn
  have hlt : ∀ b, ‖Knot.radialShrink 16 b‖ < 1 / 4 :=
    fun b => norm_radialShrink_lt (by norm_num) (by norm_num) b
  linarith [norm_sub_le (Knot.radialShrink 16 b') (Knot.radialShrink 16 b), hlt b, hlt b']

/-- The solid tori of a dot configuration, thinned to lie in the open neighbourhoods, numbered
by the dots of a link with dots. -/
private theorem exists_dots_tube (hcfg : IsDotConfiguration (c '' d) ε) (hinj : InjOn c d) :
    ∃ (k : ℕ) (σ : d → Fin k) (L₀ : Knot.Link (𝓡 3) S3 k) (T₀ : Knot.Tube L₀),
      Injective σ ∧ ∀ i : d,
        (∀ p, ‖secondCoord (T₀ (σ i) p : EuclideanSpace ℝ (Fin 4)) - c i‖ < ε) ∧
        (∀ t, (T₀ (σ i) (t, 0) : EuclideanSpace ℝ (Fin 4)) =
          overDisc ((Circle.exp t : ℂ), c i)) ∧
        ∃ w : ℂ, ‖w‖ < 1 ∧ ∀ t, (T₀ (σ i) (t, 1) : EuclideanSpace ℝ (Fin 4)) =
          overDisc ((Circle.exp t : ℂ), w) := by
  let e := Finite.equivFin d
  let c' : Fin (Nat.card d) → ℂ := fun j => c (e.symm j)
  have hc' : IsDotConfiguration (range c') ε := by
    rwa [show range c' = c '' d by
      rw [show c' = (c ∘ Subtype.val) ∘ e.symm from rfl, e.symm.surjective.range_comp, range_comp,
        Subtype.range_coe]]
  obtain ⟨L₀, T₀, hL₀, hT₀, hw⟩ := exists_dotCircles_tube hc'
    fun a b h => e.symm.injective (Subtype.ext (hinj (e.symm a).2 (e.symm b).2 h))
  refine ⟨_, e, L₀, T₀.squeeze (fun _ => 1) fun _ => zero_le_one, e.injective, fun i => ?_⟩
  have hi : c' (e i) = c i := congrArg (fun x : d => c x) (e.symm_apply_apply i)
  refine ⟨fun p => ?_, fun t => ?_, ?_⟩
  · have h := (T₀.image_ball_eq_of_dot hc'.2.1 (hc'.2.2.1 _ (mem_range_self (e i)))
      (hT₀ (e i))).subset ⟨(p.1, Knot.radialShrink 1 p.2), ⟨trivial, mem_ball_zero_iff.2
        (norm_radialShrink_lt one_pos (by norm_num) p.2)⟩, rfl⟩
    rwa [hi] at h
  · change (T₀ (e i) (t, Knot.radialShrink 1 0) : EuclideanSpace ℝ (Fin 4)) = _
    rw [Knot.radialShrink_zero, T₀.core, hL₀, hi]
  · obtain ⟨w, hw1, hw2⟩ := hw (e i) (Knot.radialShrink 1 1)
    exact ⟨w, hw1, hw2⟩

/-- A link with dots gives a framed link of space whose dotted components are the round circles,
inside the solid tori of the dots, whose other components have tubes inside those of the link,
and whose linking matrix has the signature of the link's. -/
theorem exists_dottedFramedLink (T : Knot.Tube L.toLink)
    (hcfg : IsDotConfiguration (c '' d) ε)
    (hdot : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : EuclideanSpace ℝ (Fin 4)) - c i‖ ≤ ε})
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents)
      (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (z₀ : ℂ),
      ‖z₀‖ ≤ 1 / 2 ∧ F.toLink.HasTubeFramings τ F.framingNumber ∧
      (∀ i ∈ d, F.framingNumber (e i) = 0 ∧
        range (F.curve (e i)) = {y | secondCoord (Canon.toSphereThree y).1 = c i} ∧
        ∀ t z, ‖secondCoord (Canon.toSphereThree (τ (e i) (t, z))).1 - c i‖ < ε) ∧
      (∀ i ∉ d, ∀ t z, Canon.toSphereThree (τ (e i) (t, z)) =
        T i (2 * Real.pi * t, z₀ + Knot.radialShrink 16 z)) ∧
      Canon.IntegralForm.signature F.linkingMatrix =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia -
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  classical
  have hinj := injOn_dots T hdot
  have hc1 : ∀ i ∈ d, ‖c i‖ + ε < 1 := fun i hi => hcfg.2.2.1 _ (mem_image_of_mem c hi)
  have hε : 0 < ε := hcfg.2.1
  -- the solid torus of a dot meets no other component's tube, and no other dot's circle
  have hR : ∀ i ∈ d, ∀ j t b, ‖secondCoord (T j (t, b) : EuclideanSpace ℝ (Fin 4)) - c i‖ ≤ ε →
      j = i := fun i hi j t b h => by
    obtain ⟨q, -, hq⟩ := (hdot i hi).2.superset h
    exact (T.injective hq).1.symm
  have hsep : ∀ i ∈ d, ∀ j ∈ d, j ≠ i → ε < ‖c j - c i‖ := fun i hi j hj hji => by
    linarith [hcfg.2.2.2 _ (mem_image_of_mem c hj) _ (mem_image_of_mem c hi)
      fun e => hji (hinj hj hi e)]
  obtain ⟨z₀, hz₀, hz₀p⟩ := exists_offset_ne_spherePole T
  obtain ⟨k, σ, L₀, T₀, hσ, hT₀⟩ := exists_dots_tube hcfg hinj
  -- the parallels and their tubes
  set z : Fin n → ℂ := fun i => if i ∈ d then 0 else z₀
  obtain ⟨L₁, T₁, hT₁⟩ := T.exists_offset z (fun _ => 16) fun _ => by norm_num
  have hL₁ : ∀ i t, L₁ i t = T i (t, z i) := fun i t => by rw [← T₁.core, hT₁]; simp
  have hT₁p : ∀ i p, T₁ i p ≠ Knot.spherePole := fun i p => by
    rw [hT₁]
    by_cases hi : i ∈ d
    · refine ne_spherePole_of_norm_sub_le (hc1 i hi) ((hdot i hi).2.subset
        ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩)
      simp only [z, if_pos hi, zero_add]
      have := norm_radialShrink_lt (s := 16) (r := 1 / 4) (by norm_num) (by norm_num) p.2
      linarith
    · simp only [z, if_neg hi]
      exact hz₀p i _ _
  -- the round circles in place of the dotted components
  obtain ⟨L₂, T₂, hT₂d, hT₂u⟩ := T₁.exists_piecewise T₀ d σ hσ fun i j hj p q h => by
    refine hj ?_
    have := hR i i.2 j q.1 (z j + Knot.radialShrink 16 q.2)
      (by rw [← hT₁, ← h]; exact ((hT₀ i).1 p).le)
    exact this ▸ i.2
  have hT₂p : ∀ i p, T₂ i p ≠ Knot.spherePole := fun i p => by
    by_cases hi : i ∈ d
    · rw [hT₂d ⟨i, hi⟩]
      exact ne_spherePole_of_norm_sub_le (hc1 i hi) ((hT₀ ⟨i, hi⟩).1 p).le
    · rw [hT₂u i hi]
      exact hT₁p i p
  obtain ⟨k₁, rfl, -⟩ := Knot.Link.exists_toSphere_eq L₁ fun i t => T₁.core i t ▸ hT₁p i _
  obtain ⟨k₂, rfl, -⟩ := Knot.Link.exists_toSphere_eq L₂ fun i t => T₂.core i t ▸ hT₂p i _
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq T₂ hT₂p
  have hk₁ : ∀ i t, Knot.stereoInv (k₁ i t) = T i (t, z i) := hL₁
  have hk₁d : ∀ i ∈ d, ∀ t, Knot.stereoInv (k₁ i t) = L.toLink i t := fun i hi t => by
    rw [hk₁]
    simp [z, hi, T.core]
  have hk₂d : ∀ i, i ∈ d → ∀ t, (Knot.stereoInv (k₂ i t) : EuclideanSpace ℝ (Fin 4)) =
      overDisc ((Circle.exp t : ℂ), c i) := fun i hi t => by
    have h : Knot.stereoInv (k₂ i t) = T₂ i (t, 0) := (T₂.core i t).symm
    rw [h, hT₂d ⟨i, hi⟩]
    exact (hT₀ ⟨i, hi⟩).2.1 t
  have hk₂u : ∀ i ∉ d, k₂ i = k₁ i := fun i hi => funext fun t => Knot.stereoInv_injective <| by
    have h : Knot.stereoInv (k₂ i t) = T₂ i (t, 0) := (T₂.core i t).symm
    rw [h, hT₂u i hi]
    exact T₁.core i t
  -- framing numbers
  have hfr : ∀ i, (S.corePair i).linkingNumber 0 1 = L.framing i := fun i => by
    rw [← Knot.Tube.sphereLinkingNumber_corePair_toSphere, hS]
    by_cases hi : i ∈ d
    · obtain ⟨-, h0, w, hw, h1⟩ := hT₀ ⟨i, hi⟩
      rw [(hdot i hi).1]
      refine sphereLinkingNumber_eq_zero_of_dotCircles (c := ![c i, w])
        (fun a => ?_) (fun a t => ?_) 0 1
      · fin_cases a
        · simpa using by linarith [hc1 i hi]
        · simpa using hw
      · change (T₂ i (t, ((a : ℕ) : ℂ)) : EuclideanSpace ℝ (Fin 4)) = _
        rw [hT₂d ⟨i, hi⟩]
        fin_cases a
        · simpa using h0 t
        · simpa using h1 t
    · have hne : z₀ ≠ z₀ + Knot.radialShrink 16 1 := fun e => one_ne_zero
        (Knot.radialShrink_injective (s := 16) (by norm_num)
          ((left_eq_add.1 e).trans (Knot.radialShrink_zero 16).symm))
      rw [← hlk i hi, ← T.sphereLinkingNumber_curvePair_self i hne]
      refine congrArg (fun P : Knot.Link (𝓡 3) S3 2 => P.sphereLinkingNumber 0 1)
        (Knot.Link.ext fun a t => ?_)
      change T₂ i (t, ((a : ℕ) : ℂ)) = T (![i, i] a) (t, ![z₀, z₀ + Knot.radialShrink 16 1] a)
      rw [hT₂u i hi, hT₁]
      fin_cases a <;> simp [z, hi]
  obtain ⟨v, hv, hn⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply k₂.toPeriodOne L.framing
  set F : Canon.SpatialFramedLink := ⟨k₂.toPeriodOne, v, hv⟩
  have hτ : ∀ i t y, Canon.toSphereThree (S.toPeriodOne i (t, y)) =
      T₂ i (2 * Real.pi * t, y) := fun i t y => by
    rw [Knot.toSphereThree_eq_stereoInv, ← hS]
    rfl
  refine ⟨F, Equiv.refl _, S.toPeriodOne, z₀, hz₀, ?_, fun i hi => ⟨?_, ?_, fun t y => ?_⟩,
    fun i hi t y => ?_, ?_⟩
  · rw [show F.framingNumber = L.framing from funext hn]
    exact (S.hasTubeFramings_toPeriodOne_iff _).2 hfr
  · exact (hn i).trans (hdot i hi).1
  · have hp : Surjective fun t : ℝ => 2 * Real.pi * t :=
      fun y => ⟨y / (2 * Real.pi), mul_div_cancel₀ y (by positivity)⟩
    show range (k₂ i ∘ fun t : ℝ => 2 * Real.pi * t) = _
    rw [hp.range_comp]
    ext y
    have h := Set.ext_iff.1 (range_eq_setOf_secondCoord (by linarith [hc1 i hi])
      (hk₂d i hi)) (Knot.stereoInv y)
    rw [Knot.toSphereThree_eq_stereoInv]
    refine ⟨fun ⟨t, ht⟩ => h.1 ⟨t, congrArg Knot.stereoInv ht⟩, fun hy => ?_⟩
    obtain ⟨t, ht⟩ := h.2 hy
    exact ⟨t, Knot.stereoInv_injective ht⟩
  · change ‖secondCoord (Canon.toSphereThree (S.toPeriodOne i (t, y))).1 - c i‖ < ε
    rw [hτ, hT₂d ⟨i, hi⟩]
    exact (hT₀ ⟨i, hi⟩).1 _
  · change Canon.toSphereThree (S.toPeriodOne i (t, y)) = _
    rw [hτ, hT₂u i hi, hT₁]
    simp [z, hi]
  -- the winding numbers of the dotted components
  have hm : ∀ i, ∃ m : ℤ, m ≠ 0 ∧ (i ∉ d → m = 1) ∧ ∀ K : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 K → Periodic K (2 * Real.pi) →
      (i ∈ d → ∀ s, ε < ‖secondCoord (Knot.stereoInv (K s) : EuclideanSpace ℝ (Fin 4)) - c i‖) →
      Knot.linkingIntegral K (k₁ i) = m * Knot.linkingIntegral K (k₂ i) := fun i => by
    by_cases hi : i ∈ d
    · obtain ⟨m, hm0, hm⟩ := T.exists_linkingIntegral_eq_mul_dotCircle hε (hc1 i hi) (hdot i hi).2
        ((k₁.contDiff i).of_le (by simp)) ((k₂.contDiff i).of_le (by simp)) (hk₁d i hi) (hk₂d i hi)
      exact ⟨m, hm0, fun h => absurd hi h, fun K hK hp h => hm K hK hp (h hi)⟩
    · exact ⟨1, one_ne_zero, fun _ => rfl, fun K _ _ _ => by simp [hk₂u i hi]⟩
  choose m hm0 hm1 hm using hm
  -- outside the solid tori of the other dots
  have hout₁ : ∀ i j, i ≠ j → j ∈ d → ∀ s,
      ε < ‖secondCoord (Knot.stereoInv (k₁ i s) : EuclideanSpace ℝ (Fin 4)) - c j‖ :=
    fun i j hij hj s => lt_of_not_ge fun h => hij (hR j hj i s (z i) (hk₁ i s ▸ h))
  have hout₂ : ∀ i j, i ≠ j → j ∈ d → ∀ s,
      ε < ‖secondCoord (Knot.stereoInv (k₂ i s) : EuclideanSpace ℝ (Fin 4)) - c j‖ :=
    fun i j hij hj s => by
      by_cases hi : i ∈ d
      · rw [hk₂d i hi, secondCoord_overDisc]
        exact hsep j hj i hi hij
      · rw [hk₂u i hi]
        exact hout₁ i j hij hj s
  have hne : ∀ i j, i ≠ j → ∀ s t, k₁ j t ≠ k₂ i s := fun i j hij s t e => by
    by_cases hj : j ∈ d
    · have h1 : ‖secondCoord (Knot.stereoInv (k₁ j t) : EuclideanSpace ℝ (Fin 4)) - c j‖ ≤ ε :=
        (hdot j hj).2.subset ⟨(t, 0), ⟨trivial, by simp⟩, by rw [T.core, ← hk₁d j hj]⟩
      rw [e] at h1
      exact (hout₂ i j hij hj s).not_ge h1
    · rw [← hk₂u j hj] at e
      exact hij (k₂.injective e).1.symm
  -- the congruence
  set M := L.toLink.linkingMatrix L.framing
  set M' := k₂.toSphere.linkingMatrix L.framing
  have hM : M = diagonal m * M' * (diagonal m)ᵀ := by
    rw [diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [M, M', Knot.Link.linkingMatrix_apply_self]
      by_cases hi : i ∈ d
      · simp [(hdot i hi).1]
      · simp [hm1 i hi]
    simp only [M, M', Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_toSphere]
    have he : Injective ![i, j] := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all
    rw [← T.sphereLinkingNumber_curvePair_of_ne hij (z i) (z j),
      show T.curvePair i j (z i) (z j) (Or.inl hij) = k₁.toSphere.sublink ⟨![i, j], he⟩ from
        Knot.Link.ext fun a t => by
          rw [Knot.Link.sublink_apply]
          change T (![i, j] a) (t, ![z i, z j] a) = Knot.stereoInv (k₁ (![i, j] a) t)
          rw [hk₁]
          fin_cases a <;> rfl,
      Knot.Link.sphereLinkingNumber_sublink, Knot.Link.sphereLinkingNumber_toSphere]
    change k₁.linkingNumber i j = m i * k₂.linkingNumber i j * m j
    apply Int.cast_injective (α := ℝ)
    have hC : ∀ (γ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) a, ContDiff ℝ 1 (γ a) :=
      fun γ a => (γ.contDiff a).of_le (by simp)
    push_cast [Knot.Link.linkingNumber_cast _ hij]
    rw [Knot.linkingIntegral_symm (hC k₁ i) (hC k₁ j)
        (fun s t e => hij (k₁.injective e).1),
      hm i _ (hC k₁ j) (k₁.periodic j) (fun hi => hout₁ j i hij.symm hi),
      ← Knot.linkingIntegral_symm (hC k₂ i) (hC k₁ j) (fun s t => (hne i j hij s t).symm),
      hm j _ (hC k₂ i) (k₂.periodic i) (fun hj => hout₂ i j hij hj)]
    ring
  have hdet : (diagonal m).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hm0 i
  have hM' : (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere.toLink.linkingMatrix
      (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere.framing = M' := by
    rw [show M' = k₂.toSphere.linkingMatrix L.framing from rfl]
    refine congrArg₂ (fun (K : Knot.Link (𝓡 3) S3 n) f => K.linkingMatrix f) ?_ (funext hn)
    exact congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne k₂)
  have hpos : (M'.map (Int.cast : ℤ → ℝ)).posInertia = F.sigmaPos := by
    rw [← hM']
    exact Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne F _
  have hneg : (M'.map (Int.cast : ℤ → ℝ)).negInertia = F.sigmaNeg := by
    rw [← hM']
    exact Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne F _
  rw [hM, Matrix.posInertia_map_intCast_mul_mul_transpose (k₂.toSphere.linkingMatrix_isSymm _)
      _ hdet, Matrix.negInertia_map_intCast_mul_mul_transpose
      (k₂.toSphere.linkingMatrix_isSymm _) _ hdet, hpos, hneg]
  rfl

end Kirby

end
