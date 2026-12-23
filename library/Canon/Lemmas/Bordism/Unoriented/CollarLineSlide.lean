/-
A diffeomorphism of a bordism which moves the lines of a collar within themselves is a slide.
-/
import Canon.Lemmas.Bordism.Unoriented.MappingCylinderSlide
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus

/-!
# Diffeomorphisms which move the lines of a collar

Let `f` be a collar in a bordism `W`: an injective local diffeomorphism from `[0, ∞) × Y`.  A
diffeomorphism of `W` which agrees with `f` near the boundary, moves every line `t ↦ f (t, y)`
within itself, all lines in the same way, and fixes the points beyond a bounded width of the
collar is a slide, so that its mapping cylinder is equivalent to the cylinder over `W`
(`Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_of_slide`).

Two isomorphisms from a gluing of `W` and a cylinder onto `W` which both squeeze `W` into itself
along a collar, and fill the room with the cylinder, segment by segment, differ by such a
diffeomorphism: the classes of their mapping cylinders are the same.  This is why the unit
constraints of the bordism bicategory do not depend on the squeeze.

## Main results

* `Manifold.exists_collarTwist_shrunkCollar_eq`: the twist along a collar which has been cut
  down moves every line of the collar within itself, all lines in the same way.
* `Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_of_collar_lines`
* `Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeOut`,
  `Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeIn`
* `Unoriented.BordismB.eq_of_cylinderCollars`: a chart of a bordism onto `[0, 1] × N` is
  determined by what it does on the two collars, when these are the collars of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter
open _root_.BordismB (cylinderInCollar cylinderOutCollar)

namespace Manifold

variable {N W : Type*} {f : EuclideanHalfSpace 1 × N → W} {δ : ℝ}

/-- A point `f (t, y)` of a line of the collar `f` lies on the collar cut down to the width `δ`
only if the whole level `t` does: then `t` is a value of the shrinking function. -/
theorem exists_halfLineMap_shrink_eq_of_mem_range_shrunkCollar (hinj : Injective f)
    {t : EuclideanHalfSpace 1} {y : N} (h : f (t, y) ∈ range (shrunkCollar f δ)) :
    ∃ t₀, halfLineMap (SmoothReparam.shrink δ) t₀ = t := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.1, (Prod.mk.inj (hinj hp)).1⟩

/-- The twist along the collar `f` cut down to the width `δ` moves the lines of `f` within
themselves, all of them in the same way: the level `t` goes to a level `t'`. -/
theorem exists_collarTwist_shrunkCollar_eq (hinj : Injective f) (hδ : 0 < δ) (Φ : ℝ → ℝ)
    (t : EuclideanHalfSpace 1) :
    ∃ t', ∀ y, collarTwist (shrunkCollar f δ) Φ (f (t, y)) = f (t', y) := by
  by_cases h : ∃ t₀, halfLineMap (SmoothReparam.shrink δ) t₀ = t
  · obtain ⟨t₀, rfl⟩ := h
    exact ⟨halfLineMap (SmoothReparam.shrink δ) (halfLineMap Φ t₀), fun y =>
      collarTwist_apply (injective_shrunkCollar hinj hδ) Φ (t₀, y)⟩
  · exact ⟨t, fun y => collarTwist_of_notMem_range
      (fun hy => h (exists_halfLineMap_shrink_eq_of_mem_range_shrunkCollar hinj hy)) Φ⟩

end Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- Two squeezes differ by a map which moves lines to lines.  Let `Z` be covered by a copy of
`W`, by `a`, and a copy of `K`, by `b`, and let `p` and `p'` be bijections from `Z` onto `W`
which both carry the copy of `W` into `W` moving every line of the collar `f` within itself and
fixing the points beyond a bounded width of `f`, and carry the copy of `K` into the lines of
`f`, the fibre of `e` over a point of the segment going to a level.  Then `p'` after the inverse
of `p` moves every level of `f` to a level, and fixes the points beyond a bounded width. -/
theorem exists_lines_of_squeezes {W Z K Y : Type*} {f : EuclideanHalfSpace 1 × Y → W}
    (hf : Injective f) {a : W → Z} {b : K → Z} (hcover : range a ∪ range b = univ)
    {e : K → Icc (0 : ℝ) 1 × Y} (he : Surjective e) (p p' : Z ≃ W)
    {σ σ' : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {β β' : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} {T T' : ℝ}
    (h₁ : ∀ c, p (b c) = f (β (e c).1, (e c).2))
    (h₂ : ∀ t y, p (a (f (t, y))) = f (σ t, y))
    (h₃ : ∀ w, w ∉ f '' {q | q.1.1 0 < T} → p (a w) = w)
    (h₁' : ∀ c, p' (b c) = f (β' (e c).1, (e c).2))
    (h₂' : ∀ t y, p' (a (f (t, y))) = f (σ' t, y))
    (h₃' : ∀ w, w ∉ f '' {q | q.1.1 0 < T'} → p' (a w) = w) :
    (∀ s, ∃ s', ∀ y, p' (p.symm (f (s, y))) = f (s', y)) ∧
      ∀ w, w ∉ f '' {q | q.1.1 0 < max T T'} → p' (p.symm w) = w := by
  refine ⟨fun s => ?_, fun w hw => ?_⟩
  · rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
    · exact ⟨s, fun y => (hY.false y).elim⟩
    rcases (hcover ▸ mem_univ (p.symm (f (s, y₀))) : p.symm (f (s, y₀)) ∈ _ ∪ _) with
      ⟨w, hw⟩ | ⟨c, hc⟩
    · have hw' : p (a w) = f (s, y₀) := by rw [hw, Equiv.apply_symm_apply]
      by_cases hr : w ∈ range f
      · obtain ⟨⟨t, y₁⟩, rfl⟩ := hr
        rw [h₂] at hw'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf hw')
        exact ⟨σ' t, fun y => by rw [← h₂ t y, Equiv.symm_apply_apply, h₂']⟩
      · exact absurd ⟨(s, y₀), hw'.symm.trans (h₃ w fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩)⟩ hr
    · have hc' : p (b c) = f (s, y₀) := by rw [hc, Equiv.apply_symm_apply]
      rw [h₁] at hc'
      obtain ⟨hs, -⟩ := Prod.mk.inj (hf hc')
      refine ⟨β' (e c).1, fun y => ?_⟩
      obtain ⟨c', hc'⟩ := he ((e c).1, y)
      have h : f (s, y) = p (b c') := by rw [h₁, hc', hs]
      rw [h, Equiv.symm_apply_apply, h₁', hc']
  · have h : p (a w) = w :=
      h₃ w fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_max_of_lt_left (show q.1.1 0 < T from hq), hqw⟩
    rw [(Equiv.symm_apply_eq p).2 h.symm]
    exact h₃' w fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_max_of_lt_right (show q.1.1 0 < T' from hq), hqw⟩

/-- A chart of a bordism `K` onto the product `[0, 1] × N` in which the two collars of `K` are
the collars of the cylinder is determined by this: the images of the two collars are dense. -/
theorem eq_of_cylinderCollars {K : BordismB N N}
    (e e' : K.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier))
    (h₁ : ∀ q, e (K.inCollar q) = cylinderInCollar N.carrier q)
    (h₂ : ∀ q, e (K.outCollar q) = cylinderOutCollar N.carrier q)
    (h₁' : ∀ q, e' (K.inCollar q) = cylinderInCollar N.carrier q)
    (h₂' : ∀ q, e' (K.outCollar q) = cylinderOutCollar N.carrier q) : e = e' := by
  have hclosed : IsClosed {c : K.carrier | e c = e' c} :=
    isClosed_eq e.continuous e'.continuous
  -- the two charts agree where the segment coordinate is not `1 / 2`
  have hoff : ∀ c, ((e c).1 : ℝ) ≠ 1 / 2 → e c = e' c := by
    intro c hc
    rcases lt_or_gt_of_ne hc with h | h
    · obtain ⟨q, hq⟩ : e c ∈ range (cylinderInCollar N.carrier) := by
        rw [_root_.BordismB.range_cylinderInCollar]
        exact h
      obtain rfl : K.inCollar q = c := e.injective ((h₁ q).trans hq)
      rw [h₁, h₁']
    · obtain ⟨q, hq⟩ : e c ∈ range (cylinderOutCollar N.carrier) := by
        rw [_root_.BordismB.range_cylinderOutCollar]
        exact h
      obtain rfl : K.outCollar q = c := e.injective ((h₂ q).trans hq)
      rw [h₂, h₂']
  refine Diffeomorph.ext fun c => ?_
  by_cases hc : ((e c).1 : ℝ) = 1 / 2
  · -- a point of the middle level is a limit of points above it
    have hu : ∀ n : ℕ, (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun n => by
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨by linarith, by linarith⟩
    have hlim : Tendsto (fun n : ℕ => e.symm ((⟨_, hu n⟩ : Icc (0 : ℝ) 1), (e c).2)) atTop
        (𝓝 c) := by
      have h3 : Tendsto (fun n : ℕ => (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ)) atTop
          (𝓝 (1 / 2)) := by
        have h4 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
        simpa using h4
      have h5 : Tendsto (fun n : ℕ => ((⟨_, hu n⟩ : Icc (0 : ℝ) 1), (e c).2)) atTop
          (𝓝 (e c)) := by
        have h6 : e c = ((e c).1, (e c).2) := rfl
        rw [h6]
        refine Filter.Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
        rw [hc]
        exact h3
      have h7 := (e.symm.continuous.tendsto (e c)).comp h5
      rwa [e.symm_apply_apply] at h7
    refine hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hoff _ ?_)
    rw [e.apply_symm_apply]
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    show (1 / 2 + 1 / ((n : ℝ) + 1) / 2 : ℝ) ≠ 1 / 2
    linarith
  · exact hoff c hc

namespace TwoBordism

/-- **A diffeomorphism which moves the lines of a collar within themselves is a slide.**  Let
`f` be an injective local diffeomorphism from `[0, ∞) × Y` into the bordism `W`, and `q` a
diffeomorphism of `W` which agrees with the collars of the ends near the boundary, is the
identity on `f` near the boundary, moves every level of `f` to a level, and fixes the points
off the part of `f` below the height `T`.  Then the class of the mapping cylinder of `q` is the
class of the cylinder over `W`. -/
theorem Class.mk_mappingCylinder_of_collar_lines {Y : ClosedManifold m} (W : BordismB M N)
    {f : EuclideanHalfSpace 1 × Y.carrier → W.carrier}
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f) (hfinj : Injective f)
    (q : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier)
    (hnear : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
      q (f p) = f p)
    (hline : ∀ s, ∃ s', ∀ y, q (f (s, y)) = f (s', y)) {T : ℝ}
    (hfix : ∀ w, w ∉ f '' {p | p.1.1 0 < T} → q w = w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (W.inCollar p) = W.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      q (W.outCollar p) = W.outCollar p) :
    Class.mk (TwoBordism.mappingCylinder q hin hout) = Class.id W := by
  -- the chart: the lines of the collar, away from the end
  let c : ℝ × Y.carrier → W.carrier := fun p => f (halfLineMk (Real.exp p.1), p.2)
  have hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
      (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := Y.carrier)
        isRealCoord_halfLine (U := univ) (V := Ioi 0) isOpen_univ isOpen_Ioi (φ := Real.exp)
        (ψ := Real.log) Real.contDiff_exp.contDiffOn
        (Real.contDiffOn_log.mono fun s hs => ne_of_gt hs)
        (fun t _ _ => ⟨Real.exp_pos t, (Real.exp_pos t).le⟩) (fun s _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t _ _ => Real.log_exp t) (fun s hs _ => Real.exp_log hs) (p := p) (mem_univ _))
      (hf _)
  have hcoord : ∀ r : ℝ, halfLineCoord (halfLineMk (Real.exp r)) = Real.exp r := fun r =>
    halfLineCoord_mk_of_nonneg (Real.exp_pos r).le
  have hcinj : Injective c := by
    intro p p' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hfinj h)
    have h3 := congrArg halfLineCoord h1
    rw [hcoord, hcoord] at h3
    exact Prod.ext (Real.exp_injective h3) h2
  obtain ⟨ε, hε, hqε⟩ := hnear
  -- the function of the line by which the lines are moved
  have hL : ∃ L : ℝ → ℝ, (∀ r y, q (c (r, y)) = c (L r, y)) ∧
      (∀ r, r ≤ Real.log (ε / 2) → L r = r) ∧ ∀ r, Real.log (max T 1) ≤ r → L r = r := by
    rcases isEmpty_or_nonempty Y.carrier with hY | ⟨⟨y₀⟩⟩
    · exact ⟨_root_.id, fun r y => (hY.false y).elim, fun _ _ => rfl, fun _ _ => rfl⟩
    have key : ∀ r, ∃ r', ∀ y, q (c (r, y)) = c (r', y) := by
      intro r
      obtain ⟨s', hs'⟩ := hline (halfLineMk (Real.exp r))
      have hpos : 0 < halfLineCoord s' := by
        by_contra hcon
        have h0 : halfLineCoord s' = 0 :=
          le_antisymm (not_lt.1 hcon) (halfLineCoord_nonneg s')
        have h1 : q (f (s', y₀)) = f (s', y₀) := hqε (s', y₀) (lt_of_eq_of_lt h0 hε)
        have h2 := congrArg halfLineCoord
          (Prod.mk.inj (hfinj (q.injective ((hs' y₀).trans h1.symm)))).1
        rw [hcoord, h0] at h2
        exact (Real.exp_pos r).ne' h2
      refine ⟨Real.log (halfLineCoord s'), fun y => (hs' y).trans ?_⟩
      change _ = f (halfLineMk (Real.exp (Real.log (halfLineCoord s'))), y)
      rw [Real.exp_log hpos, halfLineMk_coord]
    choose L hL using key
    have hfixed : ∀ r, q (c (r, y₀)) = c (r, y₀) → L r = r := fun r h =>
      (Prod.mk.inj (hcinj ((hL r y₀).symm.trans h))).1
    refine ⟨L, hL, fun r hr => hfixed r (hqε _ ?_), fun r hr => hfixed r (hfix _ ?_)⟩
    · change halfLineCoord (halfLineMk (Real.exp r)) < ε
      rw [hcoord]
      have h1 : Real.exp r ≤ ε / 2 := by
        rw [← Real.exp_log (half_pos hε)]
        exact Real.exp_le_exp.2 hr
      linarith
    · have h1 : max T 1 ≤ Real.exp r := by
        rw [← Real.exp_log (lt_max_of_lt_right one_pos)]
        exact Real.exp_le_exp.2 hr
      rintro ⟨p, hp, hpe⟩
      obtain rfl := hfinj hpe
      have h2 : halfLineCoord (halfLineMk (Real.exp r)) < T := hp
      rw [hcoord] at h2
      linarith [le_max_left T 1]
  obtain ⟨L, hL, ha, hb⟩ := hL
  refine Class.mk_mappingCylinder_of_slide hc hcinj ha hb q hL (fun w hw => ?_) hin hout
  by_cases hw' : w ∈ range f
  · obtain ⟨p, rfl⟩ := hw'
    refine hqε p (lt_of_le_of_lt (not_lt.1 fun hpos : 0 < halfLineCoord p.1 =>
      hw ⟨(Real.log (halfLineCoord p.1), p.2), ?_⟩) hε)
    change f (halfLineMk (Real.exp (Real.log (halfLineCoord p.1))), p.2) = _
    rw [Real.exp_log hpos, halfLineMk_coord]
  · exact hfix w fun ⟨p, _, hp⟩ => hw' ⟨_, hp⟩

namespace Class

/-- **Two squeezes along the outgoing collar have the same class.**  Let `Z` be covered by a
copy of `W` and a copy of `K`, and let `p` and `p'` be isomorphisms of bordisms from `Z` onto
`W` which both carry the copy of `W` into `W` moving every line of the outgoing collar within
itself and fixing the points beyond a bounded width of the collar, and carry the copy of `K`
into the lines of the collar, the fibre of `e` over a point of the segment going to a level.
Then the mapping cylinders of `p` and `p'` have the same class. -/
theorem ofDiffeo_eq_of_squeezeOut {W Z : BordismB M N} {K : BordismB N N}
    {j₁ : W.carrier → Z.carrier} {j₂ : K.carrier → Z.carrier}
    (hcover : range j₁ ∪ range j₂ = univ) {e : K.carrier → Icc (0 : ℝ) 1 × N.carrier}
    (he : Surjective e) (p p' : CollarDiffeo Z W)
    {σ σ' : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {β β' : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} {T T' : ℝ}
    (h₁ : ∀ c, p (j₂ c) = W.outCollar (β (e c).1, (e c).2))
    (h₂ : ∀ t y, p (j₁ (W.outCollar (t, y))) = W.outCollar (σ t, y))
    (h₃ : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T} → p (j₁ w) = w)
    (h₁' : ∀ c, p' (j₂ c) = W.outCollar (β' (e c).1, (e c).2))
    (h₂' : ∀ t y, p' (j₁ (W.outCollar (t, y))) = W.outCollar (σ' t, y))
    (h₃' : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T'} → p' (j₁ w) = w) :
    ofDiffeo p' = ofDiffeo p := by
  obtain ⟨hline, hfix⟩ := exists_lines_of_squeezes W.injective_outCollar hcover he
    p.toDiffeomorph.toEquiv p'.toDiffeomorph.toEquiv h₁ h₂ h₃ h₁' h₂' h₃'
  exact ofDiffeo_eq_of_symm_trans (Class.mk_mappingCylinder_of_collar_lines W
    W.isLocalDiffeomorph_outCollar W.injective_outCollar (p.symm.trans p').toDiffeomorph
    (p.symm.trans p').outCollar hline hfix _ _)

/-- **Two squeezes along the incoming collar have the same class.**  Let `Z` be covered by a
copy of `K` and a copy of `W`, and let `p` and `p'` be isomorphisms of bordisms from `Z` onto
`W` which both carry the copy of `W` into `W` moving every line of the incoming collar within
itself and fixing the points beyond a bounded width of the collar, and carry the copy of `K`
into the lines of the collar, the fibre of `e` over a point of the segment going to a level.
Then the mapping cylinders of `p` and `p'` have the same class. -/
theorem ofDiffeo_eq_of_squeezeIn {W Z : BordismB M N} {K : BordismB M M}
    {j₁ : K.carrier → Z.carrier} {j₂ : W.carrier → Z.carrier}
    (hcover : range j₁ ∪ range j₂ = univ) {e : K.carrier → Icc (0 : ℝ) 1 × M.carrier}
    (he : Surjective e) (p p' : CollarDiffeo Z W)
    {σ σ' : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {β β' : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} {T T' : ℝ}
    (h₁ : ∀ c, p (j₁ c) = W.inCollar (β (e c).1, (e c).2))
    (h₂ : ∀ t x, p (j₂ (W.inCollar (t, x))) = W.inCollar (σ t, x))
    (h₃ : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T} → p (j₂ w) = w)
    (h₁' : ∀ c, p' (j₁ c) = W.inCollar (β' (e c).1, (e c).2))
    (h₂' : ∀ t x, p' (j₂ (W.inCollar (t, x))) = W.inCollar (σ' t, x))
    (h₃' : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T'} → p' (j₂ w) = w) :
    ofDiffeo p' = ofDiffeo p := by
  obtain ⟨hline, hfix⟩ := exists_lines_of_squeezes W.injective_inCollar
    ((union_comm _ _).trans hcover) he p.toDiffeomorph.toEquiv p'.toDiffeomorph.toEquiv
    h₁ h₂ h₃ h₁' h₂' h₃'
  exact ofDiffeo_eq_of_symm_trans (Class.mk_mappingCylinder_of_collar_lines W
    W.isLocalDiffeomorph_inCollar W.injective_inCollar (p.symm.trans p').toDiffeomorph
    (p.symm.trans p').inCollar hline hfix _ _)

end Class

end TwoBordism

end BordismB

end

end Unoriented
