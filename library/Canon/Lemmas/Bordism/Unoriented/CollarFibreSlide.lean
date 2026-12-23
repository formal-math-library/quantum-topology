/-
A diffeomorphism of a bordism which moves each line of a collar within itself is isotopic to the
identity.
-/
import Canon.Lemmas.Bordism.Unoriented.CollarLineSlide
import Canon.Lemmas.Manifold.FibreSlide

/-!
# Diffeomorphisms which move each line of a collar within itself

Let `f` be a collar in a bordism `W`.  A diffeomorphism of `W` which is the identity on `f` near
the boundary, moves every line `t ↦ f (t, y)` within itself, each line in its own way, and fixes
the points beyond a bounded width of the collar has a mapping cylinder equivalent to the cylinder
over `W`.  So two isomorphisms of bordisms which differ by such a diffeomorphism have the same
class of mapping cylinders.

## Main results

* `Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_of_collar_fibres`
* `Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_inFibres`,
  `Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_outFibres`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m}

/-- The cylinder is equivalent to the mapping cylinder of a fibrewise slide. -/
theorem cylinder_equiv_mappingCylinder_of_fibreSlide {X : BordismB M N} {Y : ClosedManifold m}
    {c : ℝ × Y.carrier → X.carrier}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    {L : ℝ × Y.carrier → ℝ} {a b : ℝ} (ha : ∀ r y, r ≤ a → L (r, y) = r)
    (hb : ∀ r y, b ≤ r → L (r, y) = r)
    (q : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier)
    (hq : ∀ p, q (c p) = c (L p, p.2)) (hq' : ∀ w, w ∉ range c → q w = w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (X.inCollar p) = X.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      q (X.outCollar p) = X.outCollar p) :
    (TwoBordism.cylinder X).Equiv (TwoBordism.mappingCylinder q hin hout) := by
  obtain ⟨ψ, h0, h1, hfix⟩ :=
    Manifold.exists_diffeomorph_segment_prod_of_fibreSlide hc hinj ha hb q hq hq'
  obtain ⟨ε₁, hε₁, hin'⟩ := hin
  obtain ⟨ε₂, hε₂, hout'⟩ := hout
  have hprofile : ∀ t : EuclideanHalfSpace 1, t.1 0 < min 1 (min ε₁ ε₂) →
      _root_.BordismB.collarProfile (halfLineCoord t) ≤ 1 / 3 := by
    intro t ht
    have h0 : 0 ≤ halfLineCoord t := halfLineCoord_nonneg t
    have h1 : halfLineCoord t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    unfold _root_.BordismB.collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨ψ, min 1 (min ε₁ ε₂), lt_min one_pos (lt_min hε₁ hε₂), fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · refine h0 (_root_.BordismB.cylinderInCollar X.carrier p) ?_
    rw [_root_.BordismB.cylinderInCollar_fst]
    exact hprofile p.1 hp
  · refine h1 (_root_.BordismB.cylinderOutCollar X.carrier p) ?_
    rw [_root_.BordismB.cylinderOutCollar_fst]
    linarith [hprofile p.1 hp]
  · exact hfix _ (hin' (p.1, (cylinderDiffeomorph M p.2).2)
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))))
  · exact hfix _ (hout' (p.1, (cylinderDiffeomorph N p.2).2)
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))))

/-- **A diffeomorphism which moves each line of a collar within itself.**  Let `f` be an injective
local diffeomorphism from `[0, ∞) × Y` into `W` and `q` a diffeomorphism of `W` which agrees with
the collars of the ends near the boundary, is the identity on `f` near the boundary, moves every
point of `f` along its line, and fixes the points off the part of `f` below the height `T`.  Then
the class of the mapping cylinder of `q` is the class of the cylinder over `W`. -/
theorem Class.mk_mappingCylinder_of_collar_fibres {Y : ClosedManifold m} (W : BordismB M N)
    {f : EuclideanHalfSpace 1 × Y.carrier → W.carrier}
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f) (hfinj : Injective f)
    (q : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier)
    (hnear : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
      q (f p) = f p)
    (hline : ∀ p, ∃ s', q (f p) = f (s', p.2)) {T : ℝ}
    (hfix : ∀ w, w ∉ f '' {p | p.1.1 0 < T} → q w = w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (W.inCollar p) = W.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      q (W.outCollar p) = W.outCollar p) :
    Class.mk (TwoBordism.mappingCylinder q hin hout) = Class.id W := by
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
  have key : ∀ p : ℝ × Y.carrier, ∃ r', q (c p) = c (r', p.2) := by
    rintro ⟨r, y⟩
    obtain ⟨s', hs'⟩ := hline (halfLineMk (Real.exp r), y)
    have hpos : 0 < halfLineCoord s' := by
      by_contra hcon
      have h0 : halfLineCoord s' = 0 := le_antisymm (not_lt.1 hcon) (halfLineCoord_nonneg s')
      have h1 : q (f (s', y)) = f (s', y) := hqε (s', y) (lt_of_eq_of_lt h0 hε)
      have h2 := congrArg halfLineCoord
        (Prod.mk.inj (hfinj (q.injective (hs'.trans h1.symm)))).1
      rw [hcoord, h0] at h2
      exact (Real.exp_pos r).ne' h2
    refine ⟨Real.log (halfLineCoord s'), hs'.trans ?_⟩
    change _ = f (halfLineMk (Real.exp (Real.log (halfLineCoord s'))), y)
    rw [Real.exp_log hpos, halfLineMk_coord]
  choose L hL using key
  have hfixed : ∀ r y, q (c (r, y)) = c (r, y) → L (r, y) = r := fun r y h =>
    (Prod.mk.inj (hcinj ((hL (r, y)).symm.trans h))).1
  refine (Class.mk_eq_mk_iff.2 (cylinder_equiv_mappingCylinder_of_fibreSlide hc hcinj
    (L := L) (a := Real.log (ε / 2)) (b := Real.log (max T 1))
    (fun r y hr => hfixed r y (hqε _ ?_)) (fun r y hr => hfixed r y (hfix _ ?_)) q hL
    (fun w hw => ?_) hin hout)).symm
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
  · by_cases hw' : w ∈ range f
    · obtain ⟨p, rfl⟩ := hw'
      refine hqε p (lt_of_le_of_lt (not_lt.1 fun hpos : 0 < halfLineCoord p.1 =>
        hw ⟨(Real.log (halfLineCoord p.1), p.2), ?_⟩) hε)
      change f (halfLineMk (Real.exp (Real.log (halfLineCoord p.1))), p.2) = _
      rw [Real.exp_log hpos, halfLineMk_coord]
    · exact hfix w fun ⟨p, _, hp⟩ => hw' ⟨_, hp⟩

namespace Class

/-- Two isomorphisms of bordisms which differ by a map moving each line of the incoming collar
within itself and fixing the points beyond a bounded width have the same class. -/
theorem ofDiffeo_eq_of_inFibres {W Z : BordismB M N} (p p' : CollarDiffeo Z W) {T : ℝ}
    (hline : ∀ t x, ∃ t', p' (p.symm (W.inCollar (t, x))) = W.inCollar (t', x))
    (hfix : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T} → p' (p.symm w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_symm_trans (Class.mk_mappingCylinder_of_collar_fibres W
    W.isLocalDiffeomorph_inCollar W.injective_inCollar (p.symm.trans p').toDiffeomorph
    (p.symm.trans p').inCollar (fun q => hline q.1 q.2) hfix _ _)

/-- Two isomorphisms of bordisms which differ by a map moving each line of the outgoing collar
within itself and fixing the points beyond a bounded width have the same class. -/
theorem ofDiffeo_eq_of_outFibres {W Z : BordismB M N} (p p' : CollarDiffeo Z W) {T : ℝ}
    (hline : ∀ t y, ∃ t', p' (p.symm (W.outCollar (t, y))) = W.outCollar (t', y))
    (hfix : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T} → p' (p.symm w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_symm_trans (Class.mk_mappingCylinder_of_collar_fibres W
    W.isLocalDiffeomorph_outCollar W.injective_outCollar (p.symm.trans p').toDiffeomorph
    (p.symm.trans p').outCollar (fun q => hline q.1 q.2) hfix _ _)

end Class

end TwoBordism

end BordismB

end

end Unoriented
