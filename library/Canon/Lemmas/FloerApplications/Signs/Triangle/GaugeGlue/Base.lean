/-
The laws of gluing where the scaling starts.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Law
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.ScaledGlue
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Exists

/-!
# Gluing where the scaling starts

A static representative, moved to the family `i`, has a static gauge and a framing seen in a
window, and so has a static strip.  For these the signs read in gauges multiply under gluing at
each of the corners, on the glued representative moved to the family `i`.

## Main results

* `FarFloer.Signs.exists_base_incoming`, `FarFloer.Signs.exists_base_outgoing`,
  `FarFloer.Signs.exists_base_corner`: the three bases.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsTriangleStatic triangleTargets triangleSections triangleForms triangleOperator)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner
  incomingBorder outgoingBorder cornerBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A representative that is static beyond a time is static beyond a larger one. -/
theorem isStaticBeyond_mono {q : StripRep d X} {R M : ℝ} (h : q.IsStaticBeyond R) (hM : R ≤ M) :
    q.IsStaticBeyond M :=
  fun s t t' ht h1 h2 => h s t t' ht (hM.trans h1) (hM.trans h2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A field that is constant near the corners is so nearer to them. -/
theorem staticCorners_mono {α : Type*} {G : ℝ × ℝ → α} {R M : ℝ} (hM : R ≤ M)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, G (s, t) = G (s, -R) ∧ G (s, -t) = G (s, R) ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R))) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -M, G (s, t) = G (s, -M) ∧ G (s, -t) = G (s, M) ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -M)) := fun s hs t ht => by
  obtain ⟨a1, a2, a3⟩ := h s hs t (ht.trans (neg_le_neg hM))
  obtain ⟨b1, b2, b3⟩ := h s hs (-M) (neg_le_neg hM)
  rw [neg_neg] at b2
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x' x y' y v v' : X}
  {r r' : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {R : ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- A static representative moved to the family `i` has a static gauge and a windowed framing. -/
theorem exists_scaled_base (hF : F.ExtendsLocally)
    (h0 : IsOverTriangle (scaledTriangleRep r K 0) (scaledFamily 0 K) ψ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) :
    IsTriangleStatic (scaledTriangleRep r K 0) (scaledFamily 0 K)
        (FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jab)
        (FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jbc)
        (FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jac) (max R 2) ∧
      ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R' : ℝ) (f : StripBorder d) (ρ : ℝ),
        IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
          G (cornerPoint (s, t)) = G (cornerPoint (s, -R'))) ∧
        f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
          (triangleForms d) ∧
        IsTriangleWindowed f ρ := by
  have hK := isComplexFamily_scaledFamily_zero K
  have hst₀ := isTriangleStatic_scaledTriangleRep (t := 0) hst fun p hp => by
    have e : ContactIndependence.frameStructure r (scaledFamily 0 K) p =
        FloerAnalysis.Orientation.frameStructure (scaledTriangleRep r K 0) p :=
      hK.frameStructure_eq (r := scaledTriangleRep r K 0) hp
    rw [e]
    exact triangleStructure_mul_self h0 hp
  obtain ⟨k, G, hG, hGs⟩ := exists_triangle_gauge
    (Jab := FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jab)
    (Jbc := FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jbc)
    (Jac := FloerAnalysis.Scaling.scaledPath (fun _ _ => 0) Jac) hF h0 hK
  obtain ⟨R', hR'⟩ := hGs _ hst₀
  obtain ⟨f, ρ, hf, hfw⟩ := hG.exists_framing_windowed h0 hK
  exact ⟨hst₀, k, G, R', f, ρ, hG, hR', hf, hfw⟩

/-- **The base at the first corner.** -/
theorem exists_base_incoming (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn) {φ : WhitneyClass Tα Tβ x' x}
    (hr' : r'.IsOver φ) (h0 : IsOverTriangle (scaledTriangleRep r K 0) (scaledFamily 0 K) ψ)
    (hst' : r'.IsStaticBeyond R) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R)) :
    ∃ (k' k : ℤ) (G' G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f' f : StripBorder d) (ρ : ℝ),
      IsGauge F.ab r' x' x k' G' ∧
      IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
      f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      IsWindowed f' ρ ∧ IsTriangleWindowed f ρ ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x' y v,
        IsOverTriangle (scaledTriangleRep (glueIncoming r' r T) K 0) (scaledFamily 0 K) χ →
          ∃ G'', IsTriangleGauge F (scaledTriangleRep (glueIncoming r' r T) K 0) x' y v (k + k')
              G'' ∧
            triangleGaugeSign sgn F (scaledTriangleRep (glueIncoming r' r T) K 0) x' y v (k + k')
                G'' ((incomingBorder f' T).append f) =
              (-1) ^ (f'.m * (f.m + f.n)) *
                (gaugeSign s F.ab r' x' x k' G' f' *
                  triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f) := by
  obtain ⟨hst₀, k, G, R₁, f, ρ₁, hG, hGst, hf, hfw⟩ := exists_scaled_base hF h0 hst
  obtain ⟨k', G', hG', hGs'⟩ := exists_gauge hF.1 hr'
  obtain ⟨R₂, hR₂⟩ := hGs' R hst'
  obtain ⟨f', ρ₂, hf', hf'w⟩ := exists_framing_windowed
    (hI.realises two_lt_four four_ne_top hF.1 hr')
    (hI.isFredholm two_lt_four four_ne_top hF.1 hr')
  have hR0 : 0 ≤ R := zero_le_one.trans hst.1
  obtain ⟨T₀, hT₀⟩ := exists_triangleGaugeSign_glueIncoming (R := max R 2) (R' := max R₁ R₂)
    hI hF.1 hs hsgn hr' h0 (isComplexFamily_scaledFamily_zero K) hG' hG
    (isStaticBeyond_mono hst' (le_max_left _ _)) hst₀
    (fun u hu => by
      show r'.frame (u, max R 2) = r.frame (u, -max R 2)
      rw [(hst' u (max R 2) R (mul_nonneg (hR0.trans (le_max_left _ _)) hR0)
        (((le_abs_self _).trans' (le_max_left R 2))) (le_abs_self R)).2.1,
        ((hst.2 u hu (-max R 2) (neg_le_neg (le_max_left _ _))).1).2.1]
      exact hseam u hu)
    (fun u hu t t' h ht ht' =>
      hR₂ u hu t t' h ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht'))
    (staticCorners_mono (le_max_left _ _) hGst) hf' hf hf'w hfw
  refine ⟨k', k, G', G, f', f, max ρ₁ ρ₂, hG', hG, hf', hf,
    ⟨fun j q hq => hf'w.vector j q ((le_max_right _ _).trans hq), fun i =>
      let ⟨q, l, h1, h2, h3⟩ := hf'w.equation i
      ⟨q, l, h1, h2.trans_le (le_max_right _ _), h3⟩⟩,
    hfw.mono (le_max_left _ _), max T₀ 1, fun T hT χ hχ => ?_⟩
  rw [scaledTriangleRep_glueIncoming ((le_max_right _ _).trans hT)] at hχ ⊢
  exact hT₀ T ((le_max_left _ _).trans hT) χ hχ

/-- **The base at the last corner.** -/
theorem exists_base_outgoing (hI : IsTamedPath Tα Tγ (complexPath d X)) (hF : F.ExtendsLocally)
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn) {φ : WhitneyClass Tα Tγ v v'}
    (h0 : IsOverTriangle (scaledTriangleRep r K 0) (scaledFamily 0 K) ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R)) :
    ∃ (k k' : ℤ) (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d) (ρ : ℝ),
      IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
      IsGauge F.ac r' v v' k' G' ∧
      f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      IsTriangleWindowed f ρ ∧ IsWindowed f' ρ ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v',
        IsOverTriangle (scaledTriangleRep (glueOutgoing r r' T) K 0) (scaledFamily 0 K) χ →
          ∃ G'', IsTriangleGauge F (scaledTriangleRep (glueOutgoing r r' T) K 0) x y v' (k + k')
              G'' ∧
            triangleGaugeSign sgn F (scaledTriangleRep (glueOutgoing r r' T) K 0) x y v' (k + k')
                G'' (f.append (outgoingBorder f' T)) =
              (-1) ^ (f.m * (f'.m + f'.n)) *
                (triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f *
                  gaugeSign s F.ac r' v v' k' G' f') := by
  obtain ⟨hst₀, k, G, R₁, f, ρ₁, hG, hGst, hf, hfw⟩ := exists_scaled_base hF h0 hst
  obtain ⟨k', G', hG', hGs'⟩ := exists_gauge hF.2.2 hr'
  obtain ⟨R₂, hR₂⟩ := hGs' R hst'
  obtain ⟨f', ρ₂, hf', hf'w⟩ := exists_framing_windowed
    (hI.realises two_lt_four four_ne_top hF.2.2 hr')
    (hI.isFredholm two_lt_four four_ne_top hF.2.2 hr')
  have hR0 : 0 ≤ R := zero_le_one.trans hst.1
  obtain ⟨T₀, hT₀⟩ := exists_triangleGaugeSign_glueOutgoing (R := max R 2) (R' := max R₁ R₂)
    hI hF.2.2 hs hsgn h0 hr' (isComplexFamily_scaledFamily_zero K) hG hG' hst₀
    (isStaticBeyond_mono hst' (le_max_left _ _))
    (fun u hu => by
      show r.frame (u, max R 2) = r'.frame (u, -max R 2)
      rw [(hst' u (-max R 2) (-R) (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.2 (hR0.trans (le_max_left _ _))) (neg_nonpos.2 hR0))
        (by rw [abs_neg]; exact (le_abs_self _).trans' (le_max_left R 2))
        (by rw [abs_neg]; exact le_abs_self R)).2.1]
      have h := ((hst.2 u hu (-max R 2) (neg_le_neg (le_max_left _ _))).2.1).2.1
      rw [neg_neg] at h
      rw [h]
      exact hseam u hu)
    (staticCorners_mono (le_max_left _ _) hGst)
    (fun u hu t t' h ht ht' =>
      hR₂ u hu t t' h ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht'))
    hf hf' hfw hf'w
  refine ⟨k, k', G, G', f, f', max ρ₁ ρ₂, hG, hG', hf, hf', hfw.mono (le_max_left _ _),
    ⟨fun j q hq => hf'w.vector j q ((le_max_right _ _).trans hq), fun i =>
      let ⟨q, l, h1, h2, h3⟩ := hf'w.equation i
      ⟨q, l, h1, h2.trans_le (le_max_right _ _), h3⟩⟩,
    max T₀ 1, fun T hT χ hχ => ?_⟩
  rw [scaledTriangleRep_glueOutgoing ((le_max_right _ _).trans hT)] at hχ ⊢
  exact hT₀ T ((le_max_left _ _).trans hT) χ hχ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge does not read the potential. -/
theorem IsTriangleGauge.congr_rep {q : StripRep d X} {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsTriangleGauge F r x y v k G)
    (hm : q.map = r.map) (hf : q.frame = r.frame) : IsTriangleGauge F q x y v k G := by
  have e : q.frameInChart = r.frameInChart := funext fun z => funext fun p => by
    simp only [frameInChart_eq, hm, hf]
  exact
    { contDiffOn := hG.contDiffOn
      bijective := hG.bijective
      map_smul_I := by rw [hf]; exact hG.map_smul_I
      edge_one := by rw [hm, hf]; exact hG.edge_one
      edge_lower := by rw [hm, hf]; exact hG.edge_lower
      edge_upper := by rw [hm, hf]; exact hG.edge_upper
      left := by rw [e]; exact hG.left
      corner := by rw [e]; exact hG.corner
      right := by rw [e]; exact hG.right }

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A representative that agrees on the triangle lies over the same class. -/
theorem isOverTriangle_congr_potential {q : StripRep d X}
    (hr : IsOverTriangle r K ψ) (hm : q.map = r.map) (hf : q.frame = r.frame)
    (hc : q.coframe = r.coframe) (hp : EqOn q.potential r.potential triangleStrip) :
    IsOverTriangle q K ψ := by
  obtain ⟨qm, qf, qc, qp⟩ := q
  obtain rfl : qm = r.map := hm
  obtain rfl : qf = r.frame := hf
  obtain rfl : qc = r.coframe := hc
  obtain ⟨a, b, c, e, h, i, j, l, l', hl, hls, hsrc, hlm, hlf, hlp⟩ := hr
  have hend : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ →
      StripRep.HasEnd (r.map, r.frame, r.coframe, qp) z σ := by
    rintro σ z ⟨l, l', hl, hls, hsrc, hlm, hlf, hlp⟩
    exact ⟨l, l', hl, hls, hsrc, hlm, hlf, convergesAtEnd_congr_tail hlp (R₀ := 1) fun p hpS ht =>
      hp ⟨hpS, fun e => by simp [mem_singleton_iff.1 e] at ht; linarith⟩⟩
  obtain ⟨em, ef⟩ := cornerRep_map_frameInChart_congr (q := (r.map, r.frame, r.coframe, qp))
    (r := r) K K (by unfold StripRep.map; rfl) (by unfold StripRep.frame; rfl) y
  rw [← em] at hsrc hlm
  rw [← ef] at hlf
  refine ⟨a, b, c, e.congr hp, h, hend i, hend j, l, l', hl, hls, hsrc, hlm, hlf,
    convergesAtEnd_congr_tail hlp (R₀ := 1) fun p hpS ht => ?_⟩
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ht
  show (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (qp (cornerPoint p)) =
    (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.potential (cornerPoint p))
  rw [show qp (cornerPoint p) = r.potential (cornerPoint p) from
    hp (cornerPoint_mem hpS (by linarith)).1]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
private theorem cornerRep_frame_apply (q : StripRep d X)
    (K' : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    (cornerRep q K').frame p = q.frame (cornerPoint p) :=
  rfl

/-- **The base at the middle corner**, with the sign of passing the first corner. -/
theorem exists_base_corner (hI : IsTamedPath Tβ Tγ (complexPath d X)) (hF : F.ExtendsLocally)
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn) {φ : WhitneyClass Tβ Tγ y' y}
    (h0 : IsOverTriangle (scaledTriangleRep r K 0) (scaledFamily 0 K) ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hsq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (q : X) (w : Fin d → ℂ),
      (show Fin d → ℂ from Jbc u q (show Fin d → ℂ from Jbc u q w)) = -w)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) :
    ∃ (k k' : ℤ) (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d) (ρ : ℝ),
      IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
      IsGauge F.bc r' y' y k' G' ∧
      f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      IsTriangleWindowed f ρ ∧ IsWindowed f' ρ ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y' v,
        IsOverTriangle (scaledTriangleRep (glueCorner r r' Jbc T) K 0) (scaledFamily 0 K) χ →
          ∃ G'', IsTriangleGauge F (scaledTriangleRep (glueCorner r r' Jbc T) K 0) x y' v (k + k')
              G'' ∧
            triangleGaugeSign sgn F (scaledTriangleRep (glueCorner r r' Jbc T) K 0) x y' v (k + k')
                G'' ((cornerBorder r' (complexPath d X) f' T).append f) =
              (-1) ^ (f'.m * (f.m + f.n)) *
                ((-1) ^ ((endParity (F.ab.angle x)).val * (f'.m + f'.n)) *
                  (gaugeSign s F.bc r' y' y k' G' f' *
                    triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f)) := by
  obtain ⟨hst₀, k, G, R₁, f, ρ₁, hG, hGst, hf, hfw⟩ := exists_scaled_base hF h0 hst
  obtain ⟨k', G', hG', hGs'⟩ := exists_gauge hF.2.1 hr'
  obtain ⟨R₂, hR₂⟩ := hGs' R hst'
  obtain ⟨f', ρ₂, hf', hf'w⟩ := exists_framing_windowed
    (hI.realises two_lt_four four_ne_top hF.2.1 hr')
    (hI.isFredholm two_lt_four four_ne_top hF.2.1 hr')
  have hR0 : 0 ≤ R := zero_le_one.trans hst.1
  have hseam' : ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, max R 2) =
      (cornerRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).frame (u, -max R 2) := by
    intro u hu
    rw [(cornerRep_frame_apply (scaledTriangleRep r K 0) _ _).trans
      (cornerRep_frame_apply r K _).symm]
    rw [(hst' u (max R 2) R (mul_nonneg (hR0.trans (le_max_left _ _)) hR0)
      (((le_abs_self _).trans' (le_max_left R 2))) (le_abs_self R)).2.1,
      ((hst.2 u hu (-max R 2) (neg_le_neg (le_max_left _ _))).2.2).2.1]
    exact hseam u hu
  obtain ⟨T₁, hT₁⟩ := exists_triangleGaugeSign_glueCorner (R := max R 2) (R' := max R₁ R₂)
    hI hF.2.1 hs hsgn h0 hr' (isComplexFamily_scaledFamily_zero K) hG hG' hst₀
    (isStaticBeyond_mono hst' (le_max_left _ _)) hseam'
    (staticCorners_mono (le_max_left _ _) hGst)
    (fun u hu t t' h ht ht' =>
      hR₂ u hu t t' h ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht'))
    hf hf' hfw hf'w
  obtain ⟨T₂, hT₂⟩ := exists_scaledTriangleRep_glueCorner (r := r) (K := K) hr' hst hsq
  refine ⟨k, k', G, G', f, f', max ρ₁ ρ₂, hG, hG', hf, hf', hfw.mono (le_max_left _ _),
    ⟨fun j q hq => hf'w.vector j q ((le_max_right _ _).trans hq), fun i =>
      let ⟨q, l, h1, h2, h3⟩ := hf'w.equation i
      ⟨q, l, h1, h2.trans_le (le_max_right _ _), h3⟩⟩,
    max T₁ T₂, fun T hT χ hχ => ?_⟩
  set A := scaledTriangleRep (glueCorner r r' Jbc T) K 0
  set B := glueCorner (scaledTriangleRep r K 0) r' (complexPath d X) T
  have hAB : EqOn A.potential B.potential triangleStrip := fun p hp => by
    rw [show A.potential p = _ from hT₂ T ((le_max_right _ _).trans hT) 0 p hp,
      scaledPath_zero]
  have hBχ : IsOverTriangle B (scaledFamily 0 K) χ :=
    isOverTriangle_congr_potential hχ rfl rfl rfl hAB.symm
  obtain ⟨G'', hG'', hfr, hv⟩ := hT₁ T ((le_max_left _ _).trans hT) χ hBχ
  have hK := isComplexFamily_scaledFamily_zero K
  refine ⟨G'', hG''.congr_rep rfl rfl, ?_⟩
  have hP : EqOn (gaugePotential A G'') (gaugePotential B G'') triangleStrip := fun p hp => by
    rw [gaugePotential_eq, gaugePotential_eq, hAB hp]
    rfl
  rw [← hv]
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hBχ (k + k')
  exact (hsgn.isModelSign _ _ _ ha hb hc).congr ha hb hc (hG''.isTrianglePotential hBχ hK) hP hfr

end FarFloer.Signs
