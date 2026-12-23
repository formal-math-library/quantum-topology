/-
Representatives of sections that vanish deep at the three ends, standing still there.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.CornerStill
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndDerivative

/-!
# Sections that vanish deep at the ends

Where a section vanishes deep at the three ends, its representative is there that of the zero
section: the map is the vertex, the frame depends on one abscissa and the potential is the
derivative of this frame in the equation.  So it stands still at the two ends of the strip, and
with the frame of the mixed abscissa at the middle vertex too.  The change to that frame carries
framings to framings of the same sign.

## Main results

* `FarFloer.Signs.isCornerFlat_triangleRep`: the middle vertex.
* `FarFloer.Signs.isTriangleStatic_cornerStill_triangleRep`: the representative that stands still.
* `FarFloer.Signs.isFraming_cornerStill`, `FarFloer.Signs.sign_cornerStill`: framings and signs.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator cornerRep cornerPoint
  IsOverTriangle IsTriangleStatic triangleSections triangleTargets triangleForms
  TriangleDeterminantOrientation)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

section Flat

variable {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' N : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
  (hN : 1 ≤ N) (hRN : R < N)
include hc hab hN hRN

/-- Deep at the middle vertex the representative of a section that vanishes there is flat. -/
theorem isCornerFlat_triangleRep (hf : ∀ q ∈ cornerZone N, f q = 0) :
    IsCornerFlat (triangleRep Φ K f) K y N := by
  have hz : ∀ q ∈ cornerZone N, Φ (q, f q) = y := fun q hq => by
    rw [hf q hq]
    exact hc.zero_corner q hq.1 (hq.2.trans (neg_lt_neg hRN))
  refine ⟨hN, fun q hq => hz q hq, fun q hq => ?_, fun q hq => ?_, fun q hq w => ?_, ?_⟩
  · obtain ⟨hL, hLc, -⟩ := levelPoint_mem hN (cornerCoord_fst_mem hq.1)
    rw [frame_triangleRep, frame_triangleRep, hf q hq, hf _ hL]
    exact (hc.endEquiv_static hRN hq.1 hL.1
      (.inr (.inr ⟨hq.2.le, hL.2.le, by rw [hLc]⟩)) (mem_ball_self hc.radius_pos)).2.1
  · refine frame_potential_of_const hc.isOpen_source hc.contMDiffOn hc.isInvertible hab hq.1
      (hc.subset_source ⟨hq.1, mem_ball_self hc.radius_pos⟩) ?_
    filter_upwards [cornerZone_mem_nhdsWithin hq] with a ha
    exact ⟨hf a ha ▸ hz a ha, hf a ha⟩
  · rw [frameStructure_triangleRep, hf q hq]
    exact hab.sq_lead q (puncturedStrip_zero.symm ▸ hq.1) _
      ⟨mem_univ _, mem_ball_self hc.radius_pos⟩ w
  · have h := hab.contDiffOn_lead
    have e : ∀ q ∈ cornerZone N, frameStructure (triangleRep Φ K f) K q =
        triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, 0) := fun q hq => by
      rw [frameStructure_triangleRep, hf q hq]
    refine ContDiffOn.congr ?_ e
    revert h
    generalize triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) = F
    intro h
    exact h.comp (f := fun q : ℝ × ℝ =>
      (q, ((0 : EuclideanSpace ℝ (Fin 0)), (0 : Fin d → ℂ))))
      (contDiff_id.prodMk contDiff_const).contDiffOn
      fun q hq => ⟨puncturedStrip_zero.symm ▸ hq.1, mem_univ _, mem_ball_self hc.radius_pos⟩

omit hab hN in
/-- Late at an end of the strip the frame of the zero section depends smoothly on the abscissa
alone. -/
theorem frame_late {c : ℝ} (hcN : N ≤ |c|) :
    (∀ a ∈ Icc (0 : ℝ) 1, (((a, c) : ℝ × ℝ)) ∈ FloerAnalysis.triangleStrip) ∧
      ContDiffOn ℝ ∞ (fun a => GLUB.fibreDeriv Φ ((a, c), 0)) (Icc 0 1) := by
  have hR := hc.time_nonneg
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, (((a, c) : ℝ × ℝ)) ∈ FloerAnalysis.triangleStrip :=
    fun a ha => ⟨⟨ha, mem_univ _⟩, fun h => by
      have h2 : c = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      simp [h2] at hcN
      linarith⟩
  have hV : ∀ a ∈ Icc (0 : ℝ) 1, (((a, c) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V := fun a ha =>
    hc.subset_source ⟨hmem a ha, mem_ball_self hc.radius_pos⟩
  refine ⟨hmem, ?_⟩
  rcases le_abs.1 hcN with h | h
  · exact contDiffOn_fibreDeriv_of_const hc.isOpen_source hc.contMDiffOn
      (contDiffOn_id.prodMk contDiffOn_const) hV
      fun a ha => hc.zero_pos _ (hV a ha) (show R < c by linarith)
  · exact contDiffOn_fibreDeriv_of_const hc.isOpen_source hc.contMDiffOn
      (contDiffOn_id.prodMk contDiffOn_const) hV
      fun a ha => hc.zero_neg _ (hV a ha) (show c < -R by linarith)

/-- **The ends of the strip**: where the section vanishes late the representative is that of a
point at a fixed time. -/
theorem triangleRep_late {σ : ℤˣ} {z : X}
    (hz : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z)
    (hf : ∀ q ∈ HeegaardFloer.strip, N ≤ ((σ : ℤ) : ℝ) * q.2 → f q = 0) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (hpN : N < ((σ : ℤ) : ℝ) * p.2) {c : ℝ}
    (hcN : N ≤ ((σ : ℤ) : ℝ) * c) :
    (triangleRep Φ K f).map p = z ∧
      (triangleRep Φ K f).frame p = GLUB.fibreDeriv Φ ((p.1, c), 0) ∧
      (triangleRep Φ K f).potential p = (GLUB.fibreDeriv Φ ((p.1, c), 0)).inverse.comp
        (derivWithin (fun a => GLUB.fibreDeriv Φ ((a, c), 0)) (Icc 0 1) p.1) := by
  have hR := hc.time_nonneg
  have hmem : ∀ q ∈ HeegaardFloer.strip, N ≤ ((σ : ℤ) : ℝ) * q.2 →
      q ∈ FloerAnalysis.triangleStrip := fun q hq hqN => ⟨hq, fun h => by
    rw [mem_singleton_iff.1 h] at hqN
    simp at hqN
    linarith⟩
  have habs : N ≤ |c| := hcN.trans <| by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  obtain ⟨hline, hsm⟩ := frame_late hc hRN habs
  have hval : ∀ q ∈ HeegaardFloer.strip, N < ((σ : ℤ) : ℝ) * q.2 → f q = 0 ∧ Φ (q, 0) = z ∧
      (triangleRep Φ K f).frame q = GLUB.fibreDeriv Φ ((q.1, c), 0) := by
    intro q hq hqN
    have hqT := hmem q hq hqN.le
    have hf0 := hf q hq hqN.le
    refine ⟨hf0, hz q (hc.subset_source ⟨hqT, mem_ball_self hc.radius_pos⟩) (by linarith), ?_⟩
    rw [frame_triangleRep, hf0]
    refine (hc.endEquiv_static hRN hqT (hline q.1 hq.1) ?_ (mem_ball_self hc.radius_pos)).2.1
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hcN hqN
    · exact .inl ⟨hqN.le, hcN, rfl⟩
    · exact .inr (.inl ⟨by linarith, show c ≤ -N by linarith, rfl⟩)
  obtain ⟨hf0, hz0, hfr⟩ := hval p hp hpN
  have hev : ∀ᶠ a in 𝓝[HeegaardFloer.strip] p, a ∈ HeegaardFloer.strip ∧
      N < ((σ : ℤ) : ℝ) * a.2 :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hpN))
  refine ⟨by rw [map_triangleRep, hf0, hz0], hfr, ContinuousLinearMap.ext fun w => ?_⟩
  have hpot := frame_potential_of_const (K := K) (f := f) (z := z) hc.isOpen_source hc.contMDiffOn
    hc.isInvertible hab (hmem p hp hpN.le)
    (hc.subset_source ⟨hmem p hp hpN.le, mem_ball_self hc.radius_pos⟩)
    (hev.mono fun a ha => ⟨(hval a ha.1 ha.2).2.1, (hval a ha.1 ha.2).1⟩) w
  have hcomp := ((hsm.differentiableOn (by simp) p.1 hp.1).hasDerivWithinAt).hasFDerivWithinAt.comp
    p (f := Prod.fst) (s := HeegaardFloer.strip) hasFDerivWithinAt_fst fun a ha => ha.1
  have hframe : (triangleRep Φ K f).frame =ᶠ[𝓝[HeegaardFloer.strip] p]
      fun a => GLUB.fibreDeriv Φ ((a.1, c), 0) :=
    Eventually.mono hev fun a ha => (hval a ha.1 ha.2).2.2
  rw [hframe.fderivWithin_eq hfr,
    show fderivWithin ℝ (fun a : ℝ × ℝ => GLUB.fibreDeriv Φ ((a.1, c), 0)) HeegaardFloer.strip p =
      _ from hcomp.fderivWithin (TR.uniqueDiffOn_strip p hp), hfr] at hpot
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul,
    zero_apply] at hpot
  erw [map_zero, add_zero] at hpot
  rw [ContinuousLinearMap.comp_apply, ← hpot]
  exact ((hc.isInvertible _ (hc.subset_source
    ⟨hline p.1 hp.1, mem_ball_self hc.radius_pos⟩)).inverse_apply_self _).symm

variable {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T₀ S : ℝ}

/-- **The representative stands still** with the frame of the mixed abscissa at the middle
vertex. -/
theorem isTriangleStatic_cornerStill_triangleRep
    (hf : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f q = 0)
    (hr : IsFramedOn (triangleRep Φ K f) ContactIndependence.triangleStrip)
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    (hS : N + 4 ≤ S) (hST : T₀ ≤ S) :
    IsTriangleStatic (cornerStill (triangleRep Φ K f) K N) K Jab Jbc Jac S := by
  have hflat := isCornerFlat_triangleRep hc hab hN hRN
    fun q hq => hf q hq.1 (.inr hq.2.le)
  refine ⟨by linarith, fun s hs t ht => ?_⟩
  have hlate : ∀ (σ : ℤˣ) (q : ℝ × ℝ), q ∈ HeegaardFloer.strip → N ≤ ((σ : ℤ) : ℝ) * q.2 →
      f q = 0 ∧ q ∉ cornerZone N := fun σ q hq hqN => by
    have h1 : N ≤ |q.2| := hqN.trans <| by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    refine ⟨hf q ⟨hq, fun h => ?_⟩ (.inl h1), fun hz => ?_⟩
    · rw [mem_singleton_iff.1 h, Prod.snd_zero, abs_zero] at h1
      linarith
    · linarith [(cornerZone_subset hN hz).2]
  have hstrip : ∀ a : ℝ, ((s, a) : ℝ × ℝ) ∈ HeegaardFloer.strip := fun a => ⟨hs, mem_univ _⟩
  -- the values at the ends of the strip
  have hside : ∀ (σ : ℤˣ) (a : ℝ), S ≤ ((σ : ℤ) : ℝ) * a →
      AgreeAt (cornerStill (triangleRep Φ K f) K N) (triangleRep Φ K f) (s, a) (s, a) :=
    fun σ a ha => cornerStill_of_notMem (hlate σ _ (hstrip a) (by simp only; linarith)).2
  have hend : ∀ (σ : ℤˣ) (z : X),
      (∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z) →
      ∀ a b : ℝ, S ≤ ((σ : ℤ) : ℝ) * a → S ≤ ((σ : ℤ) : ℝ) * b →
      (cornerStill (triangleRep Φ K f) K N).map (s, a) =
          (cornerStill (triangleRep Φ K f) K N).map (s, b) ∧
        (cornerStill (triangleRep Φ K f) K N).frame (s, a) =
          (cornerStill (triangleRep Φ K f) K N).frame (s, b) ∧
        (cornerStill (triangleRep Φ K f) K N).potential (s, a) =
          (cornerStill (triangleRep Φ K f) K N).potential (s, b) := by
    intro σ z hz a b ha hb
    obtain ⟨m₁, f₁, -, p₁⟩ := hside σ a ha
    obtain ⟨m₂, f₂, -, p₂⟩ := hside σ b hb
    obtain ⟨a₁, a₂, a₃⟩ := triangleRep_late hc hab hN hRN hz (fun q hq h => (hlate σ q hq h).1)
      (hstrip a) (show N < ((σ : ℤ) : ℝ) * a by linarith) (c := b) (by linarith)
    obtain ⟨b₁, b₂, b₃⟩ := triangleRep_late hc hab hN hRN hz (fun q hq h => (hlate σ q hq h).1)
      (hstrip b) (show N < ((σ : ℤ) : ℝ) * b by linarith) (c := b) (by linarith)
    exact ⟨(m₁.trans a₁).trans (m₂.trans b₁).symm, (f₁.trans a₂).trans (f₂.trans b₂).symm,
      (p₁.trans a₃).trans (p₂.trans b₃).symm⟩
  obtain ⟨l₁, l₂, l₃⟩ := hend (-1) x (fun q hq h => hc.zero_neg q hq (by simp at h; linarith))
    t (-S) (by simp; linarith) (by simp)
  obtain ⟨r₁, r₂, r₃⟩ := hend 1 v (fun q hq h => hc.zero_pos q hq (by simpa using h))
    (-t) S (by simp; linarith) (by simp)
  obtain ⟨c₁, c₂, c₃⟩ := cornerStill_static hflat hr (hstrip t) (show t ≤ -(N + 4) by linarith)
  obtain ⟨d₁, d₂, d₃⟩ := cornerStill_static hflat hr (hstrip (-S)) (show -S ≤ -(N + 4) by linarith)
  exact ⟨⟨l₁, l₂, l₃, hKab _ (hstrip t) (show t ≤ -T₀ by linarith)⟩,
    ⟨r₁, r₂, r₃, hKac _ (hstrip (-t)) (show T₀ ≤ -t by linarith)⟩,
    c₁.trans d₁.symm, c₂.trans d₂.symm, c₃.trans d₃.symm,
    hKbc _ (hstrip t) (show t ≤ -T₀ by linarith)⟩

end Flat

section Reframe

variable {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {N : ℝ}

/-- The change to the frame of the mixed abscissa intertwines the operators on the unknowns. -/
theorem triangleOperator_cornerStill_sections (hr : IsOverTriangle r K ψ)
    (h : IsCornerFlat r K y N) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d)
    {p : ℝ × ℝ} (hp : p ∈ ContactIndependence.triangleStrip) :
    triangleOperator (cornerStill r K N) K (r.reframe (cornerStill r K N) 0 ξ) p =
      r.reframe (cornerStill r K N) 0 (triangleOperator r K ξ) p :=
  triangleOperator_cornerStill h (isFramedOn_triangle hr) hp
    (differentiableWithinAt_strip hξ.1.2.1 hp)

/-- **Framings** go to framings in the frame of the mixed abscissa. -/
theorem isFraming_cornerStill (hr : IsOverTriangle r K ψ) (h : IsCornerFlat r K y N)
    {b : StripBorder d}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    (b.transport (r.reframe (cornerStill r K N) 0) ((cornerStill r K N).reframe r 0)).IsFraming
      (triangleOperator (cornerStill r K N) K) (triangleSections d) (triangleTargets d)
      (triangleForms d) :=
  isFraming_reframe_of_intertwines hr (isOverTriangle_cornerStill hr h)
    (fun p _ => map_cornerStill p)
    (fun _ hξ _ hp => triangleOperator_cornerStill_sections hr h hξ hp) hb

end Reframe

/-- **Signs** are kept in the frame of the mixed abscissa. -/
theorem sign_cornerStill {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : K ∈ 𝒦) {r : StripRep d X} {N : ℝ}
    (hr : IsOverTriangle r K ψ) (h : IsCornerFlat r K y N) {b : StripBorder d}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K (cornerStill r K N)
        (b.transport (r.reframe (cornerStill r K N) 0) ((cornerStill r K N).reframe r 0)) =
      o.sign ψ K r b :=
  o.sign_reframe ψ K r _ b hK hr (isOverTriangle_cornerStill hr h) (fun p _ => map_cornerStill p)
    (fun _ hξ _ hp => triangleOperator_cornerStill_sections hr h hξ
      ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩,
        fun e => hp.1.1.ne' (by rw [mem_singleton_iff.1 e]; rfl)⟩) hb (isFraming_cornerStill hr h hb)

end FarFloer.Signs

end
