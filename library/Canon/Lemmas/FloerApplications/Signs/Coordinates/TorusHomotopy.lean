/-
Frames of two tori that are joined to the velocities of the circles, along the edges of a strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.EdgePath
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients

/-!
# Homotopies of frames along the edges

The tori of two crossing families of circles have frames, standard at the common points, that are
joined to the velocities of the circles by matrices on the whole torus. Along an edge of a strip
these matrices are a real homotopy, whose limits are the matrices at the common points.

## Main definition

* `FarFloer.Signs.IsMatrixHomotopy`: matrices on the torus, joined to one.

## Main results

* `FarFloer.Signs.exists_framedTori_homotopic`: **framed tori joined to the velocities**.
* `FarFloer.Signs.isRealHomotopy_ofMatrix`: **the homotopy along an edge**.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.RectangleSigns
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Matrices on the torus of a family of circles, joined to one. -/
structure IsMatrixHomotopy (M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  contDiff (i j : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
    M p.1 (fun k => Circle.exp (p.2 k)) i j
  det_ne_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (σ : Fin d → Circle) : (M t σ).det ≠ 0
  zero (σ : Fin d → Circle) : M 0 σ = 1

/-- Positive factors are joined to one. -/
theorem IsMatrixHomotopy.diagonal_mul {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsMatrixHomotopy M) {ρ : (Fin d → Circle) → Fin d → ℝ}
    (hρ : ContDiff ℝ ∞ fun φ : Fin d → ℝ => ρ fun k => Circle.exp (φ k)) (h0 : ∀ σ i, 0 < ρ σ i) :
    IsMatrixHomotopy fun t σ => Matrix.diagonal (fun i => 1 - t + t * ρ σ i) * M t σ where
  contDiff i j := by
    simp only [Matrix.diagonal_mul]
    refine ContDiff.mul ?_ (hM.contDiff i j)
    exact (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul
      ((contDiff_apply ℝ ℝ i).comp (hρ.comp contDiff_snd)))
  det_ne_zero t ht σ := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (hM.det_ne_zero t ht σ)
    have h1 := h0 σ i
    rcases ht.1.eq_or_lt with rfl | h
    · norm_num
    · have := mul_pos h h1
      linarith [ht.2]
  zero σ := by simp [hM.zero]

/-- **Framed tori joined to the velocities** of the circles. -/
theorem exists_framedTori_homotopic {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) :
    ∃ (F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)))
      (Ma Mb : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧ IsMatrixHomotopy Ma ∧ IsMatrixHomotopy Mb ∧
      (∀ x, F.frameα x = torusFrame a (torusParam a x) (Ma 1 (torusParam a x))) ∧
      ∀ x, F.frameβ x = torusFrame b (torusParam b x) (Mb 1 (torusParam b x)) := by
  classical
  choose φ A B hφ hA hB hrot using fun x (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) =>
    exists_crossing_frame ha hb hab hx
  have hfin := finite_generators ha hb hab
  have hfield {c : Fin d → Circle → S} (hc : IsCurveFamily c)
      (hcI : torus (range ∘ a) ∩ torus (range ∘ b) ⊆ torus (range ∘ c))
      (C : ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), Matrix (Fin d) (Fin d) ℝ)
      (hC : ∀ x hx, 0 < (C x hx).det) :
      ∃ M, IsMatrixHomotopy M ∧ (∀ t σ, (M t σ).det ≠ 0) ∧
        ∀ x hx, M 1 (torusParam c x) = C x hx := by
    obtain ⟨M, hM, hMd, hM0, hM1⟩ := exists_matrixHomotopy_family (ι := Unit) hc
      (I := fun _ => torus (range ∘ a) ∩ torus (range ∘ b)) (fun _ => hfin) (fun _ => hcI)
      (fun i j hij => absurd rfl hij) (fun _ => C) fun _ => hC
    exact ⟨M, ⟨hM, fun t _ => hMd t, hM0⟩, hMd, hM1 ()⟩
  obtain ⟨Ma, hMa, hMad, hMa1⟩ := hfield ha inter_subset_left A hA
  obtain ⟨Mb, hMb, hMbd, hMb1⟩ := hfield hb inter_subset_right B hB
  have hs {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ} (hM : IsMatrixHomotopy M)
      (i j : Fin d) : ContDiff ℝ ∞ fun φ : Fin d → ℝ => M 1 (fun k => Circle.exp (φ k)) i j :=
    (hM.contDiff i j).comp (contDiff_const.prodMk contDiff_id)
  exact ⟨{
    frameα := fun x => torusFrame a (torusParam a x) (Ma 1 (torusParam a x))
    frameβ := fun x => torusFrame b (torusParam b x) (Mb 1 (torusParam b x))
    angle := fun x => if h : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) then φ x h else 0
    bijective_α := fun _ _ => bijective_torusFrame ha _ (hMad 1 _)
    bijective_β := fun _ _ => bijective_torusFrame hb _ (hMbd 1 _)
    image_α := fun _ hx => image_torusFrame ha has (hMad 1) hx
    image_β := fun _ hx => image_torusFrame hb hbs (hMbd 1) hx
    smooth_α := fun _ _ hγ hm v => contMDiffOn_torusFrame ha has (hs hMa) hγ hm v
    smooth_β := fun _ _ hγ hm v => contMDiffOn_torusFrame hb hbs (hs hMb) hγ hm v
    isGeneric := fun x hx => by
      rw [dif_pos hx]
      exact hφ x hx
    rotation := fun x hx v => by
      rw [dif_pos hx, hMa1 x hx, hMb1 x hx]
      exact hrot x hx v }, Ma, Mb, ⟨extendsLocallyAlong_torusFrame ha has (hs hMa),
    extendsLocallyAlong_torusFrame hb hbs (hs hMb)⟩,
    isCoordinateFrame_torusFrame ha has hMa.contDiff hMad fun σ σ' => by rw [hMa.zero, hMa.zero],
    isCoordinateFrame_torusFrame hb hbs hMb.contDiff hMbd fun σ σ' => by rw [hMb.zero, hMb.zero],
    hMa, hMb, fun _ => rfl, fun _ => rfl⟩

section Edge

variable {c : Fin d → Circle → S} (hc : IsCurveFamily c)
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
  {T T' : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {r : StripRep d (SymmetricProductSpace S d)} {φ : WhitneyClass T T' x y}
  {N : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}

include hc hcs

/-- Matrices along an edge of a representative, at an end. -/
theorem endLimit_ofMatrix_torusParam
    (hN : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => N p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hr : r.IsOver φ) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t, r.map (e, t) ∈ torus (range ∘ c)) {z : SymmetricProductSpace S d} {σ : ℤˣ}
    (hz : z ∈ torus (range ∘ c)) (hzσ : r.HasEnd z σ) :
    EndLimit (fun p : ℝ × ℝ => ofMatrix ((N p.1 (torusParam c (r.map (e, p.2)))).map
      fun x : ℝ => (x : ℂ))) (fun s => ofMatrix ((N s (torusParam c z)).map fun x : ℝ => (x : ℂ)))
      σ := by
  obtain ⟨R, -, hR, -, hm, -, -⟩ := exists_rep_end hr hzσ
  obtain ⟨V, θ, hV, hzV, hθ, hθp⟩ := exists_smooth_angles hc hcs hz
  set χ := chartAt (Fin d → ℂ) z
  have hpar : ∀ q ∈ torus (range ∘ c), q ∈ χ.source → χ q ∈ V →
      torusParam c q = fun k => Circle.exp (θ (χ q) k) := fun q hq hqs hqV => by
    conv_lhs => rw [← hθp _ hq hqs hqV]
    exact torusParam_apply hc _
  have hM : ContDiff ℝ ∞ fun A : Fin d → Fin d → ℝ =>
      ofMatrix ((Matrix.of A).map fun x : ℝ => (x : ℂ)) := contDiff_ofMatrix fun i j =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin d → ℝ) i))
  have h1 := (hm.atEdge he).comp (V := univ ×ˢ V) (Φ := fun a : ℝ × (Fin d → ℂ) =>
    ofMatrix ((N a.1 fun k => Circle.exp (θ a.2 k)).map fun x : ℝ => (x : ℂ)))
    (isOpen_univ.prod hV) (hM.comp_contDiffOn (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (hN i j).comp_contDiffOn (contDiffOn_fst.prodMk
        (hθ.comp contDiffOn_snd fun a ha => ha.2.2)))) fun s _ => ⟨mem_univ _, hzV⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV _ hzV
  obtain ⟨T₁, hT₁⟩ := (hm.atEdge he).exists_norm_sub_le (half_pos hρ)
  refine (h1.congr (T₀ := max R T₁) fun p hp hpR => ?_).congr_limit fun s _ => ?_
  · have h2 := hR (e, p.2) ⟨he, mem_univ _⟩ ((le_max_left _ _).trans hpR)
    rw [extChartAt_source] at h2
    rw [hpar _ (hT p.2) h2 (hball (mem_ball_iff_norm.2
      ((hT₁ p hp ((le_max_right _ _).trans hpR)).trans_lt (half_lt_self hρ))))]
    rfl
  · rw [hpar z hz (mem_chart_source _ _) hzV]
    rfl

/-- **The homotopy along an edge** given by matrices on the torus. -/
theorem isRealHomotopy_ofMatrix (hN : IsMatrixHomotopy N) (hr : r.IsOver φ)
    {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hT : ∀ t, r.map (e, t) ∈ torus (range ∘ c))
    (hx : x ∈ torus (range ∘ c)) (hy : y ∈ torus (range ∘ c)) :
    IsRealHomotopy (fun p : ℝ × ℝ => ofMatrix ((N p.1 (torusParam c (r.map (e, p.2)))).map
        fun x : ℝ => (x : ℂ)))
      (fun s => ofMatrix ((N s (torusParam c x)).map fun x : ℝ => (x : ℂ)))
      (fun s => ofMatrix ((N s (torusParam c y)).map fun x : ℝ => (x : ℂ)))
      fun t => ofMatrix ((N 1 (torusParam c (r.map (e, t)))).map fun x : ℝ => (x : ℂ)) := by
  have h1 (p : ℝ × ℝ) (hp : p ∈ strip) := isRealMap_ofMatrix
    (hN.det_ne_zero p.1 hp.1 (torusParam c (r.map (e, p.2))))
  exact {
    contDiffOn := (contDiff_ofMatrix_torusParam hc hcs hN.contDiff (γ := fun t => r.map (e, t))
      (contMDiffOn_univ.1 ((contMDiffOn_map hr).comp (f := fun t : ℝ => (e, t))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨he, mem_univ _⟩))
      hT).contDiffOn
    isUnit := fun p hp => (h1 p hp).isUnit
    commute := fun p hp => (h1 p hp).commute
    mem_realVectors := fun p hp v hv =>
      ⟨(h1 p hp).mem_realVectors v hv, (h1 p hp).inverse.mem_realVectors v hv⟩
    left := endLimit_ofMatrix_torusParam hc hcs hN.contDiff hr he hT hx hr.2.2.2.2.2.1
    right := endLimit_ofMatrix_torusParam hc hcs hN.contDiff hr he hT hy hr.2.2.2.2.2.2
    isUnit_end := fun s hs => ⟨(isRealMap_ofMatrix (hN.det_ne_zero s hs _)).isUnit,
      (isRealMap_ofMatrix (hN.det_ne_zero s hs _)).isUnit⟩
    zero := fun t => by simp [hN.zero]
    one := fun t => rfl }

end Edge

end FarFloer.Signs
