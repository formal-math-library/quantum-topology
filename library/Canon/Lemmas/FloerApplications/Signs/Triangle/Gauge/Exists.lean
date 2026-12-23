/-
Gauges along representatives on the triangle exist.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.CornerFill
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Trivialisation

/-!
# Gauges on the triangle exist

The given frames of the three edges, read in a complex linear frame along a representative, tend
at each corner to the frames of the corner, so a filling of the triangle between them is a gauge.
For a representative that is static near the three ends the gauge is static there too.

## Main results

* `FarFloer.Signs.exists_triangle_gauge`: gauges exist, static for static representatives.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsTriangleStatic)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A complex linear map commutes with `i`. -/
theorem commute_restrictScalars (f : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    Commute (f.restrictScalars ℝ) (FloerAnalysis.Gauge.mulI d) :=
  ContinuousLinearMap.ext fun w => map_smul f Complex.I w

/-- The inverse of an inverse times a map. -/
theorem inverse_inverse_mul {A C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A) (hC : IsUnit C) :
    Ring.inverse (Ring.inverse A * C) = Ring.inverse C * A := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hC
  rw [Ring.inverse_unit, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    inv_inv, Units.val_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- The edge `s = 1` and the two parts of the edge `s = 0` with their subsets. -/
def IsEdgePoint (Tα Tβ Tγ : Set X) (T : Set X) (p : ℝ × ℝ) : Prop :=
  (p.1 = 1 ∧ T = Tα) ∨ (p.1 = 0 ∧ p.2 < 0 ∧ T = Tβ) ∨ (p.1 = 0 ∧ 0 < p.2 ∧ T = Tγ)

/-- A frame along an edge, read in the frame of the representative, is smooth and invertible and
intertwines `i` with the structure in the frame. -/
theorem edgeFrame_triangle (hr : IsOverTriangle r K ψ) {c t : ℝ} {T : Set X}
    (he : IsEdgePoint Tα Tβ Tγ T (c, t)) {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hf : ExtendsLocallyAlong T f) (hb : ∀ q ∈ T, Function.Bijective (f q)) :
    ContDiffAt ℝ ∞ (fun u => edgeFrame r f c (0, u)) t ∧ IsUnit (edgeFrame r f c (0, t)) ∧
      frameStructure r (c, t) * edgeFrame r f c (0, t) =
        edgeFrame r f c (0, t) * FloerAnalysis.Gauge.mulI d := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases he with ⟨e, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩ <;> simp only at e <;> subst e <;> simp
  have hp : (c, t) ∈ triangleStrip := by
    refine ⟨⟨hcI, mem_univ _⟩, fun h => ?_⟩
    have h0 := mem_singleton_iff.1 h
    have h1 : c = 0 := congrArg Prod.fst h0
    have h2 : t = 0 := congrArg Prod.snd h0
    rcases he with ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> simp only at e <;> linarith
  obtain ⟨Tδ, w, ι, φ, hι, hev, hβ, hγ⟩ := exists_window hr hp
  have hT : ∀ u, (reparam r ι).map (c, u) ∈ T := fun u => by
    obtain ⟨h1, h0⟩ := map_edge_mem hι u
    rcases he with ⟨e, eT⟩ | ⟨e, ht, eT⟩ | ⟨e, ht, eT⟩ <;> simp only at e <;> subst e <;> subst eT
    exacts [h1, hβ ht ▸ h0, hγ ht ▸ h0]
  have hlift : Continuous fun u : ℝ => ((c, u) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have heq : ∀ᶠ u in 𝓝 t, edgeFrame r f c (0, u) = edgeFrame (reparam r ι) f c (0, u) := by
    filter_upwards [hlift.continuousAt.eventually hev] with u hu
    show _ = (r.coframe (ι (c, u))).comp ((f (r.map (ι (c, u)))).restrictScalars ℝ)
    rw [hu]
    rfl
  obtain ⟨h1, h2⟩ := edgeFrame_spec hι hb hcI hT (0, t)
  rw [← heq.self_of_nhds] at h1 h2
  refine ⟨?_, h1, ?_⟩
  · exact ((contDiff_edgeFrame hf hι hcI hT).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.congr_of_eventuallyEq heq
  · rw [show frameStructure (reparam r ι) (c, t) = frameStructure r (c, t) from
      ContinuousLinearMap.ext fun w => by
        show r.coframe (ι (c, t)) (Complex.I • r.frame (ι (c, t)) w) = _
        rw [hev.self_of_nhds, frameStructure_apply]] at h2
    exact h2

/-- The derivative of a chart after a frame along an edge. -/
theorem frameInChart_mul_edgeFrame_triangle (hr : IsOverTriangle r K ψ) {c t : ℝ}
    (hp : (c, t) ∈ triangleStrip) (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (z : X) :
    r.frameInChart z (c, t) * edgeFrame r f c (0, t) =
      (chartDeriv z (r.map (c, t))).comp ((f (r.map (c, t))).restrictScalars ℝ) := by
  ext w : 1
  exact congrArg (chartDeriv z (r.map (c, t))) (DFunLike.congr_fun (hr.2.1 _ hp).1 _)

/-- A frame along an edge, read in a frame `Θ` that is the inverse of the chart's times a constant
near a corner, tends there to the frame of the corner times that constant, and equals it where
the map does not depend on the time. -/
theorem endLimit_edge_path (hr : IsOverTriangle r K ψ) {r' : StripRep d X} {T₁ T₂ T : Set X}
    {z₁ z₂ z : X} {φ : WhitneyClass T₁ T₂ z₁ z₂} (hr' : r'.IsOver φ) {c e : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ τ, r'.map (c, τ) ∈ T) (hz : z ∈ T) {σ : ℤˣ}
    (hend : r'.HasEnd z σ) {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hf : ExtendsLocallyAlong T f) {Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g : ℝ → ℝ} {T₀ : ℝ}
    (hg : ∀ τ, T₀ ≤ ((σ : ℤ) : ℝ) * τ → (e, g τ) ∈ triangleStrip ∧
      r'.map (c, τ) = r.map (e, g τ) ∧
      Ring.inverse (Θ (e, g τ)) = C * r.frameInChart z (e, g τ)) :
    EndLimit (fun p => Ring.inverse (Θ (e, g p.2)) * edgeFrame r f e (0, g p.2))
        (fun _ => C * (f z).restrictScalars ℝ) σ ∧
      ∀ R, (∀ τ τ', R ≤ ((σ : ℤ) : ℝ) * τ → R ≤ ((σ : ℤ) : ℝ) * τ' →
          r.map (e, g τ) = r.map (e, g τ')) →
        ∀ τ, max T₀ R ≤ ((σ : ℤ) : ℝ) * τ →
          Ring.inverse (Θ (e, g τ)) * edgeFrame r f e (0, g τ) = C * (f z).restrictScalars ℝ := by
  have key : ∀ τ, T₀ ≤ ((σ : ℤ) : ℝ) * τ →
      Ring.inverse (Θ (e, g τ)) * edgeFrame r f e (0, g τ) =
        C * (chartDeriv z (r.map (e, g τ))).comp ((f (r.map (e, g τ))).restrictScalars ℝ) :=
    fun τ hτ => by
      obtain ⟨hm, -, hΘ⟩ := hg τ hτ
      rw [hΘ, mul_assoc, frameInChart_mul_edgeFrame_triangle hr hm]
  have hl := endLimit_chart_frame hf hr' hc hT hz hend
  rw [chartDeriv_self] at hl
  have hlim : EndLimit (fun p => Ring.inverse (Θ (e, g p.2)) * edgeFrame r f e (0, g p.2))
      (fun _ => C * (f z).restrictScalars ℝ) σ := by
    refine (((EndLimit.const C σ).mul hl).congr (T₀ := T₀) fun p _ hp => ?_).congr_limit
      fun _ _ => rfl
    rw [key _ hp, (hg _ hp).2.1]
  refine ⟨hlim, fun R hR τ hτ => ?_⟩
  refine hlim.eq_of_static (s := 0) (R := max T₀ R) (left_mem_Icc.2 zero_le_one)
    (fun a b ha hb => ?_) hτ
  show Ring.inverse (Θ (e, g a)) * _ = Ring.inverse (Θ (e, g b)) * _
  rw [key a ((le_max_left _ _).trans ha), key b ((le_max_left _ _).trans hb),
    hR a b ((le_max_right _ _).trans ha) ((le_max_right _ _).trans hb)]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Gauges exist.** For a representative static near the three ends the gauge is static there,
at the middle corner in its coordinates. -/
theorem exists_triangle_gauge (hF : F.ExtendsLocally) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsTriangleGauge F r x y v k G ∧
      ∀ R, IsTriangleStatic r K Jab Jbc Jac R → ∃ R', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R',
        G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
          G (cornerPoint (s, t)) = G (cornerPoint (s, -R')) := by
  obtain ⟨Θ, cy, cv, T, ε, hT0, hε, -, hΘs, hΘ, ⟨hcyu, hcyc⟩, ⟨hcvu, -⟩, hΘx, hΘv, hΘy⟩ :=
    exists_triangle_trivialisation hr
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr hK
  obtain ⟨Rc, hRc⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  set path : (X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun f c t => Ring.inverse (Θ (c, t)) * edgeFrame r f c (0, t) with hpath
  -- the paths along the edges
  have hp0 : ∀ {t : ℝ}, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun ht =>
    (edge_mem_triangleStrip ht).1
  have hp1 : ∀ t, ((1, t) : ℝ × ℝ) ∈ triangleStrip := fun t =>
    ⟨⟨by simp, mem_univ _⟩, fun h => by simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩
  have key : ∀ {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {S : Set X} {c : ℝ} {U : Set ℝ},
      IsOpen U → ExtendsLocallyAlong S f → (∀ q ∈ S, Function.Bijective (f q)) →
      (∀ t ∈ U, (c, t) ∈ triangleStrip ∧ IsEdgePoint Tα Tβ Tγ S (c, t)) →
      ContDiffOn ℝ ∞ (path f c) U ∧
        ∀ t ∈ U, IsUnit (path f c t) ∧ Commute (path f c t) (FloerAnalysis.Gauge.mulI d) := by
    intro f S c U hU hf hb hm
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨hsm, -⟩ := edgeFrame_triangle hr (hm t ht).2 hf hb
      exact ((contDiffOn_inverse (hΘs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun u hu => (hm u hu).1) fun u hu => (hΘ _ (hm u hu).1).1) t ht).clm_comp
          hsm.contDiffWithinAt
    · obtain ⟨-, heu, hei⟩ := edgeFrame_triangle hr (hm t ht).2 hf hb
      obtain ⟨hu, hi⟩ := hΘ _ (hm t ht).1
      refine ⟨hu.ringInverse.mul heu, ?_⟩
      show _ * _ = _ * _
      have e : Ring.inverse (Θ (c, t)) * frameStructure r (c, t) =
          FloerAnalysis.Gauge.mulI d * Ring.inverse (Θ (c, t)) := by
        calc Ring.inverse (Θ (c, t)) * frameStructure r (c, t)
            = Ring.inverse (Θ (c, t)) * (frameStructure r (c, t) * Θ (c, t)) *
                Ring.inverse (Θ (c, t)) := by
              rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
          _ = _ := by rw [hi, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      simp only [hpath]
      rw [mul_assoc, ← hei, ← mul_assoc, e, mul_assoc]
  obtain ⟨has, hau⟩ := key (c := 0) isOpen_Iio hF.1.2 F.ab.bijective_β fun t ht =>
    ⟨hp0 (ne_of_lt ht), Or.inr (Or.inl ⟨rfl, ht, rfl⟩)⟩
  obtain ⟨hbs, hbu⟩ := key (c := 0) isOpen_Ioi hF.2.2.2 F.ac.bijective_β fun t ht =>
    ⟨hp0 (ne_of_gt ht), Or.inr (Or.inr ⟨rfl, ht, rfl⟩)⟩
  obtain ⟨hcs, hcu⟩ := key (c := 1) isOpen_univ hF.1.1 F.ab.bijective_α fun t _ =>
    ⟨hp1 t, Or.inl ⟨rfl, rfl⟩⟩
  -- the limits at the corners
  have hxlim : ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (S : Set X) (c : ℝ), c = 0 ∨ c = 1 →
      ExtendsLocallyAlong S f → (∀ τ, (reparam r (leftFold (1 / 4))).map (c, τ) ∈ S) → x ∈ S →
      EndLimit (fun p => path f c p.2) (fun _ => (f x).restrictScalars ℝ) (-1) ∧
      ∀ R, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, r.map (s, t) = r.map (s, -R)) →
        ∀ t ≤ -(max T 1 ⊔ R), path f c t = (f x).restrictScalars ℝ := by
    intro f S c hc hf hS hz
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
    obtain ⟨h1, h2⟩ := endLimit_edge_path hr hφl hcI hS hz (σ := -1) hφl.2.2.2.2.2.1 hf (Θ := Θ)
      (C := 1) (e := c) (g := id) (T₀ := max T 1) fun τ hτ => by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hτ
        have hm : (c, τ) ∈ triangleStrip := ⟨⟨hcI, mem_univ _⟩, fun h => by
          have : τ = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
          linarith [le_max_right T 1]⟩
        refine ⟨hm, ?_, ?_⟩
        · show r.map (leftFold (1 / 4) (c, τ)) = r.map (c, τ)
          rw [(leftFold_eq (by norm_num) (by norm_num) (c, τ)).1
            (Or.inl (by show τ ≤ -(2 * (1 / 4)); linarith [le_max_right T 1]))]
        · obtain ⟨hsrc, e⟩ := hΘx (c, τ) hm (by show τ ≤ -T; linarith [le_max_left T 1])
          rw [id_eq, e, Ring.inverse_inverse (frameInChart_inverse (hr.2.1 _ hm) hsrc), one_mul]
    simp only [one_mul] at h1 h2
    refine ⟨h1, fun R hR t ht => h2 R (fun a b ha hb => ?_) t ?_⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha hb
      show r.map (c, a) = r.map (c, b)
      rw [hR c hcI a (by linarith), hR c hcI b (by linarith)]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
  have hvlim : ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (S : Set X) (c : ℝ), c = 0 ∨ c = 1 →
      ExtendsLocallyAlong S f → (∀ τ, (reparam r (rightFold (1 / 4))).map (c, τ) ∈ S) → v ∈ S →
      EndLimit (fun p => path f c p.2) (fun _ => Ring.inverse cv * (f v).restrictScalars ℝ) 1 ∧
      ∀ R, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, r.map (s, -t) = r.map (s, R)) →
        ∀ t, max T 1 ⊔ R ≤ t → path f c t = Ring.inverse cv * (f v).restrictScalars ℝ := by
    intro f S c hc hf hS hz
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
    obtain ⟨h1, h2⟩ := endLimit_edge_path hr hφr hcI hS hz (σ := 1) hφr.2.2.2.2.2.2 hf (Θ := Θ)
      (C := Ring.inverse cv) (e := c) (g := id) (T₀ := max T 1) fun τ hτ => by
        simp only [Units.val_one, Int.cast_one, one_mul] at hτ
        have hm : (c, τ) ∈ triangleStrip := ⟨⟨hcI, mem_univ _⟩, fun h => by
          have : τ = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
          linarith [le_max_right T 1]⟩
        refine ⟨hm, ?_, ?_⟩
        · show r.map (rightFold (1 / 4) (c, τ)) = r.map (c, τ)
          rw [(rightFold_eq (by norm_num) (by norm_num) (c, τ)).1
            (Or.inl (by show 2 * (1 / 4) ≤ τ; linarith [le_max_right T 1]))]
        · obtain ⟨hsrc, e⟩ := hΘv (c, τ) hm (by show T ≤ τ; linarith [le_max_left T 1])
          rw [id_eq, e, inverse_inverse_mul (frameInChart_inverse (hr.2.1 _ hm) hsrc) hcvu]
    refine ⟨h1, fun R hR t ht => h2 R (fun a b ha hb => ?_) t ?_⟩
    · simp only [Units.val_one, Int.cast_one, one_mul] at ha hb
      show r.map (c, a) = r.map (c, b)
      have ea := hR c hcI (-a) (by linarith)
      have eb := hR c hcI (-b) (by linarith)
      rw [neg_neg] at ea eb
      rw [ea, eb]
    · simp only [Units.val_one, Int.cast_one, one_mul]
      linarith
  have hylim : ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (S : Set X) (c : ℝ), c = 0 ∨ c = 1 →
      ExtendsLocallyAlong S f → (∀ τ, (reparam (cornerRep r K) cornerFold).map (c, τ) ∈ S) →
      y ∈ S →
      EndLimit (fun q => path f 0 (cornerPoint (c, q.2)).2)
          (fun _ => Ring.inverse cy * (f y).restrictScalars ℝ) (-1) ∧
      ∀ R, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
          r.map (cornerPoint (s, t)) = r.map (cornerPoint (s, -R))) →
        ∀ τ ≤ -(max Rc 2 ⊔ R),
          path f 0 (cornerPoint (c, τ)).2 = Ring.inverse cy * (f y).restrictScalars ℝ := by
    intro f S c hc hf hS hz
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
    have hedge : ∀ τ, τ < 0 → cornerPoint (c, τ) = (0, (cornerPoint (c, τ)).2) := fun τ hτ => by
      rcases hc with rfl | rfl
      · exact Prod.ext (cornerPoint_edge hτ).1.1 rfl
      · exact Prod.ext (cornerPoint_edge hτ).2.1 rfl
    obtain ⟨h1, h2⟩ := endLimit_edge_path hr hφc hcI hS hz (σ := -1) hφc.2.2.2.2.2.1 hf (Θ := Θ)
      (C := Ring.inverse cy) (e := 0) (g := fun τ => (cornerPoint (c, τ)).2) (T₀ := max Rc 2)
      fun τ hτ => by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hτ
        have hτ0 : τ < 0 := by linarith [le_max_right Rc 2]
        have hm : cornerPoint (c, τ) ∈ triangleStrip :=
          (cornerPoint_mem (q := (c, τ)) ⟨hcI, mem_univ _⟩ hτ0).1
        simp only [← hedge τ hτ0]
        refine ⟨hm, ?_, ?_⟩
        · show r.map (cornerPoint (cornerFold (c, τ))) = _
          rw [cornerFold, foldTime_of_le one_pos (show τ ≤ -(2 * 1) by
            linarith [le_max_right Rc 2])]
        · obtain ⟨hsrc, e⟩ := hΘy _ hm (hRc _ (show τ ≤ -Rc by linarith [le_max_left Rc 2]))
          rw [e, inverse_inverse_mul (frameInChart_inverse (hr.2.1 _ hm) hsrc) hcyu]
    refine ⟨h1, fun R hR τ hτ => h2 (max Rc 2 ⊔ R) (fun a b ha hb => ?_) τ ?_⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha hb
      have a0 : a < 0 := by linarith [le_max_right Rc 2, le_max_left (max Rc 2) R]
      have b0 : b < 0 := by linarith [le_max_right Rc 2, le_max_left (max Rc 2) R]
      rw [← hedge a a0, ← hedge b b0, hR c hcI a (by linarith [le_max_right (max Rc 2) R]),
        hR c hcI b (by linarith [le_max_right (max Rc 2) R])]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      refine max_le ?_ (by linarith)
      linarith [le_max_left (max Rc 2) R]
  obtain ⟨ham, hast⟩ := hxlim _ _ 0 (Or.inl rfl) hF.1.2 (fun τ => (map_edge_mem hφl τ).2) hxI.2
  obtain ⟨hcm, hcst⟩ := hxlim _ _ 1 (Or.inr rfl) hF.1.1 (fun τ => (map_edge_mem hφl τ).1) hxI.1
  obtain ⟨hbp, hbst⟩ := hvlim _ _ 0 (Or.inl rfl) hF.2.2.2 (fun τ => (map_edge_mem hφr τ).2) hvI.2
  obtain ⟨hcp, hcst'⟩ := hvlim _ _ 1 (Or.inr rfl) hF.1.1 (fun τ => (map_edge_mem hφr τ).1) hvI.1
  obtain ⟨hby, hbyst⟩ := hylim _ _ 0 (Or.inl rfl) hF.2.2.2 (fun τ => (map_edge_mem hφc τ).2) hyI.2
  obtain ⟨hay, hayst⟩ := hylim _ _ 1 (Or.inr rfl) hF.1.2 (fun τ => (map_edge_mem hφc τ).1) hyI.1
  set αy := Ring.inverse cy * (F.ac.frameβ y).restrictScalars ℝ with hαy
  have hrot : ∀ {A B : Set X} (H : FramedTori (d := d) A B) {q : X}, q ∈ A ∩ B →
      (H.frameα q).restrictScalars ℝ =
        (H.frameβ q).restrictScalars ℝ * FloerAnalysis.TR.endRotation (H.angle q) 1 :=
    fun H q hq => ContinuousLinearMap.ext (H.rotation q hq)
  have eay : Ring.inverse cy * (F.ab.frameβ y).restrictScalars ℝ =
      αy * FloerAnalysis.TR.endRotation (F.bc.angle y) 1 := by
    rw [hαy, mul_assoc, ← F.frame_γ y hyI.2, ← hrot F.bc hyI, F.frame_β y hyI.1]
  have ecv : Ring.inverse cv * (F.ab.frameα v).restrictScalars ℝ =
      Ring.inverse cv * (F.ac.frameβ v).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (F.ac.angle v) 1 := by
    rw [mul_assoc, ← hrot F.ac hvI, F.frame_α v hvI.1]
  rw [eay] at hay hayst
  have hαyu : IsUnit αy ∧ Commute αy (FloerAnalysis.Gauge.mulI d) :=
    ⟨hcyu.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 (F.ac.bijective_β y hyI.2)),
      (commute_inverse hcyc hcyu).mul_left (commute_restrictScalars _)⟩
  obtain ⟨k, W, hWs, hWu, hWe, hWl, hWr, hWc, hWst⟩ := exists_triangle_fill has hbs
    (contDiffOn_univ.1 hcs) (fun t ht => hau t ht) (fun t ht => hbu t ht)
    (fun t => hcu t (mem_univ t)) ham hcm hbp hcp hby hay
    (ContinuousLinearMap.isUnit_iff_bijective.2 (F.ab.bijective_β x hxI.2))
    (hcvu.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 (F.ac.bijective_β v hvI.2)))
    hαyu (hrot F.ab hxI) ecv
  have hedge : ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) {c t : ℝ}, (c, t) ∈ triangleStrip →
      ∀ w, r.frame (c, t) ((Θ (c, t) * path f c t) w) = f (r.map (c, t)) w := by
    intro f c t hp w
    simp only [hpath]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hΘ _ hp).1, one_mul]
    exact DFunLike.congr_fun (hr.2.1 _ hp).1 _
  refine ⟨k, fun p => Θ p * W p, ⟨hΘs.clm_comp hWs, fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hΘ p hp).1.mul (hWu p hp).1), fun p hp w => ?_,
    fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_, EndLimit.convergesAtEnd ?_,
    EndLimit.convergesAtEnd ?_, EndLimit.convergesAtEnd ?_⟩, fun R hR => ?_⟩
  · have e : frameStructure r p * (Θ p * W p) = Θ p * W p * FloerAnalysis.Gauge.mulI d := by
      rw [← mul_assoc, (hΘ p hp).2, mul_assoc, ← (hWu p hp).2.eq, mul_assoc]
    have e' : (Θ p * W p) (Complex.I • w) = frameStructure r p ((Θ p * W p) w) :=
      (DFunLike.congr_fun e w).symm
    rw [e', frame_triangleStructure hr hp]
  · rw [(hWe t).1]
    exact hedge _ (hp1 t) w
  · rw [(hWe t).2.1 ht]
    exact hedge _ (hp0 ht.ne) w
  · rw [(hWe t).2.2 ht]
    exact hedge _ (hp0 ht.ne') w
  · refine hWl.congr (T₀ := max T 1) fun p hp hpT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hpT
    have hm : p ∈ triangleStrip := ⟨hp, fun h => by
      have : p.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [le_max_right T 1]⟩
    obtain ⟨hsrc, e⟩ := hΘx p hm (by linarith [le_max_left T 1])
    show r.frameInChart x p * (Θ p * W p) = W p
    rw [e, ← mul_assoc, Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hm) hsrc),
      one_mul]
  · refine (((EndLimit.const cy (-1)).mul hWc).congr_limit fun s _ => ?_).congr
      (T₀ := max Rc 2) fun q hq hqT => ?_
    · show _ = cy * (Ring.inverse cy * _ * _)
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hcyu, one_mul,
        F.frame_γ y hyI.2]
      rfl
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
      have hm := (cornerPoint_mem hq (show q.2 < 0 by linarith [le_max_right Rc 2])).1
      obtain ⟨hsrc, e⟩ := hΘy _ hm (hRc q (by linarith [le_max_left Rc 2]))
      show r.frameInChart y (cornerPoint q) * (Θ (cornerPoint q) * W (cornerPoint q)) =
        cy * W (cornerPoint q)
      rw [e, ← mul_assoc, ← mul_assoc,
        Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 _ hm) hsrc), one_mul]
  · refine (((EndLimit.const cv 1).mul hWr).congr_limit fun s _ => ?_).congr
      (T₀ := max T 1) fun p hp hpT => ?_
    · show _ = cv * (Ring.inverse cv * _ * _)
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hcvu, one_mul]
      rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hpT
      have hm : p ∈ triangleStrip := ⟨hp, fun h => by
        have : p.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
        linarith [le_max_right T 1]⟩
      obtain ⟨hsrc, e⟩ := hΘv p hm (by linarith [le_max_left T 1])
      show r.frameInChart v p * (Θ p * W p) = cv * W p
      rw [e, ← mul_assoc, ← mul_assoc,
        Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hm) hsrc), one_mul]
  · -- constant in time
    set R₁ := max T 1 ⊔ R with hR₁
    set R₂ := max Rc 2 ⊔ R with hR₂
    obtain ⟨R', hR'⟩ := hWst (max R₁ R₂) (fun t =>
      ⟨fun ht => ⟨hast R (fun s hs t ht => (hR.2 s hs t ht).1.1) t (by
          linarith [le_max_left R₁ R₂]),
        hcst R (fun s hs t ht => (hR.2 s hs t ht).1.1) t (by linarith [le_max_left R₁ R₂])⟩,
      fun ht => ⟨hbst R (fun s hs t ht => (hR.2 s hs t ht).2.1.1) t (by
          linarith [le_max_left R₁ R₂]),
        hcst' R (fun s hs t ht => (hR.2 s hs t ht).2.1.1) t (by linarith [le_max_left R₁ R₂])⟩⟩)
      fun τ hτ => ⟨hbyst R (fun s hs t ht => (hR.2 s hs t ht).2.2.1) τ (by
          linarith [le_max_right R₁ R₂]),
        hayst R (fun s hs t ht => (hR.2 s hs t ht).2.2.1) τ (by linarith [le_max_right R₁ R₂])⟩
    refine ⟨max R' (max R₁ R₂), fun s hs t ht => ?_⟩
    set R₃ := max R' (max R₁ R₂) with hR₃
    have g' : R' ≤ R₃ := le_max_left _ _
    have g₁ : max T 1 ≤ R₃ :=
      ((le_max_left _ R).trans (le_max_left R₁ R₂)).trans (le_max_right _ _)
    have g₂ : max Rc 2 ≤ R₃ :=
      ((le_max_left _ R).trans (le_max_right R₁ R₂)).trans (le_max_right _ _)
    have gR : R ≤ R₃ :=
      ((le_max_right (max T 1) R).trans (le_max_left R₁ R₂)).trans (le_max_right _ _)
    have hne : ∀ u : ℝ, u ≠ 0 → ((s, u) : ℝ × ℝ) ∈ triangleStrip := fun u hu =>
      ⟨⟨hs, mem_univ _⟩, fun h => hu (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
    refine ⟨?_, ?_, ?_⟩
    · have e : ∀ u ≤ -R₃, Θ (s, u) * W (s, u) = Ring.inverse (r.frameInChart x (s, -R)) *
          ((F.ab.frameβ x).restrictScalars ℝ *
            FloerAnalysis.TR.endRotation (F.ab.angle x) s) := fun u hu => by
        obtain ⟨hm1, hm2, -⟩ := (hR.2 s hs u (by linarith)).1
        rw [((hR' s u hs).1 (by linarith)).1, (hΘx (s, u)
            (hne u (by linarith [le_max_right T 1])) (by
          show u ≤ -T; linarith [le_max_left T 1])).2, frameInChart_eq, frameInChart_eq, hm1, hm2]
      show Θ (s, t) * W (s, t) = Θ (s, -R₃) * W (s, -R₃)
      rw [e t ht, e _ le_rfl]
    · have e : ∀ u ≤ -R₃, Θ (s, -u) * W (s, -u) = Ring.inverse (r.frameInChart v (s, R)) * cv *
          (Ring.inverse cv * (F.ac.frameβ v).restrictScalars ℝ *
            FloerAnalysis.TR.endRotation (shiftEnd k (F.ac.angle v)) s) := fun u hu => by
        obtain ⟨hm1, hm2, -⟩ := (hR.2 s hs u (by linarith)).2.1
        rw [(hR' s (-u) hs).2 (by linarith), (hΘv (s, -u)
            (hne (-u) (by linarith [le_max_right T 1])) (by
          show T ≤ -u; linarith [le_max_left T 1])).2, frameInChart_eq, frameInChart_eq, hm1, hm2]
      show Θ (s, -t) * W (s, -t) = Θ (s, R₃) * W (s, R₃)
      rw [e t ht, ← neg_neg R₃, e _ le_rfl]
    · have e : ∀ u ≤ -R₃, Θ (cornerPoint (s, u)) * W (cornerPoint (s, u)) =
          Ring.inverse (r.frameInChart y (cornerPoint (s, -R))) * cy *
            (αy * FloerAnalysis.TR.endRotation (F.bc.angle y) s) := fun u hu => by
        obtain ⟨hm1, hm2, -⟩ := (hR.2 s hs u (by linarith)).2.2
        have hm := (cornerPoint_mem (q := (s, u)) ⟨hs, mem_univ _⟩
          (show u < 0 by linarith [le_max_right Rc 2])).1
        rw [((hR' s u hs).1 (by linarith)).2, (hΘy _ hm (hRc (s, u) (by
          show u ≤ -Rc; linarith [le_max_left Rc 2]))).2, frameInChart_eq, frameInChart_eq,
          show r.map (cornerPoint (s, u)) = r.map (cornerPoint (s, -R)) from hm1,
          show r.frame (cornerPoint (s, u)) = r.frame (cornerPoint (s, -R)) from hm2]
      show Θ (cornerPoint (s, t)) * W (cornerPoint (s, t)) =
        Θ (cornerPoint (s, -R₃)) * W (cornerPoint (s, -R₃))
      rw [e t ht, e _ le_rfl]

end FarFloer.Signs
