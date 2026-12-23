/-
The section of a holomorphic triangle in a chart family is a good unknown.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceDecay
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# The sections of holomorphic triangles are good

A holomorphic triangle is smooth off the vertices and converges exponentially with all derivatives
in the coordinates of each vertex.  A chart family along a triangle is static there, so the
inverse chart carries this to its section: this is smooth up to the edges and decays exponentially
with all derivatives at the three ends, hence is a good unknown of the operator on the triangle.

## Main results

* `FarFloer.Signs.endLimit_inverse_chart`: smooth coordinates of a map converging exponentially.
* `FarFloer.Signs.rep_mem_triangleSections_of_triangle`: a smooth triangle with exponential ends.
* `FarFloer.Signs.rep_mem_triangleSections_of_moduli`: holomorphic triangles of a multi-diagram.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip)
open Complex (I equivRealProdCLM)
open FarFloer.ContactIndependence (cornerPoint triangleSections)

noncomputable section

namespace FarFloer.Signs

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Exponential convergence at an end, as a limit of the preferred coordinates there. -/
theorem endLimit_extChartAt {f : ℝ × ℝ → X} {z : X} {σ : ℤˣ}
    (hf : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (endMap σ p)) z) :
    (∃ T, ∀ q ∈ HeegaardFloer.strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
        f q ∈ (extChartAt 𝓘(ℝ, E) z).source) ∧
      EndLimit (fun q => extChartAt 𝓘(ℝ, E) z (f q)) (fun _ => extChartAt 𝓘(ℝ, E) z z) σ := by
  obtain ⟨δ, hδ, R, hsrc, hfd, hdec⟩ := hf
  set c := extChartAt 𝓘(ℝ, E) z z
  set g := fun p => extChartAt 𝓘(ℝ, E) z (f (endMap σ p))
  refine ⟨⟨R, fun q hq hqR => ?_⟩, contDiffOn_const, ?_⟩
  · have h := hsrc (x := endMap σ q) ⟨(endMap_mem_strip σ hq).1, by
      simpa [endMap_apply, mem_Ici] using hqR⟩
    simpa [Transverse.endMap_endMap] using h
  have hb : HasBoundedDerivs (fun p => g p - c) R := by
    refine ⟨hfd.sub contDiffOn_const, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hdec n
    refine ⟨|C| * Real.exp |δ * R|, fun p hp => (hC p hp).trans ?_⟩
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    nlinarith [show R ≤ p.2 from hp.2, neg_abs_le (δ * R)]
  obtain ⟨C, hC⟩ := hdec 0
  refine ⟨R, δ, C, hδ, ?_, fun p hp => by
    have h := hC p hp
    rwa [norm_iteratedFDerivWithin_zero] at h⟩
  refine Transverse.hasBoundedDerivs_congr (Orientation.hasBoundedDerivs_of_uniformBounds
    ((Orientation.uniformBounds_of_hasBoundedDerivs hb).add
      (HasUniformDerivBounds.of_const (c := fun _ : Unit => c) fun _ => le_rfl)
      (uniqueDiffOn_halfStrip R))) fun p _ => ?_
  simp [g]

/-- **Smooth coordinates of an exponentially converging map.**  Read in coordinates that depend
smoothly on an abscissa and vanish at the limit, a map converging exponentially at an end decays
with all derivatives there. -/
theorem endLimit_inverse_chart [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ × ℝ → X} {z : X} {σ : ℤˣ}
    (hf : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (endMap σ p)) z)
    {a : ℝ × ℝ → ℝ} (ha : EndLimit a id σ) {Ψ : ℝ × X → V} {W : Set (ℝ × X)} (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, (s, z) ∈ W ∧ Ψ (s, z) = 0) :
    EndLimit (fun q => Ψ (a q, f q)) (fun _ => 0) σ := by
  obtain ⟨⟨T, hT⟩, hlim⟩ := endLimit_extChartAt hf
  set e := extChartAt 𝓘(ℝ, E) z
  set U : Set (ℝ × E) := {q | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ W}
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, e.symm q.2)) {q | q.2 ∈ e.target} :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm z).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq)
  have hU : IsOpen U := hsymm.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target z).preimage continuous_snd) hW
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × E => Ψ (q.1, e.symm q.2)) U :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hsymm.mono fun q hq => hq.1) fun q hq => hq.2)
  have hy : e.symm (e z) = z := e.left_inv (mem_extChartAt_source z)
  have h := (ha.prodMk hlim).comp (Φ := fun b : ℝ × (ℝ × E) => Ψ (b.2.1, e.symm b.2.2))
    (V := Prod.snd ⁻¹' U) (hU.preimage continuous_snd)
    (hG.comp contDiff_snd.contDiffOn fun b hb => hb.2)
    fun s hs => ⟨e.map_source (mem_extChartAt_source z), by
      show (id s, e.symm (e z)) ∈ W
      rw [hy]; exact (hz s hs).1⟩
  refine (h.congr (T₀ := T) fun q hq hqT => ?_).congr_limit fun s hs => ?_
  · show Ψ (a q, f q) = Ψ (a q, e.symm (e (f q)))
    rw [e.left_inv (hT q hq hqT)]
  · show (0 : V) = Ψ (id s, e.symm (e z))
    rw [hy]
    exact ((hz s hs).2).symm

end End

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **A smooth triangle with exponential ends** has as its section in a chart family a good
unknown. -/
theorem rep_mem_triangleSections_of_triangle {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => cornerForm 1 (diskExtension u) (q.1, -q.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => cornerForm (-I) (diskExtension u) (q.1, -q.2)) y)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) v)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    Punctured.rep ξ ∈ triangleSections d := by
  set f := Punctured.rep ξ with hfdef
  have hread : ∀ q ∈ FloerAnalysis.triangleStrip,
      (q, stripForm u q) ∈ W ∧ Ψ (q, stripForm u q) = f q := fun q hq => hc.inverse_stripForm hξ hq
  have hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip :=
    ((hc.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk (contMDiffOn_stripForm_triangle hsm))
      fun q hq => (hread q hq).1).contDiffOn).congr fun q hq => (hread q hq).2.symm
  have hR := hc.time_nonneg
  -- the ends of the strip
  have hstrip : ∀ (σ : ℤˣ) (z : X),
      ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun q => stripForm u (endMap σ q)) z →
      (∀ s t t' : ℝ, ∀ w : X, ((s, t), w) ∈ W → R < ((σ : ℤ) : ℝ) * t →
        R < ((σ : ℤ) : ℝ) * t' → Ψ ((s, t'), w) = Ψ ((s, t), w)) →
      (∀ q ∈ FloerAnalysis.triangleStrip, R < ((σ : ℤ) : ℝ) * q.2 →
        (q, z) ∈ W ∧ Ψ (q, z) = 0) →
      EndLimit f (fun _ => 0) σ := fun σ z hconv hstat hzero => by
    have hσ : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * (R + 1)) = R + 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hin : ∀ {q : ℝ × ℝ}, q.1 ∈ Icc (0 : ℝ) 1 → R < ((σ : ℤ) : ℝ) * q.2 →
        q ∈ FloerAnalysis.triangleStrip := fun hq hqR => ⟨⟨hq, mem_univ _⟩, fun h => by
      rw [mem_singleton_iff.1 h, Prod.snd_zero, mul_zero] at hqR
      linarith⟩
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        fun b : ℝ × X => (((b.1, ((σ : ℤ) : ℝ) * (R + 1)) : ℝ × ℝ), b.2) :=
      ((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine (endLimit_inverse_chart hconv (EndLimit.of_fst contDiffOn_id σ)
      (hc.isOpen_target.preimage hι.continuous)
      (hc.contMDiffOn_inverse.comp hι.contMDiffOn fun b hb => hb) fun s hs =>
        hzero _ (hin hs (by rw [hσ]; exact lt_add_one R)) (by rw [hσ]; exact lt_add_one R)).congr
      (T₀ := R + 1) fun q hq hqR => ?_
    have hq' := hread q (hin hq.1 (lt_of_lt_of_le (lt_add_one R) hqR))
    exact hq'.2.symm.trans (hstat q.1 q.2 _ _ hq'.1 (lt_of_lt_of_le (lt_add_one R) hqR)
      (by rw [hσ]; exact lt_add_one R)).symm
  -- the middle corner
  have hcorner : EndLimit (f ∘ cornerPoint) (fun _ => 0) (-1) := by
    obtain ⟨e, T, he, hcoord⟩ := exists_cornerCoord_corner
    obtain ⟨T₁, δ, C, hT₁, -, hC, hδ, -, hdec⟩ := he.exists_bounds_ge (max T 1)
    set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -(R + 1))
    have hγ : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun s =>
      (Punctured.contDiffAt_cornerInv (show -(R + 1) < 0 by linarith)).comp s
        (contDiffAt_id.prodMk contDiffAt_const)
    have hγp : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip ∧
        cornerCoord (γ s) = (s, -(R + 1)) := fun s hs => by
      obtain ⟨h₁, h₂, -⟩ := cornerInv_point (w := (s, -(R + 1))) hs
        (show -(R + 1) < 0 by linarith)
      exact ⟨h₁, h₂⟩
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        fun b : ℝ × X => ((γ b.1 : ℝ × ℝ), b.2) :=
      (hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have ha : EndLimit (fun q : ℝ × ℝ => q.1 + (e q).1) id (-1) :=
      ((EndLimit.of_fst contDiffOn_id (-1)).add (he.comp_contDiff contDiff_fst)).congr_limit
        fun s _ => by simp
    have hconv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
        (fun q => cornerForm (-I) (diskExtension u) (endMap (-1) q)) y := by
      simpa [endMap_apply] using hy
    refine (endLimit_inverse_chart hconv ha (hc.isOpen_target.preimage hι.continuous)
      (hc.contMDiffOn_inverse.comp hι.contMDiffOn fun b hb => hb) fun s hs =>
        hc.inverse_corner (hγp s hs).1
          (by rw [(hγp s hs).2]; exact neg_lt_neg (lt_add_one R))).congr
      (T₀ := max T₁ (R + C + 3)) fun q hq hqT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      max_le_iff] at hqT
    obtain ⟨hp, hcc⟩ := hcoord q hq (((le_max_left _ _).trans hT₁).trans hqT.1)
    have hq0 : q.2 < 0 := by linarith [(le_max_right T 1).trans hT₁]
    have hel : ‖e q‖ ≤ C := by
      have h := hdec (q.1, -q.2) ⟨hq.1, hqT.1⟩
      simp only [endMap_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, neg_neg, sub_zero, Prod.mk.eta] at h
      exact h.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by nlinarith)))
    have hl : Real.log 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.log_le_sub_one_of_pos two_pos, Real.pi_gt_three]
    have hdeep : (cornerCoord (cornerPoint q)).2 < -R := by
      rw [hcc]
      simp only [Prod.snd_add]
      linarith [(abs_le.1 ((Real.norm_eq_abs _).symm.le.trans ((norm_snd_le (e q)).trans hel))).2]
    have hfst : (cornerCoord (cornerPoint q)).1 = q.1 + (e q).1 := by rw [hcc]; simp
    have hs : q.1 + (e q).1 ∈ Icc (0 : ℝ) 1 := hfst ▸ (mapsTo_cornerCoord hp).1.1
    have hpt : stripForm u (cornerPoint q) = cornerForm (-I) (diskExtension u) q := by
      rw [← Orientation.diskExtension_stripPoint_eq,
        stripPoint_eq_of_halfPlanePoint (ContactIndependence.add_one_ne_zero hq0)
          (ContactIndependence.halfPlanePoint_cornerPoint hq0),
        Orientation.stripPoint_eq_stripMap]
      rfl
    show f (cornerPoint q) = Ψ (γ (q.1 + (e q).1), cornerForm (-I) (diskExtension u) q)
    rw [← hpt, ← (hread _ hp).2, ((hc.inverse_static_corner (hread _ hp).1 hp (hγp _ hs).1 hdeep
      (by rw [(hγp _ hs).2]; exact neg_lt_neg (lt_add_one R))
      (by rw [(hγp _ hs).2, hfst])).2)]
  refine ⟨mem_triangleTargets_iff.2 ⟨fun q hq =>
      Punctured.rep_of_notMem ξ fun h => hq (puncturedStrip_zero.subset h), hf, fun σ => ?_,
      hcorner⟩, fun t => ⟨Punctured.rep_mem_edge ξ (Or.inl rfl),
        Punctured.rep_mem_edge ξ (Or.inr rfl)⟩⟩
  rw [← stripForm_eq_cornerForm] at hx hv
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact hstrip 1 v (by simpa [endMap_apply] using hv)
      (fun s t t' w hw ht ht' => (hc.inverse_static_pos hw (by simpa using ht)
        (by simpa using ht')).2)
      fun q hq hqR => hc.inverse_top hq (by simpa using hqR)
  · exact hstrip (-1) x (by simpa [endMap_apply] using hx)
      (fun s t t' w hw ht ht' => (hc.inverse_static_neg hw (by simp at ht; linarith)
        (by simp at ht'; linarith)).2)
      fun q hq hqR => hc.inverse_bottom hq (by simp at hqR; linarith)

/-- **The sections of holomorphic triangles of a multi-diagram are good.** -/
theorem rep_mem_triangleSections_of_moduli {n : ℕ} {D : MultiDiagram n} (A : MultiAnalyticData D)
    {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jac) {T : ℝ}
    {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) A.marked
      A.nearDiagonal A.metric Jab Jbc Jac T J)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    Punctured.rep ξ ∈ triangleSections D.d := by
  obtain ⟨hsm, hx, hy, hv⟩ := A.triangle_regularity hij hjl hil hab hbc hac hJ hu
  exact rep_mem_triangleSections_of_triangle hc hsm hx hy hv hξ

end FarFloer.Signs

end
