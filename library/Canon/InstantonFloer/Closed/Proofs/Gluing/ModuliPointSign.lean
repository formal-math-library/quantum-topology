/-
The sign of glued borders at the glued points of the moduli spaces of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointJets
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliEndSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns

/-!
# The sign of glued borders at the glued points

The points of a glued half-line are near the two pieces and their late ends tend to the end of
the spliced paths, of which they are transforms.  So glued borders which frame at the points and
along all families near the pieces with the end of the spliced paths have at the points, for the
framing of their own late end, the sign they have along the spliced paths.

## Main results

* `FarTopology.InstantonClosed.eventually_isPathSign_gluedPoints_before`,
  `FarTopology.InstantonClosed.eventually_isPathSign_gluedPoints_after`: the sign at the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  {E : ℝ → moduliSpace H d d' a c}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A point of the moduli space joins the first representative to its late end, a transform of
the second. -/
theorem exists_moduliEnd_isEndPath (x : moduliSpace H d d' a c) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    ∃ k ∈ gaugeGroup M, moduliEnd x.1 = gaugeTransform e' k (gaugeTransform e' g (d'.rep c)) ∧
      IsEndPath e (d.rep a) (moduliEnd x.1) (pathForm x.1) := by
  obtain ⟨B, g', hg', hB, hF⟩ := x.2
  have hq := moduliEnd_eq hB.1 hF
  refine ⟨fun y => star (g y) * g' y, mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hg', ?_, ?_⟩
  · rw [hq, ← gaugeTransform_mul e' hg (mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hg')]
    congr 1
    funext y
    rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg.2 y]
    simp
  · rw [hq, show pathForm x.1 = B from funext fun t => funext fun i => funext fun y => hF t y i]
    exact isEndPath_of_homotopy_isFlowLine hB.1

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Late ends of points uniformly near paths with a fixed end tend to this end. -/
theorem eventually_norm_moduliEnd_sub_le {S : ℝ → ℝ → Form M} {γ : Form M}
    (hS : ∀ T, IsEndPath e (d.rep a) γ (S T))
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i y, ‖(E T).1 (t, y) i - S T t i y‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ i y, ‖moduliEnd (E T).1 i y - γ i y‖ ≤ ε := by
  filter_upwards [hnear ε hε] with T hT i y
  obtain ⟨k, hk, hkq, hE⟩ := exists_moduliEnd_isEndPath (E T) one_mem_gaugeGroup
  exact le_of_tendsto'
    (((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hE.2.2.2 i y).sub
      (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hS T).2.2.2 i y)).norm)
    fun t => hT t i y

variable {γ η : Form M} {A B : ℝ → Form M} {S : ℝ → ℝ → Form M} {a' b' : ℝ → ℝ}
  {x : ℝ → Border (PairPath M) (PairPath M)} {ρ : ℤ}
  (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
  (hT' : HasSwitchTheory P' π')
  (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
    (fun _ => H.operatorAt) (-1))
  (hπ' : IsAdmissible P' π')

include hH hT' hspl' hπ' in
/-- **The sign at points near spliced paths.**  Borders which frame along the points and along
all families near the pieces with the end of the spliced paths have along the points, for the
framings of their late ends, their sign along the spliced paths. -/
theorem eventually_isPathSign_moduli_end {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hη : IsConnection η) (hB : IsEndPath e η (gaugeTransform e' g (d'.rep c)) B)
    (hS : ∀ T, IsEndPath e (d.rep a) (gaugeTransform e' g (d'.rep c)) (S T))
    (hSn : IsNearPieces e atTop a' b' A B S)
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i y, ‖(E T).1 (t, y) i - S T t i y‖ ≤ ε)
    (hEn : IsNearPieces e atTop a' b' A B fun T => pathForm (E T).1)
    (hEx : ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T))
    (hframe : ∀ q : ℝ → ℝ → Form M,
      (∀ᶠ T in atTop, IsEndPath e (d.rep a) (gaugeTransform e' g (d'.rep c)) (q T)) →
      IsNearPieces e atTop a' b' A B q →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (q T t)) (x T))
    (hkey : ∀ᶠ T in atTop, IsPathSign e (fun t => H.operatorAt t (S T t)) (x T) (d.framing a)
      (pointFraming d' (gaugeTransform e' g (d'.rep c))) ρ) :
    ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) ∧
      IsPathSign e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) (d.framing a)
        (pointFraming d' (moduliEnd (E T).1)) ρ := by
  have hγ := gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' c)
  have hγi := isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg
  obtain ⟨ε₀, hε₀, hzero⟩ := exists_radius_isPathFraming_rep d'
    (fun q hq _ => hπ'.2.1 q hq) c hg
  refine eventually_isPathSign_homotopy_moved_end hH hT' hspl' d'
    (by rw [← pointFraming_rep d a]
        exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a))
    hγ hγi hε₀ (fun p hp q hq C hC hn => hzero p hp q hq C hC hn) hη hB
    (.of_forall fun T => exists_moduliEnd_isEndPath (E T) hg)
    (fun ε hε => eventually_norm_moduliEnd_sub_le hS hnear hε) hEn hS hSn hEx hframe hkey

include hH hT' hspl' hπ' in
/-- **The sign at the points of a half-line before a solution.** -/
theorem eventually_isPathSign_gluedPoints_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h k₁ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hk : (p.1.2.2, k₁) ∈ H.indexZeroSolutions d d' p.1.1 c) {δ T₁ : ℝ} {ρ' : ℝ → ℝ}
    {v : ℝ → PairPath M} {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ' v E u)
    (hEx : ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T))
    (hframe : ∀ q : ℝ → ℝ → Form M,
      (∀ᶠ T in atTop, IsEndPath e (d.rep a)
        (gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c))) (q T)) →
      IsNearPieces e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) q →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (q T t)) (x T))
    (hkey : ∀ᶠ T in atTop, IsPathSign e (fun t => H.operatorAt t
        (preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + 1 * T))) (x T) (d.framing a)
      ((gaugeBorderEquiv e hA.1).push
        ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹))) ρ) :
    ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) ∧
      IsPathSign e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) (d.framing a)
        (pointFraming d' (moduliEnd (E T).1)) ρ := by
  have hα := isConnection_rep d a
  have hη := gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1)
  have hc := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' c)
  have hg := mul_mem_gaugeGroup hk.1 hA.1
  have hγe := gaugeTransform_mul e' hk.1 hA.1 (d'.rep c)
  have hB : IsEndPath e (gaugeTransform e h (d.rep p.1.1))
      (gaugeTransform e' (fun y => k₁ y * h y) (d'.rep c))
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) := hγe ▸
    isEndPath_of_homotopy_isFlowLine (homotopy_isFlowLine_gaugeTransform H hA.1
      (isConnection_rep d p.1.1) hc.1 hk.2.1)
  have hA' := isEndPath_of_isFlowLine hA.2.1
  have hγc := (gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' c)).1
  rw [push_gaugeBorderEquiv (e := e) hA.1, ← pointFraming_rep_gauge d' c hk.1,
    ← pointFraming_gaugeTransform d' hc
      (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk.1) hA.1, ← hγe] at hkey
  refine eventually_isPathSign_moduli_end hH hT' hspl' hπ' hg hη.1 hB
    (fun T => (isEndPath_preglue hα hγc hη.1 hA'.1 hA'.2.1 hB.1 hB.2.1 hA'.2.2.1 hB.2.2.2 T
      ).comp_add_time hα hγc (1 * T))
    (isNearPieces_preglue hA' hB hα hη.1 hγc 1)
    (by simpa only [one_mul] using hE.near) (hE.isNearPieces_before p hA).2 hEx
    (fun q hq => hframe q (hγe ▸ hq)) hkey

include hH hT' hspl' hπ' in
/-- **The sign at the points of a half-line after a solution.** -/
theorem eventually_isPathSign_gluedPoints_after (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) {δ T₁ : ℝ} {ρ' : ℝ → ℝ}
    {v : ℝ → PairPath M} {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ' v E u)
    (hEx : ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T))
    (hframe : ∀ q : ℝ → ℝ → Form M,
      (∀ᶠ T in atTop, IsEndPath e (d.rep a)
        (gaugeTransform e' k₀ (gaugeTransform e' h (d'.rep c))) (q T)) →
      IsNearPieces e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) q →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (q T t)) (x T))
    (hkey : ∀ᶠ T in atTop, IsPathSign e (fun t => H.operatorAt t
        (preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t + -1 * T))) (x T) (d.framing a)
      ((gaugeBorderEquiv e hk.1).push ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹)))
      ρ) :
    ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) ∧
      IsPathSign e (fun t => H.operatorAt t (pathForm (E T).1 t)) (x T) (d.framing a)
        (pointFraming d' (moduliEnd (E T).1)) ρ := by
  have hα := isConnection_rep d a
  have hη := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' p.1.1)
  have hc := gaugeTransform_mem_criticalSet P' π' hA.1 (rep_mem_criticalSet d' c)
  have hg := mul_mem_gaugeGroup hA.1 hk.1
  have hγe := gaugeTransform_mul e' hA.1 hk.1 (d'.rep c)
  have hA₂ := isFlowLine_gaugeTransform hk.1 (isConnection_rep d' p.1.1) hc.1 hA.2.1
  have hγc := (gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' c)).1
  have hB : IsEndPath e (gaugeTransform e' k₀ (d'.rep p.1.1))
      (gaugeTransform e' (fun y => h y * k₀ y) (d'.rep c))
      (fun s => gaugeTransform e' k₀ (A s)) := hγe ▸
    ⟨hA₂.1, hA₂.2.1, isExpSmall_frame e hA₂.2.1 hη.1 hA₂.2.2.2.1,
      isExpSmall_frame e hA₂.2.1 (hγe ▸ hγc) hA₂.2.2.2.2⟩
  have hP := isEndPath_of_homotopy_isFlowLine hk.2.1
  rw [push_gaugeBorderEquiv (e := e) hk.1, ← pointFraming_rep_gauge d' c hA.1,
    ← pointFraming_gaugeTransform d' hc
      (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1) hk.1, ← hγe] at hkey
  refine eventually_isPathSign_moduli_end hH hT' hspl' hπ' hg hη.1 hB
    (fun T => (isEndPath_preglue hα hγc hη.1 hP.1 hP.2.1 hB.1 hB.2.1 hP.2.2.1 hB.2.2.2 T
      ).comp_add_time hα hγc (-1 * T))
    (isNearPieces_preglue hP hB hα hη.1 hγc (-1))
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hE.near)
    (hE.isNearPieces_after p hA hk).2 hEx (fun q hq => hframe q (hγe ▸ hq)) hkey

end FarTopology.InstantonClosed

end
