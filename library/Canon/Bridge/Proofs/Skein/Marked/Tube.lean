/-
Coordinates about an arc: along it, across it in the surface, and upwards.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Bridge.Proofs.Skein.Marked.Strip

/-!
# Tubes about arcs

A motion of the surface with coefficients `c` and the changes of height give coordinates
`(t, x, y)` about an arc `γ`, immersive and injective near the arc where the velocity, the motion
and the upward vector form a frame.

## Main definitions and results

* `Skein.MarkedBridge.tubeMap`, `Skein.MarkedBridge.tubeDiff`: the coordinates and their
  differential.
* `Skein.MarkedBridge.exists_tubeWidth`: they are immersive and injective near the arc.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}
  {c : ℝ → V} {γ : ℝ → F × ℝ}

/-- The parameters of a tube. -/
def tubeDom : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ univ

/-- The coordinates about the arc `γ` given by the motion with coefficients `c` and by the
height. -/
def tubeMap (P : V × F → F) (c : ℝ → V) (γ : ℝ → F × ℝ) (z : ℝ × ℝ × ℝ) : F × ℝ :=
  (P (z.2.1 • c z.1, (γ z.1).1), (γ z.1).2 + z.2.2)

/-- The differential of the coordinates. -/
def tubeDiff (P : V × F → F) (c : ℝ → V) (γ : ℝ → F × ℝ) (z : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ →L[ℝ] Vec3 :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tubeMap P c γ) tubeDom z

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem tubeMap_zero (hP : IsMotion P) (t : ℝ) : tubeMap P c γ (t, 0, 0) = γ t :=
  Prod.ext (by simp [tubeMap, hP.zero]) (by simp [tubeMap])

theorem uniqueDiffOn_tubeDom : UniqueDiffOn ℝ tubeDom :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem contMDiffOn_tubeMap (hP : IsMotion P) (hc : ContDiff ℝ ∞ c)
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (tubeMap P c γ) tubeDom := by
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => γ z.1) tubeDom :=
    hγ.comp contDiff_fst.contMDiff.contMDiffOn fun _ hz => hz.1
  exact (hP.contMDiff.comp_contMDiffOn
    ((contDiff_snd.fst.smul (hc.comp contDiff_fst)).contMDiff.contMDiffOn.prodMk
      (contMDiff_fst.comp_contMDiffOn hγ'))).prodMk
    ((contMDiff_snd.comp_contMDiffOn hγ').add contDiff_snd.snd.contMDiff.contMDiffOn)

variable (hP : IsMotion P) (hc : ContDiff ℝ ∞ c)
  (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1))
include hP hc hγ

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the coordinates on the velocity of a curve of parameters. -/
theorem tubeDiff_curve {f : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ} {w : ℝ × ℝ × ℝ}
    (hf : HasDerivWithinAt f w s x) (hm : MapsTo f s tubeDom) (hx : f x ∈ tubeDom)
    (hs : UniqueDiffWithinAt ℝ s x) :
    tubeDiff P c γ (f x) w =
      (mfderivWithin 𝓘(ℝ) thickeningModel (tubeMap P c γ ∘ f) s x (1 : ℝ) : Vec3) := by
  have hd := ((contMDiffOn_tubeMap hP hc hγ) _ hx).mdifferentiableWithinAt (n := ∞) (by simp)
  rw [(hd.hasMFDerivWithinAt.comp x hf.hasFDerivWithinAt.hasMFDerivWithinAt hm).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)]
  show _ = tubeDiff P c γ (f x) ((1 : ℝ) • w)
  rw [one_smul]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The last coordinate moves points upwards. -/
theorem tubeDiff_up {z : ℝ × ℝ × ℝ} (hz : z ∈ tubeDom) :
    tubeDiff P c γ z (0, 0, 1) = ((0, 1) : Vec3) := by
  have hf : HasDerivAt (fun s : ℝ => ((z.1, z.2.1, s) : ℝ × ℝ × ℝ)) (0, 0, 1) z.2.2 :=
    (hasDerivAt_const _ z.1).prodMk ((hasDerivAt_const _ z.2.1).prodMk (hasDerivAt_id _))
  have e := tubeDiff_curve hP hc hγ hf.hasDerivWithinAt (s := univ)
    (fun s _ => ⟨hz.1, trivial⟩) hz uniqueDiffWithinAt_univ
  refine e.trans ?_
  have h := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (P (z.2.1 • c z.1, (γ z.1).1))
    z.2.2).prodMk ((hasFDerivAt_id z.2.2).const_add (γ z.1).2).hasMFDerivAt
  rw [mfderivWithin_univ, show tubeMap P c γ ∘ (fun s : ℝ => (z.1, z.2.1, s)) = fun s : ℝ =>
    (P (z.2.1 • c z.1, (γ z.1).1), (γ z.1).2 + id s) from rfl, h.mfderiv]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the coordinates along the arc. -/
theorem tubeDiff_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    tubeDiff P c γ (t, 0, 0) v = v.1 • arcVelocity γ t +
      v.2.1 • ((pushVec P (γ t).1 (c t), (0 : ℝ)) : Vec3) + v.2.2 • ((0, 1) : Vec3) := by
  set D := tubeDiff P c γ (t, 0, 0)
  have h1 : D (1, 0, 0) = arcVelocity γ t := by
    have e := tubeDiff_curve hP hc hγ (f := fun u => (u, 0, 0)) (x := t) (s := Icc 0 1)
      ((hasDerivAt_id t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        (hasDerivAt_const t (0 : ℝ)))).hasDerivWithinAt
      (fun u hu => ⟨hu, trivial⟩) ⟨ht, trivial⟩ (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [show tubeMap P c γ ∘ (fun u : ℝ => (u, (0 : ℝ), (0 : ℝ))) = γ from
      funext fun u => tubeMap_zero hP u] at e
    exact e
  have h2 : D (0, 1, 0) = ((pushVec P (γ t).1 (c t), (0 : ℝ)) : Vec3) := by
    have e := tubeDiff_curve hP hc hγ (f := fun s => (t, s, 0)) (x := 0) (s := univ)
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const 0 (0 : ℝ)))).hasDerivWithinAt
      (fun u _ => ⟨ht, trivial⟩) ⟨ht, trivial⟩ uniqueDiffWithinAt_univ
    rw [show tubeMap P c γ ∘ (fun s : ℝ => (t, s, (0 : ℝ))) =
      fun s => stripMap P (fun u => (c u, (0 : ℝ))) γ (t, s) from
        funext fun s => by simp [tubeMap, stripMap], mfderivWithin_univ] at e
    obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_stripMap_level hP (fun u => (c u, (0 : ℝ))) γ t
    rw [hL.mfderiv] at e
    exact e.trans hL1
  have h3 : D (0, 0, 1) = ((0, 1) : Vec3) := tubeDiff_up hP hc hγ ⟨ht, trivial⟩
  conv_lhs => rw [show v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) by
    simp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Where the coordinates are immersive only the upward coordinate dies in the surface. -/
theorem eq_zero_of_tubeDiff_fst {z : ℝ × ℝ × ℝ} (hz : z ∈ tubeDom)
    (hi : Injective (tubeDiff P c γ z)) {w : ℝ × ℝ × ℝ} (h : (tubeDiff P c γ z w).1 = 0) :
    w.1 = 0 ∧ w.2.1 = 0 := by
  set r := (tubeDiff P c γ z w).2
  have e : tubeDiff P c γ z (w - r • (0, 0, 1)) = 0 := by
    rw [map_sub, map_smul, tubeDiff_up hP hc hγ hz]
    exact Prod.ext (by simp [h]) (by simp [r])
  have e' := hi (e.trans (map_zero _).symm)
  simpa using And.intro (congrArg Prod.fst e') (congrArg (fun q => q.2.1) e')

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- **Width of a tube**: near an arc whose velocity, motion and upward vector form frames the
coordinates are immersive and injective. -/
theorem exists_tubeWidth [T2Space F] (hinj : InjOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1,
      vol o (γ t).1 (arcVelocity γ t) (pushVec P (γ t).1 (c t), 0) (0, 1) ≠ 0) :
    ∃ η > 0, (∀ z ∈ tubeDom, |z.2.1| ≤ η → |z.2.2| ≤ η → Injective (tubeDiff P c γ z)) ∧
      InjOn (tubeMap P c γ) {z | z ∈ tubeDom ∧ |z.2.1| ≤ η ∧ |z.2.2| ≤ η} := by
  set Φ : ℝ × (ℝ × ℝ × ℝ) → F × ℝ := fun x => tubeMap P c γ x.2
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) thickeningModel ∞ Φ (univ ×ˢ tubeDom) :=
    (contMDiffOn_tubeMap hP hc hγ).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2
  have himm : ∀ x : ℝ × (ℝ × ℝ × ℝ), x.2.1 ∈ Icc (0 : ℝ) 1 → x.2.2 = 0 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (fun q => Φ (x.1, q)) tubeDom
        x.2) := by
    rintro ⟨u, t, y⟩ ht (rfl : y = 0)
    show Injective (tubeDiff P c γ (t, 0, 0))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [tubeDiff_zero hP hc hγ ht] at hv
    have h := Fintype.linearIndependent_iff.1
      (linearIndependent_of_vol_ne_zero o (hne t ht)) ![v.1, v.2.1, v.2.2] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact hv)
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  set K₀ : Set (ℝ × (ℝ × ℝ × ℝ)) := {0} ×ˢ (Icc (0 : ℝ) 1 ×ˢ {0})
  obtain ⟨δ, hδ, hδimm⟩ := KRel.exists_pos_forall_injective_mfderivWithin_slice_prod
    uniqueDiffOn_tubeDom hΦ (K₀ := K₀)
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton))
    (fun x hx => ⟨trivial, hx.2.1, trivial⟩) fun x hx => himm x hx.2.1 hx.2.2
  obtain ⟨ε, hε, hεinj⟩ := KRel.exists_pos_forall_eq_slice_prod (m := 1) (Φ := fun _ => Φ)
    uniqueDiffOn_tubeDom ((convex_Icc 0 1).prod convex_univ) (fun _ => hΦ)
    (K := {0} ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)))
    (isCompact_singleton.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    (fun x hx => ⟨trivial, hx.2.1, trivial⟩)
    (h := fun x => |x.2.2.1| + |x.2.2.2|)
    (continuous_snd.snd.fst.abs.add continuous_snd.snd.snd.abs)
    (by
      rintro i j ⟨u, t, a, b⟩ ⟨-, ht, -⟩ ⟨u', t', a', b'⟩ ⟨-, ht', -⟩ h h' (rfl : u = u') e
      have z : ∀ p q : ℝ, |p| + |q| ≤ 0 → p = 0 ∧ q = 0 := fun p q hpq =>
        ⟨abs_nonpos_iff.1 (by linarith [abs_nonneg q]),
          abs_nonpos_iff.1 (by linarith [abs_nonneg p])⟩
      obtain ⟨rfl, rfl⟩ := z a b h
      obtain ⟨rfl, rfl⟩ := z a' b' h'
      simp only [Φ, tubeMap_zero hP] at e
      obtain rfl : t = t' := hinj ht ht' e
      exact ⟨Subsingleton.elim _ _, rfl⟩)
    (by
      rintro _ ⟨u, t, a, b⟩ ⟨-, ht, -⟩ h
      refine himm _ ht ?_
      exact Prod.ext (abs_nonpos_iff.1 (by linarith [abs_nonneg b, h]))
        (abs_nonpos_iff.1 (by linarith [abs_nonneg a, h])))
  set η := min (min (δ / 2) (ε / 2)) 1
  have hη : 0 < η := lt_min (lt_min (half_pos hδ) (half_pos hε)) one_pos
  refine ⟨η, hη, fun z hz h1 h2 => ?_, ?_⟩
  · refine hδimm (0, z) ⟨Metric.mem_thickening_iff.2
      ⟨(0, z.1, 0), ⟨rfl, hz.1, rfl⟩, ?_⟩, trivial, hz⟩
    have hη' : η < δ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    simp only [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hδ (max_lt hδ (max_lt (h1.trans_lt hη') (h2.trans_lt hη')))
  · rintro z ⟨hz, h1, h2⟩ z' ⟨hz', h1', h2'⟩ e
    have hK : ∀ w : ℝ × ℝ × ℝ, w ∈ tubeDom → |w.2.1| ≤ η → |w.2.2| ≤ η →
        ((0 : ℝ), w) ∈ ({0} : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) :=
      fun w hw ha hb => ⟨rfl, hw.1, abs_le.1 (ha.trans (min_le_right _ _)),
        abs_le.1 (hb.trans (min_le_right _ _))⟩
    have hs : η + η ≤ ε := by
      linarith [(min_le_left (min (δ / 2) (ε / 2)) 1).trans (min_le_right (δ / 2) (ε / 2))]
    exact (Prod.ext_iff.1 (hεinj 0 0 _ (hK z hz h1 h2) _ (hK z' hz' h1' h2')
      ((add_le_add h1 h2).trans hs) ((add_le_add h1' h2').trans hs) rfl e).2).2

end Skein.MarkedBridge
