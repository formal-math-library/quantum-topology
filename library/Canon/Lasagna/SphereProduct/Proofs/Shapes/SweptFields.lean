/-
Swept diagrams of an algebra that ignores the framings of links.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.EmbeddedFamilies
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Core

/-!
# Swept diagrams and framings

Curves with straight ends sweep annuli which are products with a segment near both ends and which
have angles relative to their boundary.  So an algebra that ignores the framings of links gives
one map to all diagrams with the points of these annuli, and ignores the framings of swept
diagrams.

## Main results

* `Lasagna.Theory.totalMap_eq_of_straightCurves`: diagrams with the points of straight curves.
* `Lasagna.Theory.ignoresSweptFields_of_ignoresFraming`: the swept diagrams.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A curve embedded over an interval with constant place has monotone radius. -/
private theorem image_radius {f : ℝ → ℝ × ℂ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hi : InjOn f (Icc a b)) (hz : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, (f u).2 = (f v).2) :
    (fun u => (f u).1) '' Icc a b = uIcc (f a).1 (f b).1 := by
  have hg : ContinuousOn (fun u => (f u).1) (Icc a b) := hf.fst.continuousOn
  refine Subset.antisymm ?_ (by rw [← uIcc_of_le hab] at hg ⊢; exact intermediate_value_uIcc hg)
  rintro _ ⟨u, hu, rfl⟩
  rcases hg.strictMonoOn_of_injOn_Icc' hab (fun v hv w hw e =>
    hi hv hw (Prod.ext e (hz v hv w hw))) with h | h
  · exact Icc_subset_uIcc ⟨h.monotoneOn (left_mem_Icc.2 hab) hu hu.1,
      h.monotoneOn hu (right_mem_Icc.2 hab) hu.2⟩
  · exact Icc_subset_uIcc' ⟨h.antitoneOn hu (right_mem_Icc.2 hab) hu.2,
      h.antitoneOn (left_mem_Icc.2 hab) hu hu.1⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {R : Type} [CommRing R] {N : ℕ}

/-- **Diagrams with the points of curves with straight ends have one map**, if the algebra ignores
the framings of links. -/
theorem Theory.totalMap_eq_of_straightCurves {A : Theory.{0} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) {T : Knot.Tube L} {K K' : SphereLink} {κ : Type}
    [Finite κ] {comp : κ → Fin m} {curve : κ → ℝ → ℝ × ℂ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hsm : ∀ α, ContDiff ℝ ∞ (curve α))
    (hcurve : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 ∈ Icc r 1)
    (hinj : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
      curve α u = curve β v → α = β ∧ u = v)
    (hend : Shape.HasStraightEnds r curve) (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = r • x)
    (hb' : ∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x)
    (hD : D.surface.carrier = Shape.carrier T (Shape.ofCurves comp curve))
    (hD' : D'.surface.carrier = Shape.carrier T (Shape.ofCurves comp curve)) :
    A.totalMap D' = A.totalMap D := by
  obtain ⟨η, hη, δ, hδ, hEnd⟩ := hend
  let P : κ → ℝ × ℝ → E4 :=
    fun α q => shellMap T (comp α) ((curve α q.2).1, q.1, (curve α q.2).2)
  have hmem : ∀ x, x ∈ D.surface.carrier ↔ ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ θ, x = P α (θ, u) := by
    intro x
    rw [hD]
    constructor
    · rintro ⟨_, _, _, ⟨α, u, hu, c, -, e⟩, θ, rfl⟩
      cases e
      exact ⟨α, u, hu, θ, rfl⟩
    · rintro ⟨α, u, hu, θ, rfl⟩
      exact ⟨comp α, curve α u, _, ⟨α, u, hu, 1, one_pos, rfl⟩, θ, rfl⟩
  have hpos : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (curve α u).1 := fun α u hu =>
    hr.1.trans_le (hcurve α u hu).1
  have hηle : η ∈ Icc η (1 - η) := ⟨le_rfl, by linarith [hη.2]⟩
  have hη'le : 1 - η ∈ Icc η (1 - η) := ⟨by linarith [hη.2], le_rfl⟩
  -- near either sphere a point moves along its segment
  have hseg : ∀ α, ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc (0 : ℝ) 1 →
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, (curve α u).2 = (curve α v).2) → ∀ u ∈ Icc a b,
      (curve α u).1 ∈ uIcc (curve α a).1 (curve α b).1 ∧
        ∀ t ∈ uIcc (curve α a).1 (curve α b).1, ∃ v ∈ Icc (0 : ℝ) 1,
          curve α v = (t, (curve α u).2) := by
    intro α a b hab hsub hz u hu
    have him := image_radius hab (hsm α).continuous
      (fun v hv w hw e => (hinj α α v (hsub hv) w (hsub hw) rfl e).2) hz
    refine ⟨him.subset ⟨u, hu, rfl⟩, fun t ht => ?_⟩
    obtain ⟨v, hv, rfl⟩ := him.superset ht
    exact ⟨v, hsub hv, Prod.ext rfl (hz v hv u hu)⟩
  have hmove : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1,
      ((curve α u).1 ≤ r + δ → ∀ t ∈ Icc r (r + δ), ∃ v ∈ Icc (0 : ℝ) 1,
        curve α v = (t, (curve α u).2)) ∧
      (1 - δ ≤ (curve α u).1 → ∀ t ∈ Icc (1 - δ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
        curve α v = (t, (curve α u).2)) := by
    intro α u hu
    obtain ⟨h0, h1, hmid, hz0, hz1⟩ := hEnd α
    have e0 := hmid η hηle
    have e1 := hmid (1 - η) hη'le
    by_cases hu0 : u ≤ η
    · obtain ⟨hm, hiv⟩ := hseg α 0 η hη.1.le (Icc_subset_Icc le_rfl (by linarith [hη.2]))
        (fun v hv w hw => (hz0 v hv).trans (hz0 w hw).symm) u ⟨hu.1, hu0⟩
      refine ⟨fun hle t ht => hiv t ?_, fun hle t ht => hiv t ?_⟩ <;> rcases h0 with h | h <;>
        rw [h] at hm ⊢
      · exact Icc_subset_uIcc ⟨ht.1, ht.2.trans e0.1.le⟩
      · rw [uIcc_of_ge (by linarith [e0.2])] at hm; linarith [hm.1, e0.1]
      · rw [uIcc_of_le (by linarith [e0.1])] at hm; linarith [hm.2, e0.2]
      · exact Icc_subset_uIcc' ⟨e0.2.le.trans ht.1, ht.2⟩
    by_cases hu1 : 1 - η ≤ u
    · obtain ⟨hm, hiv⟩ := hseg α (1 - η) 1 (by linarith [hη.1])
        (Icc_subset_Icc (by linarith [hη.2]) le_rfl)
        (fun v hv w hw => (hz1 v hv).trans (hz1 w hw).symm) u ⟨hu1, hu.2⟩
      refine ⟨fun hle t ht => hiv t ?_, fun hle t ht => hiv t ?_⟩ <;> rcases h1 with h | h <;>
        rw [h] at hm ⊢
      · exact Icc_subset_uIcc' ⟨ht.1, ht.2.trans e1.1.le⟩
      · rw [uIcc_of_le (by linarith [e1.2])] at hm; linarith [hm.1, e1.1]
      · rw [uIcc_of_ge (by linarith [e1.1])] at hm; linarith [hm.2, e1.2]
      · exact Icc_subset_uIcc ⟨e1.2.le.trans ht.1, ht.2⟩
    have e := hmid u ⟨(lt_of_not_ge hu0).le, (lt_of_not_ge hu1).le⟩
    exact ⟨fun h => absurd h (not_le.2 e.1), fun h => absurd h (not_le.2 e.2)⟩
  have hshift : ∀ {W : Set ℝ}, W ⊆ Ioi 0 →
      (∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 ∈ W → ∀ t ∈ W, ∃ v ∈ Icc (0 : ℝ) 1,
        curve α v = (t, (curve α u).2)) →
      ∀ p : sphere (0 : E4) 1, ∀ s ∈ W, ∀ t ∈ W, s • (p : E4) ∈ D.surface.carrier →
        t • (p : E4) ∈ D.surface.carrier := by
    intro W hW hv p s hs t ht hp
    obtain ⟨α, u, hu, θ, e⟩ := (hmem _).1 hp
    have hn := congrArg norm e
    simp only [P] at hn
    simp only [shellMap, norm_smul, BraidShell.norm_chart, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos (hpos α u hu), abs_of_pos (show (0 : ℝ) < s from hW hs)] at hn
    obtain ⟨v, hv', ev⟩ := hv α u hu (hn ▸ hs) t ht
    refine (hmem _).2 ⟨α, v, hv', θ, ?_⟩
    simp only [P, ev, shellMap]
    simp only [P, shellMap, ← hn] at e
    rw [smul_right_injective E4 (show s ≠ 0 from (hW hs).ne') e]
  set δ' := min δ ((1 - r) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith [hr.2])
  have hδle : δ' ≤ δ := min_le_left _ _
  have hδ'r : δ' ≤ (1 - r) / 2 := min_le_right _ _
  have hlow := hshift (W := Icc r (r + δ')) (fun s hs => hr.1.trans_le hs.1) fun α u hu hW t ht =>
    (hmove α u hu).1 (hW.2.trans (by linarith)) t ⟨ht.1, ht.2.trans (by linarith)⟩
  have hhigh := hshift (W := Icc (1 - δ') 1)
    (fun s hs => show (0 : ℝ) < s by linarith [hs.1, hr.1]) fun α u hu hW t ht =>
    (hmove α u hu).2 (le_trans (by linarith) hW.1) t ⟨le_trans (by linarith) ht.1, ht.2⟩
  -- the spheres
  have hcross : ∀ p : sphere (0 : E4) 1,
      (r • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier) ∧
        ((1 : ℝ) • (p : E4) ∈ D.surface.carrier ↔ p ∈ K'.carrier) := by
    have key : ∀ {B : Ball (Manifold.Orientation.euclidean 4)} {M : SphereLink} {s : ℝ},
        0 < s → D.surface.Crosses B M → (∀ q, B.sphereMap q = s • (q : E4)) →
        ∀ p : sphere (0 : E4) 1, s • (p : E4) ∈ D.surface.carrier ↔ p ∈ M.carrier := by
      intro B M s hs h hB p
      constructor
      · intro hp
        obtain ⟨q, hq, e⟩ := h.1.subset ⟨hp, p, hB p⟩
        exact Subtype.ext (smul_right_injective E4 hs.ne' ((hB q).symm.trans e)) ▸ hq
      · exact fun hp => hB p ▸ (h.1.superset (mem_image_of_mem _ hp)).1
    exact fun p => ⟨key hr.1 (D.crosses' ()) (fun q => hb q (sphere_subset_closedBall q.2)) p,
      key one_pos D.crosses_standard' (fun q => (one_smul ℝ _).symm) p⟩
  refine (A.totalMap_eq_of_collars hI D D' hr.1 hr.2 hb hb'
    (hD.trans hD'.symm) ?_ ⟨δ', hδ', fun p t ht => ?_⟩
    ⟨δ', hδ', fun p t ht => ?_⟩).symm
  · refine hasAngles_of_periodic (P := P) (T := 2 * Real.pi) zero_le_one (by positivity)
      (fun α => ?_) (fun α t u _ => ?_) (Set.ext fun x => ?_)
      (fun α β t s u hu v hv e => ?_) fun α => ⟨0, ⟨le_rfl, zero_le_one⟩, fun t => ?_⟩
    · exact ((contDiff_shellMap T (comp α)).continuous.comp
        (((hsm α).continuous.fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk ((hsm α).continuous.snd.comp continuous_snd)))).continuousOn
    · simpa [P] using shellMap_periodic T (comp α) _ t _ 1
    · rw [mem_iUnion, hmem]
      exact ⟨fun ⟨α, u, hu, θ, e⟩ => ⟨α, (θ, u), ⟨mem_univ _, hu⟩, e.symm⟩,
        fun ⟨α, ⟨θ, u⟩, hu, e⟩ => ⟨α, u, hu.2, θ, e.symm⟩⟩
    · obtain ⟨hi, hρ, hz, hk⟩ := eq_of_shellMap_eq T (hpos α u hu) (hpos β v hv) e
      obtain ⟨hαβ, huv⟩ := hinj α β u hu v hv hi (Prod.ext hρ hz)
      exact ⟨hαβ, huv, hk⟩
    · have hmem0 : P α (t, 0) ∈ D.surface.carrier :=
        (hmem _).2 ⟨α, 0, ⟨le_rfl, zero_le_one⟩, t, rfl⟩
      rw [D.boundary_eq']
      rcases (hEnd α).1 with e | e <;> simp only [P, e, shellMap] at hmem0 ⊢
      · exact .inr (mem_iUnion.2 ⟨(), T (comp α) (t, (curve α 0).2),
          ((hcross _).1).1 hmem0, hb _ (sphere_subset_closedBall (Subtype.prop _))⟩)
      · exact .inl ⟨T (comp α) (t, (curve α 0).2), ((hcross _).2).1 hmem0, (one_smul ℝ _).symm⟩
  · have h' : r ∈ Icc r (r + δ') := ⟨le_rfl, by linarith⟩
    exact ⟨fun h => (hcross p).1.1 (hlow p t ht r h' h),
      fun h => hlow p r h' t ht ((hcross p).1.2 h)⟩
  · have h' : (1 : ℝ) ∈ Icc (1 - δ') 1 := ⟨by linarith, le_rfl⟩
    exact ⟨fun h => (hcross p).2.1 (hhigh p t ht 1 h' h),
      fun h => hhigh p 1 h' t ht ((hcross p).2.2 h)⟩

/-- **An algebra that ignores the framings of links ignores those of swept diagrams.** -/
theorem Theory.ignoresSweptFields_of_ignoresFraming {A : Theory.{0} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) (T : Knot.Tube L) : A.IgnoresSweptFields T :=
  fun _ _ _ hr hsm hcurve hinj hend D D' hb hb' hD hD' =>
    A.totalMap_eq_of_straightCurves hI hr hsm (fun α u hu => (hcurve α u hu).1) hinj hend D D' hb
      hb' hD.carrier_eq hD'.carrier_eq

end Lasagna

end
