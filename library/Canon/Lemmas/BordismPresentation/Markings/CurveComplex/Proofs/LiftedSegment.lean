/-
A segment of a curve between two crossings with one lift, free of the other curves.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.Returns
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A shortest segment on one lift

Let finitely many curves be transverse to a curve `b`, one of them not in minimal position with
it, and lift `b` to a simply connected covering.  Among the pairs of crossings, less than a
period apart, which lie on one lift of one curve of the family, take one whose segment of the
lift of `b` is shortest.  That segment misses its curve and every curve of the family disjoint
from it: a lift met inside would separate the ends, which the lift through both of them joins
without meeting it.

## Main results

* `Canon.SimpleClosedCurve.exists_free_segment`: the segment.
-/

noncomputable section

open Set Function Filter Surface Topology
open scoped Manifold ContDiff Topology

namespace Canon

namespace SimpleClosedCurve

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The lift of a transverse curve is on opposite sides of a lifted curve before and after a
crossing, if it meets that lifted curve just once. -/
private theorem side_ne_of_crossing {a b : SimpleClosedCurve (𝓡 2) F} {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hea : he.parallel 0 = a) (htb : a.IsTransverse b)
    (W : TwoSidedFamily Unit F E)
    (hheight : ∀ q : ℝ × ℝ, |q.2| < 1 → TwoSidedLift.height (W.collar ()) (e q) = q.2)
    {β : C(ℝ, E)} (hβ : ∀ t, W.proj (β t) = b t) {D : W.Wall} {u s v : ℝ} (hus : u < s)
    (hsv : s < v) (hD : β s ∈ D.1.2) (hs : b s ∈ a.range)
    (honly : ∀ t ∈ Icc u v, β t ∈ D.1.2 → t = s) :
    W.configuration.side D (β u) ≠ W.configuration.side D (β v) := by
  obtain ⟨hsr, hy0⟩ := he.mem_range_parallel_iff.1 (hea.symm ▸ hs)
  set y := fun t => bandHeight e (b t) with hy
  have hd : deriv y s ≠ 0 := (he.isTransverse_parallel_iff b 0).1 (hea.symm ▸ htb) s hsr hy0
  have hsgn : ∀ᶠ t in 𝓝 s, SignType.sign (D.sideFun (β t)) = SignType.sign (y t) := by
    have h1 := β.continuous.continuousAt.eventually (D.eventually_sign_sideFun hD)
    have h2 : ∀ᶠ t in 𝓝 s, b t ∈ Set.range e := b.contMDiff_toFun.continuous.continuousAt.eventually
      (he.isOpen_range.mem_nhds hsr)
    have h3 : ∀ᶠ t in 𝓝 s, |y t| < 1 :=
      ((he.contDiffAt_height_comp b hsr).continuousAt.abs).eventually
        (gt_mem_nhds (by simp [hy0]))
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    obtain ⟨q, hq⟩ := ht2
    have hyq : y t = q.2 := by rw [hy]; dsimp only; rw [← hq, he.bandHeight_apply]
    rw [ht1, hβ, ← hq, hyq, show D.1.1 = () from Subsingleton.elim _ _,
      hheight q (hyq ▸ ht3)]
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ᶠ t in 𝓝 s,
      (t < s → W.configuration.side D (β t) = σ) ∧
        (s < t → W.configuration.side D (β t) = !σ) := by
    have key : ∀ t, W.configuration.side D (β t) = decide (SignType.sign (D.sideFun (β t)) = 1) :=
      fun t => decide_eq_decide.2 sign_eq_one_iff.symm
    rcases hd.lt_or_gt with hneg | hpos
    · refine ⟨true, (hsgn.and (eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hy0)).mono
        fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> rw [key, ht.1, ht.2]
      · rw [sign_pos (sub_pos.2 h)]; rfl
      · rw [sign_neg (sub_neg.2 h)]; rfl
    · refine ⟨false, (hsgn.and (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hy0)).mono
        fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> rw [key, ht.1, ht.2]
      · rw [sign_neg (sub_neg.2 h)]; rfl
      · rw [sign_pos (sub_pos.2 h)]; rfl
  exact TwoSidedFamily.side_ne_of_flip β.continuous hus hsv honly
    ((hσ.filter_mono nhdsWithin_le_nhds).mp
      (eventually_mem_nhdsWithin.mono fun t ht h => h.1 ht))
    ((hσ.filter_mono nhdsWithin_le_nhds).mp
      (eventually_mem_nhdsWithin.mono fun t ht h => h.2 ht))

/-- If finitely many curves are transverse to `b` and one is not in minimal position with it,
then a lift of one of them passes the ends of a segment of a lift of `b`, shorter than a period,
such that the segment misses this curve and every curve of the family disjoint from it. -/
theorem exists_free_segment (o : ManifoldOrientation (𝓡 2) F) {κ : Type*} [Finite κ]
    {c : κ → SimpleClosedCurve (𝓡 2) F} {b : SimpleClosedCurve (𝓡 2) F}
    (hc : ∀ k, (c k).IsTransverse b) (hp : IsCoveringMap p) (hps : Surjective p) {i : κ}
    (hi : ¬ ((c i).IsMinimalWith b ∧ b.IsMinimalWith (c i))) :
    ∃ (j : κ) (β A : C(ℝ, E)) (φ₀ φ₁ u v : ℝ), (∀ t, p (β t) = b t) ∧
      (∀ t, p (A t) = c j t) ∧ φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ A u = β φ₀ ∧ A v = β φ₁ ∧
      (∀ t ∈ Ioo φ₀ φ₁, b t ∉ (c j).range) ∧
      ∀ k, Disjoint (c j).range (c k).range → ∀ t ∈ Ioo φ₀ φ₁, b t ∉ (c k).range := by
  obtain ⟨β₁, A₁, ψ₀, ψ₁, u₁, v₁, hβ₁, hA₁, hψ, hψ', -, hu₁, hv₁⟩ :=
    (isMinimalWith_or_exists_return o (hc i) hp hps).resolve_left hi
  obtain ⟨e₀, he₀⟩ := hps (b 0)
  obtain ⟨β, ⟨-, hβp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨b.toFun, b.contMDiff_toFun.continuous⟩ (0 : ℝ) e₀ he₀
  have hβ : ∀ t, p (β t) = b t := congrFun hβp
  set P : Set (κ × ℝ × ℝ) := {q | q.2.1 ∈ Icc (0 : ℝ) 1 ∩ b.toFun ⁻¹' (c q.1).range ∧
    q.2.2 ∈ Icc (0 : ℝ) 2 ∩ b.toFun ⁻¹' (c q.1).range ∧ q.2.1 < q.2.2 ∧ q.2.2 < q.2.1 + 1 ∧
    β q.2.2 ∈ connectedComponentIn (p ⁻¹' (c q.1).range) (β q.2.1)} with hP
  -- a pair on any lift has a translate in this set
  have hshift : ∀ (γ : C(ℝ, E)), (∀ t, p (γ t) = b t) → ∀ (k : κ) (t t' : ℝ), t < t' →
      t' < t + 1 → b t ∈ (c k).range →
      γ t' ∈ connectedComponentIn (p ⁻¹' (c k).range) (γ t) →
      ∃ q ∈ P, q.2.2 - q.2.1 = t' - t := by
    intro γ hγ k t t' htt htt' ht hmem
    set m : ℤ := -⌊t⌋ with hm
    have hper : ∀ s, b.toFun (s + m) = b.toFun s := fun s => by
      simpa using b.periodic.int_mul m s
    obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
      (show p (β (t + m)) = p (γ t) by rw [hγ, hβ]; exact hper t)
    have hgγ : ∀ s, g • γ s = β (s + m) := congrFun (hp.eq_of_comp_eq
      (g.1.continuous.comp γ.continuous) (β.continuous.comp (continuous_add_const _))
      (funext fun s => show p (g • γ s) = p (β (s + m)) from
        ((g.2 _).trans (hγ s)).trans ((hper s).symm.trans (hβ _).symm)) t hg)
    have hsub : (fun x => g • x) '' connectedComponentIn (p ⁻¹' (c k).range) (γ t) ⊆
        p ⁻¹' (c k).range := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : p x ∈ (c k).range := connectedComponentIn_subset (p ⁻¹' (c k).range) _ hx
      show p (g • x) ∈ (c k).range
      rwa [show p (g • x) = p x from g.2 x]
    have hself : γ t ∈ connectedComponentIn (p ⁻¹' (c k).range) (γ t) :=
      mem_connectedComponentIn (show p (γ t) ∈ (c k).range by rwa [hγ])
    have hmem' : g • γ t' ∈ connectedComponentIn (p ⁻¹' (c k).range) (g • γ t) :=
      (isPreconnected_connectedComponentIn.image _ g.1.continuous.continuousOn
        ).subset_connectedComponentIn ⟨_, hself, rfl⟩ hsub ⟨_, hmem, rfl⟩
    rw [hgγ, hgγ] at hmem'
    have ht' : b t' ∈ (c k).range :=
      hγ t' ▸ connectedComponentIn_subset (p ⁻¹' (c k).range) _ hmem
    have h0 : (0 : ℝ) ≤ t + m ∧ t + m < 1 := by
      simp only [hm, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    refine ⟨(k, t + m, t' + m), ⟨⟨⟨h0.1, h0.2.le⟩, ?_⟩, ⟨⟨by linarith, by linarith⟩, ?_⟩,
      by linarith, by linarith, hmem'⟩, by ring⟩
    · show b.toFun (t + m) ∈ (c k).range
      rw [hper]; exact ht
    · show b.toFun (t' + m) ∈ (c k).range
      rw [hper]; exact ht'
  have hPne : P.Nonempty := by
    have hmem : β₁ ψ₁ ∈ connectedComponentIn (p ⁻¹' (c i).range) (β₁ ψ₀) := by
      rw [← hu₁, (c i).component_eq_range hp A₁.continuous hA₁, ← hv₁]
      exact ⟨v₁, rfl⟩
    obtain ⟨q, hq, -⟩ := hshift β₁ hβ₁ i ψ₀ ψ₁ hψ hψ'
      (by rw [← hβ₁, ← hu₁, hA₁]; exact ⟨u₁, rfl⟩) hmem
    exact ⟨q, hq⟩
  have hPfin : P.Finite :=
    (finite_iUnion fun k : κ => (finite_singleton k).prod
      ((finite_crossings o (hc k) 0 1).prod (finite_crossings o (hc k) 0 2))).subset
      fun q hq => mem_iUnion.2 ⟨q.1, rfl, hq.1, hq.2.1⟩
  obtain ⟨⟨j, t, t'⟩, hmemP, hmin⟩ := P.exists_min_image (fun q => q.2.2 - q.2.1) hPfin hPne
  obtain ⟨⟨-, htc⟩, -, htt, htt', hcomp⟩ := hmemP
  dsimp only at htc htt htt' hcomp hmin
  obtain ⟨u, hu⟩ := htc
  obtain ⟨A, ⟨hAu, hAp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨(c j).toFun, (c j).contMDiff_toFun.continuous⟩ u (β t) (by rw [hβ]; exact hu.symm)
  have hA : ∀ x, p (A x) = c j x := congrFun hAp
  have hrange : connectedComponentIn (p ⁻¹' (c j).range) (β t) = Set.range A := by
    rw [← hAu, (c j).component_eq_range hp A.continuous hA]
  obtain ⟨v, hv⟩ := hrange ▸ hcomp
  -- a pair inside would be shorter
  have hshorter : ∀ (k : κ) (r r' : ℝ), t ≤ r → r' ≤ t' → r < r' → r' - r < t' - t →
      b r ∈ (c k).range → β r' ∉ connectedComponentIn (p ⁻¹' (c k).range) (β r) := by
    intro k r r' h1 h2 h3 h4 h5 h6
    obtain ⟨q, hq, hlen⟩ := hshift β hβ k r r' h3 (by linarith) h5 h6
    linarith [hmin q hq]
  -- neither this curve nor a disjoint one is met inside
  have hfree : ∀ k, (k = j ∨ Disjoint (c j).range (c k).range) →
      ∀ s ∈ Ioo t t', b s ∉ (c k).range := by
    intro k hk s hs hsk
    obtain ⟨e, he, hcore⟩ := exists_annularBand o (c k)
    have hea : he.parallel 0 = c k := SimpleClosedCurve.ext_toFun (funext hcore)
    obtain ⟨W, hWp, hWset, hheight⟩ := exists_twoSidedFamily hp he
    subst hWp
    obtain ⟨D, -, hD⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := β s)
      (by rw [hWset, hea, hβ]; exact hsk)
    have hDc : D.1.2 = connectedComponentIn (W.proj ⁻¹' (c k).range) (β s) := by
      rw [D.eq_connectedComponentIn hD, hWset, hea]
    -- the wall is met only once on the segment
    have honly : ∀ r ∈ Icc t t', β r ∈ D.1.2 → r = s := by
      intro r hr hrD
      rw [hDc] at hrD
      have hrk : b r ∈ (c k).range :=
        hβ r ▸ connectedComponentIn_subset (W.proj ⁻¹' (c k).range) _ hrD
      rcases lt_trichotomy r s with h | h | h
      · refine absurd ?_ (hshorter k r s hr.1 hs.2.le h (by linarith [hr.1, hs.2]) hrk)
        rw [← connectedComponentIn_eq hrD]
        exact mem_connectedComponentIn (show W.proj (β s) ∈ _ by rwa [hβ])
      · exact h
      · exact absurd hrD (hshorter k s r hs.1.le hr.2 h (by linarith [hr.2, hs.1]) hsk)
    have hne := side_ne_of_crossing he hea (hc k) W hheight hβ hs.1 hs.2 hD hsk honly
    -- the lift through both ends avoids the wall
    have hoff : ∀ x, A x ∉ D.1.2 := fun x hx => by
      rw [hDc] at hx
      rcases hk with rfl | hk
      · refine hshorter k t s le_rfl hs.2.le hs.1 (by linarith [hs.2]) ⟨u, hu⟩ ?_
        rw [show connectedComponentIn (W.proj ⁻¹' (c k).range) (β t) =
          connectedComponentIn (W.proj ⁻¹' (c k).range) (β s) by
            rw [connectedComponentIn_eq hx, ← hAu, (c k).component_eq_range hp A.continuous hA,
              (c k).component_eq_range hp A.continuous hA]]
        exact mem_connectedComponentIn (show W.proj (β s) ∈ _ by rwa [hβ])
      · exact disjoint_left.1 hk ⟨x, rfl⟩
          (hA x ▸ connectedComponentIn_subset (W.proj ⁻¹' (c k).range) _ hx)
    apply hne
    rw [← hAu, ← hv]
    exact TwoSidedFamily.side_eq_of_isPreconnected A.continuous isPreconnected_univ
      (fun x _ => hoff x) (mem_univ u) (mem_univ v)
  exact ⟨j, β, A, t, t', u, v, hβ, hA, htt, htt', hAu, hv, hfree j (.inl rfl),
    fun k hk => hfree k (.inr hk)⟩

end SimpleClosedCurve

end Canon
