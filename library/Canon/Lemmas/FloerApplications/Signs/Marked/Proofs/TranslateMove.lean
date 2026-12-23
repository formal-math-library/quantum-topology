/-
Lemmas only: a small translate is joined to the diagram by triangles, from one signed triangle map
on the quadruple of a band model.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerApplications.Signs.Marked.RigidWitness
import Canon.Lemmas.FloerApplications.Signs.Translate.Proofs.Counts
import Canon.Lemmas.FloerApplications.Signs.Translate.PhasedModel
import Canon.Lemmas.FloerApplications.Signs.Triangle.BlockedCount
import Canon.Lemmas.FloerApplications.Signs.Triangle.FreeJumps
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# Small translates and triangles

In the quadruple of a band model the top of the cores and a small translate has free jumps.  For
paths near the complex structure one signed triangle map through it has units on the translates and
no cycle among its other entries, so it is bijective in homology (Ozsváth and Szabó, Proposition
9.8).  A diagram with a rigid marking is its own witness, so band models exist at all small
translates.

## Main results

* `FarFloer.Signs.HasTranslateTriangleMaps`: the signed triangle map.
* `FarFloer.Signs.hasJoinedTranslates_of_triangleMaps`: the translates.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.Isotopy PointedDiagram FarFloer.ContactIndependence FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Signs

/-- The signed count of the triangles at the top of the cores and a small translate: over paths
in any two generic sets near the complex structure and generic families some systems give one that
commutes with the signed counts of discs, with a unit where there is one triangle. -/
def HasTranslateTriangleMaps : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η : ℝ), 0 < η →
    ∀ h : IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
    IsRigid ((bandQuadruple h).pair 0 1 (by decide)) z →
    IsRigid ((bandQuadruple h).pair 0 3 (by decide)) z →
    ∀ (Δ : MultiAnalyticData (bandQuadruple h))
      (Good Good' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
        Prop),
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath Good →
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath Good' →
      ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∃ J₁ ∈ O, ∃ J₂ ∈ O, ∃ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ ∧
        (Δ.pairData 1 3 (by decide)).IsPath J₂ ∧ (Δ.pairData 0 3 (by decide)).IsPath J₃ ∧
        Good' J₁ ∧ Good J₃ ∧
        ∃ Pr, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 0)
            (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Pr ∧
          ∀ K, Pr K →
            ∃ (o₁ : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
                (SymmetricProductSpace D.Surface D.d) | (Δ.pairData 0 1 (by decide)).IsPath J}
                (torus (range ∘ (bandQuadruple h).curve 0))
                (torus (range ∘ (bandQuadruple h).curve 1)))
              (o₂ : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
                (SymmetricProductSpace D.Surface D.d) | (Δ.pairData 1 3 (by decide)).IsPath J}
                (torus (range ∘ (bandQuadruple h).curve 1))
                (torus (range ∘ (bandQuadruple h).curve 3)))
              (o₃ : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
                (SymmetricProductSpace D.Surface D.d) | (Δ.pairData 0 3 (by decide)).IsPath J}
                (torus (range ∘ (bandQuadruple h).curve 0))
                (torus (range ∘ (bandQuadruple h).curve 3)))
              (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
                (SymmetricProductSpace D.Surface D.d)))
              (P : Set ((bandQuadruple h).Generator 0 1))
              (o : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ 𝒦 P),
              let F : ((bandQuadruple h).Generator 0 1 →₀ ℤ) →ₗ[ℤ]
                  ((bandQuadruple h).Generator 0 3 →₀ ℤ) :=
                blockedTriangleMap (D := (bandQuadruple h).pair 0 3 (by decide))
                  (a := (bandQuadruple h).curve 0) (b := (bandQuadruple h).curve 1)
                  (c := (bandQuadruple h).curve 3) z o K (bandTop h 0 2)
              (∀ x v, {u | ∃ ψ : (bandQuadruple h).TriClass x (bandTop h 0 2) v,
                  IsBlockedTriangle ((bandQuadruple h).pair 0 3 (by decide)) z
                    ((bandQuadruple h).curve 0) ((bandQuadruple h).curve 1)
                    ((bandQuadruple h).curve 3) ψ ∧
                  u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}.ncard = 1 →
                IsUnit (F (single x 1) v)) ∧
              F ∘ₗ blockedDifferential (D := (bandQuadruple h).pair 0 1 (by decide)) z o₁ J₁ =
                blockedDifferential (D := (bandQuadruple h).pair 0 3 (by decide)) z o₃ J₃ ∘ₗ F ∧
              blockedDifferential (D := (bandQuadruple h).pair 0 1 (by decide)) z o₁ J₁ ∘ₗ
                blockedDifferential (D := (bandQuadruple h).pair 0 1 (by decide)) z o₁ J₁ = 0 ∧
              blockedDifferential (D := (bandQuadruple h).pair 0 3 (by decide)) z o₃ J₃ ∘ₗ
                blockedDifferential (D := (bandQuadruple h).pair 0 3 (by decide)) z o₃ J₃ = 0

variable {D : PointedDiagram} {z : Finset D.Surface}

section Model

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {r φ η₀ : ℝ}

/-- **The small translates of a band model** are joined to the cores. -/
theorem eventually_areJoinedByTriangles_bandModel
    (hmaps : HasTranslateTriangleMaps) (hη₀ : 0 < η₀) (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      IsRigid ((bandQuadruple (h η hη)).pair 0 1 (by decide)) z →
      IsRigid ((bandQuadruple (h η hη)).pair 0 3 (by decide)) z →
        AreJoinedByTriangles ⟨(bandQuadruple (h η hη)).pair 0 3 (by decide), z⟩
          ⟨(bandQuadruple (h η hη)).pair 0 1 (by decide), z⟩ := by
  filter_upwards [eventually_translateCounts hη₀ hz h] with η hη' hη hR₁ hR₃
  set M := h η hη
  set N := bandQuadruple M
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  obtain ⟨O, hO, e, htr, hcount⟩ := hη' hη Δ
  have hfree := hasFreeJumps_bandCurve (z := z) subset_union_left M.bands (M.small 0) (M.small 2)
    (M.wave_ne (show (0 : Fin 3) ≠ 2 by decide)) (bandTop M 0 2).2.1 (bandTop M 0 2).2.2
  have hzz : ∀ p ∈ z, p ∉ circleSet (N.curve 0) ∧ p ∉ circleSet (N.curve 1) ∧
      p ∉ circleSet (N.curve 3) := fun p hp =>
    ⟨hz p hp, fun hc => hR₁.notMem_circleSet hp (Or.inr hc),
      fun hc => hR₃.notMem_circleSet hp (Or.inr hc)⟩
  have hww : ∀ i, N.w i ∉ circleSet (N.curve 0) ∧ N.w i ∉ circleSet (N.curve 1) ∧
      N.w i ∉ circleSet (N.curve 3) := fun i => ⟨N.w_notMem i 0, N.w_notMem i 1, N.w_notMem i 3⟩
  have hfam : ∀ i, IsDiagramFamily D (N.curve i) := fun i =>
    ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun m => N.w_notMem m i, N.component i⟩
  refine .triangles (hfam 0) (hfam 1) (hfam 3) (N.transverse 0 1 (by decide))
    (N.transverse 1 3 (by decide)) (N.transverse 0 3 (by decide)) hR₁ hR₃ (bandTop M 0 2).2.1
    (bandTop M 0 2).2.2 hfree (Δ.pairData 0 3 (by decide)) (Δ.pairData 0 1 (by decide))
    fun Good Good' hG hG' => ?_
  obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, hg₁, hg₃, Pr, hPr, hF⟩ :=
    hmaps D z Q G r φ η hη.1 M hR₁ hR₃ Δ Good Good' hG hG' O hO
  obtain ⟨K, ⟨hK, T, hT⟩, hone⟩ := hcount J₁ hJ₁ J₂ hJ₂ J₃ hJ₃ p₁ p₂ p₃
    (fun K => Pr K ∧ ∃ T, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
      (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) fun T hT => by
    obtain ⟨hne, S, hS, hd, hSP⟩ := hPr T hT
    exact ⟨hne, S, hS, hd, fun K hK => ⟨hSP K hK, T, K.2⟩⟩
  obtain ⟨o₁, o₂, o₃, 𝒦, P, o, hFunit, hcomm, hd₁, hd₃⟩ := hF K hK
  have : Finite (N.Generator 0 3) := (N.pair 0 3 (by decide)).finite_generator
  refine ⟨J₃, J₁, hg₃, hg₁, o₃, o₁, _, fun x v hxv =>
    isTriangleStep_of_blockedTriangleMap_ne_zero (hfam 0) (hfam 1) (hfam 3) hzz hxv, hcomm, ?_⟩
  have : Finite (N.Generator 0 1) := (N.pair 0 1 (by decide)).finite_generator
  have hdom : ∀ {x : N.Generator 0 1} {v : N.Generator 0 3}
      {ψ : N.TriClass x (bandTop M 0 2) v}
      {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      IsWFreeTriangle D.w ψ → u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ → ∃ f : D.Surface → ℤ,
        HS.IsTriangleDomain (N.curve 0) (N.curve 1) (N.curve 3) x.1 (bandTop M 0 2).1 v.1 f ∧
          (∀ p ∈ range D.w, f p = 0) ∧
          (∀ p ∈ (univ \ (circleSet (N.curve 0) ∪ circleSet (N.curve 1))) \
            circleSet (N.curve 3), 0 ≤ f p) ∧
          ∀ p, p ∉ circleSet (N.curve 0) → p ∉ circleSet (N.curve 1) → p ∉ circleSet (N.curve 3) →
            ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f p := fun {x v ψ u} hψ hu => by
    obtain ⟨f, hf, hnn, hmult⟩ :=
      HS.exists_nonneg_domain_of_mem_triangleModuli Δ (i := 0) (j := 1) (l := 3) hT hu
    refine ⟨f, hf, ?_, hnn, hmult⟩
    rintro _ ⟨i, rfl⟩
    exact (hψ i _).1 ((hmult _ (hww i).1 (hww i).2.1 (hww i).2.2 _).2 rfl)
  -- one triangle to each translate, and it avoids the further points
  have hunit := fun x => hFunit x (e x) <| by
    refine (congrArg Set.ncard (Subset.antisymm ?_ ?_)).trans (hone x)
    · rintro u ⟨ψ, ⟨hμ, hψ, -⟩, hu⟩
      exact ⟨ψ, hψ, hμ, hu⟩
    · rintro u ⟨ψ, hψ, hμ, hu⟩
      obtain ⟨f, hf, hfw, hnn, hmult⟩ := hdom hψ hu
      exact ⟨ψ, ⟨hμ, hψ, fun p hp m => by
        rw [hmult p (hzz p hp).1 (hzz p hp).2.1 (hzz p hp).2.2 m, htr.vanish x f hf hfw hnn p hp]⟩,
        hu⟩
  obtain ⟨hinj, hsurj⟩ := bijective_homology_of_matching (E := Empty) hd₁ hd₃ hcomm
    ((Equiv.sumEmpty (N.Generator 0 1) (Empty ⊕ Empty)).trans e) (fun x => hunit x)
    (fun i => i.elim) fun p hp => by
      rcases p with x | i
      · refine htr.acyclic x
          (Relation.TransGen.lift (Sum.elim id Empty.elim) (fun a b hab => ?_) _ _ hp)
        rcases a with a | i <;> [skip; exact i.elim]
        rcases b with b | i <;> [skip; exact i.elim]
        obtain ⟨hne, hab⟩ := hab
        obtain ⟨ψ, ⟨-, hψ, -⟩, u, hu⟩ := exists_triangle_of_blockedTriangleMap_ne_zero hab
        obtain ⟨f, hf, hfw, hnn, -⟩ := hdom hψ hu
        exact ⟨fun hh => hne (congrArg Sum.inl hh), f, hf, hfw, hnn⟩
      · exact i.elim
  exact ⟨hinj, hsurj⟩

end Model

/-- **Small translates are joined by triangles** once the triangle maps exist. -/
theorem hasJoinedTranslates_of_triangleMaps (hmaps : HasTranslateTriangleMaps) :
    HasJoinedTranslates := by
  intro D z hR G hG hcore hoff
  have hzl : ∀ p ∈ z, p ∉ circleSet D.lower := fun p hp hc => hR.notMem_circleSet hp (Or.inl hc)
  have hzero : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower := fun i t ht hm => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    obtain ⟨σ, rfl⟩ : ∃ σ, Circle.exp σ = s := ⟨_, Circle.exp_arg s⟩
    exact hoff i j σ t ht hs
  -- the translates by the sine with a phase
  have hphase : ∀ ψ : ℝ, (∀ t, Real.sin (t - ψ) = 0 → Real.sin t = 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hx : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range fun t => G i (t, η * Real.sin (t - ψ))) →
        IsRigid (withCircles (isDiagramFamily_lower D) hY hx) z →
          AreJoinedByTriangles ⟨D, z⟩ ⟨withCircles (isDiagramFamily_lower D) hY hx, z⟩ := by
    intro ψ hψ
    obtain ⟨δ, r, φ, η₀, hη₀, hφ, h⟩ := exists_isBandModel_phase (z := (z : Set D.Surface))
      (Q := (z : Set D.Surface)) (isDiagramFamily_upper D) D.transverse z.finite_toSet
      (isCircleWitness_of_isRigid hR) (by rwa [union_assoc, union_self]) hcore (ψ := ψ)
      fun i t ht => hzero i t (hψ t ht)
    set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i p => G i (p.1 + δ, p.2)
    have hshift : Surjective fun t : ℝ => t + δ := fun t => ⟨t - δ, sub_add_cancel t δ⟩
    filter_upwards [eventually_areJoinedByTriangles_bandModel hmaps hη₀ hzl h,
      Ioo_mem_nhdsGT hη₀] with η hpair hη Y hY hx hYr hRY
    set M := h η hη
    set N := bandQuadruple M
    have hr₀ : range (range ∘ D.upper) = range (range ∘ N.curve 1) := by
      refine congrArg range (funext fun i => ?_)
      show range (D.upper i) = range (bandCurve G' 0 i)
      rw [M.bands.range_bandCurve_zero, hcore i]
      exact (hshift.range_comp fun t => G i (t, 0)).symm
    have hr₂ : range (range ∘ N.curve 3) = range (range ∘ Y) := by
      refine congrArg range (funext fun i => ?_)
      show range (bandCurve G' (η * Real.cos φ, -(η * Real.sin φ)) i) = range (Y i)
      rw [M.bands.range_bandCurve, hYr i, ← hshift.range_comp fun t =>
        G i (t, η * Real.sin (t - ψ))]
      exact congrArg range (funext fun t => by
        simp only [G', comp_apply, wave_phase]
        rw [show t + δ - ψ = t - φ by linarith])
    have hzu : ∀ i, Disjoint (range (D.upper i)) (range D.w ∪ ↑z) := fun i =>
      disjoint_left.2 fun x hx hm => hm.elim
        (fun ⟨k, hk⟩ => D.w_notMem k (Or.inr (mem_iUnion.2 ⟨i, hk ▸ hx⟩)))
        fun hz => hR.notMem_range x hz i (Or.inr hx)
    have hstill : IsSmoothCircleIsotopy (range D.w ∪ ↑z) D.upper D.upper :=
      ⟨fun i p => D.upper i p.2,
        fun i => (D.upper_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl,
        fun _ _ => ⟨fun i => ⟨D.upper_isSmoothEmbedding i, hzu i⟩, D.upper_disjoint⟩⟩
    have hi₁ := isSmoothCircleIsotopy_range_eq_right hstill hr₀
    have hi₃ : IsSmoothCircleIsotopy (range D.w ∪ ↑z) D.upper (N.curve 3) :=
      MOV.isSmoothCircleIsotopy_trans hi₁
        (isSmoothCircleIsotopy_mono (M.isotopy 2) subset_union_left)
    have hl := disjoint_lower_of_isRigid hR
    have hR₁ : IsRigid (N.pair 0 1 (by decide)) z :=
      isRigid_withUpper hR hl (M.isDiagramFamily 0) (M.crosses 0) hi₁
    have hR₃ : IsRigid (N.pair 0 3 (by decide)) z :=
      isRigid_withUpper hR hl (M.isDiagramFamily 2) (M.crosses 2) hi₃
    exact ((areJoinedByTriangles_of_range_eq hR hstill hr₀ (isDiagramFamily_upper D)
      (M.isDiagramFamily 0) D.transverse (M.crosses 0)).trans (hpair hη hR₁ hR₃).symm).trans
      (areJoinedByTriangles_of_range_eq hR hi₃ hr₂ (M.isDiagramFamily 2) hY (M.crosses 2) hx)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have hneg : Tendsto (fun c : ℝ => -c) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun c hc => mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hc))⟩
    filter_upwards [hneg.eventually (hphase π fun t ht => by simpa [Real.sin_sub_pi] using ht)]
      with c hc Y hY hx hYr hRY
    refine hc Y hY hx (fun i => (hYr i).trans (congrArg range (funext fun t => ?_))) hRY
    simp [bandGraph, Real.sin_sub_pi]
  · filter_upwards [hphase 0 fun t ht => by simpa using ht] with c hc Y hY hx hYr hRY
    refine hc Y hY hx (fun i => (hYr i).trans (congrArg range (funext fun t => ?_))) hRY
    simp [bandGraph]

end FarFloer.Signs

end
