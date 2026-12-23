/-
The quadruple of a step with its translates.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FloerAnalysis.HS.TranslateList
import Canon.Lemmas.FloerAnalysis.SURG.EndClassQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassPosition
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTranslate
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity

/-!
# The quadruple of a step and its translates

With the heights of the middle family the quadruple of a step is admissible as soon as these and
the last wave are small.  For all small waves the generators of the lower circles and the winding
family have translates among those of the last family: the triangle domains to translates form no
cycle, none runs from a generator to its own translate through another point than the tops, and
odd counts at the small regions give the coefficient one there for paths near the complex
structure.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.isAdmissible_middleQuadruple`: admissibility.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_stepTranslate`: the translates.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer Finsupp Manifold3
open scoped Manifold ContDiff Real TensorProduct

namespace FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand

open Isotopy (wave)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S} {a b : ℕ}

/-- **The quadruple of the middle family is admissible** when its height and the last wave are
below the distance of the winding profile at `w` from the integers and the lower circles and the
winding family have no periodic domain zero at `w`. -/
theorem isAdmissible_middleQuadruple (hL : F.IsLongitudeBand κ L) {e ψ c η A φ ρ : ℝ}
    (he : |e| ≤ 1 / 128) (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo 0 ρ) (hA : A ∈ Ioo 0 ρ)
    (hρ : ρ < 1) (hρ₀ : ρ ≤ windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hρ₁ : ρ ≤ 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hφ : |φ| < 1 / 4) (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2)
    (hηs : η ≤ 1 - stepTurns (-(11 / 32)))
    (h : F.IsStepQuadruple L a b (F.middleHeight e ψ c η)
      (A * Real.cos φ, -(A * Real.sin φ)))
    (hnone : ∀ g : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a (b + 1))) {F.wPoint} g →
        ∀ x ∉ circleSet F.lower ∪ circleSet (F.winding a (b + 1)), g x = 0) :
    (F.stepQuadruple h).IsAdmissible := by
  have hπ := Real.pi_gt_three
  obtain ⟨u, p, φ₁, φ₂, g, hW, hgμ, hin, hlo, hhi, -⟩ :=
    hL.exists_topWindows a b he hc hη hA hρ hφ hψ hψ' hηs
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) (c := c) (η := η)
    (by rw [abs_of_pos hc.1]; exact hc.2) (by rw [abs_of_pos hη.1]; linarith [hη.2])
  have hvA : ∀ t, |wave (A * Real.cos φ, -(A * Real.sin φ)) t| ≤ A := fun t => by
    rw [Isotopy.wave_phase, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  obtain ⟨-, hl1, hl2⟩ := (hW F.μ).left
  obtain ⟨hr1, hr2, -⟩ := (hW F.μ).right
  rw [hgμ] at hl1 hl2 hr1 hr2 hin
  refine hL.isAdmissible_stepQuadruple (m := max A η) h hnone hms hmp
    (fun j s => ((hmb j s).1.trans_eq (abs_of_pos hη.1)).trans (le_max_right _ _))
    (fun s => (hvA s).trans (le_max_left _ _)) (max_lt hA.2 hη.2) hρ hρ₀ hρ₁ hlo hhi hin
    ⟨hl1, hl2⟩ ⟨hr1, hr2⟩ fun j hj => ?_
  -- just after the top the three heights differ
  have hf : F.middleHeight e ψ c η j = fun s => -(η * Real.cos (s - ψ)) := by
    simp only [middleHeight, update_of_ne hj]
  have hfc : Continuous (F.middleHeight e ψ c η j) := (hms j).continuous
  have hpos : 0 < F.middleHeight e ψ c η j φ := by
    rw [hf]
    linarith [mul_neg_of_pos_of_neg hη.1 (Real.cos_neg_of_pi_div_two_lt_of_lt
      (x := φ - ψ) (by linarith) (by linarith))]
  have hev : ∀ᶠ θ in 𝓝[>] φ, 0 < F.middleHeight e ψ c η j θ ∧
      wave (A * Real.cos φ, -(A * Real.sin φ)) θ < F.middleHeight e ψ c η j θ ∧
        θ ∈ Ioo φ (φ + π) := by
    filter_upwards [nhdsWithin_le_nhds ((hfc.tendsto φ).eventually_const_lt hpos),
      nhdsWithin_le_nhds (((Isotopy.contDiff_wave _).continuous.tendsto φ).eventually_lt
        (hfc.tendsto φ) (show wave (A * Real.cos φ, -(A * Real.sin φ)) φ <
          F.middleHeight e ψ c η j φ by simpa [Isotopy.wave_phase] using hpos)),
      Ioo_mem_nhdsGT (show φ < φ + π by linarith)] with θ h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨θ, hθ, hne, hθ'⟩ := hev.exists
  refine ⟨θ, hθ.ne', ?_, hne.ne', ?_⟩
  · rw [Isotopy.wave_phase]
    exact (mul_pos hA.1 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ'.1])
      (by linarith [hθ'.2]))).ne'
  · simp only [hf, show θ + π - ψ = θ - ψ + π by ring, Real.cos_add_pi]
    ring

/-- **The translates of a step.**  For all small waves with phase `φ`, whatever the middle family,
the generators have translates for which the steps form no cycle and none but the tops leads from
a generator to its own translate; each is joined to it by a triangle class through the tops, and
odd counts at the small regions give coefficient one there. -/
theorem exists_pos_stepTranslate (hL : F.IsLongitudeBand κ L) (a b : ℕ) {φ : ℝ}
    (hzeros : ∀ j s, Real.sin (s - φ) = 0 →
      F.windingBand L a (b + 1) j (s, 0) ∉ circleSet F.lower)
    (hnone : ∀ g : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a (b + 1))) {F.wPoint} g →
        ∀ x ∉ circleSet F.lower ∪ circleSet (F.winding a (b + 1)), g x = 0) :
    ∃ A₀ > 0, ∀ A ∈ Ioo 0 A₀, ∀ {f : Fin d → ℝ → ℝ}
      (h : F.IsStepQuadruple L a b f (A * Real.cos φ, -(A * Real.sin φ)))
      (top : (F.stepQuadruple h).Generator 1 3),
      top.1 = SymmetricProductSpace.mk (fun k => F.winding a (b + 1) k (Circle.exp φ)) →
      ∃ t : (F.stepQuadruple h).Generator 0 1 ≃ (F.stepQuadruple h).Generator 0 3,
        (∀ x, ¬ Relation.TransGen (TriangleStep t) x x) ∧
        (∀ (x : (F.stepQuadruple h).Generator 0 1) (v : (F.stepQuadruple h).Generator 1 3)
          (g : S → ℤ), v ≠ top →
          HS.IsTriangleDomain ((F.stepQuadruple h).curve 0) ((F.stepQuadruple h).curve 1)
            ((F.stepQuadruple h).curve 3) x.1 v.1 (t x).1 g →
          (∀ q ∈ range (F.stepQuadruple h).w, g q = 0) →
          ¬ ∀ q ∈ (univ \ (circleSet ((F.stepQuadruple h).curve 0) ∪
            circleSet ((F.stepQuadruple h).curve 1))) \ circleSet ((F.stepQuadruple h).curve 3),
              0 ≤ g q) ∧
        (∀ x, Nonempty (TriangleClass (torus (range ∘ (F.stepQuadruple h).curve 0))
          (torus (range ∘ (F.stepQuadruple h).curve 1))
          (torus (range ∘ (F.stepQuadruple h).curve 3)) x.1 top.1 (t x).1)) ∧
        ∀ Δ : MultiAnalyticData (F.stepQuadruple h), (F.stepQuadruple h).IsAdmissible →
          (∀ (τ : Equiv.Perm (Fin d)) (K E : Fin d → Set S) (Φ : Fin d → S → ℂ)
            (Ψ : Fin d → ℂ → S) (χ : Fin d → OpenPartialHomeomorph S ℂ)
            (x : (F.stepQuadruple h).Generator 0 1) (y : (F.stepQuadruple h).Generator 1 3)
            (v : (F.stepQuadruple h).Generator 0 3) (P : Set S),
            (∀ k, HS.IsTranslateRegion (circleSet ((F.stepQuadruple h).curve 0))
              ((F.stepQuadruple h).curve 0 k) ((F.stepQuadruple h).curve 1 (τ k))
              ((F.stepQuadruple h).curve 3 (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k)) →
            Pairwise (onFun Disjoint K) →
            (∀ k, ∀ q ∈ K k, q ∈ circleSet ((F.stepQuadruple h).curve 1) ∪
                circleSet ((F.stepQuadruple h).curve 3) →
              q ∈ range ((F.stepQuadruple h).curve 1 (τ k)) ∪
                range ((F.stepQuadruple h).curve 3 (τ k))) →
            x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) →
            y.1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) →
            v.1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) →
            range (F.stepQuadruple h).w ⊆ P → (⋃ k, K k)ᶜ ⊆ closure P →
            (∀ q ∈ P, q ∉ circleSet ((F.stepQuadruple h).curve 0) ∪
              circleSet ((F.stepQuadruple h).curve 1) ∪
                circleSet ((F.stepQuadruple h).curve 3)) →
            (∀ q ∈ P, ∀ k, q ∉ K k) → (F.stepQuadruple h).IsAdmissible →
            MeetsEveryRegion (range ∘ (F.stepQuadruple h).curve 0)
              (range ∘ (F.stepQuadruple h).curve 1) P →
            MeetsEveryRegion (range ∘ (F.stepQuadruple h).curve 1)
              (range ∘ (F.stepQuadruple h).curve 3) P →
            MeetsEveryRegion (range ∘ (F.stepQuadruple h).curve 0)
              (range ∘ (F.stepQuadruple h).curve 3) P →
            HasOddCountAt Δ 0 1 3 x.1 y.1 v.1 P) →
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
            ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
              (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
              ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.stepQuadruple h).curve 0)
                  (range ∘ (F.stepQuadruple h).curve 1) (range ∘ (F.stepQuadruple h).curve 3)
                  Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                ∃ K, P K ∧ ∀ x, triangleMap (range ∘ (F.stepQuadruple h).curve 0)
                  (range ∘ (F.stepQuadruple h).curve 1) (range ∘ (F.stepQuadruple h).curve 3)
                  (F.stepQuadruple h).w K (single x 1 ⊗ₜ single top 1) (t x) = 1 := by
  classical
  have : CompactSpace S := F.isOfType.compactSpace
  have : T2Space S := F.isOfType.t2Space
  have : PreconnectedSpace S := F.isOfType.connectedSpace.toPreconnectedSpace
  have : Nonempty (Fin d) := ⟨F.μ⟩
  set G := F.windingBand L a (b + 1) with hGdef
  have hG : ∀ j, Isotopy.IsBand (G j) := fun j => hL.isBand_windingBand j
  have hGb : ∀ j s, F.winding a (b + 1) j (Circle.exp s) = G j (s, 0) := hL.winding_exp
  have hoff : ({F.wPoint} : Set S) ⊆
      univ \ (circleSet F.lower ∪ circleSet (F.winding a (b + 1))) := by
    rintro _ rfl
    exact ⟨trivial, fun e => e.elim (F.notMem_lower (by norm_num))
      (F.notMem_winding a (b + 1) (by norm_num))⟩
  obtain ⟨A₁, hA₁, htr⟩ := exists_pos_translate F.isCurveFamily_lower
    (F.isCurveFamily_winding a (b + 1)) (F.crosses_lower_winding a (b + 1)) (finite_singleton _)
    hoff (fun g hg _ x hx => hnone g hg x hx.2) hG
    (fun j => hL.isPositiveAt_windingBand a (b + 1) j)
    hGb hL.windingBand_disjoint (φ := φ) hzeros (U := fun _ => univ) fun _ _ => univ_mem
  obtain ⟨A₂, hA₂, hmeet⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (HS.eventually_meetsEveryRegion hG hL.windingBand_disjoint F.isCurveFamily_lower
      (F.isCurveFamily_winding a (b + 1)) (F.crosses_lower_winding a (b + 1)) hGb φ)
  obtain ⟨ζ, hζ, hζ2, hsys⟩ := hL.exists_pos_isSystem_graphFamily
  refine ⟨min (min A₁ A₂) ζ, lt_min (lt_min hA₁.1 hA₂) hζ, fun A hA {f} h => ?_⟩
  obtain ⟨⟨hAA₁, hAA₂⟩, hAζ⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).1 hA.2
  set Q := F.stepQuadruple h
  intro top htop
  set c := F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))
  have hGc : ∀ i s, c i (Circle.exp s) = G i (s, A * Real.sin (s - φ)) := fun i s => by
    rw [← Isotopy.wave_phase]
    exact hL.graphFamily_exp (fun _ => Isotopy.periodic_wave _) i s
  have hc := hL.isCurveFamily_graphFamily (a := a) (b := b + 1)
    (f := fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) (fun _ => Isotopy.contDiff_wave _)
    (fun _ => Isotopy.periodic_wave _) fun _ s => by
      rw [Isotopy.wave_phase, abs_mul, abs_of_pos hA.1]
      exact (mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)).trans_lt (by linarith)
  obtain ⟨-, T, t, -, -, hacyc, hbot, hH, hreg⟩ := htr A ⟨hA.1, hAA₁⟩ c hc hGc h.crosses_last
    h.crosses_winding_last
  have htopG : top.1 = SymmetricProductSpace.mk fun k => G k (φ, 0) :=
    htop.trans (congrArg _ (funext fun k => hGb k φ))
  have hrw : range Q.w = {F.wPoint} := range_const
  -- the regions and the points outside them
  choose τ K E Φ Ψ χ hR hband hdisj hown hx hy hv using hreg
  have hKc : ∀ x, IsClosed (⋃ k, K x k) := fun x => isClosed_iUnion_of_finite fun k =>
    ((hR x k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR x k).region.inv_continuousOn).isClosed
  set P := fun x => (⋃ k, K x k)ᶜ ∩ (⋃ i : Fin 4, ⋃ k, range (Q.curve i k))ᶜ
  have hwP : ∀ x, range Q.w ⊆ P x := fun x => by
    rintro _ ⟨m, rfl⟩
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨z, ⟨hz, -⟩, hze⟩ := hband x k hk
      exact disjoint_left.1 ((hsys a (b + 1) (fun _ _ => z.2) (fun _ => contDiff_const)
        (fun _ _ => rfl) fun _ _ => hz.trans_lt hAζ).disjoint_avoid (τ x k))
          ⟨Circle.exp z.1, hL.graphFamily_exp (fun _ _ => rfl) _ _⟩ hze
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact Q.w_notMem m i hi
  have hoffP : ∀ x, ∀ q ∈ P x, q ∉ circleSet (Q.curve 0) ∪ circleSet (Q.curve 1) ∪
      circleSet (Q.curve 3) := fun x q hq hm => hq.2 (mem_iUnion.2 (hm.elim
    (fun hm => hm.elim (fun hm => ⟨0, hm⟩) fun hm => ⟨1, hm⟩) fun hm => ⟨3, hm⟩))
  have hdense : ∀ x, (⋃ k, K x k)ᶜ ⊆ closure (P x) := fun x =>
    Q.dense_compl_curves.open_subset_closure_inter (hKc x).isOpen_compl
  have hPK : ∀ x, ∀ q ∈ P x, ∀ k, q ∉ K x k := fun x q hq k hk => hq.1 (mem_iUnion.2 ⟨k, hk⟩)
  have hbase : ∀ x : Q.Generator 0 1,
      ∃ (ψ₀ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 3)) x.1 top.1 (t x).1)
      (u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      (∀ q ∈ P x, IsTriangleMultiplicity q ψ₀ 0) ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ := fun x => by
    obtain ⟨u, -, -, -, -, huniq⟩ := HS.exists_translateTriangle (Q.isCurveFamily_curve 0)
      (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 3) (τ x) (hR x) (hdisj x) (hown x) (hx x)
      (htopG.trans (hy x)) (hv x) (hdense x) (hoffP x) (hPK x)
    obtain ⟨ψ, hψ, hmem⟩ : u ∈ _ := huniq.superset rfl
    exact ⟨ψ, u, hψ, hmem⟩
  refine ⟨t, fun x hx' => hacyc x (Relation.TransGen.mono ?_ x x hx'),
    fun x v g hne hg hgw hnn => ?_,
    fun x => let ⟨ψ, _⟩ := hbase x; ⟨ψ⟩, fun Δ hadm hodd => ?_⟩
  · rintro y z ⟨hyz, w, g, hg, hgw, hnn⟩
    exact ⟨hyz, w, g, hg, fun u hu => hgw u (hrw ▸ hu), hnn⟩
  · exact hbot x v.1 v.2 (fun e => hne (Subtype.ext (e.trans htopG.symm))) g hg
      (fun u hu => hgw u (hrw ▸ hu)) hnn
  have hH' : HS.HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) ∅ top.1 t :=
    by rw [hrw, htopG]; exact hH
  obtain ⟨O, hO, hcount⟩ := HS.exists_nhds_forall_odd_translate Δ hH' P hwP hoffP hbase fun x =>
    have hm := hmeet ⟨hA.1, hAA₂⟩ c hGc (τ x) (K x) (hband x)
      (fun k => ⟨E x k, Φ x k, Ψ x k, (hR x k).region⟩) (P x) (hdense x)
    hodd (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) x top (t x) (P x) (hR x) (hdisj x) (hown x) (hx x)
      (htopG.trans (hy x)) (hv x) (hwP x) (hdense x) (hoffP x) (hPK x) hadm hm.1 hm.2.1 hm.2.2
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P' hP' => ?_⟩
  obtain ⟨K', hK', hodd'⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P' hP'
  refine ⟨K', hK', fun x => ?_⟩
  have : Finite (Q.Generator 0 3) := (Q.pair 0 3 (by decide)).finite_generator
  rw [triangleMap_single_tmul_single_apply]
  exact ZMod.natCast_eq_one_iff_odd.2 (hodd' x)

end FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand
