/-
The differential of hat and plus on a weakly admissible diagram.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StronglyAdmissible

/-!
# The differential of hat and `+` on a weakly admissible diagram

Two classes of one index with the same ends and the same multiplicity at the basepoint have
domains that differ by a periodic domain on which the first Chern class of their Spin^c structure
vanishes.  Weak admissibility for that structure gives such a domain multiplicities of both
signs unless it is zero, so the generators of the structure have a domain antichain and the
differential of hat and `+` squares to zero there (Ozsváth and Szabó,
Lemma 4.13).  The value of the pairing on the difference enters as a hypothesis.

## Main results

* `FloerAnalysis.AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible`: the antichain.
* `FloerAnalysis.AnalyticBridge.hasSquareZeroOn_of_isWeaklyAdmissible`: the square vanishes.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {s : Manifold.VectorFieldClass (𝓡 3) M} {G : Set D.Generator}

/-- A periodic domain on the surface with pairing zero and no positive multiplicity is zero on a
weakly admissible diagram. -/
theorem eq_zero_of_nonpos_of_isWeaklyAdmissible
    (hs : IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P)
    (h0 : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s 0)
    (hle : ∀ p ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), P p ≤ 0) :
    ∀ p ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), P p = 0 := by
  have hι := D.isDiagram.complexStructure
  have hinj := hι.isEmbedding.injective
  have he : extend D.inclusion P 0 ∘ D.inclusion = P := funext fun x => hinj.extend_apply P 0 x
  have hset : (D.lowerBody ∩ D.upperBody) \ (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i)
      ∪ Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) =
      D.inclusion '' (univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) := by
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hι.range_eq, ← image_univ,
      Manifold3.image_sdiff_union hinj]
  have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend D.inclusion P 0)
    (by rwa [he])
  rw [image_univ, hι.range_eq, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp,
    image_singleton] at himg
  by_contra! hne
  obtain ⟨p, hp, hp0⟩ := hne
  obtain ⟨⟨y, hy, hpos⟩, -⟩ := hs _ himg
    ⟨D.inclusion p, hset ▸ mem_image_of_mem _ hp, by rwa [hinj.extend_apply]⟩ h0
  rw [hset] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [hinj.extend_apply] at hpos
  exact (hle q hq).not_gt hpos

/-- **A weakly admissible Spin^c structure has a domain antichain.** -/
theorem hasDomainAntichain_of_isWeaklyAdmissible
    (hs : IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    (hμ : HasIndexPairing D s G) : FlavourLevels.HasDomainAntichain (pointed D hd) G := by
  intro x hx y hy φ φ' f f' μ hind hind' hf hf' hw hle q hq
  have hfz : f D.basepoint = f' D.basepoint := hw (0 : Fin 1)
  have hper : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} (f - f') :=
    IsDomain.isPeriodicDomain_sub (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) hf' hf (by simp [hfz])
  have hC := hμ x hx y hy φ φ' f f' μ hind hind' hf hf'
  rw [hfz] at hC
  simp only [sub_self, add_zero, mul_zero] at hC
  exact sub_eq_zero.1 <| eq_zero_of_nonpos_of_isWeaklyAdmissible hs hper hC
    (fun p hp => sub_nonpos.2 (hle p hp.2)) q ⟨mem_univ _, hq⟩

/-- **The square vanishes on a weakly admissible Spin^c structure**: for generic paths of any data
the differential of `+` on a set of its generators that is closed under classes squares to zero,
given the inputs for the vanishing of the parities. -/
theorem hasSquareZeroOn_of_isWeaklyAdmissible (I : MinusParity.SystemInputs)
    (hs : IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    (hμ : HasIndexPairing D s G) (hG : FlavourLevels.IsClassClosed (pointed D hd) G) :
    FlavourLevels.HasSquareZeroOn (pointed D hd) G := by
  intro A m
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := (pointed D hd).finite_generator
  have hp : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨Gp, hGp, hdense, hGJ⟩ := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) hp
  refine ⟨Gp, hGp, hdense, fun J hJ v => ?_⟩
  obtain ⟨hpath, hreg⟩ := hGJ J hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have h := A.levelInputs (by norm_num) hp hpath hreg rfl m hw
    (hasDomainAntichain_of_isWeaklyAdmissible hs hμ) (fun x y hx hc => (hG x y hc).1 hx)
    fun x _ => MinusParity.parity_eq_zero I _ rfl A hpath hreg x
  exact FlavourLevels.levelMap_plus_sq_eq_zero (FlavourLevels.setCount_of_neg m J.1 G)
    (fun x y n => h.convolve_eq_zero (pointed D hd).isCurveFamily_lower
      (pointed D hd).isCurveFamily_upper (pointed D hd).crosses x y n) v

end FloerAnalysis.AnalyticBridge
