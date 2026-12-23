/-
A finite covering of a bordism is a bordism.
-/
import Canon.Lemmas.Bordism.Covering.Ends
import Canon.Lemmas.Bordism.Covering.Collar
import Canon.Lemmas.Covering.FiniteCoveringManifold

/-!
# Coverings of bordisms

Let `p : E → W` be a covering map onto a bordism with compact total space.  Then `E` is a
bordism: it carries the charts and the orientation pulled back along `p`, its two ends are the
parts of `E` over the two ends of `W`, and its collars are the lifts of the collars of `W`.  The
projection is a local diffeomorphism that preserves the orientations and carries the collar lines
of `E` to collar lines of `W`.

## Main results

* `BordismB.exists_bordism_of_isCoveringMap`: a covering of a bordism with compact total space.
* `BordismB.exists_bordism_of_isQuotientCoveringMap`: the regular coverings with finite group.
-/

open Set Function Manifold

open scoped Manifold ContDiff

namespace BordismB

open ClosedOrientedManifold

/-- **A compact covering space of a bordism is a bordism.**  Let `p : E → W` be a covering map
onto the carrier of a bordism, with `E` compact.  Then `E` is the carrier of a bordism `W'`
between the coverings `M'`, `N'` of the two ends of `W`, for which `p` is a local diffeomorphism
that preserves the orientations and carries the collar line through a point of an end to the
collar line through its image. -/
theorem exists_bordism_of_isCoveringMap {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) {E : Type} [TopologicalSpace E] [CompactSpace E] {p : E → W.carrier}
    (hp : IsCoveringMap p) :
    ∃ (M' N' : ClosedOrientedManifold m) (W' : BordismB M' N') (e : W'.carrier ≃ₜ E)
      (pM : M'.carrier → M.carrier) (pN : N'.carrier → N.carrier),
      IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (p ∘ e) ∧
      W'.orientation.Preserves W.orientation (p ∘ e) ∧
      (∀ q : EuclideanHalfSpace 1 × M'.carrier,
        p (e (W'.inCollar q)) = W.inCollar (q.1, pM q.2)) ∧
      (∀ q : EuclideanHalfSpace 1 × N'.carrier,
        p (e (W'.outCollar q)) = W.outCollar (q.1, pN q.2)) := by
  have hT2 : T2Space E := hp.t2Space
  have hloc : IsLocalHomeomorph p := hp.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace (m + 1)) E := hloc.pullbackChartedSpace
  have hman : IsManifold (𝓡∂ (m + 1)) ∞ E := hloc.isManifold_pullbackChartedSpace (𝓡∂ (m + 1)) ∞
  have hpd : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ p :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ (m + 1)) ∞
  have hp1 : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 p := hpd.contMDiff.of_le (by simp)
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) p x) := fun x => by
    rw [← hpd.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact (hpd.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let oE : Manifold.Orientation (𝓡∂ (m + 1)) E := W.orientation.comap p hp1 hbij
  have hpo : oE.Preserves W.orientation p :=
    Manifold.Orientation.preserves_comap W.orientation p hp1 hbij
  have hpo' : (-oE).Preserves (-W.orientation) p := by
    have h := Manifold.Orientation.preserves_comap (-W.orientation) p hp1 hbij
    rwa [Manifold.Orientation.comap_neg] at h
  have hzero : (halfLineMk 0).1 0 = 0 := by
    have h := halfLineCoord_mk 0
    rwa [max_self] at h
  have hmk : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
    halfLine_ext (ht.trans hzero.symm)
  -- the incoming end and its collar
  have hinc : Continuous W.inCollar := W.isLocalDiffeomorph_inCollar.contMDiff.continuous
  obtain ⟨M', pM, ιM, hpMd, hpMo, hιMc, hιMi, hιMp, hιMr⟩ :=
    exists_end_of_isCoveringMap M (b := fun x => W.inCollar (halfLineMk 0, x))
      (hinc.comp (Continuous.prodMk continuous_const continuous_id))
      (fun x x' h => (Prod.mk.inj (W.injective_inCollar h)).2) hp
  obtain ⟨cin, hcind, hcini, hcino, hcinp, hcin0⟩ :=
    exists_collar_of_isCoveringMap (oX := W.orientation) (oE := oE) W.isLocalDiffeomorph_inCollar
      W.injective_inCollar W.preserves_inCollar hp hpd hpo hpMd hpMo hιMc hιMi hιMp
  -- the outgoing end and its collar
  have houtc : Continuous W.outCollar := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  obtain ⟨N', pN, ιN, hpNd, hpNo, hιNc, hιNi, hιNp, hιNr⟩ :=
    exists_end_of_isCoveringMap N (b := fun x => W.outCollar (halfLineMk 0, x))
      (houtc.comp (Continuous.prodMk continuous_const continuous_id))
      (fun x x' h => (Prod.mk.inj (W.injective_outCollar h)).2) hp
  obtain ⟨cout, hcoutd, hcouti, hcouto, hcoutp, hcout0⟩ :=
    exists_collar_of_isCoveringMap (oX := -W.orientation) (oE := -oE)
      W.isLocalDiffeomorph_outCollar W.injective_outCollar W.reverses_outCollar hp hpd hpo' hpNd
      hpNo hιNc hιNi hιNp
  -- the part of `E` over the bottom of a collar is the bottom of the lifted collar
  have hbottom : ∀ {L L' : ClosedOrientedManifold m} (c : EuclideanHalfSpace 1 × L.carrier →
      W.carrier) (c' : EuclideanHalfSpace 1 × L'.carrier → E) (π : L'.carrier → L.carrier)
      (ι : L'.carrier → E), (∀ a, p (c' a) = c (a.1, π a.2)) →
      (∀ y, c' (halfLineMk 0, y) = ι y) →
      range ι = p ⁻¹' range (fun x => c (halfLineMk 0, x)) →
      p ⁻¹' (c '' {q | q.1.1 0 = 0}) = c' '' {q | q.1.1 0 = 0} := by
    intro L L' c c' π ι hc'p hc'0 hr
    ext x
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hx : x ∈ range ι := by
        rw [hr]
        refine ⟨q.2, ?_⟩
        show c (halfLineMk 0, q.2) = p x
        rw [← hqx, ← hmk q.1 hq]
      obtain ⟨y, rfl⟩ := hx
      exact ⟨(halfLineMk 0, y), hzero, hc'0 y⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, π q.2), hq, (hc'p q).symm⟩
  refine ⟨M', N',
    { carrier := E
      orientation := oE
      inCollar := cin
      outCollar := cout
      isLocalDiffeomorph_inCollar := hcind
      injective_inCollar := hcini
      preserves_inCollar := hcino
      isLocalDiffeomorph_outCollar := hcoutd
      injective_outCollar := hcouti
      reverses_outCollar := hcouto
      disjoint_range := ?_
      boundary_eq := ?_ }, Homeomorph.refl E, pM, pN, hpd, hpo, hcinp, hcoutp⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : W.outCollar (b.1, pN b.2) = W.inCollar (a.1, pM a.2) := by
      rw [← hcoutp b, ← hcinp a, hb]
    exact Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h1⟩
  · rw [← IsLocalDiffeomorph.preimage_boundary (by simp) hpd, W.boundary_eq, preimage_union,
      hbottom W.inCollar cin pM ιM hcinp hcin0 hιMr,
      hbottom W.outCollar cout pN ιN hcoutp hcout0 hιNr]

/-- **A finite regular covering of a bordism is a bordism.**  Let `p : E → W` be a quotient
covering map for a finite group `Q` onto the carrier of a bordism.  Then `E` is the carrier of a
bordism `W'` between the coverings of the two ends of `W`, for which `p` is a local
diffeomorphism that preserves the orientations and carries collar lines to collar lines. -/
theorem exists_bordism_of_isQuotientCoveringMap {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) {E : Type} [TopologicalSpace E] {Q : Type*} [Group Q] [Finite Q]
    [MulAction Q E] {p : E → W.carrier} (hp : IsQuotientCoveringMap p Q) :
    ∃ (M' N' : ClosedOrientedManifold m) (W' : BordismB M' N') (e : W'.carrier ≃ₜ E)
      (pM : M'.carrier → M.carrier) (pN : N'.carrier → N.carrier),
      IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (p ∘ e) ∧
      W'.orientation.Preserves W.orientation (p ∘ e) ∧
      (∀ q : EuclideanHalfSpace 1 × M'.carrier,
        p (e (W'.inCollar q)) = W.inCollar (q.1, pM q.2)) ∧
      (∀ q : EuclideanHalfSpace 1 × N'.carrier,
        p (e (W'.outCollar q)) = W.outCollar (q.1, pN q.2)) := by
  have : CompactSpace E := hp.compactSpace_of_finite
  exact exists_bordism_of_isCoveringMap W hp.isCoveringMap

end BordismB
