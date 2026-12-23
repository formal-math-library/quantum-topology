/-
Where the critical points of cobordisms flat over a set lie.
-/
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Lifts
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MovedLevels
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent

/-!
# Critical points of flat cobordisms

A cobordism is flat over a set of the plane when it does not change outside the cylinder
over it and over it lies at one height.  Its time then has no critical points at the ends, none
outside the cylinder and none over the frontier of the set: where it leaves the set it contains
the direction of time, and elsewhere a horizontal tangent plane would cover a neighbourhood in the
set.

## Main results

* `FloerLinks.EventValues.IsFlatOver.critical_mem`: critical points lie over the interior.
* `FloerLinks.EventValues.IsFlatMorse.noVertical`: the surface is not vertical at a critical
  point.
-/

noncomputable section

open FoamCat Set Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {S : Knot.LinkCobordism K L} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- Where a cobordism contains a vertical segment its time is not stationary. -/
theorem not_isCriticalPoint_of_column {p : SpaceTime}
    (hp : ∃ A : Set ℝ, UniqueDiffWithinAt ℝ A p.2 ∧ MapsTo (fun s => (p.1, s)) A S.surface) :
    ¬ S.toSlab.IsCriticalPoint p := by
  obtain ⟨A, hA, hmem⟩ := hp
  rintro ⟨-, hcrit⟩
  have h := mem_tangentSpan_of_hasDerivWithinAt
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hA.accPt hmem
  exact one_ne_zero (hcrit ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
    (by simpa [tangentSpan] using h))

/-- The critical points lie strictly between the ends. -/
theorem snd_mem_Ioo_of_isCriticalPoint {p : SpaceTime} (hp : S.toSlab.IsCriticalPoint p) :
    p.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hpS, h0, h1⟩ := id hp.1
  have column : ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n) (J : Set ℝ), IsOpen J → p.2 ∈ J →
      (∀ t ∈ J, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) → False := by
    intro n L J hJ hpJ hcol
    refine not_isCriticalPoint_of_column ⟨Icc 0 1 ∩ J, ?_, fun s hs => ?_⟩ hp
    · exact (uniqueDiffOn_Icc one_pos p.2 ⟨h0, h1⟩).inter (hJ.mem_nhds hpJ)
    · exact ⟨(hcol s hs.2 p.1).2 ((hcol p.2 hpJ p.1).1 hpS), hs.1.1, hs.1.2⟩
  refine ⟨h0.lt_of_ne fun e => ?_, h1.lt_of_ne fun e => ?_⟩
  · obtain ⟨ε, hε, hb⟩ := S.bottom'
    exact column K (Iio ε) isOpen_Iio (show p.2 < ε from e ▸ hε) fun t ht => (hb t ht).1
  · obtain ⟨ε, hε, ht⟩ := S.top'
    exact column L (Ioi (1 - ε)) isOpen_Ioi
      (show 1 - ε < p.2 by rw [e]; linarith) fun t h' => (ht t h').1

namespace IsFlatOver

variable (h : IsFlatOver S V z₀)
include h

/-- Over one place at one time there is one point. -/
theorem eq_of_planeProj_eq {p q : SpaceTime} (hp : p ∈ S.surface) (hq : q ∈ S.surface)
    (hV : planeProj p.1 ∈ V) (ht : q.2 = p.2) (he : planeProj q.1 = planeProj p.1) : q = p :=
  Prod.ext (EventValues.eq_of_planeProj_eq he
    ((h.height q.2 ⟨hq.2.1, hq.2.2⟩ q.1 (he ▸ hV) hq.1).trans
      (h.height p.2 ⟨hp.2.1, hp.2.2⟩ p.1 hV hp.1).symm)) ht

/-- The critical points lie over the interior of the set. -/
theorem critical_mem {p : SpaceTime} (hp : S.toSlab.IsCriticalPoint p) :
    planeProj p.1 ∈ interior V := by
  have ht := snd_mem_Ioo_of_isCriticalPoint hp
  obtain ⟨hpS, h01⟩ := id hp.1
  have htI : p.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  -- a point of the link over the place rests
  have still : p.1 ∈ K.carrier →
      (∀ s ∈ Icc (0 : ℝ) 1, (p.1, s) ∈ S.carrier) → False := fun _ hs =>
    not_isCriticalPoint_of_column
      ⟨Icc 0 1, uniqueDiffOn_Icc one_pos p.2 htI, fun s hs' => ⟨hs s hs', hs'.1, hs'.2⟩⟩ hp
  by_cases hq : planeProj p.1 ∈ V
  swap
  · exact (still ((h.rest p.2 htI p.1 hq).1 hpS) fun s hs =>
      (h.rest s hs p.1 hq).2 ((h.rest p.2 htI p.1 hq).1 hpS)).elim
  by_cases hA : planeProj p.1 ∈ closure (planeProj '' K.carrier \ V)
  · -- the link comes to the place from outside
    obtain ⟨u, hu, hutend⟩ := mem_closure_iff_seq_limit.1 hA
    choose x hx hxu using fun n => (hu n).1
    obtain ⟨x', hx', φ, hφ, htend⟩ := K.isCompact_carrier.tendsto_subseq hx
    have hproj : planeProj x' = planeProj p.1 :=
      tendsto_nhds_unique ((SphereLoops.continuous_planeProj.tendsto x').comp htend)
        (by simpa [Function.comp_def, hxu] using hutend.comp hφ.tendsto_atTop)
    have hall : ∀ s ∈ Icc (0 : ℝ) 1, (x', s) ∈ S.carrier := by
      intro s hs
      refine mem_of_mem_inter_left (S.isCompact'.isClosed.mem_of_tendsto
        (htend.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun n => ⟨?_, hs.1, hs.2⟩))
      exact (h.rest s hs (x (φ n)) (by rw [hxu]; exact (hu _).2)).2 (hx _)
    have e : x' = p.1 := congrArg Prod.fst (h.eq_of_planeProj_eq
      (p := p) (q := (x', p.2)) hp.1 ⟨hall _ htI, htI.1, htI.2⟩ hq rfl hproj)
    exact (still (e ▸ hx') (e ▸ hall)).elim
  -- near the point the surface is over the set
  obtain ⟨W, φ, hφ, y, hy, rfl⟩ := S.exists_chart' p hpS
  have hyS : φ y ∈ S.surface := ⟨hpS, h01⟩
  have hnear : ∀ᶠ v in 𝓝 y, planeProj (φ v).1 ∈ V ∧ (φ v).1 2 = z₀ := by
    have hc : ContinuousAt φ y := (hφ.differentiableAt hy).continuousAt
    filter_upwards [hφ.isOpen.mem_nhds hy,
      ((SphereLoops.continuous_planeProj.comp continuous_fst).continuousAt.comp hc).eventually
        (isClosed_closure.isOpen_compl.mem_nhds hA),
      (continuous_snd.continuousAt.comp hc).eventually (Ioo_mem_nhds ht.1 ht.2)] with v hv hvA hvt
    have hvS := hφ.mapsTo hv
    have hvV : planeProj (φ v).1 ∈ V := by_contra fun hn => hvA (subset_closure
      ⟨mem_image_of_mem _ ((h.rest _ (Ioo_subset_Icc_self hvt) _ hn).1 hvS), hn⟩)
    exact ⟨hvV, h.height _ (Ioo_subset_Icc_self hvt) _ hvV hvS⟩
  -- so its horizontal plane covers a neighbourhood of the place
  let P : SpaceTime →L[ℝ] ℝ × ℝ :=
    (((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  have hd := (hφ.differentiableAt hy).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ φ y := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hy)
  let D := P.comp (fderiv ℝ φ y)
  have hz : (((EuclideanSpace.proj (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp (fderiv ℝ φ y)) = 0 :=
    (((EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp y hd).unique
      ((hasFDerivAt_const z₀ y).congr_of_eventuallyEq (hnear.mono fun v hv => hv.2))
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => hφ.injective_fderiv hy ?_
    rw [map_zero]
    have h2 : (fderiv ℝ φ y v).1 2 = 0 := DFunLike.congr_fun hz v
    have h3 : (fderiv ℝ φ y v).2 = 0 :=
      hp.2 _ ((S.tangentSpan_surface hφ hy hyS).ge ⟨v, rfl⟩)
    have h01' : (fderiv ℝ φ y v).1 0 = 0 ∧ (fderiv ℝ φ y v).1 1 = 0 := by
      simpa [D, P, Prod.ext_iff] using hv
    refine Prod.ext ?_ h3
    ext i
    fin_cases i
    exacts [h01'.1, h01'.2, h2]
  have hstrict : HasStrictFDerivAt (fun v => P (φ v))
      ((LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) y := by
    refine (P.hasStrictFDerivAt.comp y (hc.hasStrictFDerivAt (by simp))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => rfl
  exact mem_interior_iff_mem_nhds.2 (hstrict.map_nhds_eq_of_equiv ▸
    (hnear.mono fun v hv => hv.1 : ∀ᶠ v in 𝓝 y, P (φ v) ∈ V))

end IsFlatOver

namespace IsFlatMorse

variable (h : IsFlatMorse S V z₀)
include h

/-- The surface is not vertical at a critical point. -/
theorem noVertical {p : SpaceTime} (hp : S.toSlab.IsCriticalPoint p) :
    S.toSlab.HasNoVerticalTangent p := by
  intro v hv hv2 hv1
  have hev : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, q.1 2 = p.1 2 := by
    have hmem : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, planeProj q.1 ∈ V :=
      mem_nhdsWithin_of_mem_nhds
        (((SphereLoops.continuous_planeProj.comp continuous_fst).continuousAt.eventually
        (mem_interior_iff_mem_nhds.1 (h.critical p hp).1)))
    filter_upwards [hmem, self_mem_nhdsWithin] with q hq hqS
    exact (h.height q.2 ⟨hqS.2.1, hqS.2.2⟩ q.1 hq hqS.1).trans
      (h.height p.2 ⟨hp.1.2.1, hp.1.2.2⟩ p.1 (interior_subset (h.critical p hp).1) hp.1.1).symm
  have h2 : v.1 2 = 0 := tangentSpan_le_ker
    ((EuclideanSpace.proj (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt hev hv
  obtain ⟨h0, h1⟩ := Prod.mk.inj hv1
  refine Prod.ext ?_ hv2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

end IsFlatMorse

end FloerLinks.EventValues

end
