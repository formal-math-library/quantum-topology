/-
A band to compress along, beside a projective marked point.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.DGGPR.Proofs.Spanning.Compression.Level.FramedBand
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# A band beside a marked point

A component of a decorated surface that is not simply connected and has a marked point contains a
band that separates no component, with the point half a unit away from the core, its framing
pointing away from the core, and no other marked point.

## Main results

* `DGGPR.Spanning.exists_compressionBand`.
-/

open scoped Manifold ContDiff Real
open Set Function Topology TopologicalSpace

noncomputable section

universe u

namespace DGGPR.Spanning

/-- An isotopy inside a set keeps it, so carries sets that do not cut it to such sets. -/
private lemma isPreconnected_diff_image {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {U A : Set F} {h : F → F}
    (hh : Canon.IsIsotopicToIdIn (𝓡 2) U h) (hA : IsPreconnected (U \ A)) :
    IsPreconnected (U \ h '' A) := by
  have hU : h '' U = U := hh.mapsTo.image_subset.antisymm fun y hy => by
    obtain ⟨x, rfl⟩ := hh.bijective.2 y
    by_cases hx : x ∈ U
    · exact mem_image_of_mem h hx
    · exact absurd ((hh.apply_of_notMem hx) ▸ hy) hx
  conv => arg 1; arg 1; rw [← hU]
  rw [← image_sdiff hh.bijective.1]
  exact hA.image _ hh.contMDiff.continuous.continuousOn

variable {C : Type u} {S : DecoratedSurface C}

/-- **A band to compress along**, beside a marked point of a component that is not simply
connected. -/
theorem exists_compressionBand {x : S.surface.carrier} {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) (hpx : p.pt ∈ connectedComponent x)
    (hx : ¬ SimplyConnectedSpace ↥(connectedComponent x)) :
    ∃ e : ℝ × ℝ → S.surface.carrier, Canon.IsAnnularBand (𝓡 2) e ∧ e (0, 1 / 2) = p.pt ∧
      (∃ c > (0 : ℝ),
        p.vec = c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 1 / 2) ((0 : ℝ), (1 : ℝ))) ∧
      (∀ q ∈ S.marks, q ≠ p → q.pt ∉ range e) ∧
      ∀ y, IsPreconnected (connectedComponent y \ range fun t => e (t, 0)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  set K : Set S.surface.carrier := connectedComponent x
  set F : Set S.surface.carrier := MarkedPoint.pt '' S.marks
  have hF : F.Finite := S.finite_marks.image _
  have hKo : IsOpen K := isOpen_connectedComponent
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]; simp
  -- a band that does not separate the component
  let U : Opens S.surface.carrier := ⟨K, hKo⟩
  let X : Canon.ClosedOrientedManifold 2 := S.surface.toOther.part U isClosed_connectedComponent
  have : ConnectedSpace X.carrier :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨b₀, hb₀, hb₀s⟩ := X.exists_nonseparating_band hx
  let b : ℝ × ℝ → S.surface.carrier := Subtype.val ∘ b₀
  have hb : Canon.IsAnnularBand (𝓡 2) b :=
    { contMDiff := contMDiff_subtype_val.comp hb₀.contMDiff
      periodic := fun t s => congrArg Subtype.val (hb₀.periodic t s)
      injective_mod := fun z w h => hb₀.injective_mod z w (Subtype.val_injective h)
      bijective_mfderiv := fun z => by
        have hd' := (U.isLocalDiffeomorph_val (I := 𝓡 2) (n := (∞ : ℕ∞ω)) (b₀ z))
        rw [mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          (hb₀.contMDiff.mdifferentiableAt (by simp))]
        exact (Canon.bijective_differential hd' (by simp)).comp (hb₀.bijective_mfderiv z) }
  have hbK : range b ⊆ K := range_subset_iff.2 fun z => (b₀ z).2
  have hbs : IsPreconnected (K \ (hb.parallel 0).range) := by
    have himg : Subtype.val '' (range fun t : ℝ => b₀ (t, 0))ᶜ = K \ (hb.parallel 0).range := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨hzy ▸ z.2, fun ⟨t, ht⟩ => hz ⟨t, Subtype.ext (ht.trans hzy.symm)⟩⟩
      · exact ⟨⟨y, hy.1⟩, fun ⟨t, ht⟩ => hy.2 ⟨t, congrArg Subtype.val ht⟩, rfl⟩
    exact himg ▸ hb₀s.image (Subtype.val : X.carrier → S.surface.carrier)
      continuous_subtype_val.continuousOn
  -- a parallel off the points, and a band about it
  obtain ⟨s, hs⟩ := (hF.image (Canon.bandHeight b)).infinite_compl.nonempty
  have hsF : Disjoint (hb.parallel s).range F := disjoint_left.2 fun y hy hyF =>
    hs ⟨y, hyF, (hb.mem_range_parallel_iff.1 hy).2⟩
  obtain ⟨h, hh, hmove⟩ :=
    Canon.exists_isIsotopicToIdIn_parallel S.surface.toOther.orientation hKo hb hbK 0 s
  have hss : IsPreconnected (K \ (hb.parallel s).range) := by
    have himg : h '' (hb.parallel 0).range = (hb.parallel s).range := by
      show h '' range (hb.parallel 0).toFun = range (hb.parallel s).toFun
      rw [← range_comp]
      exact congrArg range (funext hmove)
    exact himg ▸ isPreconnected_diff_image hh hbs
  obtain ⟨e₀, he₀, hcore₀, he₀r⟩ := (hb.parallel s).exists_band_subset
    S.surface.toOther.orientation (hKo.sdiff hF.isClosed)
    fun y hy => ⟨hbK (hb.mem_range_parallel_iff.1 hy).1, disjoint_left.1 hsF hy⟩
  -- the point is pushed into the band
  set V : Set S.surface.carrier := (K \ (hb.parallel s).range) \ (F \ {p.pt})
  have hVo : IsOpen V :=
    (hKo.sdiff (hb.parallel s).isCompact_range.isClosed).sdiff (hF.sdiff).isClosed
  have hVc : IsPreconnected V := Canon.isPreconnected_diff_finite hrank
    (hKo.sdiff (hb.parallel s).isCompact_range.isClosed) hss hF.sdiff
  have hpF : p.pt ∈ F := ⟨p, hp, rfl⟩
  have hpV : p.pt ∈ V :=
    ⟨⟨hpx, fun h' => disjoint_left.1 hsF h' hpF⟩, fun h' => h'.2 rfl⟩
  have hq : e₀ (0, 1 / 2) ∈ V := by
    have hq' := he₀r (mem_range_self ((0 : ℝ), (1 / 2 : ℝ)))
    refine ⟨⟨hq'.1, ?_⟩, fun h' => hq'.2 h'.1⟩
    rintro ⟨t, ht⟩
    have := (he₀.injective_mod (t, 0) (0, 1 / 2) ((hcore₀ t).trans ht)).1
    norm_num at this
  obtain ⟨g, hg, hgq⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 2) hVo hVc hq hpV
  obtain ⟨D, hD⟩ := hg.exists_diffeomorph
  set e : ℝ × ℝ → S.surface.carrier := fun z => g (e₀ z)
  have he : Canon.IsAnnularBand (𝓡 2) e :=
    he₀.comp_leftInvOn isOpen_univ isOpen_univ (subset_univ _) hg.contMDiff.contMDiffOn
      D.symm.contMDiff.contMDiffOn (mapsTo_univ _ _) fun y _ => by
        rw [← hD]; exact D.symm_apply_apply y
  have heK : range e ⊆ K := range_subset_iff.2 fun z => by
    by_cases hz : e₀ z ∈ V
    · exact (hg.mapsTo hz).1.1
    · show g (e₀ z) ∈ K
      rw [hg.apply_of_notMem hz]
      exact (he₀r (mem_range_self z)).1
  have he0 : ∀ t, e (t, 0) = (hb.parallel s) t := fun t => by
    show g (e₀ (t, 0)) = _
    rw [hcore₀, hg.apply_of_notMem fun hV => hV.1.2 ⟨t, rfl⟩]
  have hep : e (0, 1 / 2) = p.pt := hgq
  have heF : ∀ z, e z ∈ F → e z = p.pt := fun z hz => by
    by_contra hzp
    have hfix : g (e z) = e z := hg.apply_of_notMem fun hV => hV.2 ⟨hz, hzp⟩
    exact (he₀r (mem_range_self z)).2 (hg.bijective.1 hfix ▸ hz)
  -- the band is turned
  obtain ⟨v, hv'⟩ := (he.bijective_mfderiv ((0 : ℝ), (1 / 2 : ℝ))).2 (hep ▸ p.vec)
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e ((0 : ℝ), (1 / 2 : ℝ)) v =
      (p.vec : EuclideanSpace ℝ (Fin 2)) := by
    rw [hv']
    grind
  have hv0 : v ≠ 0 := fun h0 => p.vec_ne_zero (hv.symm.trans (by rw [h0]; exact map_zero _))
  obtain ⟨ψ, r, l, hl, hψ, hψ0, hψp, hψd⟩ := exists_planeMove (v := (v : ℝ × ℝ)) hv0
  refine ⟨e ∘ ψ, isAnnularBand_comp_planeMove he ψ hψ, by rw [comp_apply, hψp, hep],
    ⟨l⁻¹, inv_pos.2 hl, ?_⟩, fun q hq hqp ⟨z, hz⟩ => hqp ?_, fun y => ?_⟩
  · have hc := mfderiv_comp ((0 : ℝ), (1 / 2 : ℝ)) (f := ψ) (g := e)
      (he.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) _)
    have h' := congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) hc
    simp only [mfderiv_eq_fderiv] at h'
    have hpt : ∀ (z : ℝ × ℝ), z = ((0 : ℝ), (1 / 2 : ℝ)) → ∀ w : ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e z w : EuclideanSpace ℝ (Fin 2)) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e ((0 : ℝ), (1 / 2 : ℝ)) w := by
      rintro z rfl w
      rfl
    refine Eq.symm ?_
    show l⁻¹ • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ ψ) ((0 : ℝ), (1 / 2 : ℝ)) ((0 : ℝ), (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [h']
    refine Eq.trans (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => l⁻¹ • w)
      ((hpt _ hψp _).trans ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e
        ((0 : ℝ), (1 / 2 : ℝ))) hψd).trans (map_smul _ l v)))) ?_
    show l⁻¹ • l • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e ((0 : ℝ), (1 / 2 : ℝ)) v :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    exact hv
  · have hz' : e (ψ z) = q.pt := hz
    exact S.injOn_pt hq hp (hz'.symm.trans (heF (ψ z) ⟨q, hq, hz'.symm⟩))
  · have hcore : (range fun t => (e ∘ ψ) (t, 0)) = range fun t => e (t, r) :=
      congrArg range (funext fun t => congrArg e (hψ0 t))
    rw [hcore]
    obtain ⟨k, hk, hk'⟩ :=
      Canon.exists_isIsotopicToIdIn_parallel S.surface.toOther.orientation hKo he heK 0 r
    have hK : (range fun t => e (t, r)) = k '' (hb.parallel s).range := by
      show (range fun t => e (t, r)) = k '' range (hb.parallel s).toFun
      rw [← range_comp]
      refine congrArg range (funext fun t => ?_)
      exact (hk' t).symm.trans (congrArg k (he0 t))
    by_cases hy : y ∈ connectedComponent x
    · rw [← connectedComponent_eq hy, hK]
      exact isPreconnected_diff_image hk hss
    · rw [sdiff_eq_left.2 ((disjoint_left (t := range fun t => e (t, r))).2 fun z hz ⟨t, ht⟩ =>
        hy ?_)]
      · exact isPreconnected_connectedComponent
      · have hzK : z ∈ connectedComponent x := heK ⟨(t, r), ht⟩
        rw [connectedComponent_eq hzK, ← connectedComponent_eq hz]
        exact mem_connectedComponent

end DGGPR.Spanning

end
