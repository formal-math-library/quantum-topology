/-
Finitely many disjoint discs in corresponding components of surfaces correspond.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscPairs
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# Homogeneity of finite families of discs

Two finite families of disjoint smooth planes in closed oriented surfaces, with centres in
components which correspond under an orientation-preserving diffeomorphism, are carried to each
other on the closed unit discs by such a diffeomorphism, once each plane of the second family has
been reflected if the signs differ.

## Main results

* `BordismPresentation.Generation.exists_diffeomorph_eqOn_finset_discs`: in one surface, for
  positive planes.
* `BordismPresentation.Generation.exists_diffeomorph_eqOn_discs_reflect`: between two surfaces.
-/

open Set Function Metric BordismB Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Generation

variable {ι : Type*}

section OneSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

omit [IsManifold (𝓡 2) ∞ S] in
/-- A component stays preconnected off finitely many closed discs of disjoint planes. -/
theorem isPreconnected_component_diff_discs (t : Finset ι) {d : ι → EuclideanSpace ℝ (Fin 2) → S}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hinj : ∀ i, Injective (d i))
    (hdisj : Pairwise (Disjoint on fun i => range (d i))) (x : S) :
    IsOpen (connectedComponent x \ ⋃ i ∈ t, d i '' closedBall 0 1) ∧
      IsPreconnected (connectedComponent x \ ⋃ i ∈ t, d i '' closedBall 0 1) := by
  classical
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  induction t using Finset.induction_on with
  | empty => simpa using ⟨isOpen_connectedComponent, isPreconnected_connectedComponent⟩
  | insert i t hi ih =>
    set A := connectedComponent x \ ⋃ j ∈ t, d j '' closedBall 0 1 with hA
    have he : connectedComponent x \ ⋃ j ∈ insert i t, d j '' closedBall 0 1 =
        A \ d i '' closedBall 0 1 := by
      rw [Finset.set_biUnion_insert, hA, sdiff_sdiff, union_comm]
    rw [he]
    have hB : IsClosed (d i '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image (hd i).contMDiff.continuous).isClosed
    refine ⟨ih.1.sdiff hB, ?_⟩
    by_cases h : d i 0 ∈ connectedComponent x
    · refine Virtual.isPreconnected_diff_disc ih.2 ih.1 (hd i).contMDiff.continuous (hinj i)
        (hd i).isOpenMap one_lt_two ?_
      rintro _ ⟨v, -, rfl⟩
      refine ⟨connectedComponent_eq h ▸ (isPreconnected_range
        (hd i).contMDiff.continuous).subset_connectedComponent (mem_range_self 0)
          (mem_range_self v), fun hv => ?_⟩
      obtain ⟨j, hj, w, -, hw⟩ := mem_iUnion₂.1 hv
      exact disjoint_left.1 (hdisj (show j ≠ i from fun e => hi (e ▸ hj))) ⟨w, rfl⟩
        ⟨v, hw.symm⟩
    · rw [sdiff_eq_left.2 (disjoint_right.2 ?_)]
      · exact ih.2
      rintro _ ⟨v, -, rfl⟩ hv
      exact h (connectedComponent_eq hv.1 ▸ (isPreconnected_range
        (hd i).contMDiff.continuous).subset_connectedComponent (mem_range_self v)
          (mem_range_self 0))

/-- **Homogeneity of finite families of discs.**  Two families of disjoint positive planes of a
surface, with corresponding centres in one component, correspond on the closed unit discs of any
finitely many of them under a diffeomorphism which preserves every orientation and every
component. -/
theorem exists_diffeomorph_eqOn_finset_discs (o : Manifold.Orientation (𝓡 2) S) (t : Finset ι)
    {d d' : ι → EuclideanSpace ℝ (Fin 2) → S}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hinj : ∀ i, Injective (d i))
    (hdisj : Pairwise (Disjoint on fun i => range (d i)))
    (hdo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves o (d i))
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i)) (hinj' : ∀ i, Injective (d' i))
    (hdisj' : Pairwise (Disjoint on fun i => range (d' i)))
    (hdo' : ∀ i, (Manifold.Orientation.euclidean 2).Preserves o (d' i))
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (d i 0)) :
    ∃ g : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ o : Manifold.Orientation (𝓡 2) S, o.Preserves o g) ∧
      (∀ x, g x ∈ connectedComponent x) ∧
      ∀ i ∈ t, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (d i v) = d' i v := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 2) S ∞, fun o => Manifold.Orientation.Preserves.id o,
      fun x => mem_connectedComponent, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j t hj ih =>
    obtain ⟨g, hgo, hgc, hg⟩ := ih
    set V := connectedComponent (d j 0) \ ⋃ i ∈ t, d' i '' closedBall 0 1 with hV
    obtain ⟨hVo, hVp⟩ := isPreconnected_component_diff_discs t hd' hinj' hdisj' (d j 0)
    let e : EuclideanSpace ℝ (Fin 2) → S := g ∘ d j
    have he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun v =>
      (hd j v).comp (g := g) (hg := g.isLocalDiffeomorph _)
    have heo : (Manifold.Orientation.euclidean 2).Preserves o e :=
      (hgo o).comp (hdo j) (g.contMDiff.mdifferentiable (by simp))
        ((hd j).contMDiff.mdifferentiable (by simp))
    have hrange : ∀ {f : EuclideanSpace ℝ (Fin 2) → S}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f →
        f 0 ∈ connectedComponent (d j 0) → ∀ v, f v ∈ connectedComponent (d j 0) :=
      fun {f} hf hx v => connectedComponent_eq hx ▸
        (isPreconnected_range hf.contMDiff.continuous).subset_connectedComponent
          (mem_range_self 0) (mem_range_self v)
    obtain ⟨g', hg'o, ⟨K, -, hKV, hgK⟩, hg'⟩ :=
      Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o hVo hVp
        (fun x _ => BoundarylessManifold.isInteriorPoint) he (g.injective.comp (hinj j)) heo
        (fun v => ⟨hrange he (hgc _) v, fun hv => by
          obtain ⟨i, hi, w, hw, hwe⟩ := mem_iUnion₂.1 hv
          rw [← hg i hi w hw] at hwe
          exact disjoint_left.1 (hdisj (show i ≠ j from fun h => hj (h ▸ hi))) ⟨w, rfl⟩
            ⟨v, (g.injective hwe).symm⟩⟩)
        (hd' j) (hinj' j) (hdo' j)
        (fun v => ⟨hrange (hd' j) (hcomp j) v, fun hv => by
          obtain ⟨i, hi, w, -, hwe⟩ := mem_iUnion₂.1 hv
          exact disjoint_left.1 (hdisj' (show i ≠ j from fun h => hj (h ▸ hi))) ⟨w, rfl⟩
            ⟨v, hwe.symm⟩⟩)
    refine ⟨g.trans g', fun o => (hg'o o).comp (hgo o) (g'.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp)), fun x => ?_, fun i hi v hv => ?_⟩
    · show g' (g x) ∈ connectedComponent x
      by_cases hx : g x ∈ K
      · have hxK : g' (g x) ∈ K := by
          by_contra hn
          have := hgK _ hn
          exact hn ((g'.injective this).symm ▸ hx)
        rw [connectedComponent_eq (hgc x), connectedComponent_eq_iff_mem.2 (hKV hx).1]
        exact (hKV hxK).1
      · rw [hgK _ hx]
        exact hgc x
    · show g' (g (d i v)) = d' i v
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hg' v hv
      · rw [hg i hi v hv, hgK _ fun hK => (hKV hK).2 (mem_iUnion₂.2 ⟨i, hi, v, hv, rfl⟩)]

end OneSurface

variable {L L' : ClosedOrientedManifold 2}

/-- **Families of discs correspond.**  Two finite families of disjoint planes, with centres in
components which correspond under an orientation-preserving diffeomorphism, are carried to each
other on the closed unit discs by such a diffeomorphism, after reflecting some of the second. -/
theorem exists_diffeomorph_eqOn_discs_reflect [Finite ι]
    {d : ι → EuclideanSpace ℝ (Fin 2) → L.carrier} {d' : ι → EuclideanSpace ℝ (Fin 2) → L'.carrier}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hinj : Injective (uncurry d))
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i)) (hinj' : Injective (uncurry d'))
    (a : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (ha : L.orientation.Preserves L'.orientation a)
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (a (d i 0))) :
    ∃ (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier)
      (R : ι → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
      L.orientation.Preserves L'.orientation ψ ∧ (∀ x, ψ x ∈ connectedComponent (a x)) ∧
      (∀ i, R i = ContinuousLinearEquiv.refl ℝ _ ∨ R i = Canon.Cone.reflectPlane) ∧
      ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ψ (d i v) = d' i (R i v) := by
  classical
  let e : ι → EuclideanSpace ℝ (Fin 2) → L'.carrier := fun i => a ∘ d i
  have he : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e i) := fun i v =>
    (hd i v).comp (g := a) (hg := a.isLocalDiffeomorph _)
  -- each plane made positive
  let S : (EuclideanSpace ℝ (Fin 2) → L'.carrier) →
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun f =>
    if (Manifold.Orientation.euclidean 2).Preserves L'.orientation f then
      ContinuousLinearEquiv.refl ℝ _
    else Canon.Cone.reflectPlane
  have hS : ∀ {f}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f →
      (Manifold.Orientation.euclidean 2).Preserves L'.orientation (f ∘ S f) := fun {f} hf => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L'.orientation f
    · simp [S, h]
    · simpa [S, h] using
        (preserves_or_preserves_comp_reflectPlane L'.orientation hf).resolve_left h
  have hSn : ∀ f v, ‖S f v‖ = ‖v‖ := fun f v => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L'.orientation f <;>
      simp [S, h, norm_reflectPlane]
  have hSS : ∀ f v, S f (S f v) = v := fun f v => by
    by_cases h : (Manifold.Orientation.euclidean 2).Preserves L'.orientation f <;>
      simp [S, h, reflectPlane_reflectPlane]
  have hSl : ∀ {f}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f →
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (f ∘ S f) := fun {f} hf =>
    (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (S f).toDiffeomorph).2 hf
  have hpair : ∀ {d : ι → EuclideanSpace ℝ (Fin 2) → L'.carrier}, Injective (uncurry d) →
      (∀ i, Injective (d i ∘ S (d i))) ∧
        Pairwise (Disjoint on fun i => range (d i ∘ S (d i))) := fun {d} hd => by
    refine ⟨fun i v w h => (S (d i)).injective
      (Prod.ext_iff.1 (@hd (i, S (d i) v) (i, S (d i) w) h)).2, fun i j hij => ?_⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact hij (Prod.ext_iff.1 (@hd (j, S (d j) w) (i, S (d i) v) hw)).1.symm
  have hei : Injective (uncurry e) := fun p q h => hinj (a.injective h)
  cases nonempty_fintype ι
  obtain ⟨g, hgo, hgc, hg⟩ := exists_diffeomorph_eqOn_finset_discs L'.orientation Finset.univ
    (d := fun i => e i ∘ S (e i)) (d' := fun i => d' i ∘ S (d' i)) (fun i => hSl (he i))
    (hpair hei).1 (hpair hei).2 (fun i => hS (he i)) (fun i => hSl (hd' i)) (hpair hinj').1
    (hpair hinj').2 (fun i => hS (hd' i)) (fun i => by simpa [e] using hcomp i)
  refine ⟨a.trans g, fun i => (S (e i)).trans (S (d' i)),
    (hgo _).comp ha (g.contMDiff.mdifferentiable (by simp))
      (a.contMDiff.mdifferentiable (by simp)), fun x => hgc (a x), fun i => ?_, fun i v hv => ?_⟩
  · by_cases h : (Manifold.Orientation.euclidean 2).Preserves L'.orientation (e i) <;>
      by_cases h' : (Manifold.Orientation.euclidean 2).Preserves L'.orientation (d' i)
    all_goals simp only [S, if_pos, if_neg, h, h', not_false_eq_true]
    · exact .inl (by ext; rfl)
    · exact .inr (by ext; rfl)
    · exact .inr (by ext; rfl)
    · refine .inl (ContinuousLinearEquiv.ext (funext fun w => ?_))
      exact reflectPlane_reflectPlane w
  · have h := hg i (Finset.mem_univ i) (S (e i) v) (by
      rw [mem_closedBall_zero_iff, hSn]
      exact mem_closedBall_zero_iff.1 hv)
    simp only [comp_apply, hSS] at h
    exact h

end BordismPresentation.Generation
