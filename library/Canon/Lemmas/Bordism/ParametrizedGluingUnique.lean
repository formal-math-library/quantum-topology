/-
Two extended surfaces obtained from one by gluing the same two circles are the same.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.ChartTransfer
import Canon.Lemmas.FurtherTheory.SMoveTorus.Orientation
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Gluings of extended surfaces are unique

A glued surface is covered by the surface and the discs of the circles which stay, and which
points of these coincide does not depend on the gluing.  So two gluings of the same circles are
homeomorphic.  The homeomorphism preserves orientation, as it does so on the dense set of points
inside the surface and inside the discs, and it carries one collapse to the other, hence the
Lagrangian subspaces to each other.

## Main results

* `Surface.homeomorphPreserves_of_forall_isOpen`: orientations may be read at a dense set of points.
* `BordismB.ParametrizedSurface.Gluing.exists_discHomeo`: gluings are unique.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Filter Metric Set
open BordismPresentation BordismPresentation.ModularFunctor

noncomputable section

namespace Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']

omit [IsManifold (𝓡 2) ∞ S] in
/-- An injective continuous map of an open set of the plane into a surface has open image. -/
private theorem isOpen_image_of_injOn {W : Set ℂ} (hW : IsOpen W) {ψ : ℂ → S}
    (hc : ContinuousOn ψ W) (hi : InjOn ψ W) : IsOpen (ψ '' W) := by
  have h := Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ) (F := EuclideanSpace ℝ (Fin 2))
    (by simp) continuous_id Function.injective_id (fun p : (⟨W, hW⟩ : TopologicalSpace.Opens ℂ) =>
      ⟨chartAt ℂ p, mem_chart_source ℂ p⟩)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩)
    (continuousOn_iff_continuous_domRestrict.1 hc) (injOn_iff_injective.1 hi)
  exact (range_domRestrict ψ W).subst h.isOpen_range

/-- A homeomorphism of surfaces preserves orientation if every nonempty open set contains a point
at which it carries some orientation-preserving map of the plane to one. -/
theorem homeomorphPreserves_of_forall_isOpen {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (hd : ∀ V : Set S, IsOpen V → V.Nonempty → ∃ (χ : ℂ → S) (U : Set ℂ) (w : ℂ), IsOpen U ∧
      w ∈ U ∧ ContinuousOn χ U ∧ InjOn χ U ∧ χ w ∈ V ∧ PreservesOrientationAt o χ w ∧
        PreservesOrientationAt o' (h ∘ χ) w) :
    o.HomeomorphPreserves o' h := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hopen : ∀ {χ : ℂ → S} {W : Set ℂ}, IsOpen W → ContinuousOn χ W → InjOn χ W →
      IsOpen (χ '' W) := fun hW hc hi =>
    isOpen_image_of_injOn hW hc hi
  refine homeomorphPreserves_of_forall_chart fun x => ?_
  obtain ⟨φ, U, z, hU, hz, hc, hi, rfl, hφ⟩ := exists_preservesOrientationAt o x
  refine ⟨φ, U, z, hU, hz, hc, hi, rfl, hφ, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  replace hc := hc.mono hball
  replace hi := hi.mono hball
  have hpre := (convex_ball z r).isPreconnected
  have hz' := mem_ball_self (x := z) hr
  obtain ⟨χ, W, w, hW, hw, hχc, hχi, ⟨v, hv, hvw⟩, hχ, hχ'⟩ :=
    hd _ (hopen isOpen_ball hc hi) ⟨φ z, z, hz', rfl⟩
  refine preservesOrientationAt_of_isPreconnected hE isOpen_ball (h.continuous.comp_continuousOn hc)
    (h.injective.comp_injOn hi) hpre Subset.rfl hv ?_ hz'
  exact FarTopology.ConformalBlocks.Skein.preservesOrientationAt_comp_of_chart hW hw hχc hχi
    (fun V hV hVo => hopen hVo (hχc.mono hV) (hχi.mono hV)) hχ hχ'
    (hc.continuousAt (isOpen_ball.mem_nhds hv)) hvw
    (preservesOrientationAt_of_isPreconnected hE isOpen_ball hc hi hpre Subset.rfl hz' hφ hv)

end Surface

namespace BordismB.ParametrizedSurface

variable {S T T' : ParametrizedSurface} {a b : S.index}

private theorem openBody_subset (S : ParametrizedSurface) : S.openBody ⊆ S.body :=
  compl_subset_compl.2 (iUnion_mono fun _ => image_mono ball_subset_closedBall)

/-- The inside of the surface is open. -/
private theorem isOpen_openBody (S : ParametrizedSurface) : IsOpen S.openBody :=
  (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc i)).isClosed
      ).isOpen_compl

/-- A point of a disc is the image of one parameter of one disc. -/
private theorem disc_eq_disc_imp {i j : S.index} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : S.disc i z = S.disc j w) : i = j ∧ z = w := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, S.injOn_disc i hz hw h⟩
  · exact absurd h ((S.disjoint_disc hij).ne_of_mem (mem_image_of_mem _ hz) (mem_image_of_mem _ hw))

/-- The circles, and no other points of the discs, lie on the surface. -/
private theorem disc_mem_body_iff (i : S.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    S.disc i z ∈ S.body ↔ z ∈ sphere (0 : ℂ) 1 := by
  refine ⟨fun h => ?_, fun hz' h => ?_⟩
  · rw [← ball_union_sphere] at hz
    exact hz.resolve_left fun hb => h (mem_iUnion.2 ⟨i, mem_image_of_mem _ hb⟩)
  · obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := disc_eq_disc_imp (ball_subset_closedBall hw) hz e
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz')

/-- Near each boundary circle there are points inside the surface. -/
theorem disc_mem_closure_openBody (S : ParametrizedSurface) (i : S.index) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : S.disc i w ∈ closure S.openBody := by
  by_contra hcl
  -- otherwise an open set around the point lies in the disc and goes onto an open set of the plane
  have hd : Topology.IsInducing fun z : closedBall (0 : ℂ) 1 => S.disc i z :=
    ((continuousOn_iff_continuous_domRestrict.1 (S.continuousOn_disc i)).isClosedEmbedding
      (injOn_iff_injective.1 (S.injOn_disc i))).isInducing
  let V : TopologicalSpace.Opens S.surface.carrier :=
    ⟨(closure S.openBody)ᶜ ∩ (⋃ j : ({i}ᶜ : Set S.index), S.disc j '' closedBall 0 1)ᶜ,
      isClosed_closure.isOpen_compl.inter (isClosed_iUnion_of_finite fun j : ({i}ᶜ : Set S.index) =>
        ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc j)).isClosed
          ).isOpen_compl⟩
  have hV : ∀ y : V, ∃ z : closedBall (0 : ℂ) 1, S.disc i z = y := by
    rintro ⟨y, hy, hy'⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hy (subset_closure h))
    obtain rfl : j = i := by_contra fun hj => hy' (mem_iUnion.2 ⟨⟨j, hj⟩, z, hz, rfl⟩)
    exact ⟨⟨z, hz⟩, rfl⟩
  choose g hg using hV
  have hgc : Continuous g := hd.continuous_iff.2 <| by
    simpa [Function.comp_def, hg] using continuous_subtype_val
  have hgi : Function.Injective g := fun y y' h => Subtype.ext (by rw [← hg y, ← hg y', h])
  have hop := (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
    (F := ℂ) (by simp) continuous_id Function.injective_id
    (fun p : V => ⟨chartAt _ p, mem_chart_source _ p⟩)
    (fun q => ⟨chartAt ℂ q, mem_chart_source ℂ q⟩) (continuous_subtype_val.comp hgc)
    (Subtype.val_injective.comp hgi)).isOpen_range
  have hwV : S.disc i w ∈ V := ⟨hcl, fun h => by
    obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h
    exact j.2 (disc_eq_disc_imp hz (sphere_subset_closedBall hw) e).1⟩
  have hgw : (g ⟨_, hwV⟩ : ℂ) = w :=
    S.injOn_disc i (g _).2 (sphere_subset_closedBall hw) (hg ⟨_, hwV⟩)
  have hint := interior_maximal (range_subset_iff.2 fun y => (g y).2) hop ⟨⟨_, hwV⟩, hgw⟩
  rw [interior_closedBall _ one_ne_zero] at hint
  exact (mem_ball_zero_iff.1 hint).ne (mem_sphere_zero_iff_norm.1 hw)

namespace Gluing

/-- Every nonempty open set of the glued surface contains a point which comes from the inside of
the surface, or one inside a disc. -/
theorem exists_mem_isOpen (G : Gluing S a b T) {V : Set T.surface.carrier} (hV : IsOpen V)
    (hne : V.Nonempty) :
    (∃ s ∈ S.openBody, G.toFun s ∈ V) ∨ ∃ j, ∃ z ∈ ball (0 : ℂ) 1, T.disc j z ∈ V := by
  obtain ⟨y, hy⟩ := hne
  by_cases hyb : y ∈ T.body
  swap
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hyb)
    exact Or.inr ⟨j, z, hz, hy⟩
  obtain ⟨x, hx, rfl⟩ := G.image_body.ge hyb
  refine Or.inl ?_
  have hcl : x ∈ closure S.openBody := by
    by_cases hxo : x ∈ S.openBody
    · exact subset_closure hxo
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hxo)
      exact S.disc_mem_closure_openBody i ((disc_mem_body_iff i hw).1 hx)
  obtain ⟨s, hs, hsV⟩ := mem_closure_iff_nhdsWithin_neBot.1 hcl |>.nonempty_of_mem
    (inter_mem self_mem_nhdsWithin (nhdsWithin_mono x (openBody_subset S)
      ((G.continuousOn_toFun x hx).preimage_mem_nhdsWithin (hV.mem_nhds hy))))
  exact ⟨s, hs, hsV⟩

/-- The surface and the discs of the circles which stay cover the glued surface; which of their
points coincide does not depend on the gluing. -/
theorem exists_cover (G : Gluing S a b T) :
    ∃ τ : ({a, b}ᶜ : Set S.index) ≃ T.index, (∀ j, G.keep (τ j) = j) ∧
      ∃ p : S.body ⊕ (Σ _ : ({a, b}ᶜ : Set S.index), closedBall (0 : ℂ) 1) → T.surface.carrier,
        Continuous p ∧ Function.Surjective p ∧ (∀ x, p (.inl x) = G.toFun x) ∧
        (∀ j z, p (.inr ⟨j, z⟩) = T.disc (τ j) z) ∧
        ∀ k l, p k = p l ↔
          let q := Sum.elim Subtype.val fun u => S.disc u.1 u.2.1
          q k = q l ∨ S.Seam a b (q k) (q l) ∨ S.Seam a b (q l) (q k) := by
  let τ : ({a, b}ᶜ : Set S.index) ≃ T.index :=
    ((_root_.Equiv.ofInjective G.keep G.injective_keep).trans
      (_root_.Equiv.setCongr G.range_keep)).symm
  have hτ : ∀ j, G.keep (τ j) = j := fun j => by
    obtain ⟨i, rfl⟩ := τ.symm.surjective j
    rw [τ.apply_symm_apply]
    rfl
  have hseam : ∀ (j : ({a, b}ᶜ : Set S.index)) (z : closedBall (0 : ℂ) 1) (x : S.surface.carrier),
      ¬ S.Seam a b x (S.disc j z) ∧ ¬ S.Seam a b (S.disc j z) x := by
    refine fun j z x => ⟨fun ⟨w, hw, _, e⟩ => j.2 (Or.inr ?_), fun ⟨w, hw, e, _⟩ => j.2 (Or.inl ?_)⟩
    · exact (disc_eq_disc_imp z.2 (by simpa using sphere_subset_closedBall hw) e).1
    · exact (disc_eq_disc_imp z.2 (sphere_subset_closedBall hw) e).1
  have hmix : ∀ (x : S.body) (j : ({a, b}ᶜ : Set S.index)) (z : closedBall (0 : ℂ) 1),
      G.toFun x = T.disc (τ j) z ↔ x.1 = S.disc j z := by
    intro x j z
    have key : z.1 ∈ sphere (0 : ℂ) 1 → (G.toFun x = T.disc (τ j) z ↔ x.1 = S.disc j z) :=
      fun hz => by
        rw [← G.toFun_disc _ _ hz, hτ, G.toFun_eq_iff _ x.2 _ ((disc_mem_body_iff _ z.2).2 hz)]
        simp only [(hseam j z x).1, (hseam j z x).2, or_false]
    constructor
    · intro h
      exact (key ((disc_mem_body_iff _ z.2).1
        (h ▸ G.image_body.le (mem_image_of_mem _ x.2)))).1 h
    · intro h
      exact (key ((disc_mem_body_iff _ z.2).1 (h ▸ x.2))).2 h
  refine ⟨τ, hτ, Sum.elim (fun x => G.toFun x) fun u => T.disc (τ u.1) u.2, ?_, fun y => ?_,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 G.continuousOn_toFun).sumElim
      (continuous_sigma fun j =>
        continuousOn_iff_continuous_domRestrict.1 (T.continuousOn_disc (τ j)))
  · by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
      exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      exact ⟨.inr ⟨τ.symm j, z, ball_subset_closedBall hz⟩, by simp⟩
  · rintro (x | ⟨j, z⟩) (y | ⟨k, w⟩)
    · exact G.toFun_eq_iff x x.2 y y.2
    · simpa [(hseam k w x).1, (hseam k w x).2] using hmix x k w
    · simpa [(hseam j z y).1, (hseam j z y).2, eq_comm] using hmix y j z
    · simp only [Sum.elim_inr, (hseam k w _).1, (hseam j z _).1, or_false]
      constructor
      · intro e
        obtain ⟨h1, h2⟩ := disc_eq_disc_imp z.2 w.2 e
        rw [τ.injective h1, h2]
      · intro e
        obtain ⟨h1, h2⟩ := disc_eq_disc_imp z.2 w.2 e
        rw [Subtype.ext h1, h2]

/-- **Gluings are unique**: two surfaces obtained from one by gluing the same two circles are
carried to each other by a homeomorphism which respects orientations and discs, the gluing maps,
the collapses and the Lagrangian subspaces. -/
theorem exists_discHomeo (G : Gluing S a b T) (G' : Gluing S a b T') :
    ∃ (σ : T.index ≃ T'.index) (h : DiscHomeo σ), (∀ j, G'.keep (σ j) = G.keep j) ∧
      (∀ x ∈ S.body, h.1 (G.toFun x) = G'.toFun x) ∧
      (∀ y, G'.collapse (h.1 y) = G.collapse y) ∧
      T.lagrangian = T'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (h.1 : C(T.surface.carrier, T'.surface.carrier))) := by
  obtain ⟨τ, hτ, p, hp, hps, hpl, hpr, hpi⟩ := G.exists_cover
  obtain ⟨τ', hτ', p', hp', hps', hpl', hpr', hpi'⟩ := G'.exists_cover
  have hopen : IsOpen (⋃ i, S.disc i '' ball (0 : ℂ) 1) := isOpen_iUnion fun i =>
    Surface.isOpen_image_of_injOn isOpen_ball
      ((S.continuousOn_disc i).mono ball_subset_closedBall)
      ((S.injOn_disc i).mono ball_subset_closedBall)
  have : CompactSpace S.body := isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hq : Topology.IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hps
  -- the homeomorphism
  have hlift : ∀ k l, (⟨p, hp⟩ : C(_, _)) k = (⟨p, hp⟩ : C(_, _)) l →
      (⟨p', hp'⟩ : C(_, _)) k = (⟨p', hp'⟩ : C(_, _)) l := fun k l e =>
    (hpi' k l).2 ((hpi k l).1 e)
  let f : C(T.surface.carrier, T'.surface.carrier) :=
    Topology.IsQuotientMap.lift (f := ⟨p, hp⟩) hq ⟨p', hp'⟩ hlift
  have hf : ∀ k, f (p k) = p' k := fun k =>
    DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := ⟨p, hp⟩) hq ⟨p', hp'⟩ hlift) k
  have hfb : Function.Bijective f := by
    refine ⟨fun y y' e => ?_, fun y => ?_⟩
    · obtain ⟨k, rfl⟩ := hps y
      obtain ⟨l, rfl⟩ := hps y'
      rw [hf, hf] at e
      exact (hpi k l).2 ((hpi' k l).1 e)
    · obtain ⟨k, rfl⟩ := hps' y
      exact ⟨p k, hf k⟩
  let h : T.surface.carrier ≃ₜ T'.surface.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective f hfb) f.continuous
  let σ : T.index ≃ T'.index := τ.symm.trans τ'
  have hσ : ∀ j, G'.keep (σ j) = G.keep j := fun j => by
    obtain ⟨i, rfl⟩ := τ.surjective j
    simp [σ, hτ, hτ']
  have hbody : ∀ x ∈ S.body, h (G.toFun x) = G'.toFun x := fun x hx => by
    have e := hf (.inl ⟨x, hx⟩)
    rwa [hpl, hpl'] at e
  have hdisc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, h (T.disc j z) = T'.disc (σ j) z := fun j z hz => by
    obtain ⟨i, rfl⟩ := τ.surjective j
    have e := hf (.inr ⟨i, z, hz⟩)
    rw [hpr, hpr'] at e
    rw [show σ (τ i) = τ' i from congrArg τ' (τ.symm_apply_apply i)]
    exact e
  have hcollapse : ∀ y, G'.collapse (h y) = G.collapse y := fun y => by
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
      rw [hbody x hx, G.collapse_toFun x hx, G'.collapse_toFun x hx]
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      replace hz := ball_subset_closedBall hz
      rw [hdisc j z hz, G.collapse_disc j z hz, G'.collapse_disc (σ j) z hz, hσ]
  refine ⟨σ, ⟨h, Surface.homeomorphPreserves_of_forall_isOpen fun V hV hne => ?_, hdisc⟩, hσ,
    hbody, hcollapse, ?_⟩
  · rcases G.exists_mem_isOpen hV hne with ⟨s, hs, hsV⟩ | ⟨j, z, hz, hzV⟩
    · obtain ⟨ψ, U, z, hU, hz, hc, hi, rfl, hψ⟩ :=
        exists_preservesOrientationAt S.surface.orientation s
      have hW : IsOpen (U ∩ ψ ⁻¹' S.openBody) := hc.isOpen_inter_preimage hU (isOpen_openBody S)
      have hψc : ContinuousAt ψ z := hc.continuousAt (hU.mem_nhds hz)
      refine ⟨G.toFun ∘ ψ, U ∩ ψ ⁻¹' S.openBody, z, hW, ⟨hz, hs⟩,
        G.continuousOn_toFun.comp (hc.mono inter_subset_left) fun w hw =>
          (openBody_subset S) hw.2, ?_, hsV,
        G.preserves ψ z hs hψc hψ, (G'.preserves ψ z hs hψc hψ).congr ?_⟩
      · intro u hu v hv e
        have hseam : ∀ {c d : S.index} {p q : S.surface.carrier}, p ∈ S.openBody →
            ¬ S.Seam c d p q := fun hp ⟨w, hw, e, _⟩ =>
          hp (mem_iUnion.2 ⟨_, w, sphere_subset_closedBall hw, e.symm⟩)
        rcases (G.toFun_eq_iff _ ((openBody_subset S) hu.2) _ ((openBody_subset S) hv.2)).1 e
          with e | e | e
        · exact hi hu.1 hv.1 e
        · exact absurd e (hseam hu.2)
        · exact absurd e (hseam hv.2)
      · filter_upwards [hW.mem_nhds ⟨hz, hs⟩] with w hw
        exact (hbody _ ((openBody_subset S) hw.2)).symm
    · refine ⟨T.disc j, ball 0 1, z, isOpen_ball, hz,
        (T.continuousOn_disc j).mono ball_subset_closedBall,
        (T.injOn_disc j).mono ball_subset_closedBall, hzV, T.preserves_disc j z hz,
        (T'.preserves_disc (σ j) z hz).congr ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hdisc j w (ball_subset_closedBall hw)).symm
  · have e : G.collapse = G'.collapse.comp (h : C(T.surface.carrier, T'.surface.carrier)) :=
      ContinuousMap.ext fun y => (hcollapse y).symm
    rw [G.lagrangian_eq, G'.lagrangian_eq, e, singularCohomologyB.map_comp, Submodule.map_comp]

end Gluing

end BordismB.ParametrizedSurface

end
