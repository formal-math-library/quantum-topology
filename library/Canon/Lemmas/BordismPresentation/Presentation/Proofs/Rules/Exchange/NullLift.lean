/-
Lifts of null-homotopic circles to the top of a handle of index one.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Discs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Pushes
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SameCircleIsotopic

/-!
# Null-homotopic circles under a handle

A null-homotopic embedded circle of the incoming surface which misses the feet of a handle of
index one lifts to a null-homotopic circle or, when it runs around a foot, to the belt, as long as
its component holds at most one foot.

## Main results

* `BordismPresentation.Surgery.sameCircle_of_nullhomotopic`: null circles of one component.
* `BordismPresentation.Handle.IsHandlePieces.connectedComponent_inEnd`: components which miss
  the feet.
* `BordismPresentation.Handle.IsHandlePieces.nullhomotopic_or_sameCircle`: the lifts.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation

/-- A point in the connected component of another one is joined to it. -/
theorem joined_of_mem_connectedComponent {L : ClosedOrientedManifold 2} {x y : L.carrier}
    (h : y ∈ connectedComponent x) : Joined x y := by
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  rwa [← pathComponent_eq_connectedComponent] at h

/-- Null-homotopic circles of one component are the same circle. -/
theorem Surgery.sameCircle_of_nullhomotopic {L : ClosedOrientedManifold 2}
    {γ δ : C(Circle, L.carrier)} (hγ : γ.Nullhomotopic) (hδ : δ.Nullhomotopic)
    (h : δ 1 ∈ connectedComponent (γ 1)) : Surgery.SameCircle γ δ := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨c', hc'⟩ := hδ
  have hj : ∀ {f : C(Circle, L.carrier)} {z}, f.Homotopic (ContinuousMap.const Circle z) →
      Joined (f 1) z := fun {f z} ⟨G⟩ => ⟨(G.evalAt 1).cast rfl rfl⟩
  exact .inl (hc.trans (.trans (ContinuousMap.homotopic_const_iff.2
    (((hj hc).symm.trans (joined_of_mem_connectedComponent h)).trans (hj hc'))) hc'.symm))

namespace Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- The incoming end of a component without feet reaches no other component in the bordism. -/
theorem connectedComponent_inEnd {x y : L.carrier}
    (hy : W.inEnd y ∈ connectedComponent (W.inEnd x)) (hne : y ∉ connectedComponent x) :
    ∃ i, d i 0 ∈ connectedComponent x := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  by_contra hno
  push Not at hno
  set Q := connectedComponent x
  have hK : ∀ A : Set L.carrier, IsClosed A → IsClosed (e '' (A ×ˢ univ)) := fun A hA =>
    ((hA.isCompact.prod isCompact_univ).image H.cylinder.continuous).isClosed
  have hcompl : (e '' (Q ×ˢ univ))ᶜ = e '' (Qᶜ ×ˢ univ) ∪ range h := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · rcases (H.cover.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨p, rfl⟩ | hw'
      · exact .inl ⟨p, ⟨fun hp => hw ⟨p, ⟨hp, mem_univ _⟩, rfl⟩, mem_univ _⟩, rfl⟩
      · exact .inr hw'
    · rintro w hw ⟨p, ⟨hp, -⟩, rfl⟩
      rcases hw with ⟨q, ⟨hq, -⟩, he⟩ | ⟨q, hq⟩
      · exact hq (H.cylinder.injective he ▸ hp)
      · obtain ⟨i, -, hi⟩ := H.exists_foot hq.symm
        refine hno i ?_
        have hv : d i q.2 ∈ Q := by
          rw [show p.1 = d i q.2 from congrArg Prod.fst hi] at hp
          exact hp
        rw [show Q = connectedComponent (d i q.2) from connectedComponent_eq hv]
        exact (isPreconnected_range
          (H.disc.isLocalDiffeomorph i).contMDiff.continuous).subset_connectedComponent
            (mem_range_self _) (mem_range_self 0)
  have hclopen : IsClopen (e '' (Q ×ˢ univ)) := ⟨hK _ isClosed_connectedComponent,
    isClosed_compl_iff.1 (hcompl ▸ (hK _ isOpen_connectedComponent.isClosed_compl).union
      (isCompact_range H.continuous).isClosed)⟩
  obtain ⟨p, ⟨hp, -⟩, hpy⟩ := hclopen.connectedComponent_subset
    ⟨(x, 0), ⟨mem_connectedComponent, mem_univ _⟩, H.cylinder.apply_zero x⟩ hy
  rw [← H.cylinder.apply_zero] at hpy
  exact hne (H.cylinder.injective hpy ▸ hp :)

/-- A circle above the circle of radius `r ≥ 1` around a foot is the belt. -/
theorem sameCircle_of_radius {b c : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    (i : Bool) {r : ℝ} (hr : 1 ≤ r)
    (hc : ∀ u, W.outEnd (c u) =
      e (d i (r • (Surgery.discBoundary u : EuclideanSpace ℝ (Fin 2))), 1)) :
    Surgery.SameCircle c b := by
  let G : C(I × Circle, W.carrier) := ⟨fun p => e (d i ((1 + p.1 * (r - 1)) •
      (Surgery.discBoundary p.2 : EuclideanSpace ℝ (Fin 2))), 1),
    H.cylinder.continuous.comp (((H.disc.isLocalDiffeomorph i).contMDiff.continuous.comp
      ((by fun_prop : Continuous fun p : I × Circle => 1 + (p.1 : ℝ) * (r - 1)).smul
        ((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).comp
          continuous_snd))).prodMk continuous_const)⟩
  have hG : ∀ p, G p ∈ range W.outEnd := fun p => H.mem_range_outEnd_top fun j v hv he => by
    have e' := congrArg norm (Prod.ext_iff.1 (@H.disc.injective (j, v) (i, _) he)).2
    rw [norm_smul, show ‖(Surgery.discBoundary p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 from
      (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _), mul_one,
      Real.norm_of_nonneg (by nlinarith [p.1.2.1])] at e'
    nlinarith [p.1.2.1]
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  let c₁ : C(Circle, M.carrier) := ⟨fun u => o.symm ⟨G (0, u), hG _⟩,
    o.symm.continuous.comp ((G.continuous.comp (Continuous.prodMk_right 0)).subtype_mk _)⟩
  have hc₁ : ∀ u, W.outEnd (c₁ u) = G (0, u) := fun u => congrArg Subtype.val (o.apply_symm_apply _)
  refine (Surgery.SameCircle.symm (.inl (homotopic_of_outEnd G hG (fun u => (hc₁ u).symm)
    fun u => ?_))).trans (H.sameCircle_of_rim hb i fun u => (hc₁ u).trans ?_)
  · simp [G, hc]
  · simp [G]

/-- **Lifts of null circles.**  A null-homotopic embedded circle off the feet, in whose component
the foot `!j` does not lie while the foot `j` does, lifts to a null-homotopic circle or to the
belt. -/
theorem nullhomotopic_or_sameCircle {a : C(Circle, L.carrier)} (ha : IsEmbedding a)
    (han : a.Nullhomotopic) (hoff : ∀ u, a u ∉ feet d) {j : Bool}
    (hj : d j 0 ∈ connectedComponent (a 1)) (hno : d (!j) 0 ∉ connectedComponent (a 1))
    {b c : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    (hc : ∀ u, W.outEnd (c u) = e (a u, 1)) :
    c.Nullhomotopic ∨ Surgery.SameCircle c b := by
  -- the circle of radius two around the foot, isotopic to the given one
  let P : EuclideanSpace ℝ (Fin 2) → L.carrier := fun v => d j ((2 : ℝ) • v)
  have hdc : Continuous (d j) := (H.disc.isLocalDiffeomorph j).contMDiff.continuous
  have hPc : Continuous P := hdc.comp (continuous_const_smul _)
  have hPi : Injective P := fun v w hvw =>
    smul_right_injective _ (two_ne_zero' ℝ) (Prod.ext_iff.1 (@H.disc.injective (j, _) (j, _) hvw)).2
  have hPo : IsOpenMap P := (H.disc.isLocalDiffeomorph j).isOpenMap.comp
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenMap
  let c₀ : C(Circle, L.carrier) := ⟨fun u => P (Surgery.discBoundary u), hPc.comp
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val)⟩
  have hrim : Injective fun u => (Surgery.discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    fun u v huv => Subtype.ext (Complex.orthonormalBasisOneI.repr.injective huv)
  have hc₀n : c₀.Nullhomotopic := ⟨P 0, ⟨{
    toFun := fun p => P ((1 - (p.1 : ℝ)) • (Surgery.discBoundary p.2 : EuclideanSpace ℝ (Fin 2)))
    continuous_toFun := hPc.comp ((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul ((Complex.orthonormalBasisOneI.repr.continuous.comp
        continuous_subtype_val).comp continuous_snd))
    map_zero_left := fun u => by simp [c₀]
    map_one_left := fun u => by simp }⟩⟩
  have hcc : connectedComponent (a 1) = connectedComponent (d j 0) := connectedComponent_eq hj
  have hPcc : range P ⊆ connectedComponent (a 1) := hcc ▸
    (isPreconnected_range hPc).subset_connectedComponent ⟨0, by simp [P]⟩
  obtain ⟨K, hKc, hK0, -, hK⟩ := Surgery.isotopic_of_sameCircle ha
    ((c₀.continuous.isClosedEmbedding (hPi.comp hrim)).isEmbedding)
    (Surgery.sameCircle_of_nullhomotopic han hc₀n (hPcc (mem_range_self _)))
  set Θ := K 1
  have hc₀r : range c₀ = P '' sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun u => ⟨_, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)), rfl⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 hv))⟩, ?_⟩
    exact congrArg P (Complex.orthonormalBasisOneI.repr.apply_symm_apply v)
  have hΘa : ∀ u, ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, P v = Θ (a u) := fun u => by
    have : Θ (a u) ∈ P '' sphere 0 1 := hc₀r ▸ hK ▸ mem_image_of_mem Θ (mem_range_self u)
    exact this
  choose φ hφ hφa using hΘa
  have hPe : IsOpenEmbedding P := .of_continuous_injective_isOpenMap hPc hPi hPo
  have hφc : Continuous φ := hPe.isInducing.continuous_iff.2
    ((Θ.continuous.comp a.continuous).congr fun u => (hφa u).symm)
  -- the component is kept
  have hkeep : ∀ x ∈ connectedComponent (a 1), Θ.symm x ∈ connectedComponent (a 1) := by
    intro x hx
    have h1 : Θ (a 1) ∈ connectedComponent (a 1) :=
      (isPreconnected_range (f := fun t => K t (a 1))
        (hKc.comp (Continuous.prodMk_left (a 1)))).subset_connectedComponent
          ⟨0, by simp [hK0]⟩ ⟨1, rfl⟩
    have h2 := Θ.symm.continuous.image_connectedComponent_subset (Θ (a 1))
      ⟨x, connectedComponent_eq h1 ▸ hx, rfl⟩
    rwa [Θ.symm_apply_apply] at h2
  have hother : ∀ x ∈ connectedComponent (a 1), ∀ v, d (!j) v ≠ x := fun x hx v hv =>
    hno (connectedComponent_eq hx ▸ (isPreconnected_range
      (H.disc.isLocalDiffeomorph (!j)).contMDiff.continuous).subset_connectedComponent
        ⟨v, hv⟩ (mem_range_self 0))
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier := fun v => Θ (d j v)
  have hFc : Continuous F := Θ.continuous.comp (hdc.comp continuous_subtype_val)
  have hFi : Injective F := fun v w hvw =>
    Subtype.ext (Prod.ext_iff.1 (@H.disc.injective (j, _) (j, _) (Θ.injective hvw))).2
  have hFS : range F ⊆ (P '' sphere 0 1)ᶜ := by
    rintro _ ⟨v, rfl⟩ hv
    rw [← hc₀r, ← hK] at hv
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hv
    exact hoff u (mem_iUnion.2 ⟨j, v, v.2, (Θ.injective hu).symm⟩)
  have hclosed : IsClosed (P '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hPc).isClosed
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  rcases (isPreconnected_range hFc).subset_or_subset (hPo _ isOpen_ball) hclosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (image_mono ball_subset_closedBall hx))
      (fun x hx => by
        by_cases hx' : x ∈ P '' closedBall 0 1
        · obtain ⟨v, hv, rfl⟩ := hx'
          refine .inl ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun e =>
            hFS hx ⟨v, mem_sphere_zero_iff_norm.2 e, rfl⟩), rfl⟩
        · exact .inr hx') with hin | hout
  · -- the foot lies inside
    refine .inr ?_
    have hVp : IsPreconnected (P '' ball 0 1) :=
      (convex_ball _ _).isPreconnected.image P hPc.continuousOn
    obtain ⟨Q, dd, Kd, hQ, -, hQout, hdd, hddi, -, hKV, hddK, hQF⟩ :=
      Surgery.exists_family_smooth_plane hFc hFi (hPo _ isOpen_ball) hin
    obtain ⟨r, hr, hri, hr4, hr1⟩ :=
      Handle.exists_squash (EuclideanSpace ℝ (Fin 2)) (show (1 : ℝ) < 4 by norm_num)
    let m : EuclideanSpace ℝ (Fin 2) → L.carrier := fun v => d j (r v)
    have hm : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ m := fun v =>
      (hr v).comp (g := d j) (hg := H.disc.isLocalDiffeomorph j _)
    have hmi : Injective m := fun v w hvw =>
      hri (Prod.ext_iff.1 (@H.disc.injective (j, _) (j, _) hvw)).2
    have hmV : ∀ v, m v ∈ P '' ball 0 1 := fun v => ⟨(2⁻¹ : ℝ) • r v, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [hr4 v, norm_nonneg (r v)], by simp [P, m, smul_smul]⟩
    -- make both planes positive
    have hsign : ∀ p : EuclideanSpace ℝ (Fin 2) → L.carrier,
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ p →
        ∃ R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), (∀ v, ‖R v‖ = ‖v‖) ∧
          (Manifold.Orientation.euclidean 2).Preserves L.orientation (p ∘ R) := fun p hp => by
      rcases preserves_or_preserves_comp_reflectPlane L.orientation hp with h | h
      exacts [⟨.refl ℝ _, fun _ => rfl, h⟩, ⟨_, norm_reflectPlane, h⟩]
    obtain ⟨R₁, hR₁, hR₁o⟩ := hsign m hm
    obtain ⟨R₂, hR₂, hR₂o⟩ := hsign dd hdd
    obtain ⟨g, -, ⟨Kg, -, hKg, hgK⟩, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
      L.orientation (hPo _ isOpen_ball) hVp (fun x _ => BoundarylessManifold.isInteriorPoint)
      (fun v => (R₁.toDiffeomorph.isLocalDiffeomorph v).comp (g := m) (hg := hm _))
      (hmi.comp R₁.injective) hR₁o (fun v => hmV _)
      (fun v => (R₂.toDiffeomorph.isLocalDiffeomorph v).comp (g := dd) (hg := hdd _))
      (hddi.comp R₂.injective) hR₂o (fun v => hKV (hddK (mem_range_self _)))
    let R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := R₂.symm.trans R₁
    have hRn : ∀ v, ‖R v‖ = ‖v‖ := fun v => by
      show ‖R₁ (R₂.symm v)‖ = _
      rw [hR₁, ← hR₂, R₂.apply_symm_apply]
    let Φ : L.carrier ≃ₜ L.carrier := g.toHomeomorph.trans (Q 1).symm
    have hΦ : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ (d j (R v)) = F v := fun v => by
      have hv : ‖R₂.symm v‖ ≤ 1 := by
        rw [← hR₂, R₂.apply_symm_apply]
        exact mem_closedBall_zero_iff.1 v.2
      have h1 : g (d j (r (R v))) = dd (R₂ (R₂.symm v)) :=
        hg (R₂.symm v) (mem_closedBall_zero_iff.2 hv)
      rw [hr1 _ ((hRn v).trans_le (mem_closedBall_zero_iff.1 v.2)), R₂.apply_symm_apply] at h1
      exact (Q 1).symm_apply_eq.2 (h1.trans (hQF v).symm)
    have hΦS : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ (P v) = P v := fun v hv => by
      have hv' : P v ∉ P '' ball 0 1 := fun ⟨w, hw, e⟩ => by
        rw [hPi e] at hw
        linarith [mem_ball_zero_iff.1 hw, mem_sphere_zero_iff_norm.1 hv]
      exact (Q 1).symm_apply_eq.2 ((hgK _ fun h => hv' (hKg h)).trans (hQout 1 _ hv').symm)
    -- the homotopy down to the foot
    let G₀ : I × Circle → L.carrier := fun p =>
      Θ.symm (Φ (d j ((2 - (p.1 : ℝ)) • φ p.2)))
    have hG₀c : Continuous G₀ := Θ.symm.continuous.comp (Φ.continuous.comp (hdc.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
        (hφc.comp continuous_snd))))
    have hG₀0 : ∀ u, G₀ (0, u) = a u := fun u => by
      show Θ.symm (Φ (d j ((2 - ((0 : I) : ℝ)) • φ u))) = a u
      rw [Icc.coe_zero, sub_zero, Θ.symm_apply_eq, ← hφa]
      exact hΦS _ (hφ u)
    have hG₀cc : ∀ p, G₀ p ∈ connectedComponent (a 1) := fun p =>
      (isPreconnected_range hG₀c).subset_connectedComponent ⟨(0, 1), hG₀0 1⟩ (mem_range_self p)
    have hG : ∀ p, e (G₀ p, 1) ∈ range W.outEnd := fun p =>
      H.mem_range_outEnd_top fun i v hv he => by
      by_cases hi : i = j
      · subst hi
        have hv' : F ⟨v, mem_closedBall_zero_iff.2 hv.le⟩ = Φ (d i ((2 - (p.1 : ℝ)) • φ p.2)) :=
          (congrArg Θ he).trans (Θ.apply_symm_apply _)
        rw [← hΦ] at hv'
        have := congrArg norm
          (Prod.ext_iff.1 (@H.disc.injective (i, _) (i, _) (Φ.injective hv'))).2
        rw [hRn, norm_smul, mem_sphere_zero_iff_norm.1 (hφ p.2), mul_one,
          Real.norm_of_nonneg (by linarith [p.1.2.2])] at this
        linarith [p.1.2.2, (show ‖v‖ < 1 from hv)]
      · obtain rfl : i = !j := by cases i <;> cases j <;> simp_all
        exact hother _ (hG₀cc p) v he
    let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
    let c₁ : C(Circle, M.carrier) := ⟨fun u => o.symm ⟨_, hG (1, u)⟩, o.symm.continuous.comp
      ((H.cylinder.continuous.comp ((hG₀c.comp (Continuous.prodMk_right 1)).prodMk
        continuous_const)).subtype_mk _)⟩
    have hc₁ : ∀ u, W.outEnd (c₁ u) = e (G₀ (1, u), 1) := fun u =>
      congrArg Subtype.val (o.apply_symm_apply _)
    refine (Surgery.SameCircle.trans (γ' := c₁) (.inl (homotopic_of_outEnd
      ⟨fun p => e (G₀ p, 1), H.cylinder.continuous.comp (hG₀c.prodMk continuous_const)⟩ hG
      (fun u => (congrArg (fun x => e (x, (1 : I))) (hG₀0 u)).trans (hc u).symm)
      fun u => (hc₁ u).symm)) ?_)
    -- it ends on the rim, embedded
    let c₂ : C(Circle, M.carrier) := ⟨fun u => o.symm ⟨e (d j (Surgery.discBoundary u), 1),
      H.mem_range_outEnd_top fun i v hv he => by
        have := congrArg norm (Prod.ext_iff.1 (@H.disc.injective (i, v) (j, _) he)).2
        rw [show ‖(Surgery.discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 1 from
          (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _)] at this
        linarith⟩, o.symm.continuous.comp ((H.cylinder.continuous.comp ((hdc.comp
          (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val)).prodMk
            continuous_const)).subtype_mk _)⟩
    have hc₂ : ∀ u, W.outEnd (c₂ u) = e (d j (Surgery.discBoundary u), 1) := fun u =>
      congrArg Subtype.val (o.apply_symm_apply _)
    have hG₀1 : ∀ u, G₀ (1, u) = d j (R.symm (φ u)) := fun u => by
      show Θ.symm (Φ (d j ((2 - ((1 : I) : ℝ)) • φ u))) = _
      have hv : ‖R.symm (φ u)‖ ≤ 1 := by
        rw [← hRn, R.apply_symm_apply, mem_sphere_zero_iff_norm.1 (hφ u)]
      have := hΦ ⟨_, mem_closedBall_zero_iff.2 hv⟩
      rw [R.apply_symm_apply] at this
      rw [Icc.coe_one, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, this]
      exact Θ.symm_apply_apply _
    have hinj : ∀ (f : Circle → EuclideanSpace ℝ (Fin 2)) (γ : C(Circle, M.carrier)),
        Injective f → (∀ u, W.outEnd (γ u) = e (d j (f u), 1)) → IsEmbedding γ := fun f γ hf hγ =>
      (γ.continuous.isClosedEmbedding fun u v huv => hf (Prod.ext_iff.1 (@H.disc.injective (j, _)
        (j, _) (congrArg Prod.fst (H.cylinder.injective
          (((hγ u).symm.trans (congrArg W.outEnd huv)).trans (hγ v)))))).2).isEmbedding
    refine (Surgery.sameCircle_of_range_eq (hinj (fun u => R.symm (φ u)) c₁
      (R.symm.injective.comp fun u v huv => ha.injective (Θ.injective
        ((hφa u).symm.trans ((congrArg P huv).trans (hφa v))))) fun u =>
          (hc₁ u).trans (by rw [hG₀1])) (hinj _ c₂ hrim hc₂) ?_).trans
            (H.sameCircle_of_rim hb j hc₂)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, (Surgery.discBoundary v : EuclideanSpace ℝ (Fin 2)) = R.symm (φ u) := by
        have h1 : P (R.symm (φ u)) ∈ range c₀ := hc₀r ▸ ⟨_, mem_sphere_zero_iff_norm.2 (by
          rw [← hRn, R.apply_symm_apply, mem_sphere_zero_iff_norm.1 (hφ u)]), rfl⟩
        obtain ⟨v, hv⟩ := h1
        exact ⟨v, hPi hv⟩
      exact ⟨v, injective_outEnd W (by rw [hc₂, hc₁, hG₀1, hv])⟩
    · rintro _ ⟨v, rfl⟩
      have h1 : P (R (Surgery.discBoundary v)) ∈ Θ '' range a := by
        rw [hK, hc₀r]
        exact ⟨_, mem_sphere_zero_iff_norm.2 ((hRn _).trans
          ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _))), rfl⟩
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h1
      refine ⟨u, injective_outEnd W ?_⟩
      rw [hc₂, hc₁, hG₀1, hPi ((hφa u).trans hu), R.symm_apply_apply]
  · -- the foot lies outside
    refine .inl ?_
    let G₀ : I × Circle → L.carrier := fun p => Θ.symm (P ((1 - (p.1 : ℝ)) • φ p.2))
    have hG₀c : Continuous G₀ := Θ.symm.continuous.comp (hPc.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hφc.comp continuous_snd)))
    have hG : ∀ p, e (G₀ p, 1) ∈ range W.outEnd := fun p => by
      have hball : (1 - (p.1 : ℝ)) • φ p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (hφ p.2), mul_one,
          Real.norm_of_nonneg (by linarith [p.1.2.2])]
        linarith [p.1.2.1]
      refine H.mem_range_outEnd_top fun i v hv he => ?_
      by_cases hi : i = j
      · subst hi
        exact hout ⟨⟨v, mem_closedBall_zero_iff.2 hv.le⟩,
          (congrArg Θ he).trans (Θ.apply_symm_apply _)⟩ ⟨_, hball, rfl⟩
      · obtain rfl : i = !j := by cases i <;> cases j <;> simp_all
        exact hother _ (hkeep _ (hPcc (mem_range_self _))) v he
    let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
    refine ⟨o.symm ⟨_, hG (1, 1)⟩, homotopic_of_outEnd
      ⟨fun p => e (G₀ p, 1), H.cylinder.continuous.comp (hG₀c.prodMk continuous_const)⟩ hG
      (fun u => ?_) fun u => ?_⟩
    · show e (Θ.symm (P ((1 - ((0 : I) : ℝ)) • φ u)), 1) = _
      rw [hc, Icc.coe_zero, sub_zero, one_smul, hφa, Θ.symm_apply_apply]
    · show e (G₀ (1, u), 1) = W.outEnd (o.symm ⟨_, hG (1, 1)⟩)
      rw [show W.outEnd (o.symm ⟨_, hG (1, 1)⟩) = e (G₀ (1, 1), 1) from
        congrArg Subtype.val (o.apply_symm_apply _)]
      simp [G₀]

end Handle.IsHandlePieces

end BordismPresentation
