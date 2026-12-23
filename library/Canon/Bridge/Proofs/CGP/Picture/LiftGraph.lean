import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# The embedded graph of a graph read in space

A closed graph read in space through an upright chart is a diagram.  Its embedded graph in the
manifold has the cores, the coupons up to reparametrisation along their horizontal lines, and
framings on the same side as the graph, so the identity carries it onto the graph, with colours
and labels changed alike.

## Main results

* `RibbonSkein.OtherBridge.Lift.isCarriedBy_embedded`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open RibbonGraphB (det3 level shear outward unitSquare portAt dirParam)

universe v u v' u'

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph CouponColour TangleEnd differential)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A leg of the graph of `T` is an end of an arc at its place of the coupon. -/
theorem exists_port_of_leg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (ℓ : (graphOf T).Leg) :
    ∃ (i : Fin T.1.numEdges) (b : Fin 2) (p : (T.1.label ℓ.coupon).Port),
      T.1.endpoint (i, b) = Sum.inl ⟨ℓ.coupon, p⟩ ∧ p.isRight = ℓ.top ∧
        (graphOf T).legEnd ℓ = (ribbonIndex T (Sum.inr i), decide (b = 1)) ∧
          (T.1.label ℓ.coupon).portPoint p = portAt ℓ := by
  have key : ∃ p : (T.1.label ℓ.coupon).Port, p.isRight = ℓ.top ∧
      (graphOf T).legEnd ℓ = legBase T ℓ.coupon p ∧
        (T.1.label ℓ.coupon).portPoint p = portAt ℓ := by
    obtain ⟨c, top, j⟩ := ℓ
    cases top
    · refine ⟨Sum.inl (j.cast (by simp [graphOf, legsAt])), rfl, ?_, ?_⟩
      · simp [RibbonGraphB.legEnd, graphOf, legsAt]
        exact (List.get_ofFn _ _).trans rfl
      · simp [Canon.CouponLabel.portPoint, portAt, level, graphOf, legsAt]
        rfl
    · refine ⟨Sum.inr (j.cast (by simp [graphOf, legsAt])), rfl, ?_, ?_⟩
      · simp [RibbonGraphB.legEnd, graphOf, legsAt]
        exact (List.get_ofFn _ _).trans rfl
      · simp [Canon.CouponLabel.portPoint, portAt, level, graphOf, legsAt]
        rfl
  obtain ⟨p, h1, h2, h3⟩ := key
  exact ⟨_, _, p, T.1.endpoint.apply_symm_apply _, h1, h2, h3⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- A chart of space embeds its domain. -/
theorem SpaceChart.isEmbeddingOn (φ : SpaceChart o) :
    RibbonGraphB.IsEmbeddingOn (𝓡 3) φ.chart φ.nhd where
  isOpen := φ.isOpen_nhd
  smooth := φ.contMDiffOn
  injOn := φ.injOn
  immersed _ hp := (φ.bijective_push hp).injective

variable (L : Lift φ T) (hT : IsUprightIn φ T)

/-- At a leg the base point in the diagram is the equidistant place. -/
theorem Lift.legBase_diagram (ℓ : (graphOf T).Leg) :
    (L.diagram hT).legBase ℓ = portAt ℓ := by
  obtain ⟨i, b, p, hp, htop, hend, hpp⟩ := exists_port_of_leg T ℓ
  have h1 := (L.diagram hT).strand_legEnd ℓ
  rw [show (L.diagram hT).graph.legEnd ℓ = _ from hend] at h1
  have h2 := (L.isLegAt_of_endpoint hT.subset_image hp).1
  have h3 : L.plaque ℓ.coupon ((L.diagram hT).legBase ℓ) =
      L.plaque ℓ.coupon (((T.1.label ℓ.coupon).portPoint p).1, level p.isRight) := by
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (congrArg (fun e => L.strand e (level (decide (b = 1))))
      ((ribbonIndex T).symm_apply_apply (Sum.inr i)))
    exact h1.symm
  have hpt : ((((T.1.label ℓ.coupon).portPoint p).1, level p.isRight) : ℝ × ℝ) = portAt ℓ := by
    rw [hpp, htop]
    rfl
  rw [hpt] at h3
  exact ((L.diagram hT).plaque_injective ℓ.coupon ℓ.coupon _ _
    ((L.diagram hT).legBase_mem_unitSquare ℓ) (RibbonGraphB.portAt_mem ℓ) h3).2

variable {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- **The identity carries the embedded graph of a graph read in space onto the graph.** -/
theorem Lift.isCarriedBy_embedded [T2Space M] (R : (L.diagram hT).Realisation) (F : V → κ)
    (g : ∀ {s t : List (TangleEnd V)}, CouponColour V s t →
      Coupon (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))
    (Λ : (L.diagram hT).graph.Labelling κ Coupon) (hcol : ∀ r, Λ.col r = F (ribbonColour T r))
    (hlab : ∀ c, Λ.lab c = (T.1.label c).mapColours F g) :
    EmbeddedRibbonGraph.IsCarriedBy id
      (R.embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT) (not_isFree_graphOf T)).1
      (T.substitute F g).1 := by
  set S := (R.embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT) (not_isFree_graphOf T)).1
    with hSdef
  let π : S.Strand → T.1.Strand := fun a => (ribbonIndex T).symm
    (R.strandRibbon Λ φ.isEmbeddingOn (L.support_subset_nhd hT) (not_isFree_graphOf T) a)
  have hdom : ∀ a : S.Strand, ∀ t, t ∈ S.domain a ↔ t ∈ T.1.domain (π a) := by
    rintro (i | i) t
    · have h : (π (Sum.inl i)).isLeft = true :=
        (RibbonGraphB.Diagram.Realisation.loopIndex (L.diagram hT) i).2
      generalize π (Sum.inl i) = e at h
      rcases e with j | j
      · exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
      · simp at h
    · have h : (π (Sum.inr i)).isLeft = false :=
        (RibbonGraphB.Diagram.Realisation.edgeIndex (L.diagram hT) i).2
      generalize π (Sum.inr i) = e at h
      rcases e with j | j
      · simp at h
      · exact Iff.rfl
  have hnhd : ∀ e, ∀ t ∈ T.1.domain e, L.strand e t ∈ φ.nhd := fun e t ht => by
    rw [L.strand_eq e t ht]
    exact φ.inv_mem (hT.subset_image (curve_mem_image e ht))
  have hcurve : ∀ a : S.Strand, ∀ t ∈ S.domain a, S.curve a t = T.1.curve (π a) t := by
    intro a t ht
    refine (R.curve_embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT)
      (not_isFree_graphOf T) a t).trans ?_
    exact L.curve_eq_chart hT.subset_image (π a) ((hdom a t).1 ht)
  have hvel : ∀ a : S.Strand, ∀ t ∈ S.domain a,
      (S.velocity a t : EuclideanSpace ℝ (Fin 3)) =
        φ.push (L.strand (π a) t) (deriv (L.strand (π a)) t) := by
    intro a t ht
    refine (R.velocity_embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT)
      (not_isFree_graphOf T) ht).trans ?_
    show φ.push (L.strand (π a) t) (outward true • deriv (L.strand (π a)) t) = _
    rw [outward, if_pos rfl, one_smul]
  have hvelT : ∀ e, ∀ t ∈ T.1.domain e,
      φ.push (L.strand e t) (deriv (L.strand e) t) = T.1.velocity e t := by
    intro e t ht
    rw [L.deriv_strand hT.subset_image e ht, L.strand_eq e t ht]
    exact φ.push_pull (hT.subset_image (curve_mem_image e ht)) _
  -- the side vectors and the band vectors read in space
  choose γ β hγ hβ hper heq using fun e => exists_read_extension (φ := φ) hT.subset_image e
  have hband : ∀ e, ∀ t ∈ T.1.domain e, φ.push (L.strand e t) (β e t) = (T.1.band e t).2 := by
    intro e t ht
    rw [(heq e t ht).2, L.strand_eq e t ht]
    exact φ.push_pull (hT.subset_image (curve_mem_image e ht)) _
  let w : S.Strand → ℝ × ℝ → ℝ × ℝ × ℝ := fun a q =>
    (1 - q.1) • R.side (ribbonIndex T (π a)) q.2 + q.1 • β (π a) q.2
  let W : S.Strand → ℝ × ℝ → TangentBundle (𝓡 3) M := fun a q =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) φ.chart ⟨L.strand (π a) q.2, w a q⟩
  have hrib : ∀ a : S.Strand, ribbonIndex T (π a) =
      R.strandRibbon Λ φ.isEmbeddingOn (L.support_subset_nhd hT) (not_isFree_graphOf T) a :=
    fun a => (ribbonIndex T).apply_symm_apply _
  have hsidepos : ∀ e, ∀ t ∈ T.1.domain e,
      0 < det3 (deriv (L.strand e) t) (R.side (ribbonIndex T e) t) (L.framing e t) := by
    intro e t ht
    have hs : (L.diagram hT).IsParam (ribbonIndex T e) t := by
      rcases e with j | j
      · exact Or.inl (graphOf_annular T _)
      · exact Or.inr ht
    obtain ⟨s₀, hs₀, hse⟩ := (L.diagram hT).exists_param hs
    have h := R.side_pos (ribbonIndex T e) s₀ hs₀
    rw [hse _ fun hr => (L.diagram hT).periodic_dirVel hr, hse _ fun hr => R.side_periodic _ hr,
      hse _ fun hr => ((L.diagram hT).annular_periodic _ hr).2] at h
    simpa [RibbonGraphB.Diagram.dirVel, Lift.diagram, graphOf, outward,
      Equiv.symm_apply_apply] using h
  refine EmbeddedRibbonGraph.IsCarriedBy.of_cores contMDiff_id injective_id
    (fun x => by rw [mfderiv_id]; exact fun a b hab => hab) (fun a t ht => ?_) (fun e t ht => ?_)
    (Equiv.refl _) (fun c => (hlab c).symm) (fun c => ?_) W (fun a => ?_) (fun a u hu t ht => ?_)
    (fun a t ht => ?_) (fun a t ht e' t' ht' hc => ?_) (fun i u hu b hb => ?_) (fun i u t => ?_)
  · refine ⟨π a, t, (hdom a t).1 ht, (hcurve a t ht).symm, ?_, 1, one_pos, ?_⟩
    · refine Eq.trans ?_ ((R.strandColour_embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT)
        (not_isFree_graphOf T) a).trans (hcol _)).symm
      show (T.substitute F g).1.strandColour (π a) = F (T.1.strandColour (π a))
      generalize π a = e
      rcases e with j | j <;> rfl
    · rw [one_smul, Canon.differential, mfderiv_id]
      refine (hvel a t ht).trans ((hvelT _ t ((hdom a t).1 ht)).trans ?_)
      generalize π a = e
      rcases e with j | j <;> rfl
  · obtain ⟨a, ha⟩ : ∃ a : S.Strand, π a = e := by
      rcases h : e with j | j
      · exact ⟨Sum.inl ((RibbonGraphB.Diagram.Realisation.loopIndex (L.diagram hT)).symm
          ⟨ribbonIndex T (Sum.inl j), graphOf_annular T _⟩),
          ((ribbonIndex T).symm_apply_eq).2 (congrArg Subtype.val
            (Equiv.apply_symm_apply _ _) :)⟩
      · exact ⟨Sum.inr ((RibbonGraphB.Diagram.Realisation.edgeIndex (L.diagram hT)).symm
          ⟨ribbonIndex T (Sum.inr j), graphOf_annular T _⟩),
          ((ribbonIndex T).symm_apply_eq).2 (congrArg Subtype.val
            (Equiv.apply_symm_apply _ _) :)⟩
    subst ha
    have ht' : t ∈ T.1.domain (π a) := by
      revert ht
      generalize π a = e'
      rcases e' with j | j <;> exact id
    refine ⟨a, t, (hdom a t).2 ht', (hcurve a t ((hdom a t).2 ht')).trans ?_⟩
    generalize π a = e'
    rcases e' with j | j <;> rfl
  · have hsh := R.isSquareShear
    have hb := RibbonGraphB.bijOn_shear (hsh.contDiff c) (hsh.side c) (hsh.pos c)
    refine ⟨shear (R.g c), RibbonGraphB.contDiff_shear (hsh.contDiff c), unitSquare_eq ▸ hb, ?_,
      fun q hq => ?_⟩
    · rintro x (hx | ⟨p, rfl⟩)
      · simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [shear, hsh.side c]
      · have h := RibbonGraphB.Diagram.Realisation.portPoint_eq Λ c p
        set ℓ := RibbonGraphB.Diagram.Realisation.portEquiv Λ ⟨c, p⟩
        have hc : ℓ.coupon = c := by rcases p with p | p <;> rfl
        refine (congrArg (shear (R.g c)) h).trans (Eq.trans ?_ h.symm)
        rw [← hc]
        exact (hsh.shear_port ℓ).trans (L.legBase_diagram hT ℓ)
    · have hq' : q ∈ unitSquare := unitSquare_eq ▸ hq
      show R.coupon φ.isEmbeddingOn (L.support_subset_nhd hT) c q = T.1.coupon c (shear (R.g c) q)
      rw [R.coupon_eq φ.isEmbeddingOn (L.support_subset_nhd hT) c hq']
      exact L.coupon_eq_chart hT.subset_image c (hb.mapsTo hq')
  · have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => L.strand (π a) q.2)
        (Icc (0 : ℝ) 1 ×ˢ S.domain a) :=
      ((L.strand_contDiff _).comp contDiff_snd).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (w a) (Icc (0 : ℝ) 1 ×ˢ S.domain a) :=
      (((contDiff_const.sub contDiff_fst).smul ((R.side_contDiff _).comp contDiff_snd)).add
        (contDiff_fst.smul ((hβ _).comp contDiff_snd))).contDiffOn
    have h3 := h0.contMDiffOn.prodMk h2.contMDiffOn
    rw [chartedSpaceSelf_prod] at h3
    exact (EmbeddedRibbonGraph.contMDiffOn_tangentMap φ.isOpen_nhd φ.contMDiffOn).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h3)
      fun q hq => hnhd _ _ ((hdom a q.2).1 hq.2)
  · have ht' := (hdom a t).1 ht
    refine ⟨?_, ?_⟩
    · show φ.chart (L.strand (π a) t) = S.curve a t
      rw [L.curve_eq_chart hT.subset_image (π a) ht', hcurve a t ht]
    have h1 := hsidepos _ t ht'
    have h2 := L.positive (π a) t ht'
    rw [← (heq (π a) t ht').2] at h2
    have h3 : 0 < det3 (deriv (L.strand (π a)) t) (w a (u, t)) (L.framing (π a) t) := by
      have e : det3 (deriv (L.strand (π a)) t) (w a (u, t)) (L.framing (π a) t) =
          (1 - u) * det3 (deriv (L.strand (π a)) t) (R.side (ribbonIndex T (π a)) t)
            (L.framing (π a) t) +
          u * det3 (deriv (L.strand (π a)) t) (β (π a) t) (L.framing (π a) t) := by
        simp only [w, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e]
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using h1
      · have := mul_pos hu0 h2
        nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h1.le]
    have hw := RibbonGraphB.linearIndependent_of_det3_pos h3
    rw [Canon.differential, mfderiv_id]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    refine LinearIndependent.pair_iff.1 hw x y
      ((injective_iff_map_eq_zero _).1 (φ.bijective_push (hnhd _ t ht')).injective _ ?_)
    refine (map_add _ _ _).trans ?_
    refine Eq.trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _)) ?_
    rw [← hvel a t ht]
    exact hxy
  · rw [Canon.differential, mfderiv_id]
    show φ.push (L.strand (π a) t) (w a (0, t)) = _
    refine Eq.trans ?_ (congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3)))
      (R.band_embedded Λ φ.isEmbeddingOn (L.support_subset_nhd hT) (not_isFree_graphOf T) a t)).symm
    simp only [w, sub_zero, one_smul, zero_smul, add_zero, hrib]
    rfl
  · have htπ := (hdom a t).1 ht
    have hd : ∀ e x, x ∈ T.1.domain e → x ∈ (T.substitute F g).1.domain e := by
      rintro (j | j) x hx <;> exact hx
    have hcv : (T.substitute F g).1.curve (π a) t = S.curve a t := by
      rw [hcurve a t ht]
      generalize π a = e
      rcases e with j | j <;> rfl
    rw [← (T.substitute F g).1.band_eq_of_curve_eq (hd _ t htπ) ht' (hcv.trans hc.symm)]
    show φ.push (L.strand (π a) t) (w a (1, t)) = _
    simp only [w, sub_self, one_smul, zero_smul, zero_add]
    rw [hband _ t htπ]
    generalize π a = e
    rcases e with j | j <;> rfl
  · obtain ⟨j, hj⟩ : ∃ j, π (Sum.inr i) = Sum.inr j := by
      have h : (π (Sum.inr i)).isLeft = false :=
        (RibbonGraphB.Diagram.Realisation.edgeIndex (L.diagram hT) i).2
      generalize π (Sum.inr i) = e at h
      rcases e with j | j
      · simp at h
      · exact ⟨j, rfl⟩
    obtain ⟨bf, rfl⟩ : ∃ bf : Fin 2, ((bf : ℕ) : ℝ) = b := by
      rcases hb with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    have hmem : ((bf : ℕ) : ℝ) ∈ T.1.domain (Sum.inr j) := by
      show _ ∈ Icc (0 : ℝ) 1
      fin_cases bf <;> simp
    obtain ⟨c, p₀, -, hleg⟩ := exists_legBase_eq T j bf
    obtain ⟨ix, hix⟩ := (graphOf T).exists_legEnd_eq
      ((mem_legsAt_iff T).2 ⟨p₀, rfl, hleg⟩ : (ribbonIndex T (Sum.inr j), decide (bf = 1)) ∈
        (graphOf T).legs c p₀.isRight)
    set ℓ : (graphOf T).Leg := ⟨c, p₀.isRight, ix⟩
    obtain ⟨i', b', p, hp, -, hend, hpp⟩ := exists_port_of_leg T ℓ
    obtain ⟨rfl, rfl⟩ : j = i' ∧ bf = b' := by
      have h := hix.symm.trans hend
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have key : ∀ x y : Fin 2, decide (x = 1) = decide (y = 1) → x = y := by decide
      exact ⟨Sum.inr_injective ((ribbonIndex T).injective h1), key _ _ h2⟩
    obtain ⟨k, hk, hside⟩ := R.side_leg ℓ
    obtain ⟨-, -, hproj, α, e, -, hαe, -, hbd⟩ := T.1.attached j bf ℓ.coupon p hp
    set U := fderiv ℝ (L.plaque ℓ.coupon) (portAt ℓ) (1, 0) with hU
    have hsideU : R.side (ribbonIndex T (Sum.inr j)) ((bf : ℕ) : ℝ) =
        (k * -RibbonGraphB.legSign (graphOf T) ℓ *
          fderiv ℝ (R.g ℓ.coupon) (portAt ℓ) (1, 0)) • U := by
      rw [show (L.diagram hT).graph.legEnd ℓ = _ from hend, level_decide] at hside
      have h := RibbonGraphB.Diagram.fderiv_plaque_shear (D := L.diagram hT)
        R.isSquareShear.contDiff ℓ.coupon (portAt ℓ) ((1, 0) : ℝ × ℝ)
      have h' : shear (R.g ℓ.coupon) (portAt ℓ) = portAt ℓ :=
        (R.isSquareShear.shear_port ℓ).trans (L.legBase_diagram hT ℓ)
      rw [h', zero_smul, add_zero] at h
      rw [hside]
      refine (congrArg (fun v => k • (-RibbonGraphB.legSign (graphOf T) ℓ) • v) h).trans ?_
      simp only [smul_smul, mul_assoc]
      rfl
    have hbandU : β (Sum.inr j) ((bf : ℕ) : ℝ) = e • U := by
      rw [(heq _ _ hmem).2, hU, ← hpp, L.fderiv_plaque hT.subset_image _ (portPoint_mem p).1,
        ← (φ.pull _).map_smul]
      rw [show T.1.curve (Sum.inr j) ((bf : ℕ) : ℝ) = _ from hproj]
      exact congrArg _ hbd
    have h1 := hsidepos _ _ hmem
    have h2 := L.positive (Sum.inr j) _ hmem
    rw [← (heq _ _ hmem).2, hbandU] at h2
    set m := k * -RibbonGraphB.legSign (graphOf T) ℓ *
      fderiv ℝ (R.g ℓ.coupon) (portAt ℓ) (1, 0)
    rw [hsideU] at h1
    have hsm : ∀ (x : ℝ) (v n : ℝ × ℝ × ℝ), det3 v (x • U) n = x * det3 v U n := fun x v n => by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hsm] at h1 h2
    have hem : 0 < e / m := by
      have hd : det3 (deriv (L.strand (Sum.inr j)) ((bf : ℕ) : ℝ)) U
          (L.framing (Sum.inr j) ((bf : ℕ) : ℝ)) ≠ 0 := fun h => by simp [h] at h1
      rw [← mul_div_mul_right e m hd]
      exact div_pos h2 h1
    have hm : m ≠ 0 := fun h => by simp [h] at h1
    refine ⟨(1 - u) + u * (e / m), ?_, ?_⟩
    · rcases hu.1.eq_or_lt with rfl | hu0
      · simp
      · have := mul_pos hu0 hem
        linarith [hu.2]
    · show φ.push _ (w (Sum.inr i) (u, ((bf : ℕ) : ℝ))) =
        _ • φ.push _ (w (Sum.inr i) (0, ((bf : ℕ) : ℝ)))
      refine (congrArg (φ.push _) ?_).trans (map_smul _ _ _)
      simp only [w, hj, hbandU, hsideU, sub_zero, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
  · have hr := (RibbonGraphB.Diagram.Realisation.loopIndex (L.diagram hT) i).2
    obtain ⟨j, hj⟩ : ∃ j, π (Sum.inl i) = Sum.inl j := by
      have h : (π (Sum.inl i)).isLeft = true := hr
      generalize π (Sum.inl i) = e at h
      rcases e with j | j
      · exact ⟨j, rfl⟩
      · simp at h
    have e1 : L.strand (π (Sum.inl i)) (t + 1) = L.strand (π (Sum.inl i)) t := by
      rw [hj]
      exact (L.periodic j).1 t
    have e2 : w (Sum.inl i) (u, t + 1) = w (Sum.inl i) (u, t) := by
      show (1 - u) • _ + u • _ = (1 - u) • _ + u • _
      rw [show R.side (ribbonIndex T (π (Sum.inl i))) (t + 1) =
          R.side (ribbonIndex T (π (Sum.inl i))) t from
        R.side_periodic _ ((congrArg (graphOf T).annular (hrib (Sum.inl i))).trans hr) t]
      rw [show β (π (Sum.inl i)) (t + 1) = β (π (Sum.inl i)) t from
        (hper _ (by rw [hj]; rfl)).2 t]
    exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) φ.chart)
      (Bundle.TotalSpace.ext e1 (heq_of_eq e2))

end RibbonSkein.OtherBridge

end
