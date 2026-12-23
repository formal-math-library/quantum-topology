/-
The framed link over star charts is carried onto the link of the other part of the library's clasper.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Atlas
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Bridge.Proofs.Clasper.Model.AtlasIsotopy
import Canon.Bridge.Proofs.Clasper.Surgery

/-!
# The framed link over star charts carried onto the link of the other clasper

## Main results

* `Clasper.StarModel.exists_carried`: the carrying diffeomorphism of the manifold.
* `Clasper.StarModel.exists_carriedLink`: the tubes of the star charts with that diffeomorphism.
* `Clasper.StarModel.exists_carriedLink_clasper`, `exists_starClasper`: a connected allowable clasper
  of the other part of the library gives one over star charts in its region, with a carried link.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.StarModel

open Canon.Clasper (Constituent hairpin framingPlane edgeTurn joinMap joint)

variable (m : StarModel) {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {P : Canon.GraphClasper o.toOther}

/-- The end's part of the link of the other clasper. -/
theorem halfEdgeImage_endEquiv (x : Σ v, Fin (P.kind v).numEnds)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    P.halfEdgeImage (P.endEquiv x) S = P.constituentChart x.1 '' ((P.kind x.1).turn x.2 '' S) ∪
      P.edgeChart (P.endEquiv x).1 '' (edgeTurn (P.endEquiv x).2 '' S) := by
  unfold Canon.GraphClasper.halfEdgeImage
  rw [P.endEquiv.symm_apply_apply]

/-- A point which reads in `S` has its image in the image of `S`. -/
theorem chart_mem_halfEdgeImage {v : Fin P.numConstituents} {j : Fin (P.kind v).numEnds}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {p : ℝ × ℂ}
    (h : m.ReadsIn (P.kind v) j (edgeData P (P.endEquiv ⟨v, j⟩).1) (P.endEquiv ⟨v, j⟩).2 S p) :
    m.chart P v p ∈ P.halfEdgeImage (P.endEquiv ⟨v, j⟩) S := by
  rw [halfEdgeImage_endEquiv]
  rcases h with ⟨hA, hr⟩ | ⟨q, hq, rfl, hr⟩
  · rw [m.chart_of_mem hA]
    exact Or.inl (mem_image_of_mem _ hr)
  · rw [m.chart_slotRot v j hq]
    exact Or.inr (mem_image_of_mem _ hr)

variable {ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} [T2Space M]

/-- Some diffeomorphism of the manifold, supported in the region, reads near every standard solid
torus as the end of the carrying isotopy of its star chart. -/
theorem exists_carried (h : m.IsCarrying ψ) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
    (hf : ∀ c, P.kind (f c) = kindOf c) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Canon.IsOrientationPreserving o.toOther o.toOther D ∧
      (∀ x ∉ P.region, D x = x) ∧
      (∀ x, (∀ c, ∀ p ∈ Polar.supportRegion (chartDomain c), m.starChart P f c p ≠ x) → D x = x) ∧
      ∀ v (j : Fin (P.kind v).numEnds),
        ∀ t (w : ℂ), ‖w‖ ≤ 1 / 10 →
          D (m.chart P v (slotRot (endSlotOf _ j) (stdTube (t, w)))) =
            m.chart P v ((ψ (P.kind v)).toFun 1 (slotRot (endSlotOf _ j) (stdTube (t, w)))) := by
  obtain ⟨Ψ, hΨ, hor, happ⟩ := (m.isAtlas_starChart P f hf).exists_pushed
    (fun c => ψ (P.kind (f c)))
    (fun c => starDomain_eq P f hf c ▸ h.support_subset (P.kind (f c)))
    (fun c => h.preserves (P.kind (f c)))
  refine ⟨Ψ.diffeo 1, (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hor,
    fun x hx => Ψ.fixed 1 x fun hs => hx ?_, fun x hx => Ψ.fixed 1 x fun hs => ?_,
    fun v j t w hw => ?_⟩
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hΨ hs)
    exact m.image_starChart_subset P f hf c
      (mem_image_of_mem _ (starDomain_eq P f hf c ▸ (h.support_subset _ hp).1.1.1))
  · obtain ⟨c, p, hp, hpx⟩ := mem_iUnion.1 (hΨ hs)
    exact hx c p (starDomain_eq P f hf c ▸ h.support_subset _ hp) hpx
  obtain ⟨c, rfl⟩ := f.surjective v
  set p := slotRot (endSlotOf (P.kind (f c)) j) (stdTube (t, w))
  show Ψ.toFun 1 (m.starChart P f c p) = _
  by_cases hp : p ∈ Polar.supportRegion (chartDomain c)
  · exact happ c p hp
  rw [(ψ (P.kind (f c))).fixed 1 p fun hs =>
    hp (starDomain_eq P f hf c ▸ h.support_subset _ hs)]
  refine Ψ.fixed 1 _ fun hs => ?_
  obtain ⟨c', p', hp', hpe⟩ := mem_iUnion.1 (hΨ hs)
  have hp'r := h.support_subset _ hp'
  rcases (m.chart_eq_iff (slotRot_stdTube_mem_starDomain _ j t (hw.trans (by norm_num)))
      hp'r.1.1.1).1 hpe.symm with ⟨hv, rfl⟩ |
    ⟨⟨_, i⟩, ⟨_, i'⟩, -, -, rfl, rfl, q, hq, hpx, hpy⟩
  · obtain rfl := f.injective hv
    exact hp (starDomain_eq P f hf c ▸ hp'r)
  · have hi := eq_of_slotRot_stdTube_eq_slotRot (hw.trans (by norm_num)) hq hpx
    have hq' : q = stdTube (t, w) :=
      slotRot_injective _ (hpx.symm.trans (by rw [← hi]))
    rw [hq'] at hpy
    exact Polar.slotRot_stdFlip_stdTube_notMem_supportRegion _ _ t hw (hpy ▸ hp'r)

/-- The circle of a standard solid torus read on the circle runs over all its times. -/
theorem stdTube_arg_exp (t : ℝ) (w : ℂ) :
    stdTube (Complex.arg (Circle.exp t : ℂ), w) = stdTube (t, w) :=
  stdTube_eq_of_exp_eq (by rw [← Circle.coe_exp, Circle.exp_arg, Circle.coe_exp]) w

/-- The standard solid tori of the star charts as tubes on the circle, and a diffeomorphism of the
manifold, the identity off the region and at the points which no support region reaches, which
carries them onto the link of the clasper. -/
theorem exists_carriedLink (h : m.IsCarrying ψ) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
    (hf : ∀ c, P.kind (f c) = kindOf c) :
    ∃ (τ : Fin P.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      Canon.IsOrientationPreserving o.toOther o.toOther D ∧ (∀ x ∉ P.region, D x = x) ∧
      (∀ x, (∀ c, ∀ p ∈ Polar.supportRegion (chartDomain c), m.starChart P f c p ≠ x) → D x = x) ∧
      (∀ x t w, ‖w‖ ≤ 1 → τ (starEnds P f hf x) (Circle.exp t, w) =
        m.starChart P f (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) ∧
      (∀ i, range (τ i) ⊆ ⋃ c, m.starChart P f c '' chartDomain c) ∧
      P.IsCarriedLink D (Equiv.refl _) τ := by
  have hA := m.isAtlas_starChart P f hf
  set χ := m.starChart P f with hχdef
  set ends := starEnds P f hf with hends
  obtain ⟨D, hD, hDout, hDsupp, hDeq⟩ := m.exists_carried h f hf
  obtain ⟨c, ι, L, T, hT, hTo⟩ := hA.exists_tube isDiscCompression_discCompress
  let τ : Fin P.numEdges × Bool → Circle × ℂ → M := fun y =>
    tubeCircleForm (fun y => placeTube χ discCompress (ends.symm y)) y
  have hTι : ∀ y, T.circleTube (ι.symm y) = τ y := fun y => funext fun p => by
    show T (ι.symm y) (_, p.2) = placeTube χ discCompress (ends.symm y) (_, p.2)
    rw [hT, ι.apply_symm_apply]
  have hlink : Canon.IsFramedLinkTubes o.toOther τ := by
    have hl := T.isFramedLinkTubes_circleTube (o := o) hTo
    exact
      { tube := fun y => hTι y ▸ hl.tube (ι.symm y)
        disjoint := fun y y' hy => by
          show Disjoint (range (τ y)) (range (τ y'))
          rw [← hTι y, ← hTι y']
          exact hl.disjoint (ι.symm.injective.ne hy)
        finite := inferInstance }
  refine ⟨τ, D, hD, hDout, hDsupp, fun x t w hw => ?_, fun y => ?_, hlink, fun y => ?_,
    fun y z => ?_⟩
  · show placeTube χ discCompress (ends.symm (ends x)) (Complex.arg (Circle.exp t : ℂ), w) = _
    erw [ends.symm_apply_apply]
    rw [placeTube_of_norm_le_one χ isDiscCompression_discCompress x _ hw, stdTube_arg_exp]
  · rintro _ ⟨p, rfl⟩
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ _)⟩
  all_goals
    obtain ⟨x, rfl⟩ := ends.surjective y
    obtain ⟨hx1, hx2⟩ := endAt_spec P f hf x
    obtain ⟨v, j, hvj⟩ : ∃ v j, endAt P f hf x = ⟨v, j⟩ := ⟨_, _, rfl⟩
    rw [hvj] at hx1 hx2
    simp only at hx1 hx2
    have hy : ends x = P.endEquiv ⟨v, j⟩ := congrArg P.endEquiv hvj
    have hd := edgeData_endEquiv P ⟨v, j⟩
    have hk : (edgeData P (P.endEquiv ⟨v, j⟩).1 (P.endEquiv ⟨v, j⟩).2).1 = P.kind v :=
      congrArg Prod.fst hd
    have hτ : ∀ (p : Circle) (w : ℂ), ‖w‖ ≤ 1 / 10 →
        D (τ (ends x) (p, w)) = m.chart P v ((ψ (P.kind v)).toFun 1
          (slotRot (endSlotOf _ j) (stdTube (Complex.arg (p : ℂ), w)))) := by
      intro p w hw
      show D (placeTube χ discCompress (ends.symm (ends x)) (_, w)) = _
      rw [ends.symm_apply_apply, placeTube_of_norm_le_one χ isDiscCompression_discCompress x _
        (hw.trans (by norm_num)), hχdef, starChart, ← hx1, ← hx2]
      exact hDeq v j _ w hw
  · show Canon.coreCircle (D ∘ τ (ends x)) = P.halfEdgeImage (ends x) hairpin
    have h0 : ∀ p : Circle, D (τ (ends x) (p, 0)) = m.chart P v ((ψ (P.kind v)).toFun 1
        (slotRot (endSlotOf _ j) (stdTube (Complex.arg (p : ℂ), 0)))) := fun p =>
      hτ p 0 (by simp)
    rw [hy]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      show D (τ (P.endEquiv ⟨v, j⟩) (p, 0)) ∈ P.halfEdgeImage (P.endEquiv ⟨v, j⟩) hairpin
      rw [← hy, h0, hy]
      exact m.chart_mem_halfEdgeImage (h.core _ j _ _ _ hk)
    · rw [halfEdgeImage_endEquiv]
      have hmem : ∀ t, m.chart P v ((ψ (P.kind v)).toFun 1
          (slotRot (endSlotOf _ j) (stdTube (t, 0)))) ∈
          Canon.coreCircle (D ∘ τ (P.endEquiv ⟨v, j⟩)) := fun t => ⟨Circle.exp t, by
        show D (τ _ (Circle.exp t, 0)) = _
        rw [← hy, h0, stdTube_arg_exp]⟩
      rintro _ (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
      · rcases h.body_surj _ j (edgeData P (P.endEquiv ⟨v, j⟩).1) (P.endEquiv ⟨v, j⟩).2 hk r hr with
          ⟨t, hA', he⟩ | ⟨hj, t, q, hq, he, hη⟩
        · have := hmem t
          rwa [m.chart_of_mem hA', he] at this
        · have := hmem t
          rw [hd] at hη
          rwa [he, m.chart_slotRot v j hq, boxPoint, hη, ← joined_reversalAt P ⟨v, j⟩ hj] at this
      · rcases h.end_surj _ j (edgeData P (P.endEquiv ⟨v, j⟩).1) (P.endEquiv ⟨v, j⟩).2 hk r hr with
          ⟨t, q, hq, he, hη⟩ | ⟨hj, t, hA', he⟩
        · have := hmem t
          rwa [he, m.chart_slotRot v j hq, boxPoint, hη] at this
        · have := hmem t
          have hj' : joinMap (reversalAt P ⟨v, j⟩) r ∈ joint := joinMap_mem_joint _ hj
          rw [hd] at he
          rwa [m.chart_of_mem hA', he, joined_reversalAt P ⟨v, j⟩ hj',
            Canon.Clasper.joinMap_joinMap] at this
  · show ∀ᶠ t : ℝ in 𝓝 0, D (τ (ends x) (z, (t : ℂ))) ∈ P.halfEdgeImage (ends x) framingPlane
    rw [hy]
    filter_upwards [h.plane (P.kind v) j (edgeData P (P.endEquiv ⟨v, j⟩).1) (P.endEquiv ⟨v, j⟩).2
        (Complex.arg (z : ℂ)) hk,
      Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht htb
    rw [mem_ball_zero_iff] at htb
    rw [← hy, hτ z t (by rw [Complex.norm_real]; exact htb.le), hy]
    exact m.chart_mem_halfEdgeImage ht

/-- **A connected allowable clasper of the other part of the library over star charts**, for a numbering of its
constituents by kinds: an orientation-preserving diffeomorphism, the identity off the region, carries
its framed link onto that of the clasper. -/
theorem exists_carriedLink_clasper (h : m.IsCarrying ψ) {P : Canon.GraphClasper o.toOther}
    (hc : P.IsConnected) (ha : P.IsAllowable) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents) (hf : ∀ c, P.kind (f c) = kindOf c) :
    IsConnected (m.clasper P f hf).carrier ∧ (m.clasper P f hf).IsAllowable ∧ nn = P.numNodes ∧
      ∃ (τ : Fin P.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
        (m.clasper P f hf).IsSurgeryTube (⋃ c, m.starChart P f c '' chartDomain c)
          (fun i => Canon.solidTorusCover (τ i)) ∧
        (∀ i, range (τ i) ⊆ ⋃ c, m.starChart P f c '' chartDomain c) ∧
        (∀ x ∉ P.region, D x = x) ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        P.IsCarriedLink D (Equiv.refl _) τ := by
  have hA := m.isAtlas_starChart P f hf
  obtain ⟨τ, D, hD, hDout, -, hτ, hsub, hcar⟩ := m.exists_carriedLink h f hf
  have hnd : nd = 0 := by
    rcases nd with _ | k
    · rfl
    · exact absurd (hf (.inr (.inl 0))) (ha.1 _)
  have hnodes : nn = P.numNodes := by
    let g : Fin nn → {v // P.kind v = .node} := fun v => ⟨f (.inr (.inr v)), hf _⟩
    have hg : Bijective g := by
      refine ⟨fun a b hab => ?_, fun v => ?_⟩
      · have := f.injective (congrArg Subtype.val hab)
        simpa using this
      · obtain ⟨c, hc⟩ := f.surjective v.1
        have hk := (hf c).symm.trans (hc ▸ v.2)
        rcases c with l | d | w
        · exact absurd hk (by simp [kindOf])
        · exact absurd hk (by simp [kindOf])
        · exact ⟨w, Subtype.ext hc⟩
    rw [Canon.GraphClasper.numNodes, ← Nat.card_congr (Equiv.ofBijective g hg),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hconn := m.isConnected_carrier_clasper P f hf hc
  have hpos : 0 < nn := by
    obtain ⟨w, -, hw⟩ := ha.2 ⟨0, hc.1⟩
    rw [hnodes]
    exact Nat.card_pos_iff.2 ⟨⟨⟨w, hw⟩⟩, inferInstance⟩
  exact ⟨hconn, (GraphClasper.isAllowable_iff_of_isConnected hconn).2 ⟨hnd, hpos⟩, hnodes, τ, D,
    ⟨_, _, _, hA, rfl, hτ⟩, hsub, hDout, hD, hcar⟩

/-- **A connected allowable clasper of the other part of the library is one over star charts.**  It has the
same nodes, its neighbourhood lies in the region, and an orientation-preserving diffeomorphism,
the identity off the region, carries its framed link onto that of the clasper. -/
theorem exists_starClasper (h : m.IsCarrying ψ) (P : Canon.GraphClasper o.toOther)
    (hc : P.IsConnected) (ha : P.IsAllowable) :
    ∃ (G : GraphClasper o (∅ : Set M)) (U : Set M)
      (τ : Fin G.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = P.numNodes ∧ U ⊆ P.region ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ (∀ i, range (τ i) ⊆ U) ∧
        (∀ x ∉ P.region, D x = x) ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧ P.IsCarriedLink D e τ := by
  obtain ⟨nl, nd, nn, f, hf⟩ := exists_kindEquiv P.kind
  obtain ⟨h1, h2, h3, τ, D, h4, h5⟩ := m.exists_carriedLink_clasper h hc ha f hf
  exact ⟨m.clasper P f hf, _, τ, D, Equiv.refl _, h1, h2, h3,
    iUnion_subset (m.image_starChart_subset P f hf), h4, h5⟩

end Clasper.StarModel
