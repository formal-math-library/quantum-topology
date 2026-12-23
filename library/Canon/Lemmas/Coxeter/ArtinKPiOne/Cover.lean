import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.Coxeter.Deligne.Cover

/-!
# The covering space of the orbit space over the interior of the Tits cone

For every Coxeter matrix the space `A × D`, with `A` the Artin group and `D` the fundamental
domain of pairs over the interior of the Tits cone, is topologised by the sheets
`p ↦ (a ũ, u⁻¹ p)` on the pairs `p` whose element `u` is shortest among those adjacent to the
real part. The sheets are open embeddings and the projection to the orbit space is a quotient
covering map with group `A`.

* `CoxeterMatrix.TubeCover`, `CoxeterMatrix.tubeSheet`: the space and its sheets.
* `CoxeterMatrix.isOpenMap_tubeSheet`: the sheets are open.
* `CoxeterMatrix.isQuotientCoveringMap_tubeProj`: the covering.
* `CoxeterMatrix.continuous_folded`, `CoxeterMatrix.continuous_developed`: the folded real part
  and the developing map.
-/

open Filter Topology

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The points of the covering space: an element of the Artin group and a point of the
fundamental domain over the interior of the Tits cone. -/
structure TubeCover where
  /-- The element of the Artin group. -/
  deck : M.BraidGroup
  /-- The point of the fundamental domain. -/
  base : M.sphericalPairs

/-- The Artin group acts on the covering space by left multiplication. -/
instance : MulAction M.BraidGroup M.TubeCover where
  smul g e := ⟨g * e.deck, e.base⟩
  one_smul e := congrArg (TubeCover.mk · e.base) (one_mul e.deck)
  mul_smul g h e := congrArg (TubeCover.mk · e.base) (mul_assoc g h e.deck)

/-- The action multiplies the element. -/
theorem tubeCover_smul (g : M.BraidGroup) (e : M.TubeCover) : g • e = ⟨g * e.deck, e.base⟩ := rfl

variable [Fintype B] [DecidableEq B]

/-- The pairs over the interior whose element has no right descent among the vanishing
coordinates. -/
def tubeStar : Set ((B → ℝ) × (B → ℝ)) :=
  {p | p ∈ M.tubeComplement ∧ ∀ s ∈ zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1,
    ¬M.toCoxeterSystem.IsRightDescent (M.chamberIndex p) s}

/-- The fundamental domain lies in the star. -/
theorem sphericalPairs_subset_tubeStar : M.sphericalPairs ⊆ M.tubeStar := fun q hq =>
  ⟨M.sphericalPairs_subset hq, fun s _ => by
    rw [M.chamberIndex_of_mem hq]; exact M.toCoxeterSystem.not_isRightDescent_one s⟩

/-- The star is open in the complement. -/
theorem eventually_mem_tubeStar {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeStar) :
    ∀ᶠ p' in 𝓝 p, p' ∈ M.tubeComplement → p' ∈ M.tubeStar := by
  refine (M.eventually_chamberIndex hp.1).mono fun p' h hp' => ⟨hp', fun s hs hd => ?_⟩
  obtain ⟨v, hv, he, hsub, hnd⟩ := h hp'
  have hs' : M.simple s ∈ M.toCoxeterSystem.parabolicSubgroup
      (zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1) :=
    Subgroup.subset_closure ⟨s, hsub hs, congrFun M.toCoxeterSystem_simple s⟩
  have h1 := M.length_mul_of_forall_not_isRightDescent hp.2 hv
  have h2 := M.length_mul_of_forall_not_isRightDescent hp.2 (Subgroup.mul_mem _ hv hs')
  have h3 := M.toCoxeterSystem.isRightDescent_iff.1 hd
  have h4 := mt M.toCoxeterSystem.isRightDescent_iff.2 (hnd s hs)
  rw [he, M.toCoxeterSystem_simple, mul_assoc] at h3
  rw [M.toCoxeterSystem_simple] at h4
  omega

/-- The sheet of the covering space labelled by `a`. -/
noncomputable def tubeSheet (a : M.BraidGroup) (p : M.tubeStar) : M.TubeCover :=
  ⟨a * M.positiveLift (M.chamberIndex p.1),
    ⟨M.pairAct (M.chamberIndex p.1)⁻¹ p.1, M.pairAct_chamberIndex_mem p.2.1⟩⟩

/-- The topology of the covering space: the finest for which all the sheets are continuous. -/
@[implicit_reducible]
noncomputable def tubeTopology : TopologicalSpace M.TubeCover :=
  ⨆ a, TopologicalSpace.coinduced (M.tubeSheet a) inferInstance

noncomputable instance : TopologicalSpace M.TubeCover := M.tubeTopology

/-- A set is open exactly when all its preimages in the sheets are. -/
theorem isOpen_tubeCover_iff {U : Set M.TubeCover} :
    IsOpen U ↔ ∀ a, IsOpen (M.tubeSheet a ⁻¹' U) := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun a => isOpen_coinduced

/-- A map out of the covering space is continuous when it is so on the sheets. -/
theorem continuous_tubeCover_dom {Y : Type*} [TopologicalSpace Y] {f : M.TubeCover → Y}
    (h : ∀ a, Continuous (f ∘ M.tubeSheet a)) : Continuous f :=
  continuous_def.2 fun _ hU => M.isOpen_tubeCover_iff.2 fun a => hU.preimage (h a)

/-- The sheets are continuous. -/
theorem continuous_tubeSheet (a : M.BraidGroup) : Continuous (M.tubeSheet a) :=
  continuous_def.2 fun _ hU => M.isOpen_tubeCover_iff.1 hU a

/-- The action moves the sheets to one another. -/
theorem smul_tubeSheet (g a : M.BraidGroup) (p : M.tubeStar) :
    g • M.tubeSheet a p = M.tubeSheet (g * a) p :=
  congrArg (TubeCover.mk · _) (mul_assoc g a _).symm

/-- The action on the covering space is continuous. -/
instance : ContinuousConstSMul M.BraidGroup M.TubeCover where
  continuous_const_smul g := M.continuous_tubeCover_dom fun a => by
    rw [show (g • ·) ∘ M.tubeSheet a = M.tubeSheet (g * a) from funext (M.smul_tubeSheet g a)]
    exact M.continuous_tubeSheet _

/-- The developing map: the base point moved by the element. -/
noncomputable def developed (e : M.TubeCover) : (B → ℝ) × (B → ℝ) :=
  M.pairAct (BraidGroup.toCoxeterGroup M e.deck) e.base.1

/-- The developing map on a sheet. -/
theorem developed_tubeSheet (a : M.BraidGroup) (p : M.tubeStar) :
    M.developed (M.tubeSheet a p) = M.pairAct (BraidGroup.toCoxeterGroup M a) p.1 := by
  simp only [developed, tubeSheet, map_mul, M.toCoxeterGroup_positiveLift, ← pairAct_mul]
  rw [mul_assoc, mul_inv_cancel, mul_one]

/-- The developing map is continuous. -/
theorem continuous_developed : Continuous M.developed :=
  M.continuous_tubeCover_dom fun a => by
    rw [show M.developed ∘ M.tubeSheet a = fun p => M.pairAct (BraidGroup.toCoxeterGroup M a) p.1
      from funext (M.developed_tubeSheet a)]
    exact (M.continuous_pairAct _).comp continuous_subtype_val

/-- The folded real part varies continuously. -/
theorem continuousAt_folded {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) :
    ContinuousWithinAt (fun p' => (M.pairAct (M.chamberIndex p')⁻¹ p').1) M.tubeComplement p := by
  intro U hU
  rw [mem_map]
  set u := M.chamberIndex p with hu
  set J := zeroSet (M.pairAct u⁻¹ p).1 with hJ
  have := (M.pairAct_chamberIndex_mem hp).2
  have hev : ∀ᶠ p' in 𝓝 p, ∀ v : M.toCoxeterSystem.parabolicSubgroup J,
      (M.pairAct (u * v.1)⁻¹ p').1 ∈ U := by
    refine eventually_all.2 fun v => ?_
    refine (continuous_fst.comp (M.continuous_pairAct _)).continuousAt.eventually_mem ?_
    convert hU using 2
    rw [Function.comp_apply, mul_inv_rev, pairAct_mul]
    exact M.dualTitsRepresentation_eq_self (inv_mem v.2)
  filter_upwards [nhdsWithin_le_nhds (M.eventually_chamberIndex hp), nhdsWithin_le_nhds hev,
    self_mem_nhdsWithin] with p' h h' hp'
  obtain ⟨v, hv, he, -⟩ := h hp'
  simp only [Set.mem_preimage, he]
  exact h' ⟨v, hv⟩

/-- The folded real part is continuous on the covering space. -/
theorem continuous_folded : Continuous fun e : M.TubeCover => e.base.1.1 :=
  M.continuous_tubeCover_dom fun a => continuous_iff_continuousAt.2 fun p => by
    exact ((continuousWithinAt_iff_continuousAt_domRestrict _ p.2).1
      ((M.continuousAt_folded p.2.1).mono (fun q hq => hq.1 : M.tubeStar ⊆ M.tubeComplement)))

/-- When two sheets give one point. -/
theorem tubeSheet_eq_iff {a a' : M.BraidGroup} {p p' : M.tubeStar} :
    M.tubeSheet a p = M.tubeSheet a' p' ↔
      M.pairAct (BraidGroup.toCoxeterGroup M (a⁻¹ * a')) p'.1 = p.1 ∧
      a * M.positiveLift (BraidGroup.toCoxeterGroup M (a⁻¹ * a') * M.chamberIndex p'.1) =
        a' * M.positiveLift (M.chamberIndex p'.1) := by
  set w := BraidGroup.toCoxeterGroup M (a⁻¹ * a') with hw
  constructor
  · intro h
    have h1 : a * M.positiveLift (M.chamberIndex p.1) =
        a' * M.positiveLift (M.chamberIndex p'.1) := congrArg TubeCover.deck h
    have h2 : M.pairAct (M.chamberIndex p.1)⁻¹ p.1 = M.pairAct (M.chamberIndex p'.1)⁻¹ p'.1 :=
      congrArg (fun e : M.TubeCover => e.base.1) h
    have hc : M.chamberIndex p.1 = w * M.chamberIndex p'.1 := by
      have h := congrArg (fun g => BraidGroup.toCoxeterGroup M (a⁻¹ * g)) h1
      simpa [hw, M.toCoxeterGroup_positiveLift, ← mul_assoc] using h
    refine ⟨?_, by rw [← hc]; exact h1⟩
    calc M.pairAct w p'.1
        = M.pairAct (M.chamberIndex p.1) (M.pairAct (M.chamberIndex p'.1)⁻¹ p'.1) := by
          rw [← pairAct_mul, hc, mul_assoc, mul_inv_cancel, mul_one]
      _ = p.1 := by rw [← h2, ← pairAct_mul, mul_inv_cancel, pairAct_one]
  · rintro ⟨h1, h2⟩
    have hc : M.chamberIndex p.1 = w * M.chamberIndex p'.1 := by
      rw [← h1]
      exact M.chamberIndex_pairAct p'.2.1 w
    simp only [tubeSheet, TubeCover.mk.injEq, Subtype.mk.injEq]
    refine ⟨hc ▸ h2, ?_⟩
    rw [hc, ← h1, mul_inv_rev, pairAct_mul, pairAct_inv_self]

/-- The sheets are injective. -/
theorem tubeSheet_injective (a : M.BraidGroup) : Function.Injective (M.tubeSheet a) :=
  fun p p' h => by
    obtain ⟨h1, -⟩ := M.tubeSheet_eq_iff.1 h
    rw [inv_mul_cancel, map_one, pairAct_one] at h1
    exact Subtype.ext h1.symm

/-- Every point lies in the sheet of its own element, at its own base point. -/
theorem tubeSheet_deck_base (e : M.TubeCover) :
    M.tubeSheet e.deck ⟨e.base.1, M.sphericalPairs_subset_tubeStar e.base.2⟩ = e := by
  obtain ⟨b, q, hq⟩ := e
  have hc := M.chamberIndex_of_mem hq
  simp only [tubeSheet, TubeCover.mk.injEq, Subtype.mk.injEq]
  exact ⟨by rw [hc, positiveLift_one, mul_one], by rw [hc, inv_one, pairAct_one]⟩

/-- The sheets are open maps. -/
theorem isOpenMap_tubeSheet (a : M.BraidGroup) : IsOpenMap (M.tubeSheet a) := by
  intro U hU
  refine M.isOpen_tubeCover_iff.2 fun a' => isOpen_iff_mem_nhds.2 fun p' hp' => ?_
  obtain ⟨p, hpU, hpp'⟩ := hp'
  obtain ⟨h1, h2⟩ := M.tubeSheet_eq_iff.1 hpp'
  set w := BraidGroup.toCoxeterGroup M (a⁻¹ * a')
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  have hwc : Continuous fun r : M.tubeStar => M.pairAct w r.1 :=
    (M.continuous_pairAct w).comp continuous_subtype_val
  have hev1 : ∀ᶠ r : M.tubeStar in 𝓝 p', M.pairAct w r.1 ∈ O :=
    hwc.continuousAt.eventually_mem (hO.mem_nhds (h1 ▸ hpU))
  have hev2 := hwc.continuousAt.eventually (M.eventually_mem_tubeStar (h1 ▸ p.2))
  have hev3 := (continuous_subtype_val.continuousAt (x := p')).eventually
    (M.eventually_chamberIndex p'.2.1)
  filter_upwards [hev1, hev2, hev3] with r hr hr' hr''
  obtain ⟨v, hv, he, -⟩ := hr'' r.2.1
  refine ⟨⟨_, hr' (M.pairAct_mem_tubeComplement w r.2.1)⟩, hr, M.tubeSheet_eq_iff.2 ⟨rfl, ?_⟩⟩
  have hwp : M.chamberIndex p.1 = w * M.chamberIndex p'.1 := by
    rw [← h1, M.chamberIndex_pairAct p'.2.1]
  have hz : M.pairAct (M.chamberIndex p.1)⁻¹ p.1 = M.pairAct (M.chamberIndex p'.1)⁻¹ p'.1 := by
    rw [hwp, ← h1, mul_inv_rev, pairAct_mul, pairAct_inv_self]
  have hl1 : M.toCoxeterSystem.length (w * M.chamberIndex p'.1 * v) =
      M.toCoxeterSystem.length (w * M.chamberIndex p'.1) + M.toCoxeterSystem.length v := by
    rw [← hwp]
    exact M.length_mul_of_forall_not_isRightDescent (fun s hs => p.2.2 s (hz.symm ▸ hs)) hv
  have hl2 := M.length_mul_of_forall_not_isRightDescent p'.2.2 hv
  rw [he, ← mul_assoc, M.positiveLift_mul hl1, M.positiveLift_mul hl2, ← mul_assoc, h2,
    mul_assoc]

/-- The projection of the covering space to the orbit space. -/
noncomputable def tubeProj (e : M.TubeCover) :
    M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement :=
  Quotient.mk _ ⟨e.base.1, M.tubeArrangementComplement_eq.ge (M.sphericalPairs_subset e.base.2)⟩

/-- The projection is a quotient covering map with the Artin group as group. -/
theorem isQuotientCoveringMap_tubeProj : IsQuotientCoveringMap M.tubeProj M.BraidGroup := by
  set Y := M.tubeArrangementComplement
  set π := Quotient.mk (M.dualTitsRepresentation.diagonalOrbitSetoid Y)
  have hY : Y = M.tubeComplement := M.tubeArrangementComplement_eq
  let ι : M.tubeStar → Y := fun p => ⟨p.1, hY.ge p.2.1⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val .subtypeVal,
      isOpen_iff_mem_nhds.2 fun y ⟨p, hp⟩ => ?_⟩
    subst hp
    filter_upwards [(continuous_subtype_val.continuousAt (x := ι p)).eventually
      (M.eventually_mem_tubeStar p.2)] with z hz
    exact ⟨⟨z.1, hz (hY.le z.2)⟩, rfl⟩
  have hπ : ∀ (y z : Y) (w : M.Group), M.pairAct w y.1 = z.1 → π y = π z :=
    fun y z w h => Quotient.sound ⟨w, h⟩
  have hπo : IsOpenMap π := by
    intro U hU
    change IsOpen (π ⁻¹' (π '' U))
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    have h : π ⁻¹' (π '' (Subtype.val ⁻¹' O)) =
        ⋃ w : M.Group, (fun y : Y => M.pairAct w y.1) ⁻¹' O := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨w, hw⟩ : (M.dualTitsRepresentation.diagonalOrbitSetoid Y).r y z :=
          Quotient.exact hzy.symm
        exact ⟨w, by rwa [show M.pairAct w y.1 = z.1 from hw]⟩
      · rintro ⟨w, hw⟩
        have hy : y.1 ∈ M.tubeComplement := hY.le y.2
        have hwy : M.pairAct w y.1 ∈ Y := hY.ge (M.pairAct_mem_tubeComplement w hy)
        exact ⟨⟨_, hwy⟩, hw, (hπ _ _ w rfl).symm⟩
    rw [h]
    exact isOpen_iUnion fun w =>
      hO.preimage ((M.continuous_pairAct w).comp continuous_subtype_val)
  have hsheet : ∀ a, M.tubeProj ∘ M.tubeSheet a = π ∘ ι := fun a => funext fun p =>
    (hπ (ι p) _ (M.chamberIndex p.1)⁻¹ rfl).symm
  have hcont : Continuous M.tubeProj := M.continuous_tubeCover_dom fun a => by
    rw [hsheet]; exact continuous_quotient_mk'.comp hι.continuous
  have hopen : IsOpenMap M.tubeProj := fun U hU => by
    have h : M.tubeProj '' U = ⋃ a, (M.tubeProj ∘ M.tubeSheet a) '' (M.tubeSheet a ⁻¹' U) := by
      ext z
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e.deck, _, by rw [M.tubeSheet_deck_base]; exact he,
          by rw [M.tubeSheet_deck_base]⟩
      · rintro ⟨a, p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [h]
    exact isOpen_iUnion fun a =>
      hsheet a ▸ (hπo.comp hι.isOpenMap) _ (hU.preimage (M.continuous_tubeSheet a))
  have hsurj : Function.Surjective M.tubeProj := by
    intro z
    induction z using Quotient.inductionOn with
    | _ v =>
      have hv : v.1 ∈ M.tubeComplement := hY.le v.2
      exact ⟨⟨1, _, M.pairAct_chamberIndex_mem hv⟩, (hπ v _ (M.chamberIndex v.1)⁻¹ rfl).symm⟩
  refine
    { toIsQuotientMap := (IsOpenQuotientMap.mk hsurj hcont hopen).isQuotientMap
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨w, hw⟩ := Quotient.exact h
      obtain ⟨b₁, q₁, hq₁⟩ := e₁
      obtain ⟨b₂, q₂, hq₂⟩ := e₂
      have hact : M.pairAct w q₁ = q₂ := hw
      obtain rfl := M.eq_one_of_pairAct_mem hq₁.1 (hact ▸ hq₂.1)
      rw [pairAct_one] at hact
      subst hact
      exact ⟨b₁ * b₂⁻¹, congrArg (TubeCover.mk · _) (inv_mul_cancel_right b₁ b₂)⟩
    · rintro ⟨g, rfl⟩
      rfl
  · intro e
    have hq : e.base.1 ∈ M.tubeComplement := M.sphericalPairs_subset e.base.2
    set H := M.toCoxeterSystem.parabolicSubgroup (zeroSet e.base.1.1)
    have : Finite H := e.base.2.2
    have hsep : ∀ w : M.Group, ∃ G : Set ((B → ℝ) × (B → ℝ)), IsOpen G ∧ e.base.1 ∈ G ∧
        ∀ x ∈ G, M.pairAct w x ∈ G → w = 1 := by
      intro w
      by_cases hw : w = 1
      · exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => hw⟩
      obtain ⟨G, G', hG, hG', hpG, hpG', hGG⟩ :=
        t2_separation fun h => hw (M.eq_one_of_pairAct_eq_tube hq h.symm)
      exact ⟨G ∩ M.pairAct w ⁻¹' G', hG.inter (hG'.preimage (M.continuous_pairAct w)),
        ⟨hpG, hpG'⟩, fun x hx hwx => absurd hwx.1 fun h => Set.disjoint_left.1 hGG h hx.2⟩
    choose G hG hGmem hGsep using hsep
    obtain ⟨O, hOsub, hO, hOmem⟩ :=
      eventually_nhds_iff.1 (M.eventually_chamberIndex_of_mem e.base.2)
    let U : Set M.tubeStar := Subtype.val ⁻¹' ((⋂ v : H, G v.1) ∩ O)
    have hU : IsOpen U :=
      ((isOpen_iInter_of_finite fun v : H => hG v.1).inter hO).preimage continuous_subtype_val
    refine ⟨M.tubeSheet e.deck '' U, (M.isOpenMap_tubeSheet _ U hU).mem_nhds
      ⟨⟨e.base.1, M.sphericalPairs_subset_tubeStar e.base.2⟩,
        ⟨Set.mem_iInter.2 fun v => hGmem _, hOmem⟩, M.tubeSheet_deck_base e⟩, ?_⟩
    rintro g ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨p', hp', heq⟩⟩
    have heq' : M.tubeSheet e.deck p' = M.tubeSheet (g * e.deck) p :=
      heq.trans (M.smul_tubeSheet _ _ _)
    obtain ⟨h1, h2⟩ := M.tubeSheet_eq_iff.1 heq'
    set w := BraidGroup.toCoxeterGroup M (e.deck⁻¹ * (g * e.deck))
    have hwH : w ∈ H := by
      have hm := (hOsub _ hp'.2 p'.2.1).1
      rw [← h1, M.chamberIndex_pairAct p.2.1] at hm
      exact (Subgroup.mul_mem_cancel_right _ (hOsub _ hp.2 p.2.1).1).1 hm
    have hw := hGsep w p.1 (Set.mem_iInter.1 hp.1 ⟨w, hwH⟩)
      (by rw [h1]; exact Set.mem_iInter.1 hp'.1 ⟨w, hwH⟩)
    rw [hw, one_mul] at h2
    exact mul_eq_right.1 (mul_right_cancel h2).symm

end CoxeterMatrix
