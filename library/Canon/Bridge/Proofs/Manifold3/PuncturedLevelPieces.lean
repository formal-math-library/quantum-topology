/-
The groups of the complement of a punctured level cut along the band over one of its parts.
-/
import Canon.Lemmas.FundamentalGroup.AmalgamCentre
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand
import Mathlib.Analysis.Convex.Contractible

/-!
# Two sides joined by the band over a part of a punctured level

Let `K` lie on a level with a band flow, let `Q` be a path connected clopen part of the level less
`K` whose group injects into that of the complement of `K`, and let both open sides of the level
be path connected with groups of trivial centre. Then the union of the two sides and the band over
`Q` is path connected, its group has trivial centre and receives those of the sides injectively.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.bandPart`: the union.

## Main results

* `Manifold3.SeifertIsotopy.Thin.isPathConnected_bandPart`
* `Manifold3.SeifertIsotopy.Thin.center_eq_bot_and_injective_bandPart`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology

noncomputable section

universe u

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The centre of the group of a path connected space is trivial at all points if at one. -/
theorem center_eq_bot_of_center_eq_bot [PathConnectedSpace X] {a : X}
    (h : Subgroup.center (FundamentalGroup X a) = ⊥) (b : X) :
    Subgroup.center (FundamentalGroup X b) = ⊥ := by
  set e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath b a)
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => e.injective ?_
  rw [map_one]
  refine Subgroup.mem_bot.1 (h.le (Subgroup.mem_center_iff.2 fun g => ?_))
  obtain ⟨g, rfl⟩ := e.surjective g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]

/-- A map of a path connected space is injective on groups at all points if at one. -/
theorem map_injective_of_map_injective [PathConnectedSpace X] (f : C(X, Y)) {a : X}
    (h : Injective (map f a)) (b : X) : Injective (map f b) := by
  intro u v huv
  set p := PathConnectedSpace.somePath b a
  refine (fundamentalGroupMulEquivOfPath p).injective (h ?_)
  rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath, huv]

/-- A map of a path connected space is surjective on groups at all points if at one. -/
theorem map_surjective_of_map_surjective [PathConnectedSpace X] (f : C(X, Y)) {a : X}
    (h : Surjective (map f a)) (b : X) : Surjective (map f b) := by
  intro w
  set p := PathConnectedSpace.somePath b a
  obtain ⟨u, hu⟩ := h (fundamentalGroupMulEquivOfPath (p.map f.continuous) w)
  refine ⟨(fundamentalGroupMulEquivOfPath p).symm u,
    (fundamentalGroupMulEquivOfPath (p.map f.continuous)).injective ?_⟩
  rw [← map_fundamentalGroupMulEquivOfPath, MulEquiv.apply_symm_apply, hu]

/-- A clopen subset injects on fundamental groups. -/
theorem map_subtype_injective_of_isClopen {Q : Set X} (hQ : IsClopen Q) (q : Q) :
    Injective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) q) := by
  intro u v huv
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1
    (huv : Path.Homotopic.Quotient.mk (a.map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk (b.map continuous_subtype_val))
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => ⟨H z, ((hQ.preimage H.continuous).eq_univ ⟨(0, 0), ?_⟩).ge (mem_univ z)⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun s => Subtype.ext (H.apply_zero s)
    map_one_left := fun s => Subtype.ext (H.apply_one s)
    prop' := fun s z hz => Subtype.ext (H.eq_fst s hz) }⟩
  show H (0, 0) ∈ Q
  rw [show H (0, 0) = (q : X) from (H.apply_zero 0).trans (congrArg Subtype.val a.source)]
  exact q.2

end FundamentalGroup

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type u} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ} {K : Set M}
  (hΘ : IsBandFlow h Θ t δ) (hK : K ⊆ h ⁻¹' {t}) (hh : Continuous h)
  {Q : Set ↥(h ⁻¹' {t} \ K)}

include hΘ hK

/-- The inclusion of the punctured level in the complement. -/
def puncturedInclusion (h : M → ℝ) (t : ℝ) (K : Set M) : C(↥(h ⁻¹' {t} \ K), ↥Kᶜ) :=
  ⟨fun x => ⟨x, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The open lower side with the band over a part of the level. -/
def lowerUnion (Q : Set ↥(h ⁻¹' {t} \ K)) : Set ↥Kᶜ :=
  {x : ↥Kᶜ | h x < t} ∪ levelBand hΘ hK '' (Q ×ˢ univ)

/-- The two sides and the band over a part of the level. -/
def bandPart (Q : Set ↥(h ⁻¹' {t} \ K)) : Set ↥Kᶜ :=
  sideUnion hΘ hK Q ∪ lowerUnion hΘ hK Q

/-- The band points over `Q`. -/
def bandMap (Q : Set ↥(h ⁻¹' {t} \ K)) : C(Q × ℝ, ↥Kᶜ) :=
  (levelBand hΘ hK).comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q, _)).prodMap
    (ContinuousMap.id ℝ))

/-- The band over a part of the level injects when the part does. -/
theorem map_bandMap_injective [PathConnectedSpace Q] (hQ : IsClopen Q)
    (hinj : ∀ p, Injective (FundamentalGroup.map (puncturedInclusion h t K) p)) (a : Q × ℝ) :
    Injective (FundamentalGroup.map (bandMap hΘ hK Q) a) := by
  obtain ⟨q, -⟩ := a
  refine FundamentalGroup.map_injective_of_map_injective _ (a := (q, (0 : ℝ))) ?_ _
  have hzero : ∀ f : C(Q, ↥Kᶜ), f = (puncturedInclusion h t K).comp
      ⟨Subtype.val, continuous_subtype_val⟩ → Injective (FundamentalGroup.map f q) := by
    rintro f rfl u v huv
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at huv
    exact FundamentalGroup.map_subtype_injective_of_isClopen hQ q (hinj _ huv)
  intro u v huv
  obtain ⟨u, rfl⟩ := (FundamentalGroup.fstMulEquiv q (0 : ℝ)).symm.surjective u
  obtain ⟨v, rfl⟩ := (FundamentalGroup.fstMulEquiv q (0 : ℝ)).symm.surjective v
  rw [FundamentalGroup.fstMulEquiv_symm_apply, FundamentalGroup.fstMulEquiv_symm_apply] at huv ⊢
  refine congrArg _ (hzero _ (ContinuousMap.ext fun y => Subtype.ext (levelBand_zero hΘ hK y.1))
    (((FundamentalGroup.map_comp_apply (bandMap hΘ hK Q) _ q u).trans huv).trans
      (FundamentalGroup.map_comp_apply (bandMap hΘ hK Q) _ q v).symm))

/-- The lower union is the upper one for the reversed height. -/
theorem exists_lowerUnion_eq (Q : Set ↥(h ⁻¹' {t} \ K)) :
    ∃ (hK' : K ⊆ (fun x => -h x) ⁻¹' {-t}) (Q' : Set ↥((fun x => -h x) ⁻¹' {-t} \ K)),
      lowerUnion hΘ hK Q = sideUnion hΘ.neg hK' Q' := by
  have hK' : K ⊆ (fun x => -h x) ⁻¹' {-t} := fun x hx => congrArg Neg.neg (hK hx)
  let e : ↥((fun x => -h x) ⁻¹' {-t} \ K) → ↥(h ⁻¹' {t} \ K) := fun p =>
    ⟨p, neg_injective p.2.1, p.2.2⟩
  refine ⟨hK', e ⁻¹' Q, ?_⟩
  have hflip : ∀ s, bandShift δ (-s) = -bandShift δ s := fun s => by
    simp [bandShift, neg_div]
  ext x
  refine or_congr ⟨fun hx => show -t < -h x from neg_lt_neg hx,
    fun (hx : -t < -h x) => show h x < t from neg_lt_neg_iff.1 hx⟩ ?_
  constructor
  · rintro ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩
    refine ⟨(⟨p, congrArg Neg.neg p.2.1, p.2.2⟩, -s), ⟨hp, trivial⟩, Subtype.ext ?_⟩
    show Θ (-bandShift δ (-s)) p = Θ (bandShift δ s) p
    rw [hflip, neg_neg]
  · rintro ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩
    refine ⟨(e p, -s), ⟨hp, trivial⟩, Subtype.ext ?_⟩
    show Θ (bandShift δ (-s)) p = Θ (-bandShift δ s) p
    rw [hflip]

variable [TopologicalSpace.MetrizableSpace M]
include hh

/-- A side with the band over a part has the trivial centre of the side. -/
theorem center_sideUnion (hKc : IsClosed K) (hQ : Q.Nonempty)
    (hside : IsPathConnected {x : M | t < h x})
    (hcentre : ∀ x : {x : M | t < h x}, Subgroup.center (FundamentalGroup _ x) = ⊥) :
    IsPathConnected (sideUnion hΘ hK Q) ∧
      ∀ a, Subgroup.center (FundamentalGroup ↥(sideUnion hΘ hK Q) a) = ⊥ := by
  have hW := isPathConnected_sideUnion hΘ hK hh (Q := Q) hKc hside
  have := isPathConnected_iff_pathConnectedSpace.1 hW
  obtain ⟨q, hq⟩ := hQ
  have hhigh : h (levelBand hΘ hK (q, 1)) = t + δ / 2 := by
    rw [levelBand_height hΘ hK (q, 1), bandShift]
    norm_num
    ring
  have := hΘ.pos
  let x : {x : M | t < h x} := ⟨levelBand hΘ hK (q, 1), show t < _ by rw [hhigh]; linarith⟩
  refine ⟨hW, FundamentalGroup.center_eq_bot_of_center_eq_bot (a := sideMap hΘ hK Q x) ?_⟩
  set e := MulEquiv.ofBijective _ (bijective_map_sideUnion hΘ hK hh (Q := Q) hKc x hhigh.ge)
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => e.symm.injective ?_
  rw [map_one]
  refine Subgroup.mem_bot.1 ((hcentre x).le (Subgroup.mem_center_iff.2 fun g => e.injective ?_))
  rw [map_mul, map_mul, e.apply_symm_apply, Subgroup.mem_center_iff.1 hz]

variable (hup : IsPathConnected {x : M | t < h x}) (hdown : IsPathConnected {x : M | h x < t})
include hup hdown

/-- The two sides joined by the band are path connected. -/
theorem isPathConnected_bandPart (hKc : IsClosed K) (hQ : Q.Nonempty) :
    IsPathConnected (bandPart hΘ hK Q) := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨hK', Q', hQ'⟩ := exists_lowerUnion_eq hΘ hK Q
  have h2 : IsPathConnected (lowerUnion hΘ hK Q) := by
    rw [hQ']
    exact isPathConnected_sideUnion hΘ.neg hK' hh.neg hKc
      (by simpa only [neg_lt_neg_iff] using hdown)
  exact (isPathConnected_sideUnion hΘ hK hh hKc hup).union h2
    ⟨levelBand hΘ hK (q, 0), Or.inr ⟨_, ⟨hq, trivial⟩, rfl⟩, Or.inr ⟨_, ⟨hq, trivial⟩, rfl⟩⟩

/-- **The union of the sides over one part.** -/
theorem center_eq_bot_and_injective_bandPart (hKc : IsClosed K) (hQ : IsClopen Q)
    (hQc : IsPathConnected Q)
    (hinj : ∀ p, Injective (FundamentalGroup.map (puncturedInclusion h t K) p))
    (hcu : ∀ x : {x : M | t < h x}, Subgroup.center (FundamentalGroup _ x) = ⊥)
    (hcd : ∀ x : {x : M | h x < t}, Subgroup.center (FundamentalGroup _ x) = ⊥) :
    (∀ a, Subgroup.center (FundamentalGroup ↥(bandPart hΘ hK Q) a) = ⊥) ∧
      ∀ a : sideUnion hΘ hK Q, Injective (FundamentalGroup.map
        (ContinuousMap.inclusion subset_union_left :
          C(sideUnion hΘ hK Q, bandPart hΘ hK Q)) a) := by
  have hne : Q.Nonempty := hQc.nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 hQc
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_bandPart hΘ hK hh hup hdown hKc hne)
  obtain ⟨q, hq⟩ := hne
  let W : Bool → Set ↥Kᶜ := fun b => cond b (sideUnion hΘ hK Q) (lowerUnion hΘ hK Q)
  have hWsub : ∀ b, W b ⊆ bandPart hΘ hK Q := fun b => by
    cases b
    exacts [subset_union_right, subset_union_left]
  have hbe := isOpenEmbedding_levelBand hΘ hK hh hKc
  have hWo : ∀ b, IsOpen (W b) := fun b => by
    have hb := hbe.isOpenMap _ (hQ.2.prod (isOpen_univ (X := ℝ)))
    cases b
    exacts [(isOpen_lt (hh.comp continuous_subtype_val) continuous_const).union hb,
      (isOpen_lt continuous_const (hh.comp continuous_subtype_val)).union hb]
  have hWc : ∀ b, IsPathConnected (W b) ∧
      ∀ a, Subgroup.center (FundamentalGroup ↥(W b) a) = ⊥ := fun b => by
    cases b
    · obtain ⟨hK', Q', hQ'⟩ := exists_lowerUnion_eq hΘ hK Q
      have hne' : Q'.Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty] at hcon
        have h0 : levelBand hΘ hK (q, 0) ∈ lowerUnion hΘ hK Q :=
          Or.inr ⟨_, ⟨hq, trivial⟩, rfl⟩
        rw [hQ', hcon] at h0
        rcases h0 with h0 | ⟨a, ⟨ha, -⟩, -⟩
        · exact absurd (show -t < -h (levelBand hΘ hK (q, 0)) from h0) (by
            rw [levelBand_height hΘ hK (q, 0), bandShift]; simp)
        · exact ha
      show IsPathConnected (lowerUnion hΘ hK Q) ∧
        ∀ a, Subgroup.center (FundamentalGroup ↥(lowerUnion hΘ hK Q) a) = ⊥
      rw [hQ']
      refine center_sideUnion hΘ.neg hK' hh.neg hKc hne'
        (by simpa only [neg_lt_neg_iff] using hdown) ?_
      rw [show {x : M | -t < -h x} = {x | h x < t} from
        Set.ext fun x => (neg_lt_neg_iff : -t < -h x ↔ h x < t)]
      exact hcd
    · exact center_sideUnion hΘ hK hh hKc ⟨q, hq⟩ hup hcu
  have := fun b => isPathConnected_iff_pathConnectedSpace.1 (hWc b).1
  have hWe : ∀ b, levelBand hΘ hK '' (Q ×ˢ univ) ⊆ W b := fun b => by
    cases b <;> exact subset_union_right
  have hjm : ∀ b a, bandMap hΘ hK Q a ∈ W b := fun b a =>
    hWe b ⟨(a.1.1, a.2), ⟨a.1.2, trivial⟩, rfl⟩
  let i : ∀ b, C(↥(W b), ↥(bandPart hΘ hK Q)) := fun b => ContinuousMap.inclusion (hWsub b)
  let j : ∀ b, C(Q × ℝ, ↥(W b)) := fun b =>
    ⟨fun a => ⟨bandMap hΘ hK Q a, hjm b a⟩, (bandMap hΘ hK Q).continuous.subtype_mk _⟩
  have hj : ∀ b, Injective (FundamentalGroup.map (j b) (⟨q, hq⟩, (1 : ℝ))) := fun b u v huv => by
    let val : C(↥(W b), ↥Kᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
    refine map_bandMap_injective hΘ hK hQ hinj (⟨q, hq⟩, (1 : ℝ)) ?_
    exact ((FundamentalGroup.map_comp_apply val (j b) _ u).trans
      (congrArg (FundamentalGroup.map val _) huv)).trans
        (FundamentalGroup.map_comp_apply val (j b) _ v).symm
  have key := FundamentalGroup.center_eq_bot_and_injective_of_openEmbeddings
    (W := fun b => ↥(W b)) i
    (fun b => ⟨IsEmbedding.inclusion (hWsub b), by
      show IsOpen (range (Set.inclusion (hWsub b)))
      rw [range_inclusion]
      exact (hWo b).preimage continuous_subtype_val⟩)
    j (fun _ _ => rfl)
    (eq_univ_of_forall fun y => y.2.imp (fun hy => ⟨⟨y, hy⟩, rfl⟩) fun hy => ⟨⟨y, hy⟩, rfl⟩)
    (by
      rintro y ⟨⟨⟨a, ha⟩, rfl⟩, ⟨⟨b, hb⟩, hbe'⟩⟩
      have hab : a = b := (congrArg Subtype.val hbe').symm
      subst hab
      obtain ⟨⟨p, s⟩, ⟨hp, -⟩, hps⟩ : a ∈ levelBand hΘ hK '' (Q ×ˢ univ) := by
        rcases ha with ha | ha
        · exact hb.resolve_left fun hb' => lt_irrefl t ((show t < h a from ha).trans hb')
        · exact ha
      exact ⟨(⟨p, hp⟩, s), Subtype.ext hps⟩)
    (IsEmbedding.of_comp (((i true).comp (j true)).continuous) continuous_subtype_val
      (hbe.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)))
    (⟨q, hq⟩, (1 : ℝ)) hj fun b => (hWc b).2 _
  refine ⟨FundamentalGroup.center_eq_bot_of_center_eq_bot key.1, fun a => ?_⟩
  refine FundamentalGroup.map_injective_of_map_injective (X := ↥(W true)) (i true)
    (a := j true (⟨q, hq⟩, (1 : ℝ))) (fun u v huv => key.2 true ?_) a
  rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.mapOfEq_rfl_apply]
  exact huv

end Manifold3.SeifertIsotopy.Thin

end
