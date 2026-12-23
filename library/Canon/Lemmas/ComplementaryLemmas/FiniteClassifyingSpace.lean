/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Homotopy.Lifting

/-!
# A classifying space of a finite group

A finite group `G` acts on the injective families of continuous functions on the unit interval that
are indexed by `G`.  The action is free, and the space of these families is contractible, so the
quotient is an Eilenberg–MacLane space with fundamental group `G`.
-/

open Set Topology unitInterval

universe u

noncomputable section

namespace ComplementaryLemmas.FiniteClassifyingSpace

variable (G : Type u)

/-- The injective families, indexed by `G`, of continuous functions on the unit interval. -/
def Families : Type u := {f : G → C(I, ℝ) // Function.Injective f}

/-- The families carry the topology of the product of the function spaces. -/
instance : TopologicalSpace (Families G) := inferInstanceAs (TopologicalSpace (Subtype _))

/-- The space of families is Hausdorff. -/
instance : T2Space (Families G) := inferInstanceAs (T2Space (Subtype _))

variable {G}

/-- The functions of a family at the time `t` of the contraction: each function is compressed to
`[0, 1 / (1 + t)]` and scaled by `1 - t`, and a ramp of slope proportional to `t * c k` is added on
the rest of the interval. -/
def contraction (c : G → ℝ) (t : I) (f : Families G) (k : G) : C(I, ℝ) where
  toFun x := (1 - t) * f.1 k (projIcc 0 1 zero_le_one ((1 + (t : ℝ)) * x)) +
    t * c k * max 0 ((1 + (t : ℝ)) * x - 1)

/-- The functions stay distinct during the contraction. -/
lemma injective_contraction {c : G → ℝ} (hc : Function.Injective c) (t : I) (f : Families G) :
    Function.Injective (contraction c t f) := by
  intro k l h
  rcases t.2.2.eq_or_lt with ht | ht
  · have h1 := DFunLike.congr_fun h 1
    simp only [contraction, ContinuousMap.coe_mk, ht] at h1
    norm_num at h1
    exact hc h1
  · refine f.2 (ContinuousMap.ext fun y => ?_)
    have ht' : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
    have hy : (1 + (t : ℝ)) * (y / (1 + t)) = y := mul_div_cancel₀ _ ht'.ne'
    have h1 := DFunLike.congr_fun h ⟨y / (1 + t), div_nonneg y.2.1 ht'.le,
      (div_le_one ht').2 (by linarith [y.2.2, t.2.1])⟩
    simp only [contraction, ContinuousMap.coe_mk, hy, projIcc_val,
      max_eq_left (sub_nonpos.2 y.2.2), mul_zero, add_zero] at h1
    exact mul_left_cancel₀ (sub_pos.2 ht).ne' h1

/-- The functions of the contraction depend continuously on the time and on the family. -/
lemma continuous_contraction (c : G → ℝ) (k : G) :
    Continuous fun p : I × Families G => contraction c p.1 p.2 k := by
  have h : Continuous fun f : Families G => f.1 k :=
    (continuous_apply k).comp (continuous_subtype_val (p := Function.Injective))
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun q : (I × Families G) × I =>
      q.1.2.1 k (projIcc 0 1 zero_le_one ((1 + (q.1.1 : ℝ)) * q.2)) :=
    (h.comp (continuous_snd.comp continuous_fst)).eval (by fun_prop)
  show Continuous fun q : (I × Families G) × I =>
    (1 - (q.1.1 : ℝ)) * q.1.2.1 k (projIcc 0 1 zero_le_one ((1 + (q.1.1 : ℝ)) * q.2)) +
      q.1.1 * c k * max 0 ((1 + (q.1.1 : ℝ)) * q.2 - 1)
  fun_prop

/-- The space of families is contractible. -/
instance [Countable G] : ContractibleSpace (Families G) := by
  obtain ⟨e, he⟩ := exists_injective_nat G
  let c : G → ℝ := fun k => e k
  have hc : Function.Injective c := Nat.cast_injective.comp he
  let F : C(I × Families G, Families G) :=
    ⟨fun p => ⟨contraction c p.1 p.2, injective_contraction hc p.1 p.2⟩,
      continuous_induced_rng.2 (continuous_pi (continuous_contraction c))⟩
  let f₀ : Families G := ⟨fun k => .const I (c k), fun k l h => hc (DFunLike.congr_fun h 0)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨F (1, f₀), ⟨⟨F, fun f => ?_, fun f => ?_⟩⟩⟩
  · refine Subtype.ext (funext fun k => ContinuousMap.ext fun x => ?_)
    show contraction c 0 f k x = f.1 k x
    simp [contraction]
  · refine Subtype.ext (funext fun k => ContinuousMap.ext fun x => ?_)
    show contraction c 1 f k x = contraction c 1 f₀ k x
    simp [contraction]

variable (G) [Group G]

/-- The group acts on the families by translation of the index. -/
instance : MulAction G (Families G) where
  smul g f := ⟨fun k => f.1 (g⁻¹ * k), f.2.comp (mul_right_injective g⁻¹)⟩
  one_smul f := Subtype.ext (funext fun k => congrArg f.1 (by simp))
  mul_smul g h f := Subtype.ext (funext fun k => congrArg f.1 (by simp [mul_assoc]))

/-- Translation of the index is continuous. -/
instance : ContinuousConstSMul G (Families G) where
  continuous_const_smul g := continuous_induced_rng.2 <| continuous_pi fun k =>
    (continuous_apply (g⁻¹ * k)).comp (continuous_subtype_val (p := Function.Injective))

variable {G} in
/-- Only the neutral element fixes a family. -/
lemma eq_one_of_smul_eq {g : G} {f : Families G} (h : g • f = f) : g = 1 := by
  have h1 : f.1 (g⁻¹ * 1) = f.1 1 := congrFun (congrArg Subtype.val h) 1
  simpa using f.2 h1

variable [Finite G]

/-- In a Hausdorff space with an action of a finite group by continuous maps, a point that is fixed
by the neutral element only has a neighbourhood that is disjoint from its translates. -/
lemma exists_nhds_disjoint {E : Type*} [TopologicalSpace E] [T2Space E] [MulAction G E]
    [ContinuousConstSMul G E] (e : E) (he : ∀ g : G, g • e = e → g = 1) :
    ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  have h : ∀ g : G, ∃ U ∈ 𝓝 e, ((g • ·) '' U ∩ U).Nonempty → g = 1 := fun g => by
    by_cases hg : g = 1
    · exact ⟨univ, Filter.univ_mem, fun _ => hg⟩
    obtain ⟨V, W, hV, hW, hgV, heW, hd⟩ := t2_separation fun h => hg (he g h)
    refine ⟨W ∩ (g • ·) ⁻¹' V, Filter.inter_mem (hW.mem_nhds heW)
      ((hV.preimage (continuous_const_smul g)).mem_nhds hgV), ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
    exact (hd.le_bot ⟨ha.2, hb.1⟩).elim
  choose U hU hUg using h
  refine ⟨⋂ g, U g, Filter.iInter_mem.2 hU, fun g hg => hUg g (hg.mono ?_)⟩
  exact inter_subset_inter (image_mono (iInter_subset _ g)) (iInter_subset _ g)

omit [Finite G] in
/-- The quotient of the space of families by the group. -/
abbrev ClassifyingSpace : Type u := MulAction.orbitRel.Quotient G (Families G)

/-- The quotient map is a covering, with the group as its group of deck transformations. -/
theorem isQuotientCoveringMap_mk :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G (Families G))) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := exists_nhds_disjoint G e fun _ => eq_one_of_smul_eq

/-- The quotient is an Eilenberg–MacLane space with fundamental group `G`. -/
theorem isEilenbergMacLaneOne : IsEilenbergMacLaneOne G (ClassifyingSpace G) where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv x := by
    obtain ⟨e, he⟩ := (isQuotientCoveringMap_mk G).surjective x
    exact ⟨((isQuotientCoveringMap_mk G).fundamentalGroupEquiv ⟨e, he⟩).trans
      (MulEquiv.inv' G).symm⟩
  exists_contractible_cover :=
    ⟨Families G, inferInstance, _, (isQuotientCoveringMap_mk G).isCoveringMap, inferInstance⟩

/-- The fundamental group of the quotient has as many elements as `G`. -/
theorem card_fundamentalGroup (x : ClassifyingSpace G) :
    Nat.card (FundamentalGroup (ClassifyingSpace G) x) = Nat.card G :=
  Nat.card_congr ((isEilenbergMacLaneOne G).nonempty_mulEquiv x).some.toEquiv

end ComplementaryLemmas.FiniteClassifyingSpace
