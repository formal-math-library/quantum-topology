/-
Open cobordisms with two product ends, and fillings extended by them.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod

/-!
# Extensions of fillings

An end cobordism from `Y` to `Y'` is an open oriented 4-manifold with an incoming end `ℝ × Y`,
going out at `-∞`, and an outgoing end `ℝ × Y'`, going out at `+∞`, compact between them.  A
filling of `Y` is extended by it to a filling of `Y'` by gluing the end of the filling to the
incoming end, `t` to `t`; no boundary enters.

## Main definitions

* `BordismPresentation.Signature.EndCobordism Y Y'`.
* `BordismPresentation.Signature.EndCobordism.flip`: the cobordism read backwards.
* `BordismPresentation.Signature.Filling.extend A H`: the extended filling.

## Main results

* `BordismPresentation.Signature.Filling.delta_extend_extend`: the difference of two extensions
  is that of the first filling and the second extension extended back by the flipped cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- An open oriented 4-manifold with two product ends, compact between them: the line of the
incoming end goes to `-∞` out of the manifold, that of the outgoing end to `+∞`. -/
structure EndCobordism (Y Y' : ClosedOrientedManifold 3) where
  /-- The points of the cobordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [isManifold : IsManifold (𝓡 4) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 4) carrier
  /-- The incoming end. -/
  inMap : ℝ × Y.carrier → carrier
  /-- The outgoing end. -/
  outMap : ℝ × Y'.carrier → carrier
  isLocalDiffeomorph_inMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ inMap
  isLocalDiffeomorph_outMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ outMap
  injective_inMap : Injective inMap
  injective_outMap : Injective outMap
  preserves_inMap : (Manifold.lineOrientation.prod Y.orientation).Preserves orientation inMap
  preserves_outMap : (Manifold.lineOrientation.prod Y'.orientation).Preserves orientation outMap
  isClosed_image_le : ∀ a : ℝ, IsClosed (inMap '' {p | p.1 ≤ a})
  isClosed_image_ge : ∀ a : ℝ, IsClosed (outMap '' {p | a ≤ p.1})
  exists_disjoint : ∃ c : ℝ, Disjoint (inMap '' {p | p.1 < -c}) (outMap '' {p | c < p.1})
  isCompact_compl : ∀ a b : ℝ, IsCompact (inMap '' {p | p.1 < a} ∪ outMap '' {p | b < p.1})ᶜ

namespace EndCobordism

variable {Y Y' : ClosedOrientedManifold 3} (H : EndCobordism Y Y')

instance : TopologicalSpace H.carrier := H.topologicalSpace

instance : T2Space H.carrier := H.t2Space

instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) H.carrier := H.chartedSpace

instance : IsManifold (𝓡 4) ∞ H.carrier := H.isManifold

/-- The incoming end is an open embedding. -/
theorem isOpenEmbedding_inMap : Topology.IsOpenEmbedding H.inMap :=
  .of_continuous_injective_isOpenMap H.isLocalDiffeomorph_inMap.isLocalHomeomorph.continuous
    H.injective_inMap H.isLocalDiffeomorph_inMap.isLocalHomeomorph.isOpenMap

/-- The outgoing end is an open embedding. -/
theorem isOpenEmbedding_outMap : Topology.IsOpenEmbedding H.outMap :=
  .of_continuous_injective_isOpenMap H.isLocalDiffeomorph_outMap.isLocalHomeomorph.continuous
    H.injective_outMap H.isLocalDiffeomorph_outMap.isLocalHomeomorph.isOpenMap

/-- Far out, the incoming end misses the part of the outgoing end over any given height. -/
theorem exists_notMem_image_ge (a : ℝ) :
    ∃ c : ℝ, ∀ t y, t ≤ c → H.inMap (t, y) ∉ H.outMap '' {p | a ≤ p.1} := by
  obtain ⟨c₀, hc₀⟩ := H.exists_disjoint
  have hK : IsCompact (H.outMap '' (Icc a c₀ ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image H.isOpenEmbedding_outMap.continuous
  obtain ⟨n, hn⟩ := hK.elim_directed_family_closed
    (fun n : ℕ => H.inMap '' {p | p.1 ≤ -(n : ℝ)}) (fun n => H.isClosed_image_le _)
    (eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨p, -, rfl⟩ := mem_iInter.1 hx.2 0
      obtain ⟨n, hn⟩ := exists_nat_gt (-p.1)
      obtain ⟨q, hq, he⟩ := mem_iInter.1 hx.2 n
      rw [H.injective_inMap he] at hq
      exact absurd (show p.1 ≤ -(n : ℝ) from hq) (by linarith))
    (fun m n => ⟨max m n,
      image_mono fun q (hq : q.1 ≤ _) => hq.trans (neg_le_neg (Nat.cast_le.2 (le_max_left m n))),
      image_mono fun q (hq : q.1 ≤ _) => hq.trans (neg_le_neg (Nat.cast_le.2 (le_max_right m n)))⟩)
  refine ⟨min (-(n : ℝ)) (-c₀ - 1), fun t y ht ⟨p, hp, he⟩ => ?_⟩
  have ht₁ := ht.trans (min_le_left _ _)
  have ht₂ := ht.trans (min_le_right _ _)
  rcases le_or_gt p.1 c₀ with h | h
  · exact (eq_empty_iff_forall_notMem.1 hn (H.inMap (t, y)))
      ⟨⟨p, ⟨⟨hp, h⟩, trivial⟩, he⟩, (t, y), ht₁, rfl⟩
  · exact disjoint_left.1 hc₀ ⟨(t, y), show t < -c₀ by linarith, rfl⟩ ⟨p, h, he⟩

/-- The flip of the line carries the far parts of one end to those of the other. -/
theorem image_comp_flip {Z : ClosedOrientedManifold 3} {W : Type*} (f : ℝ × Z.carrier → W)
    (S : Set ℝ) : (f ∘ Filling.flip) '' {p | p.1 ∈ S} = f '' {p | -p.1 ∈ S} := by
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, h, rfl⟩
    exact ⟨(-t, y), by simpa using h, rfl⟩
  · rintro ⟨⟨t, y⟩, h, rfl⟩
    exact ⟨(-t, y), h, by simp [Filling.flip]⟩

/-- The cobordism read backwards, with the opposite orientation. -/
def flip : EndCobordism Y' Y where
  carrier := H.carrier
  orientation := -H.orientation
  inMap := H.outMap ∘ Filling.flip
  outMap := H.inMap ∘ Filling.flip
  isLocalDiffeomorph_inMap p := IsLocalDiffeomorphAt.comp (𝓡 4) H.carrier
    (Filling.isLocalDiffeomorph_flip p) (H.isLocalDiffeomorph_outMap _)
  isLocalDiffeomorph_outMap p := IsLocalDiffeomorphAt.comp (𝓡 4) H.carrier
    (Filling.isLocalDiffeomorph_flip p) (H.isLocalDiffeomorph_inMap _)
  injective_inMap := H.injective_outMap.comp fun p q h => by
    simpa [Filling.flip, Prod.ext_iff] using h
  injective_outMap := H.injective_inMap.comp fun p q h => by
    simpa [Filling.flip, Prod.ext_iff] using h
  preserves_inMap p := ((Manifold.Orientation.preserves_neg_neg_iff.2 H.preserves_outMap) _).comp
    (Filling.reverses_flip p)
    ((H.isLocalDiffeomorph_outMap.contMDiff _).mdifferentiableAt (by simp))
    ((Filling.contMDiff_flip p).mdifferentiableAt (by simp))
  preserves_outMap p := ((Manifold.Orientation.preserves_neg_neg_iff.2 H.preserves_inMap) _).comp
    (Filling.reverses_flip p)
    ((H.isLocalDiffeomorph_inMap.contMDiff _).mdifferentiableAt (by simp))
    ((Filling.contMDiff_flip p).mdifferentiableAt (by simp))
  isClosed_image_le a := by
    convert H.isClosed_image_ge (-a) using 1
    refine (image_comp_flip H.outMap (Iic a)).trans ?_
    simp [neg_le]
  isClosed_image_ge a := by
    convert H.isClosed_image_le (-a) using 1
    refine (image_comp_flip H.inMap (Ici a)).trans ?_
    simp [le_neg]
  exists_disjoint := by
    obtain ⟨c, hc⟩ := H.exists_disjoint
    refine ⟨c, ?_⟩
    convert hc.symm using 1
    · refine (image_comp_flip H.outMap (Iio (-c))).trans ?_
      simp
    · refine (image_comp_flip H.inMap (Ioi c)).trans ?_
      simp [lt_neg]
  isCompact_compl a b := by
    convert H.isCompact_compl (-b) (-a) using 2
    rw [union_comm]
    congr 1
    · refine (image_comp_flip H.inMap (Ioi b)).trans ?_
      simp [lt_neg]
    · refine (image_comp_flip H.outMap (Iio a)).trans ?_
      simp [neg_lt]

variable [Nonempty Y.carrier]

/-- The coordinates on the incoming end, extended arbitrarily. -/
def inCoord : H.carrier → ℝ × Y.carrier := invFun H.inMap

/-- The coordinates invert the incoming end. -/
@[simp]
theorem inCoord_inMap (p : ℝ × Y.carrier) : H.inCoord (H.inMap p) = p :=
  leftInverse_invFun H.injective_inMap p

/-- The coordinates are smooth on the incoming end. -/
theorem contMDiffAt_inCoord {x : H.carrier} (hx : x ∈ range H.inMap) :
    ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H.inCoord x := by
  obtain ⟨p, rfl⟩ := hx
  have h := H.isLocalDiffeomorph_inMap p
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
  conv_lhs => rw [← h.localInverse_right_inv hy, inCoord_inMap]

end EndCobordism

namespace Filling

variable {Y Y' : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A : Filling Y)
  (H : EndCobordism Y Y')

/-- The data which glue the end of a filling to the incoming end of a cobordism. -/
def extendGluing : Manifold.OpenGluing A.carrier H.carrier where
  U := ⟨range A.endMap, A.isOpenEmbedding_endMap.isOpen_range⟩
  V := ⟨range H.inMap, H.isOpenEmbedding_inMap.isOpen_range⟩
  σ x := H.inMap (A.coord x)
  τ x := A.endMap (H.inCoord x)
  σ_mem _ _ := mem_range_self _
  τ_mem _ _ := mem_range_self _
  τ_σ := by rintro _ ⟨p, rfl⟩; simp
  σ_τ := by rintro _ ⟨p, rfl⟩; simp
  continuousOn_σ x hx :=
    (H.isOpenEmbedding_inMap.continuous.continuousAt.comp
      (A.contMDiffAt_coord hx).continuousAt).continuousWithinAt
  continuousOn_τ x hx :=
    (A.isOpenEmbedding_endMap.continuous.continuousAt.comp
      (H.contMDiffAt_inCoord hx).continuousAt).continuousWithinAt

/-- The gluing data of an extension are smooth. -/
theorem isSmooth_extendGluing : (A.extendGluing H).IsSmooth (𝓡 4) ∞ :=
  ⟨fun x hx => (H.isLocalDiffeomorph_inMap.contMDiff _).comp x (A.contMDiffAt_coord hx),
    fun x hx => (A.isLocalDiffeomorph_endMap.contMDiff _).comp x (H.contMDiffAt_inCoord hx)⟩

/-- The gluing of an extension preserves orientation. -/
theorem preservesAt_extendGluing {x : A.carrier} (hx : x ∈ range A.endMap) :
    A.orientation.PreservesAt H.orientation (A.extendGluing H).σ x := by
  obtain ⟨p, rfl⟩ := hx
  refine Manifold.Orientation.PreservesAt.of_comp_right (A.preserves_endMap p) ?_
    (((A.isSmooth_extendGluing H).1 _ (mem_range_self p)).mdifferentiableAt (by simp))
    ((A.isLocalDiffeomorph_endMap.contMDiff p).mdifferentiableAt (by simp))
  have h : (A.extendGluing H).σ ∘ A.endMap = H.inMap := funext fun q => by
    simp [extendGluing]
  rw [h]
  exact H.preserves_inMap p

instance : IsManifold (𝓡 4) ∞ (A.extendGluing H).Space :=
  Manifold.OpenGluing.isManifold (A.isSmooth_extendGluing H)

/-- The space of an extension has an orientation which is that of both pieces. -/
theorem exists_extendOrientation :
    ∃ o : Manifold.Orientation (𝓡 4) (A.extendGluing H).Space,
      A.orientation.Preserves o (A.extendGluing H).inl ∧
        H.orientation.Preserves o (A.extendGluing H).inr :=
  Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => ((A.isSmooth_extendGluing H).1 x hx).of_le (by simp),
      fun x hx => ((A.isSmooth_extendGluing H).2 x hx).of_le (by simp)⟩
    _ _ fun _ hx => A.preservesAt_extendGluing H hx

instance : T2Space (A.extendGluing H).Space := by
  refine Manifold.OpenGluing.t2Space _ fun x y hx hy => ?_
  obtain ⟨s, hs, hxs, hst⟩ := A.exists_core_nhd hx 0
  refine ⟨s, (H.inMap '' {p | p.1 ≤ 0})ᶜ, hs, (H.isClosed_image_le 0).isOpen_compl, hxs,
    fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩, ?_⟩
  rintro _ hs' ⟨⟨t, z⟩, rfl⟩ hu'
  exact hu' ⟨(t, z), (hst t z hs').le, by simp [extendGluing]⟩

/-- A point of the end is glued to the incoming end of the cobordism at the same height. -/
@[simp]
theorem inr_inMap (p : ℝ × Y.carrier) :
    (A.extendGluing H).inr (H.inMap p) = (A.extendGluing H).inl (A.endMap p) := by
  refine ((A.extendGluing H).inl_eq_inr_iff.2 ⟨mem_range_self p, ?_⟩).symm
  simp [extendGluing]

/-- A point of the filling and one of the cobordism meet on the glued ends only. -/
theorem inl_eq_inr_extend_iff {x : A.carrier} {z : H.carrier} :
    (A.extendGluing H).inl x = (A.extendGluing H).inr z ↔
      ∃ p, A.endMap p = x ∧ H.inMap p = z := by
  rw [Manifold.OpenGluing.inl_eq_inr_iff]
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩
    exact ⟨p, rfl, by simpa [extendGluing] using h⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨mem_range_self p, by simp [extendGluing]⟩

/-- The filling of `Y'` made of a filling of `Y` and a cobordism from `Y` to `Y'`. -/
def extend : Filling Y' where
  carrier := (A.extendGluing H).Space
  orientation := (A.exists_extendOrientation H).choose
  endMap p := (A.extendGluing H).inr (H.outMap p)
  isLocalDiffeomorph_endMap p := IsLocalDiffeomorphAt.comp (𝓡 4) (A.extendGluing H).Space
    (H.isLocalDiffeomorph_outMap p)
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H) _)
  injective_endMap := (A.extendGluing H).inr_injective.comp H.injective_outMap
  preserves_endMap p := ((A.exists_extendOrientation H).choose_spec.2 _).comp
    (H.preserves_outMap p)
    ((Manifold.OpenGluing.contMDiff_inr (A.isSmooth_extendGluing H) _).mdifferentiableAt
      (by simp))
    ((H.isLocalDiffeomorph_outMap.contMDiff p).mdifferentiableAt (by simp))
  isClosed_image_ge a := by
    obtain ⟨c, hc⟩ := H.exists_notMem_image_ge a
    rw [← isOpen_compl_iff, Manifold.OpenGluing.isOpen_iff]
    refine ⟨?_, ?_⟩
    · rw [preimage_compl, isOpen_compl_iff]
      show IsClosed ((A.extendGluing H).inl ⁻¹' ((fun p => (A.extendGluing H).inr (H.outMap p)) ''
        {p | a ≤ p.1}))
      obtain ⟨C, hC, hCS⟩ := A.isOpenEmbedding_endMap.isInducing.isClosed_iff.1
        ((H.isClosed_image_ge a).preimage H.isOpenEmbedding_inMap.continuous)
      refine (congrArg IsClosed (Set.ext fun x => ?_)).mpr ((A.isClosed_image_ge c).inter hC)
      constructor
      · rintro ⟨q, hq, he⟩
        obtain ⟨p, rfl, hp⟩ := (A.inl_eq_inr_extend_iff H).1 he.symm
        have hmem : p ∈ H.inMap ⁻¹' (H.outMap '' {p | a ≤ p.1}) := ⟨q, hq, hp.symm⟩
        refine ⟨mem_image_of_mem _ ?_, hCS.symm.subset hmem⟩
        exact le_of_not_gt fun h => hc p.1 p.2 h.le hmem
      · rintro ⟨⟨p, -, rfl⟩, hp⟩
        obtain ⟨q, hq, he⟩ := hCS.subset hp
        exact ⟨q, hq, by rw [← A.inr_inMap H p, ← he]⟩
    · rw [preimage_compl, isOpen_compl_iff]
      rw [← image_image (A.extendGluing H).inr H.outMap,
        preimage_image_eq _ (A.extendGluing H).inr_injective]
      exact H.isClosed_image_ge a
  isCompact_compl a := by
    refine (((A.isCompact_compl 0).image (A.extendGluing H).continuous_inl).union
      ((H.isCompact_compl 0 a).image (A.extendGluing H).continuous_inr)).of_isClosed_subset
      ?_ fun x hx => ?_
    · refine isClosed_compl_iff.2 ?_
      rw [← image_image (A.extendGluing H).inr H.outMap]
      exact (A.extendGluing H).isOpenEmbedding_inr.isOpenMap _
        (H.isOpenEmbedding_outMap.isOpenMap _ (isOpen_lt continuous_const continuous_fst))
    obtain ⟨x | z, rfl⟩ := (A.extendGluing H).surjective_proj x
    · by_cases h : x ∈ A.endMap '' {p | 0 < p.1}
      · obtain ⟨p, hp, rfl⟩ := h
        refine .inr ⟨H.inMap p, ?_, A.inr_inMap H p⟩
        rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
        · rw [H.injective_inMap he] at hq
          exact absurd (show p.1 < 0 from hq) (not_lt.2 (le_of_lt hp))
        · exact hx ⟨q, hq, by simp [Manifold.OpenGluing.proj, he]⟩
      · exact .inl ⟨x, h, rfl⟩
    · by_cases h : z ∈ H.inMap '' {p | p.1 < 0}
      · obtain ⟨p, hp, rfl⟩ := h
        refine .inl ⟨A.endMap p, ?_, (A.inr_inMap H p).symm⟩
        rintro ⟨q, hq, he⟩
        rw [A.injective_endMap he] at hq
        exact absurd (show 0 < p.1 from hq) (not_lt.2 (le_of_lt hp))
      · refine .inr ⟨z, ?_, rfl⟩
        rintro (h' | ⟨q, hq, rfl⟩)
        · exact h h'
        · exact hx ⟨q, hq, rfl⟩

/-- The inclusion of the filling into its extension preserves orientation. -/
theorem preserves_inl_extend :
    A.orientation.Preserves (A.extend H).orientation (A.extendGluing H).inl :=
  (A.exists_extendOrientation H).choose_spec.1

/-- The inclusion of the cobordism into the extension preserves orientation. -/
theorem preserves_inr_extend :
    H.orientation.Preserves (A.extend H).orientation (A.extendGluing H).inr :=
  (A.exists_extendOrientation H).choose_spec.2

/-- The difference of two extensions is that of the first filling and the second extension
extended back by the cobordism read backwards. -/
theorem delta_extend_extend [Nonempty Y'.carrier] (B : Filling Y) :
    (A.extend H).delta (B.extend H) = A.delta ((B.extend H).extend H.flip) := by
  set A' := A.extend H
  set B' := B.extend H
  let D := A'.doubleGluing B'
  let E := A.extendGluing H
  let K := B'.extendGluing H.flip
  have hDE : ∀ t y, D.inr (B'.endMap (t, y)) = D.inl (E.inr (H.outMap (-t, y))) := fun t y => by
    have h := A'.inr_endMap B' (-t) y
    rwa [neg_neg] at h
  have hσ : ∀ x ∈ K.U, D.inr x = (D.inl ∘ E.inr) (K.σ x) := by
    rintro _ ⟨⟨t, y⟩, rfl⟩
    rw [hDE t y]
    simp [K, extendGluing, EndCobordism.flip, flip]
    rfl
  have hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (D.inl ∘ E.inl) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) D.Space
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H) x)
      (A'.isLocalDiffeomorph_inl_double B' _)
  have hgH : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (D.inl ∘ E.inr) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) D.Space
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H) x)
      (A'.isLocalDiffeomorph_inl_double B' _)
  have hgB := A'.isLocalDiffeomorph_inr_double B'
  refine (delta_eq_mk_of_cover A _ (A'.double B') (f := D.inl ∘ E.inl)
    (g := K.desc D.inr (D.inl ∘ E.inr)) hf
    (Manifold.OpenGluing.isLocalDiffeomorph_desc (B'.isSmooth_extendGluing H.flip) hσ hgB hgH)
    (fun x => ((A'.preserves_inl_double B') _).comp (A.preserves_inl_extend H x)
      ((A'.isLocalDiffeomorph_inl_double B' _).contMDiffAt.mdifferentiableAt (by simp))
      ((Manifold.OpenGluing.contMDiff_inl (A.isSmooth_extendGluing H) x).mdifferentiableAt
        (by simp)))
    ?_ (D.inl_injective.comp E.inl_injective) ?_ ?_ ?_ ?_).symm
  · refine Manifold.OpenGluing.preserves_desc
      ⟨fun x hx => ((B'.isSmooth_extendGluing H.flip).1 x hx).of_le (by simp),
        fun x hx => ((B'.isSmooth_extendGluing H.flip).2 x hx).of_le (by simp)⟩
      (Manifold.Orientation.preserves_neg_neg_iff.2 (B'.preserves_inl_extend H.flip))
      (Manifold.Orientation.preserves_neg_neg_iff.2 (B'.preserves_inr_extend H.flip)) hσ
      (hgB.contMDiff.of_le (by simp)) (hgH.contMDiff.of_le (by simp))
      (A'.preserves_inr_double B') fun x => ?_
    show (- -H.orientation).PreservesAt _ _ x
    rw [Manifold.Orientation.neg_neg]
    exact ((A'.preserves_inl_double B') _).comp (A.preserves_inr_extend H x)
      ((A'.isLocalDiffeomorph_inl_double B' _).contMDiffAt.mdifferentiableAt (by simp))
      ((Manifold.OpenGluing.contMDiff_inr (A.isSmooth_extendGluing H) x).mdifferentiableAt
        (by simp))
  · refine K.injective_desc hσ D.inr_injective (D.inl_injective.comp E.inr_injective)
      fun b h hbh => ?_
    obtain ⟨⟨⟨t, y⟩, hty⟩, he⟩ := D.inl_eq_inr_iff.1 hbh.symm
    have hb : b = B'.endMap (-t, y) := by
      rw [← he]
      exact (congrArg D.σ hty.symm).trans (A'.flipMap_endMap B' t y)
    have hmem : b ∈ K.U := hb ▸ mem_range_self _
    exact ⟨hmem, (D.inl_injective.comp E.inr_injective) ((hσ b hmem).symm.trans hbh)⟩
  · intro t y
    show D.inl (E.inl (A.endMap (t, y))) =
      K.desc D.inr (D.inl ∘ E.inr) (K.inr (H.flip.outMap (-t, y)))
    refine Eq.trans ?_ (Manifold.OpenGluing.desc_inr K hσ (H.flip.outMap (-t, y))).symm
    simp [EndCobordism.flip, flip, E]
    exact congrArg D.inl (A.inr_inMap H (t, y)).symm
  · intro x z h
    obtain ⟨b | w, rfl⟩ := K.surjective_proj z
    · rw [Manifold.OpenGluing.proj, Sum.elim_inl, Manifold.OpenGluing.desc_inl] at h
      obtain ⟨⟨q, hq⟩, -⟩ := D.inl_eq_inr_iff.1 h
      obtain ⟨p, hp, -⟩ := (A.inl_eq_inr_extend_iff H).1 (hq.symm : E.inl x = E.inr (H.outMap q))
      exact ⟨p, hp⟩
    · replace h := h.trans (Manifold.OpenGluing.desc_inr K hσ w)
      obtain ⟨p, hp, -⟩ := (A.inl_eq_inr_extend_iff H).1 (D.inl_injective h)
      exact ⟨p, hp⟩
  · refine eq_univ_of_forall fun m => ?_
    obtain ⟨a | b, rfl⟩ := D.surjective_proj m
    · obtain ⟨x | w, rfl⟩ := E.surjective_proj a
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨K.inr w, Manifold.OpenGluing.desc_inr _ hσ w⟩
    · exact .inr ⟨K.inl b, rfl⟩

/-- **Extending both fillings by one cobordism keeps their difference.** -/
theorem delta_extend [Nonempty Y'.carrier] (B : Filling Y) :
    (A.extend H).delta (B.extend H) = A.delta B := by
  rw [delta_extend_extend, ← delta_add A B ((B.extend H).extend H.flip),
    ← B.delta_extend_extend H B, delta_self, add_zero]

end Filling

end BordismPresentation.Signature
