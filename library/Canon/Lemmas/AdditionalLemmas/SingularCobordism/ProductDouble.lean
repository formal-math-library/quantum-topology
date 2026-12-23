/-
The doubled space of a product with a factor that is not doubled.
-/
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.Topology.TwoPointFibres

/-!
# The doubled space of a product

A space `X` with a homeomorphism onto a product `T × Y` and a double cover of a closed subset `K` of
`Y` give a double cover of the part of `X` over `K`, the product of `T` with the given one.  The
doubled space of `X` along it is the product of `T` with the doubled space of `Y`.

* `AdditionalLemmas.ProductDouble.over`, `AdditionalLemmas.ProductDouble.cover`: the part of `X` over `K` and
  its double cover.
* `AdditionalLemmas.ProductDouble.homeomorph`: the homeomorphism of the doubled spaces.
-/

open Set Topology

noncomputable section

namespace AdditionalLemmas.ProductDouble

variable {X T Y E : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]
  [TopologicalSpace E] (h : X ≃ₜ T × Y) {K : Set Y} (p : E → K)

/-- The part of the product over a subset of the second factor. -/
def over (K : Set Y) : Set X := {x | (h x).2 ∈ K}

/-- The product of a double cover with the first factor. -/
def cover (q : T × E) : over h K :=
  ⟨h.symm (q.1, p q.2), by
    change (h (h.symm (q.1, (p q.2 : Y)))).2 ∈ K
    rw [h.apply_symm_apply]
    exact (p q.2).2⟩

/-- The part over a subset is the product of the first factor with the subset. -/
def overHomeomorph : T × K ≃ₜ over h K where
  toFun q := ⟨h.symm (q.1, q.2), by
    change (h (h.symm (q.1, (q.2 : Y)))).2 ∈ K
    rw [h.apply_symm_apply]
    exact q.2.2⟩
  invFun x := ((h x).1, ⟨(h x).2, x.2⟩)
  left_inv q := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product of a double cover with a space is a double cover. -/
theorem isDoubleCover_cover (hp : IsDoubleCover p) : IsDoubleCover (cover h p) where
  isCoveringMap := by
    have h1 := (IsCoveringMap.prodMap_id (A := T) hp.isCoveringMap).homeomorph_comp
      (overHomeomorph h)
    exact h1
  card_fiber x := by
    rw [← hp.card_fiber ⟨(h x).2, x.2⟩]
    refine Nat.card_congr
      { toFun := fun q => ⟨q.1.2, ?_⟩
        invFun := fun e => ⟨((h x).1, e.1), ?_⟩
        left_inv := fun q => ?_
        right_inv := fun e => rfl }
    · have hq : h.symm (q.1.1, (p q.1.2 : Y)) = x := congrArg Subtype.val q.2
      refine Subtype.ext ?_
      have h1 := congrArg (fun z => (h z).2) hq
      simpa using h1
    · have he : (p e.1 : Y) = (h x).2 := congrArg Subtype.val e.2
      refine Subtype.ext ?_
      change h.symm ((h x).1, (p e.1 : Y)) = x
      rw [he, Prod.mk.eta, h.symm_apply_apply]
    · have hq : h.symm (q.1.1, (p q.1.2 : Y)) = x := congrArg Subtype.val q.2
      refine Subtype.ext (Prod.ext ?_ rfl)
      change (h x).1 = q.1.1
      rw [← hq, h.apply_symm_apply]

/-- A point of the first factor and one of the doubled second factor give a point of the doubled
product. -/
def lift (t : T) (q : NonHausdorffDouble K p) : NonHausdorffDouble (over h K) (cover h p) :=
  ⟨Sum.map (fun y => h.symm (t, y)) (fun e => (t, e)) q.toSum, fun x hx => by
    rcases hq : q.toSum with y | e
    · rw [hq] at hx
      rw [← Sum.inl_injective hx]
      change (h (h.symm (t, y))).2 ∉ K
      rw [h.apply_symm_apply]
      exact q.not_mem y hq
    · rw [hq] at hx
      exact absurd hx Sum.inr_ne_inl⟩

/-- The second coordinate of a point of the doubled product, in the doubled factor. -/
def snd (q : NonHausdorffDouble (over h K) (cover h p)) : NonHausdorffDouble K p :=
  ⟨Sum.map (fun x => (h x).2) Prod.snd q.toSum, fun y hy => by
    rcases hq : q.toSum with x | e
    · rw [hq] at hy
      rw [← Sum.inl_injective hy]
      exact q.not_mem x hq
    · rw [hq] at hy
      exact absurd hy Sum.inr_ne_inl⟩

omit [TopologicalSpace E] in
/-- The point of the product under such a point. -/
theorem proj_lift (t : T) (q : NonHausdorffDouble K p) :
    (lift h p t q).proj = h.symm (t, q.proj) := by
  obtain ⟨y | e, hq⟩ := q <;> rfl

omit [TopologicalSpace E] in
/-- The second coordinate of a point of the doubled product lies over that of its projection. -/
theorem proj_snd (q : NonHausdorffDouble (over h K) (cover h p)) :
    (snd h p q).proj = (h q.proj).2 := by
  obtain ⟨x | e, hq⟩ := q
  · rfl
  · change (p e.2 : Y) = (h (h.symm (e.1, (p e.2 : Y)))).2
    rw [h.apply_symm_apply]

omit [TopologicalSpace E] in
/-- The second coordinate of the point with given coordinates. -/
theorem snd_lift (t : T) (q : NonHausdorffDouble K p) : snd h p (lift h p t q) = q := by
  obtain ⟨y | e, hq⟩ := q
  · refine NonHausdorffDouble.ext_toSum (congrArg Sum.inl ?_)
    change (h (h.symm (t, y))).2 = y
    rw [h.apply_symm_apply]
  · rfl

omit [TopologicalSpace E] in
/-- A point of the doubled product has its coordinates. -/
theorem lift_snd (q : NonHausdorffDouble (over h K) (cover h p)) :
    lift h p (h q.proj).1 (snd h p q) = q := by
  obtain ⟨x | e, hq⟩ := q
  · refine NonHausdorffDouble.ext_toSum (congrArg Sum.inl ?_)
    change h.symm ((h x).1, (h x).2) = x
    rw [Prod.mk.eta, h.symm_apply_apply]
  · refine NonHausdorffDouble.ext_toSum (congrArg Sum.inr ?_)
    refine Prod.ext ?_ rfl
    change (h (h.symm (e.1, (p e.2 : Y)))).1 = e.1
    rw [h.apply_symm_apply]

/-- The second coordinate is continuous. -/
theorem continuous_snd : Continuous (snd h p) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨{x | (h x).2 ∈ U}, Prod.snd ⁻¹' V,
    hU.preimage (by fun_prop), hV.preimage _root_.continuous_snd, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h1 : p q.2 ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p hq
      change (h (h.symm (q.1, (p q.2 : Y)))).2 ∈ U
      rw [h.apply_symm_apply]
      exact h1
    · intro hx
      have h1 : (⟨(h x).2, x.2⟩ : K) ∈ p '' V := hpV ▸ hx
      obtain ⟨e, he, hex⟩ := h1
      refine ⟨((h x).1, e), he, Subtype.ext ?_⟩
      change h.symm ((h x).1, (p e : Y)) = x
      rw [hex, Prod.mk.eta, h.symm_apply_apply]
  · ext ⟨x | e, hq⟩ <;> rfl

/-- The point of the doubled product depends continuously on both coordinates. -/
theorem continuous_lift (hK : IsClosed K) (hp : Continuous p) (hpo : IsOpenMap p) :
    Continuous fun q : T × NonHausdorffDouble K p => lift h p q.1 q.2 := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨t, ⟨y | e, hq⟩⟩ hmem
  · have h1 : h.symm (t, y) ∈ U := hmem
    have hU' : IsOpen {q : T × Y | h.symm q ∈ U} := hU.preimage h.symm.continuous
    obtain ⟨A, B, hA, hB, htA, hyB, hAB⟩ := isOpen_prod_iff.1 hU' t y h1
    have hB' : IsOpen {q : NonHausdorffDouble K p | Sum.elim (· ∈ B ∩ Kᶜ) (· ∈ (∅ : Set E))
        q.toSum} := TopologicalSpace.isOpen_generateFrom_of_mem ⟨B ∩ Kᶜ, ∅,
      hB.inter hK.isOpen_compl, isOpen_empty, by
        ext k
        simp, rfl⟩
    refine Filter.mem_of_superset ((hA.prod hB').mem_nhds ⟨htA, hyB, hq y rfl⟩) ?_
    rintro ⟨s, ⟨z | e, hz⟩⟩ ⟨hs, hz'⟩
    · exact hAB ⟨hs, hz'.1⟩
    · exact absurd hz' (notMem_empty e)
  · have h1 : (t, e) ∈ V := hmem
    have h2 : cover h p (t, e) ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem _ h1
    have hU' : IsOpen {q : T × Y | h.symm q ∈ U} := hU.preimage h.symm.continuous
    obtain ⟨A, B, hA, hB, htA, hyB, hAB⟩ := isOpen_prod_iff.1 hU' t (p e) h2
    obtain ⟨A', B', hA', hB', htA', heB', hAB'⟩ := isOpen_prod_iff.1 hV t e h1
    obtain ⟨C, hC, hCB⟩ := isOpen_induced_iff.1 (hpo B' hB')
    have hW : IsOpen {q : NonHausdorffDouble K p | Sum.elim (· ∈ B ∩ C)
        (· ∈ B' ∩ p ⁻¹' (Subtype.val ⁻¹' B)) q.toSum} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨B ∩ C, B' ∩ p ⁻¹' (Subtype.val ⁻¹' B),
        hB.inter hC, hB'.inter ((hB.preimage continuous_subtype_val).preimage hp), by
          rw [image_inter_preimage, ← hCB, inter_comm]
          rfl, rfl⟩
    refine Filter.mem_of_superset (((hA.inter hA').prod hW).mem_nhds
      ⟨⟨htA, htA'⟩, heB', hyB⟩) ?_
    rintro ⟨s, ⟨z | e', hz⟩⟩ ⟨hs, hz'⟩
    · exact hAB ⟨hs.1, hz'.1⟩
    · exact hAB' ⟨hs.2, hz'.1⟩

/-- The doubled space of a product with a factor that is not doubled is the product of this factor
with the doubled space of the other. -/
def homeomorph (hK : IsClosed K) (hp : IsDoubleCover p) :
    NonHausdorffDouble (over h K) (cover h p) ≃ₜ T × NonHausdorffDouble K p where
  toFun q := ((h q.proj).1, snd h p q)
  invFun q := lift h p q.1 q.2
  left_inv q := lift_snd h p q
  right_inv q := Prod.ext (by
    change (h (lift h p q.1 q.2).proj).1 = q.1
    rw [proj_lift, h.apply_symm_apply]) (snd_lift h p q.1 q.2)
  continuous_toFun := by
    have h1 : Function.Surjective (cover h p) := fun x => by
      have := (isDoubleCover_cover h p hp).card_fiber x
      obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.1 (this ▸ two_pos)).1
      exact ⟨q, hq⟩
    exact (_root_.continuous_fst.comp (h.continuous.comp (NonHausdorffDouble.continuous_proj
      (isDoubleCover_cover h p hp).isCoveringMap.continuous h1))).prodMk (continuous_snd h p)
  continuous_invFun := continuous_lift h p hK hp.isCoveringMap.continuous hp.isCoveringMap.isOpenMap

end AdditionalLemmas.ProductDouble
