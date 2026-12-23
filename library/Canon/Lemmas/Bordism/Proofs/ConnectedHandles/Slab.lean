/-
The part of a bordism between levels inside the collars.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris

/-!
# Slabs of a bordism

Pushing along a collar, the points above a level inside the collar are a deformation retract of
those above the end.  So the inclusion of the part of a bordism strictly between two levels inside
its collars, and likewise of the part between such a level and a regular one below which a second
bordism sits, induces bijections of cohomology.

## Main results

* `BordismB.exists_homotopyEquiv_squeeze`: the push along one collar.
* `BordismB.IsCollaredHeight.bijective_map_band`: the part between two levels inside the collars.
* `BordismB.bijective_map_below`: the same below a higher level.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter AlgebraicTopology

noncomputable section

namespace BordismB

/-- **The push along a collar.**  If on the points of value less than `δ` the collar `κ` has the
value as coordinate, then in a set `S` of positive values which holds all points of values between
`0` and `δ` the points of value more than `b < δ` are a deformation retract. -/
theorem exists_homotopyEquiv_squeeze {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    {f : X → ℝ} (hf : Continuous f) {κ : EuclideanHalfSpace 1 × M → X}
    (hκ : Topology.IsOpenEmbedding κ) {b δ : ℝ} (hb : 0 < b) (hbδ : b < δ)
    (hfκ : ∀ p, p.1.1 0 < δ → f (κ p) = p.1.1 0)
    (hex : ∀ x, f x < δ → ∃ p, p.1.1 0 = f x ∧ κ p = x)
    {S : Set X} (hS : ∀ x ∈ S, 0 < f x) (hS' : ∀ x, 0 < f x → f x < δ → x ∈ S) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(S ∩ {x | b < f x}) ↥S, ∀ x, (e x : X) = x := by
  classical
  obtain ⟨d, hbd, hdδ⟩ := exists_between hbδ
  have hd : 0 < d := hb.trans hbd
  rcases isEmpty_or_nonempty (EuclideanHalfSpace 1 × M) with hM | hM
  · have e : S ∩ {x | b < f x} = S := inter_eq_left.2 fun x _ =>
      hbδ.trans_le (not_lt.1 fun hx => isEmptyElim (hex x hx).choose)
    exact ⟨(Homeomorph.setCongr e).toHomotopyEquiv, fun x => rfl⟩
  let A := hκ.toOpenPartialHomeomorph κ
  let σ : ℝ → ℝ → ℝ := fun u t => t + u * b * max 0 (1 - t / d)
  have hσd : ∀ u t, d ≤ t → σ u t = t := fun u t ht => by
    have : 1 - t / d ≤ 0 := sub_nonpos.2 ((one_le_div hd).2 ht)
    simp [σ, max_eq_left this]
  have hσ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ t → t < δ → t ≤ σ u t ∧ σ u t < δ := fun u hu t ht htδ => by
    rcases le_or_gt d t with h | h
    · rw [hσd u t h]; exact ⟨le_rfl, htδ⟩
    · have h1 : 0 ≤ 1 - t / d := sub_nonneg.2 ((div_le_one hd).2 h.le)
      simp only [σ, max_eq_right h1]
      refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu.1 hb.le) h1), ?_⟩
      have h2 : u * b * (1 - t / d) ≤ d * (1 - t / d) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hu.2]) h1
      rw [show d * (1 - t / d) = d - t by field_simp] at h2
      linarith
  have hσ1 : ∀ t, 0 < t → b < σ 1 t := fun t ht => by
    rcases le_or_gt d t with h | h
    · rw [hσd 1 t h]; linarith
    · have h1 : 0 ≤ 1 - t / d := sub_nonneg.2 ((div_le_one hd).2 h.le)
      simp only [σ, max_eq_right h1, one_mul, mul_sub, mul_one]
      have h2 : b * (t / d) < d * (t / d) := mul_lt_mul_of_pos_right hbd (div_pos ht hd)
      rw [mul_div_cancel₀ _ hd.ne'] at h2
      linarith
  let q : unitInterval × X → X := fun z =>
    if f z.2 < δ then κ (Manifold.halfLineMk (σ z.1 (f z.2)), (A.symm z.2).2) else z.2
  have hhigh : ∀ {z : unitInterval × X}, d ≤ f z.2 → q z = z.2 := fun {z} hx => by
    by_cases h : f z.2 < δ
    · obtain ⟨p, hp, e⟩ := hex _ h
      refine (if_pos h).trans ?_
      rw [hσd _ _ hx, ← hp, ← e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact congrArg κ (Prod.ext (Manifold.halfLineMk_coord _) rfl)
    · exact if_neg h
  have hval : ∀ {z : unitInterval × X}, f z.2 < δ → f (q z) = σ z.1 (f z.2) := fun {z} h => by
    obtain ⟨p, hp, -⟩ := hex _ h
    obtain ⟨h1, h2⟩ := hσ _ z.1.2 _ (hp ▸ p.1.2) h
    have e : (Manifold.halfLineMk (σ z.1 (f z.2))).1 0 = σ z.1 (f z.2) :=
      Manifold.halfLineCoord_mk_of_nonneg ((hp ▸ p.1.2 : (0 : ℝ) ≤ f z.2).trans h1)
    show f (if _ then _ else _) = _
    rw [if_pos h, hfκ _ (e.symm ▸ h2 : (Manifold.halfLineMk (σ z.1 (f z.2))).1 0 < δ), e]
  have hq : Continuous q := continuous_iff_continuousAt.2 fun z => by
    by_cases h : f z.2 < δ
    · refine ContinuousAt.congr ?_ (eventually_of_mem
        ((isOpen_lt (hf.comp continuous_snd) continuous_const).mem_nhds h) fun w hw =>
          (if_pos hw).symm)
      obtain ⟨p, -, e⟩ := hex _ h
      refine hκ.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (Manifold.continuous_halfLineMk.comp (by fun_prop :
          Continuous fun w : unitInterval × X => σ w.1 (f w.2))).continuousAt
      · refine (continuous_snd.continuousAt).comp ((A.continuousAt_symm ?_).comp
          continuous_snd.continuousAt)
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨p, e⟩
    · exact continuous_snd.continuousAt.congr (eventually_of_mem
        ((isOpen_lt continuous_const (hf.comp continuous_snd)).mem_nhds
          (hdδ.trans_le (not_lt.1 h))) fun w hw => (hhigh (le_of_lt hw)).symm)
  have hlo : ∀ {z : unitInterval × X}, z.2 ∈ S → f z.2 ≤ f (q z) ∧ q z ∈ S := fun {z} hz => by
    by_cases h : f z.2 < δ
    · have h1 := hσ _ z.1.2 _ (hS _ hz).le h
      rw [← hval h] at h1
      exact ⟨h1.1, hS' _ ((hS _ hz).trans_le h1.1) h1.2⟩
    · rw [hhigh (hdδ.le.trans (not_lt.1 h))]
      exact ⟨le_rfl, hz⟩
  have htop : ∀ x ∈ S, b < f (q ((1 : unitInterval), x)) := fun x hx => by
    by_cases h : f x < δ
    · rw [hval h]
      exact hσ1 _ (hS x hx)
    · rw [hhigh (hdδ.le.trans (not_lt.1 h))]
      exact hbδ.trans_le (not_lt.1 h)
  have hzero : ∀ x, q ((0 : unitInterval), x) = x := fun x => by
    by_cases h : f x < δ
    · obtain ⟨p, hp, e⟩ := hex _ h
      refine (if_pos h).trans ?_
      simp only [σ, Icc.coe_zero, zero_mul, add_zero]
      rw [← hp, ← e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact congrArg κ (Prod.ext (Manifold.halfLineMk_coord _) rfl)
    · exact if_neg h
  let ι : C(↥(S ∩ {x | b < f x}), ↥S) := ⟨Set.inclusion inter_subset_left,
    continuous_inclusion _⟩
  let r : C(↥S, ↥(S ∩ {x | b < f x})) :=
    ⟨fun x => ⟨q (1, x.1), (hlo (z := (1, x.1)) x.2).2, htop _ x.2⟩,
      (hq.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  refine ⟨⟨ι, r, ⟨?_⟩, ⟨?_⟩⟩, fun x => rfl⟩
  · exact ContinuousMap.Homotopy.symm
      { toFun := fun z => ⟨q (z.1, z.2.1), (hlo (z := (z.1, z.2.1)) z.2.2.1).2,
          z.2.2.2.trans_le (hlo (z := (z.1, z.2.1)) z.2.2.1).1⟩
        continuous_toFun := (hq.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hzero x.1)
        map_one_left := fun x => rfl }
  · exact ContinuousMap.Homotopy.symm
      { toFun := fun z => ⟨q (z.1, z.2.1), (hlo (z := (z.1, z.2.1)) z.2.2).2⟩
        continuous_toFun := (hq.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hzero x.1)
        map_one_left := fun x => rfl }

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- A continuous map onto the image of the interior, inverse to an injective map of a compact
bordism, induces bijections of cohomology. -/
theorem bijective_map_interior_image (R : Type) [CommRing R] (k : ℕ) {A B : ClosedOrientedManifold m}
    {U : BordismB A B} {X : Type} [TopologicalSpace X] [T2Space X] (j : C(U.carrier, X))
    (hj : Injective j) {T : Set X} (hT : T = j '' (𝓡∂ (m + 1)).interior U.carrier)
    (r : C(↥T, U.carrier)) (hr : ∀ x, j (r x) = x) :
    Bijective (singularCohomologyB.map R R k r) := by
  subst hT
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior_of_isCompact_boundary
    (J := 𝓡∂ (m + 1)) (F := U.carrier)
    (((𝓡∂ (m + 1)).isClosed_boundary (M := U.carrier) (n := ∞) (by simp))).isCompact
  have hje : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  refine singularCohomologyB.bijective_map_of_homotopyEquiv
    ((hje.homeomorphImage ((𝓡∂ (m + 1)).interior U.carrier)).symm.toHomotopyEquiv.trans e) r
    (ContinuousMap.ext fun x => hj ?_) k
  rw [hr]
  refine (congrArg j (he _)).trans ?_
  exact congrArg Subtype.val ((hje.homeomorphImage _).apply_symm_apply x)

namespace IsCollaredHeight

variable {f : W.carrier → ℝ} {δ b : ℝ} (h : IsCollaredHeight W f δ) (hf : Continuous f)
  (hb : 0 < b) (hbδ : b < δ) (R : Type) [CommRing R] (k : ℕ)
include h

/-- The interior is the part of value strictly between `0` and `1`. -/
theorem interior_eq : (𝓡∂ (m + 1)).interior W.carrier = {x | f x ∈ Ioo (0 : ℝ) 1} := by
  refine subset_antisymm (fun x hx => ⟨?_, ?_⟩) fun x hx => h.isInteriorPoint hx
  all_goals refine lt_of_le_of_ne ?_ fun e =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ?_
  · exact (h.mem_unitInterval x).1
  · obtain ⟨p, hp, rfl⟩ := h.exists_inCollar (x := x) (e ▸ h.pos)
    exact W.boundary_eq.ge (Or.inl ⟨p, hp.trans e.symm, rfl⟩)
  · exact (h.mem_unitInterval x).2
  · obtain ⟨p, hp, rfl⟩ := h.exists_outCollar (x := x) (by linarith [h.pos])
    exact W.boundary_eq.ge (Or.inr ⟨p, by rw [mem_ofPred_eq, hp, e, sub_self], rfl⟩)

include hf hb hbδ

/-- **The part between two levels inside the collars** has the cohomology of the bordism. -/
theorem bijective_map_band (r : C(↥{x | f x ∈ Ioo b (1 - b)}, W.carrier)) (hr : ∀ x, r x = x.1) :
    Bijective (singularCohomologyB.map R R k r) := by
  have hδ := h.le_eighth
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_squeeze hf W.isOpenEmbedding_inCollar hb hbδ h.inCollar
    (fun x hx => h.exists_inCollar hx) (S := {x | f x ∈ Ioo (0 : ℝ) 1}) (fun x hx => hx.1)
    fun x h0 hx => ⟨h0, by linarith⟩
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_squeeze (f := fun x => 1 - f x)
    (continuous_const.sub hf) W.isOpenEmbedding_outCollar hb hbδ
    (fun p hp => by rw [h.outCollar p hp, sub_sub_cancel])
    (fun x hx => h.exists_outCollar (by linarith))
    (S := {x | f x ∈ Ioo b 1}) (fun x hx => by linarith [hx.2])
    fun x h0 hx => ⟨by linarith, by linarith⟩
  let c₁ : {x | f x ∈ Ioo b (1 - b)} ≃ₜ ↥({x | f x ∈ Ioo b 1} ∩ {x | b < 1 - f x}) :=
    Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, by linarith [hx.2]⟩,
      show b < 1 - f x by linarith [hx.2]⟩, fun hx => ⟨hx.1.1, by
        linarith [show b < 1 - f x from hx.2]⟩⟩)
  let c₂ : {x | f x ∈ Ioo b 1} ≃ₜ ↥({x | f x ∈ Ioo (0 : ℝ) 1} ∩ {x | b < f x}) :=
    Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => ⟨⟨hb.trans hx.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, hx.1.2⟩⟩)
  let e := ((c₁.toHomotopyEquiv.trans e₂).trans c₂.toHomotopyEquiv).trans e₁
  let i : C(↥{x | f x ∈ Ioo (0 : ℝ) 1}, W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi := bijective_map_interior_image R k (ContinuousMap.id W.carrier) injective_id
    (T := {x | f x ∈ Ioo (0 : ℝ) 1}) (by rw [h.interior_eq]; simp) i fun x => rfl
  have : r = i.comp e.toFun := ContinuousMap.ext fun x => by
    rw [hr]
    exact (((he₁ _).trans (congrArg Subtype.val rfl)).trans (he₂ _)).symm
  rw [this, singularCohomologyB.map_comp, LinearMap.coe_comp]
  exact (singularCohomologyB.bijective_map_of_homotopyEquiv e e.toFun rfl k).comp hi

end IsCollaredHeight

/-- **Below a level**: a bordism which is the part of value at most `c` of `W` has the cohomology
of the part of value strictly between `b` and `c`. -/
theorem bijective_map_below (R : Type) [CommRing R] (k : ℕ) {f : W.carrier → ℝ} (hf : Continuous f)
    {b δ : ℝ} (hb : 0 < b) (hbδ : b < δ)
    (hfκ : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ → f (W.inCollar p) = p.1.1 0)
    (hex : ∀ x, f x < δ → ∃ p, p.1.1 0 = f x ∧ W.inCollar p = x)
    {c : ℝ} (hc : δ ≤ c) {A B : ClosedOrientedManifold m}
    {U : BordismB A B} (j : C(U.carrier, W.carrier)) (hj : Injective j)
    (hint : j '' (𝓡∂ (m + 1)).interior U.carrier = {x | f x ∈ Ioo 0 c})
    (r : C(↥{x | f x ∈ Ioo b c}, U.carrier)) (hr : ∀ x, j (r x) = x.1) :
    Bijective (singularCohomologyB.map R R k r) := by
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_squeeze hf W.isOpenEmbedding_inCollar hb hbδ hfκ hex (S := {x | f x ∈ Ioo 0 c}) (fun x hx => hx.1)
    fun x h0 hx => ⟨h0, hx.trans_le hc⟩
  let c₂ : {x | f x ∈ Ioo b c} ≃ₜ ↥({x | f x ∈ Ioo 0 c} ∩ {x | b < f x}) :=
    Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => ⟨⟨hb.trans hx.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, hx.1.2⟩⟩)
  let e := c₂.toHomotopyEquiv.trans e₁
  have hje : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  have hsub : ∀ x : ↥{x | f x ∈ Ioo 0 c}, x.1 ∈ range j := fun x =>
    image_subset_range _ _ (hint.ge x.2)
  let i : C(↥{x | f x ∈ Ioo 0 c}, U.carrier) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(_, W.carrier)).liftOfEmbedding hje hsub
  have hji : ∀ x, j (i x) = x.1 := fun x => ContinuousMap.apply_liftOfEmbedding hje _ _ x
  have hi := bijective_map_interior_image R k j hj hint.symm i hji
  have : r = i.comp e.toFun := ContinuousMap.ext fun x => hj <| by
    rw [hr, ContinuousMap.comp_apply, hji]
    exact (he₁ (c₂ x)).symm
  rw [this, singularCohomologyB.map_comp, LinearMap.coe_comp]
  exact (singularCohomologyB.bijective_map_of_homotopyEquiv e e.toFun rfl k).comp hi

end BordismB

end
