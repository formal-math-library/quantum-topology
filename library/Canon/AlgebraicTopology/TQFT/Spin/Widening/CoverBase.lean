import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected


open Bundle
open scoped Manifold

namespace SpinWidening.Cover

theorem isDoubleCover_bool_unit : IsDoubleCover (fun _ : Bool => ()) where
  isCoveringMap := IsCoveringMap.of_discreteTopology _
  card_fiber b := by
    rw [show (fun _ : Bool => ()) ⁻¹' {b} = Set.univ from
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _, Nat.card_univ]
    simp

theorem isRamond_bool_unit : IsRamond (fun _ : Bool => ()) :=
  ⟨isDoubleCover_bool_unit, fun _ => true, continuous_const, fun _ => rfl⟩

theorem infinite_positiveTangents {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (X : ∀ x : M, TangentSpace I x) (x : M) (hx : X x ≠ 0) :
    Infinite (positiveTangents I X) := by
  have : Infinite (Set.Ioi (0 : ℝ)) := (Set.Ioi_infinite (0 : ℝ)).to_subtype
  refine Infinite.of_injective
    (fun c : Set.Ioi (0 : ℝ) => (⟨⟨x, (c : ℝ) • X x⟩, c, c.2, rfl⟩ : positiveTangents I X))
    fun a b hab => ?_
  have h1 : ((a : ℝ) • X x : TangentSpace I x) = (b : ℝ) • X x :=
    TotalSpace.mk_inj.1 (congrArg Subtype.val hab)
  exact Subtype.ext (smul_left_injective ℝ hx h1)

theorem isEmpty_unit_equiv_positiveTangents {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (X : ∀ x : M, TangentSpace I x) (x : M) (hx : X x ≠ 0) :
    IsEmpty (Unit ≃ positiveTangents I X) := by
  have := infinite_positiveTangents I X x hx
  exact ⟨fun e => by
    have : Finite (positiveTangents I X) := Finite.of_equiv Unit e
    exact not_finite (positiveTangents I X)⟩

theorem widening {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (X : ∀ x : M, TangentSpace I x) (hX : ∀ x, X x ≠ 0) (x : M) :
    IsRamond (fun _ : Bool => ()) ∧ IsEmpty (Unit ≃ positiveTangents I X) :=
  ⟨isRamond_bool_unit, isEmpty_unit_equiv_positiveTangents I X x (hX x)⟩

section Plane

variable {Z Y X W : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
  [TopologicalSpace W]

theorem isCoveringMap_prodMap_id {q : X → Y} (hq : IsCoveringMap q) :
    IsCoveringMap (Prod.map (id : Z → Z) q) := by
  have hqc := hq.continuous
  rintro ⟨z, y⟩
  obtain ⟨hd, U, hyU, hU, hqU, H, hH⟩ := hq y
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := q ⁻¹' {y})
    ⟨hd, Set.univ ×ˢ U, ⟨trivial, hyU⟩, isOpen_univ.prod hU, ?_, ?_⟩
  · rw [Set.preimage_prod_map_prod]; exact isOpen_univ.prod hqU
  · refine ⟨
      { toFun := fun e => (⟨(e.1.1, q e.1.2), ⟨trivial, e.2.2⟩⟩, (H ⟨e.1.2, e.2.2⟩).2)
        invFun := fun xi => ⟨(xi.1.1.1, (H.symm (⟨xi.1.1.2, xi.1.2.2⟩, xi.2)).1),
          ⟨trivial, (H.symm (⟨xi.1.1.2, xi.1.2.2⟩, xi.2)).2⟩⟩
        left_inv := fun e => ?_
        right_inv := fun xi => ?_
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun e => rfl⟩
    · have h : ((⟨q e.1.2, e.2.2⟩ : U), (H ⟨e.1.2, e.2.2⟩).2) = H ⟨e.1.2, e.2.2⟩ :=
        Prod.ext (Subtype.ext (hH ⟨e.1.2, e.2.2⟩).symm) rfl
      apply Subtype.ext
      simp only [h, Homeomorph.symm_apply_apply]
    · have h1 := hH (H.symm (⟨xi.1.1.2, xi.1.2.2⟩, xi.2))
      simp only [Homeomorph.apply_symm_apply] at h1
      refine Prod.ext (Subtype.ext (Prod.ext rfl h1.symm)) ?_
      simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]

theorem isDoubleCover_prodMap_id {q : X → Y} (hq : IsDoubleCover q) :
    IsDoubleCover (Prod.map (id : Z → Z) q) where
  isCoveringMap := isCoveringMap_prodMap_id hq.isCoveringMap
  card_fiber b := by
    rw [← hq.card_fiber b.2]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1.2, congrArg Prod.snd e.2⟩
        invFun := fun w => ⟨(b.1, w.1), Prod.ext rfl w.2⟩
        left_inv := fun e => Subtype.ext (Prod.ext (congrArg Prod.fst e.2).symm rfl)
        right_inv := fun w => rfl }

theorem isDoubleCover_homeomorph_comp {q : X → Y} (hq : IsDoubleCover q) (g : Y ≃ₜ W) :
    IsDoubleCover (g ∘ q) where
  isCoveringMap := hq.isCoveringMap.homeomorph_comp g
  card_fiber b := by
    rw [← hq.card_fiber (g.symm b)]
    congr 2
    ext e
    simp [Homeomorph.eq_symm_apply]

end Plane

theorem isDoubleCover_sq :
    IsDoubleCover fun z : {z : ℂ // z ≠ 0} ↦ (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0}) := by
  refine ⟨isCoveringMap_npow 2 (by norm_num), fun b => ?_⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) two_pos
  have hw0 : w ≠ 0 := by rintro rfl; exact b.2 (by simpa using hw.symm)
  have hne : w ≠ -w := fun h => hw0 (by linear_combination h / 2)
  have : (fun z : {z : ℂ // z ≠ 0} ↦ (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {b} =
      {⟨w, hw0⟩, ⟨-w, neg_ne_zero.mpr hw0⟩} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Subtype.ext_iff]
    rw [← hw, sq_eq_sq_iff_eq_or_eq_neg]
  rw [this, Nat.card_coe_set_eq, Set.ncard_pair (fun h => hne (congrArg Subtype.val h))]

theorem connectedSpace_ne_zero : ConnectedSpace {w : ℂ // w ≠ 0} :=
  Subtype.connectedSpace (isConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by simp) 0)

def planeTangentHomeomorph :
    ℂ × {w : ℂ // w ≠ 0} ≃ₜ {v : TangentBundle 𝓘(ℝ, ℂ) ℂ // v.2 ≠ 0} where
  toFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  invFun v := (v.1.proj, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous
    exact (h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp
      (continuous_subtype_val (p := fun v : TangentBundle 𝓘(ℝ, ℂ) ℂ => v.2 ≠ 0))
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).subtype_mk _)

noncomputable def planeSquaringCover (q : ℂ × {w : ℂ // w ≠ 0}) :
    {v : TangentBundle 𝓘(ℝ, ℂ) ℂ // v.2 ≠ 0} :=
  planeTangentHomeomorph (q.1, ⟨q.2.1 ^ 2, pow_ne_zero 2 q.2.2⟩)

theorem isNeveuSchwarz_planeSquaring : IsNeveuSchwarz planeSquaringCover := by
  have := connectedSpace_ne_zero
  exact ⟨isDoubleCover_homeomorph_comp (isDoubleCover_prodMap_id isDoubleCover_sq)
    planeTangentHomeomorph, inferInstance⟩

theorem not_isSpinStructureOfOrientation_plane (X : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x)
    {P : Type*} [TopologicalSpace P] (p : P → positiveTangents 𝓘(ℝ, ℂ) X) :
    ¬ IsSpinStructureOfOrientation 𝓘(ℝ, ℂ) X p := fun h => by
  have h1 := h.finrank_eq_one
  rw [Complex.finrank_real_complex] at h1
  exact absurd h1 (by decide)

theorem widening_neveuSchwarz :
    IsNeveuSchwarz planeSquaringCover ∧ Module.finrank ℝ ℂ ≠ 1 :=
  ⟨isNeveuSchwarz_planeSquaring, by rw [Complex.finrank_real_complex]; decide⟩

end SpinWidening.Cover
