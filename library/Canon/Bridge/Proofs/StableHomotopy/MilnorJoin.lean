/-
Milnor's infinite join of a compact group as a space of sequences of points of the cone.
-/
import Canon.Topology.MilnorJoin
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinHomotopy
import Mathlib.Topology.Compactness.Compact

/-!
# The join and the space of sequences of cone points

For a compact Hausdorff group `G` Milnor's infinite join is equivariantly homeomorphic to the
space `Canon.StableHomotopy.UniversalSpace G` of the sequences of points of the cone on `G` of
total height one: a point goes to the sequence of the cone points `[tᵢ, gᵢ]`.  Hence a self-map
of the join that commutes with some translations is homotopic to the identity through maps that
commute with them.
-/

open Set Topology Function Canon.StableHomotopy
open scoped unitInterval

namespace MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
/-- A weight of a point of the join is at most one. -/
theorem weight_mem_unitInterval (x : Point G) (i : ℕ) : x.weight i ∈ I :=
  ⟨x.weight_nonneg i, x.sum_weight ▸ single_le_finsum i x.finite_support x.weight_nonneg⟩

/-- The cone point `[tᵢ, gᵢ]` of a coordinate of a point of the join. -/
noncomputable def toCone (x : Point G) (i : ℕ) : Cone G :=
  Cone.mk ⟨x.weight i, weight_mem_unitInterval x i⟩ (x.coord i)

open Classical in
/-- The group coordinate of a cone point, `1` at the vertex. -/
noncomputable def coneCoord : Cone G → G :=
  Quotient.lift (fun a => if a.1 = 0 then 1 else a.2) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp [ha, hb]

omit [T2Space G] in
theorem continuous_toCone (i : ℕ) : Continuous fun x : Point G => toCone x i := by
  have hw : Continuous fun x : Point G => (⟨x.weight i, weight_mem_unitInterval x i⟩ : I) :=
    (continuous_weight i).subtype_mk _
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.weight i = 0
  · refine tendsto_nhds.2 fun W hW hxW => ?_
    have hsub : ({0} : Set I) ×ˢ (univ : Set G) ⊆ (fun a : I × G => Cone.mk a.1 a.2) ⁻¹' W := by
      rintro ⟨t, g⟩ ⟨ht, -⟩
      obtain rfl : t = 0 := ht
      have : toCone x i = Cone.mk 0 g :=
        Cone.mk_eq_mk.2 ⟨Subtype.ext hx, Or.inl (Subtype.ext hx)⟩
      show Cone.mk 0 g ∈ W
      rw [← this]
      exact hxW
    obtain ⟨u, v, hu, -, h0u, huniv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hW.preimage Cone.continuous_mk) hsub
    refine Filter.mem_of_superset (hw.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (h0u (Subtype.ext hx)))) fun y hy => ?_
    exact huv (mk_mem_prod hy (huniv (mem_univ (y.coord i))))
  · exact (Cone.continuous_mk.comp_continuousOn (hw.continuousOn.prodMk
      (continuousOn_coord i))).continuousAt ((isOpen_weight_ne_zero i).mem_nhds hx)

omit [CompactSpace G] [T2Space G] in
theorem continuousOn_coneCoord :
    ContinuousOn (coneCoord (G := G)) {z : Cone G | Cone.height z ≠ 0} := by
  have ho : IsOpen {z : Cone G | Cone.height z ≠ 0} :=
    isOpen_ne_fun Cone.continuous_height continuous_const
  rw [continuousOn_iff_continuous_domRestrict,
    ((isQuotientMap_quotient_mk' (s := coneSetoid G)).restrictPreimage_isOpen
      ho).continuous_iff]
  refine (continuous_snd.comp continuous_subtype_val).congr fun a => ?_
  have ha : a.1.1 ≠ 0 := a.2
  show a.1.2 = if a.1.1 = 0 then 1 else a.1.2
  rw [if_neg ha]

/-- Milnor's join of a compact group is the space of sequences of cone points of total height
one. -/
noncomputable def homeomorphUniversalSpace : Point G ≃ₜ UniversalSpace G where
  toFun x := ⟨toCone x, by
    obtain ⟨N, hN⟩ := x.finite_support.bddAbove
    exact ⟨N + 1, fun i hi => Subtype.ext (by_contra fun h => absurd (hN h) (by omega))⟩,
    x.sum_weight⟩
  invFun y := Point.mk (fun i => (Cone.height (y.1 i) : ℝ)) (fun i => coneCoord (y.1 i))
    (fun i => (Cone.height (y.1 i)).2.1)
    (by
      obtain ⟨N, hN⟩ := y.2.1
      exact (Set.finite_Iio N).subset fun i hi =>
          mem_Iio.2 (not_le.1 fun h => hi (by simp [hN i h])))
    y.2.2
    fun i h => by
      induction hz : y.1 i using Quotient.inductionOn with
      | _ a =>
        rw [hz] at h
        exact if_pos (Subtype.ext h)
  left_inv x := Point.ext rfl (funext fun i => by
    show (if (⟨x.weight i, weight_mem_unitInterval x i⟩ : I) = 0 then 1 else x.coord i) = x.coord i
    split_ifs with h
    · exact (x.coord_eq_one i (congrArg Subtype.val h)).symm
    · rfl)
  right_inv y := Subtype.ext (funext fun i => by
    show Cone.mk (Cone.height (y.1 i)) (coneCoord (y.1 i)) = y.1 i
    induction y.1 i using Quotient.inductionOn with
    | _ a =>
      refine Cone.mk_eq_mk.2 ⟨Subtype.ext rfl, ?_⟩
      by_cases h : a.1 = 0
      · exact Or.inl (Subtype.ext (congrArg Subtype.val h))
      · exact Or.inr (if_neg h))
  continuous_toFun := Continuous.subtype_mk (continuous_pi continuous_toCone) _
  continuous_invFun := continuous_iff.2 fun i => by
    have hy : Continuous fun y : UniversalSpace G => y.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    refine ⟨continuous_subtype_val.comp (Cone.continuous_height.comp hy),
      continuousOn_coneCoord.comp hy.continuousOn fun y h e => h ?_⟩
    show (Cone.height (y.1 i) : ℝ) = 0
    rw [e]
    rfl

theorem homeomorphUniversalSpace_smul (g : G) (x : Point G) :
    homeomorphUniversalSpace (g • x) = g • homeomorphUniversalSpace x :=
  Subtype.ext (funext fun i => by
    show toCone (g • x) i = Cone.map (g * ·) (toCone x i)
    simp only [toCone, Cone.map_mk]
    by_cases h : x.weight i = 0
    · exact Cone.mk_eq_mk.2 ⟨rfl, Or.inl (Subtype.ext h)⟩
    · rw [smul_coord_of_ne h]
      rfl)

/-- A self-map of the join of a compact group that commutes with some translations is homotopic
to the identity through maps that commute with them. -/
theorem exists_equivariant_homotopy_id (T : C(Point G, Point G)) (S : Set G)
    (hT : ∀ g ∈ S, ∀ x, T (g • x) = g • T x) :
    ∃ h : C(Point G × I, Point G), (∀ x, h (x, 0) = x) ∧ (∀ x, h (x, 1) = T x) ∧
      ∀ g ∈ S, ∀ t x, h (g • x, t) = g • h (x, t) := by
  let e := homeomorphUniversalSpace (G := G)
  have he : ∀ g y, e.symm (g • y) = g • e.symm y := fun g y => e.injective (by
    rw [homeomorphUniversalSpace_smul, e.apply_symm_apply, e.apply_symm_apply])
  obtain ⟨h, h0, h1, hS⟩ := UniversalSpace.exists_equivariant_homotopy
    ⟨fun y => e (T (e.symm y)), e.continuous.comp (T.continuous.comp e.symm.continuous)⟩ S
    fun g hg y => by
      show e (T (e.symm (g • y))) = g • e (T (e.symm y))
      rw [he, hT g hg, homeomorphUniversalSpace_smul]
  refine ⟨⟨fun p => e.symm (h (p.2, e p.1)), e.symm.continuous.comp (h.continuous.comp
      (continuous_snd.prodMk (e.continuous.comp continuous_fst)))⟩, fun x => ?_, fun x => ?_,
    fun g hg t x => ?_⟩
  · show e.symm (h (0, e x)) = x
    rw [h0, e.symm_apply_apply]
  · show e.symm (h (1, e x)) = T x
    rw [h1]
    show e.symm (e (T (e.symm (e x)))) = T x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · show e.symm (h (t, e (g • x))) = g • e.symm (h (t, e x))
    rw [homeomorphUniversalSpace_smul, hS g hg, he]

end MilnorJoin
