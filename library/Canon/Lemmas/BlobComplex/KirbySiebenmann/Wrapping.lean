/-
Piecewise-linear maps that are periodic with respect to a lattice.
-/
import Canon.Lemmas.PL.SelectionAlgebra
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.StatementNotions.PLManifold.Push
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings
import Mathlib.Topology.Covering.Quotient

/-!
# Quotients of manifolds by a lattice

Let `w` be a piecewise-linear map between vector spaces that identifies two points if and only if
they differ by an element of a discrete subgroup `L`.  A subset `P` that is invariant under `L` and
compact modulo `L` has a compact image, of which it is a covering.  If `P` is a piecewise-linear
manifold, so is the image.

## Main definition

* `KirbySiebenmann.IsWrapping w L`: the map `w` is the quotient by `L`.

## Main results

* `KirbySiebenmann.IsWrapping.isCoveringMap`: the covering.
* `KirbySiebenmann.IsWrapping.exists_plHomeo`: it is locally a piecewise-linear homeomorphism.
* `KirbySiebenmann.IsWrapping.isLocallyCube_image`: the image is a manifold.
* `KirbySiebenmann.IsWrapping.mem_boundarySet_iff`: its boundary.
* `KirbySiebenmann.IsWrapping.isPL_of_isPL_comp`: lifts of piecewise-linear maps.
-/

open Function Set Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : E → F} {L : AddSubgroup E}

/-- A piecewise-linear map that identifies two points if and only if they differ by an element of
the discrete subgroup `L`. -/
structure IsWrapping (w : E → F) (L : AddSubgroup E) : Prop where
  continuous : Continuous w
  isAffineSelectionAt : ∀ x, PL.IsAffineSelectionAt id w x
  eq_iff : ∀ x y, w x = w y ↔ x - y ∈ L
  exists_norm : ∃ ε > 0, ∀ v ∈ L, ‖v‖ < ε → v = 0

/-- The set is invariant under the subgroup, and compact modulo the subgroup. -/
structure IsCocompact (L : AddSubgroup E) (P : Set E) : Prop where
  add_mem : ∀ v ∈ L, ∀ x ∈ P, v + x ∈ P
  exists_isCompact : ∃ K ⊆ P, IsCompact K ∧ ∀ x ∈ P, ∃ v ∈ L, v + x ∈ K

variable {P : Set E}

theorem IsCocompact.exists_image_eq (hP : IsCocompact L P) (hw : IsWrapping w L) :
    ∃ K ⊆ P, IsCompact K ∧ w '' K = w '' P := by
  obtain ⟨K, hKP, hK, h⟩ := hP.exists_isCompact
  refine ⟨K, hKP, hK, (image_mono hKP).antisymm ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hvx⟩ := h x hx
  exact ⟨_, hvx, (hw.eq_iff _ _).2 (by simpa using hv)⟩

namespace IsWrapping

theorem isCompact_image (hw : IsWrapping w L) (hP : IsCocompact L P) : IsCompact (w '' P) := by
  obtain ⟨K, -, hK, h⟩ := hP.exists_image_eq hw
  exact h ▸ hK.image hw.continuous

/-- **The covering.** -/
theorem isCoveringMap (hw : IsWrapping w L) (hP : IsCocompact L P) :
    IsCoveringMap (imageFactorization w P) := by
  obtain ⟨K, hKP, hK, h⟩ := hP.exists_image_eq hw
  have hc : Continuous (imageFactorization w P) :=
    (hw.continuous.comp continuous_subtype_val).subtype_mk _
  have hq : IsQuotientMap (imageFactorization w P) := by
    have := isCompact_iff_compactSpace.1 hK
    have hs : Surjective (imageFactorization w P ∘ inclusion hKP) := fun ⟨y, hy⟩ => by
      obtain ⟨x, hx, rfl⟩ := h.ge hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact .of_comp (continuous_inclusion hKP) hc
      (.of_surjective_continuous hs (hc.comp (continuous_inclusion hKP)))
  let : AddAction L P :=
    { vadd := fun v x => ⟨v + x, hP.add_mem v v.2 x x.2⟩
      zero_vadd := fun x => Subtype.ext (zero_add _)
      add_vadd := fun u v x => Subtype.ext (add_assoc _ _ _) }
  have hv (v : L) (x : P) : ((v +ᵥ x : P) : E) = v + x := rfl
  obtain ⟨ε, hε, hL⟩ := hw.exists_norm
  refine IsAddQuotientCoveringMap.isCoveringMap _ L ⟨hq, ⟨fun v => ?_⟩, fun {x y} => ?_,
    fun x => ⟨Subtype.val ⁻¹' Metric.ball (x : E) (ε / 2),
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)), ?_⟩⟩
  · exact (continuous_const.add continuous_subtype_val).subtype_mk _
  · rw [← Subtype.coe_inj]
    refine (hw.eq_iff x y).trans ⟨fun h => ⟨⟨_, h⟩, Subtype.ext (sub_add_cancel _ _)⟩, ?_⟩
    rintro ⟨v, rfl⟩
    simp [hv]
  · rintro v ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    refine Subtype.ext (hL v v.2 ?_)
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := mem_ball_iff_norm.1 hy'
    rw [show (v : E) = (v +ᵥ y : P) - x - (y - x) by rw [hv]; abel]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h2 h1).trans_eq (add_halves ε))

theorem isPL (hw : IsWrapping w L) (P : Set E) : IsPL (imageFactorization w P) := by
  refine isPL_iff.2 ⟨(hw.continuous.comp continuous_subtype_val).subtype_mk _, fun x => ?_⟩
  obtain ⟨u, hu, A, hA⟩ := hw.isAffineSelectionAt x
  exact ⟨_, continuous_subtype_val.continuousAt hu, A, fun y hy => hA y hy⟩

/-- **The covering is locally a piecewise-linear homeomorphism.** -/
theorem exists_plHomeo [FiniteDimensional ℝ F] (hw : IsWrapping w L) (hP : IsCocompact L P) {k : ℕ}
    {x : E} (hx : x ∈ P) (h : IsLocallyCube k P x) {N : Set E} (hN : N ∈ 𝓝[P] x) :
    ∃ B ⊆ P ∩ N, B ∈ 𝓝[P] x ∧ w '' B ∈ 𝓝[w '' P] (w x) ∧ Nonempty (PLHomeo B (cube k)) ∧
      ∃ e : PLHomeo B (w '' B), ∀ y, (e y : F) = w y := by
  obtain ⟨ε, hε, hL⟩ := hw.exists_norm
  obtain ⟨B, hB, hBx, ⟨e⟩⟩ := h.exists_subset hx (Filter.inter_mem hN
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hε))))
  have hBP : B ⊆ P := fun y hy => (hB hy).1
  have hinj : Injective (imageFactorization w B) := fun y z h => by
    refine Subtype.ext (sub_eq_zero.1 (hL _ ((hw.eq_iff _ _).1 (congrArg Subtype.val h)) ?_))
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ x).trans_lt
      ((add_lt_add (hB y.2).2.2 (hB z.2).2.2).trans_eq (add_halves ε))
  obtain ⟨e', he'⟩ := exists_plHomeo_range (X := cubeManifold k)
    (i := imageFactorization w B ∘ e.symm) ((hw.isPL B).comp e.symm.isPL)
    (hinj.comp (EquivLike.injective e.symm))
  have hr : Subtype.val '' range (imageFactorization w B ∘ e.symm) = w '' B := by
    rw [(imageFactorization_surjective.comp (EquivLike.surjective e.symm)).range_eq, image_univ,
      Subtype.range_val]
  refine ⟨B, fun y hy => ⟨(hB hy).1, (hB hy).2.1⟩, hBx, ?_, ⟨e⟩, (e.trans e').trans (.ofEq hr),
    fun y => (he' (e y)).trans (congrArg w ?_)⟩
  · have h1 := (hw.isCoveringMap hP).isOpenMap.image_mem_nhds (x := ⟨x, hx⟩)
      (preimage_coe_mem_nhds_subtype.2 hBx)
    refine Filter.mem_of_superset (mem_nhds_subtype_iff_nhdsWithin.1 h1) ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_image_of_mem w hy
  · rw [e.symm_apply_apply]

/-- The image of a manifold is a manifold. -/
theorem isLocallyCube_image [FiniteDimensional ℝ F] (hw : IsWrapping w L) (hP : IsCocompact L P)
    {k : ℕ} (h : ∀ x ∈ P, IsLocallyCube k P x) : ∀ y ∈ w '' P, IsLocallyCube k (w '' P) y := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨B, hB, -, hB', ⟨e⟩, e', -⟩ := hw.exists_plHomeo hP hx (h x hx) Filter.univ_mem
  exact ⟨w '' B, image_mono fun y hy => (hB hy).1, hB', ⟨e'.symm.trans e⟩⟩

/-- The boundary of the image. -/
theorem mem_boundarySet_iff [FiniteDimensional ℝ F] (hw : IsWrapping w L) (hP : IsCocompact L P)
    {k : ℕ} [NeZero k] {x : E} (hx : x ∈ P) (h : IsLocallyCube k P x) :
    w x ∈ boundarySet k (w '' P) ↔ x ∈ boundarySet k P := by
  obtain ⟨B, hB, hBx, hB', -, e, he⟩ := hw.exists_plHomeo hP hx h Filter.univ_mem
  have hxB := mem_of_mem_nhdsWithin hx hBx
  have h1 := mem_boundarySet_iff_of_germ (k := k) (fun y hy => (hB hy).1)
    (image_mono fun y hy => (hB hy).1) e.toHomeomorph ⟨x, hxB⟩ hBx
    (by rw [PLHomeo.coe_toHomeomorph, he]; exact hB')
  rw [h1, PLHomeo.coe_toHomeomorph, he]

/-- A continuous lift of a piecewise-linear map is piecewise linear. -/
theorem isPL_of_isPL_comp [FiniteDimensional ℝ F] (hw : IsWrapping w L) (hP : IsCocompact L P)
    {k : ℕ} (h : ∀ x ∈ P, IsLocallyCube k P x) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Set G} {g : Q → P} (hg : Continuous g) (hg' : IsPL (imageFactorization w P ∘ g)) :
    IsPL g := by
  refine isPL_of_forall_nhdsWithin fun y => ?_
  obtain ⟨B, hB, hBx, -, -, e, he⟩ := hw.exists_plHomeo hP (g y).2 (h _ (g y).2) Filter.univ_mem
  have hBP : B ⊆ P := fun y hy => (hB hy).1
  let C : Set G := Subtype.val '' {z : Q | (g z : E) ∈ B}
  have hC (z : C) : ∃ hz : (z : G) ∈ Q, (g ⟨z, hz⟩ : E) ∈ B := by
    obtain ⟨_, z, hz, rfl⟩ := z
    exact ⟨z.2, hz⟩
  refine ⟨C, fun z hz => (hC ⟨z, hz⟩).1, mem_nhds_subtype_iff_nhdsWithin.1
    (hg.continuousAt.preimage_mem_nhds (preimage_coe_mem_nhds_subtype.2 hBx)), ?_⟩
  have h1 : IsPL fun z : C => (⟨w (g ⟨z, (hC z).1⟩), _, (hC z).2, rfl⟩ : w '' B) :=
    (isPL_iff_val fun _ => rfl).1 (hg'.comp (isPL_inclusion fun z hz => (hC ⟨z, hz⟩).1))
  refine (isPL_iff_val fun z => ?_).1 (e.symm.isPL.comp h1)
  let b : B := ⟨g ⟨z, (hC z).1⟩, (hC z).2⟩
  exact congrArg Subtype.val ((congrArg e.symm (Subtype.ext (he b).symm)).trans
    (e.symm_apply_apply b))

/-- A further factor. -/
theorem prodMap_id (hw : IsWrapping w L) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsWrapping (Prod.map w (id : V → V)) (L.prod ⊥) where
  continuous := hw.continuous.prodMap continuous_id
  isAffineSelectionAt x := ((hw.isAffineSelectionAt x.1).comp (f' := Prod.fst)
    (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.fst (.of_forall fun _ => rfl))
      continuousAt_fst).prodMk
    (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.snd (.of_forall fun _ => rfl))
  eq_iff x y := by
    rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot, Prod.snd_sub, sub_eq_zero, Prod.fst_sub,
      ← hw.eq_iff, Prod.ext_iff]
    rfl
  exists_norm := by
    obtain ⟨ε, hε, h⟩ := hw.exists_norm
    exact ⟨ε, hε, fun v hv hv' => Prod.ext (h _ hv.1 ((norm_fst_le v).trans_lt hv')) hv.2⟩

end IsWrapping

end KirbySiebenmann

end
