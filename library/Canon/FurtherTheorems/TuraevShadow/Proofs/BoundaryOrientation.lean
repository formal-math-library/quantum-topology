/-
The orientation of the boundary of an oriented combinatorial 4-manifold.
-/
import Canon.FurtherTheorems.TuraevShadow.Proofs.BoundaryPoints
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.BoundaryLinks

/-!
# The orientation of the boundary of a combinatorial 4-manifold

An oriented combinatorial 4-manifold orients its boundary: a listing of a tetrahedron of the
boundary has the sign of the listing of the 4-simplex at it that begins with the new vertex.

## Main definitions

* `FurtherTheorems.ShadowExistence.boundaryOrientation`

## Main results

* `FurtherTheorems.ShadowExistence.space_boundary_eq_boundarySet`: the boundary complex covers the
  boundary points.
-/

open Set Geometry Geometry.SimplicialComplex Canon HandleCalculus PLBlob Canon.TriangleSurface

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- The boundary complex of a combinatorial manifold covers the boundary points. -/
theorem space_boundary_eq_boundarySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {m : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) :
    (K.boundary (m + 1)).space = boundarySet (m + 1) K.space := by
  rw [← plBoundary_eq_space_boundary hK, plBoundary_eq_boundarySet (isPLManifoldSet_space hK)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W : SimplicialComplex ℝ E}

/-- Putting a point in front of a listing commutes with reordering. -/
theorem cons_comp_perm {α : Type*} {n : ℕ} (w : α) (g : Fin n → α) (π : Equiv.Perm (Fin n)) :
    (Fin.cons w (g ∘ π) : Fin (n + 1) → α) =
      (Fin.cons w g : Fin (n + 1) → α) ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The points of a listing with a new first entry. -/
theorem image_cons {n : ℕ} (w : E) (g : Fin n → E) :
    Finset.univ.image (Fin.cons w g : Fin (n + 1) → E) = insert w (Finset.univ.image g) := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron of the boundary has one apex. -/
theorem existsUnique_apex {g : Fin 4 → E} (hg : (W.boundary 4).IsOrderedFace g) :
    ∃! w, W.IsOrderedFace (Fin.cons w g : Fin 5 → E) := by
  have hc : (Finset.univ.image g).card = 4 := by
    rw [Finset.card_image_of_injective _ hg.1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, t, ⟨ht, hgt, htc⟩, huniq⟩ := (mem_boundary_iff_free hc).1 hg.2
  obtain ⟨w, hw, hwg⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image g).card < t.card by omega)
  have hcard : ∀ v, v ∉ Finset.univ.image g → (insert v (Finset.univ.image g)).card = 4 + 1 :=
    fun v hv => by rw [Finset.card_insert_of_notMem hv, hc]
  have hins : insert w (Finset.univ.image g) = t := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hw hgt) (by rw [hcard w hwg, htc])
  refine ⟨w, ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hwg (hi ▸ by simp), hg.1⟩, ?_⟩,
    fun v hv => ?_⟩
  · rw [image_cons, hins]
    exact ht
  · obtain ⟨hvg, -⟩ := Fin.cons_injective_iff.1 hv.1
    have hvg' : v ∉ Finset.univ.image g := fun h => hvg (by simpa using h)
    have hvt := huniq _ ⟨image_cons v g ▸ hv.2, Finset.subset_insert _ _, hcard v hvg'⟩
    have : v ∈ insert w (Finset.univ.image g) := by
      rw [hins, ← hvt]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.1 this).resolve_right hvg'

variable (oW : W.Orientation 4)

open Classical in
/-- The sign of a listing of a tetrahedron of the boundary: that of the listing that begins with the
apex. -/
def boundarySign (g : Fin 4 → E) : ℤ :=
  if h : (W.boundary 4).IsOrderedFace g then
    oW.toFun (Fin.cons (existsUnique_apex h).choose g) else 0

omit [FiniteDimensional ℝ E] in
/-- Reordering all points but the first. -/
theorem toFun_cons_comp_perm (w : E) (g : Fin 4 → E) (π : Equiv.Perm (Fin 4)) :
    oW.toFun (Fin.cons w (g ∘ π)) = (Equiv.Perm.sign π : ℤ) * oW.toFun (Fin.cons w g) := by
  rw [cons_comp_perm, oW.toFun_comp_perm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]

omit [FiniteDimensional ℝ E] in
/-- The sign of a boundary listing is that of the listing with the apex in front. -/
theorem boundarySign_eq {g : Fin 4 → E} (hg : (W.boundary 4).IsOrderedFace g) {w : E}
    (hw : W.IsOrderedFace (Fin.cons w g : Fin 5 → E)) :
    boundarySign oW g = oW.toFun (Fin.cons w g) := by
  rw [boundarySign, dif_pos hg,
    (existsUnique_apex hg).unique (existsUnique_apex hg).choose_spec.1 hw]

/-- Two tetrahedra of the boundary at a common triangle have opposite signs. -/
theorem boundarySign_opposite (hW : W.IsCombinatorialManifoldWithBoundary 4) {a b : E}
    {g : Fin 3 → E} (hab : a ≠ b)
    (ha : (W.boundary 4).IsOrderedFace (Fin.cons a g : Fin 4 → E))
    (hb : (W.boundary 4).IsOrderedFace (Fin.cons b g : Fin 4 → E)) :
    boundarySign oW (Fin.cons a g) = -boundarySign oW (Fin.cons b g) := by
  -- the triangles of the link of the first vertex of the common triangle
  have hmem : ∀ c, (W.boundary 4).IsOrderedFace (Fin.cons c g : Fin 4 → E) →
      ({g 1, g 2, c} : Finset E) ∈ fanTriangles hW.1 (g 0) := fun c hc => by
    have hinj := hc.1
    have himg : Finset.univ.image (Fin.cons c g : Fin 4 → E) = insert (g 0) {g 1, g 2, c} := by
      rw [image_cons]
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    have h4 := Finset.card_image_of_injective Finset.univ hinj
    rw [himg, Finset.card_univ, Fintype.card_fin] at h4
    have h3 : ({g 1, g 2, c} : Finset E).card ≤ 3 := Finset.card_le_three
    have hv : g 0 ∉ ({g 1, g 2, c} : Finset E) := fun hv => by
      rw [Finset.insert_eq_of_mem hv] at h4
      omega
    rw [Finset.card_insert_of_notMem hv] at h4
    exact (mem_fanTriangles hW.1).2 ⟨hv, by omega, himg ▸ hc.2⟩
  have hg0 : {g 0} ∈ (W.boundary 4).faces := (W.boundary 4).down_closed ha.2
    (Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩))
    (Finset.singleton_nonempty _)
  have hpos : ∀ c, (W.boundary 4).IsOrderedFace (Fin.cons c g : Fin 4 → E) →
      (oW.fanPos (g 0) (g 1) (g 2) c ↔ boundarySign oW (Fin.cons c g) = -1) := fun c hc => by
    obtain ⟨w, hw, huniq⟩ := existsUnique_apex hc
    have key : ∀ v, oW.toFun ![v, g 0, g 1, g 2, c] = -oW.toFun (Fin.cons v (Fin.cons c g)) := by
      intro v
      have h := toFun_cons_comp_perm oW v (Fin.cons c g) (finRotate 4)
      rw [sign_finRotate] at h
      convert h using 1
      · congr 1
        funext i
        fin_cases i <;> rfl
      · norm_num
    rw [boundarySign_eq oW hc hw]
    constructor
    · rintro ⟨v, hv⟩
      have h := key v
      rw [hv] at h
      have hvw : v = w := huniq v (by_contra fun hn => by
        rw [oW.toFun_eq_zero _ hn] at h
        exact one_ne_zero (h.trans neg_zero))
      rw [← hvw]
      omega
    · intro h
      exact ⟨w, by rw [key, h, neg_neg]⟩
  have h := (oW.isOrientedSphere_fanTriangles hW hg0).coherent.opposite _ _ _ _ (hmem a ha)
    (hmem b hb) hab
  rw [hpos a ha, hpos b hb] at h
  have hor : ∀ c, (W.boundary 4).IsOrderedFace (Fin.cons c g : Fin 4 → E) →
      boundarySign oW (Fin.cons c g) = 1 ∨ boundarySign oW (Fin.cons c g) = -1 := fun c hc => by
    obtain ⟨w, hw, -⟩ := existsUnique_apex hc
    exact boundarySign_eq oW hc hw ▸ oW.toFun_eq_one_or _ hw
  rcases hor a ha with e | e <;> rcases hor b hb with e' | e' <;> simp_all

/-- The orientation of the boundary, the apex first. -/
def boundaryOrientation (hW : W.IsCombinatorialManifoldWithBoundary 4) :
    (W.boundary 4).Orientation 3 where
  toFun := boundarySign oW
  toFun_eq_zero g hg := dif_neg hg
  toFun_eq_one_or g hg := by
    obtain ⟨w, hw, -⟩ := existsUnique_apex hg
    rw [boundarySign_eq oW hg hw]
    exact oW.toFun_eq_one_or _ hw
  toFun_comp_perm g π := by
    have hiff : (W.boundary 4).IsOrderedFace (g ∘ π) ↔ (W.boundary 4).IsOrderedFace g := by
      unfold IsOrderedFace
      rw [π.injective_comp, ← Finset.image_image, Finset.image_univ_equiv]
    by_cases hg : (W.boundary 4).IsOrderedFace g
    · obtain ⟨w, hw, -⟩ := existsUnique_apex hg
      have hw' : W.IsOrderedFace (Fin.cons w (g ∘ π) : Fin 5 → E) := by
        by_contra hn
        have h := toFun_cons_comp_perm oW w g π
        rw [oW.toFun_eq_zero _ hn] at h
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;>
          rcases oW.toFun_eq_one_or _ hw with e' | e' <;> simp [e, e'] at h
      rw [boundarySign_eq oW hg hw, boundarySign_eq oW (hiff.2 hg) hw', toFun_cons_comp_perm]
    · rw [boundarySign, boundarySign, dif_neg hg, dif_neg (hiff.not.2 hg), mul_zero]
  opposite a b g hab _ ha hb := boundarySign_opposite oW hW hab ha hb

end FurtherTheorems.ShadowExistence
