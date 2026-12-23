/-
The cells of a covered polyhedron, their signed faces and the signs of the tetrahedra.
-/
import Canon.Lemmas.TorusTheorem.Homology.Signs
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside

/-!
# Cells and signed faces of a covered polyhedron

The lifted faces of each dimension, with vertices in the order of their images below, have signed
faces whose composite is zero; an orientation of the tetrahedra gives each lifted tetrahedron a
sign, and the two tetrahedra at a triangle give it opposite signs.

## Main definitions

* `TorusTheorem.LiftedCell`: the lifted faces of one dimension.
* `TorusTheorem.cellFace`: the signed faces of one.
* `TorusTheorem.cellWeight`: the sign of a tetrahedron.

## Main results

* `TorusTheorem.cellFace_cellFace`: the composite of signed faces is zero.
* `TorusTheorem.cellWeight_mul_cellFace`: the two tetrahedra at a triangle.
-/

open Set Topology Geometry
open Canon (topFaces mem_topFaces)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces)
open Canon.TriangleSurface (IsTetrahedralOrientation)

/-- An order on all points, used to write out the vertices of a simplex. -/
abbrev pointOrder (E : Type*) : LinearOrder E where
  toPartialOrder := (linearOrderOfSTO (WellOrderingRel (α := E))).toPartialOrder
  le_total := (linearOrderOfSTO (WellOrderingRel (α := E))).le_total
  toDecidableLE := fun _ _ => Classical.propDecidable _
  toDecidableEq := fun a b => Classical.propDecidable (a = b)
  toDecidableLT := fun _ _ => Classical.propDecidable _

attribute [local instance] pointOrder

/-- The lifted faces with `k + 1` vertices. -/
abbrev LiftedCell {M T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (k : ℕ) :=
  {a : Finset T // a ∈ liftedFaces p K ρ ∧ a.card = k + 1}

variable {M T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {k : ℕ}

/-- The part of a cell without one vertex. -/
def cellErase (x : LiftedCell p K ρ (k + 1)) {v : T} (hv : v ∈ x.1) : LiftedCell p K ρ k :=
  ⟨x.1.erase v, by
    have hc : (x.1.erase v).card = k + 1 := by
      rw [Finset.card_erase_of_mem hv, x.2.2]
      rfl
    exact ⟨IsCoveredPolyhedron.down_closed x.2.1 (Finset.erase_subset v x.1)
      (Finset.card_pos.1 (by omega)), hc⟩⟩

/-- The signed faces of a cell, its vertices ordered by their images below. -/
def cellFace (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (coord : M → E) (k : ℕ)
    (x : LiftedCell p K ρ (k + 1)) : LiftedCell p K ρ k →₀ ℚ :=
  ∑ v ∈ x.1.attach, Finsupp.single (cellErase x v.2) (vertexSign (coord ∘ p) x.1 v)

/-- The coefficient at the face opposite a vertex is its sign. -/
theorem cellFace_erase (x : LiftedCell p K ρ (k + 1)) {v : T} (hv : v ∈ x.1) :
    cellFace p K ρ coord k x (cellErase x hv) = vertexSign (coord ∘ p) x.1 v := by
  rw [cellFace, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨v, hv⟩]
  · simp
  · intro u _ hu
    rw [Finsupp.single_apply, if_neg]
    intro e
    exact hu (Subtype.ext ((Finset.erase_inj x.1 u.2).1 (congrArg Subtype.val e)))
  · exact fun hh => absurd (Finset.mem_attach _ _) hh

/-- A part with one vertex fewer is the face opposite some vertex. -/
theorem exists_cellErase_eq {x : LiftedCell p K ρ (k + 1)} {y : LiftedCell p K ρ k}
    (hyx : y.1 ⊆ x.1) : ∃ (v : T) (hv : v ∈ x.1), cellErase x hv = y := by
  obtain ⟨d, hd, he⟩ := Finset.exists_eq_insert_iff.2 ⟨hyx, by rw [y.2.2, x.2.2]⟩
  have hdx : d ∈ x.1 := he ▸ Finset.mem_insert_self d y.1
  exact ⟨d, hdx, Subtype.ext (show x.1.erase d = y.1 by rw [← he, Finset.erase_insert hd])⟩

/-- The cofaces are the cells around. -/
theorem cellFace_ne_zero_iff {x : LiftedCell p K ρ (k + 1)} {y : LiftedCell p K ρ k} :
    cellFace p K ρ coord k x y ≠ 0 ↔ y.1 ⊆ x.1 := by
  constructor
  · intro h
    rw [cellFace, Finsupp.finsetSum_apply] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [← (Finsupp.single_apply_ne_zero.1 hv).1.symm]
    exact Finset.erase_subset _ _
  · intro h
    obtain ⟨v, hv, rfl⟩ := exists_cellErase_eq h
    rw [cellFace_erase]
    exact vertexSign_ne_zero _ _ _

/-- A linear combination of the signed faces of one cell. -/
theorem linearCombination_cellFace {N : Type*} [AddCommGroup N] [Module ℚ N]
    (F : LiftedCell p K ρ k → N) (x : LiftedCell p K ρ (k + 1)) :
    Finsupp.linearCombination ℚ F (cellFace p K ρ coord k x) =
      ∑ v ∈ x.1.attach, vertexSign (coord ∘ p) x.1 v • F (cellErase x v.2) := by
  simp [cellFace, map_sum]

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {K₂ : SimplicialComplex ℝ E}
  (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- The composite of two signed faces is zero. -/
theorem cellFace_cellFace (x : LiftedCell p K ρ (k + 2)) :
    Finsupp.linearCombination ℚ (cellFace p K ρ coord k) (cellFace p K ρ coord (k + 1) x) = 0 := by
  ext y
  rw [linearCombination_cellFace]
  let f : T → T → ℚ := fun v u => if (x.1.erase v).erase u = y.1 then
    vertexSign (coord ∘ p) x.1 v * vertexSign (coord ∘ p) (x.1.erase v) u else 0
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply]
  calc ∑ v ∈ x.1.attach, vertexSign (coord ∘ p) x.1 v *
        cellFace p K ρ coord k (cellErase x v.2) y
      = ∑ v ∈ x.1.attach, ∑ u ∈ x.1.erase v, f v u := Finset.sum_congr rfl fun v _ => by
        rw [cellFace, Finsupp.finsetSum_apply, Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (Finset.sum_attach _ (f v))
        simp only [f, Finsupp.single_apply, mul_ite, mul_zero]
        by_cases he : (x.1.erase v).erase u = y.1
        · rw [if_pos he]
          exact if_pos (Subtype.ext he)
        · rw [if_neg he]
          exact if_neg fun e => he (congrArg Subtype.val e)
    _ = ∑ v ∈ x.1, ∑ u ∈ x.1.erase v, f v u :=
        Finset.sum_attach x.1 fun v => ∑ u ∈ x.1.erase v, f v u
    _ = 0 := sum_sum_erase_eq_zero f fun v hv u hu hne => by
        simp only [f, Finset.erase_right_comm (a := u) (b := v)]
        split_ifs
        · exact vertexSign_mul_erase (h.injOn_coord x.2.1) hv hu hne
        · simp

/-- The signed ends of an edge have total zero. -/
theorem aug_cellFace (x : LiftedCell p K ρ 1) :
    Finsupp.linearCombination ℚ (fun _ : LiftedCell p K ρ 0 => (1 : ℚ))
      (cellFace p K ρ coord 0 x) = 0 := by
  rw [linearCombination_cellFace]
  obtain ⟨a, b, hab, hx⟩ := Finset.card_eq_two.1 x.2.2
  rw [Finset.sum_attach x.1 fun v => vertexSign (coord ∘ p) x.1 v • (1 : ℚ), hx,
    Finset.sum_pair hab]
  have hc := h.injOn_coord x.2.1
  rw [hx] at hc
  have hne : (coord ∘ p) a ≠ (coord ∘ p) b := fun e => hab (hc (by simp) (by simp) e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  all_goals
    simp only [Function.comp_apply] at hlt
    simp [vertexSign, Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt]

/-- Finitely many cells are around a cell. -/
theorem finite_setOf_cell_superset (y : LiftedCell p K ρ k) :
    {x : LiftedCell p K ρ (k + 1) | y.1 ⊆ x.1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => x.1.image (coord ∘ p))
    (h.finite_K.subset (image_subset_iff.2 fun x _ => (h.image_coord_mem x.2.1 : _)))
    fun x hx x' hx' e => Subtype.ext ?_
  exact (h.exists_unique_above y.2.1 (h.image_coord_mem x'.2.1)
    (Finset.image_subset_image hx')).unique ⟨x.2.1, hx, e⟩ ⟨x'.2.1, hx', rfl⟩

omit h

/-- The sign of a tetrahedron below: whether the increasing order of its vertices is positive. -/
def baseWeight (P : E → E → E → E → Prop) (s : Finset E) : ℚ :=
  if hs : s.card = 4 then
    if P (s.orderEmbOfFin hs 0) (s.orderEmbOfFin hs 1) (s.orderEmbOfFin hs 2)
      (s.orderEmbOfFin hs 3) then 1 else -1
  else 1

/-- The sign of a lifted tetrahedron. -/
def cellWeight (P : E → E → E → E → Prop) (coord : M → E) (q : LiftedCell p K ρ 3) : ℚ :=
  baseWeight P (q.1.image (coord ∘ p))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A sign of a tetrahedron is not zero. -/
theorem cellWeight_ne_zero (P : E → E → E → E → Prop) (q : LiftedCell p K ρ 3) :
    cellWeight P coord q ≠ 0 := by
  unfold cellWeight baseWeight
  split_ifs <;> norm_num

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A sign of a tetrahedron is its own inverse. -/
theorem cellWeight_mul_self (P : E → E → E → E → Prop) (q : LiftedCell p K ρ 3) :
    cellWeight P coord q * cellWeight P coord q = 1 := by
  unfold cellWeight baseWeight
  split_ifs <;> norm_num

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The sign of a tetrahedron times that of a face is read off the order that puts the opposite
vertex last. -/
theorem baseWeight_mul_vertexSign {Q : Finset (Finset E)} {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation Q P) {s : Finset E} (hsQ : s ∈ Q) (hs : s.card = 4) {d : E}
    (hd : d ∈ s) (hu : (s.erase d).card = 3) :
    baseWeight P s * vertexSign id s d =
      -(if P ((s.erase d).orderEmbOfFin hu 0) ((s.erase d).orderEmbOfFin hu 1)
        ((s.erase d).orderEmbOfFin hu 2) d then (1 : ℚ) else -1) := by
  set b := s.orderEmbOfFin hs
  have himb : Finset.univ.image b = s := by simp [b]
  obtain ⟨i, rfl⟩ : ∃ i, b i = d := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (himb.symm ▸ hd : d ∈ Finset.univ.image b)
    exact ⟨i, hi⟩
  have hsub : (fun j => b (i.succAbove j)) = (s.erase (b i)).orderEmbOfFin hu :=
    Finset.orderEmbOfFin_unique hu (fun j => Finset.mem_erase.2
      ⟨fun e => Fin.succAbove_ne i j (b.injective e), Finset.orderEmbOfFin_mem s hs _⟩)
      (b.strictMono.comp (Fin.strictMono_succAbove i))
  have hsign : vertexSign id s (b i) = (-1) ^ (i : ℕ) := by
    conv_lhs => rw [← himb]
    exact vertexSign_of_strictMono (c := id) b.strictMono i
  rw [← hsub, hsign, baseWeight, dif_pos hs]
  have hmem : ∀ {y₀ y₁ y₂ y₃ : E}, ({y₀, y₁, y₂, y₃} : Finset E) = {b 0, b 1, b 2, b 3} →
      ({y₀, y₁, y₂, y₃} : Finset E) ∈ Q := by
    intro y₀ y₁ y₂ y₃ e
    have : ({b 0, b 1, b 2, b 3} : Finset E) = s := by
      conv_rhs => rw [← himb]
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
    rw [e, this]
    exact hsQ
  have e₁ := hP.swap_last (b 0) (b 1) (b 2) (b 3) (hmem rfl)
  have e₂ := hP.swap_mid (b 0) (b 1) (b 2) (b 3) (hmem rfl)
  have e₃ := hP.swap_last (b 0) (b 2) (b 1) (b 3) (hmem (by ext; simp; tauto))
  have e₄ := hP.swap_fst (b 0) (b 1) (b 2) (b 3) (hmem rfl)
  have e₅ := hP.swap_mid (b 1) (b 0) (b 2) (b 3) (hmem (by ext; simp; tauto))
  have e₆ := hP.swap_last (b 1) (b 2) (b 0) (b 3) (hmem (by ext; simp; tauto))
  fin_cases i
  · change (if P (b 0) (b 1) (b 2) (b 3) then (1 : ℚ) else -1) * (-1) ^ 0 =
      -(if P (b 1) (b 2) (b 3) (b 0) then 1 else -1)
    simp only [e₆, e₅, e₄, not_not]
    split_ifs <;> norm_num
  · change (if P (b 0) (b 1) (b 2) (b 3) then (1 : ℚ) else -1) * (-1) ^ 1 =
      -(if P (b 0) (b 2) (b 3) (b 1) then 1 else -1)
    simp only [e₃, e₂, not_not]
    split_ifs <;> norm_num
  · change (if P (b 0) (b 1) (b 2) (b 3) then (1 : ℚ) else -1) * (-1) ^ 2 =
      -(if P (b 0) (b 1) (b 3) (b 2) then 1 else -1)
    simp only [e₁]
    split_ifs <;> norm_num
  · change (if P (b 0) (b 1) (b 2) (b 3) then (1 : ℚ) else -1) * (-1) ^ 3 =
      -(if P (b 0) (b 1) (b 2) (b 3) then 1 else -1)
    split_ifs <;> norm_num

include h

/-- The two tetrahedra at a triangle give it opposite signs. -/
theorem cellWeight_mul_cellFace {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (topFaces h.finite_K 3) P) {q q' : LiftedCell p K ρ 3}
    {t : LiftedCell p K ρ 2} (ht : t.1 ⊆ q.1) (ht' : t.1 ⊆ q'.1) (hne : q ≠ q') :
    cellWeight P coord q * cellFace p K ρ coord 2 q t +
      cellWeight P coord q' * cellFace p K ρ coord 2 q' t = 0 := by
  set u := t.1.image (coord ∘ p) with hu_def
  have huc : u.card = 3 := by
    rw [Finset.card_image_of_injOn (h.injOn_coord t.2.1), t.2.2]
  have key : ∀ r : LiftedCell p K ρ 3, t.1 ⊆ r.1 → ∃ d, insert d u = r.1.image (coord ∘ p) ∧
      d ∉ u ∧ insert d u ∈ topFaces h.finite_K 3 ∧
      cellWeight P coord r * cellFace p K ρ coord 2 r t =
        -(if P (u.orderEmbOfFin huc 0) (u.orderEmbOfFin huc 1) (u.orderEmbOfFin huc 2) d
          then (1 : ℚ) else -1) := by
    intro r htr
    obtain ⟨v, hv, hvt⟩ := exists_cellErase_eq htr
    have hvt' : r.1.erase v = t.1 := congrArg Subtype.val hvt
    have hinj := h.injOn_coord r.2.1
    have hcard : (r.1.image (coord ∘ p)).card = 4 := by
      rw [Finset.card_image_of_injOn hinj, r.2.2]
    have himg : (r.1.image (coord ∘ p)).erase ((coord ∘ p) v) = u := by
      rw [hu_def, ← hvt']
      ext y
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hy, w, hw, rfl⟩
        exact ⟨w, ⟨fun e => hy (e ▸ rfl), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwv, hw⟩, rfl⟩
        exact ⟨fun e => hwv (hinj hw hv e), w, hw, rfl⟩
    have hvm : (coord ∘ p) v ∈ r.1.image (coord ∘ p) := Finset.mem_image_of_mem _ hv
    have hins : insert ((coord ∘ p) v) u = r.1.image (coord ∘ p) := by
      rw [← himg, Finset.insert_erase hvm]
    have hQ : r.1.image (coord ∘ p) ∈ topFaces h.finite_K 3 :=
      (mem_topFaces h.finite_K).2 ⟨h.image_coord_mem r.2.1, hcard⟩
    refine ⟨_, hins, himg ▸ Finset.notMem_erase _ _, hins ▸ hQ, ?_⟩
    rw [← hvt, cellFace_erase, cellWeight,
      ← vertexSign_image (c' := id) (c := coord ∘ p) hinj (fun _ _ => rfl) hv,
      baseWeight_mul_vertexSign hP hQ hcard hvm (himg ▸ huc)]
    simp only [himg]
  obtain ⟨d, hd, hdu, hQ, hq⟩ := key q ht
  obtain ⟨d', hd', -, hQ', hq'⟩ := key q' ht'
  have hdd : d ≠ d' := fun e => hne <| Subtype.ext <|
    (h.exists_unique_above t.2.1 (h.image_coord_mem q'.2.1)
      (Finset.image_subset_image ht')).unique ⟨q.2.1, ht, by rw [← hd, ← hd', e]⟩
      ⟨q'.2.1, ht', rfl⟩
  have himu : ∀ e : E, insert e u = ({u.orderEmbOfFin huc 0, u.orderEmbOfFin huc 1,
      u.orderEmbOfFin huc 2, e} : Finset E) := fun e => by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ u huc]
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Finset.mem_singleton]
    simp only [show Fin.succ (0 : Fin 2) = 1 from rfl,
      show Fin.succ (Fin.succ (0 : Fin 1)) = (2 : Fin 3) from rfl, eq_comm (a := y)]
    tauto
  have hopp := hP.opposite _ _ _ d d' (himu d ▸ hQ) (himu d' ▸ hQ') hdd
  rw [hq, hq']
  split_ifs <;> simp_all

end TorusTheorem
