/-
The signed count of the points of the ends of a bordism of dimension one.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.Contract
import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions

/-!
# The signed count of points

In dimension one the ends of a bordism have equally many points, counted with signs: every edge
leaves one of its vertices and enters the other, and as many edges enter a vertex that lies in
neither end as leave it.

* `DefectTQFT.DefectBordism.sum_orient_eq`: the two counts agree.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT

open StratifiedComplex Witness

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- An isomorphism of complexes of points is a bijection of the points that keeps the signs. -/
theorem sum_orient_eq_of_equivalent {P Q : StratifiedComplex L n} (h : Equivalent P Q) :
    ∑ v ∈ P.vertexFinset, (P.orient {v} : ℤ) = ∑ w ∈ Q.vertexFinset, (Q.orient {w} : ℤ) := by
  obtain ⟨e⟩ := h
  let z (v : P.vertices) : P.Space := ⟨_, single_mem_points v.2⟩
  have hz (v : P.vertices) : P.support (z v).1 = {(v : ℕ)} := by
    ext q
    by_cases hq : q = v
    · subst hq
      simp [support, mem_vertexFinset, z]
    · simp [support, hq, z]
  choose w hw using fun v : P.vertices => exists_eq_singleton (e.toHomeomorph (z v)).2.2.2.1
  have hone (y : Q.Space) {t : ℕ} (ht : Q.support y.1 = {t}) : y.1 = Pi.single t 1 :=
    eq_single_of_support_subset_singleton y ht.subset
  have ho (v : P.vertices) : Q.orient {w v} = P.orient {(v : ℕ)} := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (P.label {(v : ℕ)}).isSome from v.2)
    have hlabel := e.labelAt_eq (z v)
    rw [labelAt, labelAt, hw, hz, hx] at hlabel
    have hpos := e.orientation_eq {(v : ℕ)} {w v} 1 (card_singleton _) (card_singleton _)
      (fun _ => z v) (index_eq_last hx).2 (index_eq_last hlabel).2 (fun _ => (hz v).le)
      (fun _ => (hw v).le)
      (fun a ha => ⟨z v, by simp [show a 0 = 1 by simpa using ha.2], by
        simp [show a 0 = 1 by simpa using ha.2]⟩)
      (by simp [frameDet, z]) (by simp [frameDet, hone _ (hw v)])
    simp only [frameDet, Matrix.det_fin_one, Matrix.of_apply, orderEmbOfFin_singleton, z,
      hone _ (hw v), Pi.single_eq_same, mul_one] at hpos
    rcases Int.units_eq_one_or (P.orient {(v : ℕ)}) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Q.orient {w v}) with h2 | h2 <;> rw [h1, h2] at hpos ⊢ <;>
      norm_num at hpos
  refine Finset.sum_bij (fun v hv => w ⟨v, mem_vertexFinset.1 hv⟩) (fun v hv => ?_)
    (fun v hv v' hv' h => ?_) (fun t ht => ?_) fun v hv => by rw [ho]
  · exact mem_vertexFinset.2 (show ({w _} : Finset ℕ) ∈ Q.faces from hw ⟨v, mem_vertexFinset.1 hv⟩ ▸
      (e.toHomeomorph (z _)).2.2.2.1)
  · have := e.toHomeomorph.injective (Subtype.ext ((hone _ (hw ⟨v, mem_vertexFinset.1 hv⟩)).trans
      (h ▸ (hone _ (hw ⟨v', mem_vertexFinset.1 hv'⟩)).symm)))
    exact singleton_injective ((hz ⟨v, mem_vertexFinset.1 hv⟩).symm.trans (by rw [this, hz]))
  · let y : Q.Space := ⟨_, single_mem_points (mem_vertexFinset.1 ht)⟩
    obtain ⟨v, hv⟩ := exists_eq_singleton (e.toHomeomorph.symm y).2.2.2.1
    have hvP : v ∈ P.vertices := show ({v} : Finset ℕ) ∈ P.faces from
      hv ▸ (e.toHomeomorph.symm y).2.2.2.1
    refine ⟨v, mem_vertexFinset.2 hvP, ?_⟩
    have h1 : z ⟨v, hvP⟩ = e.toHomeomorph.symm y :=
      Subtype.ext (eq_single_of_support_subset_singleton _ hv.subset).symm
    have h2 := hone _ (hw ⟨v, hvP⟩)
    rw [h1, Homeomorph.apply_symm_apply] at h2
    have h3 := congrFun h2 t
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at h3
    simp [y] at h3

/-- In a complex of dimension one every edge leaves one of its ends and enters the other. -/
theorem sum_sum_orient_link {L : Fin 2 → Type u} (P : StratifiedComplex L 0) :
    ∑ v ∈ P.vertexFinset, ∑ w ∈ (P.link v).vertexFinset, ((P.link v).orient {w} : ℤ) = 0 := by
  classical
  let g (v w : ℕ) : ℤ := if w ∈ (P.link v).vertices then ((P.link v).orient {w} : ℤ) else 0
  have hlink (v w : ℕ) : w ∈ (P.link v).vertices ↔ w ≠ v ∧ ({v, w} : Finset ℕ) ∈ P.faces := by
    change (if v ∈ ({w} : Finset ℕ) ∨ ({w} : Finset ℕ) = ∅ then none
      else P.label (insert v {w})).isSome ↔ _
    split_ifs with h
    · simp only [mem_singleton, singleton_ne_empty, or_false] at h
      simp [h]
    · simp only [mem_singleton, singleton_ne_empty, or_false] at h
      exact ⟨fun h' => ⟨Ne.symm h, h'⟩, fun h' => h'.2⟩
  have hanti (v w : ℕ) : g v w = -g w v := by
    simp only [g]
    by_cases h : w ∈ (P.link v).vertices
    · have h' : v ∈ (P.link w).vertices := by
        rw [hlink] at h ⊢
        exact ⟨h.1.symm, pair_comm v w ▸ h.2⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show ((P.link v).label {w}).isSome from h)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show ((P.link w).label {v}).isSome from h')
      rw [if_pos h, if_pos h', show (P.link v).orient {w} = P.orient {v, w} * shuffleSign {w} {v}
          from if_pos (index_eq_last (n := 1) hx).2,
        show (P.link w).orient {v} = P.orient {w, v} * shuffleSign {v} {w}
          from if_pos (index_eq_last (n := 1) hy).2, pair_comm w v]
      rcases lt_or_gt_of_ne ((hlink v w).1 h).1 with hlt | hlt <;>
        simp [shuffleSign, filter_singleton, hlt, not_lt.2 hlt.le]
    · have h' : v ∉ (P.link w).vertices := by
        rw [hlink] at h ⊢
        exact fun h' => h ⟨h'.1.symm, pair_comm v w ▸ h'.2⟩
      rw [if_neg h, if_neg h', neg_zero]
  have hsum (v : ℕ) : ∑ w ∈ (P.link v).vertexFinset, ((P.link v).orient {w} : ℤ) =
      ∑ w ∈ P.vertexFinset, g v w := by
    rw [← sum_filter_add_sum_filter_not P.vertexFinset (· ∈ (P.link v).vertices),
      sum_eq_zero (s := P.vertexFinset.filter _) (fun w hw => if_neg (mem_filter.1 hw).2), add_zero]
    refine sum_congr (Finset.ext fun w => ?_) fun w hw => (if_pos (mem_filter.1 hw).2).symm
    rw [mem_vertexFinset, mem_filter, mem_vertexFinset]
    exact ⟨fun h => ⟨mem_vertices_of_mem ((hlink v w).1 h).2 (by simp), h⟩, fun h => h.2⟩
  simp only [hsum]
  have h := sum_comm (s := P.vertexFinset) (t := P.vertexFinset) (f := g)
  have h' : ∑ w ∈ P.vertexFinset, ∑ v ∈ P.vertexFinset, g v w =
      -∑ w ∈ P.vertexFinset, ∑ v ∈ P.vertexFinset, g w v := by
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => hanti v w
  omega

/-- The points of the link of a point stratum are those of its transverse sphere. -/
theorem label_joinSphere_point {L : Fin 2 → Type u} (y : L 0) (o : ℤˣ)
    (S : StratifiedComplex L 1) (w : ℕ) :
    (joinSphere 1 ⟨0, y⟩ o S).label {w} = if w % 2 = 1 then S.label {w / 2} else none := by
  change joinLabel (L := L) 1 ⟨0, y⟩ S {w} = _
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · have : ¬ ({w / 2} : Finset ℕ) ⊂ {0} := fun hs => by
      have := card_lt_card hs
      simp at this
    simp [joinLabel, evenPart, filter_singleton, h, this]
  · simp [joinLabel, evenPart, oddPart, filter_singleton, h]

/-- The signs of the link of a point stratum. -/
theorem orient_joinSphere_point {L : Fin 2 → Type u} (y : L 0) (o : ℤˣ)
    (S : StratifiedComplex L 1) {w : ℕ} (hw : w ∈ S.vertices) :
    (joinSphere 1 ⟨0, y⟩ o S).orient {2 * w + 1} = -(o * S.orient {w}) := by
  have h : (joinSphere 1 ⟨0, y⟩ o S).label {2 * w + 1} = S.label {w} := by
    rw [label_joinSphere_point, if_pos (by omega), show (2 * w + 1) / 2 = w by omega]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (S.label {w}).isSome from hw)
  refine (if_pos (index_eq_last (h.trans hx)).2).trans ?_
  simp [evenPart, oddPart, filter_singleton, shuffleSign, show (2 * w + 1) % 2 = 1 by omega,
    show (2 * w + 1) / 2 = w by omega]

/-- The link of a point stratum has the signed count of its transverse sphere up to sign. -/
theorem sum_orient_joinSphere_point {L : Fin 2 → Type u} (y : L 0) (o : ℤˣ)
    (S : StratifiedComplex L 1) :
    ∑ w ∈ (joinSphere 1 ⟨0, y⟩ o S).vertexFinset, ((joinSphere 1 ⟨0, y⟩ o S).orient {w} : ℤ) =
      -(o * ∑ w ∈ S.vertexFinset, (S.orient {w} : ℤ)) := by
  have : (joinSphere 1 ⟨0, y⟩ o S).vertexFinset = S.vertexFinset.image (2 * · + 1) := by
    ext w
    rw [vertexFinset, Set.Finite.mem_toFinset, mem_image]
    change ((joinSphere 1 ⟨0, y⟩ o S).label {w}).isSome ↔ _
    rw [label_joinSphere_point]
    simp only [vertexFinset, Set.Finite.mem_toFinset]
    refine ⟨fun h => ?_, ?_⟩
    · split_ifs at h with h'
      · exact ⟨w / 2, h, by omega⟩
      · simp at h
    · rintro ⟨t, ht, rfl⟩
      rw [if_pos (by omega), show (2 * t + 1) / 2 = t by omega]
      exact ht
  rw [this, sum_image fun a _ b _ h => by omega, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [orient_joinSphere_point y o S (S.finite_vertices.mem_toFinset.1 hw)]
  push_cast
  rfl

end StratifiedComplex

/-- A vertex of a complex of dimension one modelled on defect data has as many edges that enter
it as edges that leave it. -/
theorem StratifiedComplex.IsModelledAt.sum_orient_link {D : DefectData.{u} 1}
    {P : StratifiedComplex D.Label 0} {v : ℕ} (h : IsModelledAt D.adjacency P v) :
    ∑ w ∈ (P.link v).vertexFinset, ((P.link v).orient {w} : ℤ) = 0 := by
  have key (Q : StratifiedComplex D.Label 1) (p q : ℕ) (hp : (Q.label {p}).isSome)
      (hq : (Q.label {q}).isSome) (hv : ∀ v ∈ Q.vertices, v = p ∨ v = q)
      (ho : Q.orient {p} = -Q.orient {q}) :
      ∑ w ∈ Q.vertexFinset, (Q.orient {w} : ℤ) = 0 := by
    have hpq : p ≠ q := fun h => by
      subst h
      rcases Int.units_eq_one_or (Q.orient {p}) with h | h <;> rw [h] at ho <;> simp at ho
    have : Q.vertexFinset = {p, q} := by
      ext w
      rw [vertexFinset, Q.finite_vertices.mem_toFinset, mem_insert, mem_singleton]
      exact ⟨hv w, fun h => h.elim (fun h => h ▸ hp) fun h => h ▸ hq⟩
    rw [this, sum_pair hpq, ho]
    simp
  have hside (a b : D.Label 1) :
      ∑ w ∈ (sidePair (m := 0) a b).vertexFinset, ((sidePair (m := 0) a b).orient {w} : ℤ) = 0 :=
    key _ 0 1 (by rw [(label_sidePair a b).1]; rfl) (by rw [(label_sidePair a b).2]; rfl)
      (fun v hv => mem_vertices_sidePair.1 hv) (by
        rw [(orient_sidePair a b).1, (orient_sidePair a b).2])
  obtain ⟨x, o, -, -, ⟨hi, -, he⟩ | ⟨i, y, ε, S, -, hS, -, -, -, he⟩⟩ := h
  · obtain ⟨i, y⟩ := x
    obtain rfl : i = Fin.last 1 := hi
    obtain ⟨l0, l2, o0, o2⟩ := joinSphere_pair y o (StratifiedComplex.empty D.Label 2)
    rw [sum_orient_eq_of_equivalent he]
    refine key _ 0 2 (Option.isSome_iff_exists.2 ⟨_, l0⟩) (Option.isSome_iff_exists.2 ⟨_, l2⟩)
      (fun v hv => ?_) (o0.trans (congrArg (-·) o2.symm))
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
    exact eq_zero_or_two_of_label_joinSphere hx
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have hS' : ∑ w ∈ S.vertexFinset, (S.orient {w} : ℤ) = 0 := by
      obtain ⟨a, b, h1, h2⟩ := exists_sidePair D y
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact (sum_orient_eq_of_equivalent (n := 1) (class_mk_eq_mk_iff.1 (hS.trans h1))).trans
          (hside a b)
      · exact (sum_orient_eq_of_equivalent (n := 1) (class_mk_eq_mk_iff.1 (hS.trans h2))).trans
          (hside b a)
    rw [sum_orient_eq_of_equivalent he]
    exact (sum_orient_joinSphere_point y o S).trans (by rw [hS', mul_zero, neg_zero])

/-- The cone at a point has the apex alone, with the sign of the point times that of the end. -/
theorem StratifiedComplex.sum_orient_endCone {L : Fin 2 → Type u} (M : StratifiedComplex L 1)
    {v : ℕ} (hv : v ∈ M.vertices) (κ : ℤˣ) :
    ∑ w ∈ (M.endCone v κ).vertexFinset, ((M.endCone v κ).orient {w} : ℤ) =
      κ * M.orient {v} := by
  have hv0 : {0} ∈ (M.endCone v κ).faces :=
    mem_faces_endCone.2 ⟨singleton_nonempty 0, by simpa using empty_mem_coneBase hv⟩
  have h : (M.endCone v κ).vertexFinset = {0} := by
    ext w
    rw [vertexFinset, Set.Finite.mem_toFinset, mem_singleton]
    refine ⟨fun hw => ?_, fun hw => hw ▸ hv0⟩
    by_contra hw0
    obtain ⟨-, h1, h2⟩ := mem_faces_endCone.1 hw
    rw [erase_eq_of_notMem (by simpa using Ne.symm hw0), image_singleton] at h1 h2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
    have := M.card_le hx
    rw [card_pair fun h => h1 (mem_singleton.2 h)] at this
    have := x.1.is_le
    omega
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv0
  rw [h, sum_singleton,
    show (M.endCone v κ).orient {0} = _ from if_pos (index_eq_last (n := 1) hx).2]
  simp [shuffleSign]

/-- In dimension one a bordism has as many points at its incoming end as at its outgoing end,
counted with signs. -/
theorem DefectBordism.sum_orient_eq {D : DefectData.{u} 1} {M N : DefectObj D}
    (W : DefectBordism M N) :
    ∑ v ∈ M.complex.vertexFinset, (M.complex.orient {v} : ℤ) =
      ∑ v ∈ N.complex.vertexFinset, (N.complex.orient {v} : ℤ) := by
  have hM (v : ℕ) (hv : v ∈ M.complex.vertexFinset) :
      ∑ w ∈ (W.complex.link (W.inMap v)).vertexFinset,
        ((W.complex.link (W.inMap v)).orient {w} : ℤ) = -M.complex.orient {v} := by
    obtain ⟨e, -⟩ := W.cone_in v (mem_vertexFinset.1 hv)
    rw [sum_orient_eq_of_equivalent ⟨e⟩]
    exact (sum_orient_endCone M.complex (mem_vertexFinset.1 hv) _).trans (by simp)
  have hN (v : ℕ) (hv : v ∈ N.complex.vertexFinset) :
      ∑ w ∈ (W.complex.link (W.outMap v)).vertexFinset,
        ((W.complex.link (W.outMap v)).orient {w} : ℤ) = N.complex.orient {v} := by
    obtain ⟨e, -⟩ := W.cone_out v (mem_vertexFinset.1 hv)
    rw [sum_orient_eq_of_equivalent ⟨e⟩]
    exact (sum_orient_endCone N.complex (mem_vertexFinset.1 hv) _).trans (by simp)
  have h := sum_sum_orient_link W.complex
  have hin (v : ℕ) (hv : v ∈ M.complex.vertices) : W.inMap v ∈ W.complex.vertices := by
    have := W.label_in {v} hv
    rw [image_singleton] at this
    exact (congrArg Option.isSome this).trans hv
  have hout (v : ℕ) (hv : v ∈ N.complex.vertices) : W.outMap v ∈ W.complex.vertices := by
    have := W.label_out {v} hv
    rw [image_singleton] at this
    exact (congrArg Option.isSome this).trans hv
  have hsub : M.complex.vertexFinset.image W.inMap ∪ N.complex.vertexFinset.image W.outMap ⊆
      W.complex.vertexFinset :=
    union_subset (image_subset_iff.2 fun v hv => mem_vertexFinset.2 (hin v (mem_vertexFinset.1 hv)))
      (image_subset_iff.2 fun v hv => mem_vertexFinset.2 (hout v (mem_vertexFinset.1 hv)))
  rw [← sum_subset hsub fun v hv hv' => IsModelledAt.sum_orient_link (W.isModelled v
      (mem_vertexFinset.1 hv)
      (fun ⟨t, ht, h⟩ => hv' (mem_union_left _ (mem_image.2 ⟨t, mem_vertexFinset.2 ht, h⟩)))
      fun ⟨t, ht, h⟩ => hv' (mem_union_right _ (mem_image.2 ⟨t, mem_vertexFinset.2 ht, h⟩))),
    sum_union (Finset.disjoint_left.2 fun v hv hv' => ?_),
    sum_image fun a ha b hb => W.injOn_in (mem_vertexFinset.1 ha) (mem_vertexFinset.1 hb),
    sum_image fun a ha b hb => W.injOn_out (mem_vertexFinset.1 ha) (mem_vertexFinset.1 hb),
    sum_congr rfl hM, sum_congr rfl hN, sum_neg_distrib] at h
  · omega
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨b, hb, hab⟩ := mem_image.1 hv'
    exact Set.disjoint_left.1 W.disjoint_ends ⟨a, mem_vertexFinset.1 ha, rfl⟩
      ⟨b, mem_vertexFinset.1 hb, hab⟩

end DefectTQFT

end
