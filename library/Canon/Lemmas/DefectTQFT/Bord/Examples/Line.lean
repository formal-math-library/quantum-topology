/-
The line with one kind of wall between two phases, as defect data.
-/
import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Examples.Points
import Canon.Lemmas.DefectTQFT.Bord.MapLaws

/-!
# Examples in dimension one

* `DefectTQFT.Witness.wallData`: defect data of dimension `1` with two phases and one point
  defect; when it is positive it has the phase `false` before it and `true` after it.
* `DefectTQFT.Witness.isModelledAt_crossing_iff`: which crossings the data allow.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.Witness

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- A complex of points is modelled at each of them on any adjacency maps. -/
theorem isModelledAt_of_shift_eq (adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1))
    {P : StratifiedComplex L n} {v : ℕ} (hv : v ∈ P.vertices) : IsModelledAt adj P v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (P.label {v}).isSome from hv)
  obtain ⟨hlast, -⟩ := index_eq_last hx
  refine ⟨x, P.orient {v}, hx, by rw [hlast, Fin.val_last], Or.inl ⟨hlast, fun _ => rfl, ?_⟩⟩
  rw [eq_empty_of_lt (P.link v) n.lt_succ_self,
    eq_empty_of_lt (joinSphere (n + 1) x (P.orient {v}) _) n.lt_succ_self]
  exact equivalence_equivalent.refl _

/-- A bijection of the points that keeps labels and signs gives an isomorphism. -/
theorem equivalent_of_renaming {P Q : StratifiedComplex L n} (f : ℕ → ℕ)
    (hf : Set.InjOn f P.vertices) (hl : ∀ v ∈ P.vertices, Q.label {f v} = P.label {v})
    (ho : ∀ v ∈ P.vertices, Q.orient {f v} = P.orient {v})
    (hs : ∀ w ∈ Q.vertices, ∃ v ∈ P.vertices, f v = w) : Equivalent P Q := by
  have h : Q = P.map f := by
    refine eq_map hf (fun u hu => ?_) (fun t ht => ?_) fun u hu => ?_
    · obtain ⟨v, rfl⟩ := exists_eq_singleton hu
      rw [image_singleton, hl v hu]
    · obtain ⟨w, rfl⟩ := exists_eq_singleton ht
      obtain ⟨v, hv, rfl⟩ := hs w ht
      exact ⟨{v}, hv, image_singleton f v⟩
    · obtain ⟨v, rfl⟩ := exists_eq_singleton hu.mem_faces
      rw [image_singleton, ho v hu.mem_faces]
      simp [relabelSign, filter_singleton]
  obtain ⟨e, -⟩ := exists_iso_map P hf
  exact h ▸ ⟨e⟩

/-- An isomorphism sends a point to one with the same label and sign. -/
theorem exists_of_equivalent {P Q : StratifiedComplex L n} (h : Equivalent P Q) {v : ℕ}
    {x : Σ i, L i} (hv : P.label {v} = some x) :
    ∃ w, Q.label {w} = some x ∧ Q.orient {w} = P.orient {v} := by
  obtain ⟨e⟩ := h
  have hface : ({v} : Finset ℕ) ∈ P.faces := by rw [mem_faces, hv]; rfl
  let z : P.Space := ⟨Pi.single v 1, mem_points_of_mem_faces hface
    (fun q => by by_cases hq : q = v <;> simp [hq])
    (fun q hq => by simp [Finset.notMem_singleton.1 hq]) (by simp)⟩
  have hsupp : P.support z.1 = {v} := by
    ext q
    by_cases hq : q = v
    · subst hq
      simp [StratifiedComplex.support, z, mem_vertexFinset, StratifiedComplex.vertices, hface]
    · simp [StratifiedComplex.support, z, hq]
  obtain ⟨w, hw⟩ := exists_eq_singleton (e.toHomeomorph z).2.2.2.1
  have hlabel := e.labelAt_eq z
  rw [labelAt, labelAt, hw, hsupp, hv] at hlabel
  have hy : (e.toHomeomorph z).1 w = 1 := by
    have h1 := sum_eq_one Q (e.toHomeomorph z)
      (s := Q.support (e.toHomeomorph z).1) (filter_subset _ _) subset_rfl
    rwa [hw, sum_singleton] at h1
  have hpos := e.orientation_eq {v} {w} 1 (card_singleton v) (card_singleton w) (fun _ => z)
    (index_eq_last hv).2 (index_eq_last hlabel).2 (fun _ => hsupp.le) (fun _ => hw.le)
    (fun a ha => ⟨z, by simp [show a 0 = 1 by simpa using ha.2], by
      simp [show a 0 = 1 by simpa using ha.2]⟩)
    (by simp [frameDet, z]) (by simp [frameDet, hy])
  refine ⟨w, hlabel, ?_⟩
  simp only [frameDet, Matrix.det_fin_one, Matrix.of_apply, orderEmbOfFin_singleton, z, hy,
    Pi.single_eq_same, mul_one] at hpos
  rcases Int.units_eq_one_or (P.orient {v}) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Q.orient {w}) with h2 | h2 <;> rw [h1, h2] at hpos ⊢ <;>
    norm_num at hpos

/-- The sphere of a positive and of a negative defect are reverses of each other. -/
theorem equivalent_reverse_wallPair (ε : ℤˣ) : Equivalent (wallPair ε).reverse (wallPair (-ε)) := by
  have hv : ∀ v ∈ (wallPair ε).reverse.vertices, v = 0 ∨ v = 1 := fun v h =>
    (mem_vertices_wallPair (ε := ε)).1 h
  refine equivalent_of_renaming id (Set.injOn_id _) (fun v h => ?_) (fun v h => ?_) fun w h => ?_
  · rcases hv v h with rfl | rfl <;>
      simp [StratifiedComplex.reverse, label_wallPair]
  · rw [id_eq]
    rcases hv v h with rfl | rfl
    · rw [orient_reverse (index_eq_last (label_wallPair ε).1).2, (orient_wallPair ε).1,
        (orient_wallPair (-ε)).1]
    · rw [orient_reverse (index_eq_last (label_wallPair ε).2).2, (orient_wallPair ε).2,
        (orient_wallPair (-ε)).2]
  · exact ⟨w, (mem_vertices_wallPair (ε := ε)).2 ((mem_vertices_wallPair (ε := -ε)).1 h), rfl⟩

/-- A pair of points is a sphere. -/
theorem equivalent_underlying_wallPair (ε : ℤˣ) : Equivalent (wallPair ε).underlying
    (joinSphere 1 ⟨Fin.last 1, ⟨⟨⟩, rfl⟩⟩ ε (StratifiedComplex.empty (bulkLabels.{0} 1) 2)) := by
  set J := joinSphere 1 ⟨Fin.last 1, ⟨⟨⟩, rfl⟩⟩ ε (StratifiedComplex.empty (bulkLabels.{0} 1) 2)
    with hJ
  have hJl : ∀ v : ℕ, v < 2 → J.label {2 * v} = some ⟨Fin.last 1, ⟨⟨⟩, rfl⟩⟩ := fun v hv => by
    change joinLabel 1 _ _ _ = _
    unfold joinLabel
    interval_cases v <;> rw [if_neg (by decide), if_pos (by decide)]
  have hv : ∀ v ∈ (wallPair ε).underlying.vertices, v = 0 ∨ v = 1 := fun v h =>
    mem_vertices_wallPair.1 (show ((wallPair ε).label {v}).isSome by
      simpa [StratifiedComplex.vertices, mem_faces, underlying] using h)
  refine equivalent_of_renaming (2 * ·) (fun a _ b _ h => by simp only at h; omega)
    (fun v h => ?_) (fun v h => ?_) fun w h => ?_
  · rcases hv v h with rfl | rfl
    · refine (hJl 0 (by omega)).trans ?_
      simp only [underlying, (label_wallPair ε).1, Option.map_some]
    · refine (hJl 1 (by omega)).trans ?_
      simp only [underlying, (label_wallPair ε).2, Option.map_some]
  · have htop := (index_eq_last (hJl v (by rcases hv v h with rfl | rfl <;> omega))).2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have ho : (wallPair ε).underlying.orient {v} = (wallPair ε).orient {v} :=
      if_pos (index_eq_last hx).2
    rw [ho]
    refine (if_pos htop).trans ?_
    rcases hv v h with rfl | rfl
    · rw [(orient_wallPair ε).1,
        show (range ((Fin.last 1 : ℕ) + 1 - 1 + 1) \ evenPart {2 * 0}).sum id = 1 by decide,
        if_pos (by decide), show shuffleSign ((oddPart ({2 * 0} : Finset ℕ)).image (2 * · + 1))
          ((evenPart {2 * 0}).image (2 * ·)) = 1 by decide]
      simp
    · rw [(orient_wallPair ε).2,
        show (range ((Fin.last 1 : ℕ) + 1 - 1 + 1) \ evenPart {2 * 1}).sum id = 0 by decide,
        if_pos (by decide), show shuffleSign ((oddPart ({2 * 1} : Finset ℕ)).image (2 * · + 1))
          ((evenPart {2 * 1}).image (2 * ·)) = 1 by decide]
      simp
  · have hw : (joinLabel 1 ⟨Fin.last 1, ⟨⟨⟩, rfl⟩⟩
      (StratifiedComplex.empty (bulkLabels.{0} 1) 2) {w}).isSome := h
    unfold joinLabel at hw
    split_ifs at hw with h1 h2
    · simp at hw
    · have hw2 : w % 2 = 0 := by
        by_contra hne
        simp [oddPart, filter_singleton, show w % 2 = 1 by omega] at h2
      simp only [not_or, not_not] at h1
      have hlt : w / 2 ∈ range ((Fin.last 1 : ℕ) + 1 - 1 + 1) :=
        h1.2.1.subset (by simp [evenPart, filter_singleton, hw2])
      rw [Fin.val_last, mem_range] at hlt
      refine ⟨w / 2, ?_, by omega⟩
      change ((wallPair ε).underlying.label {w / 2}).isSome
      rcases (show w / 2 = 0 ∨ w / 2 = 1 by omega) with h | h <;>
        simp [h, underlying, label_wallPair]
    · simp [StratifiedComplex.empty] at hw

/-- The defect data of the line with two phases and one wall: the positive wall has the phase
`false` before it and `true` after it. -/
abbrev wallData : DefectData 1 where
  Label := wallLabel
  adjacency := wallAdjacency
  adjacency_neg i _ := by
    match i with
    | ⟨0, _⟩ => exact (Quot.sound (equivalent_reverse_wallPair 1)).symm
  exists_isDefectSphere i _ ε := by
    match i with
    | ⟨0, _⟩ =>
      exact ⟨wallPair ε, rfl, fun v hv => isModelledAt_of_shift_eq (n := 1) _ hv, ε,
        equivalent_underlying_wallPair ε⟩

/-- A wall is modelled on the data exactly when it is positive from `false` to `true` or negative
from `true` to `false`. -/
theorem isModelledAt_crossing_iff (p q : Bool) (ε : ℤˣ) :
    IsModelledAt wallAdjacency (crossing p q ε) 2 ↔
      (ε = 1 ∧ p = false ∧ q = true) ∨ (ε = -1 ∧ p = true ∧ q = false) := by
  have hl : (crossing p q ε).label {2} = some wall := rfl
  have ho : (crossing p q ε).orient {2} = ε :=
    (orient_segment (ε := ε) ⟨wall, hl, rfl⟩).trans (if_pos rfl)
  obtain ⟨h0, h2, o0, o2, hK⟩ := link_segment_middle p q wall ε
  constructor
  · rintro ⟨x, o, hx, -, ⟨hlast, -, -⟩ | ⟨i, y, δ, S, hxy, hS, hoδ, -, ho1, he⟩⟩
    · rw [hl, Option.some_inj] at hx
      subst hx
      exact absurd hlast (by simp)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl := ho1 rfl
    obtain rfl : δ = ε := by rw [← ho, ← hoδ rfl, one_mul]
    have hS' : Equivalent S (wallPair δ) := class_mk_eq_mk_iff.1 hS
    have side : ∀ {v : ℕ} {b : Bool} {s : ℤˣ}, ((crossing p q δ).link 2).label {v} =
      some (phase b) →
        ((crossing p q δ).link 2).orient {v} = s → (if b then δ else -δ) = -s := by
      intro v b s hv hs
      obtain ⟨w, hw, hwo⟩ := exists_of_equivalent he hv
      obtain ⟨hr, hro, -⟩ := exists_of_label_joinSphere (S := S) hw
      obtain ⟨t, ht, hto⟩ := exists_of_equivalent hS' hr
      rw [← orient_eq_of_label_wallPair ht, hto, ← hs, ← hwo]
      exact (neg_eq_iff_eq_neg.2 hro).symm
    have hp := side h0 o0
    have hq := side h2 o2
    rcases Int.units_eq_one_or δ with rfl | rfl <;> revert hp hq <;> cases p <;> cases q <;> simp
  · intro h
    refine ⟨wall, 1, hl, Nat.zero_le _, Or.inr ⟨0, (), ε, wallPair ε, rfl, rfl,
      fun _ => by rw [one_mul, ho], fun h => absurd h (by simp), fun _ => rfl, ?_⟩⟩
    change Equivalent ((crossing p q ε).link 2) (joinSphere 1 wall 1 (wallPair ε))
    set J := joinSphere 1 wall 1 (wallPair ε)
    have hJl : J.label {1} = some (phase false) ∧ J.label {3} = some (phase true) :=
      ⟨rfl, rfl⟩
    have hJo : J.orient {1} = ε ∧ J.orient {3} = -ε := by
      refine ⟨?_, ?_⟩
      · rw [(exists_of_label_joinSphere hJl.1).2.1, (orient_wallPair ε).1, neg_neg]
      · rw [(exists_of_label_joinSphere hJl.2).2.1, (orient_wallPair ε).2]
    have hJv : ∀ w ∈ J.vertices, w = 1 ∨ w = 3 := fun w hw => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (J.label {w}).isSome from hw)
      obtain ⟨i, y⟩ := x
      obtain rfl := (index_eq_last hx).1
      obtain ⟨hr, -, hw2⟩ := exists_of_label_joinSphere (b := y) hx
      rcases mem_vertices_wallPair.1 (show w / 2 ∈ (wallPair ε).vertices by
        change ((wallPair ε).label {w / 2}).isSome
        rw [hr]; rfl) with h | h <;> omega
    have hK1 : ∀ w ∈ ((crossing p q ε).link 2).vertices, w = 1 ∨ w = 3 := hK
    have hK0 : (1 : ℕ) ∈ ((crossing p q ε).link 2).vertices := by
      change (((crossing p q ε).link 2).label {1}).isSome; rw [crossing, h0]; rfl
    have hK2 : (3 : ℕ) ∈ ((crossing p q ε).link 2).vertices := by
      change (((crossing p q ε).link 2).label {3}).isSome; rw [crossing, h2]; rfl
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine equivalent_of_renaming id (Set.injOn_id _)
        (fun v hv => ?_) (fun v hv => ?_) fun w hw => ?_
      · rcases hK1 v hv with rfl | rfl
        · exact hJl.1.trans h0.symm
        · exact hJl.2.trans h2.symm
      · rcases hK1 v hv with rfl | rfl
        · exact hJo.1.trans o0.symm
        · exact hJo.2.trans o2.symm
      · rcases hJv w hw with rfl | rfl
        · exact ⟨1, hK0, rfl⟩
        · exact ⟨3, hK2, rfl⟩
    · refine equivalent_of_renaming (fun v => 4 - v) (fun a ha b hb h => ?_)
        (fun v hv => ?_) (fun v hv => ?_) fun w hw => ?_
      · have := hK1 a ha; have := hK1 b hb
        simp only at h
        omega
      · rcases hK1 v hv with rfl | rfl
        · exact hJl.2.trans h0.symm
        · exact hJl.1.trans h2.symm
      · rcases hK1 v hv with rfl | rfl
        · exact hJo.2.trans o0.symm
        · exact hJo.1.trans o2.symm
      · rcases hJv w hw with rfl | rfl
        · exact ⟨3, hK2, rfl⟩
        · exact ⟨1, hK0, rfl⟩

/-- The end of a crossing seen from a point: the middle goes to the apex. -/
theorem equivalent_endCone {p q : Bool} {ε : ℤˣ} (a : ℕ) (b : Bool) (o κ : ℤˣ)
    (h : (a = 1 ∧ b = p ∧ κ * o = -1) ∨ (a = 3 ∧ b = q ∧ κ * o = 1)) :
    Equivalent ((crossing p q ε).link a)
      ((dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).endCone 0 κ) := by
  obtain ⟨⟨l1, o1, v1⟩, ⟨l3, o3, v3⟩⟩ := link_crossing_end p q ε
  obtain ⟨hl, ho, hv⟩ := endCone_point b o κ
  have hdata : ((crossing p q ε).link a).label {2} = some (phase b) ∧
      ((crossing p q ε).link a).orient {2} = κ * o ∧
      ∀ w ∈ ((crossing p q ε).link a).vertices, w = 2 := by
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · exact ⟨l1, o1.trans h.symm, v1⟩
    · exact ⟨l3, o3.trans h.symm, v3⟩
  obtain ⟨dl, dor, dv⟩ := hdata
  refine equivalent_of_renaming (fun _ => 0) (fun x hx y hy _ => (dv x hx).trans (dv y hy).symm)
    (fun w hw => ?_) (fun w hw => ?_) fun w hw => ⟨2, ?_, (hv w hw).symm⟩
  · rw [dv w hw]; exact hl.trans dl.symm
  · rw [dv w hw]; exact ho.trans dor.symm
  · change (((crossing p q ε).link a).label {2}).isSome
    rw [dl]; rfl

end DefectTQFT.Witness

end
