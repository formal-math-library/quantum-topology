import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel

/-!
# The sphere around the end of a line without sheets

For any defect data, a line whose circle lies in one region can end at a point: the sphere of
that point is the boundary of a tetrahedron in the region, with the line at one of its vertices.

## Main definitions

* `DefectTQFT.EndPoint.endSphere r l`: this sphere, from which the line `l` leaves at the
  vertex `0`.

## Main results

* `DefectTQFT.EndPoint.isDefectSphere_endSphere`: it is a decorated sphere.
-/

open Finset DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace DefectTQFT.EndPoint

variable {D : DefectData.{u} 3} (r : D.Label 3) (l : D.Label 1)

/-- The labels of the sphere with the line at the vertex `0`. -/
def endLabel (u : Finset ℕ) : Option (Σ i, D.Label i) :=
  if u = {0} then some ⟨1, l⟩ else (tetrahedronComplex r).label u

/-- The labels are given where the sphere of the region has simplices. -/
theorem isSome_endLabel (u : Finset ℕ) :
    (endLabel r l u).isSome = ((tetrahedronComplex r).label u).isSome := by
  by_cases hu : u = {0}
  · subst hu
    refine (congrArg Option.isSome (if_pos rfl)).trans ?_
    exact Eq.symm ((congrArg Option.isSome
      ((label_tetrahedron r _).trans (if_pos (by decide)))).trans rfl)
  · exact congrArg Option.isSome (if_neg hu)

/-- The tetrahedral sphere of the region with the line leaving at the vertex `0`. -/
def endSphere : StratifiedComplex D.Label 1 where
  label := endLabel r l
  label_empty := (if_neg (by simp [eq_comm (a := (∅ : Finset ℕ))])).trans
    (tetrahedronComplex r).label_empty
  finite_faces := (tetrahedronComplex r).finite_faces.subset fun u hu =>
    (isSome_endLabel r l u).symm.trans hu
  isSome_of_subset s t hs hts ht := by
    rw [isSome_endLabel] at hs ⊢
    exact (tetrahedronComplex r).isSome_of_subset hs hts ht
  card_le s x hx := by
    by_cases hs : s = {0}
    · obtain rfl := Option.some_inj.1 ((if_pos hs).symm.trans hx)
      simp [hs]
    · exact (tetrahedronComplex r).card_le ((if_neg hs).symm.trans hx)
  orient := topOrient (endLabel r l) 1 fun u =>
    if u = {0} then 1 else (tetrahedronComplex r).orient u
  orient_eq_one := topOrient_eq_one _ _ _

/-- The vertex `0` carries the line. -/
theorem label_zero : (endSphere r l).label {0} = some ⟨1, l⟩ := by
  change endLabel r l {0} = _
  simp [endLabel]

/-- The line leaves at the vertex `0`. -/
theorem orient_zero : (endSphere r l).orient {0} = 1 := by
  have h : (endSphere r l).IsTop {0} := ⟨⟨1, l⟩, label_zero r l, by simp⟩
  simp only [endSphere, topOrient]
  refine (if_pos h).trans ?_
  simp

/-- Every other simplex lies in the region. -/
theorem eq_region {u : Finset ℕ} {x : Σ i, D.Label i} (hu : u ≠ {0})
    (hx : (endSphere r l).label u = some x) : x = ⟨3, r⟩ := by
  have h := (if_neg hu).symm.trans hx
  rw [label_tetrahedron] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- Away from the end it is the sphere of the region. -/
theorem endSphere_eq {u : Finset ℕ} (hu : u.card ≠ 1) :
    (endSphere r l).label u = (tetrahedronComplex r).label u ∧
      (endSphere r l).orient u = (tetrahedronComplex r).orient u := by
  have h0 : u ≠ {0} := fun h => hu (h ▸ card_singleton 0)
  have hl : endLabel r l u = (tetrahedronComplex r).label u := if_neg h0
  refine ⟨hl, ?_⟩
  by_cases ht : (endSphere r l).IsTop u
  · exact (if_pos ht).trans (if_neg h0)
  · rw [StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, hx, hc⟩,
      StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, hl.trans hx, hc⟩]

/-- Its links are those of the sphere of the region. -/
theorem link_endSphere (v : ℕ) :
    (endSphere r l).link v = (tetrahedronComplex r).link v := by
  have hcard : ∀ {u : Finset ℕ}, ¬(v ∈ u ∨ u = ∅) → (insert v u).card ≠ 1 := fun {u} hu => by
    rw [card_insert_of_notMem fun hv => hu (.inl hv)]
    have := Finset.card_pos.2 (nonempty_iff_ne_empty.2 fun he => hu (.inr he))
    omega
  have hl : ∀ u, ((endSphere r l).link v).label u =
      ((tetrahedronComplex r).link v).label u := fun u => by
    by_cases hu : v ∈ u ∨ u = ∅
    · exact (if_pos hu).trans (if_pos hu).symm
    · exact (if_neg hu).trans ((endSphere_eq r l (hcard hu)).1.trans (if_neg hu).symm)
  refine StratifiedComplex.ext (funext hl) (funext fun u => ?_)
  by_cases ht : ((endSphere r l).link v).IsTop u
  · obtain ⟨x, hx, hc⟩ := ht
    have hx' := (hl u).symm.trans hx
    refine (if_pos ⟨x, hx, hc⟩).trans (Eq.trans ?_ (if_pos ⟨x, hx', hc⟩).symm)
    have hu : ¬(v ∈ u ∨ u = ∅) := fun hu => by
      have := hx.symm.trans (if_pos hu)
      simp at this
    exact congrArg (· * shuffleSign u {v}) (endSphere_eq r l (hcard hu)).2
  · rw [StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, hx, hc⟩,
      StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, (hl u).trans hx, hc⟩]

/-- The order in which the transverse circle of the end runs through the vertices `1, 3, 5`. -/
def endCycle (i : ℕ) : ℕ :=
  if i < 3 then 2 * (([0, 2, 1] : List ℕ).getD i 0) + 1 else 2 * i + 1

/-- This order is a numbering. -/
theorem endCycle_injective : Function.Injective endCycle := by
  have key : ∀ i < 3, endCycle i < 7 ∧ ∀ j < 3, endCycle i = endCycle j → i = j := by decide
  intro i j hij
  rcases lt_or_ge i 3 with hi | hi <;> rcases lt_or_ge j 3 with hj | hj
  · exact (key i hi).2 j hj hij
  · have := (key i hi).1
    rw [hij, endCycle, if_neg (not_lt.2 hj)] at this
    omega
  · have := (key j hj).1
    rw [← hij, endCycle, if_neg (not_lt.2 hi)] at this
    omega
  · simp only [endCycle, if_neg (not_lt.2 hi), if_neg (not_lt.2 hj)] at hij
    omega

/-- The simplices of the transverse circle. -/
theorem end_simplices : ∀ u ∈ ({1, 3, 5} : Finset ℕ).powerset,
    (u.Nonempty ∧ evenPart u = ∅ ∧
      ∃ i < 3, oddPart u = {i} ∨ oddPart u = {i, (i + 1) % 3}) ↔
      ∃ i < 3, u = {endCycle i} ∨ u = {endCycle i, endCycle ((i + 1) % 3)} := by
  decide

/-- Their signs. -/
theorem end_signs : ∀ i < 3,
    ({endCycle i, endCycle ((i + 1) % 3)} : Finset ℕ) ⊆ {1, 3, 5} ∧
    ({endCycle i} : Finset ℕ) ⊆ {1, 3, 5} ∧
    evenPart {endCycle i, endCycle ((i + 1) % 3)} = ∅ ∧
    ∃ a < 3, oddPart {endCycle i, endCycle ((i + 1) % 3)} = {a, (a + 1) % 3} ∧
      -(if a < (a + 1) % 3 then (1 : ℤˣ) else -1) =
        if endCycle i < endCycle ((i + 1) % 3) then 1 else -1 := by
  decide

/-- The circle of a point inside the line is a circle in the region. -/
theorem equivalent_end (wall : Fin 0 → D.Label 2 × ℤˣ) :
    Equivalent (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4))
      (joinSphere 2 (⟨1, l⟩ : Σ i, D.Label i) 1 (circleSphere wall fun _ => r)) := by
  set S := circleSphere wall (fun _ => r) with hS
  have hq : ∀ u : Finset ℕ,
      (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4)).label u =
        if u.Nonempty ∧ u ⊂ ({0, 2, 4} : Finset ℕ) then some ⟨3, r⟩ else none :=
    fun u => label_joinSphere_empty r (by norm_num) 1 u
  have hl : ∀ u : Finset ℕ,
      (joinSphere 2 (⟨1, l⟩ : Σ i, D.Label i) 1 S).label u =
        if u.Nonempty ∧ evenPart u = ∅ then S.label (oddPart u) else none := fun u => by
    change (if u = ∅ ∨ ¬ evenPart u ⊂ range 1 ∨ (1 : ℕ) + 1 < 2 then none
      else if oddPart u = ∅ then some _ else S.label (oddPart u)) = _
    by_cases hu : u.Nonempty ∧ evenPart u = ∅
    · have hodd : oddPart u ≠ ∅ := fun h0 => hu.1.ne_empty <| subset_empty.1 <| by
        simpa [hu.2, h0] using subset_of_parts (u := u) subset_rfl subset_rfl
      rw [if_pos hu, if_neg, if_neg hodd]
      rintro (h' | h' | h')
      · exact hu.1.ne_empty h'
      · exact h' (by rw [hu.2]; decide)
      · omega
    · rw [if_neg hu, if_pos]
      by_cases h0 : u = ∅
      · exact .inl h0
      · refine .inr (.inl fun hss => hu ⟨nonempty_iff_ne_empty.2 h0, ?_⟩)
        refine (subset_singleton_iff.1 (hss.1.trans
          (show range 1 ⊆ ({0} : Finset ℕ) by decide))).resolve_right fun he => ?_
        rw [he] at hss
        exact hss.2 (by decide)
  have hall : ∀ s x, S.label s = some x → x = (⟨3, r⟩ : Σ i, D.Label i) := fun s x hx => by
    simp only [hS, circleSphere, circleLabel, circleVertexLabel] at hx
    split_ifs at hx <;>
      first
        | exact (Option.some.inj hx).symm
        | exact absurd (‹_ ∧ _› : _) (by simp)
  refine equivalent_of_circles (m := 1) (m' := 1) one_pos one_pos (f := (2 * ·))
    (fun i j hij => by simpa using hij) (f' := endCycle) endCycle_injective
    (ℓ := (⟨3, r⟩ : Σ i, D.Label i)) rfl (fun u => ?_) (fun u => ?_) (fun u x hx => ?_)
    (fun u x hx => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · rw [hq, isSome_ite_none]
    by_cases hu : u ∈ ({0, 2, 4} : Finset ℕ).powerset
    · exact circle_simplices u hu
    · refine iff_of_false (fun h => hu (mem_powerset.2 h.2.1)) ?_
      rintro ⟨i, hi, h⟩
      exact hu (by
        have : i < 3 := by omega
        interval_cases i <;> rcases h with rfl | rfl <;> decide)
  · refine Iff.trans (iff_of_eq (congrArg (fun a => Option.isSome a = true) (hl u))) ?_
    have hS' : ∀ w, (S.label w).isSome ↔ ∃ i < 3, w = {i} ∨ w = {i, (i + 1) % 3} := fun w =>
      isSome_circleLabel _ _ w
    by_cases hu : u ∈ ({1, 3, 5} : Finset ℕ).powerset
    · refine Iff.trans ?_ (end_simplices u hu)
      by_cases h' : u.Nonempty ∧ evenPart u = ∅
      · rw [if_pos h', hS']
        exact ⟨fun h => ⟨h'.1, h'.2, h⟩, fun h => h.2.2⟩
      · rw [if_neg h']
        exact iff_of_false (fun h => nomatch h) fun h => h' ⟨h.1, h.2.1⟩
    · refine iff_of_false (fun h' => hu (mem_powerset.2 ?_)) ?_
      · split_ifs at h' with h0
        · have hsub : oddPart u ⊆ range 3 := fun w hw => by
            obtain ⟨a, ha, hw' | hw'⟩ := (hS' _).1 h'
            · rw [hw', mem_singleton] at hw
              exact mem_range.2 (hw ▸ ha)
            · rw [hw', mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_range.2 ha
              · exact mem_range.2 (Nat.mod_lt _ (by norm_num))
          exact (subset_of_parts (A := ∅) h0.2.le hsub).trans (by decide)
        · simp at h'
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact hu (mem_powerset.2 (end_signs i hi).2.1)
        · exact hu (mem_powerset.2 (end_signs i hi).1)
  · rw [hq] at hx
    split_ifs at hx
    exact (Option.some_inj.1 hx).symm
  · replace hx := (hl u).symm.trans hx
    split_ifs at hx
    exact hall _ _ hx
  · have hi' : i < 3 := by omega
    obtain ⟨h2, hsign⟩ := circle_signs i hi'
    exact (orient_joinSphere_empty r (c := 2) (by norm_num)
      ((circle_simplices _ (mem_powerset.2 (by interval_cases i <;> decide))).2
        ⟨i, hi', Or.inr rfl⟩) (by rw [h2])).trans hsign
  · obtain ⟨hsub, -, heven, a, ha, hodd, hsign⟩ := end_signs i (by omega)
    set u : Finset ℕ := {endCycle i, endCycle ((i + 1) % (3 * 1))} with hu
    have hne : u.Nonempty := insert_nonempty _ _
    have hedge := circleLabel_edge (L := D.Label) (n := 0) wall (fun _ => r) (i := a) ha
    have hlu := (hl u).trans ((if_pos ⟨hne, heven⟩).trans ((congrArg S.label hodd).trans hedge))
    have hcard : u.card = 2 := card_pair fun hh => by
      have := endCycle_injective hh
      omega
    refine (if_pos ⟨_, hlu, by rw [hcard]; rfl⟩).trans ?_
    have ho : S.orient {a, (a + 1) % 3} = if a < (a + 1) % 3 then 1 else -1 :=
      orient_circleSphere_edge _ _ ha
    have hoe : oddPart u ≠ ∅ := by rw [hodd]; exact (insert_nonempty _ _).ne_empty
    rw [if_neg hoe]
    simp only [heven, hodd, ho, image_empty, shuffleSign, product_empty,
      filter_empty, card_empty, pow_zero, mul_one]
    refine Eq.trans ?_ hsign
    simp

/-- The boundary of the tetrahedron in one region is a decorated sphere. -/
theorem isDefectSphere_tetrahedron :
    IsDefectSphere D.adjacency (i := 0) (tetrahedronComplex r) := by
  refine ⟨fun v hv => (sphereObj r).isModelled v hv, 1, ⟨?_⟩⟩
  have h : (tetrahedronComplex r).underlying =
      joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ 1
        (StratifiedComplex.empty (bulkLabels.{u} 3) 4) := by
    let b : (DefectData.closed.{u} 3).Label 3 := ⟨⟨⟩, rfl⟩
    have hl : ∀ s, (tetrahedronComplex r).underlying.label s =
        (tetrahedronComplex b).label s := fun s => by
      refine (congrArg (Option.map _) (label_tetrahedron _ s)).trans
        (Eq.trans ?_ (label_tetrahedron b s).symm)
      split_ifs <;> rfl
    change _ = tetrahedronComplex b
    refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
    by_cases hs : (tetrahedronComplex b).IsTop s
    · obtain ⟨x, hx, hc⟩ := hs
      have hb := label_tetrahedron b s
      rw [hx] at hb
      split_ifs at hb with hs'
      obtain rfl := Option.some.inj hb
      refine (if_pos ⟨_, (hl s).trans hx, hc⟩).trans ?_
      exact (orient_joinSphere_empty r (c := 1) (by norm_num) hs' hc).trans
        (orient_joinSphere_empty b (c := 1) (by norm_num) hs' hc).symm
    · rw [StratifiedComplex.orient_eq_one _ s fun x hx hc => hs ⟨x, (hl s).symm.trans hx, hc⟩,
        StratifiedComplex.orient_eq_one _ s fun x hx hc => hs ⟨x, hx, hc⟩]
  exact (congrArg (fun K => Iso (tetrahedronComplex r).underlying K) h).mp (Iso.refl _)

/-- The end of a line whose circle lies in the region is a decorated sphere. -/
theorem isDefectSphere_endSphere (wall : Fin 0 → D.Label 2 × ℤˣ)
    (hadj : D.adjacency 1 l 1 = Class.mk (circleSphere wall fun _ => r)) :
    IsDefectSphere D.adjacency (i := 0) (endSphere r l) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · have hv' : v ∈ (tetrahedronComplex r).vertices :=
      (isSome_endLabel r l {v}).symm.trans hv
    obtain ⟨a, ha, rfl⟩ : ∃ a < 4, v = 2 * a := by
      have hv'' := (mem_faces (P := tetrahedronComplex r)).1 hv'
      rw [label_tetrahedron] at hv''
      split_ifs at hv'' with hs
      · have := hs.2.1 (mem_singleton_self v)
        simp only [mem_insert, mem_singleton] at this
        exact ⟨v / 2, by omega, by omega⟩
      · simp at hv''
    have hlink : Equivalent ((endSphere r l).link (2 * a))
        (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4)) := by
      rw [link_endSphere]
      exact link_tetrahedron r ha
    by_cases hp : a = 0
    · subst hp
      exact ⟨⟨1, l⟩, 1, label_zero r l, le_rfl,
        Or.inr ⟨1, l, 1, circleSphere wall fun _ => r, rfl, hadj.symm,
          fun _ => (orient_zero r l).symm.trans (by simp), fun _ => rfl, fun _ => rfl,
          hlink.elim fun e => (equivalent_end r l wall).map e.trans⟩⟩
    · refine ⟨⟨3, r⟩, 1, ?_, by norm_num,
        Or.inl ⟨rfl, fun h' => absurd h' (by norm_num), hlink⟩⟩
      exact (if_neg (by interval_cases a <;> simp_all)).trans
        ((label_tetrahedron _ _).trans (if_pos (by interval_cases a <;> decide)))
  · have hu : (endSphere r l).underlying = (tetrahedronComplex r).underlying := by
      have hl : ∀ s, (endSphere r l).underlying.label s =
          (tetrahedronComplex r).underlying.label s := fun s => by
        have hs := isSome_endLabel r l s
        change Option.map _ (endLabel r l s) = Option.map _ _
        revert hs
        cases endLabel r l s <;> cases (tetrahedronComplex r).label s <;> simp
      refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
      by_cases ht : (endSphere r l).underlying.IsTop s
      · obtain ⟨x, hx, hc⟩ := ht
        refine (if_pos ⟨x, hx, hc⟩).trans (Eq.trans ?_ (if_pos ⟨x, (hl s).symm.trans hx, hc⟩).symm)
        refine (endSphere_eq r l ?_).2
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
        simp only [Fin.val_last] at hc
        omega
      · rw [StratifiedComplex.orient_eq_one _ s fun x hx hc => ht ⟨x, hx, hc⟩,
          StratifiedComplex.orient_eq_one _ s fun x hx hc => ht ⟨x, (hl s).trans hx, hc⟩]
    rw [hu]
    exact (isDefectSphere_tetrahedron r).2

end DefectTQFT.EndPoint
