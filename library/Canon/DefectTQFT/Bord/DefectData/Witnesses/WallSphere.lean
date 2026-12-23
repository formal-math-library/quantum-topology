import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.GermTransport
import Canon.Lemmas.DefectTQFT.TrivialRT.TetrahedronSphere

/-!
# A two-sphere cut by a wall

In dimension three the sphere around a point that lies on a wall is cut by the wall into two
regions.  It is built here as the double cone over a triangle, with the wall on the triangle and
one region around each pole.

* `DefectTQFT.DefectDataSanity.wallSphere y p q`: the sphere.
* `DefectTQFT.DefectDataSanity.isDefectSphere_wallSphere_iff`: it is a decorated sphere exactly
  when the regions `p` and `q` are the two sides of the wall `y`.
* `DefectTQFT.DefectDataSanity.wallPointData`: defect data whose points lie on walls.
-/

noncomputable section

open Finset

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex TetrahedronModel

section

variable {L : Fin 4 → Type} (y : L 2) (p q : L 3)

/-- The simplices of the double cone over the triangle `0, 1, 2` with the poles `3` and `4`. -/
def doubleCone : Finset (Finset ℕ) :=
  (range 5).powerset.filter fun s => s ≠ ∅ ∧ ¬ {0, 1, 2} ⊆ s ∧ ¬ {3, 4} ⊆ s

/-- The region `p` around the pole `3`, the region `q` around `4` and the wall `y` between. -/
def wallSphereLabel (s : Finset ℕ) : Option (Σ i, L i) :=
  if s ∈ doubleCone then some (if 3 ∈ s then ⟨3, p⟩ else if 4 ∈ s then ⟨3, q⟩ else ⟨2, y⟩)
  else none

/-- The signs of the double cone. -/
def wallSphereSign (s : Finset ℕ) : ℤˣ :=
  (if {0, 2} ⊆ s then -1 else 1) * if 4 ∈ s then -1 else 1

/-- The two-sphere that the wall `y` cuts into the regions `p`, around the pole `3`, and `q`, around
the pole `4`.  The wall runs `0 → 1 → 2 → 0` and is the oriented boundary of the region `p`. -/
def wallSphere : StratifiedComplex L 1 where
  label := wallSphereLabel y p q
  label_empty := if_neg (by decide)
  finite_faces := doubleCone.finite_toSet.subset fun s hs => by
    by_contra h
    simp only [Set.mem_ofPred_eq, wallSphereLabel] at hs
    rw [if_neg (mt mem_coe.2 h)] at hs
    simp at hs
  isSome_of_subset s t hs hts ht := by
    have key : ∀ s ∈ doubleCone, ∀ t ∈ s.powerset, t.Nonempty → t ∈ doubleCone := by decide
    by_cases h : s ∈ doubleCone
    · simp [wallSphereLabel, key s h t (mem_powerset.2 hts) ht]
    · simp [wallSphereLabel, h] at hs
  card_le s x hx := by
    have key : ∀ s ∈ doubleCone, s.card + 1 ≤ if 3 ∈ s ∨ 4 ∈ s then 4 else 3 := by decide
    by_cases h : s ∈ doubleCone
    · have := key s h
      simp only [wallSphereLabel, if_pos h, Option.some_inj] at hx
      subst hx
      split_ifs at this ⊢ <;> simp_all
    · simp [wallSphereLabel, h] at hx
  orient := topOrient (wallSphereLabel y p q) 1 wallSphereSign
  orient_eq_one := topOrient_eq_one _ _ _

end

/-! ### One wall and two regions -/

/-- One wall and two regions. -/
def WallLabel : Fin 4 → Type
  | 0 => Empty
  | 1 => Empty
  | 2 => Unit
  | 3 => Bool

instance (i : Fin 4) : DecidableEq (WallLabel i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Empty)
  | 2 => inferInstanceAs (DecidableEq Unit)
  | 3 => inferInstanceAs (DecidableEq Bool)

local instance (i : Fin 4) : DecidableEq (bulkLabels.{0} 3 i) :=
  fun _ _ => isTrue (Subtype.ext (Subsingleton.elim _ _))

/-- The sphere with these labels. -/
abbrev plainWallSphere : StratifiedComplex WallLabel 1 :=
  wallSphere (L := WallLabel) () false true

/-- The sides of the wall with these labels. -/
abbrev plainSides : StratifiedComplex WallLabel 3 :=
  twoPointSphere (L := WallLabel) false true

theorem isTabulated_plainSides : plainSides.IsTabulated {0, 1} sideSign := by
  refine ⟨fun v hv => ?_, fun u _ => rfl⟩
  have h : (plainSides.label {v}).isSome := hv
  simp only [plainSides, twoPointSphere, Finset.singleton_inj] at h
  split_ifs at h
  all_goals first
    | simp at h; done
    | simp_all

theorem isTabulated_plainWallSphere : plainWallSphere.IsTabulated (range 5) wallSphereSign := by
  refine ⟨fun v hv => ?_, fun u hu => if_pos hu⟩
  have key : ∀ s ∈ doubleCone, s ⊆ range 5 := by decide
  have h : (wallSphereLabel (L := WallLabel) () false true {v}).isSome := hv
  by_cases hs : {v} ∈ doubleCone
  · exact key _ hs (mem_singleton_self v)
  · simp [wallSphereLabel, hs] at h

theorem isTabulated_link_plainWallSphere (v : ℕ) :
    (plainWallSphere.link v).IsTabulated (range 5)
      fun u => wallSphereSign (insert v u) * shuffleSign u {v} := by
  refine ⟨fun w hw => ?_, fun u hu => (if_pos hu).trans ?_⟩
  · have h : ((plainWallSphere.link v).label {w}).isSome := hw
    simp only [link] at h
    split_ifs at h
    · simp at h
    · exact isTabulated_plainWallSphere.1 (mem_vertices_of_mem (mem_faces.2 h) (by simp))
  · obtain ⟨x, hx, hc⟩ := hu
    simp only [link] at hx
    split_ifs at hx with h
    rw [isTabulated_plainWallSphere.2 _ ⟨x, hx, by
      rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩]

/-- Around a point of the wall the sphere is the join of two points of the wall with its sides. -/
theorem equivalent_link_wall {v : ℕ} (hv : v ∈ range 3) : Equivalent (plainWallSphere.link v)
    (joinSphere 2 ⟨2, ()⟩ 1 plainSides) := by
  refine equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨2, ()⟩ : Σ i, WallLabel i)) 1
      isTabulated_plainSides).equivalent (isTabulated_link_plainWallSphere v)
      (fun w => ([[1, 3, 2, 4], [2, 3, 0, 4], [0, 3, 1, 4]].getD v []).getD w 0) ?_ ?_ ?_ ?_)
  all_goals fin_cases hv <;> decide +kernel

/-- Around a pole the sphere is in one region. -/
theorem equivalent_link_pole {v : ℕ} (hv : v ∈ ({3, 4} : Finset ℕ)) :
    Equivalent (plainWallSphere.link v)
      (joinSphere 2 ⟨3, (v == 4)⟩ 1 (StratifiedComplex.empty WallLabel 4)) := by
  refine equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨3, (v == 4)⟩ : Σ i, WallLabel i)) 1
      (isTabulated_empty 4)).equivalent (isTabulated_link_plainWallSphere v)
      (fun w => if v = 3 then w / 2 else [0, 0, 2, 0, 1].getD w 0) ?_ ?_ ?_ ?_)
  all_goals fin_cases hv <;> decide +kernel

/-- The double cone is the boundary of a tetrahedron with one edge starred. -/
theorem equivalent_underlying_plainWallSphere : Equivalent plainWallSphere.underlying
    (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ 1 (StratifiedComplex.empty (bulkLabels.{0} 3) 4)) := by
  have htab : plainWallSphere.underlying.IsTabulated (range 5) wallSphereSign := by
    refine ⟨fun v hv => isTabulated_plainWallSphere.1 ?_, fun u hu => (if_pos hu).trans ?_⟩
    · have h : (plainWallSphere.underlying.label {v}).isSome := hv
      simpa [underlying, vertices, mem_faces] using h
    · obtain ⟨x, hx, hc⟩ := hu
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      refine isTabulated_plainWallSphere.2 u ⟨y, hy, ?_⟩
      have := plainWallSphere.card_le hy
      have := y.1.is_le
      simp only [Fin.val_last] at hc
      omega
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList
    (isTabulated_joinSphere (c := 1) (x := (⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{0} 3 i))
      1 (isTabulated_empty 4)) [(0, 2, 8)] (by decide +kernel)
  refine equivalence_equivalent.symm (equivalence_equivalent.trans hQ
    (htabQ.equivalent htab (fun w => [4, 0, 3, 0, 1, 0, 2, 0, 0].getD w 0) ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals decide +kernel

variable {L : Fin 4 → Type} (y : L 2) (p q : L 3)

/-- The labels `y`, `p`, `q` for the plain ones. -/
def realiseWall : ∀ i, WallLabel i → L i
  | 0, x => x.elim
  | 1, x => x.elim
  | 2, _ => y
  | 3, false => p
  | 3, true => q

theorem mapLabel_plainSides : plainSides.mapLabel (realiseWall y p q) = twoPointSphere p q := by
  refine StratifiedComplex.ext (funext fun s => ?_) rfl
  simp only [StratifiedComplex.mapLabel, plainSides, twoPointSphere]
  split_ifs <;> rfl

theorem mapLabel_plainWallSphere :
    plainWallSphere.mapLabel (realiseWall y p q) = wallSphere y p q := by
  have hl : ∀ s, (plainWallSphere.mapLabel (realiseWall y p q)).label s =
      (wallSphere y p q).label s := fun s => by
    simp only [StratifiedComplex.mapLabel, plainWallSphere, wallSphere, wallSphereLabel]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (if_pos ⟨z, hz, hc⟩).trans (if_pos ⟨_, (hl s).symm.trans hx, hc⟩).symm

variable {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)} {y p q}

/-- Between the sides of the wall the sphere is modelled everywhere. -/
theorem isModelledAt_wallSphere (hadj : adj 2 y 1 = Class.mk (twoPointSphere p q)) {v : ℕ}
    (hv : v ∈ (wallSphere y p q).vertices) : IsModelledAt adj (wallSphere y p q) v := by
  have hv5 : v < 5 := mem_range.1 (isTabulated_plainWallSphere.1 (by
    rw [← mapLabel_plainWallSphere] at hv
    simpa [vertices, faces_mapLabel] using hv))
  have hlink : ∀ {R}, Equivalent (plainWallSphere.link v) R →
      Equivalent ((wallSphere y p q).link v) (R.mapLabel (realiseWall y p q)) := fun h => by
    rw [← mapLabel_plainWallSphere, link_mapLabel]
    exact h.mapLabel _
  by_cases h3 : v < 3
  · have he := hlink (equivalent_link_wall (mem_range.2 h3))
    rw [joinSphere_mapLabel, mapLabel_plainSides] at he
    refine ⟨⟨2, y⟩, 1, by interval_cases v <;> rfl, by simp, Or.inr ⟨2, y, 1, twoPointSphere p q,
      rfl, hadj.symm, fun h => absurd h (by decide), fun _ => rfl, fun _ => rfl, he⟩⟩
  · have he := hlink (equivalent_link_pole (v := v) (by simp; omega))
    rw [joinSphere_mapLabel] at he
    refine ⟨⟨3, realiseWall y p q 3 (v == 4)⟩, 1, by interval_cases v <;> first | omega | rfl,
      by simp, Or.inl ⟨rfl, fun h => absurd h (by simp), he⟩⟩

/-- With the sides of the wall as its regions the sphere is a decorated one. -/
theorem isDefectSphere_wallSphere (hadj : adj 2 y 1 = Class.mk (twoPointSphere p q)) :
    IsDefectSphere adj (i := 0) (wallSphere y p q) := by
  refine ⟨fun v hv => isModelledAt_wallSphere hadj hv, 1, ?_⟩
  rw [← mapLabel_plainWallSphere, underlying_mapLabel]
  exact equivalent_underlying_plainWallSphere

/-- Around a point of a join over a wall the link is the sphere of the wall, with minus the sign of
that point. -/
theorem label_link_joinSphere (o : ℤˣ) (S : StratifiedComplex L 3) {w v : ℕ} {z : Σ i, L i}
    (hw : w = 0 ∨ w = 2) (h : ((joinSphere 2 ⟨2, y⟩ o S).link w).label {v} = some z) :
    S.label {v / 2} = some z ∧ ((joinSphere 2 ⟨2, y⟩ o S).link w).orient {v} =
      -((joinSphere 2 ⟨2, y⟩ o S).orient {w} * S.orient {v / 2}) := by
  obtain ⟨-, hz, htop⟩ := eq_singleton_of_label h
  have he' : evenPart {w} = {w / 2} := by
    rcases hw with rfl | rfl <;> simp [evenPart, filter_singleton]
  have ho' : oddPart {w} = ∅ := by
    rcases hw with rfl | rfl <;> simp [oddPart, filter_singleton]
  have hwt : (joinSphere 2 ⟨2, y⟩ o S).IsTop {w} := by
    refine ⟨⟨2, y⟩, ?_, by simp⟩
    rcases hw with rfl | rfl <;>
      simp [joinSphere, joinLabel, evenPart, oddPart, filter_singleton, ssubset_iff_subset_ne] <;>
      decide
  have hj : joinLabel 2 ⟨2, y⟩ S {w, v} = some z := by
    simp only [link] at h
    split_ifs at h
    exact h
  rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
  · have ho : oddPart {w, 2 * k} = ∅ := by
      rcases hw with rfl | rfl <;> simp [oddPart, filter_insert, filter_singleton]
    simp only [joinLabel, ho, if_true] at hj
    split_ifs at hj
    obtain rfl := Option.some_inj.1 hj
    exact absurd hz (by simp)
  · have hk : (2 * k + 1) / 2 = k := by omega
    have he : evenPart {w, 2 * k + 1} = {w / 2} := by
      rcases hw with rfl | rfl <;> simp [evenPart, filter_insert, filter_singleton]
    have ho : oddPart {w, 2 * k + 1} = {k} := by
      rcases hw with rfl | rfl <;> simp [oddPart, filter_insert, filter_singleton, hk]
    have hpair : (joinSphere 2 ⟨2, y⟩ o S).IsTop {w, 2 * k + 1} :=
      ⟨z, hj, by rw [card_pair (by omega), hz]; rfl⟩
    simp only [joinLabel, ho, if_false, singleton_ne_empty] at hj
    split_ifs at hj with h1
    refine ⟨hk.symm ▸ hj, ?_⟩
    rw [orient_link htop, show (joinSphere 2 ⟨2, y⟩ o S).orient {w} = _ from if_pos hwt,
      show (joinSphere 2 ⟨2, y⟩ o S).orient (insert w {2 * k + 1}) = _ from if_pos hpair,
      he, ho, he', ho', hk]
    simp [mul_assoc, show 2 * (w / 2) = w by omega, shuffleSign]

theorem orient_wallSphere {s : Finset ℕ} (h : (wallSphere y p q).IsTop s) :
    (wallSphere y p q).orient s = wallSphereSign s :=
  if_pos h

/-- Around an edge of the wall the sphere is in the region `p`, positive, and `q`, negative. -/
theorem link_link_wallSphere {v : ℕ} (hv : v = 3 ∨ v = 4) :
    (((wallSphere y p q).link 0).link 2).label {v} = some ⟨3, if v = 3 then p else q⟩ ∧
      (((wallSphere y p q).link 0).link 2).orient {v} = if v = 3 then 1 else -1 := by
  have hl : (((wallSphere y p q).link 0).link 2).label {v} =
      some ⟨3, if v = 3 then p else q⟩ := by
    rcases hv with rfl | rfl <;> rfl
  have h1 : ((wallSphere y p q).link 0).IsTop {2, v} :=
    ⟨⟨3, if v = 3 then p else q⟩, by rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
  have h2 : (wallSphere y p q).IsTop {0, 2, v} :=
    ⟨⟨3, if v = 3 then p else q⟩, by rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
  refine ⟨hl, ?_⟩
  rw [orient_link (eq_singleton_of_label hl).2.2, orient_link h1, orient_wallSphere h2]
  rcases hv with rfl | rfl <;> decide

/-- The sphere is modelled on the wall at `0` only if its regions are the sides. -/
theorem sides_of_isModelledAt {a b : L 3} (hadj : adj 2 y 1 = Class.mk (twoPointSphere a b))
    (h : IsModelledAt adj (wallSphere y p q) 0) : p = a ∧ q = b := by
  have h0 : (wallSphere y p q).label {0} = some ⟨2, y⟩ := rfl
  obtain ⟨z, o, hz, -, ⟨hlast, -, -⟩ | ⟨i, y', δ, S, rfl, hS, -, hδ, -, ⟨Φ⟩⟩⟩ := h
  · obtain rfl := Option.some_inj.1 (h0.symm.trans hz)
    exact absurd (congrArg Fin.val hlast) (by simp)
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Option.some_inj.1 (h0.symm.trans hz))
  obtain rfl : i = 2 := Fin.castSucc_injective _ h1.symm
  obtain rfl := eq_of_heq h2
  obtain rfl := hδ (by decide)
  have hl2 : ((wallSphere y p q).link 0).label {2} = some ⟨2, y⟩ := rfl
  have ho2 : ((wallSphere y p q).link 0).orient {2} = 1 := by
    rw [orient_link ⟨_, hl2, rfl⟩, orient_wallSphere ⟨⟨2, y⟩, rfl, rfl⟩]
    decide
  obtain ⟨x, hx⟩ := exists_support_eq (P := (wallSphere y p q).link 0) (s := {2})
    (mem_faces.2 (by rw [hl2]; rfl))
  obtain ⟨c, w, hxc, hw, -, hlw, ho⟩ := Φ.exists_top_vertex x
    ((congrArg ((wallSphere y p q).link 0).label hx).trans hl2) rfl
  have hx2 := eq_single_of_support_subset_singleton x hx.le
  obtain rfl : c = 2 := by
    by_contra hne
    simpa [hne] using congrFun (hxc.symm.trans hx2) c
  have hw02 : w = 0 ∨ w = 2 := by
    have hlw' : joinLabel 2 ⟨2, y⟩ S {w} = some ⟨2, y⟩ := hlw
    simp only [joinLabel] at hlw'
    split_ifs at hlw' with h3 h4
    · simp only [not_or, not_not] at h3
      rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
      · have hk : k < 2 :=
          mem_range.1 (h3.2.1.subset (show k ∈ evenPart {2 * k} by simp [evenPart]))
        omega
      · simp [oddPart, filter_singleton] at h4
    · exact absurd (eq_singleton_of_label hlw').2.1 (by simp)
  obtain ⟨E, -⟩ := Φ.exists_link_iso_germ hx2 hw
  obtain ⟨F⟩ := class_mk_eq_mk_iff.1 (hS.trans hadj)
  have key : ∀ v, v = 3 ∨ v = 4 → (if v = 3 then p else q) = if v = 3 then a else b := by
    intro v hv
    obtain ⟨hl, hs⟩ := link_link_wallSphere (y := y) (p := p) (q := q) hv
    obtain ⟨v', -, hl', hs', -⟩ := E.exists_vertex (Option.isSome_iff_exists.2 ⟨_, hl⟩)
    obtain ⟨hS1, hS2⟩ := label_link_joinSphere o S hw02 (hl'.trans hl)
    obtain ⟨k, hk, hkl, hko, -⟩ := F.exists_vertex (Option.isSome_iff_exists.2 ⟨_, hS1⟩)
    replace hs' := hS2.symm.trans (hs'.trans hs)
    rw [show (joinSphere 2 ⟨2, y⟩ o S).orient {w} = 1 from ho.symm.trans ho2, one_mul,
      ← hko] at hs'
    replace hkl := hkl.trans hS1
    simp only [twoPointSphere, singleton_inj] at hkl hs'
    have : k = 0 ∨ k = 1 := by
      split_ifs at hkl <;> simp_all
    rcases hv with rfl | rfl <;> rcases this with rfl | rfl <;> simp at hkl hs' ⊢ <;>
      exact hkl.symm
  exact ⟨key 3 (by decide), key 4 (by decide)⟩

theorem mk_twoPointSphere (a b : L 3) :
    Class.mk (twoPointSphere a b) = Class.mk (Witness.sidePair (m := 2) a b) := by
  refine Quot.sound (Witness.equivalent_sidePair (m := 2) (p := 0) (q := 1) (fun v hv => ?_)
    rfl rfl rfl rfl)
  have h : ((twoPointSphere a b).label {v}).isSome := hv
  simp only [twoPointSphere, singleton_inj] at h
  split_ifs at h with h0 h1
  exacts [Or.inl h0, Or.inr h1, absurd h (by simp)]

/-- The sphere is a decorated one exactly when its regions are the sides of the wall. -/
theorem isDefectSphere_wallSphere_iff (D : DefectData.{0} 3) {y : D.Label 2} {p q : D.Label 3} :
    IsDefectSphere D.adjacency (i := 0) (wallSphere y p q) ↔
      D.adjacency 2 y 1 = Class.mk (Witness.sidePair (m := 2) p q) := by
  obtain ⟨a, b, h, -⟩ := Witness.exists_sidePair (m := 2) D y
  refine ⟨fun hS => ?_, fun h => isDefectSphere_wallSphere (h.trans (mk_twoPointSphere p q).symm)⟩
  obtain ⟨rfl, rfl⟩ := sides_of_isModelledAt (h.trans (mk_twoPointSphere a b).symm) (hS.1 0 rfl)
  exact h

/-- Defect data of dimension three without lines: the sides of each wall, and for each point the
wall on which it lies. -/
def wallPointData (L : Fin 4 → Type) [IsEmpty (L 1)] (f₂ : L 2 → L 3 × L 3) (f₀ : L 0 → L 2) :
    DefectData.{0} 3 where
  Label := L
  adjacency
    | ⟨0, _⟩ => fun x ε =>
      if ε = 1 then Class.mk (wallSphere (f₀ x) (f₂ (f₀ x)).1 (f₂ (f₀ x)).2)
        else Class.mk (wallSphere (f₀ x) (f₂ (f₀ x)).1 (f₂ (f₀ x)).2).reverse
    | ⟨1, _⟩ => fun x _ => isEmptyElim (α := L 1) x
    | ⟨2, _⟩ => fun y ε => if ε = 1 then Class.mk (twoPointSphere (f₂ y).1 (f₂ y).2)
        else Class.mk (twoPointSphere (f₂ y).1 (f₂ y).2).reverse
  adjacency_neg i x := by
    match i with
    | ⟨0, _⟩ | ⟨2, _⟩ =>
      dsimp only
      rw [if_neg (by decide), if_pos rfl]
      rfl
    | ⟨1, _⟩ => exact isEmptyElim (α := L 1) x
  exists_isDefectSphere i x ε := by
    match i with
    | ⟨0, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (if_pos rfl).symm, isDefectSphere_wallSphere (if_pos rfl)⟩
      · exact ⟨_, (if_neg (by decide)).symm, (isDefectSphere_wallSphere (if_pos rfl)).reverse⟩
    | ⟨1, _⟩ => exact isEmptyElim (α := L 1) x
    | ⟨2, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (if_pos rfl).symm, isDefectSphere_twoPointSphere _ _ _⟩
      · exact ⟨_, (if_neg (by decide)).symm, (isDefectSphere_twoPointSphere _ _ _).reverse⟩

end DefectTQFT.DefectDataSanity
