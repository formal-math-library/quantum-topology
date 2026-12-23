import Canon.DefectTQFT.Bord.DefectData
import Canon.DefectTQFT.Bord.DefectData.Witnesses.AllSpheres
import Canon.DefectTQFT.Bord.DefectData.Witnesses.Junction
import Canon.DefectTQFT.Bord.DefectData.Witnesses.Recursion
import Canon.DefectTQFT.Bord.DefectData.Witnesses.Representative
import Canon.DefectTQFT.Bord.DefectData.Witnesses.WallSphere
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line
import Canon.Lemmas.DefectTQFT.Bord.Examples.LineCircle
import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.DefectTQFT.Gray.ThreeWalls

/-!
# Tests for defect data

* An example: on the line, two phases and one wall, whose transverse sphere is the pair of the two
  phases. The two signs of the wall have reverse, different spheres, and a wall is modelled on the
  data in one direction for each sign.
* Non-examples: a single point and two points of the same sign are no spheres; a free end of a
  phase is not modelled on these data.
* Dimension one: data are exactly two sets of labels, which may be asked to be non-empty, and a
  map to pairs of sides, the negative sign exchanging the sides; dimension two: such data of
  lines, with a point in a circle; a circle through a line twice is a sphere of them exactly when
  the regions between are the sides of the line, in the order that the signs prescribe.  All circles
  around points are given by a phase or a cyclic word of lines that fit together.
* Plain manifolds: one label in top dimension, none below.
* Dimension three: three walls meet along a line, whose sphere is a circle through three points
  in the walls, signed by their orientations; a point can lie on a wall, whose sphere the wall cuts
  into two regions, and such a sphere belongs to the data exactly when these regions are the sides
  of the wall.  In dimension one, data on given labels are nothing more than a map to pairs of
  labels.
* The source's recursion: data of dimension `n + 1` are data of dimension `n` with labels of points
  and, around each point, a decorated sphere in the category of bordisms over the data of dimension
  `n`, each such choice occurring exactly once.  The sphere around a stratum of index `i` uses
  labels of index above `i` alone.
* The unit of the source's product: data of every dimension whose labels are all decorated spheres,
  each being the sphere around itself.
* The source's data are the data with a label of top dimension: in dimension zero these are the
  non-empty sets, and in every dimension the data without one have no labels at all.
* The classes of spheres are as fine as bordisms need, in every dimension: finer classes, as for
  smooth strata, have the same decorated complexes, and different classes have different ones.
-/

noncomputable section

open Finset

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex Witness

theorem exists_data_signs_differ :
    ∃ (D : DefectData.{0} 1) (x : D.Label (Fin.castSucc 0)),
      D.adjacency 0 x 1 ≠ D.adjacency 0 x (-1) := by
  refine ⟨wallData, wallPoint, fun h => ?_⟩
  have h' : Equivalent (wallPair 1) (wallPair (-1)) := class_mk_eq_mk_iff.1 h
  obtain ⟨w, hw, hwo⟩ := exists_of_equivalent h' (label_wallPair 1).2
  rw [orient_eq_of_label_wallPair hw, (orient_wallPair 1).2] at hwo
  simp at hwo

theorem wallData_sphere : ∀ ε : ℤˣ,
    wallData.adjacency 0 wallPoint ε = Class.mk (wallPair ε) ∧
      IsDefectSphere wallData.adjacency (i := 0) (wallPair ε) ∧
      ((wallPair ε).label {0} = some ⟨1, false⟩ ∧ (wallPair ε).orient {0} = -ε) ∧
      (wallPair ε).label {1} = some ⟨1, true⟩ ∧ (wallPair ε).orient {1} = ε :=
  fun ε => ⟨rfl, ⟨fun _ hv => isModelledAt_of_shift_eq (n := 1) _ hv, ε,
    equivalent_underlying_wallPair ε⟩, ⟨(label_wallPair ε).1, (orient_wallPair ε).1⟩,
      (label_wallPair ε).2, (orient_wallPair ε).2⟩

theorem modelled_crossing : ∀ (p q : Bool) (ε : ℤˣ),
    IsModelledAt wallData.adjacency (crossing p q ε) 2 ↔
      (ε = 1 ∧ p = false ∧ q = true) ∨ (ε = -1 ∧ p = true ∧ q = false) :=
  isModelledAt_crossing_iff

/-- The intervals of these tests: the phase `p` before the point `2` and the phase `q` after it,
both running upwards, and the wall with its sign at that point. -/
theorem crossing_strata : ∀ (p q : Bool) (ε : ℤˣ) (K : StratifiedComplex wallData.Label 0),
    K = crossing p q ε → (K.label {1, 2} = some ⟨1, p⟩ ∧ K.orient {1, 2} = 1) ∧
      (K.label {2} = some ⟨0, ()⟩ ∧ K.orient {2} = ε) ∧
        K.label {2, 3} = some ⟨1, q⟩ ∧ K.orient {2, 3} = 1 := by
  rintro p q ε K rfl
  exact ⟨⟨rfl, (orient_segment ⟨phase p, rfl, rfl⟩).trans (if_neg (by decide))⟩,
    ⟨rfl, (orient_segment ⟨wall, rfl, rfl⟩).trans (if_pos rfl)⟩,
    rfl, (orient_segment ⟨phase q, rfl, rfl⟩).trans (if_neg (by decide))⟩

theorem modelled_inside_phase :
    ∀ (b : Bool) (ε : ℤˣ), IsModelledAt wallData.adjacency (segment b b (phase b) ε) 2 := by
  intro b ε
  obtain ⟨h1, h3, o1, o3, hK⟩ := link_segment_middle b b (phase b) ε
  refine ⟨phase b, 1, rfl, Nat.zero_le _, Or.inl ⟨rfl, fun h => absurd h (by simp), ?_⟩⟩
  obtain ⟨j0, j2, e0, e2⟩ := joinSphere_pair (L := wallLabel) (wallPhase b) 1
    (StratifiedComplex.empty wallLabel _)
  refine equivalent_of_renaming (fun v => 3 - v) (fun v hv w hw h => ?_) (fun v hv => ?_)
    (fun v hv => ?_) fun w hw => ?_
  · have := hK v hv; have := hK w hw
    simp only at h
    omega
  · rcases hK v hv with rfl | rfl
    · exact j2.trans h1.symm
    · exact j0.trans h3.symm
  · rcases hK v hv with rfl | rfl
    · exact e2.trans o1.symm
    · exact e0.trans o3.symm
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show ((joinSphere 1 (phase b) 1
      (StratifiedComplex.empty wallLabel _)).label {w}).isSome from hw)
    have hmem : ∀ v, (((segment b b (phase b) ε).link 2).label {v}).isSome →
        v ∈ ((segment b b (phase b) ε).link 2).vertices := fun v h => h
    rcases eq_zero_or_two_of_label_joinSphere (n := 1) hx with rfl | rfl
    · exact ⟨3, hmem 3 (by rw [h3]; rfl), rfl⟩
    · exact ⟨1, hmem 1 (by rw [h1]; rfl), rfl⟩

theorem free_end_not_modelled : ∀ (p q : Bool) (ε : ℤˣ),
    ¬ IsModelledAt wallData.adjacency (crossing p q ε) 1 := by
  rintro p q ε ⟨x, o, hx, -, ⟨-, -, he⟩ | ⟨i, y, δ, S, hxy, -⟩⟩
  · obtain rfl : x = phase p := Option.some_inj.1 (hx.symm.trans rfl)
    obtain ⟨h0, h2, e0, e2⟩ := joinSphere_pair (wallPhase p) o (StratifiedComplex.empty wallLabel _)
    have hK : ∀ w z, ((crossing p q ε).link 1).label {w} = some z → w = 2 := by
      intro w z hw
      change (if 1 ∈ ({w} : Finset ℕ) ∨ ({w} : Finset ℕ) = ∅ then none
        else segmentLabel p q wall (insert 1 {w})) = some z at hw
      split_ifs at hw with h
      unfold segmentLabel at hw
      by_cases hm : (insert 1 {w} : Finset ℕ) ∈ segmentFaces
      · have hw' : w ≠ 1 := fun e => h (Or.inl (by simp [e]))
        simp only [segmentFaces, mem_insert, mem_singleton] at hm
        rcases hm with hm | hm | hm | hm | hm <;>
          have h1 := (Finset.ext_iff.1 hm w).1 (by simp) <;>
          have h3 := (Finset.ext_iff.1 hm 1).1 (by simp) <;>
          simp at h1 h3 <;> omega
      · rw [if_neg hm] at hw
        simp at hw
    obtain ⟨a, ha, hao⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h0
    obtain ⟨b, hb, hbo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h2
    rw [hK a _ ha] at hao
    rw [hK b _ hb] at hbo
    have := e0.symm.trans (hao.symm.trans (hbo.trans e2))
    rcases Int.units_eq_one_or o with rfl | rfl <;> simp at this
  · obtain rfl : x = phase p := Option.some_inj.1 (hx.symm.trans rfl)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact absurd (congrArg (fun z => (z.1 : ℕ)) hxy) (by simp)

theorem point_not_sphere : ∀ (S : StratifiedComplex wallData.Label 1) (v : ℕ),
    (∀ w ∈ S.vertices, w = v) → ¬ IsDefectSphere wallData.adjacency (i := 0) S := by
  rintro S v hS ⟨-, o, he⟩
  obtain ⟨h0, h2, e0, e2⟩ := joinSphere_pair (L := bulkLabels.{0} 1) ⟨⟨⟩, rfl⟩ o
    (StratifiedComplex.empty (bulkLabels.{0} 1) 2)
  have hw : ∀ w z, S.underlying.label {w} = some z → w = v := fun w z h => hS w (by
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h
    change (S.label {w}).isSome
    rw [hy]; rfl)
  obtain ⟨a, ha, hao⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h0
  obtain ⟨b, hb, hbo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h2
  rw [hw a _ ha] at hao
  rw [hw b _ hb] at hbo
  have hbo := e0.symm.trans (hao.symm.trans (hbo.trans e2))
  rcases Int.units_eq_one_or o with rfl | rfl <;> simp at hbo

theorem same_signs_not_sphere :
    ∀ ε : ℤˣ, ¬ IsDefectSphere wallData.adjacency (i := 0)
      (dots (n := 1) wallLabel {0, 1} (fun v => wallPhase (v == 1)) fun _ => ε) := by
  rintro ε ⟨-, o, he⟩
  obtain ⟨h0, h2, e0, e2⟩ := joinSphere_pair (L := bulkLabels.{0} 1) ⟨⟨⟩, rfl⟩ o
    (StratifiedComplex.empty (bulkLabels.{0} 1) 2)
  set K := dots (n := 1) wallLabel {0, 1} (fun v => wallPhase (v == 1)) fun _ => ε
  have hK : ∀ w z, K.underlying.label {w} = some z → K.underlying.orient {w} = ε := by
    intro w z h
    rw [show K.underlying.orient {w} = K.orient {w} from if_pos (index_eq_last h).2]
    refine orient_dots (L := wallLabel) ?_
    refine (mem_vertices_dots (L := wallLabel) (lab := fun v => wallPhase (v == 1))
      (o := fun _ => ε)).1 ?_
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h
    change (K.label {w}).isSome
    rw [hy]; rfl
  obtain ⟨a, ha, hao⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h0
  obtain ⟨b, hb, hbo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h2
  rw [hK a _ ha] at hao
  rw [hK b _ hb] at hbo
  have hbo := e0.symm.trans (hao.symm.trans (hbo.trans e2))
  rcases Int.units_eq_one_or o with rfl | rfl <;> simp at hbo

theorem line_sides (D : DefectData.{0} 1) :
    ∀ x : D.Label (Fin.castSucc 0), ∃! p : D.Label 1 × D.Label 1,
      D.adjacency 0 x 1 = Class.mk (sidePair (m := 0) p.1 p.2) ∧
        D.adjacency 0 x (-1) = Class.mk (sidePair (m := 0) p.2 p.1) := by
  intro x
  obtain ⟨a, b, h, h'⟩ := exists_sidePair (m := 0) D x
  exact ⟨(a, b), ⟨h, h'⟩, fun p hp => Prod.ext (sidePair_inj.1 (hp.1.symm.trans h)).1
    (sidePair_inj.1 (hp.1.symm.trans h)).2⟩

/-- The pair of points of these tests, in dimension `m + 1`: the first side negative, the second
positive. -/
theorem side_points (m : ℕ) (D : DefectData.{0} (m + 1)) (a b : D.Label (Fin.last (m + 1))) :
    (∀ v, v ∈ (sidePair a b).vertices ↔ v = 0 ∨ v = 1) ∧
      ((sidePair a b).label {0} = some ⟨_, a⟩ ∧ (sidePair a b).orient {0} = -1) ∧
      (sidePair a b).label {1} = some ⟨_, b⟩ ∧ (sidePair a b).orient {1} = 1 :=
  ⟨fun _ => mem_vertices_sidePair, ⟨(label_sidePair a b).1, (orient_sidePair a b).1⟩,
    (label_sidePair a b).2, (orient_sidePair a b).2⟩

theorem source_line_data (L : Fin 2 → Type) (hL : ∀ i, Nonempty (L i)) (f : L 0 → L 1 × L 1) :
    (∀ i, Nonempty ((lineData L f).Label i)) ∧ ∀ x : L 0,
      (lineData L f).adjacency 0 x 1 = Class.mk (sidePair (m := 0) (f x).1 (f x).2) ∧
        (lineData L f).adjacency 0 x (-1) = Class.mk (sidePair (m := 0) (f x).2 (f x).1) :=
  ⟨hL, fun _ => ⟨rfl, rfl⟩⟩

theorem plane_data (L : Fin 3 → Type) (hL : ∀ i, Nonempty (L i)) (f₁ : L 1 → L 2 × L 2)
    (f₀ : L 0 → L 2) :
    ∃ D : DefectData.{0} 2, (∀ i, Nonempty (D.Label i)) ∧ D.Label = L ∧
      ∀ x : D.Label (Fin.castSucc 0), ∃ r : D.Label 2,
        D.adjacency 0 x 1 = Class.mk (regionCircle r) ∧
          D.adjacency 0 x (-1) = Class.mk (regionCircle r).reverse :=
  ⟨planeData L f₁ f₀, hL, rfl, fun x => ⟨f₀ x, rfl, rfl⟩⟩

theorem circle_sphere : ∀ (D : DefectData.{0} 2) (r : D.Label 2),
    IsDefectSphere D.adjacency (i := 0) (regionCircle r) ∧ ∀ s, (regionCircle r).label s =
      if s ∈ ({{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}} : Finset (Finset ℕ)) then some ⟨2, r⟩
        else none := by
  intro D r
  refine ⟨isDefectSphere_regionCircle D.adjacency r, fun s => ?_⟩
  by_cases h : s ∈ circleFaces
  · exact (congrArg (Option.map _) (if_pos h)).trans (if_pos h).symm
  · exact (congrArg (Option.map _) (if_neg h)).trans (if_neg h).symm

theorem plane_lines (L : Fin 3 → Type) (f₁ : L 1 → L 2 × L 2) (f₀ : L 0 → L 2) (x : L 1) :
    (planeData L f₁ f₀).adjacency 1 x (-1) =
      Class.mk (sidePair (m := 1) (f₁ x).2 (f₁ x).1) :=
  rfl

theorem plane_line_circle (L : Fin 3 → Type) (f₁ : L 1 → L 2 × L 2) (f₀ : L 0 → L 2) (x : L 1)
    (p q : L 2) :
    (IsDefectSphere (planeData L f₁ f₀).adjacency (i := 0) (lineCircle x p q) ↔ f₁ x = (p, q)) ∧
      ((lineCircle x p q).label {0} = some ⟨1, x⟩ ∧ (lineCircle x p q).orient {0} = 1) ∧
      ((lineCircle x p q).label {1} = some ⟨1, x⟩ ∧ (lineCircle x p q).orient {1} = -1) ∧
      (lineCircle x p q).label {0, 1} = some ⟨2, q⟩ ∧
      (lineCircle x p q).label {1, 2} = some ⟨2, p⟩ := by
  obtain ⟨l0, l1, -, l01, l12, -⟩ := label_lineCircle x p q
  obtain ⟨o0, o1⟩ := orient_lineCircle x p q
  refine ⟨?_, ⟨l0, o0⟩, ⟨l1, o1⟩, l01, l12⟩
  have h : (planeData L f₁ f₀).adjacency 1 x 1 =
      Class.mk (sidePair (m := 1) (f₁ x).1 (f₁ x).2) := by
    dsimp only [planeData]
    exact if_pos rfl
  exact (isDefectSphere_lineCircle_iff x p q (planeData L f₁ f₀).adjacency h).trans
    ((and_congr eq_comm eq_comm).trans (Prod.ext_iff (x := f₁ x) (y := (p, q))).symm)

/-- **Dimension zero.**  Data with a label are non-empty sets, each set occurring exactly once. -/
theorem point_data :
    Function.Bijective fun D : {D : DefectData.{0} 0 // Nonempty (D.Label 0)} =>
      (⟨D.1.Label 0, D.2⟩ : {S : Type // Nonempty S}) := by
  refine ⟨fun ⟨⟨L, a, _, _⟩, _⟩ ⟨⟨L', a', _, _⟩, _⟩ h => ?_, fun ⟨S, hS⟩ =>
    ⟨⟨⟨fun _ => S, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, hS⟩, rfl⟩⟩
  obtain rfl : L = L' := funext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact congrArg Subtype.val h
  obtain rfl : a = a' := funext fun i => i.elim0
  rfl

/-- **The source's data.**  A label of any dimension gives one of top dimension, as its sphere is
not empty: only the data without labels lack one. -/
theorem nonempty_top (n : ℕ) (D : DefectData.{0} n) :
    ∀ j : Fin (n + 1), Nonempty (D.Label j) → Nonempty (D.Label (Fin.last n)) := by
  suffices h : ∀ d, ∀ j : Fin (n + 1), n ≤ (j : ℕ) + d → Nonempty (D.Label j) →
      Nonempty (D.Label (Fin.last n)) from fun j => h n j (Nat.le_add_left n j)
  intro d
  induction d with
  | zero =>
    intro j hj hn
    obtain rfl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    exact hn
  | succ d ih =>
    rintro j hj ⟨y⟩
    refine Fin.lastCases (fun y _ => ⟨y⟩) (fun i y hj => ?_) j y hj
    obtain ⟨S, -, -, o, he⟩ := D.exists_isDefectSphere i y 1
    have h0 : (joinSphere ((i : ℕ) + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o
        (StratifiedComplex.empty (bulkLabels.{0} n) (n + 1))).label {0} =
          some ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ := by
      have hi := i.isLt
      have hs : ({0} : Finset ℕ) ⊂ range (n - (i : ℕ) + 1) :=
        (Finset.ssubset_iff_of_subset (by simp)).2 ⟨1, by simp, by simp⟩
      simp [joinSphere, joinLabel, evenPart, oddPart, Finset.filter_singleton, hs]
    obtain ⟨e⟩ := equivalence_equivalent.symm he
    let z : Space _ := ⟨Pi.single 0 1, mem_points_of_mem_faces
      (show ({0} : Finset ℕ) ∈ faces _ by rw [mem_faces, h0]; rfl)
      (fun q => by by_cases hq : q = 0 <;> simp [hq]) (fun q hq => by
        simp only [mem_singleton] at hq; simp [hq]) (by simp)⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces (e.toHomeomorph z).2.2.2.1
    obtain ⟨x, hx⟩ : ∃ x, S.label {v} = some x := Option.isSome_iff_exists.1 (by
      simpa [StratifiedComplex.vertices, mem_faces, underlying] using
        mem_vertices_of_mem (e.toHomeomorph z).2.2.2.1 hv)
    have hc := S.card_le hx
    simp only [card_singleton] at hc
    simp only [Fin.val_castSucc] at hj
    exact ih x.1 (by omega) ⟨x.2⟩

/-- The data without any label, which the source leaves out, exist. -/
theorem exists_no_labels (n : ℕ) : ∃ D : DefectData.{0} n, ∀ j, IsEmpty (D.Label j) :=
  ⟨⟨fun _ => PEmpty, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩,
    fun _ => inferInstanceAs (IsEmpty PEmpty)⟩

/-- **The source's recursion.**  Data of dimension `n + 1` are exactly data of dimension `n` with a
set of labels of points and a class of decorated spheres over the data of dimension `n` for each of
them and each sign, reversed with the sign. -/
theorem recursion (n : ℕ) :
    Function.Bijective (restrict : DefectData.{0} (n + 1) → RecursiveData n) :=
  restrict_bijective

/-- The spheres around strata of positive dimension are those of the data of dimension `n`, and the
morphisms around points are the spheres around them. -/
theorem recursion_spheres (n : ℕ) (D : DefectData.{0} (n + 1)) :
    (∀ (i : Fin n) (y : D.Label i.succ.castSucc) (ε : ℤˣ)
      (S : StratifiedComplex (restrict D).boundary.Label (i + 1))
      (T : StratifiedComplex D.Label (i.succ + 1)), IsRaised S T →
        (Class.mk S = (restrict D).boundary.adjacency i y ε ↔
          Class.mk T = D.adjacency i.succ y ε)) ∧
      ∀ (x : D.Label 0) (ε : ℤˣ) (M : DefectBordism (DefectObj.empty (restrict D).boundary)
        (DefectObj.empty (restrict D).boundary)) (T : StratifiedComplex D.Label 1),
        IsRaised M.complex T →
          (M.toHom = (restrict D).sphere x ε ↔ Class.mk T = D.adjacency 0 x ε) := by
  refine ⟨fun i y ε S T h => ?_, fun x ε M T h => ?_⟩ <;> obtain rfl := h.eq
  · exact _root_.FurtherTheory.PointDefects.mk_eq_mk_tailSphere_iff D
  · exact toHom_eq_sphere_iff

/-- **Dimension one is the source's.**  Data on given labels are exactly the maps of the labels of
points to pairs of labels of intervals, as in the source's first example. -/
theorem line_data_bijective (L : Fin 2 → Type) :
    Function.Bijective fun f : L 0 → L 1 × L 1 =>
      (⟨lineData L f, rfl⟩ : {D : DefectData.{0} 1 // D.Label = L}) := by
  refine ⟨fun f g h => funext fun x => ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [lineData, DefectData.mk.injEq, heq_eq_eq, true_and] at h'
    have hp := sidePair_inj.1 (congrFun (congrFun (congrFun h' 0) x) 1)
    exact Prod.ext hp.1 hp.2
  · rintro ⟨⟨L', a, hneg, hex⟩, rfl⟩
    choose p q hp hq using exists_sidePair (m := 0) ⟨L', a, hneg, hex⟩
    refine ⟨fun x => (p x, q x), Subtype.ext ?_⟩
    simp only [lineData, DefectData.mk.injEq, heq_eq_eq, true_and]
    funext i x ε
    match i with
    | ⟨0, _⟩ =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact (hp x).symm
      · exact (hq x).symm

/-- The circle of a word `l` of signed lines: a polygon with three edges for each letter, which runs
through its vertices in the order of their numbers and meets the lines of the letters at the
vertices `0, 3, 6, …` with their signs. -/
theorem junction_polygon (D : DefectData.{0} 2) (s t : D.Label 1 → D.Label 2) (a : D.Label 2)
    (l : List (D.Label 1 × ℤˣ)) :
    (∀ u, u ∈ (junctionCircle s t a l).faces ↔
        ∃ v < 3 * max l.length 1, u = {v} ∨ u = {v, (v + 1) % (3 * max l.length 1)}) ∧
      (∀ v, v + 1 < 3 * max l.length 1 → (junctionCircle s t a l).orient {v, v + 1} = 1) ∧
      (∀ i (hi : i < l.length), (junctionCircle s t a l).label {3 * i} = some ⟨1, l[i].1⟩ ∧
        (junctionCircle s t a l).orient {3 * i} = l[i].2) ∧
      ∀ u y, (junctionCircle s t a l).label u = some ⟨1, y⟩ → ∃ i < l.length, u = {3 * i} :=
  junctionCircle_polygon

/-- **Dimension two is the source's.**  The spheres around points are the circles of cyclic words of
signed lines, each beginning in the phase where the one before ends, and, without lines, the circles
in one phase.  Two of them are isomorphic exactly when the words agree up to rotation. -/
theorem junctions (D : DefectData.{0} 2) : ∃ s t : D.Label 1 → D.Label 2,
    (∀ y, D.adjacency 1 y 1 = Class.mk (sidePair (m := 1) (s y) (t y))) ∧
      (∀ a l, IsComposable s t l → IsDefectSphere D.adjacency (i := 0) (junctionCircle s t a l)) ∧
      (∀ S, IsDefectSphere D.adjacency (i := 0) S →
        ∃ a l, IsComposable s t l ∧ Equivalent S (junctionCircle s t a l)) ∧
      ∀ a a' l l', IsComposable s t l → IsComposable s t l' →
        (Equivalent (junctionCircle s t a l) (junctionCircle s t a' l') ↔
          l ~r l' ∧ (l = [] → a = a')) :=
  exists_junctions D

/-- **The unit.**  There are data of every dimension whose labels of points are all decorated
spheres over the data of one dimension less, each being the sphere around itself. -/
theorem unit_data (n : ℕ) : (restrict (unitData (n + 1))).boundary = unitData n ∧
    ∀ (M : DefectBordism (DefectObj.empty (restrict (unitData (n + 1))).boundary)
        (DefectObj.empty (restrict (unitData (n + 1))).boundary)) (o : ℤˣ),
      Equivalent M.complex.underlying (plainSphere n o) →
        ∃! x, (restrict (unitData (n + 1))).sphere x 1 = M.toHom :=
  ⟨congrArg RecursiveData.boundary (restrict_unitData n), existsUnique_label (restrict_unitData n)⟩

/-- **Finer classes are not needed.**  If the spheres were classified more finely, as by
homeomorphisms smooth on strata, the class `F` of a stratum would be a part of the one here.  The
complexes modelled on `F` are the same: those whose links are joins with spheres of `F`. -/
theorem finer_classes (n c : ℕ) (D : DefectData.{0} n) (i : Fin n) (y : D.Label i.castSucc)
    (P : StratifiedComplex D.Label c) (v : ℕ) (hv : P.label {v} = some ⟨i.castSucc, y⟩)
    (F : Set (StratifiedComplex D.Label (i + 1))) (hF : F.Nonempty)
    (hD : ∀ S ∈ F, Class.mk S = D.adjacency i y (if (i : ℕ) = 0 then P.orient {v} else 1)) :
    IsModelledAt D.adjacency P v ↔ ∃ S ∈ F, Equivalent (P.link v)
      (joinSphere (c + 1) ⟨i.castSucc, y⟩ (if 0 < c ∧ (i : ℕ) = c then P.orient {v} else 1) S) :=
  ⟨fun h => hF.imp fun S hS => ⟨hS, (isModelledAt_iff hv (hD S hS)).1 h⟩,
    fun ⟨S, hS, h⟩ => (isModelledAt_iff hv (hD S hS)).2 h⟩

/-- **Coarser classes would not do.**  Data with the same labels are equal when the same complexes
are modelled on them. -/
theorem data_ext (n : ℕ) (D D' : DefectData.{0} n) (h : D.Label = D'.Label)
    (hP : ∀ (P : StratifiedComplex D.Label 0) (v : ℕ),
      IsModelledAt D.adjacency P v ↔ IsModelledAt D'.adjacency (h ▸ P) v) : D = D' := by
  revert h
  obtain ⟨L, a, hneg, -⟩ := D
  obtain ⟨L', a', hneg', -⟩ := D'
  rintro (rfl : L = L') hP
  have h : ∀ i y, a i y 1 = a' i y 1 := adjacency_eq hP
  obtain rfl : a = a' := funext fun i => funext fun y => funext fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h i y
    · rw [hneg, hneg', h]
  rfl

/-- **Dimension three.**  Three walls can meet along a line: the sphere around the line is then a
circle through three points, one in each wall, with the signs of the walls. -/
theorem three_walls_meet :
    ∃ (D : DefectData.{0} 3) (x : D.Label (Fin.castSucc 1)) (S : StratifiedComplex D.Label 2)
      (y₀ y₁ y₂ : D.Label 2),
      D.adjacency 1 x 1 = Class.mk S ∧ IsDefectSphere D.adjacency (i := 1) S ∧
        y₀ ≠ y₁ ∧ y₁ ≠ y₂ ∧ y₀ ≠ y₂ ∧
        S.label {0} = some ⟨2, y₀⟩ ∧ S.orient {0} = 1 ∧
        S.label {3} = some ⟨2, y₁⟩ ∧ S.orient {3} = -1 ∧
        S.label {6} = some ⟨2, y₂⟩ ∧ S.orient {6} = 1 := by
  refine ⟨ThreeWalls.data, (() : Unit), circleSphere ThreeWalls.walls ThreeWalls.phases,
    (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), rfl, ThreeWalls.isDefectSphere_circle,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · exact isTop_circleSphere_wall ThreeWalls.walls ThreeWalls.phases (v := 0) (by decide)
      (by decide)
  · exact isTop_circleSphere_wall ThreeWalls.walls ThreeWalls.phases (v := 3) (by decide)
      (by decide)
  · exact isTop_circleSphere_wall ThreeWalls.walls ThreeWalls.phases (v := 6) (by decide)
      (by decide)

/-- **A point on a wall.**  The two-sphere that a wall cuts into two regions is a sphere of the data
exactly when the regions are the two sides of the wall, in the order of its orientation. -/
theorem wall_sphere (D : DefectData.{0} 3) (y : D.Label 2) (p q : D.Label 3) :
    IsDefectSphere D.adjacency (i := 0) (wallSphere y p q) ↔
      D.adjacency 2 y 1 = Class.mk (sidePair (m := 2) p q) :=
  isDefectSphere_wallSphere_iff D

/-- There are data with points on a wall between two different regions. -/
theorem exists_point_on_wall :
    ∃ (D : DefectData.{0} 3) (x : D.Label (Fin.castSucc 0)) (y : D.Label 2) (p q : D.Label 3),
      p ≠ q ∧ D.adjacency 0 x 1 = Class.mk (wallSphere y p q) := by
  have : IsEmpty ((![Unit, Empty, Unit, Bool] : Fin 4 → Type) 1) := inferInstanceAs (IsEmpty Empty)
  refine ⟨wallPointData ![Unit, Empty, Unit, Bool] (fun _ => (false, true)) fun _ => (), (), (),
    false, true, Bool.false_ne_true, ?_⟩
  dsimp only [wallPointData]
  exact if_pos rfl

theorem closed_labels : ∀ n : ℕ,
    (∀ i : Fin n, IsEmpty ((DefectData.closed.{0} n).Label i.castSucc)) ∧
      Nonempty ((DefectData.closed.{0} n).Label (Fin.last n)) ∧
      Subsingleton ((DefectData.closed.{0} n).Label (Fin.last n)) :=
  fun n => ⟨fun i => inferInstanceAs (IsEmpty (bulkLabels.{0} n i.castSucc)), ⟨⟨⟨⟩, rfl⟩⟩,
    ⟨fun _ _ => Subtype.ext rfl⟩⟩

/-- **The recursion.**  Every stratum of a sphere around one of index `i` has an index above
`i`. -/
theorem sphere_index_gt (n : ℕ) (D : DefectData.{0} n) (i : Fin n)
    (S : StratifiedComplex D.Label (i + 1)) :
    ∀ (s : Finset ℕ) (x : Σ j, D.Label j), S.label s = some x → (i : ℕ) < x.1 := fun s x h => by
  have h₁ := S.card_le h
  have h₂ := Finset.card_pos.2 (nonempty_of_mem_faces
    (show s ∈ S.faces by rw [mem_faces, h]; rfl))
  omega

/-- **The data of manifolds with smooth strata.**  If decorated complexes and topological manifolds
with decorated smooth strata have the same spheres of all dimensions below `n`, then data with a
label of top dimension are the source's data, whose spheres are such manifolds: exactly one bijection
keeps the labels and takes data to those whose spheres they triangulate.  Up to dimension four they
have the same spheres (`DefectTQFT.spheresAgreeBelow`). -/
theorem manifold_data (n : ℕ) (H : SpheresAgreeBelow.{0} n) :
    ∃! e : {D : DefectData.{0} n // Nonempty (D.Label (Fin.last n))} ≃ ManifoldDefectData.{0} n,
      ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩ :=
  existsUnique_equiv_of_spheresAgree H

end DefectTQFT.DefectDataSanity

end
