/-
Decorated circles with one word are isomorphic.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleRotation
import Canon.Lemmas.DefectTQFT.Gray.Realise.PairChart
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereTame
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Stack
import Canon.Lemmas.DefectTQFT.Bord.Map

/-!
# Circles and pairs through their pictures

The pictures of the spheres around lines and surfaces are tame, so complexes with charts on one of
them are isomorphic. A coloured circle is thus determined up to isomorphism by its word, and by
its region if the word is empty. Reversing a circle flips its word.

## Main definitions and results

* `DefectTQFT.isTame_middleSquare`, `DefectTQFT.isTame_pointPair`
* `DefectTQFT.StratifiedComplex.CyclicOrder.reverse`: the order of the reversed circle.
* `DefectTQFT.StratifiedComplex.CyclicOrder.equivalent_of_chart`
* `DefectTQFT.AdjacencyReading.adjacency_surface`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

/-- The middle square lies on the boundary of the cube. -/
theorem middleSquare_subset_cubeBoundary : middleSquare ⊆ cubeBoundary := fun q hq =>
  ⟨hq.2.1, by
    rcases hq.2.2 with h | h | h | h
    exacts [⟨0, .inl h⟩, ⟨0, .inr h⟩, ⟨1, .inl h⟩, ⟨1, .inr h⟩]⟩

/-- The picture of the sphere around a line is tame. -/
theorem isTame_middleSquare (s t : L 2 → L 3) (a : L 3) (l : List (L 2 × ℤˣ)) :
    IsTame middleSquare (circleMark s t a l) (fun q => [cubeOutward q, Pi.single 2 1]) 2 where
  isVolume := isVolume_markVolume _ _ fun σ k q hq w hw w' hw' hw0 hw0' => by
    have key := fun {v : Fin k → ℝ} (hv : v ∈ stdSimplex ℝ (Fin k)) (hv0 : ∀ b, 0 < v b) =>
      fun i one => coord_eq_iff_of_hull
        (fun v hv hv0 => middleSquare_subset_cubeBoundary (hq v hv hv0).1) hw hv hw0 hv0 i one
    constructor
    · by_cases h1 : (∑ b, w b • q b) 1 = 1
      · have hμ : ∀ v ∈ stdSimplex ℝ (Fin k), (∀ b, 0 < v b) →
            circleMark s t a l (∑ b, v b • q b) = stackMark s t
              (bulkAfter s t a l l.length) (evenlySpaced l) ((∑ b, v b • q b) 0) := fun v hv hv0 =>
          if_pos ((key hv hv0 1 true).1 h1)
        rw [hμ w hw hw0, hμ w' hw' hw0']
        have hreg := isRegularPicture_stack (s := s) (t := t) (bulkAfter s t a l l.length) l
          (h := fun j _ => spot l.length j) (fun _ => continuous_const) (S := univ)
          fun p _ i j _ _ hi hj => Nat.cast_inj.1 ((spot_eq_spot _).1 (hi.trans hj.symm))
        refine hreg.steady.eq_of_hull (σ := σ) (fun v hv hv0 => ⟨mem_univ _, ?_⟩)
          (fun _ _ _ _ => stackMark_ne_crease _ _ _ _) hw hw' hw0 hw0'
        rw [← (hq v hv hv0).2, hμ v hv hv0, evenlySpaced_eq]
      · have hμ : ∀ v ∈ stdSimplex ℝ (Fin k), (∀ b, 0 < v b) →
            circleMark s t a l (∑ b, v b • q b) = .bulk (bulkAfter s t a l l.length) :=
          fun v hv hv0 => if_neg fun h => h1 ((key hv hv0 1 true).2 h)
        rw [hμ w hw hw0, hμ w' hw' hw0']
    · have h21 := key hw' hw0' 2 true
      have h20 := key hw' hw0' 2 false
      have h11 := key hw' hw0' 1 true
      have h10 := key hw' hw0' 1 false
      have h01 := key hw' hw0' 0 true
      simp only [if_true, Bool.false_eq_true, if_false] at h21 h20 h11 h10 h01
      simp only [cubeOutward, h21, h20, h11, h10, h01]
  ne_zero σ k q hpos hk hq hind := by
    have hσ4 : (σ.1 : ℕ) < 4 := σ.1.isLt
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · -- a point of a surface
      have he : (fun _ : Fin 1 => (1 : ℝ)) ∈ stdSimplex ℝ (Fin 1) :=
        ⟨fun _ => zero_le_one, by simp⟩
      obtain ⟨hx, hσ⟩ := hq _ he fun _ => one_pos
      simp only [Fin.sum_univ_one, one_smul] at hx hσ
      have hidx : (circleMark s t a l (q 0)).stratum.1 = 2 := by
        rw [hσ]; exact Fin.ext (by change (σ.1 : ℕ) = 2; omega)
      have hval : markVolume (circleMark s t a l) (fun q => [cubeOutward q, Pi.single 2 1]) 1 q =
          (circleMark s t a l (q 0)).orientValue [cubeOutward (q 0), Pi.single 2 1] := by
        simp [markVolume]
      rw [hval]
      by_cases h1 : q 0 1 = 1
      · have hout : cubeOutward (q 0) = Pi.single 1 1 := by
          simp [cubeOutward, hx.1, h1]
        rw [hout]
        simp only [circleMark, h1, if_true] at hidx ⊢
        rcases stackMark_cases (s := s) (t := t) (bulkAfter s t a l l.length) (evenlySpaced l)
          (q 0 0) with ⟨p, -, -, e⟩ | ⟨u, e⟩ <;> rw [e] at hidx ⊢
        · rcases Int.units_eq_one_or p.1.2 with h | h <;> simp [Mark.orientValue, h]
        · exact absurd hidx (by decide : (3 : Fin 4) ≠ 2)
      · rw [circleMark, if_neg h1] at hidx
        exact absurd hidx (by decide : (3 : Fin 4) ≠ 2)
    · -- an edge of a region
      set e : Fin 2 → ℝ := fun _ => (2 : ℝ)⁻¹
      set e' : Fin 2 → ℝ := ![1 / 3, 2 / 3]
      have he : e ∈ stdSimplex ℝ (Fin 2) := ⟨fun _ => by positivity, by simp [e]⟩
      have he' : e' ∈ stdSimplex ℝ (Fin 2) := ⟨fun b => by fin_cases b <;> norm_num [e'],
        by simp [e', Fin.sum_univ_two]; norm_num⟩
      have he0 : ∀ b, 0 < e b := fun _ => by simp [e]
      have he0' : ∀ b, 0 < e' b := fun b => by fin_cases b <;> simp [e']
      obtain ⟨hm, hσ⟩ := hq e he he0
      obtain ⟨hm', -⟩ := hq e' he' he0'
      set m : Fin 3 → ℝ := ∑ b, e b • q b with hmdef
      set v : Fin 3 → ℝ := q 1 - q 0 with hv
      have hcoord : ∀ i, (∑ b, e' b • q b) i = m i → v i = 0 := fun i h => by
        simp [hmdef, e, e', Fin.sum_univ_two] at h
        simp [hv]
        linarith
      have hv2 : v 2 = 0 := hcoord 2 (hm'.1.trans hm.1.symm)
      have hext : ∀ i (one : Bool), m i = (if one then 1 else 0) → v i = 0 := fun i one h =>
        hcoord i (((coord_eq_iff_of_hull (fun v hv hv0 =>
          middleSquare_subset_cubeBoundary (hq v hv hv0).1) he he' he0 he0' i one).1
            h).trans h.symm)
      have hv0 : v ≠ 0 := fun h => by
        have := congrFun (hind ![-1, 1] (by simp) (by simpa [hv, Fin.sum_univ_two, neg_add_eq_sub]
          using h)) 1
        simp at this
      have hbulk : ∃ u, circleMark s t a l m = .bulk u := by
        have hidx : (circleMark s t a l m).stratum.1 = 3 := by
          rw [hσ]; exact Fin.ext (by change (σ.1 : ℕ) = 3; omega)
        unfold circleMark at hidx ⊢
        dsimp only at hidx ⊢
        split_ifs at hidx ⊢ with h1
        · rcases stackMark_cases (s := s) (t := t) (bulkAfter s t a l l.length) (evenlySpaced l)
            (m 0) with ⟨p, -, -, e⟩ | ⟨u, e⟩
          · rw [e] at hidx
            exact absurd hidx (by decide : (2 : Fin 4) ≠ 3)
          · exact ⟨u, e⟩
        · exact ⟨_, rfl⟩
      obtain ⟨u, hu⟩ := hbulk
      have hval : markVolume (circleMark s t a l) (fun q => [cubeOutward q, Pi.single 2 1]) 2 q =
          (Matrix.of ![v, cubeOutward m, Pi.single 2 1]).det := by
        have hmean : (∑ b : Fin 2, (((1 : ℕ) : ℝ) + 1)⁻¹ • q b) = m := by norm_num [hmdef, e]
        show (circleMark s t a l (∑ b : Fin 2, (((1 : ℕ) : ℝ) + 1)⁻¹ • q b)).orientValue _ = _
        rw [hmean, hu]
        simp [Mark.orientValue, hv]
      rw [hval]
      have hside : m 1 = 1 ∨ m 1 = 0 → v 0 ≠ 0 := fun h h0 => hv0 (funext fun i => by
        have h1 : v 1 = 0 := h.elim (fun h => hext 1 true (by simpa using h))
          fun h => hext 1 false (by simpa using h)
        fin_cases i <;> simp [h0, h1, hv2])
      have hside' : m 0 = 1 ∨ m 0 = 0 → v 1 ≠ 0 := fun h h1 => hv0 (funext fun i => by
        have h0 : v 0 = 0 := h.elim (fun h => hext 0 true (by simpa using h))
          fun h => hext 0 false (by simpa using h)
        fin_cases i <;> simp [h0, h1, hv2])
      have h2 : m 2 ≠ 1 ∧ m 2 ≠ 0 := by rw [hm.1]; norm_num
      by_cases h11 : m 1 = 1
      · have := hside (.inl h11)
        simp [Matrix.det_fin_three, cubeOutward, h2, h11, this]
      by_cases h10 : m 1 = 0
      · have := hside (.inr h10)
        simp [Matrix.det_fin_three, cubeOutward, h2, h10, this]
      have h0 : m 0 = 0 ∨ m 0 = 1 := by
        rcases hm.2.2 with h | h | h | h
        exacts [.inl h, .inr h, absurd h h10, absurd h h11]
      have := hside' h0.symm
      rcases h0 with h0 | h0 <;>
        simp [Matrix.det_fin_three, cubeOutward, h2, h11, h10, h0, this]

/-- The picture of the sphere around a surface is tame. -/
theorem isTame_pointPair (a b : L 3) :
    IsTame pointPair (pairMark a b)
      (fun q => [cubeOutward q, Pi.single 2 1, Pi.single 1 1]) 3 where
  isVolume := isVolume_markVolume _ _ fun σ k q hq w hw w' hw' hw0 hw0' => by
    suffices h : (∑ b, w b • q b) = ∑ b, w' b • q b by rw [h]; exact ⟨rfl, rfl⟩
    set c : Fin k → ℝ := fun b => (w b + w' b) / 2
    have hc : c ∈ stdSimplex ℝ (Fin k) :=
      ⟨fun b => by have := hw0 b; have := hw0' b; positivity, by
        simp [c, ← Finset.sum_div, Finset.sum_add_distrib, hw.2, hw'.2]⟩
    have hmid : (∑ b, c b • q b) =
        (1 / 2 : ℝ) • ((∑ b, w b • q b) + ∑ b, w' b • q b) := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← add_smul, smul_smul]; congr 1; simp [c]; ring
    have h3 := (hq c hc fun b => by simp [c]; linarith [hw0 b, hw0' b]).1
    have h1 := (hq w hw hw0).1
    have h2 := (hq w' hw' hw0').1
    rw [hmid] at h3
    simp only [pointPair, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢
    all_goals rcases h3 with h3 | h3 <;> have := congrFun h3 0 <;> simp at this
  ne_zero σ k q hpos hk hq _ := by
    have hσ4 : (σ.1 : ℕ) < 4 := σ.1.isLt
    obtain rfl : k = 1 := by omega
    obtain ⟨hx, -⟩ := hq (fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩ fun _ => one_pos
    simp only [Fin.sum_univ_one, one_smul, pointPair, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with hx | hx <;>
      simp [markVolume, hx, pairMark, Mark.orientValue, cubeOutward, Matrix.det_fin_three]

/-- Defect data of dimension three have the pair of source and target around a surface. -/
theorem AdjacencyReading.adjacency_surface {D : DefectData.{u} 3} (A : AdjacencyReading D)
    (y : D.Label 2) : D.adjacency 2 y 1 =
      StratifiedComplex.Class.mk (twoPointSphere (A.source y) (A.target y)) := by
  obtain ⟨S, hS, ⟨φ⟩⟩ := A.surface_sphere y
  obtain ⟨ψ⟩ :=
    (StratifiedComplex.isSignedPair_twoPointSphere (A.source y) (A.target y)).nonempty_chart
  obtain ⟨C, -⟩ := φ.exists_spaceChart (isTame_pointPair _ _)
  obtain ⟨C', -⟩ := ψ.exists_spaceChart (isTame_pointPair _ _)
  obtain ⟨e, -⟩ := C.exists_iso C'
  exact hS.symm.trans (StratifiedComplex.class_mk_eq_mk_iff.2 ⟨e⟩)

/-- The start of the picture of a word only depends on the bulk if there is no letter. -/
theorem circleMark_congr {s t : L 2 → L 3} {a a' : L 3} {l : List (L 2 × ℤˣ)}
    (h : l = [] → a = a') : circleMark s t a l = circleMark s t a' l := by
  have hb : bulkAfter s t a l l.length = bulkAfter s t a' l l.length := by
    rcases hn : l.length with _ | n
    · exact h (List.length_eq_zero_iff.1 hn)
    · simp [bulkAfter, List.getElem?_eq_getElem (show n < l.length by omega)]
  funext q
  simp only [circleMark, hb]

namespace StratifiedComplex

/-- Reversing all orientations is an involution. -/
theorem involutive_reverse {n c : ℕ} {L : Fin (n + 1) → Type u} :
    Function.Involutive (reverse : StratifiedComplex L c → StratifiedComplex L c) := fun K => by
  refine StratifiedComplex.ext rfl (funext fun s => ?_)
  by_cases h : K.IsTop s
  · rw [orient_reverse (isTop_reverse.2 h), orient_reverse h, neg_neg]
  · exact (K.reverse.reverse.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).trans
      (K.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).symm

namespace CyclicOrder

variable {S : StratifiedComplex L 2} (C : CyclicOrder S) {src tgt : L 2 → L 3}

/-- The vertex of a circle with a given place among those listed backwards from the last. -/
def backwards (i : ℕ) : ℕ :=
  (C.size - 1) * (i + 1)

theorem backwards_succ (i : ℕ) : C.vertex (C.backwards (i + 1) + 1) = C.vertex (C.backwards i) := by
  have hN := C.size_pos
  have h : C.backwards (i + 1) + 1 = C.backwards i + C.size := by
    simp only [backwards]
    rw [Nat.mul_succ (C.size - 1) (i + 1)]
    omega
  rw [h, C.periodic]

theorem vertex_backwards {k : ℕ} (hk : k < C.size) :
    C.vertex (C.backwards k) = C.vertex (C.size - 1 - k) := C.vertex_eq_iff.2 <| by
  have he : C.backwards k = C.size - 1 - k + C.size * k := by
    simp only [backwards]
    rw [Nat.mul_succ, Nat.sub_one_mul]
    have : k ≤ C.size * k := Nat.le_mul_of_pos_left k C.size_pos
    omega
  rw [he, Nat.add_mul_mod_self_left]

/-- An edge is top in its stratum. -/
theorem isTop_edge (i : ℕ) : S.IsTop {C.vertex i, C.vertex (i + 1)} := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (C.edge_mem i)
  have h1 := S.card_le hx
  have h2 : (x.1 : ℕ) ≤ 3 := x.1.is_le
  rw [Finset.card_pair (C.vertex_ne_succ i)] at h1
  exact ⟨x, hx, by rw [Finset.card_pair (C.vertex_ne_succ i)]; omega⟩

/-- The vertices of a circle listed against its orientation, for the reversed circle. -/
def reverse : CyclicOrder S.reverse where
  size := C.size
  vertex i := C.vertex (C.backwards i)
  three_le := C.three_le
  periodic i := C.vertex_eq_iff.2 <| by
    simp only [backwards]
    rw [show i + C.size + 1 = i + 1 + C.size by omega, Nat.mul_add, Nat.add_mul_mod_self_right]
  injOn i hi j hj h := by
    simp only [Set.mem_Iio] at hi hj
    dsimp only at h
    rw [C.vertex_backwards hi, C.vertex_backwards hj, C.vertex_eq_iff, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  isSome_label s := by
    have hN := C.size_pos
    have key : ∀ k, k < C.size → C.vertex (C.backwards k) = C.vertex (C.size - 1 - k) :=
      fun k hk => C.vertex_backwards hk
    change (S.label s).isSome ↔ _
    rw [C.isSome_label]
    constructor
    · rintro ⟨i, hi, h | h⟩
      · exact ⟨C.size - 1 - i, by omega, .inl (by
          rw [key _ (by omega), show C.size - 1 - (C.size - 1 - i) = i by omega, h])⟩
      · rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h1 | h1
        · refine ⟨C.size - 1 - (i + 1), by omega, .inr ?_⟩
          rw [key _ (by omega), key _ (by omega),
            show C.size - 1 - (C.size - 1 - (i + 1)) = i + 1 by omega,
            show C.size - 1 - (C.size - 1 - (i + 1) + 1) = i by omega, h, Finset.pair_comm]
        · refine ⟨C.size - 1, by omega, .inr ?_⟩
          have h0 := C.backwards_succ (C.size - 1)
          rw [key _ (by omega), Nat.sub_self] at h0 ⊢
          have h2 : C.vertex (C.backwards (C.size - 1 + 1)) = C.vertex i := C.vertex_eq_iff.2 <| by
            rw [Nat.sub_add_cancel hN, show i = C.size - 1 by omega]
            simp only [backwards]
            rw [Nat.mul_succ, Nat.mul_comm (C.size - 1) C.size, Nat.mul_add_mod]
          rw [h2, h, h1, ← Nat.zero_add C.size, C.periodic, Finset.pair_comm]
    · rintro ⟨i, hi, h | h⟩
      · exact ⟨C.backwards i % C.size, Nat.mod_lt _ hN, .inl (by rw [C.periodic.map_mod_nat, h])⟩
      · refine ⟨C.backwards (i + 1) % C.size, Nat.mod_lt _ hN, .inr ?_⟩
        rw [C.periodic.map_mod_nat, C.vertex_eq_iff.2 (Nat.mod_add_mod _ C.size 1),
          C.backwards_succ, h, Finset.pair_comm]
  orient_edge i := by
    have hset : ({C.vertex (C.backwards i), C.vertex (C.backwards (i + 1))} : Finset ℕ) =
        {C.vertex (C.backwards (i + 1)), C.vertex (C.backwards (i + 1) + 1)} := by
      rw [C.backwards_succ, Finset.pair_comm]
    rw [hset, orient_reverse (C.isTop_edge _), C.orient_edge, C.backwards_succ]
    have hne := C.vertex_ne_succ (C.backwards (i + 1))
    rw [C.backwards_succ] at hne
    rcases hne.lt_or_gt with h | h <;> simp [h, h.not_gt]

theorem isColoured_reverse (h : C.IsColoured src tgt) : C.reverse.IsColoured src tgt := by
  intro i
  have hb : ∀ j, C.vertex (C.backwards (j + 1) + 2) = C.vertex (C.backwards j + 1) := fun j => by
    refine C.vertex_eq_iff.2 ?_
    rw [show C.backwards (j + 1) + 2 = C.backwards (j + 1) + 1 + 1 by omega, Nat.add_mod,
      C.vertex_eq_iff.1 (C.backwards_succ j), ← Nat.add_mod]
  change (∃ u, S.label {C.vertex (C.backwards (i + 1))} = some ⟨3, u⟩ ∧
      S.label {C.vertex (C.backwards i), C.vertex (C.backwards (i + 1))} = some ⟨3, u⟩ ∧
      S.label {C.vertex (C.backwards (i + 1)), C.vertex (C.backwards (i + 2))} = some ⟨3, u⟩) ∨
    ∃ y, S.label {C.vertex (C.backwards (i + 1))} = some ⟨2, y⟩ ∧
      S.label {C.vertex (C.backwards i), C.vertex (C.backwards (i + 1))} = some ⟨3,
        if S.reverse.orient {C.vertex (C.backwards (i + 1))} = 1 then src y else tgt y⟩ ∧
      S.label {C.vertex (C.backwards (i + 1)), C.vertex (C.backwards (i + 2))} = some ⟨3,
        if S.reverse.orient {C.vertex (C.backwards (i + 1))} = 1 then tgt y else src y⟩
  have e1 : C.vertex (C.backwards (i + 2) + 1) = C.vertex (C.backwards (i + 1)) :=
    C.backwards_succ (i + 1)
  have e2 : C.vertex (C.backwards (i + 2) + 2) = C.vertex (C.backwards i) := by
    rw [hb (i + 1), C.backwards_succ]
  have h' := h (C.backwards (i + 2))
  rw [e1, e2] at h'
  rcases h' with ⟨u, hv, h1, h2⟩ | ⟨y, hv, h1, h2⟩
  · exact .inl ⟨u, hv, by rwa [Finset.pair_comm], by rwa [Finset.pair_comm]⟩
  · refine .inr ⟨y, hv, ?_⟩
    rw [orient_reverse ⟨_, hv, by simp⟩, Finset.pair_comm (C.vertex (C.backwards i)),
      Finset.pair_comm _ (C.vertex (C.backwards (i + 2))), h1, h2]
    rcases Int.units_eq_one_or (S.orient {C.vertex (C.backwards (i + 1))}) with ho | ho <;>
      simp [ho]

/-- The word of the reversed circle is the word backwards with the signs of the letters
flipped. -/
theorem word_reverse : C.reverse.word = (C.word.map fun p => (p.1, -p.2)).reverse := by
  have hwall : ∀ i < C.size, C.reverse.wall i =
      (C.wall (C.size - 1 - i)).map fun p => (p.1, -p.2) := by
    intro i hi
    have he : C.vertex (C.backwards i) = C.vertex (C.size - 1 - i) := C.vertex_backwards hi
    change (S.label {C.vertex (C.backwards i)}).bind _ =
      ((S.label {C.vertex (C.size - 1 - i)}).bind _).map _
    rw [he]
    rcases hx : S.label {C.vertex (C.size - 1 - i)} with _ | x
    · rfl
    · simp only [Option.bind_some]
      change (if h : x.1 = 2 then
          some (h ▸ x.2, -(S.reverse.orient {C.vertex (C.backwards i)})) else none) = _
      split_ifs with h2
      · rw [he, orient_reverse ⟨x, hx, by simp [h2]⟩]
        rfl
      · rfl
  have hrev : (List.range C.size).map (fun i => C.size - 1 - i) = (List.range C.size).reverse :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  show ((List.range C.size).filterMap C.reverse.wall).reverse = _
  rw [List.filterMap_congr fun i hi => hwall i (List.mem_range.1 hi), ← List.map_filterMap,
    show (fun i => C.wall (C.size - 1 - i)) = C.wall ∘ fun i => C.size - 1 - i from rfl,
    ← List.filterMap_map, hrev, List.filterMap_reverse, CyclicOrder.word, wallsBefore]

/-- A coloured circle is isomorphic to every complex with a chart on the picture of its word. -/
theorem equivalent_of_chart (h : C.IsColoured src tgt) {Q : StratifiedComplex L 2} {a : L 3}
    {l : List (L 2 × ℤˣ)}
    (ψ : Q.PictureIso middleSquare (circleMark src tgt a l) fun q => [cubeOutward q, Pi.single 2 1])
    (hl : C.word ~r l)
    (ha : l = [] → S.label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, a⟩) :
    Equivalent S Q := by
  obtain ⟨k, hk⟩ := C.exists_word_shift_eq hl.symm
  obtain ⟨a', ha', -, ⟨φ⟩⟩ := (C.shift k).exists_chart (C.isColoured_shift h k)
  rw [hk, circleMark_congr (a := a') (a' := a)] at φ
  · obtain ⟨C₁, -⟩ := φ.exists_spaceChart (isTame_middleSquare _ _ _ _)
    obtain ⟨C₂, -⟩ := ψ.exists_spaceChart (isTame_middleSquare _ _ _ _)
    obtain ⟨e, -⟩ := C₁.exists_iso C₂
    exact ⟨e⟩
  · rintro rfl
    have hw : C.word = [] := List.isRotated_nil_iff.1 hl
    have hex : ∀ i, ∃ u, S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, u⟩ := fun i => by
      rcases h i with ⟨u, -, h1, -⟩ | ⟨y, -, h1, -⟩ <;> exact ⟨_, h1⟩
    choose reg hreg using hex
    have hconst : ∀ j < C.size, reg j = reg (C.size - 1) := fun j hj => by
      have := C.reg_eq_bulkAfter h hreg hj
      rwa [hw, List.length_nil, Nat.zero_sub, bulkAfter] at this
    have hN := C.size_pos
    have e1 : (C.shift k).vertex ((C.shift k).size - 1) = C.vertex (C.size - 1 + k) := rfl
    have e2 : (C.shift k).vertex (C.shift k).size = C.vertex (C.size - 1 + k + 1) :=
      congrArg C.vertex (show C.size + k = C.size - 1 + k + 1 by omega)
    rw [e1, e2, hreg] at ha'
    have h1 := ha rfl
    rw [show C.vertex C.size = C.vertex (C.size - 1 + 1) by rw [Nat.sub_add_cancel hN], hreg] at h1
    have h2 := (C.reg_periodic hreg).map_mod_nat (C.size - 1 + k)
    rw [hconst _ (Nat.mod_lt _ hN)] at h2
    have e3 : reg (C.size - 1 + k) = a' := by simpa using ha'
    have e4 : reg (C.size - 1) = a := by simpa using h1
    rw [← e3, ← h2, e4]

end CyclicOrder

end StratifiedComplex

end DefectTQFT

end
