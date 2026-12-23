/-
Defect data with one phase.
-/
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Canon.Lemmas.DefectTQFT.Gray.Realise.PairChart

/-!
# Defect data with one phase

Defect data with a single bulk label are given by the surface labels and, for every line label,
the signed surfaces met around it. The data of a finite group in state sum models are of this
kind.

## Main definitions

* `DefectTQFT.OnePhase.data`: these defect data.

## Main statements

* `DefectTQFT.OnePhase.exists_reading`: they are read with the given words.
-/

noncomputable section

namespace DefectTQFT.OnePhase

open StratifiedComplex

variable {S K : Type}

/-- The labels: one phase, the surfaces `S` and the lines `K`. -/
abbrev Labels (S K : Type) : Fin 4 → Type
  | 3 => Unit
  | 2 => S
  | 1 => K
  | _ => Empty

/-- The walls along the circle around a line with the word `l`: its letters against the
orientation, with the opposite signs. -/
def walls (l : List (S × ℤˣ)) (i : Fin l.length) : Labels S K 2 × ℤˣ :=
  ((l[i.rev.val]).1, -(l[i.rev.val]).2)

/-- The circle around a line with the word `l`. -/
def circle (l : List (S × ℤˣ)) : StratifiedComplex (Labels S K) 2 :=
  circleSphere (walls (K := K) l) fun _ => ()

/-- The spheres around the surfaces and the lines. -/
def sphere (w : K → List (S × ℤˣ)) :
    ∀ i : Fin 3, Labels S K i.castSucc → ℤˣ → Class (Labels S K) (i + 1)
  | 2, _, ε => if ε = 1 then Class.mk (twoPointSphere () ())
      else (Class.mk (twoPointSphere () ())).reverse
  | 1, k, ε => if ε = 1 then Class.mk (circle (w k)) else (Class.mk (circle (w k))).reverse
  | 0, x, _ => x.elim

/-- The circle around a line is a decorated sphere. -/
theorem isDefectSphere_circle (w : K → List (S × ℤˣ)) (l : List (S × ℤˣ)) :
    IsDefectSphere (sphere w) (i := 1) (circle (K := K) l) :=
  isDefectSphere_circleSphere (L := Labels S K) (sphere w) (fun _ : S => ()) (fun _ : S => ())
    (fun _ => rfl) fun i => by
    split_ifs <;> exact ⟨rfl, rfl⟩

/-- The defect data with one phase and these words around the lines. -/
def data (w : K → List (S × ℤˣ)) : DefectData.{0} 3 where
  Label := Labels S K
  adjacency := sphere w
  adjacency_neg
    | 1, _ => rfl
    | 2, _ => rfl
    | 0, x => x.elim
  exists_isDefectSphere
    | 1, k, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_circle w (w k)⟩
      · exact ⟨_, rfl, (isDefectSphere_circle w (w k)).reverse⟩
    | 2, _, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_twoPointSphere (sphere w) () ()⟩
      · exact ⟨_, rfl, (isDefectSphere_twoPointSphere (sphere w) () ()).reverse⟩
    | 0, x, _ => x.elim

/-- The vertices of a circle in the order of their numbers. -/
def order (l : List (S × ℤˣ)) : CyclicOrder (circle (K := K) l) where
  size := circleSize l.length
  vertex i := i % circleSize l.length
  three_le := three_le_circleSize _
  periodic i := Nat.add_mod_right i _
  injOn i hi j hj h := by
    simp only [Set.mem_Iio] at hi hj
    dsimp only at h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  isSome_label s := (isSome_circleLabel (walls (K := K) l) (fun _ => ()) s).trans <|
    exists_congr fun i => and_congr_right fun hi => by
      rw [Nat.mod_eq_of_lt hi]
  orient_edge i := by
    have h := orient_circleSphere_edge (walls (K := K) l) (fun _ => ())
      (i := i % circleSize l.length) (Nat.mod_lt _ (by have := three_le_circleSize l.length; omega))
    rwa [Nat.mod_add_mod] at h

/-- With one phase every circle is coloured. -/
theorem isColoured_order (l : List (S × ℤˣ)) :
    (order (K := K) l).IsColoured (fun _ : S => ()) (fun _ : S => ()) := fun i => by
  have hN : 0 < circleSize l.length := by have := three_le_circleSize l.length; omega
  have he : ∀ j, (circle (K := K) l).label {j % circleSize l.length,
      (j + 1) % circleSize l.length} = some ⟨3, ()⟩ := fun j => by
    have := circleLabel_edge (walls (K := K) l) (fun _ => ()) (Nat.mod_lt j hN)
    rw [Nat.mod_add_mod] at this
    exact this
  have hv := circleLabel_singleton (walls (K := K) l) (fun _ => ()) (Nat.mod_lt (i + 1) hN)
  simp only [order]
  rw [circleVertexLabel] at hv
  split_ifs at hv with hw
  · refine .inr ⟨_, hv, ?_, ?_⟩ <;> split_ifs <;> first | exact he i | exact he (i + 1)
  · exact .inl ⟨(), hv, he i, he (i + 1)⟩

/-- A word is the letters of its own circle. -/
theorem word_order (l : List (S × ℤˣ)) (hl : l ≠ []) : (order (K := K) l).word = l := by
  have hn : 0 < l.length := List.length_pos_of_ne_nil hl
  have hsize : circleSize l.length = 3 * l.length := by simp [circleSize]; omega
  have hw : ∀ v, v < 3 * l.length → (order (K := K) l).wall v =
      if h : v / 3 < l.length ∧ v % 3 = 0 then some (l[(⟨v / 3, h.1⟩ : Fin l.length).rev.val])
      else none := fun v hv => by
    have hv' : v < circleSize l.length := hsize ▸ hv
    have hlab := circleLabel_singleton (walls (K := K) l) (fun _ => ()) hv'
    have e : (order (K := K) l).vertex v = v := Nat.mod_eq_of_lt hv'
    simp only [CyclicOrder.wall, e]
    change ((circleLabel _ _ {v}).bind _) = _
    rw [hlab, circleVertexLabel]
    by_cases h : v / 3 < l.length ∧ v % 3 = 0
    · rw [dif_pos h, dif_pos h]
      simp only [Option.bind_some, dite_true, walls, Option.some.injEq]
      refine Prod.ext rfl ?_
      exact (congrArg Neg.neg (isTop_circleSphere_wall _ _ hv' h)).trans (neg_neg _)
    · rw [dif_neg h, dif_neg h]
      simp
  have hpre : ∀ k ≤ l.length, (order (K := K) l).wallsBefore (3 * k) =
      (l.drop (l.length - k)).reverse := by
    intro k hk
    induction k with
    | zero => simp [CyclicOrder.wallsBefore]
    | succ k ih =>
      have h0 := hw (3 * k) (by omega)
      have h1 := hw (3 * k + 1) (by omega)
      have h2 := hw (3 * k + 2) (by omega)
      rw [dif_pos ⟨by omega, by omega⟩] at h0
      rw [dif_neg fun h => by omega] at h1 h2
      have hd : l.drop (l.length - (k + 1)) =
          l[l.length - (k + 1)] :: l.drop (l.length - k) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2
        omega
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
      simp only [CyclicOrder.wallsBefore, List.range_succ, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, h0, h1, h2, List.append_nil]
      rw [hd, List.reverse_cons]
      refine congrArg₂ (· ++ ·) (ih (by omega)) ?_
      simp only [List.cons.injEq, and_true]
      congr 1
      simp only [Fin.val_rev]
      omega
  simp only [CyclicOrder.word]
  rw [show (order (K := K) l).size = 3 * l.length from hsize, hpre _ le_rfl]
  simp

/-- Data with one phase are read with the given words, the surfaces leading from the phase to
itself. -/
theorem exists_reading (w : K → List (S × ℤˣ)) (hw : ∀ k, w k ≠ []) :
    ∃ A : AdjacencyReading (data w), ∀ k, A.fold k = .inr (Cycle.ofList (w k)) := by
  have hc : ∀ k, ∃ a, Nonempty ((circle (K := K) (w k)).PictureIso middleSquare
      (circleMark (L := Labels S K) (fun _ : S => ()) (fun _ : S => ()) a (w k))
      fun q => [cubeOutward q, Pi.single 2 1]) := fun k => by
    obtain ⟨a, -, -, h⟩ := (order (K := K) (w k)).exists_chart (isColoured_order (w k))
    rw [word_order _ (hw k)] at h
    exact ⟨a, h⟩
  refine ⟨{
    source := fun _ => ()
    target := fun _ => ()
    fold := fun k => .inr (Cycle.ofList (w k))
    fold_chain := fun k c h => by
      obtain rfl := (Sum.inr.inj h).symm
      refine ⟨fun hn => hw k ((Cycle.coe_eq_nil _).1 hn), ?_⟩
      obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil (hw k)
      erw [hl, Cycle.chain_coe_cons, List.isChain_iff_getElem]
      exact fun i _ => rfl
    surface_sphere := fun _ => ⟨twoPointSphere () (), rfl,
      (isSignedPair_twoPointSphere _ _).nonempty_chart⟩
    line_sphere := fun k => ⟨circle (w k), rfl, (hc k).choose, w k,
      (if_neg (hw k)).symm, (hc k).choose_spec⟩ }, fun _ => rfl⟩

end DefectTQFT.OnePhase

end
