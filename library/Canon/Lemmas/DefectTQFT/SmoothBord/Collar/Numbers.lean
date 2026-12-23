/-
Numbers for the vertices of a complex with a prism over one end.
-/
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# Numbers for a complex with a prism over one end

A prism over one end of a triangulated bordism has two copies of each vertex of that end, one of
them in the bordism. With two consecutive numbers for each vertex of the bordism, one on each of two
levels, the numbers increase on each simplex of the prism.

## Main definitions

* `TriangulationB.levelNumber`: the numbers.
* `TriangulationB.baseNumber`: the vertex with a given number.
* `TriangulationB.prismNumber`: the numbers of the vertices of the prism.
* `TriangulationB.endNumber`: numbers of the vertices of the bordism alone, the end on one level and
  the other vertices on the other.
-/

open Function Set

namespace TriangulationB

variable {n N : ℕ}

/-- The number of the copy of the vertex `r` on the level `b`: the copies of a vertex come one after
the other. -/
def levelNumber (r : Fin N) (b : Fin 2) : Fin (2 * N) := ⟨2 * r + b, by omega⟩

theorem levelNumber_inj {r r' : Fin N} {b b' : Fin 2} :
    levelNumber r b = levelNumber r' b' ↔ r = r' ∧ b = b' := by
  simp only [levelNumber, Fin.ext_iff]
  omega

theorem levelNumber_lt {r r' : Fin N} {b b' : Fin 2} (h : r ≤ r') (hb : r = r' → b < b') :
    levelNumber r b < levelNumber r' b' := by
  simp only [levelNumber, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
  omega

theorem strictMono_levelNumber (b : Fin N → Fin 2) : StrictMono fun r => levelNumber r (b r) :=
  fun _ _ h => levelNumber_lt h.le fun h' => absurd h' h.ne

/-- The vertex with a given number. -/
def baseNumber (i : Fin (2 * N)) : Fin N := ⟨i / 2, by omega⟩

theorem baseNumber_levelNumber (r : Fin N) (b : Fin 2) : baseNumber (levelNumber r b) = r := by
  simp only [baseNumber, levelNumber, Fin.ext_iff]
  omega

/-- The numbers of the vertices of the prism over an end with the vertices `ι`. -/
def prismNumber (ι : Fin n → Fin N) (k : Fin (n + n)) : Fin (2 * N) :=
  Fin.addCases (motive := fun _ => Fin (2 * N)) (fun a => levelNumber (ι a) 0)
    (fun a => levelNumber (ι a) 1) k

theorem prismNumber_castAdd (ι : Fin n → Fin N) (a : Fin n) :
    prismNumber ι (Fin.castAdd n a) = levelNumber (ι a) 0 :=
  Fin.addCases_left a

theorem prismNumber_natAdd (ι : Fin n → Fin N) (a : Fin n) :
    prismNumber ι (Fin.natAdd n a) = levelNumber (ι a) 1 :=
  Fin.addCases_right a

theorem baseNumber_prismNumber (ι : Fin n → Fin N) (k : Fin (n + n)) :
    baseNumber (prismNumber ι k) = ι (prismProj n k) := by
  induction k using Fin.addCases <;> simp only [prismNumber_castAdd, prismNumber_natAdd,
    prismProj_castAdd, prismProj_natAdd, baseNumber_levelNumber]

theorem injective_prismNumber {ι : Fin n → Fin N} (hι : Injective ι) :
    Injective (prismNumber ι) := fun k k' h => by
  induction k using Fin.addCases <;> induction k' using Fin.addCases <;>
    simp only [prismNumber_castAdd, prismNumber_natAdd, levelNumber_inj, hι.eq_iff, zero_ne_one,
      one_ne_zero, and_false, and_true] at h <;> rw [h]

/-- The numbers increase on each simplex of the prism. -/
theorem strictMonoOn_prismNumber {X : Type*} [TopologicalSpace X] {S : TriangulationB X}
    {ι : Fin S.numVertices → Fin N} (hι : StrictMono ι)
    {c : Finset (Fin (S.numVertices + S.numVertices))} (hc : c ∈ S.prismFaces) :
    StrictMonoOn (prismNumber ι) c := fun k hk k' hk' h => by
  induction k using Fin.addCases <;> induction k' using Fin.addCases <;>
    simp only [prismNumber_castAdd, prismNumber_natAdd]
  · exact strictMono_levelNumber (fun _ => 0) (hι (Fin.lt_def.2 h))
  · exact levelNumber_lt (hι.monotone (hc.2 _ _ hk' hk)) fun _ => Fin.zero_lt_one
  · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  · exact strictMono_levelNumber (fun _ => 1) (hι (Nat.add_lt_add_iff_left.1 (Fin.lt_def.1 h)))

/-- On a simplex of the prism the vertices of the bottom come before those of the top. -/
theorem le_of_prismNumber_eq {X : Type*} [TopologicalSpace X] {S : TriangulationB X}
    {ι : Fin S.numVertices → Fin N} (hι : Monotone ι)
    {c : Finset (Fin (S.numVertices + S.numVertices))} (hc : c ∈ S.prismFaces)
    {k k' : Fin (S.numVertices + S.numVertices)} (hk : k ∈ c) (hk' : k' ∈ c) {r r' : Fin N}
    (h : prismNumber ι k = levelNumber r 0) (h' : prismNumber ι k' = levelNumber r' 1) :
    r ≤ r' := by
  induction k using Fin.addCases <;> induction k' using Fin.addCases <;>
    simp only [prismNumber_castAdd, prismNumber_natAdd, levelNumber_inj, zero_ne_one, one_ne_zero,
      and_false, and_true] at h h'
  subst h h'
  exact hι (hc.2 _ _ hk' hk)

open scoped Classical in
/-- The numbers that put the vertices `ι` of an end on the level `b` and the other vertices on the
other level. -/
noncomputable def endNumber (ι : Fin n → Fin N) (b : Fin 2) (r : Fin N) : Fin (2 * N) :=
  levelNumber r (if r ∈ range ι then b else 1 - b)

theorem baseNumber_endNumber (ι : Fin n → Fin N) (b : Fin 2) (r : Fin N) :
    baseNumber (endNumber ι b r) = r :=
  baseNumber_levelNumber r _

theorem endNumber_apply (ι : Fin n → Fin N) (b : Fin 2) (a : Fin n) :
    endNumber ι b (ι a) = levelNumber (ι a) b := by
  rw [endNumber, if_pos (mem_range_self a)]

theorem endNumber_of_notMem {ι : Fin n → Fin N} (b : Fin 2) {r : Fin N} (h : r ∉ range ι) :
    endNumber ι b r = levelNumber r (1 - b) := by
  rw [endNumber, if_neg h]

theorem strictMono_endNumber (ι : Fin n → Fin N) (b : Fin 2) : StrictMono (endNumber ι b) :=
  strictMono_levelNumber _

end TriangulationB
