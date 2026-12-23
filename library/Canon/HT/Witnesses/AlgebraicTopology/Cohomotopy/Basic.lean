import Canon.AlgebraicTopology.Cohomotopy.Basic

namespace HT.Witnesses.AlgebraicTopology.Cohomotopy.Basic

open CategoryTheory Set Topology PointedTopCat.CWCat

/-- A discrete space is a CW complex (every point a `0`-cell). -/
@[instance_reducible]
noncomputable def discreteCWSpace (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    CWSpace T where
  toCWComplex := CWComplex.ofDiscreteTopology

/-- In the discrete CW structure the open `0`-cell of a point is that point. -/
theorem openCell_discrete (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    (i : RelCWComplex.cell (C := (univ : Set T)) (D := ∅) 0) :
    letI := discreteCWSpace T
    RelCWComplex.openCell (C := (univ : Set T)) 0 i = {(i : univ).1} := by
  let _ := discreteCWSpace T
  rw [RelCWComplex.openCell_zero_eq_singleton]
  rfl

/-- A point of a discrete CW complex lies in its own open `0`-cell. -/
theorem mem_openCell_discrete (T : Type) [TopologicalSpace T] [DiscreteTopology T] (t : T) :
    letI := discreteCWSpace T
    t ∈ RelCWComplex.openCell (C := (univ : Set T)) 0 (⟨t, trivial⟩ : (univ : Set T)) := by
  rw [openCell_discrete]
  rfl

/-- Every subset of a discrete CW complex is a subcomplex (its points as `0`-cells). -/
noncomputable def discreteSubcomplex (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    (S : Set T) :
    letI := discreteCWSpace T
    RelCWComplex.Subcomplex (univ : Set T) :=
  letI := discreteCWSpace T
  { carrier := S
    I := fun n ↦ match n with
      | 0 => {i | (i : univ).1 ∈ S}
      | _ + 1 => ∅
    closed' := isClosed_discrete S
    union' := by
      rw [empty_union]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, ⟨j, hj⟩, hx⟩
        match n, j, hj, hx with
        | 0, j, hj, hx =>
          rw [openCell_discrete, mem_singleton_iff] at hx
          rw [hx]; exact hj
        | _ + 1, _, hj, _ => exact hj.elim
      · intro hx
        exact ⟨0, ⟨(⟨x, trivial⟩ : (univ : Set T)), hx⟩, by
          rw [openCell_discrete]; rfl⟩ }

/-- A discrete based space `(T, t)` as a based CW complex. -/
noncomputable def discreteCW (T : Type) [TopologicalSpace T] [DiscreteTopology T] (t : T) :
    PointedTopCat.CWCat.{0} :=
  ⟨PointedTopCat.of T t, discreteCWSpace T, (⟨t, trivial⟩ : (univ : Set T)),
    mem_openCell_discrete T t⟩

/-- The underlying space of `discreteCW T t` is discrete. -/
instance (T : Type) [TopologicalSpace T] [DiscreteTopology T] (t : T) :
    DiscreteTopology (discreteCW T t).obj.right :=
  inferInstanceAs (DiscreteTopology T)

/-- The based map between discrete based CW complexes given by a basepoint-preserving function. -/
noncomputable def discreteHom {T U : Type} [TopologicalSpace T] [DiscreteTopology T]
    [TopologicalSpace U] [DiscreteTopology U] {t : T} {u : U} (f : T → U) (hf : f t = u) :
    discreteCW T t ⟶ discreteCW U u :=
  ObjectProperty.homMk (Under.homMk (TopCat.ofHom ⟨f, continuous_of_discreteTopology⟩)
    (by ext x; exact hf))

/-- `S⁰ ∨ S⁰`: three points `{0, 1, 2}`, based at `0`. -/
noncomputable abbrev wedgeS0 : PointedTopCat.CWCat.{0} := discreteCW (Fin 3) 0

/-- `S⁰`: two points `{0, 1}`, based at `0`. -/
noncomputable abbrev sphere0 : PointedTopCat.CWCat.{0} := discreteCW (Fin 2) 0

/-- The point. -/
noncomputable abbrev point : PointedTopCat.CWCat.{0} := discreteCW (Fin 1) 0

/-- The first wedge summand `S⁰ → S⁰ ∨ S⁰`, `0 ↦ 0`, `1 ↦ 1`. -/
noncomputable def inlS0 : sphere0 ⟶ wedgeS0 := discreteHom ![0, 1] rfl

/-- The second wedge summand `S⁰ → S⁰ ∨ S⁰`, `0 ↦ 0`, `1 ↦ 2`. -/
noncomputable def inrS0 : sphere0 ⟶ wedgeS0 := discreteHom ![0, 2] rfl

/-- The basepoint `pt → S⁰`. -/
noncomputable def basepointS0 : point ⟶ sphere0 := discreteHom ![0] rfl

/-- The wedge `S⁰ ∨ S⁰` is the union of its two summands `A = {0, 1}` and `B = {0, 2}`,
subcomplexes of the discrete CW structure, meeting in the basepoint: a Mayer–Vietoris square
(Hatcher §4.E, p. 449). -/
theorem isMayerVietorisSquare_wedgeS0 :
    IsMayerVietorisSquare inlS0 inrS0 basepointS0 basepointS0 where
  comm := by
    ext x
    change Fin 1 at x
    fin_cases x
    rfl
  isEmbedding_left := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    change Function.Injective (![0, 1] : Fin 2 → Fin 3)
    decide
  isEmbedding_right := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    change Function.Injective (![0, 2] : Fin 2 → Fin 3)
    decide
  isEmbedding_inter := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology ?_ (fun _ _ ↦ isClosed_discrete _)).isEmbedding
    intro x y _
    exact Subsingleton.elim (α := Fin 1) x y
  subcomplex := ⟨discreteCWSpace (Fin 3), discreteSubcomplex (Fin 3) {0, 1},
    discreteSubcomplex (Fin 3) {0, 2}, by
      change ({0, 1} : Set (Fin 3)) = range (![0, 1] : Fin 2 → Fin 3)
      ext x; fin_cases x <;> simp, by
      change ({0, 2} : Set (Fin 3)) = range (![0, 2] : Fin 2 → Fin 3)
      ext x; fin_cases x <;> simp⟩
  cover := by
    change range (![0, 1] : Fin 2 → Fin 3) ∪ range ![0, 2] = univ
    ext x; fin_cases x <;> simp
  inter := by
    change range ((![0, 1] : Fin 2 → Fin 3) ∘ (![0] : Fin 1 → Fin 2)) =
      range ![0, 1] ∩ range ![0, 2]
    ext x; fin_cases x <;> simp

end HT.Witnesses.AlgebraicTopology.Cohomotopy.Basic
