/-
Tests of the reading of defect data through their spheres.
-/
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.DefectTQFT.Gray.OnePhase
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleWordUnique
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsFold
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.FurtherTheory.DefectData.Determined
import Canon.Lemmas.FurtherTheory.GrayReadingRealise

/-!
All defect data have one reading, and any source, target and folding maps are read off some spheres.
The source and the target lie at the negative and at the positive point of the sphere of a surface,
and a line whose circle meets no surface is folded to its bulk. The readings of three surfaces
around a line, of the data of Reshetikhin–Turaev theory and of those of a group.

All combinatorial defect data arise from readings, and defect data determine them. The data of
readings of a single wall between two phases, of three walls around a line and of a line in one
phase, a cyclic word that no fold equals, the data of a finite group and those of the ribbon
lines coloured by the objects of a modular category.
-/

namespace DefectTQFT.GrayReadingSanity

open StratifiedComplex

section Spheres

variable {D : DefectData.{0} 3}

/-- A surface leads from the bulk at the negative point of its sphere to the bulk at the positive
one. -/
theorem exists_source_target (x : D.Label 2) {S : StratifiedComplex D.Label 3}
    (hS : Class.mk S = D.adjacency 2 x 1) {v w : ℕ} {a b : D.Label 3}
    (hv : S.label {v} = some ⟨3, a⟩ ∧ S.orient {v} = -1)
    (hw : S.label {w} = some ⟨3, b⟩ ∧ S.orient {w} = 1) :
    ∃ A : AdjacencyReading D, A.source x = a ∧ A.target x = b := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans (A.adjacency_surface x))
  have key : ∀ {u : ℕ} {c : D.Label 3}, S.label {u} = some ⟨3, c⟩ →
      ∃ u', (twoPointSphere (A.source x) (A.target x)).label {u'} = some ⟨3, c⟩ ∧
        (twoPointSphere (A.source x) (A.target x)).orient {u'} = S.orient {u} := by
    intro u c hu
    obtain ⟨y, hy⟩ := exists_support_eq (mem_faces.2 (by rw [hu]; rfl) : {u} ∈ S.faces)
    obtain ⟨u₁, u₂, h₁, -, -, h₂, h₃⟩ := e.exists_top_vertex y (by rw [labelAt, hy, hu]) rfl
    have h := eq_single_of_support_subset_singleton y hy.le
    obtain rfl : u₁ = u := by
      by_contra hne
      have := congrFun (h₁.symm.trans h) u₁
      simp [hne] at this
    exact ⟨u₂, h₂, h₃.symm⟩
  obtain ⟨v', hv₁, hv₂⟩ := key hv.1
  obtain ⟨w', hw₁, hw₂⟩ := key hw.1
  rw [hv.2] at hv₂
  rw [hw.2] at hw₂
  refine ⟨A, ?_, ?_⟩
  · simp only [twoPointSphere] at hv₁ hv₂
    split_ifs at hv₁ hv₂
    · simpa using hv₁
    all_goals simp at hv₂
  · simp only [twoPointSphere] at hw₁ hw₂
    split_ifs at hw₁ hw₂
    · simp at hw₂
    · simpa using hw₁

/-- A line whose circle lies in one bulk is folded to that bulk. -/
theorem exists_fold_bulk (X : D.Label 1) {S : StratifiedComplex D.Label 2}
    (hS : Class.mk S = D.adjacency 1 X 1) {u : D.Label 3}
    (hu : ∀ s y, S.label s = some y → y = ⟨3, u⟩) :
    ∃ A : AdjacencyReading D, A.fold X = .inl u := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  obtain ⟨S', hS', a, l, hf, ⟨φ⟩⟩ := A.line_sphere X
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS'.trans hS.symm)
  have key : ∀ q : middleSquare, (circleMark A.source A.target a l q.1).stratum = ⟨3, u⟩ :=
    fun q => by
      have h := φ.labelAt_eq (φ.toHomeomorph.symm q)
      rw [← e.labelAt_eq, Homeomorph.apply_symm_apply] at h
      exact hu _ _ h
  have hl : l = [] := by
    by_contra hl
    have hk := List.length_pos_of_ne_nil hl
    have h := key ⟨_, squareLoop_mem_middleSquare (slot_mem hk).1.le
      (by linarith [(slot_mem hk).2])⟩
    rw [circleMark_slot hk] at h
    exact absurd (congrArg Sigma.fst h) (by decide : (2 : Fin 4) ≠ 3)
  subst hl
  have h := key ⟨_, squareLoop_mem_middleSquare le_rfl (by norm_num)⟩
  simp only [circleMark, stackMark, evenlySpaced, bulkAfter, Mark.stratum, List.length_nil,
    List.zipIdx_nil, List.map_nil, List.find?_nil, List.countP_nil, ite_self] at h
  rw [← eq_of_heq (Sigma.mk.inj h).2]
  exact ⟨A, hf⟩

end Spheres

/-- Three surfaces around a line. The circle of the line has nine vertices, numbered along its
orientation, and meets the surfaces `0`, `1` and `2` at the vertices `0`, `3` and `6`, which are
positive, negative and positive; it runs through the bulk `i` after the surface `i`. The line is
folded to the three surfaces against the orientation of the circle, with the opposite signs. -/
theorem exists_reading_threeWalls :
    ∃ (S : StratifiedComplex ThreeWalls.Labels 2) (A : AdjacencyReading ThreeWalls.data),
      Class.mk S = ThreeWalls.data.adjacency 1 () 1 ∧
      (∀ s, s ∈ S.faces ↔ ∃ i < 9, s = {i} ∨ s = {i, (i + 1) % 9}) ∧
      (∀ i : Fin 3, S.label {3 * (i : ℕ)} = some ⟨2, i⟩ ∧
        S.label {3 * (i : ℕ), 3 * (i : ℕ) + 1} = some ⟨3, i⟩ ∧
        S.orient {3 * (i : ℕ), 3 * (i : ℕ) + 1} = 1) ∧
      S.orient {0} = 1 ∧ S.orient {3} = -1 ∧ S.orient {6} = 1 ∧
      A.source = (![2, 1, 1] : Fin 3 → Fin 3) ∧ A.target = (![0, 0, 2] : Fin 3 → Fin 3) ∧
      A.fold () = .inr (Cycle.ofList [((2 : Fin 3), -1), ((1 : Fin 3), 1), ((0 : Fin 3), -1)]) := by
  obtain ⟨A, hs, ht, hf⟩ := ThreeWalls.exists_reading
  refine ⟨circleSphere ThreeWalls.walls ThreeWalls.phases, A, rfl, fun s => ?_, fun i => ?_,
    ThreeWalls.orient_point 0, ThreeWalls.orient_point 1, ThreeWalls.orient_point 2, hs, ht, hf⟩
  · exact isSome_circleLabel _ _ s
  · have h9 : circleSize 3 = 9 := rfl
    have hi := i.isLt
    have hlt : 3 * (i : ℕ) < circleSize 3 := by omega
    have h1 := circleLabel_singleton ThreeWalls.walls ThreeWalls.phases hlt
    have h2 := circleLabel_edge ThreeWalls.walls ThreeWalls.phases hlt
    have h3 := orient_circleSphere_edge ThreeWalls.walls ThreeWalls.phases hlt
    have hm : (3 * (i : ℕ) + 1) % circleSize 3 = 3 * i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h2 h3
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans (if_pos (Nat.lt_succ_self _))⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

/-- No reading meets the three surfaces along the left-handed loop. -/
theorem threeWalls_not_backwards (A : AdjacencyReading ThreeWalls.data) :
    A.fold () ≠ .inr (Cycle.ofList [((0 : Fin 3), 1), ((1 : Fin 3), -1), ((2 : Fin 3), 1)]) := by
  obtain ⟨B, -, -, hB⟩ := ThreeWalls.exists_reading
  intro h
  have hr := Cycle.coe_eq_coe.1 (Sum.inr.inj ((hB.symm.trans (B.fold_eq A ())).trans h))
  exact absurd (hr.perm.mem_iff.1 (List.mem_cons_self ..)) (by decide : ((2 : Fin 3), (-1 : ℤˣ)) ∉
    [((0 : Fin 3), (1 : ℤˣ)), ((1 : Fin 3), -1), ((2 : Fin 3), 1)])

/-- Defect data have exactly one reading, so source, target and folding maps are defined by the
adjacency maps. -/
theorem existsUnique_reading (D : DefectData.{0} 3) :
    ∃ A : AdjacencyReading D, ∀ B : AdjacencyReading D, B = A := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  refine ⟨A, fun B => ?_⟩
  have h := fun x => FurtherTheory.GrayRealise.twoPointSphere_inj
    ((B.adjacency_surface x).symm.trans (A.adjacency_surface x))
  have hs : B.source = A.source := funext fun x => (h x).1
  have ht : B.target = A.target := funext fun x => (h x).2
  have hf : B.fold = A.fold := funext (B.fold_eq A)
  cases A
  cases B
  cases hs
  cases ht
  cases hf
  rfl

universe w

/-- On given labels the source, target and folding maps determine the spheres of both signs
around surfaces and lines. -/
theorem adjacency_determined {D : DefectData.{w} 3}
    {adj : ∀ i : Fin 3, D.Label i.castSucc → ℤˣ → Class D.Label (i + 1)}
    {hn : ∀ i x, adj i x (-1) = (adj i x 1).reverse}
    {hs : ∀ i x ε, ∃ S, Class.mk S = adj i x ε ∧ IsDefectSphere adj (i := i) S}
    (A : AdjacencyReading D) (B : AdjacencyReading ⟨D.Label, adj, hn, hs⟩)
    (hsrc : A.source = B.source) (htgt : A.target = B.target) (hfold : A.fold = B.fold) :
    (∀ x ε, D.adjacency 2 x ε = adj 2 x ε) ∧ ∀ X ε, D.adjacency 1 X ε = adj 1 X ε :=
  ⟨FurtherTheory.AdjacencyReading.adjacency_surface_eq A B hsrc htgt,
    FurtherTheory.AdjacencyReading.adjacency_line_eq A B hsrc htgt hfold⟩

/-- Any three sets with source, target and folding maps, subject to composability around every
line, are the labels and the reading of some defect data. -/
theorem exists_reading_of_free (F : DefectData₃.{w}) :
    ∃ (D : DefectData.{w} 3) (A : AdjacencyReading D),
      F = ⟨D.Label 3, D.Label 2, D.Label 1, A.source, A.target, A.fold, A.fold_chain⟩ :=
  ⟨_, FurtherTheory.GrayRealise.reading F, rfl⟩

/-- The data of the Reshetikhin–Turaev theory of a modular category with the objects `Obj`: one
bulk, one surface, and a line for each object and each cyclic word with one positive letter. -/
def modularData (Obj : Type) : DefectData₃.{0} where
  D3 := Unit
  D2 := Unit
  D1 := Obj × {c : Cycle (Unit × ℤˣ) // c.toMultiset.count ((), 1) = 1}
  source := id
  target := id
  fold p := .inr p.2.1
  fold_chain p _ h := by
    obtain rfl := Sum.inr.inj h
    exact ⟨fun h0 => by simpa [h0] using p.2.2, Cycle.chain_of_pairwise fun _ _ _ _ => rfl⟩

/-- The data of Reshetikhin–Turaev theory are read off spheres. -/
theorem exists_reading_modular (Obj : Type) :
    ∃ (D : DefectData.{0} 3) (A : AdjacencyReading D), A.data = modularData Obj :=
  ⟨_, FurtherTheory.GrayRealise.reading (modularData Obj), rfl⟩

/-- The data of a group: one bulk, a surface for each element, and as lines the cyclic words with
product one. -/
def groupData (G : Type) [Group G] : DefectData₃.{0} where
  D3 := Unit
  D2 := G
  D1 := {c : Cycle (G × ℤˣ) // ∃ l ≠ [], c = Cycle.ofList l ∧
    (l.map fun p => p.1 ^ (p.2 : ℤ)).prod = 1}
  source _ := ()
  target _ := ()
  fold c := .inr c.1
  fold_chain c _ h := by
    obtain rfl := Sum.inr.inj h
    obtain ⟨l, hl, hc, -⟩ := c.2
    exact ⟨fun h0 => hl ((Cycle.coe_eq_nil l).1 (hc.symm.trans h0)),
      Cycle.chain_of_pairwise fun _ _ _ _ => rfl⟩

/-- The data of a group are read off spheres. -/
theorem exists_reading_group (G : Type) [Group G] :
    ∃ (D : DefectData.{0} 3) (A : AdjacencyReading D), A.data = groupData G :=
  ⟨_, FurtherTheory.GrayRealise.reading (groupData G), rfl⟩

end DefectTQFT.GrayReadingSanity

noncomputable section

namespace DefectTQFT.GrayReadingDataSanity

open SingleWall (wall exists_reading)

/-- In the data formed by a reading of the wall a positive letter leads from `false` to `true`
and a negative one back, and there are no lines. -/
theorem exists_data_wall :
    ∃ A : AdjacencyReading wall, A.data.D3 = Bool ∧ IsEmpty A.data.D1 ∧
      DefectData₃.signedEnd A.data.source A.data.target ((), 1) = false ∧
      DefectData₃.signedEnd A.data.source A.data.target ((), -1) = true := by
  obtain ⟨A, hs, ht⟩ := exists_reading
  exact ⟨A, rfl, ⟨fun x => (x : Empty).elim⟩, by
    simpa [DefectData₃.signedEnd, AdjacencyReading.data] using hs, by
    simpa [DefectData₃.signedEnd, AdjacencyReading.data] using ht⟩

/-- The pair of points around a surface has the source of the data at its negative point and
the target at its positive one. -/
theorem data_surface_sphere {D : DefectData.{0} 3} (A : AdjacencyReading D) (x : D.Label 2) :
    D.adjacency 2 x 1 =
      StratifiedComplex.Class.mk (twoPointSphere (A.data.source x) (A.data.target x)) :=
  A.adjacency_surface x

/-- Any three sets with source, target and folding maps, subject to composability around every
line, are the data of a reading of some defect data: no set, map or value is excluded. -/
theorem exists_data_eq (E : DefectData₃.{0}) :
    ∃ (D : DefectData.{0} 3) (A : AdjacencyReading D), A.data = E :=
  ⟨_, FurtherTheory.GrayRealise.reading E, FurtherTheory.GrayRealise.reading_data E⟩

/-- Defect data determine the combinatorial data: they have a reading, and all readings give
the same. -/
theorem existsUnique_data (D : DefectData.{0} 3) :
    ∃! E : DefectData₃.{0}, ∃ A : AdjacencyReading D, A.data = E := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  refine ⟨A.data, ⟨A, rfl⟩, ?_⟩
  rintro E ⟨B, rfl⟩
  exact FurtherTheory.GrayRealise.data_eq B A

open ThreeWalls (letters)

/-- The data read off three walls around a line: the sides of the walls, and the line folded to the
three of them along the right-handed loop. -/
theorem exists_data_threeWalls :
    ∃ A : AdjacencyReading ThreeWalls.data,
      A.data.source = (![2, 1, 1] : Fin 3 → Fin 3) ∧
      A.data.target = (![0, 0, 2] : Fin 3 → Fin 3) ∧
      A.data.fold () =
        .inr (Cycle.ofList [((2 : Fin 3), -1), ((1 : Fin 3), 1), ((0 : Fin 3), -1)]) :=
  ThreeWalls.exists_reading

/-- In the data read off three walls around a line, the line is folded to the three of them along
the right-handed loop, and their sides follow one another there. -/
theorem exists_data_fold_threeWalls :
    ∃ A : AdjacencyReading ThreeWalls.data, A.data.fold () = .inr (Cycle.ofList letters) ∧
      (Cycle.ofList letters).Chain fun a b =>
        DefectData₃.signedEnd A.data.source A.data.target b =
          DefectData₃.signedEnd A.data.target A.data.source a := by
  obtain ⟨A, -, -, hA⟩ := ThreeWalls.exists_reading
  exact ⟨A, hA, (A.data.fold_chain () _ hA).2⟩

/-- Every reading of the three walls has data with this fold. -/
theorem data_fold_threeWalls (A : AdjacencyReading ThreeWalls.data) :
    A.data.fold () = .inr (Cycle.ofList letters) := by
  obtain ⟨B, -, -, hB⟩ := ThreeWalls.exists_reading
  exact (A.fold_eq B ()).trans hB

/-- No line of the data is folded to a surface with different sides met twice in the same
direction, although the two letters start at the same bulk: behind the first lies the target of the
surface, not its source. -/
theorem data_fold_ne_unchained {D : DefectData.{0} 3} (A : AdjacencyReading D) (X : D.Label 1)
    (x : D.Label 2) (hx : A.source x ≠ A.target x) :
    A.data.fold X ≠ .inr (Cycle.ofList [(x, 1), (x, 1)]) ∧
      (Cycle.ofList [(x, (1 : ℤˣ)), (x, 1)]).Chain fun a b =>
        DefectData₃.signedEnd A.source A.target b =
          DefectData₃.signedEnd A.source A.target a := by
  refine ⟨fun h => hx ?_, ?_⟩
  · have hc := (A.data.fold_chain X _ h).2
    erw [Cycle.chain_coe_cons] at hc
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hc
    simpa [DefectData₃.signedEnd, AdjacencyReading.data] using hc.1
  · rw [Cycle.chain_coe_cons]
    simp

/-- A line without walls is folded to the phase around it, not to a word. -/
theorem data_fold_singleLine (A : AdjacencyReading SingleLine.line) :
    A.data.fold () = .inl () := by
  obtain ⟨S, -, a, l, hf, -⟩ := A.line_sphere ()
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => (x.1 : Empty).elim
  exact hf.trans (if_pos rfl)

section Group

variable (G : Type) [Group G]

/-- A cyclic word of signed group elements with product one. -/
def IsFlat (c : Cycle (G × ℤˣ)) : Prop :=
  ∃ l : List (G × ℤˣ), l ≠ [] ∧ c = ↑l ∧ (l.map fun p => p.1 ^ (p.2 : ℤ)).prod = 1

/-- The lines of the data of a group: the flat cyclic words. -/
abbrev FlatWord : Type := {c : Cycle (G × ℤˣ) // IsFlat G c}

/-- The defect data of a group used for Turaev–Viro theories: one phase, the surfaces are the
elements, the lines the flat cyclic words. -/
def groupData : DefectData.{0} 3 :=
  OnePhase.data (S := G) fun c : FlatWord G => c.2.choose

/-- The data read off the spheres of a group's data are the source's: one bulk, the elements,
the flat words, and the identity as folding map. -/
theorem exists_data_group :
    ∃ A : AdjacencyReading (groupData G),
      A.data.D3 = Unit ∧ A.data.D2 = G ∧ A.data.D1 = FlatWord G ∧
        ∀ c : FlatWord G, A.data.fold c = .inr c.1 := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading (fun c : FlatWord G => c.2.choose)
    fun c => c.2.choose_spec.1
  exact ⟨A, rfl, rfl, rfl, fun c => (hA c).trans (congrArg Sum.inr c.2.choose_spec.2.1.symm)⟩

/-- Every reading of a group's data folds a line to its word, so no line goes to the bulk. -/
theorem data_fold_group (A : AdjacencyReading (groupData G)) (c : FlatWord G) :
    A.data.fold c = .inr c.1 := by
  obtain ⟨B, -, -, -, hB⟩ := exists_data_group G
  exact (A.fold_eq B c).trans (hB c)

end Group

section Ribbon

variable (Obj : Type)

/-- The configurations of wings around a ribbon: one positive wing and `n` negative ones. -/
def wings (n : ℕ) : List (Unit × ℤˣ) :=
  ((), 1) :: List.replicate n ((), -1)

/-- The lines of the data of a modular category with the objects `Obj`: an object and the
number of negative wings of its ribbon. -/
abbrev RibbonLine : Type := Obj × ℕ

/-- The defect data of Reshetikhin–Turaev theory as a defect theory: one phase, one surface. -/
def ribbonData : DefectData.{0} 3 :=
  OnePhase.data (S := Unit) fun p : RibbonLine Obj => wings p.2

/-- The data read off the spheres of the data of a modular category: one bulk, one surface, and a
line folded to its wings, forgetting the object. -/
theorem exists_data_ribbon :
    ∃ A : AdjacencyReading (ribbonData Obj), A.data.D3 = Unit ∧ A.data.D2 = Unit ∧
      A.data.D1 = RibbonLine Obj ∧ ∀ p, A.data.fold p = .inr (Cycle.ofList (wings p.2)) := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading (fun p : RibbonLine Obj => wings p.2)
    fun p => List.cons_ne_nil _ _
  exact ⟨A, rfl, rfl, rfl, hA⟩

/-- Every reading of the data of a modular category has one bulk and one surface, and folds a
line to its wings, forgetting the object. -/
theorem data_ribbon (A : AdjacencyReading (ribbonData Obj)) :
    A.data.D3 = Unit ∧ A.data.D2 = Unit ∧ A.data.D1 = RibbonLine Obj ∧
      ∀ p, A.data.fold p = .inr (Cycle.ofList (wings p.2)) := by
  obtain ⟨B, -, -, -, hB⟩ := exists_data_ribbon Obj
  exact ⟨rfl, rfl, rfl, fun p => (A.fold_eq B p).trans (hB p)⟩

/-- The number of positive letters of a cyclic word. -/
def positives (c : Cycle (Unit × ℤˣ)) : ℕ :=
  Multiset.countP (fun w => w.2 = 1) c.toMultiset

/-- Positive letters are counted on any listing. -/
theorem positives_coe (l : List (Unit × ℤˣ)) :
    positives (Cycle.ofList l) = l.countP fun w => decide (w.2 = 1) := by
  simp [positives]

/-- The wings of a ribbon have one positive letter. -/
theorem positives_wings (n : ℕ) : positives (Cycle.ofList (wings n)) = 1 := by
  rw [positives_coe, wings, List.countP_cons_of_pos (by simp),
    List.countP_eq_zero.2 fun w hw => by simp [List.eq_of_mem_replicate hw]]

/-- The folds of these lines are exactly the cyclic words with a single positive letter. -/
theorem mem_range_data_fold_ribbon [Nonempty Obj] (A : AdjacencyReading (ribbonData Obj))
    (c : Cycle (Unit × ℤˣ)) : .inr c ∈ Set.range A.data.fold ↔ positives c = 1 := by
  obtain ⟨-, -, -, hA⟩ := data_ribbon Obj A
  constructor
  · rintro ⟨p, hp⟩
    obtain rfl := Sum.inr.inj ((hA p).symm.trans hp)
    exact positives_wings _
  · induction c using Cycle.induction_on with
    | nil => simp [positives]
    | cons y m _ =>
      intro h
      have h1 : (y :: m).countP (fun w => decide (w.2 = 1)) = 1 := (positives_coe _).symm.trans h
      obtain ⟨w₀, hw₀, hp⟩ := List.countP_pos_iff.1 (lt_of_lt_of_eq Nat.one_pos h1.symm)
      obtain ⟨u, v, huv⟩ := List.append_of_mem hw₀
      obtain rfl : w₀ = ((), 1) := Prod.ext rfl (of_decide_eq_true hp)
      have hrest : ∀ w ∈ v ++ u, w = (((), -1) : Unit × ℤˣ) := fun w hw => by
        refine Prod.ext rfl ((Int.units_eq_one_or w.2).resolve_left fun hw1 => ?_)
        have hpos : 0 < (v ++ u).countP (fun w => decide (w.2 = 1)) :=
          List.countP_pos_iff.2 ⟨w, hw, decide_eq_true hw1⟩
        rw [huv] at h1
        rw [List.countP_append, List.countP_cons_of_pos (by simp)] at h1
        rw [List.countP_append] at hpos
        omega
      refine ⟨(Classical.arbitrary Obj, (v ++ u).length), (hA _).trans (congrArg Sum.inr ?_)⟩
      refine Cycle.coe_eq_coe.2 ?_
      unfold wings
      rw [← List.eq_replicate_of_mem hrest, huv]
      exact List.isRotated_append (l := ((), 1) :: v) (l' := u)

/-- A number of negative wings is the same as such a cyclic word, so the lines are the pairs of an
object and a word. -/
theorem wings_injective : Function.Injective fun n => Cycle.ofList (wings n) := by
  intro n m h
  simpa [wings] using (Cycle.coe_eq_coe.1 h).perm.length_eq

/-- No line of these data is detached from the surface, and none has two positive wings. -/
theorem not_mem_range_data_fold_ribbon (A : AdjacencyReading (ribbonData Obj)) :
    (∀ p, A.data.fold p ≠ .inl ()) ∧
      ∀ p, A.data.fold p ≠ .inr (Cycle.ofList [((), (1 : ℤˣ)), ((), 1)]) := by
  obtain ⟨-, -, -, hA⟩ := data_ribbon Obj A
  constructor <;> intro p h <;> have h' := (hA p).symm.trans h
  · cases h'
  · have h12 : (1 : ℕ) = 2 := (positives_wings p.2).symm.trans
      ((congrArg positives (Sum.inr.inj h')).trans (positives_coe _))
    omega

/-- Lines with different objects and the same wings stay different lines with one fold. -/
theorem data_fold_ribbon_not_injective (A : AdjacencyReading (ribbonData Bool)) :
    A.data.fold (false, 0) = A.data.fold (true, 0) :=
  ((data_ribbon Bool A).2.2.2 (false, 0)).trans ((data_ribbon Bool A).2.2.2 (true, 0)).symm

end Ribbon

end DefectTQFT.GrayReadingDataSanity

end
