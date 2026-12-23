import Canon.Bordism.Higher.Bord
import Canon.Bordism.Higher.BordGamma.Sanity
import Canon.Lemmas.Bordism.Higher.EmptyComponent
import Canon.Lemmas.Bordism.Higher.PBordNotKan
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.PointCompletion

/-!
# Tests for the `(∞, n)`-category of bordisms

A bordism category is a completion of a replacement of the space of bordisms, given with the
composite map from the space of bordisms. For `n ≥ 1` that one exists is the theorem of the
source that the space of bordisms, with its levels replaced by Kan complexes, is an `n`-fold
Segal space, with the existence of completions; it is not proved here, and the tests for all
`n` say what every bordism category is like.

* Why the levels are replaced: for `n ≥ 1` the space of bordisms is not an `n`-fold Segal space
  with Kan complexes as levels and has no completion itself, while it always maps to a space
  with Kan complexes as levels by weak homotopy equivalences. A completion of such a replacement
  is a bordism category, and so would be a completion of the space of bordisms itself.
* It is a complete `n`-fold Segal space, an `(∞, n)`-category; it has the objects of the space
  of bordisms up to equivalence; the empty bordism is one of its objects; two bordism categories
  are joined by a zigzag of equivalences through the space of bordisms.
* The value at `⟨1⟩` of a symmetric monoidal bordism category is a bordism category.
* For `n = 0` the space of bordisms is the space of finite sets of points of `ℝ^∞`. Then the
  map of a bordism category is a completion map, a bordism category exists and is unique up to
  weak homotopy equivalence: a Kan complex that receives the space of finite sets of points by a
  weak homotopy equivalence. Its path components are those of the space of finite sets of
  points, and the empty set and the point lie in different ones: it is not weakly contractible.
* Non-examples for `n = 0`: the point, which is complete and receives the space of bordisms, and
  the cylinder on the space of bordisms, which receives it by a Dwyer–Kan equivalence and is
  not complete. For every `n`, a constant space without a vertex; for `n ≥ 1`, the space of
  bordisms itself.
-/

namespace HigherBord

namespace BordSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

variable {n : ℕ}

/-! ### Replacement and completion -/

/-- For `n ≥ 1` the space of bordisms is not an `n`-fold Segal space whose levels are Kan
complexes, so it has no completion itself: its levels with two intervals in a direction are not
Kan complexes. -/
theorem not_exists_isCompletion_pBord (n : ℕ) :
    ¬ IsNFoldSegal (PBord (n + 1) (n + 1)) ∧
      ¬ ∃ (C : NUpleSimplicialSpace.{0} (n + 1)) (i : PBord (n + 1) (n + 1) ⟶ C),
        IsCompletion i :=
  ⟨PBord.not_isNFoldSegal (n + 1) n, fun ⟨_, _, h⟩ => PBord.not_isNFoldSegal (n + 1) n h.1⟩

/-- The space of bordisms always has a replacement: a space all of whose levels are Kan
complexes, with a map from the space of bordisms that is a weak homotopy equivalence at every
level. -/
theorem exists_isWeakEquivalence_kanComplex (n : ℕ) :
    ∃ (P : NUpleSimplicialSpace.{0} n) (j : PBord n n ⟶ P),
      (∀ K, IsWeakEquivalence (j.app K)) ∧ ∀ K, SSet.KanComplex (P.obj K) :=
  exists_isWeakEquivalence_app_kanComplex (PBord n n)

/-- A bordism category exists exactly when some replacement of the space of bordisms has a
completion. -/
theorem nonempty_iff :
    Nonempty (Bord n) ↔
      ∃ (P C : NUpleSimplicialSpace.{0} n) (j : PBord n n ⟶ P) (c : P ⟶ C),
        (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c :=
  ⟨fun ⟨B⟩ => let ⟨P, j, c, _, hj, hc⟩ := B.isCompletion
    ⟨P, B.obj, j, c, hj, hc⟩,
    fun ⟨P, C, j, c, hj, hc⟩ => ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩⟩⟩

/-- A completion of the space of bordisms itself, where there is one, is a bordism category: the
space of bordisms is its own replacement. -/
theorem exists_eq_of_isCompletion {C : NUpleSimplicialSpace.{0} n} (i : PBord n n ⟶ C)
    (h : IsCompletion i) :
    ∃ B : Bord n, (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} n, PBord n n ⟶ C) = ⟨C, i⟩ :=
  ⟨⟨C, i, PBord n n, 𝟙 _, i, Category.id_comp i, fun _ => isWeakEquivalence_id _, h⟩, rfl⟩

/-! ### The bordism category is an `(∞, n)`-category with the objects of bordisms -/

/-- The bordism category is a complete `n`-fold Segal space: an `(∞, n)`-category. -/
theorem isCompleteNFoldSegal_obj (B : Bord n) : IsCompleteNFoldSegal B.obj := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact hc.2.1

/-- The image of the empty bordism is an object of the bordism category. -/
theorem nonempty_obj (B : Bord n) : Nonempty B.obj.Obj :=
  ⟨objMap B.incl (PBord.emptyVertex n n _)⟩

/-- The classes of objects of the bordism category up to equivalence are all classes of
bordisms, for every `n`: a completion map reaches every class, and a weak homotopy equivalence
of the spaces of objects reaches every path component. -/
theorem surjective_quot_map (B : Bord n) :
    Function.Surjective (Quot.map (objMap B.incl) fun _ _ h => IsEquivalentObj.map B.incl h) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  intro q
  obtain ⟨p, rfl⟩ := hc.2.2.surjective_quot_map q
  induction p using Quot.ind with | _ x' => ?_
  obtain ⟨a, ha⟩ := (hj (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Quot.mk _ x, ?_⟩
  have h1 : Quot.mk (IsEquivalentObj P) (objMap j x) = Quot.mk _ x' :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj P) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  exact congrArg (Quot.map (objMap c) fun _ _ h => IsEquivalentObj.map c h) h1

/-- Every object of the bordism category is equivalent to the image of a bordism. -/
theorem exists_isEquivalentObj (B : Bord (n + 1)) (y : B.obj.Obj) :
    ∃ x : NUpleSimplicialSpace.Obj (PBord (n + 1) (n + 1)),
      IsEquivalentObj B.obj (objMap B.incl x) y := by
  have hB := isCompleteNFoldSegal_obj B
  obtain ⟨q, hq⟩ := surjective_quot_map B (Quot.mk _ y)
  induction q using Quot.ind with | _ x => ?_
  refine ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 ?_⟩
  exact congrArg (Quot.lift SSet.π₀.mk
    fun _ _ h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).1 h) hq

/-- Two bordism categories are joined by a zigzag through the space of bordisms: it maps by
weak homotopy equivalences at every level to two `n`-fold Segal spaces, each of which maps to
one of the two by a Dwyer–Kan equivalence. So the bordism category is fixed up to
equivalence. -/
theorem exists_zigzag_isDwyerKanEquivalence (B B' : Bord n) :
    ∃ (X X' : NUpleSimplicialSpace.{0} n) (j : PBord n n ⟶ X) (j' : PBord n n ⟶ X')
      (f : X ⟶ B.obj) (f' : X' ⟶ B'.obj),
      j ≫ f = B.incl ∧ j' ≫ f' = B'.incl ∧
        (∀ K, IsWeakEquivalence (j.app K)) ∧ (∀ K, IsWeakEquivalence (j'.app K)) ∧
        IsNFoldSegal X ∧ IsNFoldSegal X' ∧ IsDwyerKanEquivalence f ∧
        IsDwyerKanEquivalence f' := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact ⟨_, _, j, j', c, c', rfl, rfl, hj, hj', hc.1, hc'.1, hc.2.2, hc'.2.2⟩

/-! ### The symmetric monoidal bordism category -/

/-- The value at `⟨1⟩` of a symmetric monoidal bordism category, with its structure map, is a
bordism category, once a `1`-tuple of bordisms is identified with its only entry. -/
theorem exists_obj_eq_obj_one (G : BordGamma n n) :
    ∃ (φ : (PBordGamma n n).obj (1 : ℕ) ≅ PBord n n) (B : Bord n),
      (∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordGamma n n).obj (1 : ℕ)).obj K).obj L),
        PBord.intervals ((φ.hom.app K).app L p) = PBordGamma.intervals p ∧
          PBord.total ((φ.hom.app K).app L p) = PBordGamma.total p 0) ∧
      (⟨B.obj, φ.hom ≫ B.incl⟩ :
          Σ C : NUpleSimplicialSpace.{0} n, (PBordGamma n n).obj (1 : ℕ) ⟶ C) =
        ⟨G.obj.obj (1 : ℕ), G.incl.app (1 : ℕ)⟩ := by
  obtain ⟨φ, Q, q, i, hφ, hi, hq, h⟩ := BordGammaSanity.exists_isCompletion_pBord G
  exact ⟨φ, ⟨_, q ≫ i, Q, q, i, rfl, hq, h⟩, hφ, by rw [hi]⟩

/-! ### Points: the case `n = 0` -/

/-- The map from the space of finite sets of points to a bordism category of points is a
completion map: a weak homotopy equivalence followed by a completion map is one. -/
theorem isCompletion_incl_zero (B : Bord 0) : IsCompletion B.incl := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨hK, hw⟩ := (isCompletion_zero_iff _).1 hc
  exact (isCompletion_zero_iff _).2 ⟨hK, (hj _).comp hw⟩

/-- The space of finite sets of points is itself the bordism category of points, through its
identity map, exactly when it is complete, that is, a Kan complex: a complete space is its own
completion. -/
theorem exists_eq_id_iff_zero :
    (∃ B : Bord 0, (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 0, PBord 0 0 ⟶ C) =
        ⟨PBord 0 0, 𝟙 _⟩) ↔ IsCompleteNFoldSegal (PBord 0 0) := by
  constructor
  · rintro ⟨⟨C, i, h⟩, e⟩
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact (isCompletion_id_iff _).1 (isCompletion_incl_zero ⟨_, _, h⟩)
  · exact fun h => exists_eq_of_isCompletion _ ((isCompletion_id_iff _).2 h)

/-- The bordism category of points exists: the space of finite sets of points of `ℝ^∞` is
replaced by a Kan complex that receives it by a weak homotopy equivalence. -/
theorem nonempty_zero : Nonempty (Bord 0) := by
  obtain ⟨G⟩ := BordGammaSanity.nonempty_zero 0
  obtain ⟨-, B, -, -⟩ := exists_obj_eq_obj_one G
  exact ⟨B⟩

/-- A bordism category of points is a Kan complex and its structure map is a weak homotopy
equivalence from the space of finite sets of points. -/
theorem isWeakEquivalence_incl_zero (B : Bord 0) :
    SSet.KanComplex (B.obj.obj (op (zeroIndex 0))) ∧
      IsWeakEquivalence (B.incl.app (op (zeroIndex 0))) :=
  (isCompletion_zero_iff _).1 (isCompletion_incl_zero B)

/-- Conversely every weak homotopy equivalence from the space of finite sets of points to a Kan
complex is the structure map of a bordism category of points. -/
theorem exists_incl_eq_of_isWeakEquivalence {C : NUpleSimplicialSpace.{0} 0}
    (hC : SSet.KanComplex (C.obj (op (zeroIndex 0)))) (i : PBord 0 0 ⟶ C)
    (hi : IsWeakEquivalence (i.app (op (zeroIndex 0)))) :
    ∃ B : Bord 0, (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 0, PBord 0 0 ⟶ C) = ⟨C, i⟩ :=
  exists_eq_of_isCompletion i ((isCompletion_zero_iff i).2 ⟨hC, hi⟩)

/-- The bordism category of points is unique up to weak homotopy equivalence: between two of
them there is a weak homotopy equivalence that carries one structure map to the other up to
homotopy. -/
theorem exists_isWeakEquivalence_zero (B B' : Bord 0) :
    ∃ g : B.obj.obj (op (zeroIndex 0)) ⟶ B'.obj.obj (op (zeroIndex 0)),
      HomotopyClass.mk (B.incl.app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk (B'.incl.app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero (isCompletion_incl_zero B)
    (isCompletion_incl_zero B')

/-- The path components of a bordism category of points are the path components of the space of
finite sets of points of `ℝ^∞`. -/
theorem bijective_mapπ₀_incl_zero (B : Bord 0) :
    Function.Bijective (SSet.mapπ₀ (B.incl.app (op (zeroIndex 0)))) :=
  (isWeakEquivalence_incl_zero B).2.bijective_mapπ₀

/-- In a bordism category of points the empty set and the point are different objects: their
images lie in different path components, since a family of finite sets of points with one
empty member is empty. -/
theorem mk_incl_emptyVertex_ne_mk_incl_boxVertex (B : Bord 0)
    (I : ∀ i : Fin 0, IntSimplex ((op (zeroIndex 0)).unop i).len 0) :
    SSet.π₀.mk (objMap B.incl (PBord.emptyVertex 0 0 (op (zeroIndex 0)))) ≠
      SSet.π₀.mk (objMap B.incl (PBord.boxVertex (K := op (zeroIndex 0)) I)) := fun h =>
  PBord.mk_ne_mk_of_total_eq_empty (PBord.total_emptyVertex 0 0 (op (zeroIndex 0)))
    (PBord.total_boxVertex_zero_nonempty (K := op (zeroIndex 0)) I)
    ((bijective_mapπ₀_incl_zero B).1 h)

/-- A bordism category of points is not weakly contractible. -/
theorem not_isWeakEquivalence_toUnit_obj_zero (B : Bord 0) :
    ¬ IsWeakEquivalence (toUnit (B.obj.obj (op (zeroIndex 0)))) := by
  intro h
  have hsub : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]
  exact mk_incl_emptyVertex_ne_mk_incl_boxVertex B (fun i => i.elim0)
    (h.bijective_mapπ₀.1 (hsub.elim _ _))

/-! ### Non-examples -/

/-- The point is a complete `0`-fold Segal space and receives the space of finite sets of
points, but it is not a bordism category of points under any map: the empty set and the point
would become the same object. -/
theorem not_exists_obj_eq_const_point :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0})) ∧
      Nonempty (PBord 0 0 ⟶ NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0})) ∧
      ¬ ∃ B : Bord 0, B.obj = NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0}) := by
  refine ⟨isCompleteNFoldSegal_const_point 0,
    ⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
       naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩, ?_⟩
  rintro ⟨B, hB⟩
  refine mk_incl_emptyVertex_ne_mk_incl_boxVertex B (fun j => j.elim0) ?_
  obtain ⟨C, i, h⟩ := B
  obtain rfl : C = NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0}) := hB
  rw [(subsingleton_vertices_of_isTerminal SSet.stdSimplex.isTerminalObj₀).elim
    (objMap i (PBord.emptyVertex 0 0 _)) (objMap i (PBord.boxVertex fun j => j.elim0))]

/-- The cylinder on the space of finite sets of points receives it by a Dwyer–Kan equivalence,
the inclusion of an end, and still is not a bordism category of points, under any map: it is
not complete. -/
theorem not_exists_obj_eq_cylinder :
    IsDwyerKanEquivalence ((cylinderIncl 0).app (PBord 0 0)) ∧
      ¬ ∃ B : Bord 0, B.obj = (cylinder 0).obj (PBord 0 0) := by
  refine ⟨isDwyerKanEquivalence_cylinderIncl_zero _, ?_⟩
  rintro ⟨B, hB⟩
  have h := isCompleteNFoldSegal_obj B
  rw [hB] at h
  exact not_isCompleteNFoldSegal_cylinder_zero _ (PBord.emptyVertex 0 0 _) h

/-- A constant space at a simplicial set without a vertex is not a bordism category, for any
`n`: the empty bordism has no image. -/
theorem not_exists_obj_eq_const_of_isEmpty (n : ℕ) (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    ¬ ∃ B : Bord n, B.obj = NUpleSimplicialSpace.const n K := by
  rintro ⟨B, hB⟩
  obtain ⟨x⟩ := nonempty_obj B
  rw [hB] at x
  exact IsEmpty.false (α := K _⦋0⦌) x

/-- For `n ≥ 1` the space of bordisms is not a bordism category under any map from itself: it
is not complete, its levels not being Kan complexes. -/
theorem not_exists_obj_eq_pBord (n : ℕ) :
    ¬ ∃ B : Bord (n + 1), B.obj = PBord (n + 1) (n + 1) := by
  rintro ⟨B, hB⟩
  have h := (isCompleteNFoldSegal_obj B).1
  rw [hB] at h
  exact PBord.not_isNFoldSegal (n + 1) n h

end BordSanity

end HigherBord
