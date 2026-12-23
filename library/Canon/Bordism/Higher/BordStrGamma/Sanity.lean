import Canon.Bordism.Higher.BordFr
import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.BordStrGamma
import Canon.Bordism.Higher.Structured.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.Bordism.Higher.StrLabel
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.FurtherTheorems.MonoidalTower.StrictTower

/-!
# Tests for the `(∞, n)`-category of structured bordisms

A structured bordism category is a `Γ`-object with a map from the `Γ`-object of bordisms with
an `(X, E)`-structure that factors as a levelwise weak homotopy equivalence followed by
completion maps. For `d ≥ 1` directions the existence of one is the theorem of the source that
the spaces of tuples of structured bordisms, with Kan complexes as levels, satisfy the Segal
conditions, together with the existence of completions; it is not proved here. The tests say
what every structured bordism category is like, and work out the case of no direction.

* The replacement cannot be left out: with a direction no value of the `Γ`-object of structured
  bordisms is a fold Segal space, so nothing is a completion of it, while a replacement by Kan
  complexes always exists; a completion of a replacement is a term, and with no direction the
  structure maps of a term are completion maps.
* The values of a term are complete fold Segal spaces. The value at `⟨1⟩` is a completion of a
  replacement of the space of structured bordisms. Up to equivalence the objects are the tuples
  of structured bordisms, and the maps over the fold map, the swap and the Segal morphisms are
  the disjoint union, the exchange and the entries of such tuples.
* With no direction a term exists, is determined up to weak homotopy equivalence, and maps to
  every bordism category without structure by a map, unique up to homotopy, that forgets the
  structures. With any number of directions two terms are joined by a zigzag of equivalences.
* The value at `⟨0⟩` has one object up to equivalence. Two discrete points, the cylinders on the
  tuples of structured bordisms and, with a direction, these tuples themselves are not terms.
* Values. In dimension zero with no direction a term tells a tuple with an empty entry from one
  whose entry has a point, so the framed point is not the empty bordism; and it remembers the
  labels in `X`: for a bundle of rank zero over a discrete space, points with different labels
  are different objects. For a bundle none of whose fibres has the dimension of the bordisms,
  outside the source's range, every value has one object up to equivalence. With more
  directions than dimensions every object is a tuple of empty bordisms up to equivalence.
* The layer `0` of the tower of a term is its value at `⟨1⟩`. If the term is symmetric monoidal,
  the layers are, up to weak equivalence, a symmetric monoidal structure in the form of a tower. The
  new direction of the layer `1` counts bordisms side by side, and with no other direction this
  layer has one object up to equivalence.
* For the trivial bundle over a point and `d = n` the value at `⟨1⟩` of a term is a framed
  bordism category in the sense of `Canon.Bordism.Higher.BordFr`.
-/

namespace HigherBord

namespace BordStrGammaSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-! ### Replacement and completion -/

variable (F E) in
/-- With at least one direction nothing is a value-by-value completion of the `Γ`-object of
structured bordisms itself: what is completed is a fold Segal space, with Kan complexes as
levels, and a level with two intervals in a direction is not one. -/
theorem not_exists_isCompletion_pBordStrGamma (n d : ℕ) :
    ¬ ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
      (i : PBordStrGamma F E n (d + 1) ⟶ C), ∀ m, IsCompletion (i.app m) :=
  PBordStrGamma.not_exists_isCompletion F E n d

variable (F E) in
/-- A replacement of the `Γ`-object of structured bordisms always exists: a `Γ`-object whose
levels are Kan complexes, receiving the structured bordisms by a weak homotopy equivalence at
every level. -/
theorem exists_isWeakEquivalence_kanComplex (n d : ℕ) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordStrGamma F E n d ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m K, SSet.KanComplex ((P.obj m).obj K) :=
  exists_isWeakEquivalence_app_app_kanComplex (PBordStrGamma F E n d)

/-- Completing a replacement of the `Γ`-object of structured bordisms value by value gives a
structured bordism category, whose structure map is the composite. -/
theorem exists_eq_comp_of_isCompletion {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (j : PBordStrGamma F E n d ⟶ P) (c : P ⟶ C)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hc : ∀ m, IsCompletion (c.app m)) :
    ∃ B : BordStrGamma F E n d,
      (⟨B.obj, B.incl⟩ :
          Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordStrGamma F E n d ⟶ C) =
        ⟨C, j ≫ c⟩ :=
  ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩, rfl⟩

/-- There is a structured bordism category exactly when some replacement of the `Γ`-object of
structured bordisms has a value-by-value completion. -/
theorem nonempty_iff :
    Nonempty (BordStrGamma F E n d) ↔
      ∃ (P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordStrGamma F E n d ⟶ P)
        (c : P ⟶ C), (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
          ∀ m, IsCompletion (c.app m) :=
  ⟨fun ⟨B⟩ => let ⟨P, j, c, _, hj, hc⟩ := B.isCompletion
    ⟨P, B.obj, j, c, hj, hc⟩,
    fun ⟨P, C, j, c, hj, hc⟩ => ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩⟩⟩

/-- Where the `Γ`-object of structured bordisms has a value-by-value completion itself, that
completion is a structured bordism category: the identity is a replacement. -/
theorem exists_eq_of_isCompletion {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (i : PBordStrGamma F E n d ⟶ C) (h : ∀ m, IsCompletion (i.app m)) :
    ∃ B : BordStrGamma F E n d,
      (⟨B.obj, B.incl⟩ :
          Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordStrGamma F E n d ⟶ C) =
        ⟨C, i⟩ :=
  ⟨⟨C, i, PBordStrGamma F E n d, 𝟙 _, i, Category.id_comp i, fun _ _ => isWeakEquivalence_id _,
    h⟩, rfl⟩

/-- With no direction the structure maps of a structured bordism category are completion maps:
a completion map after a weak homotopy equivalence is a completion map. -/
theorem isCompletion_incl_zero (B : BordStrGamma F E n 0) (m : SegalGamma) :
    IsCompletion (B.incl.app m) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨hK, hw⟩ := (isCompletion_zero_iff _).1 (hc m)
  exact (isCompletion_zero_iff _).2 ⟨hK, (hj m _).comp hw⟩

/-- With no direction the structured bordism categories are exactly the value-by-value
completions of the `Γ`-object of structured bordisms, so there the replacement is no extra
freedom. -/
theorem exists_eq_iff_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    (i : PBordStrGamma F E n 0 ⟶ C) :
    (∃ B : BordStrGamma F E n 0,
      (⟨B.obj, B.incl⟩ :
          Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, PBordStrGamma F E n 0 ⟶ C) =
        ⟨C, i⟩) ↔ ∀ m, IsCompletion (i.app m) := by
  constructor
  · rintro ⟨B, e⟩ m
    have h := isCompletion_incl_zero B m
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact h
  · exact exists_eq_of_isCompletion i

/-! ### The values and the structure maps -/

/-- Every value of a structured bordism category is a complete `d`-fold Segal space; the value
at `⟨1⟩` is the `(∞, d)`-category of structured bordisms. -/
theorem isCompleteNFoldSegal_obj (B : BordStrGamma F E n d) (m : SegalGamma) :
    IsCompleteNFoldSegal (B.obj.obj m) := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact (hc m).2.1

/-- The value at `⟨1⟩` of a structured bordism category is a completion of a replacement of the
space of structured bordisms of `Canon.Bordism.Higher.Structured`: a `1`-tuple being the same
as its entry, with the same intervals and the same graph, the structure map at `⟨1⟩` is a
levelwise weak homotopy equivalence out of the space of structured bordisms followed by a
completion map. -/
theorem exists_isCompletion_pBordStr (B : BordStrGamma F E n d) :
    ∃ (φ : (PBordStrGamma F E n d).obj (1 : ℕ) ≅ PBordStr F E n d)
      (Q : NUpleSimplicialSpace.{0} d) (q : PBordStr F E n d ⟶ Q) (i : Q ⟶ B.obj.obj (1 : ℕ)),
      (∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K).obj L),
        ((φ.hom.app K).app L p).1.1 = p.1.1 ∧ ((φ.hom.app K).app L p).1.2 = p.1.2 0) ∧
      φ.hom ≫ q ≫ i = B.incl.app (1 : ℕ) ∧ (∀ K, IsWeakEquivalence (q.app K)) ∧
        IsCompletion i := by
  obtain ⟨φ, hφ⟩ := StructuredSanity.exists_iso_one F E n d
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  refine ⟨φ, P.obj (1 : ℕ), φ.inv ≫ j.app (1 : ℕ), c.app (1 : ℕ), hφ, by simp, fun K => ?_,
    hc (1 : ℕ)⟩
  exact (isWeakEquivalence_of_isIso (φ.inv.app K)).comp (hj (1 : ℕ) K)

/-- Every value of a structured bordism category has an object, the image of the tuple of
empty bordisms. -/
theorem nonempty_obj (B : BordStrGamma F E n d) (m : ℕ) : Nonempty (B.obj.obj m).Obj :=
  ⟨objMap (B.incl.app m) (PBordStrGamma.empty F E n d m)⟩

/-! ### The maps of the `Γ`-object -/

/-- The product of a structured bordism category is the disjoint union: its map over the fold
map `⟨2⟩ ⟶ ⟨1⟩` sends the image of a pair of disjoint structured bordisms to the image of the
structured bordism with the same intervals whose graph is the union of the two graphs. -/
theorem exists_map_fold_incl (B : BordStrGamma F E n d) {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ∃ q : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K).obj L,
      q.1.1 = p.1.1 ∧ q.1.2 0 = p.1.2 0 ∪ p.1.2 1 ∧
        ((B.obj.map StructuredSanity.fold).app K).app L (((B.incl.app (2 : ℕ)).app K).app L p) =
          ((B.incl.app (1 : ℕ)).app K).app L q :=
  ⟨_, (StructuredSanity.map_fold p).1, (StructuredSanity.map_fold p).2,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality StructuredSanity.fold)) p).symm⟩

/-- The symmetry of a structured bordism category exchanges the entries: its map over the swap
of `⟨2⟩` sends the image of a pair of disjoint structured bordisms to the image of the pair
taken in the other order. -/
theorem exists_map_swap_incl (B : BordStrGamma F E n d) {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L) :
    ∃ q : (((PBordStrGamma F E n d).obj (2 : ℕ)).obj K).obj L,
      q.1.2 0 = p.1.2 1 ∧ q.1.2 1 = p.1.2 0 ∧
        ((B.obj.map StructuredSanity.swap).app K).app L (((B.incl.app (2 : ℕ)).app K).app L p) =
          ((B.incl.app (2 : ℕ)).app K).app L q :=
  ⟨_, (StructuredSanity.map_swap p).1, (StructuredSanity.map_swap p).2,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality StructuredSanity.swap)) p).symm⟩

/-- The Segal morphisms of a structured bordism category give the entries: its map over
`γ_β : ⟨m⟩ ⟶ ⟨1⟩` sends the image of a tuple of disjoint structured bordisms to the image of the
entry `β` of the tuple, with the intervals of the tuple. -/
theorem exists_map_segalMorphism_incl (B : BordStrGamma F E n d) {m : ℕ}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) :
    ∃ q : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj K).obj L,
      q.1.1 = p.1.1 ∧ q.1.2 0 = p.1.2 β ∧
        ((B.obj.map (SegalGamma.segalMorphism m β)).app K).app L
            (((B.incl.app m).app K).app L p) =
          ((B.incl.app (1 : ℕ)).app K).app L q :=
  ⟨_, StructuredSanity.map_segalMorphism_intervals p β, StructuredSanity.map_segalMorphism p β,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality (SegalGamma.segalMorphism m β))) p).symm⟩

/-! ### Objects and morphisms up to equivalence -/

/-- Up to equivalence the objects of a value of a structured bordism category are the tuples of
structured bordisms, whatever the number of directions: the completion map reaches every class
of objects and the replacement map every path component of the space of objects. -/
theorem surjective_quot_map (B : BordStrGamma F E n d) (m : SegalGamma) :
    Function.Surjective (Quot.map (objMap (B.incl.app m))
      fun _ _ h => IsEquivalentObj.map (B.incl.app m) h) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  intro q
  obtain ⟨p, rfl⟩ := (hc m).2.2.surjective_quot_map q
  induction p using Quot.ind with | _ x' => ?_
  obtain ⟨a, ha⟩ := (hj m (op (zeroIndex d))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Quot.mk _ x, ?_⟩
  have h1 : Quot.mk (IsEquivalentObj (P.obj m)) (objMap (j.app m) x) = Quot.mk _ x' :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj (P.obj m)) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  exact congrArg (Quot.map (objMap (c.app m)) fun _ _ h => IsEquivalentObj.map (c.app m) h) h1

/-- With a direction, every object of a value of a structured bordism category is equivalent to
the image of a tuple of structured bordisms. -/
theorem exists_isEquivalentObj (B : BordStrGamma F E n (d + 1)) (m : SegalGamma)
    (y : (B.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n (d + 1)).obj m),
      IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) y := by
  have hB := isCompleteNFoldSegal_obj B m
  obtain ⟨q, hq⟩ := surjective_quot_map B m (Quot.mk _ y)
  induction q using Quot.ind with | _ x => ?_
  refine ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 ?_⟩
  exact congrArg (Quot.lift SSet.π₀.mk
    fun _ _ h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).1 h) hq

/-- The morphisms of a structured bordism category are those of the replacement: between the
images of two objects of the replacement the map of spaces of arrows is a Dwyer–Kan
equivalence, and the replacement has the levels of the tuples of structured bordisms up to weak
homotopy equivalence. -/
theorem exists_isDwyerKanEquivalence_homSpaceMap (B : BordStrGamma F E n (d + 1)) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
      (j : PBordStrGamma F E n (d + 1) ⟶ P) (c : P ⟶ B.obj),
      j ≫ c = B.incl ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ (m : SegalGamma) (x x' : (P.obj m).Obj),
          IsDwyerKanEquivalence (homSpaceMap (c.app m) x x') := by
  obtain ⟨P, j, c, hjc, hj, hc⟩ := B.isCompletion
  exact ⟨P, j, c, hjc, hj, fun m x x' => (hc m).2.2.2 x x'⟩

/-- Any two structured bordism categories for the same data are joined, value by value, by a
zigzag through the tuples of structured bordisms: these map by levelwise weak homotopy
equivalences to two `d`-fold Segal spaces, each with a Dwyer–Kan equivalence to one of the two.
So the choices in a term do not matter up to equivalence. -/
theorem exists_zigzag_isDwyerKanEquivalence (B B' : BordStrGamma F E n d) (m : SegalGamma) :
    ∃ (Y Y' : NUpleSimplicialSpace.{0} d) (j : (PBordStrGamma F E n d).obj m ⟶ Y)
      (j' : (PBordStrGamma F E n d).obj m ⟶ Y') (f : Y ⟶ B.obj.obj m) (f' : Y' ⟶ B'.obj.obj m),
      j ≫ f = B.incl.app m ∧ j' ≫ f' = B'.incl.app m ∧
        (∀ K, IsWeakEquivalence (j.app K)) ∧ (∀ K, IsWeakEquivalence (j'.app K)) ∧
        IsNFoldSegal Y ∧ IsNFoldSegal Y' ∧ IsDwyerKanEquivalence f ∧
        IsDwyerKanEquivalence f' := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact ⟨_, _, j.app m, j'.app m, c.app m, c'.app m, rfl, rfl, hj m, hj' m, (hc m).1, (hc' m).1,
    (hc m).2.2, (hc' m).2.2⟩

/-! ### No direction -/

variable (F E) in
/-- With no direction a structured bordism category exists, for every bundle and every `n`:
the spaces of tuples of structured bordisms have a functorial replacement by Kan complexes. -/
theorem nonempty_zero (n : ℕ) : Nonempty (BordStrGamma F E n 0) :=
  let ⟨_, i, h⟩ := exists_isCompletion_app_zero (PBordStrGamma F E n 0)
  let ⟨B, _⟩ := exists_eq_of_isCompletion i h
  ⟨B⟩

/-- With no direction a value of a structured bordism category is a Kan complex that receives
the space of tuples of structured bordisms by a weak homotopy equivalence. -/
theorem isWeakEquivalence_incl_zero (B : BordStrGamma F E n 0) (m : SegalGamma) :
    SSet.KanComplex ((B.obj.obj m).obj (op (zeroIndex 0))) ∧
      IsWeakEquivalence ((B.incl.app m).app (op (zeroIndex 0))) :=
  (isCompletion_zero_iff _).1 (isCompletion_incl_zero B m)

/-- With no direction the structured bordism category is unique up to weak homotopy
equivalence: the values of two of them are joined by a weak homotopy equivalence under the
space of tuples of structured bordisms, up to homotopy. -/
theorem exists_isWeakEquivalence_zero (B B' : BordStrGamma F E n 0) (m : SegalGamma) :
    ∃ g : (B.obj.obj m).obj (op (zeroIndex 0)) ⟶ (B'.obj.obj m).obj (op (zeroIndex 0)),
      HomotopyClass.mk ((B.incl.app m).app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk ((B'.incl.app m).app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero (isCompletion_incl_zero B m)
    (isCompletion_incl_zero B' m)

/-- With no direction, the map `g` from the value of a structured bordism category to that of a
bordism category without structure lies, up to homotopy, under the map of the tuples of bordisms
that forgets the structure. -/
def LiesUnderForget (B : BordStrGamma F E n 0) (B' : BordGamma n 0) (m : SegalGamma)
    (g : (B.obj.obj m).obj (op (zeroIndex 0)) ⟶ (B'.obj.obj m).obj (op (zeroIndex 0))) : Prop :=
  HomotopyClass.mk ((B.incl.app m).app (op (zeroIndex 0)) ≫ g) =
    HomotopyClass.mk (((PBordStrGamma.forget F E n 0).app m).app (op (zeroIndex 0)) ≫
      (B'.incl.app m).app (op (zeroIndex 0)))

/-- Forgetting the structure: with no direction, every value of a structured bordism category
maps to the value of any bordism category without structure, of `Canon.Bordism.Higher.BordGamma`,
by a map under the forgetful map of the tuples of bordisms up to homotopy, and such a map is
unique up to homotopy. -/
theorem exists_forget_zero (B : BordStrGamma F E n 0) (B' : BordGamma n 0) (m : SegalGamma) :
    ∃ g, LiesUnderForget B B' m g ∧
      ∀ g', LiesUnderForget B B' m g' → HomotopyClass.mk g' = HomotopyClass.mk g := by
  obtain ⟨-, hw⟩ := isWeakEquivalence_incl_zero B m
  obtain ⟨P', j', c', -, -, hc'⟩ := B'.isCompletion
  have : SSet.KanComplex ((B'.obj.obj m).obj (op (zeroIndex 0))) :=
    ((isCompletion_zero_iff _).1 (hc' m)).1
  obtain ⟨c, hc⟩ := (hw ((B'.obj.obj m).obj (op (zeroIndex 0)))).2
    (HomotopyClass.mk (((PBordStrGamma.forget F E n 0).app m).app (op (zeroIndex 0)) ≫
      (B'.incl.app m).app (op (zeroIndex 0))))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  exact ⟨g, hc, fun g' hg' => (hw ((B'.obj.obj m).obj (op (zeroIndex 0)))).1 (hg'.trans hc.symm)⟩

/-- With no direction the value at `⟨0⟩` of a structured bordism category is weakly
contractible, as the unit of a symmetric monoidal structure has to be: it is weakly equivalent
to the space of empty tuples. -/
theorem isWeakEquivalence_toUnit_obj_zero (B : BordStrGamma F E n 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      ((B.obj.obj (0 : ℕ)).obj (op (zeroIndex 0)))) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_incl_zero B (0 : ℕ)).2).1
    (PBordStrGamma.isWeakEquivalence_toUnit_zero F E n 0 (op (zeroIndex 0)))

/-! ### The unit -/

/-- Whatever the number of directions, the value at `⟨0⟩` of a structured bordism category has
one object up to equivalence, as a unit has to: its classes of objects are those of the empty
tuples, and the empty tuples form a connected space. -/
theorem subsingleton_quot_obj_zero (B : BordStrGamma F E n d) :
    Subsingleton (Quot (IsEquivalentObj (B.obj.obj (0 : ℕ)))) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := surjective_quot_map B (0 : ℕ) a
  obtain ⟨b', rfl⟩ := surjective_quot_map B (0 : ℕ) b
  congr 1
  induction a' using Quot.ind with | _ x => ?_
  induction b' using Quot.ind with | _ y => ?_
  have h := π₀_mk_eq_of_isWeakEquivalence_toUnit
    (PBordStrGamma.isWeakEquivalence_toUnit_zero F E n d (op (zeroIndex d))) x y
  exact congrArg (SSet.π₀.lift
    (fun v => Quot.mk (IsEquivalentObj ((PBordStrGamma F E n d).obj (0 : ℕ))) v)
    fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) h

/-! ### What is not a structured bordism category -/

/-- With no direction the `Γ`-object of structured bordisms is a structured bordism category
through its identity exactly when its values are complete, that is, Kan complexes. -/
theorem exists_eq_id_iff_zero :
    (∃ B : BordStrGamma F E n 0,
      (⟨B.obj, B.incl⟩ :
          Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, PBordStrGamma F E n 0 ⟶ C) =
        ⟨PBordStrGamma F E n 0, 𝟙 _⟩) ↔
      ∀ m, IsCompleteNFoldSegal ((PBordStrGamma F E n 0).obj m) :=
  (exists_eq_iff_zero (𝟙 (PBordStrGamma F E n 0))).trans
    (forall_congr' fun m => isCompletion_id_iff ((PBordStrGamma F E n 0).obj m))

variable (F E) in
/-- With a direction the `Γ`-object of structured bordisms is not a structured bordism category
under any map from itself: its values are not fold Segal spaces, having levels that are not Kan
complexes. -/
theorem not_exists_obj_eq_pBordStrGamma (n d : ℕ) :
    ¬ ∃ B : BordStrGamma F E n (d + 1), B.obj = PBordStrGamma F E n (d + 1) := by
  rintro ⟨B, hB⟩
  have h := (isCompleteNFoldSegal_obj B (0 : ℕ)).1
  rw [hB] at h
  exact PBordStrGamma.not_isNFoldSegal F E n d 0 h

variable (F E) in
/-- The constant `Γ`-object at two discrete points is not a structured bordism category under
any map, although all its values are complete: a unit has one object up to equivalence. -/
theorem not_exists_obj_eq_const_bool (n d : ℕ) :
    ¬ ∃ B : BordStrGamma F E n d,
      B.obj = (Functor.const SegalGamma).obj (const d (discrete.obj Bool)) := by
  rintro ⟨B, hB⟩
  have h := subsingleton_quot_obj_zero B
  rw [hB] at h
  exact Bool.false_ne_true (congrArg
    (Quot.lift (fun x : (const d (discrete.obj Bool)).Obj => x)
      fun _ _ e => eq_of_isEquivalentObj_const_discrete e)
    (h.elim (Quot.mk _ false) (Quot.mk _ true)))

/-- The map from the structured bordisms to two discrete points that hits only one of them does
not make the two points a structured bordism category: nothing is sent to the other point. -/
theorem ne_toConstGamma (B : BordStrGamma F E n d) :
    (⟨B.obj, B.incl⟩ :
        Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordStrGamma F E n d ⟶ C) ≠
      ⟨_, toConstGamma (PBordStrGamma F E n d) (K := discrete.obj Bool) false⟩ := fun e =>
  not_exists_obj_eq_const_bool F E n d ⟨B, congrArg Sigma.fst e⟩

variable (F E) in
/-- With no direction the cylinders on the spaces of tuples of structured bordisms receive them
by Dwyer–Kan equivalences, the inclusions of an end, and yet they are not a structured bordism
category under any map: the cylinder on the space of empty tuples is not complete. -/
theorem not_exists_obj_eq_cylinder (n : ℕ) :
    (∀ m : SegalGamma,
        IsDwyerKanEquivalence ((cylinderIncl 0).app ((PBordStrGamma F E n 0).obj m))) ∧
      ¬ ∃ B : BordStrGamma F E n 0, B.obj = PBordStrGamma F E n 0 ⋙ cylinder 0 := by
  refine ⟨fun m => isDwyerKanEquivalence_cylinderIncl_zero _, ?_⟩
  rintro ⟨B, hB⟩
  have h := isCompleteNFoldSegal_obj B (0 : ℕ)
  rw [hB] at h
  exact not_isCompleteNFoldSegal_cylinder_zero _ (PBordStrGamma.empty F E n 0 0) h

/-! ### Values -/

/-- In dimension zero with no direction a structured bordism category tells empty from not
empty: the images of a tuple whose entry `β` is empty and of a tuple whose entry `β` has a point
are not equivalent objects, since the two tuples lie in different path components. -/
theorem not_isEquivalentObj_zero (B : BordStrGamma F E 0 0) {m : ℕ} (β : Fin m)
    {x y : NUpleSimplicialSpace.Obj ((PBordStrGamma F E 0 0).obj m)} (hx : x.1.2 β = ∅)
    (hy : (y.1.2 β).Nonempty) :
    ¬ IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) (objMap (B.incl.app m) y) :=
  fun h => PBordStrGamma.mk_ne_mk_of_eq_empty β hx hy
    ((isWeakEquivalence_incl_zero B m).2.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm)))

/-- The framed point is not the empty bordism: in a structured bordism category for the trivial
bundle of rank zero over a point, with no direction, the image of the framed point of
`Canon.Bordism.Higher.FramedPoint` and the image of the empty bordism are not equivalent
objects of the value at `⟨1⟩`. -/
theorem not_isEquivalentObj_empty_point
    (B : BordStrGamma (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0) :
    ¬ IsEquivalentObj (B.obj.obj (1 : ℕ))
      (objMap (B.incl.app (1 : ℕ)) (PBordStrGamma.empty _ _ 0 0 1))
      (objMap (B.incl.app (1 : ℕ)) (PBordFrGamma.point 0)) :=
  not_isEquivalentObj_zero B 0 rfl PBordFrGamma.nonempty_point_zero

/-- A structured bordism category of points remembers the labels in `X`: with no direction, for
an open and closed subset `U` of `X`, the images of a tuple whose entry `β` has a point with
label in `U` and of a tuple whose entry `β` has no such point are not equivalent objects. Along
a path of structured points the points persist and their labels move continuously. -/
theorem not_isEquivalentObj_of_proj_mem (B : BordStrGamma F E 0 0) {U : Set X} (hU : IsClopen U)
    {m : ℕ} (β : Fin m) {x y : NUpleSimplicialSpace.Obj ((PBordStrGamma F E 0 0).obj m)}
    (hx : ∃ z ∈ x.1.2 β, z.2.proj ∈ U) (hy : ∀ z ∈ y.1.2 β, z.2.proj ∉ U) :
    ¬ IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) (objMap (B.incl.app m) y) :=
  fun h => PBordStrGamma.mk_ne_mk_of_proj_mem hU β hx hy
    ((isWeakEquivalence_incl_zero B m).2.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm)))

/-- Example: points with labels. For a bundle of rank zero, a structure on a point is a label in
`X`. In a structured bordism category with no direction the point with label `a` and the point
with label `b` are different objects whenever some open and closed subset of `X` contains `a`
and not `b`. -/
theorem exists_not_isEquivalentObj_label [∀ x, Subsingleton (E x)] (B : BordStrGamma F E 0 0)
    {U : Set X} (hU : IsClopen U) {a b : X} (ha : a ∈ U) (hb : b ∉ U) :
    ∃ x y : NUpleSimplicialSpace.Obj ((PBordStrGamma F E 0 0).obj (1 : ℕ)),
      (fun z : GraphInf F E 0 0 => z.2.proj) '' x.1.2 0 = {a} ∧
        (fun z : GraphInf F E 0 0 => z.2.proj) '' y.1.2 0 = {b} ∧
        ¬ IsEquivalentObj (B.obj.obj (1 : ℕ)) (objMap (B.incl.app (1 : ℕ)) x)
          (objMap (B.incl.app (1 : ℕ)) y) := by
  have hne : (PBordSimplex.box (k := fun _ : Fin 0 => 0) (l := 0) fun i => i.elim0).M.Nonempty :=
    ⟨(0, fun i => i.elim0, ExtSimplex.vertex 0), fun i => i.elim0⟩
  have hpa := StructuredSanity.proj_constStr_graphInf (F := F) (E := E) _ a hne
  have hpb := StructuredSanity.proj_constStr_graphInf (F := F) (E := E) _ b hne
  refine ⟨StructuredSanity.single (StructuredSanity.constStr _ a),
    StructuredSanity.single (StructuredSanity.constStr _ b), hpa, hpb,
    not_isEquivalentObj_of_proj_mem B hU 0 ?_ ?_⟩
  · obtain ⟨z, hz, hza⟩ := (Set.ext_iff.1 hpa a).2 rfl
    have hza' : z.2.proj = a := hza
    exact ⟨z, hz, hza'.symm ▸ ha⟩
  · intro z hz hzU
    have h : z.2.proj ∈ ({b} : Set X) := hpb ▸ ⟨z, hz, rfl⟩
    exact hb (h ▸ hzU)

/-- For a discrete space of labels and a bundle of rank zero, the points with two different
labels are different objects of a structured bordism category with no direction. -/
theorem exists_not_isEquivalentObj_label_of_ne [DiscreteTopology X] [∀ x, Subsingleton (E x)]
    (B : BordStrGamma F E 0 0) {a b : X} (hab : a ≠ b) :
    ∃ x y : NUpleSimplicialSpace.Obj ((PBordStrGamma F E 0 0).obj (1 : ℕ)),
      (fun z : GraphInf F E 0 0 => z.2.proj) '' x.1.2 0 = {a} ∧
        (fun z : GraphInf F E 0 0 => z.2.proj) '' y.1.2 0 = {b} ∧
        ¬ IsEquivalentObj (B.obj.obj (1 : ℕ)) (objMap (B.incl.app (1 : ℕ)) x)
          (objMap (B.incl.app (1 : ℕ)) y) :=
  exists_not_isEquivalentObj_label B (isClopen_discrete {a}) rfl fun h => hab h.symm

/-- Outside the source's range: for a bundle none of whose fibres has the dimension of the
bordisms only empty bordisms have a structure, and every value of a structured bordism category
has one object up to equivalence. -/
theorem subsingleton_quot_obj_of_finrank_ne (h : ∀ x, Module.finrank ℝ (E x) ≠ n)
    (B : BordStrGamma F E n d) (m : ℕ) :
    Subsingleton (Quot (IsEquivalentObj (B.obj.obj m))) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := surjective_quot_map B m a
  obtain ⟨b', rfl⟩ := surjective_quot_map B m b
  congr 1
  induction a' using Quot.ind with | _ x => ?_
  induction b' using Quot.ind with | _ y => ?_
  have h := π₀_mk_eq_of_isWeakEquivalence_toUnit
    (PBordStrGamma.isWeakEquivalence_toUnit_of_finrank_ne h m (op (zeroIndex d))) x y
  exact congrArg (SSet.π₀.lift
    (fun v => Quot.mk (IsEquivalentObj ((PBordStrGamma F E n d).obj m)) v)
    fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) h

/-- With more directions than the dimension of the bordisms, which the source's case `d = n`
excludes, every object of a structured bordism category is equivalent to the image of a tuple
of empty bordisms: a manifold of dimension `n` with a point has no submersion onto `ℝ^d`. -/
theorem exists_isEquivalentObj_eq_empty (h : n < d + 1) (B : BordStrGamma F E n (d + 1)) (m : ℕ)
    (y : (B.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n (d + 1)).obj m),
      (∀ β : Fin m, x.1.2 β = ∅) ∧
        IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) y := by
  obtain ⟨x, hx⟩ := exists_isEquivalentObj B m y
  refine ⟨x, fun β => ?_, hx⟩
  obtain ⟨q, -, hq⟩ := StructuredSanity.exists_entry x β
  rw [← hq]
  exact StructuredSanity.graph_eq_empty_of_lt (l := 0) h q

/-! ### The tower -/

/-- The layer `0` of the tower is the structured bordism category itself. -/
theorem layer_zero (B : BordStrGamma F E n d) : B.layer 0 = B.obj.obj (1 : ℕ) :=
  rfl

/-- The level `(l, K)` of the layer `1` is the level `K` of the `Γ`-object at `⟨l⟩`: the new
direction counts bordisms side by side. -/
theorem layer_one_obj (B : BordStrGamma F E n d) (l : ℕ) (K : Fin d → SimplexCategory) :
    (B.layer 1).obj (op (Fin.cons ⦋l⦌ K)) = (B.obj.obj l).obj (op K) :=
  congrArg (fun m : ℕ => (B.obj.obj m).obj (op K)) (Nat.mul_one l)

/-- With no direction the layer `1` has one object up to equivalence. -/
theorem isWeakEquivalence_toUnit_layer_one (B : BordStrGamma F E n 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((B.layer 1).obj (op fun _ => ⦋0⦌))) :=
  isWeakEquivalence_toUnit_obj_zero B

/-- The layers of a symmetric monoidal structured bordism category are, up to weak equivalence, a
symmetric monoidal structure on it in the form of a tower: each has one object, and its
endomorphisms are the layer before. -/
theorem exists_isSymmetricMonoidalTower_layer (B : BordStrGamma F E n d)
    (h : IsSymmetricMonoidal B.obj) :
    ∃ X : ∀ k : ℕ, NUpleSimplicialSpace.{0} (d + k), X 0 = B.layer 0 ∧
      FurtherTheorems.MonoidalTower.IsSymmetricMonoidalTower X ∧
        ∀ k : ℕ, ∃ φ : B.layer k ⟶ X k, ∀ K, IsWeakEquivalence (φ.app K) := by
  obtain ⟨X, hX, ht, -, hφ⟩ :=
    FurtherTheorems.MonoidalTower.exists_isSymmetricMonoidalTower ⟨h, isCompleteNFoldSegal_obj B⟩
  exact ⟨X, hX, ht, hφ⟩

/-! ### The framed bordism category -/

/-- For the trivial bundle with fibre `ℝ^n` over a point and `d = n`, the value at `⟨1⟩` of a
structured bordism category, with its structure map, is a framed bordism category in the sense
of `Canon.Bordism.Higher.BordFr`, a `1`-tuple of framed bordisms being the same as its entry. -/
theorem exists_bordFr_obj_eq_obj_one
    (G : BordStrGamma (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n) :
    ∃ (φ : (PBordFrGamma n n).obj (1 : ℕ) ≅ PBordFr n n) (B : BordFr n),
      (∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K).obj L),
        ((φ.hom.app K).app L p).1.1 = p.1.1 ∧ ((φ.hom.app K).app L p).1.2 = p.1.2 0) ∧
      (⟨B.obj, φ.hom ≫ B.incl⟩ :
          Σ C : NUpleSimplicialSpace.{0} n, (PBordFrGamma n n).obj (1 : ℕ) ⟶ C) =
        ⟨G.obj.obj (1 : ℕ), G.incl.app (1 : ℕ)⟩ := by
  obtain ⟨φ, Q, q, i, hφ, hi, hq, h⟩ := exists_isCompletion_pBordStr G
  exact ⟨φ, ⟨_, q ≫ i, Q, q, i, rfl, hq, h⟩, hφ, congrArg (Sigma.mk (G.obj.obj (1 : ℕ))) hi⟩

end BordStrGammaSanity

end HigherBord
