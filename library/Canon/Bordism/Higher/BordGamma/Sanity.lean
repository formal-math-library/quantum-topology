import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.EmptyBordism
import Canon.Bordism.Higher.Gamma.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.Bordism.Higher.BoxReparam
import Canon.Lemmas.Bordism.Higher.GammaEntry
import Canon.Lemmas.Bordism.Higher.GammaSegal
import Canon.Lemmas.Bordism.Higher.GammaZero
import Canon.Lemmas.Bordism.Higher.PBordNotKan
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests for the bordism `(∞, d)`-categories

A bordism category is a `Γ`-object under the `Γ`-object of bordisms whose structure map is a
weak homotopy equivalence at every level followed by completion maps. These tests record what
that gives.

* Why the levels are replaced: cut along at least one direction the `Γ`-object of bordisms has
  no value-by-value completion itself, since its levels are not Kan complexes, while it always
  maps to a `Γ`-object of Kan complexes by weak homotopy equivalences. A value-by-value
  completion of such a replacement is a bordism category, and so would be one of the bordisms
  themselves. Cut along no direction the structure maps of a bordism category are completion
  maps, so there the replacement changes nothing.
* The values are complete, the value at `⟨1⟩` is a completion of a replacement of the space of
  bordisms, every object is equivalent to the image of a tuple of bordisms, and the maps over
  the fold map, the swap and the Segal morphisms are the disjoint union, the exchange and the
  entries of tuples of bordisms.
* The Segal maps, Proposition 7.2 of the source: every finite family of objects of the value at
  `⟨1⟩` is, up to equivalence, the family of entries of one object of the value at `⟨m⟩`, with
  any number of directions, and along no direction a bordism category is symmetric monoidal.
  This needs the room of `ℝ^∞`: two points have no disjoint embeddings in `ℝ^0`.
* Along no direction a bordism category exists. With any number of directions the choices do
  not matter: all bordism categories map by levelwise weak homotopy equivalences to completions
  of one replacement of the bordisms, they identify the same tuples of bordisms, and a map
  between two of them under the bordisms is a levelwise weak homotopy equivalence.
* When a replacement of the bordisms is complete, it is a bordism category and every bordism
  category receives the bordisms by levelwise weak homotopy equivalences.
* Two discrete points are no bordism category, under any map; neither are the cylinders on the
  spaces of tuples of bordisms, whose values are not complete; neither, with a direction, are
  the spaces of tuples of bordisms themselves.

The last tests are three values. With any number of directions the value at `⟨0⟩`, the unit of
the symmetric monoidal structure, has only one object up to equivalence. A bordism category of
bordisms of dimension zero cut along no direction tells the point from the empty bordism. With
more directions than the dimension of the bordisms, outside the source's range, every object is
equivalent to the image of a tuple of empty bordisms.
-/

namespace HigherBord

namespace BordGammaSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace
open CategoryTheory.Limits (Pi.lift Pi.π)

variable {n d : ℕ}

/-! ### Replacement and completion -/

/-- Cut along at least one direction, the `Γ`-object of bordisms has no value-by-value
completion itself: a space that is completed is a fold Segal space, whose levels are Kan
complexes, and the levels of the spaces of bordisms with two intervals in a direction are
not. -/
theorem not_exists_isCompletion_pBordGamma (n d : ℕ) :
    ¬ ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) (i : PBordGamma n (d + 1) ⟶ C),
      ∀ m, IsCompletion (i.app m) :=
  PBordGamma.not_exists_isCompletion n d

/-- The `Γ`-object of bordisms always has a replacement: a `Γ`-object all of whose levels are
Kan complexes, with a map from the bordisms that is a weak homotopy equivalence at every
level. -/
theorem exists_isWeakEquivalence_kanComplex (n d : ℕ) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m K, SSet.KanComplex ((P.obj m).obj K) :=
  exists_isWeakEquivalence_app_app_kanComplex (PBordGamma n d)

/-- A value-by-value completion of a replacement of the `Γ`-object of bordisms is a bordism
category, with the composite as its structure map. -/
theorem exists_eq_comp_of_isCompletion {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (j : PBordGamma n d ⟶ P) (c : P ⟶ C) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hc : ∀ m, IsCompletion (c.app m)) :
    ∃ B : BordGamma n d,
      (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordGamma n d ⟶ C) =
        ⟨C, j ≫ c⟩ :=
  ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩, rfl⟩

/-- A bordism category exists exactly when some replacement of the `Γ`-object of bordisms can
be completed value by value. -/
theorem nonempty_iff :
    Nonempty (BordGamma n d) ↔
      ∃ (P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P) (c : P ⟶ C),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (c.app m) :=
  ⟨fun ⟨B⟩ => let ⟨P, j, c, _, hj, hc⟩ := B.isCompletion
    ⟨P, B.obj, j, c, hj, hc⟩,
    fun ⟨P, C, j, c, hj, hc⟩ => ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩⟩⟩

/-- A value-by-value completion of the `Γ`-object of bordisms itself, where there is one, is a
bordism category: the bordisms are their own replacement. -/
theorem exists_eq_of_isCompletion {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (i : PBordGamma n d ⟶ C) (h : ∀ m, IsCompletion (i.app m)) :
    ∃ B : BordGamma n d,
      (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordGamma n d ⟶ C) =
        ⟨C, i⟩ :=
  ⟨⟨C, i, PBordGamma n d, 𝟙 _, i, Category.id_comp i, fun _ _ => isWeakEquivalence_id _, h⟩, rfl⟩

/-- Cut along no direction, the structure maps of a bordism category are completion maps: a
weak homotopy equivalence followed by a completion map is one. -/
theorem isCompletion_incl_zero (B : BordGamma n 0) (m : SegalGamma) :
    IsCompletion (B.incl.app m) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨hK, hw⟩ := (isCompletion_zero_iff _).1 (hc m)
  exact (isCompletion_zero_iff _).2 ⟨hK, (hj m _).comp hw⟩

/-- Cut along no direction, the bordism categories are the value-by-value completions of the
`Γ`-object of bordisms: the replacement changes nothing. -/
theorem exists_eq_iff_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0} (i : PBordGamma n 0 ⟶ C) :
    (∃ B : BordGamma n 0,
      (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, PBordGamma n 0 ⟶ C) =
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

/-- Every value of a bordism category is a complete `d`-fold Segal space. -/
theorem isCompleteNFoldSegal_obj (B : BordGamma n d) (m : SegalGamma) :
    IsCompleteNFoldSegal (B.obj.obj m) := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact (hc m).2.1

/-- The value at `⟨1⟩` of a bordism category is a completion of a replacement of the space of
bordisms: once a `1`-tuple is identified with its only entry, the structure map at `⟨1⟩` is a
weak homotopy equivalence at every level out of the space of bordisms, followed by a completion
map. -/
theorem exists_isCompletion_pBord (B : BordGamma n d) :
    ∃ (φ : (PBordGamma n d).obj (1 : ℕ) ≅ PBord n d) (Q : NUpleSimplicialSpace.{0} d)
      (q : PBord n d ⟶ Q) (i : Q ⟶ B.obj.obj (1 : ℕ)),
      (∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L),
        PBord.intervals ((φ.hom.app K).app L p) = PBordGamma.intervals p ∧
          PBord.total ((φ.hom.app K).app L p) = PBordGamma.total p 0) ∧
      φ.hom ≫ q ≫ i = B.incl.app (1 : ℕ) ∧ (∀ K, IsWeakEquivalence (q.app K)) ∧
        IsCompletion i := by
  obtain ⟨φ, hφ⟩ := PBordGammaSanity.exists_iso_one n d
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  refine ⟨φ, P.obj (1 : ℕ), φ.inv ≫ j.app (1 : ℕ), c.app (1 : ℕ), hφ, by simp, fun K => ?_,
    hc (1 : ℕ)⟩
  exact (isWeakEquivalence_of_isIso (φ.inv.app K)).comp (hj (1 : ℕ) K)

/-- The image of the tuple of empty bordisms is an object of every value of a bordism
category. -/
theorem nonempty_obj (B : BordGamma n d) (m : ℕ) : Nonempty (B.obj.obj m).Obj :=
  ⟨objMap (B.incl.app m) (PBordGamma.empty n d m)⟩

/-! ### The maps of the `Γ`-object -/

/-- The monoidal product of a bordism category is the disjoint union of bordisms: the map of a
bordism category over the fold map `⟨2⟩ ⟶ ⟨1⟩` carries the image of a pair of disjoint bordisms
to the image of one bordism, with the same intervals, whose total space is the union of the
total spaces of the two. -/
theorem exists_map_fold_incl (B : BordGamma n d) {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordGamma n d).obj (2 : ℕ)).obj K).obj L) :
    ∃ q : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L,
      PBordGamma.intervals q = PBordGamma.intervals p ∧
        PBordGamma.total q 0 = PBordGamma.total p 0 ∪ PBordGamma.total p 1 ∧
        ((B.obj.map PBordGammaSanity.fold).app K).app L (((B.incl.app (2 : ℕ)).app K).app L p) =
          ((B.incl.app (1 : ℕ)).app K).app L q :=
  ⟨_, (PBordGammaSanity.map_fold p).1, (PBordGammaSanity.map_fold p).2,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality PBordGammaSanity.fold)) p).symm⟩

/-- The symmetry of a bordism category exchanges the two bordisms: the map of a bordism category
over the swap of `⟨2⟩` carries the image of a pair of disjoint bordisms to the image of the pair
with its two entries exchanged. -/
theorem exists_map_swap_incl (B : BordGamma n d) {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordGamma n d).obj (2 : ℕ)).obj K).obj L) :
    ∃ q : (((PBordGamma n d).obj (2 : ℕ)).obj K).obj L,
      PBordGamma.total q 0 = PBordGamma.total p 1 ∧ PBordGamma.total q 1 = PBordGamma.total p 0 ∧
        ((B.obj.map PBordGammaSanity.swap).app K).app L (((B.incl.app (2 : ℕ)).app K).app L p) =
          ((B.incl.app (2 : ℕ)).app K).app L q :=
  ⟨_, (PBordGammaSanity.map_swap p).1, (PBordGammaSanity.map_swap p).2,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality PBordGammaSanity.swap)) p).symm⟩

/-- The Segal morphisms of a bordism category pick the entries of a tuple: the map of a bordism
category over `γ_β : ⟨m⟩ ⟶ ⟨1⟩` carries the image of a tuple of disjoint bordisms to the image
of its entry `β`. -/
theorem exists_map_segalMorphism_incl (B : BordGamma n d) {m : ℕ}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    ∃ q : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L,
      PBordGamma.intervals q = PBordGamma.intervals p ∧
        PBordGamma.total q 0 = PBordGamma.total p β ∧
        ((B.obj.map (SegalGamma.segalMorphism m β)).app K).app L
            (((B.incl.app m).app K).app L p) =
          ((B.incl.app (1 : ℕ)).app K).app L q :=
  ⟨_, PBordGammaSanity.intervals_map _ p, PBordGammaSanity.map_segalMorphism p β,
    (congrFun (congrArg (fun f => (f.app K).app L)
      (B.incl.naturality (SegalGamma.segalMorphism m β))) p).symm⟩

/-! ### Essential surjectivity and full faithfulness -/

/-- The classes of objects up to equivalence of a value of a bordism category are all classes
of tuples of bordisms, with any number of directions: a completion map reaches every class, and
a weak homotopy equivalence of the spaces of objects reaches every path component. -/
theorem surjective_quot_map (B : BordGamma n d) (m : SegalGamma) :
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

/-- Every object of a value of a bordism category is equivalent to the image of a tuple of
bordisms. -/
theorem exists_isEquivalentObj (B : BordGamma n (d + 1)) (m : SegalGamma)
    (y : (B.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordGamma n (d + 1)).obj m),
      IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) y := by
  have hB := isCompleteNFoldSegal_obj B m
  obtain ⟨q, hq⟩ := surjective_quot_map B m (Quot.mk _ y)
  induction q using Quot.ind with | _ x => ?_
  refine ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 ?_⟩
  exact congrArg (Quot.lift SSet.π₀.mk
    fun _ _ h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).1 h) hq

/-- Between the images of two objects of the replacement a bordism category has the arrows of
the replacement, up to Dwyer–Kan equivalence; the replacement has the levels of the spaces of
tuples of bordisms, up to weak homotopy equivalence. -/
theorem exists_isDwyerKanEquivalence_homSpaceMap (B : BordGamma n (d + 1)) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) (j : PBordGamma n (d + 1) ⟶ P)
      (c : P ⟶ B.obj), j ≫ c = B.incl ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ (m : SegalGamma) (x x' : (P.obj m).Obj),
          IsDwyerKanEquivalence (homSpaceMap (c.app m) x x') := by
  obtain ⟨P, j, c, hjc, hj, hc⟩ := B.isCompletion
  exact ⟨P, j, c, hjc, hj, fun m x x' => (hc m).2.2.2 x x'⟩

/-! ### No direction -/

/-- Cut along no direction a bordism category exists, for every `n`: the spaces of tuples of
bordisms are replaced, functorially, by Kan complexes that receive them by weak homotopy
equivalences. -/
theorem nonempty_zero (n : ℕ) : Nonempty (BordGamma n 0) :=
  let ⟨_, i, h⟩ := exists_isCompletion_app_zero (PBordGamma n 0)
  let ⟨B, _⟩ := exists_eq_of_isCompletion i h
  ⟨B⟩

/-- Cut along no direction, a value of a bordism category is a Kan complex and its structure
map is a weak homotopy equivalence from the space of tuples of bordisms. -/
theorem isWeakEquivalence_incl_zero (B : BordGamma n 0) (m : SegalGamma) :
    SSet.KanComplex ((B.obj.obj m).obj (op (zeroIndex 0))) ∧
      IsWeakEquivalence ((B.incl.app m).app (op (zeroIndex 0))) :=
  (isCompletion_zero_iff _).1 (isCompletion_incl_zero B m)

/-- Cut along no direction the bordism category is unique up to weak homotopy equivalence:
between the values of two of them there is a weak homotopy equivalence that carries one
structure map to the other up to homotopy. -/
theorem exists_isWeakEquivalence_zero (B B' : BordGamma n 0) (m : SegalGamma) :
    ∃ g : (B.obj.obj m).obj (op (zeroIndex 0)) ⟶ (B'.obj.obj m).obj (op (zeroIndex 0)),
      HomotopyClass.mk ((B.incl.app m).app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk ((B'.incl.app m).app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero (isCompletion_incl_zero B m)
    (isCompletion_incl_zero B' m)

/-- Cut along no direction, the value at `⟨0⟩` of a bordism category is weakly contractible, as
the unit of a symmetric monoidal structure must be: it is weakly equivalent to the space of
empty tuples of bordisms. -/
theorem isWeakEquivalence_toUnit_obj_zero (B : BordGamma n 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      ((B.obj.obj (0 : ℕ)).obj (op (zeroIndex 0)))) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_incl_zero B (0 : ℕ)).2).1
    (PBordGamma.isWeakEquivalence_toUnit_zero n 0 (op (zeroIndex 0)))

/-! ### The Segal maps -/

/-- What every bordism category inherits from the bordisms, with no hypothesis and with any
number of directions: at the level of objects any finitely many bordisms, whatever their
intervals and however they meet, are, up to paths, the entries of one tuple of disjoint
bordisms. -/
theorem exists_tuple_π₀_entry_eq (n d m : ℕ)
    (q : Fin m → ((PBord n d).obj (op (zeroIndex d))) _⦋0⦌) :
    ∃ x : (((PBordGamma n d).obj m).obj (op (zeroIndex d))) _⦋0⦌,
      ∀ β, SSet.π₀.mk ((PBordGamma.entry β (op (zeroIndex d))).app (op ⦋0⦌) x) =
        SSet.π₀.mk (q β) :=
  PBordGamma.exists_π₀_entry_eq_of_forall_len_eq_zero (fun _ => rfl) q

/-- The Segal maps of a bordism category are surjective on classes of objects, with any number
of directions: any `m` objects of its value at `⟨1⟩` are, up to equivalence, the entries of one
object of its value at `⟨m⟩`. For finitely many bordisms can be given common intervals and
moved apart in `ℝ^∞` along paths. -/
theorem exists_quot_mk_objMap_segalMorphism (B : BordGamma n d) (m : ℕ)
    (y : Fin m → (B.obj.obj (1 : ℕ)).Obj) :
    ∃ x : (B.obj.obj m).Obj, ∀ β, Quot.mk (IsEquivalentObj (B.obj.obj (1 : ℕ)))
      (objMap (B.obj.map (SegalGamma.segalMorphism m β)) x) = Quot.mk _ (y β) := by
  choose c hc using fun β => surjective_quot_map B (1 : ℕ) (Quot.mk _ (y β))
  choose z hz using fun β => Quot.exists_rep (c β)
  obtain ⟨x, hx⟩ := PBordGamma.exists_π₀_entry_eq_of_forall_len_eq_zero
    (K := op (zeroIndex d)) (fun _ => rfl)
    fun β => (PBordGamma.entry 0 (op (zeroIndex d))).app (op ⦋0⦌) (z β)
  refine ⟨objMap (B.incl.app m) x, fun β => ?_⟩
  have h := congrArg (SSet.mapπ₀ (PBordGamma.single (n := n) (op (zeroIndex d)))) (hx β)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have h1 : SSet.π₀.mk (objMap ((PBordGamma n d).map (SegalGamma.segalMorphism m β)) x) =
      SSet.π₀.mk (z β) := by
    refine Eq.trans ?_ (h.trans (congrArg SSet.π₀.mk
      (congrArg (fun g => g.app (op ⦋0⦌) (z β)) (PBordGamma.entry_single (op (zeroIndex d))))))
    exact congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) x)
      (PBordGamma.map_segalMorphism_app β (op (zeroIndex d))))
  have h2 : Quot.mk (IsEquivalentObj ((PBordGamma n d).obj (1 : ℕ)))
      (objMap ((PBordGamma n d).map (SegalGamma.segalMorphism m β)) x) = c β :=
    (congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj ((PBordGamma n d).obj (1 : ℕ))) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) h1).trans (hz β)
  rw [← hc β, ← h2]
  exact congrArg (Quot.mk _) (congrArg (fun g => (g.app (op (zeroIndex d))).app (op ⦋0⦌) x)
    (B.incl.naturality (SegalGamma.segalMorphism m β))).symm

/-- Proposition 7.2 of the source along no direction: the Segal maps of a bordism category are
weak homotopy equivalences, so it is a symmetric monoidal space. -/
theorem isSymmetricMonoidal_zero (B : BordGamma n 0) : IsSymmetricMonoidal B.obj := by
  refine ⟨fun m => (isCompleteNFoldSegal_obj B m).1, fun m K => ?_⟩
  obtain rfl : K = op (zeroIndex 0) := unop_injective (funext fun i => i.elim0)
  have : ∀ _ : Fin m, SSet.KanComplex ((B.obj.obj (1 : ℕ)).obj (op (zeroIndex 0))) := fun _ =>
    (isWeakEquivalence_incl_zero B (1 : ℕ)).1
  have hs : IsIso (PBordGamma.single (n := n) (op (zeroIndex 0))) :=
    ⟨PBordGamma.entry 0 _, PBordGamma.single_entry _, PBordGamma.entry_single _⟩
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_incl_zero B m).2 ?_
  have e : (B.incl.app m).app (op (zeroIndex 0)) ≫ (Pi.lift fun β : Fin m =>
      (B.obj.map (SegalGamma.segalMorphism m β)).app (op (zeroIndex 0))) =
      (Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β (op (zeroIndex 0))) ≫
        Limits.Pi.map fun _ : Fin m => PBordGamma.single (n := n) (op (zeroIndex 0)) ≫
          (B.incl.app (1 : ℕ)).app (op (zeroIndex 0)) := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    have hn := congrArg (fun g => g.app (op (zeroIndex 0)))
      (B.incl.naturality (SegalGamma.segalMorphism m β))
    simp only [NatTrans.comp_app] at hn
    simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
    rw [← hn, PBordGamma.map_segalMorphism_app, Category.assoc]
  rw [e]
  exact (PBordGamma.isWeakEquivalence_pi_lift_entry n m _).comp
    (@isWeakEquivalence_pi_map_of_kanComplex_target m _ _ this _ fun _ =>
      (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_incl_zero B (1 : ℕ)).2)

/-- In a fixed `V = ℝ^0` the Segal maps would fail to be surjective on classes: the point has
only one embedding there, so no two disjoint bordisms of dimension zero in `ℝ^0` both have a
point, while every bordism category of bordisms of dimension zero has an object at `⟨2⟩` both of
whose entries are equivalent to the image of the point. -/
theorem exists_pair_of_points (B : BordGamma 0 0) :
    (∀ M M' : Set (Total 0 0 0), M.Nonempty → M'.Nonempty → ¬ Disjoint M M') ∧
      ∃ (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)))
        (x : (B.obj.obj (2 : ℕ)).Obj), (PBordGamma.total p 0).Nonempty ∧
          ∀ β : Fin 2, Quot.mk (IsEquivalentObj (B.obj.obj (1 : ℕ)))
            (objMap (B.obj.map (SegalGamma.segalMorphism 2 β)) x) =
              Quot.mk _ (objMap (B.incl.app (1 : ℕ)) p) := by
  refine ⟨fun M M' ⟨a, ha⟩ ⟨b, hb⟩ h => Set.disjoint_left.1 h ha ?_, ?_⟩
  · rwa [show a = b from Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Fin.ext (by omega)
        exact ((Fin.sum_univ_one _).symm.trans a.2.2.2).trans
          (b.2.2.2.symm.trans (Fin.sum_univ_one _)))))]
  · obtain ⟨x, hx⟩ := exists_quot_mk_objMap_segalMorphism B 2 fun _ =>
      objMap (B.incl.app (1 : ℕ)) ((PBordGamma.single (op (zeroIndex 0))).app (op ⦋0⦌)
        (PBord.boxVertex fun i => i.elim0))
    exact ⟨(PBordGamma.single (op (zeroIndex 0))).app (op ⦋0⦌)
        (PBord.boxVertex fun i => i.elim0), x,
      PBord.total_boxVertex_zero_nonempty fun i => i.elim0, hx⟩

/-! ### Independence of the replacement and of the completion -/

/-- All bordism categories are completions of one `Γ`-object, with any number of directions:
there is one replacement `Q` of the `Γ`-object of bordisms such that every bordism category
maps, by weak homotopy equivalences at every level of every value, to a value-by-value
completion of `Q`, compatibly with the maps from the bordisms. -/
theorem exists_replacement_isCompletion (n d : ℕ) :
    ∃ (Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ Q),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ B : BordGamma n d, ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (a : B.obj ⟶ C)
          (g : Q ⟶ C), B.incl ≫ a = j ≫ g ∧ (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
            ∀ m, IsCompletion (g.app m) := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{0} d
  refine ⟨PBordGamma n d ⋙ W,
    (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft (PBordGamma n d) N,
    fun m K => by simpa using hN _ K, fun B => ⟨B.obj ⋙ W,
      (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft B.obj N, Functor.whiskerRight B.incl W,
      ?_, fun m K => by simpa using hN _ K, fun m => ?_⟩⟩
  · ext m : 2
    simpa using N.naturality (B.incl.app m)
  · obtain ⟨P, j, c, hjc, hj, hc⟩ := B.isCompletion
    have h := (hc m).map_kanReplacement (hj m) hW hN
    rw [← NatTrans.comp_app, hjc] at h
    exact h

/-- Two bordism categories are joined by a zigzag: they map by weak homotopy equivalences at
every level to two value-by-value completions of the same replacement of the bordisms,
compatibly with the maps from the bordisms. -/
theorem exists_zigzag_isCompletion (B B' : BordGamma n d) :
    ∃ (Q C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ Q)
      (g : Q ⟶ C) (g' : Q ⟶ C') (a : B.obj ⟶ C) (a' : B'.obj ⟶ C'),
      B.incl ≫ a = j ≫ g ∧ B'.incl ≫ a' = j ≫ g' ∧
        (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
        ∀ m, IsCompletion (g.app m) ∧ IsCompletion (g'.app m) := by
  obtain ⟨Q, j, -, h⟩ := exists_replacement_isCompletion n d
  obtain ⟨C, a, g, e, ha, hg⟩ := h B
  obtain ⟨C', a', g', e', ha', hg'⟩ := h B'
  exact ⟨Q, C, C', j, g, g', a, a', e, e', ha, ha', fun m => ⟨hg m, hg' m⟩⟩

/-- The classes of objects of a bordism category do not depend on the choices: two tuples of
bordisms have equivalent images in one bordism category exactly when they have in another. -/
theorem isEquivalentObj_incl_iff (B B' : BordGamma n d) (m : SegalGamma)
    (x x' : NUpleSimplicialSpace.Obj ((PBordGamma n d).obj m)) :
    IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) (objMap (B.incl.app m) x') ↔
      IsEquivalentObj (B'.obj.obj m) (objMap (B'.incl.app m) x) (objMap (B'.incl.app m) x') := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact (hc m).isEquivalentObj_comp_iff (hc' m) (hj m) (hj' m) x x'

/-- Every map of one bordism category to another under the bordisms is a weak homotopy
equivalence at every level of every value. -/
theorem isWeakEquivalence_app_of_incl_comp_eq (B B' : BordGamma n d) {h : B.obj ⟶ B'.obj}
    (w : B.incl ≫ h = B'.incl) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((h.app m).app K) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact (hc m).isWeakEquivalence_app_of_comp_eq (hc' m) (hj m) (hj' m) (NatTrans.congr_app w m) K

/-- Remark 5.25 of the source, as far as it is formal: when the spaces of bordisms are complete
once their levels are replaced, as the source says they are in dimensions `1` and `2`, the
replacement is a bordism category and every bordism category is the bordisms themselves up to
weak homotopy equivalence at every level. -/
theorem exists_eq_and_isWeakEquivalence_incl_of_isCompleteNFoldSegal
    {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (j : PBordGamma n d ⟶ P)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hP : ∀ m, IsCompleteNFoldSegal (P.obj m)) :
    (∃ B : BordGamma n d,
      (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordGamma n d ⟶ C) =
        ⟨P, j⟩) ∧
      ∀ (B : BordGamma n d) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((B.incl.app m).app K) := by
  refine ⟨⟨⟨P, j, P, j, 𝟙 P, Category.comp_id j, hj,
    fun m => (isCompletion_id_iff _).2 (hP m)⟩, rfl⟩, fun B m K => ?_⟩
  obtain ⟨C, i, Q, q, c, rfl, hq, hc⟩ := B
  exact (hc m).isWeakEquivalence_comp_app_of_isCompleteNFoldSegal (hq m) (hj m) (hP m) K

/-- Conversely, a bordism category whose structure map is a weak homotopy equivalence at every
level is itself a complete replacement of the bordisms. -/
theorem exists_isCompleteNFoldSegal_of_isWeakEquivalence_incl (B : BordGamma n d)
    (h : ∀ m K, IsWeakEquivalence ((B.incl.app m).app K)) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompleteNFoldSegal (P.obj m) :=
  ⟨B.obj, B.incl, h, isCompleteNFoldSegal_obj B⟩

/-! ### Values: the unit -/

/-- With any number of directions, the value at `⟨0⟩` of a bordism category has only one
object up to equivalence, as the unit of a symmetric monoidal structure must: its classes of
objects are those of the empty tuples of bordisms, which form a connected space. -/
theorem subsingleton_quot_obj_zero (B : BordGamma n d) :
    Subsingleton (Quot (IsEquivalentObj (B.obj.obj (0 : ℕ)))) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := surjective_quot_map B (0 : ℕ) a
  obtain ⟨b', rfl⟩ := surjective_quot_map B (0 : ℕ) b
  congr 1
  induction a' using Quot.ind with | _ x => ?_
  induction b' using Quot.ind with | _ y => ?_
  have h := π₀_mk_eq_of_isWeakEquivalence_toUnit
    (PBordGamma.isWeakEquivalence_toUnit_zero n d (op (zeroIndex d))) x y
  exact congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj ((PBordGamma n d).obj (0 : ℕ))) v)
    fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) h

/-! ### Which `Γ`-objects under the bordisms are bordism categories -/

/-- Cut along no direction, the `Γ`-object of bordisms is itself a bordism category, through its
identity map, exactly when all its values are complete, that is, Kan complexes: a complete
space is its own completion. -/
theorem exists_eq_id_iff_zero :
    (∃ B : BordGamma n 0,
      (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, PBordGamma n 0 ⟶ C) =
        ⟨PBordGamma n 0, 𝟙 _⟩) ↔
      ∀ m, IsCompleteNFoldSegal ((PBordGamma n 0).obj m) :=
  (exists_eq_iff_zero (𝟙 (PBordGamma n 0))).trans
    (forall_congr' fun m => isCompletion_id_iff ((PBordGamma n 0).obj m))

/-- Cut along at least one direction, the `Γ`-object of bordisms is not literally a bordism
category under any map from itself, only for the technical reason that its levels are not Kan
complexes. Up to weak homotopy equivalence at every level it is one whenever the replaced
levels are complete, as `exists_eq_and_isWeakEquivalence_incl_of_isCompleteNFoldSegal` shows. -/
theorem not_exists_obj_eq_pBordGamma (n d : ℕ) :
    ¬ ∃ B : BordGamma n (d + 1), B.obj = PBordGamma n (d + 1) := by
  rintro ⟨B, hB⟩
  have h := (isCompleteNFoldSegal_obj B (0 : ℕ)).1
  rw [hB] at h
  exact PBordGamma.not_isNFoldSegal n d h

/-- Two discrete points are not a bordism category under any map from the `Γ`-object of
bordisms, although they are complete at every value: the value at `⟨0⟩` of a bordism category
has only one object up to equivalence. -/
theorem not_exists_obj_eq_const_bool (n d : ℕ) :
    ¬ ∃ B : BordGamma n d,
      B.obj = (Functor.const SegalGamma).obj (const d (discrete.obj Bool)) := by
  rintro ⟨B, hB⟩
  have h := subsingleton_quot_obj_zero B
  rw [hB] at h
  exact Bool.false_ne_true (congrArg
    (Quot.lift (fun x : (const d (discrete.obj Bool)).Obj => x)
      fun _ _ e => eq_of_isEquivalentObj_const_discrete e)
    (h.elim (Quot.mk _ false) (Quot.mk _ true)))

/-- The map from the `Γ`-object of bordisms to two discrete points that sends everything to one
of them does not make the two points a bordism category: the other point is equivalent to no
image of a tuple of bordisms. -/
theorem ne_toConstGamma (B : BordGamma n d) :
    (⟨B.obj, B.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d, PBordGamma n d ⟶ C) ≠
      ⟨_, toConstGamma (PBordGamma n d) (K := discrete.obj Bool) false⟩ := fun e =>
  not_exists_obj_eq_const_bool n d ⟨B, congrArg Sigma.fst e⟩

/-- The cylinders on the spaces of tuples of bordisms cut along no direction receive them by
Dwyer–Kan equivalences, the inclusions of their ends, and still are not a bordism category,
under any map: the cylinder on the space of empty tuples is not complete. -/
theorem not_exists_obj_eq_cylinder (n : ℕ) :
    (∀ m : SegalGamma, IsDwyerKanEquivalence ((cylinderIncl 0).app ((PBordGamma n 0).obj m))) ∧
      ¬ ∃ B : BordGamma n 0, B.obj = PBordGamma n 0 ⋙ cylinder 0 := by
  refine ⟨fun m => isDwyerKanEquivalence_cylinderIncl_zero _, ?_⟩
  rintro ⟨B, hB⟩
  have h := isCompleteNFoldSegal_obj B (0 : ℕ)
  rw [hB] at h
  exact not_isCompleteNFoldSegal_cylinder_zero _ (PBordGamma.empty n 0 0) h

/-! ### Values: dimension zero, and more directions than the dimension -/

/-- Cut along no direction, a bordism category of bordisms of dimension zero tells the point
from the empty bordism: the images of the empty bordism and of a bordism with a point are not
equivalent objects of its value at `⟨1⟩`, since in the space of bordisms they lie in different
path components. -/
theorem exists_not_isEquivalentObj_zero (B : BordGamma 0 0) :
    ∃ x y : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)),
      PBordGamma.total x 0 = ∅ ∧ (PBordGamma.total y 0).Nonempty ∧
        ¬ IsEquivalentObj (B.obj.obj (1 : ℕ)) (objMap (B.incl.app (1 : ℕ)) x)
          (objMap (B.incl.app (1 : ℕ)) y) :=
  ⟨(PBordGamma.single (op (zeroIndex 0))).app (op ⦋0⦌) (PBord.emptyVertex 0 0 (op (zeroIndex 0))),
    (PBordGamma.single (op (zeroIndex 0))).app (op ⦋0⦌) (PBord.boxVertex fun i => i.elim0),
    PBord.total_emptyVertex 0 0 (op (zeroIndex 0)),
    PBord.total_boxVertex_zero_nonempty fun i => i.elim0, fun h =>
    PBordGamma.mk_single_ne_mk_single (PBord.total_emptyVertex 0 0 (op (zeroIndex 0)))
      (PBord.total_boxVertex_zero_nonempty fun i => i.elim0)
      ((isWeakEquivalence_incl_zero B (1 : ℕ)).2.bijective_mapπ₀.1
        ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm)))⟩

/-- With more directions than the dimension of the bordisms, outside the source's range
`d ≤ n`, every object of a bordism category is equivalent to the image of a tuple of empty
bordisms: at the level of objects the entries of a tuple of bordisms of dimension `n < d` are
empty, since a manifold of dimension `n` with a point has no submersion onto `ℝ^d`. -/
theorem exists_isEquivalentObj_total_eq_empty (h : n < d + 1) (B : BordGamma n (d + 1)) (m : ℕ)
    (y : (B.obj.obj m).Obj) :
    ∃ x : NUpleSimplicialSpace.Obj ((PBordGamma n (d + 1)).obj m),
      (∀ β : Fin m, PBordGamma.total x β = ∅) ∧
        IsEquivalentObj (B.obj.obj m) (objMap (B.incl.app m) x) y := by
  obtain ⟨x, hx⟩ := exists_isEquivalentObj B m y
  exact ⟨x, fun β => PBordGamma.total_eq_empty_of_lt 0 (by simpa using h) rfl x β, hx⟩

end BordGammaSanity

end HigherBord
