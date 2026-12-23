import Canon.Bordism.Higher.Structured
import Canon.HigherCat.DwyerKan
import Canon.Lemmas.Bordism.Higher.FramedVertex
import Canon.Lemmas.Bordism.Higher.GammaEntry
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.Higher.IntervalNotKan
import Canon.Lemmas.HigherCat.Contractible

/-!
# Tuples of empty structured bordisms

Over any intervals the tuple of empty bordisms carries an `(X, E)`-structure, the only one. It
gives a map from each level of the spaces of intervals to the same level of each value of the
`Γ`-object of structured bordisms, a section of the map that keeps the intervals. Three facts
about the `Γ`-object of structured bordisms follow.

* A level all of whose tuples are empty is weakly contractible, being a retract of a level of
  the spaces of intervals: so are the levels of the value at `⟨0⟩`, and all levels when no fibre
  of the bundle has the dimension of the bordisms.
* A level with two intervals in some direction is not a Kan complex: the horn of
  `Canon.Lemmas.Bordism.Higher.IntervalNotKan`, with empty tuples, has no filler. So, cut along
  at least one direction, no value is a fold Segal space and the `Γ`-object has no
  value-by-value completion.
* In dimension zero a tuple with an empty entry and a tuple whose entry at the same place has a
  point lie in different path components, as their underlying bordisms do; the framed point of
  dimension zero has a point.

## Main definitions

* `HigherBord.PBordStrGamma.emptySimplex F E n m I`: the `m`-tuple of empty structured bordisms
  with the intervals `I`.
* `HigherBord.PBordStrGamma.empty F E n d m`: the `m`-tuple of empty structured bordisms with
  unit intervals, an object of the value at `⟨m⟩`.
-/

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory Bundle

namespace HigherBord

namespace PBordStrGamma

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (n : ℕ) {d : ℕ}

/-- The `m`-tuple of empty structured bordisms with the intervals `I`, a simplex of a level of
the value at `⟨m⟩` of the `Γ`-object of structured bordisms. -/
def emptySimplex (m : ℕ) {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    (((PBordStrGamma F E n d).obj m).obj K).obj L :=
  ⟨(I, fun _ => ∅), ⟨0, fun _ => StrSimplex.exists_graphInf_eq_empty F E 0 n I⟩,
    fun _ _ _ => by
      change Disjoint (GraphInf.support F E ∅) (GraphInf.support F E ∅)
      rw [GraphInf.support, Set.image_empty]
      exact Set.disjoint_empty _⟩

variable (d) in
/-- The `m`-tuple of empty structured bordisms with the unit interval in every direction: an
object of the value at `⟨m⟩` of the `Γ`-object of structured bordisms. For `m = 0` it is the
empty tuple. -/
def empty (m : ℕ) : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj m) :=
  emptySimplex F E n m fun _ => IntSimplex.unitFamily 0 0

/-- The map from a level of a value of the `Γ`-object of structured bordisms to the level of
the spaces of intervals that keeps the intervals of a tuple. -/
def intervalsMap (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordStrGamma F E n d).obj m).obj K ⟶ (IntN d).obj K where
  app _ := TypeCat.ofHom fun p => p.1.1
  naturality _ _ _ := rfl

/-- The map from a level of the spaces of intervals to the level of a value of the `Γ`-object
of structured bordisms that sends intervals to the tuple of empty bordisms over them. -/
def emptyMap (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (IntN d).obj K ⟶ ((PBordStrGamma F E n d).obj m).obj K where
  app _ := TypeCat.ofHom fun I => emptySimplex F E n m I
  naturality _ _ _ := rfl

/-- A level of a value of the `Γ`-object of structured bordisms in which every entry of every
tuple is empty is weakly contractible: it is a retract of the level of the spaces of
intervals. -/
theorem isWeakEquivalence_toUnit_of_forall_eq_empty (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (p : (((PBordStrGamma F E n d).obj m).obj K).obj L)
      (β : Fin m), p.1.2 β = ∅) :
    IsWeakEquivalence (toUnit (((PBordStrGamma F E n d).obj m).obj K)) := by
  refine isWeakEquivalence_toUnit_of_retract (intervalsMap F E n m K) (emptyMap F E n m K) ?_
    (IntN.isWeakEquivalence_toUnit d K)
  ext L p
  exact Subtype.ext (Prod.ext rfl (funext fun β => (h L p β).symm))

variable (d) in
/-- Every level of the value at `⟨0⟩` of the `Γ`-object of structured bordisms is weakly
contractible: an empty tuple is determined by its intervals. -/
theorem isWeakEquivalence_toUnit_zero (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((PBordStrGamma F E n d).obj (0 : ℕ)).obj K)) :=
  isWeakEquivalence_toUnit_of_forall_eq_empty F E n 0 K fun _ _ β => β.elim0

variable {F E n} in
/-- When no fibre of the bundle has the dimension of the bordisms, every entry of every tuple
of structured bordisms is empty. -/
theorem eq_empty_of_finrank_ne (h : ∀ x, Module.finrank ℝ (E x) ≠ n) {m : ℕ}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma F E n d).obj m).obj K).obj L) (β : Fin m) : p.1.2 β = ∅ := by
  obtain ⟨⟨r, hσ⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hσ β
  rw [← hG]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨q, rfl⟩
  exact h _ (σ.finrank_fibre ⟨q.1.1, q.2.1⟩)

variable {F E n} in
/-- When no fibre of the bundle has the dimension of the bordisms, every level of every value
of the `Γ`-object of structured bordisms is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_finrank_ne (h : ∀ x, Module.finrank ℝ (E x) ≠ n) (m : ℕ)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((PBordStrGamma F E n d).obj m).obj K)) :=
  isWeakEquivalence_toUnit_of_forall_eq_empty F E n m K fun _ p β => eq_empty_of_finrank_ne h p β

/-- The horn `Λ[3, 0]` in a level of a value of the `Γ`-object of structured bordisms formed by
the tuples of empty bordisms with the intervals `hornInt` in every direction. -/
def badHorn (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (Λ[3, 0] : SSet.{0}) ⟶ ((PBordStrGamma F E n d).obj m).obj K where
  app _ := TypeCat.ofHom fun x => emptySimplex F E n m fun i => hornInt (K.unop i).len x
  naturality _ _ g := by
    ext x
    exact Subtype.ext (Prod.ext (funext fun i => hornInt_map _ g x) rfl)

/-- The map from a level of a value of the `Γ`-object of structured bordisms to the level of
the space of intervals that keeps the intervals in the direction `i`. -/
def intervalMap (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d) :
    ((PBordStrGamma F E n d).obj m).obj K ⟶ Int.obj (op (K.unop i)) where
  app _ := TypeCat.ofHom fun p => p.1.1 i
  naturality _ _ _ := rfl

/-- A level of a value of the `Γ`-object of structured bordisms with at least two intervals in
some direction is not a Kan complex. -/
theorem not_kanComplex (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d)
    (hi : 0 < (K.unop i).len) : ¬ SSet.KanComplex (((PBordStrGamma F E n d).obj m).obj K) := by
  intro h
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (badHorn F E n m K)
  refine Int.not_exists_filler _ hi ⟨σ ≫ intervalMap F E n m K i, ?_⟩
  rw [← Category.assoc, ← hσ]
  rfl

/-- No value of the `Γ`-object of structured bordisms cut along `d + 1 ≥ 1` directions is a fold
Segal space in the sense of `HigherCat.IsNFoldSegal`: its levels are not all Kan complexes. -/
theorem not_isNFoldSegal (d m : ℕ) : ¬ IsNFoldSegal ((PBordStrGamma F E n (d + 1)).obj m) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice ((PBordStrGamma F E n (d + 1)).obj m) 0 fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  refine not_kanComplex F E n m (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)) 0 ?_ h1
  simp [sliceFunctor]

/-- The `Γ`-object of structured bordisms cut along `d + 1 ≥ 1` directions has no
value-by-value completion in the sense of `HigherCat.IsCompletion`: its values are not fold
Segal spaces with Kan complexes as levels, so no map out of them is a completion map. -/
theorem not_exists_isCompletion (d : ℕ) :
    ¬ ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
      (i : PBordStrGamma F E n (d + 1) ⟶ C), ∀ m, IsCompletion (i.app m) :=
  fun ⟨_, _, h⟩ => not_isNFoldSegal F E n d 0 (h (0 : ℕ)).1

variable {F E} in
/-- In every level of a value of the `Γ`-object of structured bordisms of dimension zero, a
tuple whose entry `β` is empty and a tuple whose entry `β` has a point lie in different path
components: forgetting the structures and keeping the entry `β` carries path components to
path components of the space of bordisms. -/
theorem mk_ne_mk_of_eq_empty {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} (β : Fin m)
    {x y : (((PBordStrGamma F E 0 d).obj m).obj K) _⦋0⦌} (hx : x.1.2 β = ∅)
    (hy : (y.1.2 β).Nonempty) : SSet.π₀.mk x ≠ SSet.π₀.mk y := fun h => by
  have h' := congrArg
    (SSet.mapπ₀ (((PBordStrGamma.forget F E 0 d).app m).app K ≫ PBordGamma.entry β K)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine PBord.mk_ne_mk_of_total_eq_empty ?_ ?_ h'
  · change GraphInf.support F E (x.1.2 β) = ∅
    rw [hx, GraphInf.support, Set.image_empty]
  · change (GraphInf.support F E (y.1.2 β)).Nonempty
    exact hy.image _

end PBordStrGamma

/-- The graph of the framed point of dimension zero is not empty: it contains the origin with
the zero vector. -/
theorem PBordFrGamma.nonempty_point_zero : ((PBordFrGamma.point 0).1.2 0).Nonempty :=
  ⟨_, ⟨⟨((0, fun i => i.elim0, ExtSimplex.vertex 0), 0), fun i => i.elim0,
    Submodule.zero_mem _⟩, rfl⟩⟩

end HigherBord
