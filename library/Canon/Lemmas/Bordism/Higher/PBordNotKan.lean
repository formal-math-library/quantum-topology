import Canon.Lemmas.Bordism.Higher.IntervalNotKan
import Canon.Lemmas.Bordism.Higher.EmptyComponent
import Canon.Bordism.Higher.Gamma
import Canon.HigherCat.DwyerKan
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.NFold

/-!
# The levels of the spaces of bordisms are not Kan complexes

A level of the `d`-uple simplicial space of bordisms with at least two intervals in some
direction is not a Kan complex: the horn of `Canon.Lemmas.Bordism.Higher.IntervalNotKan`, with
empty manifolds, has no filler.  Hence the space of bordisms with `d ≥ 1` directions is not a
`d`-fold Segal space in the sense of `HigherCat.IsNFoldSegal`, whose levels are Kan complexes,
and no completion of it exists in the sense of `HigherCat.IsCompletion`: the spaces of bordisms
have to be replaced levelwise, up to weak homotopy equivalence, before they are completed.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherBord

variable (n : ℕ) {d : ℕ}

/-- The horn `Λ[3, 0]` in a level of the space of bordisms formed by the empty manifold with
the intervals `hornInt` in every direction. -/
def PBord.badHorn (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (Λ[3, 0] : SSet.{0}) ⟶ (PBord n d).obj K where
  app m := TypeCat.ofHom fun x =>
    ⟨(fun i => hornInt (K.unop i).len x, ∅),
      ⟨0, PBordSimplex.empty 0 n fun i => hornInt (K.unop i).len x, rfl, Set.image_empty _⟩⟩
  naturality m m' g := by
    ext x
    refine Subtype.ext (Prod.ext (funext fun i => hornInt_map _ g x) ?_)
    rfl

/-- The map from a level of the space of bordisms to the level of the space of intervals that
keeps the intervals in the direction `i`. -/
def PBord.intervalMap (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d) :
    (PBord n d).obj K ⟶ Int.obj (op (K.unop i)) where
  app _ := TypeCat.ofHom fun p => p.1.1 i
  naturality _ _ _ := rfl

/-- A level of the space of bordisms with at least two intervals in some direction is not a
Kan complex. -/
theorem PBord.not_kanComplex (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d)
    (hi : 0 < (K.unop i).len) : ¬ SSet.KanComplex ((PBord n d).obj K) := by
  intro h
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (PBord.badHorn n K)
  refine Int.not_exists_filler _ hi ⟨σ ≫ PBord.intervalMap n K i, ?_⟩
  rw [← Category.assoc, ← hσ]
  rfl

/-- The space of `n`-dimensional bordisms cut along `d + 1 ≥ 1` directions is not a fold Segal
space in the sense of `HigherCat.IsNFoldSegal`: its levels are not all Kan complexes. -/
theorem PBord.not_isNFoldSegal (d : ℕ) : ¬ IsNFoldSegal (PBord n (d + 1)) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice (PBord n (d + 1)) 0 fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  refine PBord.not_kanComplex n (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)) 0 ?_ h1
  simp [sliceFunctor]

/-- The horn `Λ[3, 0]` in a level of the space of empty tuples of bordisms, the value at `⟨0⟩`
of the `Γ`-object of bordisms, formed by the intervals `hornInt` in every direction. -/
def PBordGamma.badHorn (d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (Λ[3, 0] : SSet.{0}) ⟶ ((PBordGamma n d).obj (0 : ℕ)).obj K where
  app m := TypeCat.ofHom fun x =>
    ⟨(fun i => hornInt (K.unop i).len x, fun β => β.elim0),
      ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
  naturality m m' g := by
    ext x
    refine Subtype.ext (Prod.ext (funext fun i => hornInt_map _ g x) (funext fun β => β.elim0))

/-- The map from a level of the space of empty tuples of bordisms to the level of the space of
intervals that keeps the intervals in the direction `i`. -/
def PBordGamma.intervalMap (d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d) :
    ((PBordGamma n d).obj (0 : ℕ)).obj K ⟶ Int.obj (op (K.unop i)) where
  app _ := TypeCat.ofHom fun p => p.1.1 i
  naturality _ _ _ := rfl

/-- The value at `⟨0⟩` of the `Γ`-object of bordisms cut along `d + 1 ≥ 1` directions is not a
fold Segal space in the sense of `HigherCat.IsNFoldSegal`: its levels are not all Kan
complexes. -/
theorem PBordGamma.not_isNFoldSegal (d : ℕ) :
    ¬ IsNFoldSegal ((PBordGamma n (d + 1)).obj (0 : ℕ)) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice ((PBordGamma n (d + 1)).obj (0 : ℕ)) 0 fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  have h2 : SSet.KanComplex (((PBordGamma n (d + 1)).obj (0 : ℕ)).obj
      (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌))) := h1
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling
    (PBordGamma.badHorn n (d + 1) (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)))
  refine Int.not_exists_filler _ ?_ ⟨σ ≫ PBordGamma.intervalMap n (d + 1) _ 0, ?_⟩
  · simp [sliceFunctor]
  · rw [← Category.assoc, ← hσ]
    rfl

/-- The `Γ`-object of `n`-dimensional bordisms cut along `d + 1 ≥ 1` directions has no
value-by-value completion in the sense of `HigherCat.IsCompletion`: the spaces of tuples of
bordisms are not fold Segal spaces with Kan complexes as levels, so no map out of them is a
completion map. -/
theorem PBordGamma.not_exists_isCompletion (d : ℕ) :
    ¬ ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) (i : PBordGamma n (d + 1) ⟶ C),
      ∀ m, IsCompletion (i.app m) :=
  fun ⟨_, _, h⟩ => PBordGamma.not_isNFoldSegal n d (h (0 : ℕ)).1

/-- The horn `Λ[3, 0]`, in any universe, in a level of the space of empty tuples of framed
bordisms, the value at `⟨0⟩` of the `Γ`-object of framed bordisms, formed by the intervals
`hornInt` in every direction. -/
def PBordFrGamma.badHorn (d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (Λ[3, 0] : SSet.{v}) ⟶
      SSet.uliftFunctor.{v, 0}.obj (((PBordFrGamma n d).obj (0 : ℕ)).obj K) where
  app m := TypeCat.ofHom fun x => ULift.up
    ⟨(fun i => hornInt (K.unop i).len x, fun β => β.elim0),
      ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
  naturality m m' g := by
    ext x
    refine congrArg ULift.up (Subtype.ext
      (Prod.ext (funext fun i => hornInt_map _ g x) (funext fun β => β.elim0)))

/-- The map from a level of the space of empty tuples of framed bordisms, lifted to any
universe, to the lifted level of the space of intervals that keeps the intervals in the
direction `i`. -/
def PBordFrGamma.intervalMap (d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d) :
    SSet.uliftFunctor.{v, 0}.obj (((PBordFrGamma n d).obj (0 : ℕ)).obj K) ⟶
      SSet.uliftFunctor.{v, 0}.obj (Int.obj (op (K.unop i))) where
  app _ := TypeCat.ofHom fun p => ULift.up (p.down.1.1 i)
  naturality _ _ _ := rfl

/-- The value at `⟨0⟩` of the `Γ`-object of framed bordisms cut along `d + 1 ≥ 1` directions,
lifted to any universe, is not a fold Segal space in the sense of `HigherCat.IsNFoldSegal`:
its levels are not all Kan complexes. -/
theorem PBordFrGamma.not_isNFoldSegal_ulift (d : ℕ) :
    ¬ IsNFoldSegal ((PBordFrGamma n (d + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0}).obj (0 : ℕ)) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice ((PBordFrGamma n (d + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0}).obj (0 : ℕ)) 0
          fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  have h2 : SSet.KanComplex (SSet.uliftFunctor.{v, 0}.obj
      (((PBordFrGamma n (d + 1)).obj (0 : ℕ)).obj
        (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)))) := h1
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling
    (PBordFrGamma.badHorn.{v} n (d + 1) (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)))
  refine Int.not_exists_filler_ulift.{v} _ ?_
    ⟨σ ≫ PBordFrGamma.intervalMap.{v} n (d + 1) _ 0, ?_⟩
  · simp [sliceFunctor]
  · rw [← Category.assoc, ← hσ]
    rfl

/-- The value at `⟨0⟩` of the `Γ`-object of framed bordisms cut along `d + 1 ≥ 1` directions
is not a fold Segal space in the sense of `HigherCat.IsNFoldSegal`. -/
theorem PBordFrGamma.not_isNFoldSegal (d : ℕ) :
    ¬ IsNFoldSegal ((PBordFrGamma n (d + 1)).obj (0 : ℕ)) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice ((PBordFrGamma n (d + 1)).obj (0 : ℕ)) 0 fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  have h2 : SSet.KanComplex (((PBordFrGamma n (d + 1)).obj (0 : ℕ)).obj
      (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌))) := h1
  let b : (Λ[3, 0] : SSet.{0}) ⟶ ((PBordFrGamma n (d + 1)).obj (0 : ℕ)).obj
      (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)) :=
    { app := fun m => TypeCat.ofHom fun x =>
        ⟨(fun i => hornInt _ x, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
      naturality := fun m m' g => by
        ext x
        exact Subtype.ext
          (Prod.ext (funext fun i => hornInt_map _ g x) (funext fun β => β.elim0)) }
  let π : ((PBordFrGamma n (d + 1)).obj (0 : ℕ)).obj
      (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)) ⟶
        Int.obj (op ((sliceFunctor (0 : Fin (d + 1)) fun _ => ⦋0⦌).obj ⦋1⦌ 0)) :=
    { app := fun _ => TypeCat.ofHom fun p => p.1.1 0
      naturality := fun _ _ _ => rfl }
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling b
  refine Int.not_exists_filler _ ?_ ⟨σ ≫ π, ?_⟩
  · simp [sliceFunctor]
  · rw [← Category.assoc, ← hσ]
    rfl

end HigherBord
