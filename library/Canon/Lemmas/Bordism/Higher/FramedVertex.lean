import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.EmptyComponent
import Canon.Lemmas.Bordism.Higher.IntervalNotKan
import Canon.HigherCat.NFold

/-!
# The empty framed bordism and the levels of the space of framed bordisms

The empty family of bordisms carries a framing, the only one, over any intervals. This gives a
vertex of every level of the space of framed bordisms, and a horn of empty framed bordisms
without a filler: a level of the space of framed bordisms with at least two intervals in some
direction is not a Kan complex, as for the bordisms without framings. In dimension zero an
empty framed bordism and one with a point lie in different path components.

## Main definitions

* `HigherBord.PBordFr.emptySimplex n I`: the empty framed bordism with the intervals `I`.
* `HigherBord.PBordFr.emptyVertex n d K`: the empty framed bordism with unit intervals, a
  vertex of the level `K` of the space of framed bordisms.
* `HigherBord.PBordFr.boxVertex I`: the open box spanned by intervals `I`, framed by the
  coordinates, a vertex of the space of framed bordisms; for `d = 0` it is the point.

## Main results

* `HigherBord.PBordFr.not_isNFoldSegal`: the space of framed bordisms cut along at least one
  direction is not a fold Segal space with Kan complexes as levels.
* `HigherBord.PBordFr.mk_ne_mk_of_total_eq_empty`: an empty framed bordism of dimension zero
  and one with a point lie in different path components.
-/

open CategoryTheory Simplicial Opposite HigherCat Bundle

namespace HigherBord

section Empty

variable {r n d l : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable (F E) in
/-- Over any intervals there is a structured simplex with empty graph: the union of the empty
family of structured simplices. -/
theorem StrSimplex.exists_graphInf_eq_empty (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = I ∧ τ.graphInf = ∅ := by
  obtain ⟨τ, hI, hG⟩ := StrSimplex.exists_iUnion_graphInf I
    (fun β : Empty => (β.elim : StrSimplex F E r n d k l)) (fun β => β.elim) fun β => β.elim
  exact ⟨τ, hI, by rw [hG, Set.iUnion_of_empty]⟩

end Empty

namespace PBordFr

variable (n : ℕ) {d : ℕ}

/-- The empty framed bordism with the intervals `I`, a simplex of a level of the space of framed
`n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`. -/
def emptySimplex {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) : ((PBordFr n d).obj K).obj L :=
  ⟨(I, ∅), 0, StrSimplex.exists_graphInf_eq_empty _ _ 0 n I⟩

/-- The bordism under the empty framed bordism has no point. -/
theorem total_forget_emptySimplex {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len) :
    PBord.total (((PBordFr.forget n d).app K).app L (emptySimplex n I)) = ∅ :=
  Set.image_empty _

variable (d) in
/-- The empty framed bordism with the unit interval in every direction, a vertex of the level
`K` of the space of framed `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`. -/
def emptyVertex (K : (Fin d → SimplexCategory)ᵒᵖ) : ((PBordFr n d).obj K) _⦋0⦌ :=
  emptySimplex n fun i => IntSimplex.unitFamily (K.unop i).len 0

/-- The bordism under the empty framed bordism is the empty bordism. -/
theorem forget_emptyVertex (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFr.forget n d).app K).app (op ⦋0⦌) (emptyVertex n d K) = PBord.emptyVertex n d K :=
  Subtype.ext (Prod.ext rfl (Set.image_empty _))

/-- The open box spanned by the intervals `I`, embedded in `ℝ^0 × ℝ^d` and framed by the
coordinates, as a vertex of the level `K` of the space of framed `d`-dimensional bordisms
embedded in `ℝ^∞ × ℝ^d`. For `d = 0` it is the point. -/
noncomputable def boxVertex {K : (Fin d → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) : ((PBordFr d d).obj K) _⦋0⦌ :=
  ⟨(I, (StrSimplex.box I PUnit.unit (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).graphInf),
    ⟨0, _, rfl, rfl⟩⟩

/-- The bordism under the framed box is the box. -/
theorem forget_boxVertex {K : (Fin d → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) :
    ((PBordFr.forget d d).app K).app (op ⦋0⦌) (boxVertex I) = PBord.boxVertex I :=
  Subtype.ext (Prod.ext rfl (StrSimplex.image_graphInf _))

/-- The horn `Λ[3, 0]` in a level of the space of framed bordisms formed by the empty framed
bordism with the intervals `hornInt` in every direction. -/
def badHorn (K : (Fin d → SimplexCategory)ᵒᵖ) : (Λ[3, 0] : SSet.{0}) ⟶ (PBordFr n d).obj K where
  app m := TypeCat.ofHom fun x => emptySimplex n fun i => hornInt (K.unop i).len x
  naturality m m' g := by
    ext x
    refine Subtype.ext (Prod.ext (funext fun i => hornInt_map _ g x) ?_)
    rfl

/-- The map from a level of the space of framed bordisms to the level of the space of intervals
that keeps the intervals in the direction `i`. -/
def intervalMap (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d) :
    (PBordFr n d).obj K ⟶ Int.obj (op (K.unop i)) where
  app _ := TypeCat.ofHom fun p => p.1.1 i
  naturality _ _ _ := rfl

/-- A level of the space of framed bordisms with at least two intervals in some direction is
not a Kan complex. -/
theorem not_kanComplex (K : (Fin d → SimplexCategory)ᵒᵖ) (i : Fin d)
    (hi : 0 < (K.unop i).len) : ¬ SSet.KanComplex ((PBordFr n d).obj K) := by
  intro h
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (badHorn n K)
  refine Int.not_exists_filler _ hi ⟨σ ≫ intervalMap n K i, ?_⟩
  rw [← Category.assoc, ← hσ]
  rfl

/-- The space of framed `n`-dimensional bordisms cut along `d + 1 ≥ 1` directions is not a fold
Segal space in the sense of `HigherCat.IsNFoldSegal`: its levels are not all Kan complexes. -/
theorem not_isNFoldSegal (d : ℕ) : ¬ IsNFoldSegal (PBordFr n (d + 1)) := by
  intro h
  have h1 : SSet.KanComplex
      ((NUpleSimplicialSpace.slice (PBordFr n (d + 1)) 0 fun _ => ⦋0⦌) _⦋1⦌) :=
    (h.1 0 fun _ => ⦋0⦌).1 1
  refine not_kanComplex n (op ((sliceFunctor 0 fun _ => ⦋0⦌).obj ⦋1⦌)) 0 ?_ h1
  simp [sliceFunctor]

/-- In the space of framed bordisms of dimension zero, a framed bordism whose bordism is empty
and one whose bordism has a point lie in different path components: the forgetful map carries
path components to path components of the space of bordisms. -/
theorem mk_ne_mk_of_total_eq_empty {K : (Fin d → SimplexCategory)ᵒᵖ}
    {x y : ((PBordFr 0 d).obj K) _⦋0⦌}
    (hx : PBord.total (((PBordFr.forget 0 d).app K).app (op ⦋0⦌) x) = ∅)
    (hy : (PBord.total (((PBordFr.forget 0 d).app K).app (op ⦋0⦌) y)).Nonempty) :
    SSet.π₀.mk x ≠ SSet.π₀.mk y := fun h =>
  PBord.mk_ne_mk_of_total_eq_empty hx hy (by
    have h' := congrArg (SSet.mapπ₀ ((PBordFr.forget 0 d).app K)) h
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h')

/-- Without any box direction the empty framed bordism and the framed point lie in different
path components of the space of framed bordisms of dimension zero. -/
theorem mk_emptyVertex_ne_mk_boxVertex_zero {K : (Fin 0 → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin 0, IntSimplex (K.unop i).len 0) :
    SSet.π₀.mk (emptyVertex 0 0 K) ≠ SSet.π₀.mk (boxVertex I) :=
  mk_ne_mk_of_total_eq_empty (by rw [forget_emptyVertex]; rfl)
    (by rw [forget_boxVertex]; exact PBord.total_boxVertex_zero_nonempty I)

end PBordFr

end HigherBord
