import Canon.CategoryTheory.Enriched.Tensoring
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

universe u

open CategoryTheory Simplicial SimplicialCategory

namespace HT.Witnesses.CategoryTheory.Enriched.Tensoring

/-- The nerve of the codiscrete category on a type `X`. -/
abbrev cNerve (X : Type u) : SSet.{u} := nerve (Codiscrete X)

/-- The map of nerves of codiscrete categories induced by a function on vertices. -/
def cMap {X Y : Type u} (f : X → Y) : cNerve X ⟶ cNerve Y where
  app _ := TypeCat.ofHom fun x => Codiscrete.functor fun k => f (x.obj k).as

/-- The two-element type in universe `u`. -/
abbrev Two : Type u := ULift.{u} Bool

/-- The total space `N(B × I)` of the trivial `𝕀`-bundle over `N(B)`. -/
abbrev totalSpace : SSet.{u} := cNerve (Two.{u} × Two.{u})

/-- The base `N(B)`, the nerve of the codiscrete category on two objects. -/
abbrev base : SSet.{u} := cNerve Two.{u}

/-- The projection `p : N(B × I) ⟶ N(B)`. -/
def proj : totalSpace.{u} ⟶ base.{u} := cMap Prod.fst

/-- The section `s : N(B) ⟶ N(B × I)`, `b ↦ (b, 0)`. -/
def sect : base.{u} ⟶ totalSpace.{u} := cMap fun b => (b, ⟨false⟩)

/-- The fibrewise contraction `𝕀 × N(B × I) ⟶ N(B × I)`, `(t, (b, i)) ↦ (b, t = 0 ? i : 0)`,
as a `HomObj`. -/
def contraction : Functor.HomObj totalSpace.{u} totalSpace.{u} SSet.coherentIso.{u} where
  app _ a := TypeCat.ofHom fun x => Codiscrete.functor fun k =>
    ((x.obj k).as.1, ⟨!(a.obj k).as.down && (x.obj k).as.2.down⟩)

/-- The trivial `𝕀`-bundle `N(B × I) ⟶ N(B)` with its zero section is a split fiber homotopy
equivalence in the simplicial category `SSet`: the homotopy contracts each fibre `𝕀` onto `0`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §1.2.
See more: Lurie, Kerodon, Corollary 1.5.5.5 (Tag 006Z) (the projection `B × 𝕀 ⟶ B`). -/
def splitFiberHomotopyEquiv_trivialBundle :
    SplitFiberHomotopyEquiv (C := SSet.{u}) proj sect where
  section_comp := rfl
  homotopy := (Functor.functorHomEquiv _ _ _).symm contraction
  homotopy_x₀ := Functor.functorHom_ext fun _ _ => by ext <;> rfl
  homotopy_x₁ := Functor.functorHom_ext fun _ _ => by ext <;> rfl
  homotopy_comp := by
    ext
    rfl

/-- The model is not the identity case: `s ∘ p ≠ 1_E`, since `s ∘ p` moves the vertex
`(0, 1)` to `(0, 0)`, so the homotopy `α` is not constant. -/
theorem proj_comp_sect_ne_id : proj.{u} ≫ sect.{u} ≠ 𝟙 totalSpace.{u} := fun h => by
  let v : Codiscrete (Two.{u} × Two.{u}) := ⟨(⟨false⟩, ⟨true⟩)⟩
  have := congrArg (fun g => ((g.app (Opposite.op ⦋0⦌)
    (ComposableArrows.mk₀ v)).obj 0).as.2.down) h
  exact Bool.false_ne_true this

end HT.Witnesses.CategoryTheory.Enriched.Tensoring
