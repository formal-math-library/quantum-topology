import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFibred
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Tensor
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers

/-!
# The family of homotopy categories of a Segal diagram over Segal's category

A diagram of bisimplicial spaces over `SegalGamma` with Segal rows, Segal columns at `⟨1⟩` and
the Segal condition at every `⟨k⟩` gives the family of homotopy categories of its rows, whose
Segal functors are equivalences. Its ground diagram, constant in the second direction on the
level `0`, is one as well, and maps to it.

## Main definitions and results

* `HigherCat.GammaFibred.IsSegalDiagram`
* `HigherCat.GammaFibred.hoFunctor`, `HigherCat.GammaFibred.hasSegalEquivalences_hoFunctor`
* `HigherCat.GammaFibred.ground`, `HigherCat.GammaFibred.groundMap`
* `HigherCat.GammaFibred.isHomotopyPullback_resMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.GammaFibred

variable (A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u}))

/-- Segal rows, Segal columns at `⟨1⟩`, and the Segal condition over `SegalGamma`. -/
structure IsSegalDiagram : Prop where
  /-- The rows are Segal spaces. -/
  row : ∀ (m : SegalGamma) (a : SimplexCategoryᵒᵖ), IsSegalSpace ((A.obj m).obj a)
  /-- The columns at `⟨1⟩` are Segal spaces. -/
  column : ∀ b : SimplexCategoryᵒᵖ,
    IsSegalSpace (A.obj ((1 : ℕ) : SegalGamma) ⋙ (evaluation _ _).obj b)
  /-- The values at `⟨k⟩` are products of those at `⟨1⟩`. -/
  segal : ∀ (k : ℕ) (a b : SimplexCategoryᵒᵖ), IsWeakEquivalence
    (Pi.lift fun β : Fin k => ((A.map (SegalGamma.segalMorphism k β)).app a).app b)

variable {A} (hA : IsSegalDiagram A)

/-- The homotopy categories of the rows, functorially. -/
noncomputable def hoFunctor : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj c := Cat.of (HoPoint (hA.row c.1 c.2))
  map {c d} f := Functor.toCatHom
    (HoPoint.map (hZ := hA.row c.1 c.2) (hZ' := hA.row d.1 d.2)
      ((A.map f.1).app c.2 ≫ (A.obj d.1).map f.2))
  map_id c := by
    refine Cat.Hom.ext ?_
    change HoPoint.map _ = 𝟭 _
    rw [← HoPoint.map_id]
    exact congrArg (HoPoint.map (hZ' := hA.row c.1 c.2)) (by simp)
  map_comp {c d e} f g := by
    refine Cat.Hom.ext ?_
    change HoPoint.map _ = HoPoint.map _ ⋙ HoPoint.map _
    rw [← HoPoint.map_comp]
    refine congrArg (HoPoint.map (hZ' := hA.row e.1 e.2)) ?_
    have := (A.map g.1).naturality f.2
    simp [reassoc_of% this]

/-- The map of rows at `⟨1⟩` of a map of simplices, as it occurs in the family. -/
abbrev resMap {n m : SimplexCategoryᵒᵖ}
    (A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})) (θ : n ⟶ m) :
    (A.obj ((1 : ℕ) : SegalGamma)).obj n ⟶
      (A.obj ((1 : ℕ) : SegalGamma)).obj m :=
  (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app n ≫ (A.obj ((1 : ℕ) : SegalGamma)).map θ

/-- It is the map of the bisimplicial space. -/
theorem resMap_eq {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    resMap A θ = (A.obj ((1 : ℕ) : SegalGamma)).map θ := by
  simp [resMap]

/-- The Segal functors of the family are equivalences. -/
theorem hasSegalEquivalences_hoFunctor : HasSegalEquivalences (hoFunctor hA) := fun k n => by
  refine HoPoint.isEquivalence_pi' (hA.row k n) (fun _ => hA.row (1 : ℕ) n) _ fun b => ?_
  have e : (fun a : Fin k => ((A.map (SegalGamma.segalMorphism k a)).app n ≫
      (A.obj ((1 : ℕ) : SegalGamma)).map (𝟙 n)).app b) =
      fun a : Fin k => ((A.map (SegalGamma.segalMorphism k a)).app n).app b := by
    funext a
    simp
  change IsWeakEquivalence (Pi.lift fun a : Fin k => ((A.map (SegalGamma.segalMorphism k a)).app n ≫
      (A.obj ((1 : ℕ) : SegalGamma)).map (𝟙 n)).app b)
  rw [e]
  exact hA.segal k n b

include hA in
/-- The rows at `⟨1⟩` of the two faces of a cover and of their common face form homotopy pullback
squares. -/
theorem isHomotopyPullback_resMap {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌}
    {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} (hc : PointedMorita.IsCover θ φ γ δ)
    (l : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback ((resMap A θ.op).app l) ((resMap A φ.op).app l) ((resMap A γ.op).app l)
      ((resMap A δ.op).app l) := by
  have hK : ∀ m : ℕ, SSet.KanComplex (((A.obj ((1 : ℕ) : SegalGamma)).obj (op ⦋m⦌)).obj l) :=
    (hA.column l).1
  simp only [resMap_eq]
  induction hc with
  | interval p _ r => exact IsSegalSpace.isHomotopyPullback_overlap (hA.column l) p _ r
  | insert i => exact IsSegalSpace.isHomotopyPullback_insert (hA.column l) i
  | @symm a b c n θ φ γ δ _ ih =>
    have := hK a
    have := hK b
    have := hK c
    exact (isHomotopyPullback_flip_iff _ _ _ _).1 ih
  | @cancel a b c e t n θ ψ γ' δ' α β ε φ γ _ _ hψ hγ hε _ ih ih' =>
    have := hK a
    have := hK b
    have := hK c
    have := hK e
    have := hK t
    subst hψ hε
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app] at ih
    refine (ih'.paste_iff ?_).1 ih
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, hγ]

variable (A) in
/-- The diagram which is constant in the second direction on the level `0` of the rows. -/
def ground : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  A ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
    ((evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)

include hA in
/-- The ground diagram of a Segal diagram is a Segal diagram. -/
theorem isSegalDiagram_ground : IsSegalDiagram (ground A) where
  row m a :=
    haveI := (hA.row m a).1 0
    isSegalSpace_const (((A.obj m).obj a) _⦋0⦌)
  column _ := hA.column (op ⦋0⦌)
  segal k a _ := hA.segal k a (op ⦋0⦌)

variable (A) in
/-- The map of the ground diagram into the diagram. -/
def groundMap : ground A ⟶ A where
  app m :=
    { app := fun a => constMap ((A.obj m).obj a)
      naturality := fun _ _ θ => constMap_naturality ((A.obj m).map θ) }
  naturality _ _ r := NatTrans.ext (funext fun a => constMap_naturality ((A.map r).app a))

/-- In the ground diagram every arrow of the homotopy category is a path arrow. -/
theorem isPath_hoFunctor_ground {m : SegalGamma} {a : SimplexCategoryᵒᵖ}
    {p q : HoPoint ((isSegalDiagram_ground hA).row m a)} (f : p ⟶ q) : HoPoint.IsPath f := by
  refine ⟨HoPoint.arrow f, rfl, rfl, ?_⟩
  have e : constMap (((ground A).obj m).obj a) = 𝟙 _ := by
    ext b : 2
    rfl
  exact (congrArg (HoArrow.map · (HoPoint.arrow f)) e).trans (HoPoint.map_id_arrow_eq _)

end HigherCat.GammaFibred
