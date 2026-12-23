/-
A composable triple around a 1-morphism and an adjoint of it.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.EndDuals
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopAction
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames

/-!
# The triple of a boundary value

For `f : a ⟶ b` with a right adjoint `g` some composable triple has sides isomorphic to `f`, `g`
and `f`; its composites `q` and `p` are the two composites of `f` and `g`. An arrow `e` out of `p`
is whiskered by `f` to an arrow out of the composite `r` of the triple, and for the witness of `f`
with a contracted target the whiskered arrows end at `f`.

* `HigherFusion.BoundaryTriple`, `HigherFusion.nonempty_boundaryTriple`: the triple.
* `HigherFusion.BoundaryTriple.whisker`: whiskering by `f` on the left.
* `HigherFusion.witnessTargetPoint`: the witness at the target.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading BraidedDualizability.ThreeCells
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

/-- A composable triple of arrows isomorphic to `f`, a right adjoint of it and `f`. -/
structure BoundaryTriple (f : (X.homSpace a b).Obj) where
  /-- The first arrow. -/
  f₁ : (X.homSpace a b).Obj
  /-- The adjoint. -/
  g : (X.homSpace b a).Obj
  /-- The last arrow. -/
  f₂ : (X.homSpace a b).Obj
  /-- The composite of the first two. -/
  q : (X.homSpace a a).Obj
  /-- The composite of the last two. -/
  p : (X.homSpace b b).Obj
  /-- The composite of the three. -/
  r : (X.homSpace a b).Obj
  /-- The triple. -/
  t : (tripleAssoc hX a b a b).apex.Obj
  /-- Its first two arrows. -/
  τ₃ : (arrowSpan hX a b a).Point f₁ g q
  /-- Its first arrow and the composite of the others. -/
  τ₂ : (arrowSpan hX a b b).Point f₁ p r
  /-- The composite of the first two and the last. -/
  τ₁ : (arrowSpan hX a a b).Point q f₂ r
  /-- Its last two arrows. -/
  τ₀ : (arrowSpan hX b a b).Point g f₂ p
  face₃ : objMap (tripleAssoc hX a b a b).face₃ t = τ₃.pt
  face₂ : objMap (tripleAssoc hX a b a b).face₂ t = τ₂.pt
  face₁ : objMap (tripleAssoc hX a b a b).face₁ t = τ₁.pt
  face₀ : objMap (tripleAssoc hX a b a b).face₀ t = τ₀.pt
  /-- From the first arrow to `f`. -/
  k₁ : hoCat ((X.homSpace a b).homSpace f₁ f)
  /-- From `f` to the last arrow. -/
  k₂ : hoCat ((X.homSpace a b).homSpace f f₂)
  isIso₁ : IsIso (hoCat.homMk k₁.as)
  isIso₂ : IsIso (hoCat.homMk k₂.as)
  /-- The adjunction of the first two arrows. -/
  adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f₁))
    ((arrowHom hX b a).obj (hoCat.mk g))

/-- Every arrow with adjoints has such a triple. -/
theorem nonempty_boundaryTriple (h : AdmitsAdjointCells (X.cells 1)) (f : (X.homSpace a b).Obj) :
    Nonempty (BoundaryTriple hX f) := by
  obtain ⟨g₁, ⟨adj₁⟩⟩ := (adjoints_of_admitsAdjointCells (n := n + 1) hX h
    ((arrowHom hX a b).obj (hoCat.mk f))).2
  have := essSurj_markedHom (n := n + 1) hX (x := b) (y := a)
  let g₀ := (arrowHom hX b a).objPreimage g₁
  let T := tripleAssoc hX a b a b
  have := T.isPairSpan.isEquivalence
  have := (arrowSpan hX b a b).isPairSpan.isEquivalence
  let S := Functor.prod' (hoCat.map (arrowSpan hX b a b).first)
    (hoCat.map (arrowSpan hX b a b).second)
  let s := (S.objPreimage (g₀, hoCat.mk f)).as
  let is : S.obj (hoCat.mk s) ≅ (g₀, hoCat.mk f) := S.objObjPreimageIso _
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ (arrowSpan hX a b a).first)) (hoCat.map T.face₀)
  let t := (F.objPreimage (hoCat.mk f, hoCat.mk s)).as
  let it : F.obj (hoCat.mk t) ≅ (hoCat.mk f, hoCat.mk s) := F.objObjPreimageIso _
  let i₁ : hoCat.mk (objMap (T.face₃ ≫ (arrowSpan hX a b a).first) t) ≅ hoCat.mk f :=
    (CategoryTheory.Prod.fst _ _).mapIso it
  let ig : hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX b a b).first) t) ≅ g₀ :=
    (hoCat.map (arrowSpan hX b a b).first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso is
  let i₂ : hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX b a b).second) t) ≅ hoCat.mk f :=
    (hoCat.map (arrowSpan hX b a b).second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso is
  obtain ⟨k₁, h₁⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a b).1 i₁
  obtain ⟨k₂, h₂⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a b).1 i₂.symm
  let adj := (adj₁.ofIsoLeft ((arrowHom hX a b).mapIso i₁.symm)).ofIsoRight
    ((arrowHom hX b a).mapIso ig ≪≫ (arrowHom hX b a).objObjPreimageIso g₁).symm
  exact ⟨{
    f₁ := objMap (T.face₃ ≫ (arrowSpan hX a b a).first) t
    g := objMap (T.face₀ ≫ (arrowSpan hX b a b).first) t
    f₂ := objMap (T.face₀ ≫ (arrowSpan hX b a b).second) t
    q := objMap (T.face₃ ≫ (arrowSpan hX a b a).third) t
    p := objMap (T.face₀ ≫ (arrowSpan hX b a b).third) t
    r := objMap (T.face₁ ≫ (arrowSpan hX a a b).third) t
    t := t
    τ₃ := ⟨objMap T.face₃ t, rfl, (congrArg (fun h => objMap h t) T.second_eq).symm, rfl⟩
    τ₂ := ⟨objMap T.face₂ t, (congrArg (fun h => objMap h t) T.first_eq).symm,
      (congrArg (fun h => objMap h t) T.right_eq).symm,
      (congrArg (fun h => objMap h t) T.total_eq).symm⟩
    τ₁ := ⟨objMap T.face₁ t, (congrArg (fun h => objMap h t) T.left_eq).symm,
      (congrArg (fun h => objMap h t) T.last_eq).symm, rfl⟩
    τ₀ := ⟨objMap T.face₀ t, rfl, rfl, rfl⟩
    face₃ := rfl, face₂ := rfl, face₁ := rfl, face₀ := rfl
    k₁ := hoCat.mk k₁, k₂ := hoCat.mk k₂, isIso₁ := h₁, isIso₂ := h₂, adj := adj }⟩

namespace BoundaryTriple

variable {hX} {f : (X.homSpace a b).Obj} (D : BoundaryTriple hX f) {o : (X.homSpace b b).Obj}
  (σx : (arrowSpan hX a b b).Point f o f)

/-- Whiskering by `f` on the left, from the composite of the triple to `f`. -/
abbrev whisker : hoCat ((X.homSpace b b).homSpace D.p o) ⥤
    hoCat ((X.homSpace a b).homSpace D.r f) :=
  (arrowSpan hX a b b).whiskerFst D.τ₂ σx D.k₁

/-- An arrow from `f` to the composite of the triple, from one out of an identity of `a`. -/
def inclusion (s : hoCat ((X.homSpace a a).homSpace (objMap (pathArrow X a)
    (objMap (startPath X a b) D.f₂)) D.q)) : hoCat ((X.homSpace a b).homSpace f D.r) :=
  (compFunctor (isCompleteNFoldSegal_homSpace hX a b) f D.f₂ D.r).obj (D.k₂,
    ((arrowSpan hX a a b).comp (leftUnitPoint hX a b D.f₂) D.τ₁).obj
      (s, hoCat.mk ((X.homSpace a b).idHom D.f₂)))

end BoundaryTriple

variable {u x : X.Obj} {f : (X.homSpace u x).Obj}

set_option maxHeartbeats 1600000 in
-- comparing the spaces of witnesses with those of composable pairs takes many heartbeats
/-- The witness of an arrow with contracted target, as a composable pair. -/
def witnessTargetPoint (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f) :
    (arrowSpan hX u x x).Point f (objMap (X.compSecond u x x)
      (objMap (hoPullbackFunctor.fst _ _) (objMap (overWitness u x) h))) f where
  pt := objMap (hoPullbackFunctor.fst _ _) (objMap (overWitness u x) h)
  fst_eq := objMap_witnessFirst_base h hh
  snd_eq := rfl
  third_eq := objMap_witnessComposite_base h hh

end HigherFusion

end
