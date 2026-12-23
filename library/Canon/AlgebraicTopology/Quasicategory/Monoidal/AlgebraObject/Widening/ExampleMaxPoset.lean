import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.LMInert

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.CommAlgMaxExample

/-- An object of `(ℕ, ≤)^⊔`: a finite pointed set `⟨n⟩` and a tuple `(c₁, …, cₙ)` of naturals.
Catalogue: ht-def-commutative-algebra-object. -/
structure Obj : Type where
  /-- The object `⟨n⟩` of `Fin∗`. -/
  X : FinPointed
  /-- The tuple `(c₁, …, cₙ)`. -/
  a : Fin X → ℕ

/-- `(ℕ, ≤)^⊔`: a morphism over a based map `α` is `α` with `cᵢ ≤ c'_{α(i)}` whenever
`α(i) ≠ ∗`.
Catalogue: ht-def-commutative-algebra-object. -/
instance : Category.{0} Obj where
  Hom x y := {f : x.X ⟶ y.X // ∀ i j, f.hom.toFun (some i) = some j → x.a i ≤ y.a j}
  id x := ⟨𝟙 x.X, fun i j h => by
    have h' : some i = some j := h
    obtain rfl : i = j := Option.some_injective _ h'
    exact le_rfl⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, fun i l h => by
    change g.1.hom.toFun (f.1.hom.toFun (some i)) = some l at h
    have hn : g.1.hom.toFun none = none := g.1.hom.map_point
    cases hf : f.1.hom.toFun (some i) with
    | none =>
      rw [hf, hn] at h
      exact absurd h.symm (Option.some_ne_none l)
    | some j =>
      rw [hf] at h
      exact (f.2 i j hf).trans (g.2 j l h)⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- The projection `(ℕ, ≤)^⊔ → Fin∗`.
Catalogue: ht-def-commutative-algebra-object. -/
def π : Obj ⥤ FinPointed where
  obj x := x.X
  map f := f.1

/-- `(ℕ, ≤)^⊔ → N(Fin∗)`: the nerve of `π`, in `SSet.{0}`.
Catalogue: ht-def-commutative-algebra-object. -/
def maxProj : uliftFunctor.{0}.obj (nerve Obj) ⟶ finPointedNerve.{0} :=
  uliftFunctor.{0}.map (nerveMap π)

/-- The constant section `⟨n⟩ ↦ (k, …, k)` of `π`.
Catalogue: ht-def-commutative-algebra-object. -/
def constSection (k : ℕ) : FinPointed ⥤ Obj where
  obj X := ⟨X, fun _ => k⟩
  map f := ⟨f, fun _ _ _ => le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The commutative algebra `k`: the nerve of the constant section.
Catalogue: ht-def-commutative-algebra-object. -/
def constAlg (k : ℕ) : finPointedNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve Obj) :=
  uliftFunctor.{0}.map (nerveMap (constSection k))

/-- A morphism `f : x ⟶ y` of `(ℕ, ≤)^⊔` such that every `j` has some `i` over it with
`c'_j ≤ cᵢ` is strongly `π`-coCartesian.
Catalogue: ht-def-commutative-algebra-object. -/
theorem isStronglyCocartesian_of_le {x y : Obj} (f : x ⟶ y)
    (h : ∀ j, ∃ i, f.1.hom.toFun (some i) = some j ∧ y.a j ≤ x.a i) :
    π.IsStronglyCocartesian (π.map f) f := by
  refine (LMCocartesian.isStronglyCocartesian_iff π f).2 fun {z} g β hβ => ?_
  have hβ' : f.1 ≫ β = g.1 := hβ
  refine ⟨⟨β, fun j l hl => ?_⟩, ⟨Subtype.ext hβ', rfl⟩, fun h' hh' => Subtype.ext hh'.2⟩
  obtain ⟨i, hi, hle⟩ := h j
  have hg : g.1.hom.toFun (some i) = some l := by
    rw [← hβ']
    change β.hom.toFun (f.1.hom.toFun (some i)) = some l
    rw [hi]
    exact hl
  exact hle.trans (g.2 i l hg)

/-- Such a morphism is a `maxProj`-coCartesian edge.
Catalogue: ht-def-commutative-algebra-object. -/
theorem isCocartesianEdge_of_le (L : ComposableArrows Obj 1)
    (h : ∀ j, ∃ i, (L.map' 0 1).1.hom.toFun (some i) = some j ∧ (L.obj 1).a j ≤ (L.obj 0).a i) :
    IsCocartesianEdge maxProj (ULift.up L) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective L
  exact LMCocartesian.isCocartesianEdge_uliftMap _ _
    (LMCocartesian.isCocartesianEdge_nerveMap π f (isStronglyCocartesian_of_le f h))

/-- The underlying object of the algebra `k` is `k ∈ (ℕ, ≤)`, the fibre over `⟨1⟩`.
Catalogue: ht-def-commutative-algebra-object. -/
theorem constAlg_app_one (k : ℕ) :
    (constAlg k).app _ (finStarVertex 1) =
      ULift.up (ComposableArrows.mk₀ (⟨FinPointed.of 1, fun _ => k⟩ : Obj)) :=
  rfl

/-- The multiplication of the algebra `k`: over the fold map `⟨2⟩ → ⟨1⟩` it runs from
`(k, k)` over `⟨2⟩` to `k` over `⟨1⟩` (`max(k, k) ≤ k`).
Catalogue: ht-def-commutative-algebra-object. -/
theorem constAlg_app_fold (k : ℕ) :
    ((constAlg k).app _
        (finStarEdge (FinPointed.ofPartial fun _ : Fin 2 => some (0 : Fin 1)))).down.obj 0 =
      (⟨FinPointed.of 2, fun _ => k⟩ : Obj) ∧
    ((constAlg k).app _
        (finStarEdge (FinPointed.ofPartial fun _ : Fin 2 => some (0 : Fin 1)))).down.obj 1 =
      (⟨FinPointed.of 1, fun _ => k⟩ : Obj) :=
  ⟨rfl, rfl⟩

/-- Two different commutative algebras over the same `⟨1⟩`: the underlying objects of `0` and
`1` differ, and both lie over the vertex `⟨1⟩` of `N(Fin∗)`.
Catalogue: ht-def-commutative-algebra-object. -/
theorem constAlg_app_one_ne :
    (constAlg 0).app _ (finStarVertex 1) ≠ (constAlg 1).app _ (finStarVertex 1) ∧
      maxProj.app _ ((constAlg 0).app _ (finStarVertex 1)) = finStarVertex 1 ∧
      maxProj.app _ ((constAlg 1).app _ (finStarVertex 1)) = finStarVertex 1 := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  have h1 := congrArg (fun v : (uliftFunctor.{0}.obj (nerve Obj)) _⦋0⦌ =>
    if hv : @LT.lt ℕ _ 0 (v.down.obj 0).X then (v.down.obj 0).a ⟨0, hv⟩ else 0) h
  change (0 : ℕ) = 1 at h1
  exact Nat.zero_ne_one h1

end SSet.CommAlgMaxExample
