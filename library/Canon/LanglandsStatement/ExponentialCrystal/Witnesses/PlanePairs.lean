import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PlanePoints
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Filling

/-!
# Simplices of the plane are pairs of simplices of the line

Two families of simplices of points of the line over one family of algebras are the coordinates of
one family of simplices of points of the plane.

## Main results

* `LanglandsStatement.PlanePoint.exists_pair`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

variable (k) in
/-- The algebras of the points of the line. -/
abbrev CyclePoint.toAlgebras : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (CyclePoint k))
    (semifreeAlgebras k).Obj :=
  (CyclePoint.forgetPaths k).comp SSet (CyclePoint.nilpotentMaps k).inclusion

namespace PlanePoint

variable {J : Type u} [LinearOrder J]

/-- Points with the same coordinates are equal. -/
theorem eq_of_left_eq {X Y : PlanePoint k} (h₁ : X.left = Y.left) (h₂ : X.right = Y.right) :
    X = Y := by
  obtain ⟨A, a, b⟩ := X
  obtain ⟨A', a', b'⟩ := Y
  cases h₁
  cases h₂
  rfl

/-- Diagrams in the plane with the same coordinates are equal. -/
theorem functor_ext {T T' : EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (ForgetEnrichment SSet.{u} (PlanePoint k))}
    (h₁ : T.comp SSet (toLeft k) = T'.comp SSet (toLeft k))
    (h₂ : T.comp SSet (toRight k) = T'.comp SSet (toRight k)) : T = T' := by
  obtain ⟨o, m, i, c⟩ := T
  obtain ⟨o', m', i', c'⟩ := T'
  obtain ⟨e₁, m₁⟩ := EnrichedFunctor.mk.inj h₁
  obtain ⟨e₂, m₂⟩ := EnrichedFunctor.mk.inj h₂
  obtain rfl : o = o' := funext fun x => eq_of_left_eq (congrFun e₁ x) (congrFun e₂ x)
  obtain rfl : m = m' := by
    funext x y
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      Subtype.ext (Prod.ext ?_ ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun₂ (eq_of_heq m₁) x y) d) t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun₂ (eq_of_heq m₂) x y) d) t
  rfl

/-- **Two diagrams in the line over one diagram of algebras are one in the plane.** -/
theorem exists_functor (T₁ T₂ : EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (ForgetEnrichment SSet.{u} (CyclePoint k)))
    (h : T₁.comp SSet (CyclePoint.toAlgebras k) = T₂.comp SSet (CyclePoint.toAlgebras k)) :
    ∃ T : EnrichedFunctor SSet.{u} (SimplicialThickening J) (ForgetEnrichment SSet.{u} (PlanePoint
      k)),
      T.comp SSet (toLeft k) = T₁ ∧ T.comp SSet (toRight k) = T₂ := by
  obtain ⟨o₁, m₁, i₁, c₁⟩ := T₁
  obtain ⟨o₂, m₂, i₂, c₂⟩ := T₂
  obtain ⟨alg, a, rfl⟩ : ∃ (alg : SimplicialThickening J → (semifreeAlgebras k).Obj)
      (a : ∀ x, zeroCycles (alg x).1), o₁ = fun x => ForgetEnrichment.of SSet ⟨alg x, a x⟩ :=
    ⟨_, _, rfl⟩
  obtain ⟨alg', b, rfl⟩ : ∃ (alg : SimplicialThickening J → (semifreeAlgebras k).Obj)
      (a : ∀ x, zeroCycles (alg x).1), o₂ = fun x => ForgetEnrichment.of SSet ⟨alg x, a x⟩ :=
    ⟨_, _, rfl⟩
  obtain ⟨e, e'⟩ := EnrichedFunctor.mk.inj h
  obtain rfl : alg = alg' := e
  replace e' (x y : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (t : (x ⟶[SSet] y).obj d) :
      ((m₁ x y).app d t).1.1 = ((m₂ x y).app d t).1.1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun₂ (eq_of_heq e') x y) d) t
    exact h
  let X (x : SimplicialThickening J) : PlanePoint k := ⟨alg x, a x, b x⟩
  let m (x y : SimplicialThickening J) : (x ⟶[SSet] y) ⟶ (paths (X x) (X y) : SSet.{u}) :=
    { app := fun d => ↾fun t => ⟨((m₁ x y).app d t, (m₂ x y).app d t), e' x y d t⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (Prod.ext
        (NatTrans.naturality_apply (m₁ x y) θ t) (NatTrans.naturality_apply (m₂ x y) θ t)) }
  refine ⟨⟨fun x => ForgetEnrichment.of SSet (X x), m, fun x => ?_, fun x y z => ?_⟩, rfl, rfl⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      Subtype.ext (Prod.ext ?_ ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (i₁ x) d) t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (i₂ x) d) t
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      Subtype.ext (Prod.ext ?_ ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (c₁ x y z) d) t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (c₂ x y z) d) t

/-- **Two families of simplices of the line over one family of algebras are one of the plane.** -/
theorem exists_pair {K : SSet.{u + 1}}
    (t₁ t₂ : K ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k)))
    (h : t₁ ≫ mapOfEnriched (CyclePoint.toAlgebras k) =
      t₂ ≫ mapOfEnriched (CyclePoint.toAlgebras k)) :
    ∃ s : K ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (PlanePoint k)),
      s ≫ mapOfEnriched (toLeft k) = t₁ ∧ s ≫ mapOfEnriched (toRight k) = t₂ := by
  choose T h₁ h₂ using fun (d : SimplexCategoryᵒᵖ) (σ : K.obj d) =>
    exists_functor (t₁.app d σ) (t₂.app d σ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h d) σ)
  refine ⟨{ app := fun d => ↾(T d)
            naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun σ => functor_ext ?_ ?_ },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (h₁ d)),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (h₂ d))⟩
  · exact (h₁ d' _).trans ((NatTrans.naturality_apply t₁ θ σ).trans
      (congrArg ((SimplicialNerve _).map θ) (h₁ d σ)).symm)
  · exact (h₂ d' _).trans ((NatTrans.naturality_apply t₂ θ σ).trans
      (congrArg ((SimplicialNerve _).map θ) (h₂ d σ)).symm)

end PlanePoint

end LanglandsStatement
