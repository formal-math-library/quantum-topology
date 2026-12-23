import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ProductLift
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorDiagrams
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges

/-!
# Diagrams of infinity-categories that come from the operad of presentable ones

Let a diagram of infinity-categories over pointed finite sets have values equivalent to products
of presentable ones and edges given, through these equivalences, by functors that preserve
colimits separately.  It is naturally equivalent to the products of a diagram in the operad of
presentable infinity-categories with these families as values, in which edges given by universal
morphisms, such as those over inert maps, are coCartesian.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Notation 4.8.1.2.

## Main results

* `InfinityCat.PrLTensor.exists_lift_of_equivalences`: the lift.
* `InfinityCat.PresentableFamily.exists_isMultilinear_of_bijective`: the multilinear morphism of
  functors between the members over such a map.
* `InfinityCat.PresentableFamily.exists_isUniversalHom_of_bijective`: the universal morphism of
  equivalences between the members over an inert map.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace PrLTensor

/-- **A diagram with values equivalent to products and with multilinear edges comes from the
operad**, with the same families, and with coCartesian edges where they are universal. -/
theorem exists_lift_of_equivalences {L : SSet.{u + 1}} (F₀ : L ⟶ CatInfty.{u})
    (ν : L ⟶ NFin.{u + 1}) (X : L _⦋0⦌ → PresentableFamily.{w, u})
    (hν : ∀ k, ν.app (op ⦋0⦌) k = NFin.pt (X k).1)
    (ψ : ∀ k, (CatInfty.obj (F₀.app _ k)).obj ⟶
      (CatFamily.productObj (PresentableFamily.toCatFamily (X k))).carrier)
    (hψ : ∀ k, IsEquivalence (ψ k))
    (hF : ∀ {k l : L _⦋0⦌} (e : Edge k l),
      ∃ o : PresentableFamily.toCatFamily (X k) ⟶ PresentableFamily.toCatFamily (X l),
        PresentableFamily.IsMultilinear.{w} o ∧
          ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
            (show FinPtd.of.{u + 1} (X k).1 ⟶ FinPtd.of (X l).1 from CatFamily.index o) ∧
          AreNaturallyEquivalent ((CatInfty.functor (e.map F₀)).hom ≫ ψ l)
            (ψ k ≫ CatFamily.productHom o)) :
    ∃ t : L ⟶ PrLTensor.{w, u}, t ≫ proj = ν ∧
      (∀ k, t.app (op ⦋0⦌) k = object (X k).2) ∧
      AreNaturallyEquivalent (t ≫ inclusion ≫ CatInftyTimes.product) F₀ ∧
      ∀ {k l : L _⦋0⦌} (e : Edge k l)
        (o : (show PresentableFamily.subcategory.{w, u}.Obj from X k) ⟶
          (show PresentableFamily.subcategory.{w, u}.Obj from X l)),
        PresentableFamily.IsUniversalHom o →
        ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
          (show FinPtd.of.{u + 1} (X k).1 ⟶ FinPtd.of (X l).1 from CatFamily.index o.1) →
        AreNaturallyEquivalent ((CatInfty.functor (e.map F₀)).hom ≫ ψ l)
          (ψ k ≫ CatFamily.productHom o.1) →
        IsCoCartesianEdge proj.{w, u} (t.app (op ⦋1⦌) e.edge) := by
  obtain ⟨s, hs, hsv, hsF, hsc⟩ :=
    ProductOperators.exists_lift_of_equivalences F₀ ν X hν ψ hψ hF
  obtain ⟨t, ht, htc, htF, htv⟩ := exists_lift_productOperators s
  have := Straightening.quasicategory_catInfty.{u}
  exact ⟨t, ht.trans hs, fun k => CoherentNerve.vertex_ext
    ((htv k).trans (congrArg (fun v => EnrichedFunctor.obj v ⟨⟨0⟩⟩) (hsv k))), htF.trans hsF,
    fun e o ho hνo hFo => htc _ (hsc e o ho hνo hFo)⟩

end PrLTensor

namespace PresentableFamily

/-- **Over a map of pointed finite sets with one preimage at every point, functors of the members
that preserve colimits give a multilinear morphism of families.** -/
theorem exists_isMultilinear_of_bijective {n m : ℕ} (C : Fin n → PresentableObj.{w, u})
    (D : Fin m → PresentableObj.{w, u}) (α : Fin n → Option (Fin m)) (i : Fin m → Fin n)
    (hi : ∀ j, α (i j) = some j) (hiu : ∀ j q, α q = some j → q = i j)
    (g : ∀ j, (C (i j)).carrier ⟶ (D j).carrier)
    (hg : ∀ j, SSet.PreservesSmallColimits.{w} (g j)) :
    ∃ o : (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩) ⟶
        (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, D⟩),
      IsMultilinear.{w} o.1 ∧ CatFamily.index o.1 = α ∧
        ∀ j (hj : CatFamily.index o.1 (i j) = some j), CatFamily.operation o.1 j =
          piSSetProj (X := fun q : {q // CatFamily.index o.1 q = some j} => (C q.1).carrier)
            ⟨i j, hj⟩ ≫ g j := by
  let f : ∀ j, piSSet (fun q : {q // α q = some j} => (C q.1).carrier) ⟶ (D j).carrier :=
    fun j => piSSetProj (X := fun q : {q // α q = some j} => (C q.1).carrier) ⟨i j, hi j⟩ ≫ g j
  have hf : ∀ j, PreservesColimitsSeparately.{w} (f j) := fun j q x => by
    obtain rfl : q = ⟨i j, hi j⟩ := Subtype.ext (hiu j q.1 q.2)
    refine (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g j) (piSSetInsert_proj_self
        (X := fun q : {q // α q = some j} => (C q.1).carrier) _ x)).trans
          (Category.id_comp _)))).mpr (hg j)
  have hop : ∀ j, CatFamily.operation (PrLTensor.familyHom C D α f hf).1 j = f j := fun j =>
    CatFamily.operation_homMk (X := toCatFamily ⟨n, C⟩) (Y := toCatFamily ⟨m, D⟩) α f j
  exact ⟨PrLTensor.familyHom C D α f hf,
    fun j => (congrArg PreservesColimitsSeparately.{w} (hop j)).mpr (hf j), rfl,
    fun j _ => hop j⟩

/-- The functor between the products of a morphism of families with one variable at every
point. -/
theorem productHom_eq_lift {n m : ℕ} {C : Fin n → PresentableObj.{w, u}}
    {D : Fin m → PresentableObj.{w, u}}
    {o : (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩) ⟶
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, D⟩)} (i : Fin m → Fin n)
    (g : ∀ j, (C (i j)).carrier ⟶ (D j).carrier) (hi : ∀ j, CatFamily.index o.1 (i j) = some j)
    (h : ∀ j, CatFamily.operation o.1 j =
      piSSetProj (X := fun q : {q // CatFamily.index o.1 q = some j} => (C q.1).carrier)
        ⟨i j, hi j⟩ ≫ g j) :
    CatFamily.productHom o.1 =
      piSSetLift fun j => piSSetProj (X := fun q => (C q).carrier) (i j) ≫ g j :=
  congrArg piSSetLift (funext fun j => (congrArg
    (fun r => (piSSetLift fun q : {q // CatFamily.index o.1 q = some j} =>
      piSSetProj (X := fun q => (C q).carrier) q.1) ≫ r) (h j)).trans rfl)

/-- **Over a map of pointed finite sets with one preimage at every point, equivalences of the
members give a universal morphism of families.** -/
theorem exists_isUniversalHom_of_bijective {n m : ℕ} (C : Fin n → PresentableObj.{w, u})
    (D : Fin m → PresentableObj.{w, u}) (α : Fin n → Option (Fin m)) (i : Fin m → Fin n)
    (hi : ∀ j, α (i j) = some j) (hiu : ∀ j q, α q = some j → q = i j)
    (g : ∀ j, (C (i j)).carrier ⟶ (D j).carrier) (hg : ∀ j, IsEquivalence (g j)) :
    ∃ o : (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩) ⟶
        (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, D⟩),
      IsUniversalHom o ∧ CatFamily.index o.1 = α ∧
        CatFamily.productHom o.1 =
          piSSetLift fun j => piSSetProj (X := fun q => (C q).carrier) (i j) ≫ g j := by
  obtain ⟨o, -, rfl, hop⟩ := exists_isMultilinear_of_bijective C D α i hi hiu g
    fun j => (hg j).preservesSmallColimits
  refine ⟨o, fun j => ?_, rfl, productHom_eq_lift i g hi fun j => hop j (hi j)⟩
  have hσ : Function.Bijective
      fun _ : Unit => (⟨i j, hi j⟩ : {q // CatFamily.index o.1 q = some j}) :=
    ⟨fun _ _ _ => rfl, fun q => ⟨(), Subtype.ext (hiu j q.1 q.2).symm⟩⟩
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
    ((isUniversalMultilinear_reindex.{w}
      (X := fun q : {q // CatFamily.index o.1 q = some j} => (C q.1).carrier) hσ).comp
        (isUniversalMultilinear_of_isEquivalence.{w} (hg j)))
  refine piSSet_hom_ext fun _ => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g j) (piSSetLift_proj _ _)).trans (hop j (hi j)).symm)

end PresentableFamily

end InfinityCat
