import Canon.DerivedGeometry.IndProperMap
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedExtension
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Points over reduced algebras from points over those of finite type

Let a prestack take the subalgebras of finite type of every reduced algebra to a colimit, and let
its points over the reduced algebras of finite type be equivalent to the elements of a functor
`G` to sets with the same property.  Then its points over all reduced algebras are equivalent to
the elements of `G`, by one map that extends the given one, and maps to elements are determined
on the algebras of finite type.

## Main definitions and results

* `ReducedPoints.redPoints X`: the points over reduced algebras.
* `ReducedPoints.hom_ext_of_finiteType`: maps to elements are determined on finite type.
* `ReducedPoints.exists_map_reduced`: the extension of an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry InfinityCat

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- The reduced algebras of finite type among the reduced algebras. -/
abbrev finiteTypeToRed (k : Type u) [CommRing k] :
    (reducedFiniteType k).FullSubcategory ⥤ RedAlg k :=
  ObjectProperty.ιOfLE fun _ h => h.2

/-- The points of a prestack over reduced algebras. -/
abbrev redPoints (X : Prestack k) : SSet.{u + 1} :=
  Prestack.restrictedPoints X
    (nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k)

/-- The reduced algebra of a point over reduced algebras. -/
abbrev redBase (X : Prestack k) : redPoints X ⟶ nerve (RedAlg k) :=
  Prestack.restrictedPoints.base X _

/-- The points over reduced algebras form a left fibration. -/
theorem leftFibrations_redBase (X : Prestack k) : SSet.leftFibrations (redBase X) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_fibreProduct X.proj _) X.property

/-- The points over reduced algebras of finite type among those over reduced algebras. -/
def toRedPoints (X : Prestack k) :
    (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶ redPoints X :=
  (isPullback_fibreProduct X.proj _).lift (Prestack.restrictedPoints.point X _)
    (Prestack.restrictedPoints.base X _ ≫ nerveMap (finiteTypeToRed k))
    (by rw [Prestack.restrictedPoints.point_proj, Category.assoc]; rfl)

/-- It keeps the point. -/
@[reassoc]
theorem toRedPoints_point (X : Prestack k) :
    toRedPoints X ≫ Prestack.restrictedPoints.point X _ = Prestack.restrictedPoints.point X _ :=
  IsPullback.lift_fst _ _ _ _

/-- The points over reduced algebras of finite type are a pullback of those over reduced
algebras. -/
theorem isPullback_toRedPoints (X : Prestack k) :
    IsPullback (toRedPoints X) (Prestack.restrictedPoints.base X _) (redBase X)
      (nerveMap (finiteTypeToRed k)) :=
  IsPullback.of_right
    ((congrArg (fun m => IsPullback m (Prestack.restrictedPoints.base X
      (reducedFiniteTypeAlgebras k)) X.proj (nerveMap (finiteTypeToRed k) ≫
        nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k))
      (toRedPoints_point X)).mpr
      (isPullback_fibreProduct X.proj (reducedFiniteTypeAlgebras k)))
    (IsPullback.lift_snd _ _ _ _) (isPullback_fibreProduct _ _)

/-- An element over an algebra is the element of a value there. -/
theorem exists_eq_elementsMk {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Type u}
    {y : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌} {b : C}
    (h : (nerveMap (CategoryOfElements.π F)).app _ y = nerveEquiv.symm b) :
    ∃ c, y = nerveEquiv.symm (F.elementsMk b c) := by
  obtain ⟨⟨b', c⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain rfl : b' = b := nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl :
    (nerveEquiv.symm b' : ComposableArrows C 0) = _).trans h)
  exact ⟨c, rfl⟩

/-- **Maps to elements are determined on algebras of finite type**, for a left fibration that
takes the subalgebras of finite type to a colimit. -/
theorem hom_ext_of_finiteType {P : SSet.{u + 1}} {p : P ⟶ nerve (RedAlg k)}
    (hp : SSet.leftFibrations p)
    (hw : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))
    {F : RedAlg k ⥤ Type u} {η η' : P ⟶ (nerve F.Elements : SSet.{u + 1})}
    (hη : η ≫ nerveMap (CategoryOfElements.π F) = p)
    (hη' : η' ≫ nerveMap (CategoryOfElements.π F) = p)
    (h : ∀ (B : RedAlg k), Algebra.FiniteType k B.obj → ∀ x : P _⦋0⦌,
      p.app _ x = nerveEquiv.symm B → η.app _ x = η'.app _ x) :
    η = η' := by
  have hd := isDiscreteLeftFibration_elements_small F
  refine hd.hom_ext (hη.trans hη'.symm) fun x => ?_
  obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective (p.app _ x)
  let _ : IsReduced B.obj := B.property
  obtain ⟨S, x₀, E, hE⟩ := exists_edge_sub hp hw B.obj x hB.symm
  have h₀ := h _ (finiteType_diagram B.obj S) x₀ (app_ends E hE).1
  have key : (E.map η).edge = (E.map η').edge := by
    refine hd.simplex_ext ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hη _) E.edge).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hη' _) E.edge).symm
    · rw [vertexOf_zero_one, vertexOf_zero_one, (E.map η).src_eq, (E.map η').src_eq, h₀]
  exact (E.map η).tgt_eq.symm.trans ((congrArg _ key).trans (E.map η').tgt_eq)

variable {X : Prestack k} {G : CommAlgCat.{u} k ⥤ Type u}

/-- **An equivalence over reduced algebras of finite type extends to all reduced algebras.** -/
theorem exists_map_reduced
    (e : (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ G).Elements)
    (he : IsEquivalenceOver (Prestack.restrictedPoints.base X _)
      (Prestack.elementsProjection G) e)
    (hw : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (redBase X) (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))
    (hsurj : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (g : G.obj A),
      ∃ (S : FGSubalgebra A) (a : G.obj (CommAlgCat.of k S.1)),
        G.map (CommAlgCat.ofHom S.1.val) a = g)
    (hinj : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (S : FGSubalgebra A)
      (a b : G.obj (CommAlgCat.of k S.1)),
      G.map (CommAlgCat.ofHom S.1.val) a = G.map (CommAlgCat.ofHom S.1.val) b →
      ∃ (T : FGSubalgebra A) (h : S ≤ T), G.map ((diagram A).map (homOfLE h)) a =
        G.map ((diagram A).map (homOfLE h)) b) :
    ∃ (η : redPoints X ⟶ (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1}))
      (hη : η ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G)) = redBase X),
      toRedPoints X ≫ η =
          e ≫ nerveMap (elementsBaseMap (finiteTypeToRed k) ((reducedAlgebras k).ι ⋙ G)) ∧
        ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence
          (SSet.pullbackFibreMap η hη
            (SSet.const (X := Δ[0]) (nerveEquiv.symm (redObj A)))) := by
  let F : RedAlg k ⥤ Type u := (reducedAlgebras k).ι ⋙ G
  let F' : (reducedFiniteType k).FullSubcategory ⥤ Type u := (reducedFiniteType k).ι ⋙ G
  have hp := leftFibrations_redBase X
  -- the points over finite type
  let lx : ∀ (B : RedAlg k) (_ : Algebra.FiniteType k B.obj) (x : redPoints X _⦋0⦌),
      (redBase X).app _ x = nerveEquiv.symm B →
      (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) _⦋0⦌ :=
    fun B hB x hx =>
    ⟨(x.1.1, nerveEquiv.symm ⟨B.obj, hB, B.property⟩),
      x.2.trans ((congrArg _ hx).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)))⟩
  have hval : ∀ (B : RedAlg k) (hB : Algebra.FiniteType k B.obj) (x : redPoints X _⦋0⦌)
      (hx : (redBase X).app _ x = nerveEquiv.symm B), ∃ c : G.obj B.obj,
      e.app _ (lx B hB x hx) =
        nerveEquiv.symm (F'.elementsMk ⟨B.obj, hB, B.property⟩ c) := fun B hB x hx =>
    exists_eq_elementsMk (ConcreteCategory.congr_hom (NatTrans.congr_app he.1 _) (lx B hB x hx))
  choose v hv using hval
  have hnat : ∀ (B C : RedAlg k) (hB : Algebra.FiniteType k B.obj)
      (hC : Algebra.FiniteType k C.obj) (f : B ⟶ C) (x y : redPoints X _⦋0⦌)
      (E : SSet.Edge x y) (hx : (redBase X).app _ x = nerveEquiv.symm B)
      (hy : (redBase X).app _ y = nerveEquiv.symm C),
      (redBase X).app _ E.edge = ComposableArrows.mk₁ f →
        G.map f.hom (v B hB x hx) = v C hC y hy := by
    intro B C hB hC f x y E hx hy hE
    let f' : (⟨B.obj, hB, B.property⟩ : (reducedFiniteType k).FullSubcategory) ⟶
        ⟨C.obj, hC, C.property⟩ := ObjectProperty.homMk f.hom
    let z : (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) _⦋1⦌ :=
      ⟨(E.edge.1.1, ComposableArrows.mk₁ f'), E.edge.2.trans ((congrArg _ hE).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
          (ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm)))⟩
    let E' : SSet.Edge (lx B hB x hx) (lx C hC y hy) := SSet.Edge.mk z
      (Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) E.src_eq) (ComposableArrows.ext₀ rfl)))
      (Subtype.ext (Prod.ext (congrArg (fun w => w.1.1) E.tgt_eq) (ComposableArrows.ext₀ rfl)))
    exact eq_of_elements_edge (F := F') ((E'.map e).ofEq (hv B hB x hx) (hv C hC y hy))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app he.1 _) z).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨η, hη, hagree⟩ := exists_map_elements hp hw v hnat
  have hd := isDiscreteLeftFibration_elements_small F
  have hr : toRedPoints X ≫ η = e ≫ nerveMap (elementsBaseMap (finiteTypeToRed k) F) := by
    refine hd.hom_ext ?_ fun z => ?_
    · rw [Category.assoc, hη]
      exact (isPullback_toRedPoints X).w.trans
        ((congrArg (· ≫ nerveMap (finiteTypeToRed k)) he.1.symm).trans (Category.assoc _ _ _))
    · obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective
        ((Prestack.restrictedPoints.base X _).app _ z)
      let x := (toRedPoints X).app _ z
      have hx : (redBase X).app _ x = nerveEquiv.symm ((finiteTypeToRed k).obj B) :=
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_toRedPoints X).w _) z).trans
          (congrArg ((nerveMap (finiteTypeToRed k)).app _) hB.symm)).trans
            (ComposableArrows.ext₀ rfl)
      have hz : lx _ B.property.1 x hx = z :=
        Subtype.ext (Prod.ext (ConcreteCategory.congr_hom
          (NatTrans.congr_app (toRedPoints_point X) (op ⦋0⦌)) z :) hB)
      refine (hagree _ B.property.1 x hx).trans ?_
      have h' := (congrArg (e.app _) hz).symm.trans (hv _ B.property.1 x hx)
      exact (ComposableArrows.ext₀ rfl).trans
        (congrArg ((nerveMap (elementsBaseMap (finiteTypeToRed k) F)).app _) h').symm
  refine ⟨η, hη, hr, fun A _ => ?_⟩
  refine SSet.Eventual.isWeakEquivalence_fibre_apex hp (leftFibrations_nerveMap_π_small F) η hη
    (h₀ := snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)
    (by rw [SSet.ι₁_comp_assoc, ι₁_subCocone]; exact SSet.comp_const _ _) ?_
    (subVertex A ⟨⊥, Subalgebra.fg_bot⟩) (hw A)
    (isWeakEquivalence_start_elements A G (hsurj A) (hinj A)) fun t => ?_
  · have h := CobordismProgram.isWeakEquivalence_of_sSet
      (SSet.isContractible_of_finite_nullhomotopic (exists_homotopy_const_sub A))
    rw [toUnit_unique (toUnit _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ toUnit _)]
    exact h.comp SSet.Eventual.isWeakEquivalence_toUnit_point
  · obtain ⟨S, hS⟩ := exists_sub A t.2
    let B : (reducedFiniteType k).FullSubcategory :=
      ⟨(subRed A S).obj, finiteType_diagram A S, (subRed A S).property⟩
    let c : (Δ[0] : SSet.{u + 1}) ⟶ nerve (reducedFiniteType k).FullSubcategory :=
      SSet.const (nerveEquiv.symm B)
    have hc : (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ SSet.ι₀ ≫
        snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A =
          c ≫ nerveMap (finiteTypeToRed k) := by
      rw [SSet.ι₀_comp_assoc, subCocone, SSet.ι₀_comp_assoc, ι₀_nerveCocone]
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      refine congrArg SSet.const ?_
      change (nerveMap (indexToRed A)).app _ ((subMap A).app _ t.2) = _
      rw [hS]
      exact ComposableArrows.ext₀ rfl
    have sq := (IsPullback.of_hasPullback (Prestack.restrictedPoints.base X
      (reducedFiniteTypeAlgebras k)) c).paste_horiz (isPullback_toRedPoints X)
    have sq' := (IsPullback.of_hasPullback (nerveMap (CategoryOfElements.π F')) c).paste_horiz
      (isPullback_nerve_elementsBaseMap (finiteTypeToRed k) F).flip
    have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
    have : SSet.InnerFibration (Prestack.restrictedPoints.base X (reducedFiniteTypeAlgebras k)) :=
      SSet.leftFibrations.innerFibration (MorphismProperty.of_isPullback
        (P := SSet.leftHornInclusions.rlp) (isPullback_fibreProduct X.proj _) X.property)
    have : SSet.InnerFibration (Prestack.elementsProjection G) :=
      SSet.leftFibrations.innerFibration (leftFibrations_nerveMap_π_small F')
    let m := SSet.pullbackFibreMap e he.1 c
    have hm : HigherCat.IsWeakEquivalence m :=
      (he.isEquivalence_baseChange (IsPullback.of_hasPullback _ c)
        (IsPullback.of_hasPullback _ c) (SSet.pullbackFibreMap_fst e he.1 c)
        (SSet.pullbackFibreMap_snd e he.1 c)).isWeakEquivalence
    have hm' : HigherCat.IsWeakEquivalence
        (SSet.pullbackFibreMap η hη (c ≫ nerveMap (finiteTypeToRed k))) := by
      have e₁ : SSet.pullbackFibreMap η hη (c ≫ nerveMap (finiteTypeToRed k)) =
          sq.isoPullback.inv ≫ m ≫ sq'.isoPullback.hom := by
        rw [Iso.eq_inv_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst,
            sq.isoPullback_hom_fst_assoc, sq'.isoPullback_hom_fst, Category.assoc, hr]
          exact ((congrArg (· ≫ _) (SSet.pullbackFibreMap_fst e he.1 c)).trans
            (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _)
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [e₁]
      exact (HigherCat.isWeakEquivalence_of_isIso _).comp
        (hm.comp (HigherCat.isWeakEquivalence_of_isIso _))
    exact hc.symm ▸ hm'

end ReducedPoints

end
