import Canon.HigherFusion.Condensation.Shape
import Canon.HigherFusion.Condensation.Condenses.Sanity
import Canon.Lemmas.FurtherTheory.Condensation.DiscreteExtension
import Canon.Lemmas.FurtherTheory.Condensation.EvalNerveComplete
import Canon.Lemmas.FurtherTheory.Condensation.Strands
import Canon.Lemmas.FurtherTheory.Condensation.WitnessPoints
import Canon.Lemmas.FurtherTheory.Condensation.SuspensionDesc
import Canon.Lemmas.HigherFusion.Condensation.CondensesNerve
import Canon.Lemmas.HigherFusion.Condensation.ShapeClassify
import Canon.Models.HigherFusion.Condensation.ShapeCondensation
import Canon.Models.HigherFusion.Condensation.ShapeTwo

/-!
# Tests of the walking condensation and its presentation

The presentation has the two objects `X` and `Y` only. Its maps out are given by the triangle and
the suspended presentation one level down. For `n = 1` its maps into the nerve of a category are the
functors out of the walking retract, and in every dimension those into a category with identity
higher arrows are the retractions, so they factor through the walking 1-condensation.
In every dimension the presentation contains a condensation of `X` onto `Y`, so a map out of it
gives a condensation of the images; for `n = 2` the composite `f ∘ g` of a map into the 2-category
of the line and the zero space is the line, of which alone the identity is a retract.
Every object is a condensate of itself. With no direction only equal points of a discrete space
are condensates of one another. In the nerve of a category the condensates of `x` are its
retracts, so they agree with the condensations given by composition witnesses; in the walking
retract the small object is a condensate of the big one and not conversely. The two objects of
the presentation for `n = 1` are different, and for `n = 2` its composite `f ∘ g` can be sent to
an arrow of which the identity is a proper retract. The suspension used in the recursion has two
objects, the given space as the arrows between them, and maps out of it are fixed by their values
on these. The objects `X` and `Y` differ in every dimension, and in each of the two gluings a leg
is a levelwise monomorphism. The walking condensation is complete, it keeps `X` and `Y` apart, its
functors into a category with a complete nerve are the retractions, and any free model compares
with it by equivalences. In every dimension `X` condenses onto `Y` in the walking condensation,
every functor out of it gives a condensation; into a complete space with discrete levels the
functors are exactly the data `f`, `g` with a diagram one level down from their composite to the
identity, and those into a category with identity higher arrows are exactly the retractions; in the 2-category of marked strands there is one whose
composite is no identity, so in the walking 2-condensation no composite of a condensation of `X`
onto `Y` is equivalent to the identity of `Y`.
-/

namespace HigherFusion.CondensationShapeSanity

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

/-- Every object of every n-uple simplicial space is a condensate of itself. -/
theorem isCondensate_self {n : ℕ} (C : NUpleSimplicialSpace.{u} n) (x : C.Obj) :
    IsShapeCondensate C x x := by
  have e : ∀ p : (condensationPresentation.{u} n).Obj,
      (coherentNat.evalAt (op (zeroIndex n)) p).app (op ⦋0⦌)
        (coherentNat.ofNatTrans (constMap x (condensationPresentation.{u} n))) = x := fun p => by
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
    change (C.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      ((C.map (toZero (zeroIndex n)).op).app (op ⦋0⦌) x) = x
    rw [hom_zeroIndex_ext (toZero (zeroIndex n)) (𝟙 _), op_id, C.map_id,
      SimplexCategory.const_eq_id, op_id, (C.obj _).map_id]
    rfl
  exact ⟨coherentNat.ofNatTrans (constMap x _), congrArg SSet.π₀.mk (e _),
    congrArg SSet.π₀.mk (e _)⟩

/-- With no direction only equal points of a discrete space are condensates of one another. -/
theorem isCondensate_zero_iff (S : Type u) (x y : S) :
    IsShapeCondensate (N := 0) ((Functor.const _).obj S ⋙ HigherCat.discrete) x y ↔ x = y := by
  refine ⟨?_, fun h => h ▸ isCondensate_self (n := 0)
    ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj S ⋙ HigherCat.discrete) x⟩
  rintro ⟨φ, hx, hy⟩
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj S) φ
  erw [coherentNat.evalAt_ofNatTrans] at hx hy
  have inj : ∀ {a b : S},
      SSet.π₀.mk (X := HigherCat.discrete.obj S) a = SSet.π₀.mk b → a = b := fun h => by
    have := congrArg (discreteHomEquiv (𝟙 (HigherCat.discrete.obj S))) h
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at this
    exact this
  have hXY : SSet.π₀.mk (X := (condensationPresentation.{u} 0).obj (op (zeroIndex 0)))
      (condensationPresentationX 0) = SSet.π₀.mk (condensationPresentationY 0) := by
    change SSet.π₀.mk (generatorValue (representable.desc _)) =
      SSet.π₀.mk (generatorValue (representable.desc _))
    erw [generatorValue_desc, generatorValue_desc]
    refine SSet.π₀.sound (SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ?_ ?_) <;>
      exact SSet.stdSimplex.objEquiv.injective (by decide)
  have h := congrArg (discreteHomEquiv (α.app (op (zeroIndex 0)))) hXY
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h
  exact (inj hx).symm.trans (h.trans (inj hy))

section Nerve

variable (C : Type u) [Category.{u} C]

/-- In the nerve of a category `y` is a condensate of `x` exactly when it is a retract of `x`:
there are `f : x ⟶ y` and `g : y ⟶ x` with `f ∘ g` the identity of `y`. -/
theorem isCondensate_nerve_iff_retract (x y : C) :
    IsShapeCondensate (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y :=
  isCondensate_nerve_iff x y

/-- In the nerve of a category a functor out of the presentation and a condensation given by
composition witnesses exist between the same objects. -/
theorem isCondensate_iff_condenses (x y : C) :
    IsShapeCondensate (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      Condenses (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) := by
  rw [isCondensate_nerve_iff x y, CondensationSanity.condenses_nerve_iff]
  exact ⟨fun ⟨f, g, h⟩ => ⟨g, f, h⟩, fun ⟨g, f, h⟩ => ⟨f, g, h⟩⟩

/-- The small object of the walking retract is a condensate of the big one. -/
theorem small_isCondensate_big :
    IsShapeCondensate (discreteSpace.obj (nerve WalkingRetract.{u}))
      (nerveEquiv.symm WalkingRetract.big) (nerveEquiv.symm WalkingRetract.small) :=
  (isCondensate_nerve_iff _ _).2 ⟨WalkingRetract.proj, WalkingRetract.incl, rfl⟩

/-- The big object of the walking retract is not a condensate of the small one. -/
theorem big_not_isCondensate_small :
    ¬ IsShapeCondensate (discreteSpace.obj (nerve WalkingRetract.{u}))
      (nerveEquiv.symm WalkingRetract.small) (nerveEquiv.symm WalkingRetract.big) := by
  rw [isCondensate_nerve_iff]
  rintro ⟨p, i, h⟩
  change WalkingRetract.Hom _ _ at p i
  cases p
  cases i
  exact WalkingRetract.idem_ne_id h

end Nerve

/-- The two objects of the presentation for `n = 1` are different, also up to a path. -/
theorem shapeX_ne_shapeY :
    SSet.π₀.mk (condensationPresentationX.{u} 1) ≠ SSet.π₀.mk (condensationPresentationY.{u} 1) :=
        by
  intro h
  have h' := congrArg (discreteHomEquiv (toWalkingRetract.{u}.app (op (zeroIndex 1)))) h
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  have h'' := congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
    (objMap_toWalkingRetract_X.symm.trans (h'.trans objMap_toWalkingRetract_Y))
  exact WalkingRetract.noConfusion h''

/-- For `n = 2` there is a map into the functions on edges in which loops through the big object are
big, sending `X` to the big object and `Y` to the small one: the composite `f ∘ g` condenses onto
the identity of `Y`, which is then a proper retract of it. -/
theorem shape_two_composite_big :
    ∃ φ : condensationPresentation.{u} 2 ⟶ loopRule.{u},
      objMap (φ ≫ loopRuleι) (condensationPresentationX 2) =
        (fun _ => ComposableArrows.mk₀ WalkingRetract.big) ∧
      objMap (φ ≫ loopRuleι) (condensationPresentationY 2) =
        fun _ => ComposableArrows.mk₀ WalkingRetract.small :=
  exists_shape_two_map

/-- No map of the presentation into the nerve of the walking retract sends `X` to the small
object and `Y` to the big one. -/
theorem not_exists_map_reversed :
    ¬ ∃ φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve WalkingRetract.{u}),
      objMap φ (condensationPresentationX 1) = nerveEquiv.symm WalkingRetract.small ∧
        objMap φ (condensationPresentationY 1) = nerveEquiv.symm WalkingRetract.big := by
  rintro ⟨φ, hx, hy⟩
  obtain ⟨X, Y, p, i, w, hX, hY⟩ := exists_retract_of_natTrans φ
  obtain rfl : X = .small := nerveEquiv.symm.injective (hX.symm.trans hx)
  obtain rfl : Y = .big := nerveEquiv.symm.injective (hY.symm.trans hy)
  change WalkingRetract.Hom _ _ at p i
  cases p
  cases i
  exact WalkingRetract.idem_ne_id w

/-- The presentation maps to the nerve of the walking retract with `X` going to the big object and
`Y` to the small one, so no relation makes `g ∘ f` an identity. -/
theorem exists_map_big_small :
    ∃ φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve WalkingRetract.{u}),
      objMap φ (condensationPresentationX 1) = nerveEquiv.symm WalkingRetract.big ∧
        objMap φ (condensationPresentationY 1) = nerveEquiv.symm WalkingRetract.small :=
  ⟨toWalkingRetract, objMap_toWalkingRetract_X, objMap_toWalkingRetract_Y⟩

/-- A map of the presentation for `n = 1` into the nerve of a category with given values at `X`
and `Y` is the same as a retraction of the one onto the other: every retraction occurs and
nothing more is imposed. -/
theorem exists_map_iff_retract (C : Type u) [Category.{u} C] (x y : C) :
    (∃ φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C),
        objMap φ (condensationPresentationX 1) = nerveEquiv.symm x ∧
          objMap φ (condensationPresentationY 1) = nerveEquiv.symm y) ↔
      ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y := by
  refine ⟨fun ⟨φ, hx, hy⟩ => ?_, fun ⟨f, g, h⟩ => ?_⟩
  · obtain ⟨X, Y, f, g, w, hX, hY⟩ := exists_retract_of_natTrans φ
    obtain rfl : X = x := nerveEquiv.symm.injective (hX.symm.trans hx)
    obtain rfl : Y = y := nerveEquiv.symm.injective (hY.symm.trans hy)
    exact ⟨f, g, w⟩
  · refine ⟨toWalkingRetract ≫ discreteSpace.map (nerveMap (WalkingRetract.desc f g h)), ?_, ?_⟩
    · exact (congrArg (objMap (discreteSpace.map (nerveMap (WalkingRetract.desc f g h))))
        objMap_toWalkingRetract_X).trans (ComposableArrows.ext₀ rfl)
    · exact (congrArg (objMap (discreteSpace.map (nerveMap (WalkingRetract.desc f g h))))
        objMap_toWalkingRetract_Y).trans (ComposableArrows.ext₀ rfl)

/-- Maps of the presentation for `n = 1` into the nerve of a category are exactly the functors
out of the walking retract. -/
theorem bijective_maps_functors (C : Type u) [Category.{u} C] :
    Function.Bijective fun F : WalkingRetract.{u} ⥤ C =>
      (toWalkingRetract ≫ discreteSpace.map (nerveMap F) :
        condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)) := by
  let V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C
  obtain ⟨hi, hs⟩ := HigherFusion.bijective_classes_toWalkingRetract.{u} C
  refine ⟨fun F G h => ?_, fun φ => ?_⟩
  · have h' := hi (a₁ := SSet.π₀.mk (coherentNat.ofNatTrans (discreteSpace.map (nerveMap F))))
      (a₂ := SSet.π₀.mk (coherentNat.ofNatTrans (discreteSpace.map (nerveMap G)))) (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        erw [coherentNat.precomp_ofNatTrans, coherentNat.precomp_ofNatTrans]
        exact congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) h)
    have h'' : nerveMap F = nerveMap G := by
      ext j t
      exact congrArg (fun m : discreteSpace.obj (nerve WalkingRetract.{u}) ⟶ _ =>
        (m.app (op fun _ => j.unop)).app (op ⦋0⦌) t) (natTrans_eq_of_π₀_mk_eq (V := V) h')
    exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective (X := Cat.of WalkingRetract.{u})
      (Y := Cat.of C) (a₁ := F.toCatHom) (a₂ := G.toCatHom) h'')
  · obtain ⟨q, hq⟩ := hs (SSet.π₀.mk (coherentNat.ofNatTrans φ))
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
    rw [SSet.mapπ₀_mk] at hq
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) a
    obtain ⟨F, rfl⟩ := exists_eq_map_nerveMap α
    erw [coherentNat.precomp_ofNatTrans] at hq
    exact ⟨F, natTrans_eq_of_π₀_mk_eq (V := V) hq⟩

/-- In every dimension at least one the presentation has the objects `X` and `Y` only. -/
theorem objects_eq_X_or_Y (n : ℕ) (z : (condensationPresentation.{u} (n + 1)).Obj) :
    z = condensationPresentationX (n + 1) ∨ z = condensationPresentationY (n + 1) :=
  Condensation.eq_X_or_eq_Y_condensationShape n z

/-! ### The condensation in the presentation -/

/-- In every dimension `X` condenses onto `Y` in the presentation: the triangle, with the
suspended presentation one level down as the condensation of its long side onto the identity. -/
theorem condenses_condensationShape : ∀ n : ℕ,
    Condenses (condensationPresentation.{u} n) (condensationPresentationX n)
        (condensationPresentationY n)
  | 0 => by
    refine ⟨SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ?_ ?_⟩ <;>
      refine Eq.trans ?_ (generatorValue_desc _).symm <;>
      exact SSet.stdSimplex.objEquiv.injective (by decide)
  | n + 1 => by
    obtain ⟨t, Φ, hX, hY, -⟩ := ShapeCondensation.exists_shapeArrows (𝟙
        (condensationPresentation.{u} (n + 1)))
    have h := CondensationSanity.map Φ (condenses_condensationShape n)
    rw [hX, hY] at h
    exact CondensationSanity.condenses_succ_iff.2 ⟨t, h⟩

/-- In every dimension a map out of the presentation gives a condensation of the image of `X`
onto the image of `Y`. -/
theorem condenses_of_map {n : ℕ} {C : NUpleSimplicialSpace.{u} n}
    (φ : condensationPresentation.{u} n ⟶ C) :
    Condenses C (objMap φ (condensationPresentationX n)) (objMap φ (condensationPresentationY n)) :=
  CondensationSanity.map φ (condenses_condensationShape n)

/-- For `n = 2`: a map of the presentation into the 2-category of the line and the zero space
sends `f ∘ g` to the line, as the identity is no retract of the zero space. -/
theorem isLineVertex_longSide (φ : condensationPresentation.{0} 2 ⟶ deloopingSpace zeroLineGamma) :
    CondensationSanity.isLineVertex (objMap CondensationSanity.oneObjectRow
      ((φ.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌)
        (((condensationPresentation.{0} 2).map (firstHom 1 (SimplexCategory.δ (1 : Fin 3))).op).app
          (op ⦋0⦌) (Condensation.shapeTriangle 1)))) = true := by
  obtain ⟨t, Φ, hX, hY, hv⟩ := ShapeCondensation.exists_shapeArrows φ
  rw [← hv]
  exact CondensationSanity.isLineVertex_of_condenses
    (CondensationSanity.map (Φ ≫ CondensationSanity.toRow _ _) (condenses_condensationShape 1))
    ((congrArg CondensationSanity.isLineArrow hY).trans (CondensationSanity.isLineArrow_idHom _))

section Suspension

variable {n : ℕ} (P : NUpleSimplicialSpace.{u} n)

/-- The suspension used in the recursion has the two objects `0` and `1` and no other. -/
theorem suspension_objects :
    suspensionPt P 0 ≠ suspensionPt P 1 ∧
      ∀ x : (suspension.obj P).Obj, x = suspensionPt P 0 ∨ x = suspensionPt P 1 := by
  refine ⟨fun h => ?_, fun x => ?_⟩
  · have h' := congrArg (fun t : (suspension.obj P).Obj => t.1.1.down.toOrderHom 0) h
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)
  · obtain ⟨i, rfl⟩ := exists_eq_suspensionPt P x
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The arrows from `0` to `1` of the suspension are `P`, those from an object to itself the
point, and there are none from `1` to `0`. -/
theorem suspension_homs :
    IsIso (suspensionToHom P) ∧ (∀ i, IsIso (idHomMap (suspension.obj P) (suspensionPt P i))) ∧
      ∀ k, IsEmpty ((((suspension.obj P).homSpace (suspensionPt P 1) (suspensionPt P 0)).obj k)
        _⦋0⦌) :=
  ⟨isIso_suspensionToHom P, isIso_idHomMap_suspension P,
    isEmpty_homSpace_suspension_one_zero P⟩

variable {P}

/-- A map out of the suspension is determined by the values at the two objects and its
restriction to `P` in the arrows from `0` to `1`. -/
theorem suspension_hom_ext {X : NUpleSimplicialSpace.{u} (n + 1)}
    {φ ψ : suspension.obj P ⟶ X}
    (h₀ : ∀ v, objMap φ (suspensionPt P v) = objMap ψ (suspensionPt P v))
    (h₁ : suspensionEdge P ≫ (curryMap φ).app (op ⦋1⦌) =
      suspensionEdge P ≫ (curryMap ψ).app (op ⦋1⦌)) : φ = ψ := by
  ext ⟨K⟩ L p
  change SuspensionSimplex P K L at p
  by_cases hc : IsConstantMap p.1.1.down
  · let q : ((suspension.obj P).obj (op K)).obj L :=
      ((suspension.obj P).obj (op K)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
        (((suspension.obj P).map (toZero K).op).app (op ⦋0⦌)
          (suspensionPt P (p.1.1.down.toOrderHom 0)))
    have hq : (q : SuspensionSimplex P K L) = p := by
      refine (SuspensionSimplex.ext_of_isConstantMap (q := q) ?_ hc).symm
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      exact le_antisymm ((p.1.1.down.toOrderHom.monotone (Fin.le_last x)).trans hc.ge)
        (p.1.1.down.toOrderHom.monotone (Fin.zero_le x))
    rw [← hq]
    change (φ.app (op K)).app L q = (ψ.app (op K)).app L q
    erw [NatTrans.naturality_apply (φ.app (op K)), NatTrans.naturality_apply (ψ.app (op K))]
    refine congrArg _ ?_
    have e := fun f : suspension.obj P ⟶ X => congrArg
      (fun m => m.app (op ⦋0⦌) (suspensionPt P (p.1.1.down.toOrderHom 0)))
      (f.naturality (toZero K).op)
    exact (e φ).trans ((congrArg _ (h₀ _)).trans (e ψ).symm)
  · obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    cases z with
    | none => exact absurd (hp.1 rfl) hc
    | some z =>
      let s : K ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) :=
        Fin.cases (motive := fun i => K i ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) i) c
          fun _ => 𝟙 _
      let e : ((suspension.obj P).obj (op ((consFunctor n).obj (⦋1⦌, restIndex K)))).obj L :=
        ((suspensionEdge P).app (op (restIndex K))).app L z
      have he : ((suspension.obj P).map s.op).app L e = ⟨(⟨c⟩, some z), hp⟩ := by
        refine SuspensionSimplex.ext (Category.comp_id c) ?_
        change (if IsConstantMap (c ≫ 𝟙 ⦋1⦌) then none
          else some ((P.map (restHom s).op).app L z)) = some z
        rw [Category.comp_id, if_neg hc]
        exact congrArg some (congrArg (fun m => m.app L z) (P.map_id (op (restIndex K))))
      rw [← he]
      have ha := fun f : suspension.obj P ⟶ X => congrArg (fun m => m.app L e)
        (f.naturality s.op)
      refine (ha φ).trans ((congrArg ((X.map s.op).app L) ?_).trans (ha ψ).symm)
      exact congrArg (fun m => (m.app (op (restIndex K))).app L z) h₁

end Suspension

/-- Of two parallel suspended arrows each is the arrow of its object: distinct objects give
distinct arrows. -/
theorem suspendedPair_separates {n : ℕ} {P : NUpleSimplicialSpace.{u} n}
    (x y : representable.{u} (zeroIndex n) ⟶ P) (h : generatorValue x ≠ generatorValue y) :
    pushout.inl _ _ ≫ suspendedPair x y ≠ pushout.inr _ _ ≫ suspendedPair x y := fun e => by
  rw [suspendedPair, pushout.inl_desc, pushout.inr_desc] at e
  have e' := congrArg generatorValue e
  rw [suspendedArrow, suspendedArrow, generatorValue_desc, generatorValue_desc] at e'
  exact h (Option.some.inj (congrArg (fun t => t.1.2) e'))

section Gluing

variable {n : ℕ}

/-- Evaluation at a level and a degree. -/
abbrev evalLevel (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    NUpleSimplicialSpace.{u} n ⥤ Type u :=
  (evaluation _ SSet.{u}).obj K ⋙ (evaluation _ (Type u)).obj L

theorem pushout_cases {A B C : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) (g : A ⟶ C)
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((pushout f g).obj K).obj L) :
    (∃ b, p = ((pushout.inl f g).app K).app L b) ∨
      ∃ c, p = ((pushout.inr f g).app K).app L c :=
  (Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout f g).map (evalLevel K L)) p).imp
    (fun ⟨b, h⟩ => ⟨b, h.symm⟩) fun ⟨c, h⟩ => ⟨c, h.symm⟩

theorem coprod_cases {B C : NUpleSimplicialSpace.{u} n}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((B ⨿ C).obj K).obj L) :
    (∃ b, p = ((coprod.inl : B ⟶ B ⨿ C).app K).app L b) ∨
      ∃ c, p = ((coprod.inr : C ⟶ B ⨿ C).app K).app L c := by
  have h := isColimitMapCoconeBinaryCofanEquiv (evalLevel.{u} K L) _ _
    (isColimitOfPreserves (evalLevel.{u} K L) (coprodIsCoprod B C))
  obtain ⟨-, -, hc⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨h⟩
  by_cases hp : p ∈ Set.range ((evalLevel.{u} K L).map (coprod.inl : B ⟶ B ⨿ C))
  · obtain ⟨b, hb⟩ := hp
    exact Or.inl ⟨b, hb.symm⟩
  · have : p ∈ Set.range ((evalLevel.{u} K L).map (coprod.inr : C ⟶ B ⨿ C)) := by
      by_contra hr
      exact hp (by_contra fun h' => hr (by
        rw [← Set.mem_compl_iff] at h'
        exact (hc.compl_eq.symm ▸ h' : _)))
    obtain ⟨c, hc⟩ := this
    exact Or.inr ⟨c, hc.symm⟩

theorem mono_of_app_injective {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B)
    (h : ∀ K L, Function.Injective ((f.app K).app L)) : Mono f := by
  have : ∀ K, Mono (f.app K) := fun K =>
    have : ∀ L, Mono ((f.app K).app L) := fun L => (mono_iff_injective _).2 (h K L)
    NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app f

/-- The first gluing: the ends `0` and `2` of the triangle are two different points in every
level. -/
theorem mono_loopTriangle_ends (n : ℕ) :
    Mono (coprod.desc (representableMap.{u} (firstVertex n (a := ⦋2⦌) 0))
      (representableMap (firstVertex n (a := ⦋2⦌) 2))) := by
  have hl : ∀ K L (b : ((representable.{u} (zeroIndex (n + 1))).obj K).obj L),
      ((coprod.desc (representableMap.{u} (firstVertex n (a := ⦋2⦌) 0))
        (representableMap (firstVertex n (a := ⦋2⦌) 2))).app K).app L
        (((coprod.inl : representable.{u} (zeroIndex (n + 1)) ⟶ _).app K).app L b) =
      ((representableMap.{u} (firstVertex n (a := ⦋2⦌) 0)).app K).app L b := fun K L b =>
    congrArg (fun m : representable.{u} (zeroIndex (n + 1)) ⟶ _ => (m.app K).app L b)
      (coprod.inl_desc _ _)
  have hr : ∀ K L (b : ((representable.{u} (zeroIndex (n + 1))).obj K).obj L),
      ((coprod.desc (representableMap.{u} (firstVertex n (a := ⦋2⦌) 0))
        (representableMap (firstVertex n (a := ⦋2⦌) 2))).app K).app L
        (((coprod.inr : representable.{u} (zeroIndex (n + 1)) ⟶ _).app K).app L b) =
      ((representableMap.{u} (firstVertex n (a := ⦋2⦌) 2)).app K).app L b := fun K L b =>
    congrArg (fun m : representable.{u} (zeroIndex (n + 1)) ⟶ _ => (m.app K).app L b)
      (coprod.inr_desc _ _)
  have sub : ∀ K L (b c : ((representable.{u} (zeroIndex (n + 1))).obj K).obj L), b = c :=
    fun K L b c => ULift.ext _ _ (hom_zeroIndex_ext (b : ULift.{u} (_ ⟶ _)).down _)
  have ne : ∀ K L (b c : ((representable.{u} (zeroIndex (n + 1))).obj K).obj L),
      ((representableMap.{u} (firstVertex n (a := ⦋2⦌) 0)).app K).app L b ≠
        ((representableMap.{u} (firstVertex n (a := ⦋2⦌) 2)).app K).app L c := fun K L b c h => by
    have h' := congrArg (fun t : ULift.{u} (K.unop ⟶ firstIndex n ⦋2⦌) =>
      (t.down 0).toOrderHom 0) h
    exact absurd (show (0 : Fin 3) = 2 from h') (by decide)
  refine mono_of_app_injective _ fun K L p q h => ?_
  rcases coprod_cases p with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> rcases coprod_cases q with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [sub K L b c]
  · exact (ne K L b c ((hl K L b).symm.trans (h.trans (hr K L c)))).elim
  · exact (ne K L c b ((hl K L c).symm.trans (h.symm.trans (hr K L b)))).elim
  · rw [sub K L b c]

/-- The second gluing: two suspended arrows of different objects form a pair of arrows with
common ends and nothing else in common, in every level. -/
theorem mono_suspendedPair {P : NUpleSimplicialSpace.{u} n}
    (x y : representable.{u} (zeroIndex n) ⟶ P) (h : generatorValue x ≠ generatorValue y) :
    Mono (suspendedPair x y) := by
  have hl : ∀ K L a, ((suspendedPair x y).app K).app L
      (((pushout.inl (arrowEndsι.{u} n) (arrowEndsι n)).app K).app L a) =
        ((suspendedArrow x).app K).app L a := fun K L a =>
    congrArg (fun m : representable.{u} (firstIndex n ⦋1⦌) ⟶ _ => (m.app K).app L a)
      (pushout.inl_desc _ _ _)
  have hr : ∀ K L a, ((suspendedPair x y).app K).app L
      (((pushout.inr (arrowEndsι.{u} n) (arrowEndsι n)).app K).app L a) =
        ((suspendedArrow y).app K).app L a := fun K L a =>
    congrArg (fun m : representable.{u} (firstIndex n ⦋1⦌) ⟶ _ => (m.app K).app L a)
      (pushout.inr_desc _ _ _)
  have fst : ∀ (z : representable.{u} (zeroIndex n) ⟶ P) K L
      (a : ((representable.{u} (firstIndex n ⦋1⦌)).obj K).obj L),
      (((suspendedArrow z).app K).app L a).1.1.down =
        (a : ULift.{u} (K.unop ⟶ firstIndex n ⦋1⦌)).down 0 := fun z K L a => Category.comp_id _
  have eqArrow : ∀ K L (a b : ((representable.{u} (firstIndex n ⦋1⦌)).obj K).obj L),
      (a : ULift.{u} (K.unop ⟶ firstIndex n ⦋1⦌)).down 0 =
        (b : ULift.{u} (K.unop ⟶ firstIndex n ⦋1⦌)).down 0 → a = b := fun K L a b e => by
    refine ULift.ext _ _ (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => exact e
    | succ j => exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  have cross : ∀ K L (a b : ((representable.{u} (firstIndex n ⦋1⦌)).obj K).obj L),
      ((suspendedArrow x).app K).app L a = ((suspendedArrow y).app K).app L b →
      ((pushout.inl (arrowEndsι.{u} n) (arrowEndsι n)).app K).app L a =
        ((pushout.inr (arrowEndsι.{u} n) (arrowEndsι n)).app K).app L b := fun K L a b e => by
    obtain rfl : a = b := eqArrow K L a b
      ((fst x K L a).symm.trans ((congrArg (fun t => t.1.1.down) e).trans (fst y K L b)))
    obtain ⟨f⟩ := a
    by_cases hc : IsConstantMap (f 0)
    · obtain ⟨v, hv⟩ : ∃ v : Fin 2, f = toZero K.unop ≫ firstVertex n (a := ⦋1⦌) v := by
        refine ⟨(f 0).toOrderHom 0, funext fun i => ?_⟩
        induction i using Fin.cases with
        | zero =>
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))
          exact le_antisymm (((f 0).toOrderHom.monotone (Fin.le_last p)).trans hc.ge)
            ((f 0).toOrderHom.monotone (Fin.zero_le p))
        | succ j => exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
      subst hv
      have w := fun m : representable.{u} (zeroIndex (n + 1)) ⟶ arrowEnds.{u} n => congrArg
        (fun t => ((m ≫ t).app K).app L (ULift.up (toZero K.unop))) (pushout.condition
          (f := arrowEndsι.{u} n) (g := arrowEndsι n))
      fin_cases v
      · have w' := w coprod.inl
        simp only [← Category.assoc, arrowEndsι, coprod.inl_desc] at w'
        exact w'
      · have w' := w coprod.inr
        simp only [← Category.assoc, arrowEndsι, coprod.inr_desc] at w'
        exact w'
    · have e' := congrArg (fun t => t.1.2) e
      change Option.map _ (if IsConstantMap (f 0 ≫ 𝟙 ⦋1⦌) then none else _) =
        Option.map _ (if IsConstantMap (f 0 ≫ 𝟙 ⦋1⦌) then none else _) at e'
      have hc' : ¬ IsConstantMap (f 0 ≫ 𝟙 ⦋1⦌) := fun q => hc ((Category.comp_id (f 0)) ▸ q)
      rw [if_neg hc', if_neg hc'] at e'
      replace e' := Option.some.inj e'
      have key := congrArg (fun t => (P.map
        (show zeroIndex n ⟶ restIndex K.unop from fun i => SimplexCategory.const _ _ 0).op).app
          (op ⦋0⦌) ((P.obj _).map (SimplexCategory.const ⦋0⦌ L.unop 0).op t)) e'
      refine absurd ?_ h
      have back : ∀ z : P.Obj, (P.map
          (show zeroIndex n ⟶ restIndex K.unop from fun i => SimplexCategory.const _ _ 0).op).app
          (op ⦋0⦌) ((P.obj _).map (SimplexCategory.const ⦋0⦌ L.unop 0).op
            ((P.obj _).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
              ((P.map (restHom f).op).app (op ⦋0⦌) z))) = z := fun z => by
        rw [← Functor.map_comp_apply, ← op_comp,
          Subsingleton.elim (SimplexCategory.const ⦋0⦌ L.unop 0 ≫ SimplexCategory.const L.unop ⦋0⦌
              0)
            (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id]
        exact congrArg (fun m => m.app (op ⦋0⦌) z) (((P.map_comp (X := op (zeroIndex n))
          (restHom f).op _).symm.trans (congrArg P.map (congrArg Quiver.Hom.op
            (hom_zeroIndex_ext _ (𝟙 (zeroIndex n)))))).trans (P.map_id _))
      exact (back _).symm.trans (key.trans (back _))
  refine mono_of_app_injective _ fun K L p q e => ?_
  rcases pushout_cases _ _ p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases pushout_cases _ _ q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [eqArrow K L a b ((fst x K L a).symm.trans ((congrArg (fun t => t.1.1.down)
      ((hl K L a).symm.trans (e.trans (hl K L b)))).trans (fst x K L b)))]
  · exact cross K L a b ((hl K L a).symm.trans (e.trans (hr K L b)))
  · exact (cross K L b a ((hl K L b).symm.trans (e.symm.trans (hr K L a)))).symm
  · rw [eqArrow K L a b ((fst y K L a).symm.trans ((congrArg (fun t => t.1.1.down)
      ((hr K L a).symm.trans (e.trans (hr K L b)))).trans (fst y K L b)))]

/-- The functions on the vertices with values in two points. -/
def verticesToBool (n : ℕ) : NUpleSimplicialSpace.{u} n where
  obj K := HigherCat.discrete.obj (ULift.{u} ((zeroIndex n ⟶ K.unop) → Bool))
  map f := HigherCat.discrete.map (↾fun g => ULift.up fun v => g.down (v ≫ f.unop))

/-- The objects `X` and `Y` of the presentation are different in every dimension, so the second
gluing is a homotopy pushout in each. -/
theorem condensationShapeX_ne_Y :
    ∀ n : ℕ, condensationPresentationX.{u} n ≠ condensationPresentationY n
  | 0 => fun h => by
    change generatorValue (representable.desc _) = generatorValue (representable.desc _) at h
    erw [generatorValue_desc, generatorValue_desc] at h
    exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h) (by decide)
  | n + 1 => fun h => by
    let y₀ : (verticesToBool.{u} (n + 1)).Obj := ULift.up fun _ => false
    let t₀ : ((verticesToBool.{u} (n + 1)).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌ :=
      ULift.up fun v => (v 0).toOrderHom 0 == (1 : Fin 3)
    let L : loopTriangle.{u} n ⟶ verticesToBool.{u} (n + 1) :=
      pushout.desc (representable.desc t₀) (representable.desc y₀) (by
        refine coprod.hom_ext ?_ ?_ <;>
          simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
          rw [representableMap_desc] <;>
          exact congrArg representable.desc (ULift.ext _ _ (funext fun v => rfl)))
    let φ : condensationPresentation.{u} (n + 1) ⟶ verticesToBool.{u} (n + 1) :=
      pushout.desc L (constMap y₀ _) (by
        refine pushout.hom_ext ?_ ?_ <;>
          simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc,
            pushout.inr_desc_assoc, Category.assoc, pushout.inl_desc, loopTriangleY,
            pushout.inr_desc, L]
        all_goals refine representable_hom_ext ?_
        all_goals erw [generatorValue_representableMap_comp, generatorValue_desc]
        all_goals refine ULift.ext _ _ (funext fun v => ?_)
        change (((v ≫ firstHom n (SimplexCategory.δ (1 : Fin 3))) 0).toOrderHom 0 ==
          (1 : Fin 3)) = false
        exact beq_eq_false_iff_ne.2 (Fin.succAbove_ne (1 : Fin 3) _))
    have hx : (objMap φ (condensationPresentationX (n + 1))).down (𝟙 _) = true := by
      change (generatorValue ((loopTriangleX.{u} n ≫ pushout.inl _ _) ≫ φ)).down (𝟙 _) = true
      simp only [loopTriangleX, φ, L, Category.assoc]
      erw [pushout.inl_desc, pushout.inl_desc, representableMap_desc, generatorValue_desc]
      rfl
    have hy : (objMap φ (condensationPresentationY (n + 1))).down (𝟙 _) = false := by
      change (generatorValue ((loopTriangleY.{u} n ≫ pushout.inl _ _) ≫ φ)).down (𝟙 _) = false
      simp only [loopTriangleY, φ, L, Category.assoc]
      erw [pushout.inl_desc, pushout.inr_desc, generatorValue_desc]
    rw [h, hy] at hx
    exact Bool.noConfusion hx

/-- In every dimension the gluing of the suspension is along a levelwise monomorphism. -/
theorem mono_gluing (n : ℕ) :
    Mono (suspendedPair (condensationPresentationData.{u} n).2.1 (condensationPresentationData.{u}
        n).2.2) :=
  mono_suspendedPair _ _ (condensationShapeX_ne_Y n)

end Gluing

section Generators

/-- The generators and their relations: a map out of the presentation for `n + 1` is given by a
triangle with equal vertices `0` and `2` and a map out of the suspended presentation for `n` that
sends `X` to its long side and `Y` to the identity, and is determined by these two. -/
theorem existsUnique_map {n : ℕ} {C : NUpleSimplicialSpace.{u} (n + 1)}
    (τ : (C.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    (ψ : suspension.obj (condensationPresentation.{u} n) ⟶ C)
    (h : (C.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ =
      (C.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ)
    (hX : (ψ.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint (condensationPresentationX
        n)) =
      (C.map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) τ)
    (hY : (ψ.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint (condensationPresentationY
        n)) =
      (C.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌)
        ((C.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ)) :
    ∃! φ : condensationPresentation.{u} (n + 1) ⟶ C,
      (φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n) = τ ∧
        Condensation.shapeInner n ≫ φ = ψ := by
  let L : loopTriangle.{u} n ⟶ C :=
    pushout.desc (representable.desc τ)
      (representable.desc ((C.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ)) (by
      refine coprod.hom_ext ?_ ?_ <;>
        simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
        rw [representableMap_desc]
      exact congrArg representable.desc h)
  have glue : loopTrianglePair n ≫ L =
      suspendedPair (condensationPresentationData.{u} n).2.1 (condensationPresentationData.{u}
          n).2.2 ≫ ψ := by
    refine pushout.hom_ext ?_ ?_ <;>
      simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
        Category.assoc, loopTriangleY, pushout.inl_desc, pushout.inr_desc, L] <;>
      refine representable_hom_ext ?_ <;>
      erw [generatorValue_representableMap_comp, generatorValue_desc]
    · erw [pushout.inl_desc_assoc]
      refine Eq.trans ?_ (congrArg ((ψ.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌))
        (generatorValue_desc (suspendedPoint (condensationPresentationX n)))).symm
      exact hX.symm
    · erw [pushout.inr_desc_assoc]
      refine Eq.trans ?_ (congrArg ((ψ.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌))
        (generatorValue_desc (suspendedPoint (condensationPresentationY n)))).symm
      exact hY.symm
  refine ⟨pushout.desc L ψ glue, ⟨?_, pushout.inr_desc _ _ _⟩, fun φ hφ => ?_⟩
  · change generatorValue ((pushout.inl _ _ ≫ pushout.inl _ _) ≫ pushout.desc L ψ glue) = τ
    erw [Category.assoc, pushout.inl_desc, pushout.inl_desc, generatorValue_desc]
  · obtain ⟨hτ, hψ⟩ := hφ
    refine pushout.hom_ext ?_ (hψ.trans (pushout.inr_desc _ _ _).symm)
    refine Eq.trans ?_ (pushout.inl_desc _ _ _).symm
    have ht : pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ = representable.desc τ :=
      representable_hom_ext ((congrArg generatorValue (Category.assoc _ _ _).symm).trans
        (hτ.trans (generatorValue_desc _).symm))
    refine pushout.hom_ext (ht.trans (pushout.inl_desc _ _ _).symm) ?_
    refine Eq.trans ?_ (pushout.inr_desc _ _ _).symm
    have e₀ := (firstVertex_inl_loopTriangle.{u} n).1
    change loopTriangleY n ≫ _ = _
    rw [← e₀]
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (representableMap _ ≫ ·) ht).trans (representableMap_desc _ _)

end Generators

section OneCategories

variable {C : Type u} [Category.{u} C]

/-- The nerve of a category as an `(n + 1)`-uple simplicial space: no arrows in the further
directions but identities. -/
def constantNerve (n : ℕ) (C : Type u) [Category.{u} C] : NUpleSimplicialSpace.{u} (n + 1) :=
  ((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙ HigherCat.discrete

/-- The value of a map into a level with no arrows but identities at an element is the value at
each of its vertices. -/
theorem ext_constant {n : ℕ} {P : NUpleSimplicialSpace.{u} n}
    {κ κ' : P ⟶ (constantNerve n C).curry.obj (op ⦋1⦌)}
    (h : ∀ p : P.Obj, objMap κ p = objMap κ' p) : κ = κ' := by
  ext ⟨K⟩ L z
  let v : zeroIndex n ⟶ K := fun i => SimplexCategory.const ⦋0⦌ (K i) 0
  let c : ⦋0⦌ ⟶ L.unop := SimplexCategory.const ⦋0⦌ L.unop 0
  have key : ∀ κ'' : P ⟶ (constantNerve n C).curry.obj (op ⦋1⦌),
      (κ''.app (op K)).app L z = objMap κ'' ((P.obj _).map c.op ((P.map v.op).app L z)) := fun κ''
          =>
    ((congrArg ((((constantNerve n C).curry.obj (op ⦋1⦌)).obj _).map c.op)
      (congrArg (fun t => t.app L z) (κ''.naturality v.op))).symm.trans
        (NatTrans.naturality_apply (κ''.app (op (zeroIndex n))) c.op _).symm).trans rfl |>.trans rfl
  exact (key κ).trans ((h _).trans (key κ').symm)

/-- A map into a level with no arrows but identities takes the same value at `X` and `Y`. -/
theorem objMap_constant : ∀ {n : ℕ}
    (κ : condensationPresentation.{u} n ⟶ (constantNerve n C).curry.obj (op ⦋1⦌)),
    objMap κ (condensationPresentationX n) = objMap κ (condensationPresentationY n)
  | 0, κ => by
    obtain ⟨e⟩ := condenses_of_map κ
    have h := congrArg (discreteHomEquiv (𝟙 (HigherCat.discrete.obj
      (ComposableArrows C 1)))) (SSet.π₀.sound e)
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h
    exact h
  | n + 1, κ => by
    have h : ∀ v : Fin 3, objMap κ (((condensationPresentation.{u} (n + 1)).map
        (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌) (Condensation.shapeTriangle n)) =
        (κ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n) := fun v =>
      congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle n))
        (κ.naturality (firstVertex n (a := ⦋2⦌) v).op)
    rw [← Condensation.map_firstVertex_one_shapeTriangle,
      ← Condensation.map_firstVertex_zero_shapeTriangle, h, h]

/-- An object of the category as an object of its nerve. -/
def constantNerveObj (n : ℕ) (x : C) : (constantNerve n C).Obj :=
  show ComposableArrows C 0 from ComposableArrows.mk₀ x

/-- The arrows from `0` to `1` of the suspended presentation under a map to the nerve. -/
noncomputable def innerArrows {n : ℕ} (φ : condensationPresentation.{u} (n + 1) ⟶ constantNerve n C)
    :
    condensationPresentation.{u} n ⟶ (constantNerve n C).curry.obj (op ⦋1⦌) :=
  suspensionEdge _ ≫ (curryMap (Condensation.shapeInner n ≫ φ)).app (op ⦋1⦌)

/-- The long side and the identity of `Y` of the presentation are sent to the images of the two
suspended objects. -/
theorem innerArrows_values {n : ℕ} (φ : condensationPresentation.{u} (n + 1) ⟶ constantNerve n C) :
    objMap (innerArrows φ) (condensationPresentationX n) =
        ((constantNerve n C).map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌)
          ((φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n)) ∧
      objMap (innerArrows φ) (condensationPresentationY n) =
        ((constantNerve n C).map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌)
          (objMap φ (condensationPresentationY (n + 1))) :=
  ⟨(congrArg ((φ.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_X n)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle n))
        (φ.naturality (firstHom n (SimplexCategory.δ (1 : Fin 3))).op)),
    (congrArg ((φ.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_Y n)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) (condensationPresentationY (n + 1)))
        (φ.naturality (toZero (firstIndex n ⦋1⦌)).op))⟩

/-- In a category seen as an `(n + 1)`-category with identity higher arrows the functors out of
the presentation for `n + 1` give exactly the retractions: they factor through the walking
1-condensation. -/
theorem exists_map_constantNerve_iff_retract (n : ℕ) (x y : C) :
    (∃ φ : condensationPresentation.{u} (n + 1) ⟶ constantNerve n C,
        objMap φ (condensationPresentationX (n + 1)) = constantNerveObj n x ∧
          objMap φ (condensationPresentationY (n + 1)) = constantNerveObj n y) ↔
      ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y := by
  refine ⟨fun ⟨φ, hx, hy⟩ => ?_, fun ⟨f, g, w⟩ => ?_⟩
  · obtain ⟨eX, eY⟩ := innerArrows_values φ
    have hh := eX.symm.trans ((objMap_constant _).trans eY)
    have hv : ∀ v, ((constantNerve n C).map (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌)
        ((φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n)) =
          objMap φ (((condensationPresentation.{u} (n + 1)).map
            (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌) (Condensation.shapeTriangle n)) :=
      fun v => (congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle n))
        (φ.naturality (firstVertex n (a := ⦋2⦌) v).op)).symm
    rw [hy] at hh
    let u : ComposableArrows C 2 :=
      (φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n)
    have h₀ : u.obj 0 = y := congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((hv 0).trans ((congrArg (objMap φ)
        (Condensation.map_firstVertex_zero_shapeTriangle n)).trans hy))
    have h₁ : u.obj 1 = x := congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((hv 1).trans ((congrArg (objMap φ)
        (Condensation.map_firstVertex_one_shapeTriangle n)).trans hx))
    have h₂ : u.obj 2 = y := congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((hv 2).trans ((congrArg (objMap φ)
        (Condensation.map_firstVertex_two_shapeTriangle n)).trans hy))
    have h := Functor.congr_hom hh (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have h' : u.map' 0 2 = eqToHom (h₀.trans h₂.symm) := by
      refine h.trans ?_
      change eqToHom _ ≫ 𝟙 y ≫ eqToHom _ = _
      rw [Category.id_comp]
      exact eqToHom_trans _ _
    refine ⟨eqToHom h₁.symm ≫ u.map' 1 2 ≫ eqToHom h₂, eqToHom h₀.symm ≫ u.map' 0 1 ≫ eqToHom h₁,
      ?_⟩
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (u.map' 0 1), ← u.map'_comp 0 1 2, h', eqToHom_trans, eqToHom_trans,
      eqToHom_refl]
  · let τ : ((constantNerve n C).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌ :=
      show ComposableArrows C 2 from ComposableArrows.mk₂ g f
    have hval : ∀ p : (condensationPresentation.{u} n).Obj,
        ((constMap (constantNerveObj n y) (suspension.obj (condensationPresentation.{u} n))).app
          (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) =
        ((constantNerve n C).map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌)
          (constantNerveObj n y) := fun p => by
      change ((constantNerve n C).obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      rfl
    have t₀ : ((constantNerve n C).map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ =
        constantNerveObj n y := ComposableArrows.ext₀ rfl
    obtain ⟨φ, ⟨hτ, -⟩, -⟩ := existsUnique_map τ
      (constMap (constantNerveObj n y) _) (ComposableArrows.ext₀ rfl)
      ((hval _).trans (ComposableArrows.ext₁ rfl rfl (by
        change 𝟙 y = 𝟙 y ≫ (g ≫ f) ≫ 𝟙 y
        simp [w])))
      ((hval _).trans (congrArg _ t₀.symm))
    have hv : ∀ v, objMap φ (((condensationPresentation.{u} (n + 1)).map
        (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌) (Condensation.shapeTriangle n)) =
          ((constantNerve n C).map (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌) τ := fun v =>
      (congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle n))
        (φ.naturality (firstVertex n (a := ⦋2⦌) v).op)).trans
        (congrArg (((constantNerve n C).map (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌)) hτ)
    exact ⟨φ, ((congrArg (objMap φ) (Condensation.map_firstVertex_one_shapeTriangle n).symm).trans
      (hv 1)).trans (ComposableArrows.ext₀ rfl),
      ((congrArg (objMap φ) (Condensation.map_firstVertex_zero_shapeTriangle n).symm).trans
      (hv 0)).trans t₀⟩

/-- In a category seen as an `(n + 1)`-category, in every dimension, the functors out of the
presentation exist between the same objects as the condensations given by composition
witnesses. -/
theorem exists_map_constantNerve_iff_condenses (n : ℕ) (x y : C) :
    (∃ φ : condensationPresentation.{u} (n + 1) ⟶ constantNerve n C,
        objMap φ (condensationPresentationX (n + 1)) = constantNerveObj n x ∧
          objMap φ (condensationPresentationY (n + 1)) = constantNerveObj n y) ↔
      Condenses (constantNerve n C) (constantNerveObj n x) (constantNerveObj n y) :=
  ⟨fun ⟨φ, hx, hy⟩ => hx ▸ hy ▸ condenses_of_map φ, fun h =>
    (exists_map_constantNerve_iff_retract n x y).2
      (HigherFusion.retract_of_condenses_constantNerve h)⟩

/-- A functor out of the presentation into such a category is determined by its two arrows. -/
theorem map_constantNerve_ext {n : ℕ} {φ φ' : condensationPresentation.{u} (n + 1) ⟶ constantNerve n
    C}
    (h : (φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n) =
      (φ'.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n)) : φ = φ' := by
  have nat : ∀ (ψ : condensationPresentation.{u} (n + 1) ⟶ constantNerve n C) {a b}
      (f : a ⟶ b) (z : ((condensationPresentation.{u} (n + 1)).obj (op b)) _⦋0⦌),
      (ψ.app (op a)).app (op ⦋0⦌) (((condensationPresentation.{u} (n + 1)).map f.op).app (op ⦋0⦌) z)
          =
        ((constantNerve n C).map f.op).app (op ⦋0⦌) ((ψ.app (op b)).app (op ⦋0⦌) z) :=
    fun ψ {_ _} f z => congrArg (fun t => t.app (op ⦋0⦌) z) (ψ.naturality f.op)
  have hY : objMap φ (condensationPresentationY (n + 1)) = objMap φ' (condensationPresentationY (n +
      1)) := by
    rw [← Condensation.map_firstVertex_zero_shapeTriangle]
    exact (nat φ _ _).trans ((congrArg _ h).trans (nat φ' _ _).symm)
  obtain ⟨eX, eY⟩ := innerArrows_values φ
  obtain ⟨eX', eY'⟩ := innerArrows_values φ'
  have hIX : objMap (innerArrows φ) (condensationPresentationX n) =
      objMap (innerArrows φ') (condensationPresentationX n) :=
    eX.trans ((congrArg _ h).trans eX'.symm)
  have hIY : objMap (innerArrows φ) (condensationPresentationY n) =
      objMap (innerArrows φ') (condensationPresentationY n) :=
    eY.trans ((congrArg _ hY).trans eY'.symm)
  have hI : innerArrows φ = innerArrows φ' := ext_constant fun p => by
    cases n with
    | zero =>
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective p
      fin_cases i
      · exact (congrArg (objMap (innerArrows φ)) (generatorValue_desc _)).symm.trans
          (hIX.trans (congrArg _ (generatorValue_desc _)))
      · exact (congrArg (objMap (innerArrows φ)) (generatorValue_desc _)).symm.trans
          (hIY.trans (congrArg _ (generatorValue_desc _)))
    | succ m =>
      obtain rfl | rfl := objects_eq_X_or_Y m p
      · exact hIX
      · exact hIY
  have hi : Condensation.shapeInner n ≫ φ = Condensation.shapeInner n ≫ φ' :=
    suspension_hom_ext (fun v => (congrArg (objMap φ)
      (Condensation.objMap_shapeInner_suspensionPt n v)).trans (hY.trans (congrArg (objMap φ')
      (Condensation.objMap_shapeInner_suspensionPt n v)).symm)) hI
  have nX := nat φ' (firstHom n (SimplexCategory.δ (1 : Fin 3))) (Condensation.shapeTriangle n)
  have nY := nat φ' (toZero (firstIndex n ⦋1⦌)) (condensationPresentationY (n + 1))
  have v₀ := (nat φ' (firstVertex n (a := ⦋2⦌) 0) (Condensation.shapeTriangle n)).symm.trans
    (congrArg (objMap φ') (Condensation.map_firstVertex_zero_shapeTriangle n))
  have v₂ := (nat φ' (firstVertex n (a := ⦋2⦌) 2) (Condensation.shapeTriangle n)).symm.trans
    (congrArg (objMap φ') (Condensation.map_firstVertex_two_shapeTriangle n))
  exact (existsUnique_map _ (Condensation.shapeInner n ≫ φ') (v₂.trans v₀.symm)
    ((congrArg ((φ'.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_X n)).trans nX)
    ((congrArg ((φ'.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_Y n)).trans
      (nY.trans (congrArg _ v₀.symm)))).unique ⟨h, hi⟩ ⟨rfl, rfl⟩

end OneCategories

/-! ### The walking condensation -/

/-- The walking condensation is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_condensationShape (n : ℕ) :
    IsCompleteNFoldSegal (condensationShape.{u} n) :=
  (isFreeOn_condensationShapeUnit n).1

/-- A functor out of the walking 1-condensation into the walking retract sends `X` to the big
object and `Y` to the small one, so no relation makes `g ∘ f` an identity. -/
theorem exists_functor_big_small :
    ∃ φ : condensationShape.{u} 1 ⟶ discreteSpace.obj (nerve WalkingRetract.{u}),
      objMap φ (condensationShapeX 1) = nerveEquiv.symm WalkingRetract.big ∧
        objMap φ (condensationShapeY 1) = nerveEquiv.symm WalkingRetract.small := by
  obtain ⟨γ, hγ⟩ := ((isFreeOn_condensationShapeUnit.{u} 1).2 _
    WalkingRetract.isCompleteNFoldSegal_nerve).bijective_mapπ₀.2
      (SSet.π₀.mk (coherentNat.ofNatTrans toWalkingRetract.{u}))
  obtain ⟨γ, rfl⟩ := SSet.π₀.mk_surjective γ
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) γ
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  have hG : condensationShapeUnit 1 ≫ G = toWalkingRetract.{u} := natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) hγ
  exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX 1)) hG).trans
      objMap_toWalkingRetract_X,
    (congrArg (fun t => objMap t (condensationPresentationY 1)) hG).trans
      objMap_toWalkingRetract_Y⟩

/-- The objects `X` and `Y` of the walking 1-condensation are different. -/
theorem functor_X_ne_Y :
    SSet.π₀.mk (condensationShapeX.{u} 1) ≠ SSet.π₀.mk (condensationShapeY.{u} 1) := by
  intro h
  obtain ⟨φ, hX, hY⟩ := exists_functor_big_small.{u}
  have h' := congrArg (discreteHomEquiv (φ.app (op (zeroIndex 1)))) h
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  exact WalkingRetract.noConfusion
    (congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
      (hX.symm.trans (h'.trans hY)))

/-- Functors out of the walking 1-condensation into a category with discrete levels whose nerve is
complete are its retractions: every retraction occurs and every functor gives one. -/
theorem exists_functor_iff_retract (C : Type u) [Category.{u} C]
    (hC : IsCompleteNFoldSegal (discreteSpace.obj (nerve C))) (x y : C) :
    (∃ φ : condensationShape.{u} 1 ⟶ discreteSpace.obj (nerve C),
        objMap φ (condensationShapeX 1) = nerveEquiv.symm x ∧
          objMap φ (condensationShapeY 1) = nerveEquiv.symm y) ↔
      ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y := by
  rw [← exists_map_iff_retract C x y]
  refine ⟨fun ⟨φ, hX, hY⟩ => ⟨condensationShapeUnit 1 ≫ φ, hX, hY⟩, fun ⟨φ, hX, hY⟩ => ?_⟩
  obtain ⟨γ, hγ⟩ := ((isFreeOn_condensationShapeUnit.{u} 1).2 _ hC).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans φ))
  obtain ⟨γ, rfl⟩ := SSet.π₀.mk_surjective γ
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) γ
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  have hG : condensationShapeUnit 1 ≫ G = φ := natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) hγ
  exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX 1)) hG).trans hX,
    (congrArg (fun t => objMap t (condensationPresentationY 1)) hG).trans hY⟩

/-- A model of the walking condensation is determined up to a levelwise weak equivalence under
the generators: the choice of the free replacement does not matter. -/
theorem exists_comparison {n : ℕ} {R : NUpleSimplicialSpace.{u} n}
    {i : condensationPresentation.{u} n ⟶ R} (hi : IsFreeOn i) :
    ∃ (R' : NUpleSimplicialSpace.{u} n) (a : R ⟶ R') (b : condensationShape n ⟶ R'),
      condensationShapeUnit n ≫ b = i ≫ a ∧ IsFreeOn (i ≫ a) ∧
        ∀ C, IsCompleteNFoldSegal C → IsWeakEquivalence (coherentNat.precomp b C) := by
  refine ⟨(freeReplacement n).obj R, (freeReplacementUnit n).app R, (freeReplacement n).map i,
    ((freeReplacementUnit n).naturality i).symm, ⟨(isFreeOn_freeReplacementUnit R).1,
      fun C hC => ?_⟩, fun C hC => ?_⟩
  · rw [coherentNat.precomp_comp]
    exact ((isFreeOn_freeReplacementUnit R).2 C hC).comp (hi.2 C hC)
  · refine IsWeakEquivalence.of_comp_right ((isFreeOn_condensationShapeUnit n).2 C hC) ?_
    have e : coherentNat.precomp ((freeReplacement n).map i) C ≫
        coherentNat.precomp (condensationShapeUnit n) C =
          coherentNat.precomp ((freeReplacementUnit n).app R) C ≫ coherentNat.precomp i C :=
      (coherentNat.precomp_comp (condensationShapeUnit n) ((freeReplacement n).map i) C).symm.trans
        ((congrArg (fun t => coherentNat.precomp t C)
          ((freeReplacementUnit n).naturality i).symm).trans (coherentNat.precomp_comp _ _ C))
    exact e ▸ ((isFreeOn_freeReplacementUnit R).2 C hC).comp (hi.2 C hC)

/-! ### The walking condensation in every dimension -/

/-- In the walking condensation of every dimension `X` condenses onto `Y`. -/
theorem condenses_condensationShapeX_Y (n : ℕ) :
    Condenses (condensationShape.{u} n) (condensationShapeX n) (condensationShapeY n) :=
  condenses_of_map (condensationShapeUnit n)

/-- In every dimension a functor out of the walking condensation gives a condensation of the
image of `X` onto the image of `Y`. -/
theorem condenses_of_functor {n : ℕ} {C : NUpleSimplicialSpace.{u} n}
    (φ : condensationShape.{u} n ⟶ C) :
    Condenses C (objMap φ (condensationShapeX n)) (objMap φ (condensationShapeY n)) :=
  CondensationSanity.map φ (condenses_condensationShapeX_Y n)

/-- In every dimension the functors out of the walking condensation into a category without
isomorphisms but identities, with identity higher arrows, are its retractions. -/
theorem exists_functor_constantNerve_iff_retract (n : ℕ) {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) (x y : C) :
    (∃ φ : condensationShape.{u} (n + 1) ⟶ constantNerve n C,
        objMap φ (condensationShapeX (n + 1)) = constantNerveObj n x ∧
          objMap φ (condensationShapeY (n + 1)) = constantNerveObj n y) ↔
      ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y := by
  rw [← exists_map_constantNerve_iff_retract n x y]
  refine ⟨fun ⟨φ, hX, hY⟩ => ⟨condensationShapeUnit (n + 1) ≫ φ, hX, hY⟩, fun ⟨φ, hX, hY⟩ => ?_⟩
  obtain ⟨G, hG⟩ := FurtherTheory.Condensation.exists_extend_discrete
    (isFreeOn_condensationShapeUnit (n + 1))
    (V := (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C)
    (FurtherTheory.Condensation.isCompleteNFoldSegal_eval_nerve C n hC) φ
  exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX (n + 1))) hG).trans hX,
    (congrArg (fun t => objMap t (condensationPresentationY (n + 1))) hG).trans hY⟩

/-- The walking condensation is generated by its defining data and no further relation: into a
complete (n+1)-fold Segal space with discrete levels the functors sending `X` to `x` and `Y` to `y`
exist exactly when there are a triangle `y ⟶ x ⟶ y` and, among the arrows from `y` to `y`, a
diagram of the generators one level down from its long side to the identity of `y`. -/
theorem exists_functor_iff_generators {n : ℕ} {V : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hV : IsCompleteNFoldSegal (V ⋙ HigherCat.discrete))
    (x y : NUpleSimplicialSpace.Obj (V ⋙ HigherCat.discrete)) :
    (∃ φ : condensationShape.{u} (n + 1) ⟶ V ⋙ HigherCat.discrete,
        objMap φ (condensationShapeX (n + 1)) = x ∧ objMap φ (condensationShapeY (n + 1)) = y) ↔
      ∃ (τ : ((V ⋙ HigherCat.discrete).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
        (g : condensationPresentation.{u} n ⟶
          (NUpleSimplicialSpace.curry (V ⋙ HigherCat.discrete)) _⦋1⦌),
        (∀ v : Fin 3, ((V ⋙ HigherCat.discrete).map (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌)
            τ = ![y, x, y] v) ∧
        (∀ v : Fin 2, g ≫ (NUpleSimplicialSpace.curry (V ⋙ HigherCat.discrete)).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
          toTerminal _ ≫ NUpleSimplicialSpace.objPoint (V ⋙ HigherCat.discrete) y) ∧
        objMap g (condensationPresentationX n) =
          ((V ⋙ HigherCat.discrete).map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app
            (op ⦋0⦌) τ ∧
        objMap g (condensationPresentationY n) =
          ((V ⋙ HigherCat.discrete).map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) y := by
  let C : NUpleSimplicialSpace.{u} (n + 1) := V ⋙ HigherCat.discrete
  have nat : ∀ (ψ : condensationPresentation.{u} (n + 1) ⟶ C) {a b : Fin (n + 1) → SimplexCategory}
      (f : a ⟶ b) (z : ((condensationPresentation.{u} (n + 1)).obj (op b)) _⦋0⦌),
      (ψ.app (op a)).app (op ⦋0⦌) (((condensationPresentation.{u} (n + 1)).map f.op).app (op ⦋0⦌) z)
          = (C.map f.op).app (op ⦋0⦌) ((ψ.app (op b)).app (op ⦋0⦌) z) :=
    fun ψ {_ _} f z => congrArg (fun t => t.app (op ⦋0⦌) z) (ψ.naturality f.op)
  refine ⟨fun ⟨φ, hX, hY⟩ => ?_, fun ⟨τ, g, hv, hends, gX, gY⟩ => ?_⟩
  · let ψ : condensationPresentation.{u} (n + 1) ⟶ C := condensationShapeUnit (n + 1) ≫ φ
    have hX' : objMap ψ (condensationPresentationX (n + 1)) = x := hX
    have hY' : objMap ψ (condensationPresentationY (n + 1)) = y := hY
    have e : ∀ v, objMap (Condensation.shapeInner n ≫ ψ) (suspensionPt _ v) = y := fun v =>
      (congrArg (objMap ψ) (Condensation.objMap_shapeInner_suspensionPt n v)).trans hY'
    have w := ShapeCondensation.suspensionEdge_comp_ends (Condensation.shapeInner n ≫ ψ) (e 0) (e 1)
    refine ⟨(ψ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n),
      suspensionEdge _ ≫ (curryMap (Condensation.shapeInner n ≫ ψ)).app (op ⦋1⦌),
      fun v => ?_, fun v => ?_, ?_, ?_⟩
    · refine (nat ψ _ _).symm.trans ?_
      fin_cases v
      · exact (congrArg (objMap ψ) (Condensation.map_firstVertex_zero_shapeTriangle n)).trans hY'
      · exact (congrArg (objMap ψ) (Condensation.map_firstVertex_one_shapeTriangle n)).trans hX'
      · exact (congrArg (objMap ψ) (Condensation.map_firstVertex_two_shapeTriangle n)).trans hY'
    · fin_cases v
      · simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _) w
      · simpa using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) w
    · exact (congrArg ((ψ.app _).app (op ⦋0⦌))
        (Condensation.shapeInner_suspendedPoint_X n)).trans (nat ψ _ _)
    · exact (congrArg ((ψ.app _).app (op ⦋0⦌))
        (Condensation.shapeInner_suspendedPoint_Y n)).trans
        ((nat ψ _ _).trans (congrArg _ hY'))
  · obtain ⟨ψ, ⟨hτ, -⟩, -⟩ := existsUnique_map (C := C) τ
      (FurtherTheory.Condensation.suspensionDescOfArrows y y g fun v => (hends v).trans (by fin_cases v <;> rfl))
      ((hv 2).trans (hv 0).symm) ((FurtherTheory.Condensation.suspensionDescOfArrows_edge y y g _ _).trans gX)
      ((FurtherTheory.Condensation.suspensionDescOfArrows_edge y y g _ _).trans (gY.trans (congrArg _ (hv 0).symm)))
    obtain ⟨G, hG⟩ := FurtherTheory.Condensation.exists_extend_discrete
      (isFreeOn_condensationShapeUnit (n + 1)) (V := V) hV ψ
    have val : ∀ v, objMap ψ (((condensationPresentation.{u} (n + 1)).map
        (firstVertex n (a := ⦋2⦌) v).op).app (op ⦋0⦌) (Condensation.shapeTriangle n)) =
          ![y, x, y] v := fun v =>
      ((nat ψ _ _).trans (congrArg _ hτ)).trans (hv v)
    exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX (n + 1))) hG).trans
        ((congrArg (objMap ψ) (Condensation.map_firstVertex_one_shapeTriangle n).symm).trans
          (val 1)),
      (congrArg (fun t => objMap t (condensationPresentationY (n + 1))) hG).trans
        ((congrArg (objMap ψ) (Condensation.map_firstVertex_zero_shapeTriangle n).symm).trans
          (val 0))⟩

/-- With no direction the functors out of the walking condensation are the equalities of two
objects of a set. -/
theorem exists_functor_zero_iff {V : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hV : IsCompleteNFoldSegal (V ⋙ HigherCat.discrete))
    (x y : NUpleSimplicialSpace.Obj (V ⋙ HigherCat.discrete)) :
    (∃ φ : condensationShape.{u} 0 ⟶ V ⋙ HigherCat.discrete,
        objMap φ (condensationShapeX 0) = x ∧ objMap φ (condensationShapeY 0) = y) ↔ x = y := by
  refine ⟨fun ⟨φ, hX, hY⟩ => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := condenses_of_functor φ
    rw [hX, hY] at e
    have h := congrArg (discreteHomEquiv (𝟙 (HigherCat.discrete.obj (V.obj (op (zeroIndex 0))))))
      (SSet.π₀.sound e)
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h
    exact h
  · obtain ⟨G, hG⟩ := FurtherTheory.Condensation.exists_extend_discrete
      (isFreeOn_condensationShapeUnit 0) (V := V) hV (constMap x (condensationPresentation.{u} 0))
    have hc : ∀ p, objMap (constMap x (condensationPresentation.{u} 0)) p = x := fun p => by
      change ((V ⋙ HigherCat.discrete).obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (((V ⋙ HigherCat.discrete).map (toZero (zeroIndex 0)).op).app (op ⦋0⦌) x) = x
      rw [hom_zeroIndex_ext (toZero (zeroIndex 0)) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      rfl
    exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX 0)) hG).trans (hc _),
      ((congrArg (fun t => objMap t (condensationPresentationY 0)) hG).trans (hc _)).trans h⟩

/-- In every dimension at least one `X` and `Y` are not equivalent and `Y` does not condense
onto `X` in the walking condensation. -/
theorem not_condenses_condensationShapeY_X (n : ℕ) :
    SSet.π₀.mk (condensationShapeX.{u} (n + 1)) ≠ SSet.π₀.mk (condensationShapeY.{u} (n + 1)) ∧
      ¬ Condenses (condensationShape.{u} (n + 1)) (condensationShapeY (n + 1))
          (condensationShapeX (n + 1)) := by
  obtain ⟨φ, hX, hY⟩ := (exists_functor_constantNerve_iff_retract n (C := WalkingRetract.{u})
    (fun _ _ h _ => WalkingRetract.eq_eqToHom_of_isIso h) .big .small).2
    ⟨WalkingRetract.proj, WalkingRetract.incl, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (discreteHomEquiv (φ.app (op (zeroIndex (n + 1))))) h
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
    exact WalkingRetract.noConfusion
      (congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
        (hX.symm.trans (h'.trans hY)))
  · have h' := CondensationSanity.map φ h
    rw [hX, hY] at h'
    obtain ⟨p, i, w⟩ := HigherFusion.retract_of_condenses_constantNerve h'
    change WalkingRetract.Hom _ _ at p i
    cases p
    cases i
    exact WalkingRetract.idem_ne_id w

open FurtherTheory.Condensation in
/-- For `n = 2` a functor out of the walking condensation sends `X` to `x` and `Y` to `y` in the
2-category of marked strands, where no composite `y ⟶ x ⟶ y` is the identity. -/
theorem exists_functor_markedStrands :
    ∃ φ : condensationShape.{0} 2 ⟶ markedStrands,
      objMap φ (condensationShapeX 2) = markedObj false ∧
        objMap φ (condensationShapeY 2) = markedObj true := by
  let ξ : condensationPresentation.{0} 1 ⟶ discreteSpace.obj (nerve PartialBij.{0}) :=
    toWalkingRetract.{0} ≫ discreteSpace.map (nerveMap
      (WalkingRetract.desc (PartialBij.empty ⟨1⟩ ⟨0⟩) (PartialBij.empty ⟨0⟩ ⟨1⟩)
        (PartialBij.empty_comp_empty ⟨1⟩)))
  have hξX : objMap ξ (condensationPresentationX 1) = ComposableArrows.mk₀ (PartialBij.mk 1) :=
    (congrArg (objMap (discreteSpace.map (nerveMap
      (WalkingRetract.desc (PartialBij.empty ⟨1⟩ ⟨0⟩) (PartialBij.empty ⟨0⟩ ⟨1⟩)
        (PartialBij.empty_comp_empty ⟨1⟩)))))
        objMap_toWalkingRetract_X).trans (ComposableArrows.ext₀ rfl)
  have hξY : objMap ξ (condensationPresentationY 1) = ComposableArrows.mk₀ (PartialBij.mk 0) :=
    (congrArg (objMap (discreteSpace.map (nerveMap
      (WalkingRetract.desc (PartialBij.empty ⟨1⟩ ⟨0⟩) (PartialBij.empty ⟨0⟩ ⟨1⟩)
        (PartialBij.empty_comp_empty ⟨1⟩)))))
        objMap_toWalkingRetract_Y).trans (ComposableArrows.ext₀ rfl)
  have hv : ∀ v, (markedStrands.map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌) properTriangle =
      markedObj (decide (v ≠ 1)) := fun v =>
    markedCell_ext (k := 0) (l := 0) (funext fun _ => rfl) fun m => m.elim0
  obtain ⟨ψ, ⟨hτ, -⟩, -⟩ := existsUnique_map (C := markedStrands) properTriangle (loopMap ξ)
    ((hv 2).trans (hv 0).symm)
    (markedCell_ext (k := 1) (l := 0) (funext fun p => by fin_cases p <;> rfl) fun m => by
      obtain rfl : m = 0 := Fin.fin_one_eq_zero m
      refine hξX.trans ?_
      refine ComposableArrows.ext₀ ?_
      rfl)
    (markedCell_ext (k := 1) (l := 0) (funext fun p => by fin_cases p <;> rfl) fun m => by
      obtain rfl : m = 0 := Fin.fin_one_eq_zero m
      exact hξY.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨G, hG⟩ := exists_extend_discrete (isFreeOn_condensationShapeUnit 2)
    (V := markedStrandsSet) isCompleteNFoldSegal_markedStrands ψ
  have nat : ∀ v, objMap ψ (((condensationPresentation.{0} 2).map
      (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌) (Condensation.shapeTriangle 1)) =
        markedObj (decide (v ≠ 1)) := fun v =>
    ((congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle 1))
      (ψ.naturality (firstVertex 1 (a := ⦋2⦌) v).op)).trans
      (congrArg ((markedStrands.map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌)) hτ)).trans (hv v)
  exact ⟨G, (congrArg (fun t => objMap t (condensationPresentationX 2)) hG).trans
      ((congrArg (objMap ψ) (Condensation.map_firstVertex_one_shapeTriangle 1).symm).trans (nat 1)),
    (congrArg (fun t => objMap t (condensationPresentationY 2)) hG).trans
      ((congrArg (objMap ψ) (Condensation.map_firstVertex_zero_shapeTriangle 1).symm).trans
        (nat 0))⟩

open FurtherTheory.Condensation in
/-- In the walking 2-condensation the composite `f ∘ g` of every condensation of `X` onto `Y` is
not equivalent to the identity of `Y`: the identity is a proper retract of it. -/
theorem composite_ne_idHom
    (c : Condensation (condensationShape.{0} 2) (condensationShapeX 2) (condensationShapeY 2)) :
    SSet.π₀.mk c.composite ≠
      SSet.π₀.mk ((condensationShape.{0} 2).idHom (condensationShapeY 2)) := by
  obtain ⟨φ, hX, hY⟩ := exists_functor_markedStrands
  intro h
  let x := condensationShapeX.{0} 2
  let y := condensationShapeY.{0} 2
  let W := markedStrands
  let p : (condensationShape.{0} 2).homSpace y y ⟶ W.curry.obj (op ⦋1⦌) :=
    homSpaceMap φ y y ≫ hoPullbackFunctor.fst _ _
  have h' := congrArg (SSet.mapπ₀ (p.app (op (zeroIndex 1)))) h
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  have key : objMap p c.composite =
      objMap p ((condensationShape.{0} 2).idHom (condensationShapeY 2)) := by
    have h'' := congrArg (discreteHomEquiv (S := MarkedCell 1 0) (𝟙 _)) h'
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h''
    exact h''
  let t' := objMap (compSpaceMap φ y x y) c.1
  let T : MarkedCell 2 0 :=
    objMap (hoPullbackFunctor.fst _ _ :
      W.compSpace (objMap φ y) (objMap φ x) (objMap φ y) ⟶ W.curry.obj (op ⦋2⦌)) t'
  have hvert := witness_vertices W (objMap φ y) (objMap φ x) (objMap φ y)
    ((hasConstantPaths_discrete _).tensor
      ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _))) t'
  have hT₀ : T.1.1 0 = true := by
    have := congrArg (fun z => (show MarkedCell 0 0 from z).1.1 0) (hvert 0)
    exact this.trans (congrArg (fun z => (show MarkedCell 0 0 from z).1.1 0) hY)
  have hT₁ : T.1.1 1 = false := by
    have := congrArg (fun z => (show MarkedCell 0 0 from z).1.1 0) (hvert 1)
    exact this.trans (congrArg (fun z => (show MarkedCell 0 0 from z).1.1 0) hX)
  have e₁ : objMap (homSpaceMap φ y y) c.composite =
      objMap (W.compComposite (objMap φ y) (objMap φ x) (objMap φ y)) t' :=
    (congrArg (fun g => objMap g c.1) (compSpaceMap_comp_compComposite φ y x y)).symm
  have k₁ : ((show MarkedCell 1 0 from objMap p c.composite).1.2.1 0 1) = T.1.2.1 0 2 :=
    congrArg (fun z => (show MarkedCell 1 0 from z).1.2.1 0 1)
      ((congrArg (objMap (hoPullbackFunctor.fst _ _ :
        W.homSpace (objMap φ y) (objMap φ y) ⟶ W.curry.obj (op ⦋1⦌))) e₁).trans
        (fst_composite W _ _ _ t'))
  have k₂ : ((show MarkedCell 1 0 from
      objMap p ((condensationShape.{0} 2).idHom y)).1.2.1 0 1) = 1 := by
    refine (congrArg (fun z => (show MarkedCell 1 0 from z).1.2.1 0 1)
      ((congrArg (objMap (hoPullbackFunctor.fst _ _ :
        W.homSpace (objMap φ y) (objMap φ y) ⟶ W.curry.obj (op ⦋1⦌)))
        (objMap_homSpaceMap_idHom φ y)).trans (fst_identity W _))).trans ?_
    let Y₀ : MarkedCell 0 0 := SSet.yonedaEquiv ((W.objPoint (objMap φ y)).app (op (zeroIndex 1)))
    exact congrArg (reindexChain (b := ⦋0⦌) (𝟙 _)) (Y₀.1.2.2.1 0 0 le_rfl)
  have hle := one_le_size_composite T hT₀ hT₁
  rw [← k₁, congrArg (fun z => (show MarkedCell 1 0 from z).1.2.1 0 1) key, k₂] at hle
  exact Nat.not_succ_le_zero 0 hle

end HigherFusion.CondensationShapeSanity
