import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Sanity
import Canon.DerivedGeometry.Descent
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.CodiscreteMaps

/-!
# Tests for descent of left fibrations

Restriction is contravariantly functorial and is precomposition in every degree; restriction into
the target along a map determines the map. Two universal maps out of the same object over a
quasicategory have targets that are equivalent over the base, compatibly with the maps.

Over the arrow `0 → 1`, every left fibration has descent along the inclusion of the source: a point
over `0` has a unique extension along the arrow. It has descent along the inclusion of the target
only in special cases: the functor with values `∅, pt` has a point over `1` and no point over the
arrow. Accordingly the arrow, with its identity, is the universal left fibration on a point over
`0` and is not the universal one on a point over `1`.

Restriction is of whole mapping spaces over the base, against the direction of the map. The point
over the target does not extend over the arrow although it extends once the base is forgotten or
the map is followed instead. Restriction of paths in the codiscrete space on two points to their
start is an equivalence although it identifies different maps.

Extending every point is not enough for descent: over a point, restriction of the space of two
points to the empty diagram is surjective and is no equivalence.  Nor is a bijection of components:
restriction of the classifying space of a nontrivial group to the empty diagram is one.
-/

namespace SSet.DescentSanity

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

variable {B : SSet.{u}}

section Restriction

variable {T T' T'' : Over B} (W : Over B)

/-- Restriction along the identity is the identity. -/
theorem overSHomPrecomp_id : overSHomPrecomp (𝟙 T) W = 𝟙 _ := by
  ext n σ
  apply Subtype.ext
  apply Functor.HomObj.ext
  funext m f
  exact Category.id_comp _

/-- Restriction is contravariantly functorial. -/
theorem overSHomPrecomp_comp (g : T ⟶ T') (h : T' ⟶ T'') :
    overSHomPrecomp (g ≫ h) W = overSHomPrecomp h W ≫ overSHomPrecomp g W := by
  ext n σ
  apply Subtype.ext
  apply Functor.HomObj.ext
  funext m f
  exact Category.assoc _ _ _

/-- Restriction is precomposition on every simplex. -/
theorem overSHomPrecomp_app (g : T ⟶ T') {n m : SimplexCategoryᵒᵖ}
    (σ : (overSHom T' W).obj n) (f : n ⟶ m) (x : T.left.obj m) :
    ((overSHomPrecomp g W).app n σ).1.app m f x = σ.1.app m f (g.left.app m x) :=
  rfl

end Restriction

/-- Restriction into the target along a map determines the map: it carries the identity to it. -/
theorem overSHomPrecomp_injective {T T' : Over B} :
    Function.Injective fun g : T ⟶ T' => overSHomPrecomp g T' := by
  intro g g' h
  ext m x
  exact congrArg (fun φ : overSHom T' T' ⟶ overSHom T T' =>
    (φ.app (op ⦋0⦌) ((overSHomId T').app (op ⦋0⦌) PUnit.unit)).1.app m
      (SimplexCategory.const m.unop ⦋0⦌ 0).op x) h

/-- Restriction along an isomorphism is an equivalence. -/
theorem isLocalAlong_id {T W : Over B} (hW : leftFibrations W.hom) : IsLocalAlong (𝟙 T) W := by
  have : KanComplex (overSHom T W) := kanComplex_overSHom T W hW
  have : IsIso (overSHomPrecomp (𝟙 T) W) := by
    refine ⟨overSHomPrecomp (𝟙 T) W, ?_, ?_⟩ <;>
    · ext n : 1
      refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
      exact Functor.HomObj.ext (funext fun m => funext fun f => rfl)
  exact InfinityCat.isEquivalence_of_isIso _

/-- The inclusion of the source in the arrow, over the arrow. -/
noncomputable def source :
    Over.mk ((horn.{u} 1 0).ι) ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk (horn.{u} 1 0).ι

/-- The inclusion of the target in the arrow, over the arrow. -/
noncomputable def target :
    Over.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
      Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk (stdSimplex.δ (0 : Fin 2))

/-- Every left fibration over the arrow is local along the inclusion of the source. -/
theorem isLocalAlong_source {W : Over (Δ[1] : SSet.{u})} (hW : leftFibrations W.hom) :
    IsLocalAlong source W :=
  isLocalAlong_of_leftAnodyne source
    (fun _ _ _ hp => hp _ (leftHornInclusions.intro (n := 0) 0 (by decide))) hW

/-- The left fibration with one point over the target and none over the source is not local along
the inclusion of the target. -/
theorem not_isLocalAlong_target :
    leftFibrations (Over.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).hom ∧
      ¬ IsLocalAlong target
        (Over.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  refine ⟨leftFibrations_stdSimplex_δ_zero, fun h => ?_⟩
  obtain ⟨-, -, G, -⟩ := h
  let σ := G.app (op ⦋0⦌) ((overSHomId _).app (op ⦋0⦌) PUnit.unit)
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌, (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) a ≠ v := by
    intro a h
    obtain rfl : a = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have := congrArg (fun t => stdSimplex.obj₀Equiv t) h
    exact absurd (this : (1 : Fin 2) = 0) (by decide)
  exact key _ (ConcreteCategory.congr_hom (σ.2 (op ⦋0⦌) (𝟙 _)) v)

/-- The arrow is the universal left fibration on a point over its source. -/
theorem isUniversalMapTo_source : IsUniversalMapTo ⊤ source.{u} :=
  ⟨leftFibrations_id _, trivial, fun _ hW _ => isLocalAlong_source hW⟩

/-- The arrow is not the universal left fibration on a point over its target. -/
theorem not_isUniversalMapTo_target : ¬ IsUniversalMapTo ⊤ target.{u} :=
  fun h => not_isLocalAlong_target.2 (h.2.2 _ not_isLocalAlong_target.1 trivial)

/-- A left fibration with the property is universal on itself. -/
theorem isUniversalMapTo_id {P : ObjectProperty (Over B)} {W : Over B}
    (hW : leftFibrations W.hom) (hP : P W) : IsUniversalMapTo P (𝟙 W) :=
  ⟨hW, hP, fun _ hV _ => isLocalAlong_id hV⟩

/-- The target of a universal map is a left fibration and has the property. -/
theorem property_of_isUniversalMapTo {P : ObjectProperty (Over B)} {T W : Over B} (η : T ⟶ W)
    (h : IsUniversalMapTo P η) : leftFibrations W.hom ∧ P W :=
  ⟨h.1, h.2.1⟩

/-- Every point of a left fibration with the property over the given diagram extends along a
universal map. -/
theorem nonempty_of_isUniversalMapTo {P : ObjectProperty (Over B)} {T W V : Over B} {η : T ⟶ W}
    (h : IsUniversalMapTo P η) (hV : leftFibrations V.hom) (hP : P V)
    (x : (overSHom T V) _⦋0⦌) : Nonempty ((overSHom W V) _⦋0⦌) := by
  obtain ⟨-, -, G, -⟩ := h.2.2 V hV hP
  exact ⟨G.app (op ⦋0⦌) x⟩

open InfinityCat InfinityCat.CatTransfer in
/-- Universal maps out of the same object have targets that are equivalent over the base, by an
equivalence that carries one map to the other. -/
theorem exists_isEquivalenceOver_of_isUniversalMapTo [Quasicategory B]
    {P : ObjectProperty (Over B)} {T U V : Over B} {η : T ⟶ U} {η' : T ⟶ V}
    (h : IsUniversalMapTo P η) (h' : IsUniversalMapTo P η') :
    ∃ F : U ⟶ V, AreNaturallyEquivalentOver V.hom (η ≫ F).left η'.left ∧
      IsEquivalenceOver U.hom V.hom F.left := by
  have := h.1.innerFibration
  have := h'.1.innerFibration
  have hU := leftFibrations.isCoCartesianFibration h.1
  have hV := leftFibrations.isCoCartesianFibration h'.1
  obtain ⟨F, hF⟩ := (h.2.2 V h'.1 h'.2.1).exists_comp_areNaturallyEquivalentOver h'.1 η'
  obtain ⟨G, hG⟩ := (h'.2.2 U h.1 h.2.1).exists_comp_areNaturallyEquivalentOver h.1 η
  have eU : AreNaturallyEquivalentOver U.hom (η ≫ F ≫ G).left η.left := by
    refine areNaturallyEquivalentOver_trans hU ?_ hG
    simpa using areNaturallyEquivalentOver_comp_right (r := U.hom) G.left (Over.w G) hF
  have eV : AreNaturallyEquivalentOver V.hom (η' ≫ G ≫ F).left η'.left := by
    refine areNaturallyEquivalentOver_trans hV ?_ hF
    simpa using areNaturallyEquivalentOver_comp_right (r := V.hom) F.left (Over.w F) hG
  refine ⟨F, hF, Over.w F, G.left, Over.w G, ?_, ?_⟩
  · refine h.areNaturallyEquivalentOver h.1 h.2.1 (f := 𝟙 U) (f' := F ≫ G) ?_
    simpa using areNaturallyEquivalentOver_symm hU eU
  · refine h'.areNaturallyEquivalentOver h'.1 h'.2.1 (f := G ≫ F) (f' := 𝟙 V) ?_
    simpa using eV

/-- The vertex of the source of an arrow is no left fibration, so it is not universal on itself. -/
theorem not_isUniversalMapTo_id_source :
    ¬ IsUniversalMapTo ⊤ (𝟙 (Over.mk (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) :=
  fun h => not_leftFibrations_stdSimplex_δ_one h.1

/-- Nothing is universal for a property that nothing has. -/
theorem not_isUniversalMapTo_bot {T W : Over B} (η : T ⟶ W) : ¬ IsUniversalMapTo ⊥ η :=
  fun h => h.2.1

/-- The empty simplicial set over the point. -/
noncomputable def noPoint : Over (Δ[0] : SSet.{u}) :=
  Over.mk (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι

/-- The inclusion of the empty simplicial set in the point. -/
noncomputable def fromNoPoint : noPoint.{u} ⟶ Over.mk (𝟙 (Δ[0] : SSet.{u})) :=
  Over.homMk (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι

/-- Two points, as a space over the point. -/
noncomputable def twoPoints : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from
    ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u}))

/-- The space of two points is a left fibration over the point. -/
theorem leftFibrations_twoPoints : leftFibrations twoPoints.{u}.hom := by
  have : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u}) :=
    SSet.kanComplex_const _
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling
    (S := ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u})) a
  exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- The point has one simplex in each degree. -/
theorem subsingleton_point (n : SimplexCategoryᵒᵖ) (a b : (Δ[0] : SSet.{u}).obj n) : a = b := by
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  exact funext fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The map from the point with a given value among two points. -/
noncomputable def constantPoint (b : Bool) :
    (overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints) _⦋0⦌ :=
  ⟨{ app := fun _ _ => ↾fun _ => ULift.up b, naturality := fun _ _ => rfl },
    fun m _ => by ext; exact subsingleton_point _ _ _⟩

/-- The value at the point. -/
noncomputable def evaluation :
    overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints ⟶ twoPoints.{u}.left where
  app n := ↾fun σ => σ.1.app n (𝟙 n) (stdSimplex.objEquiv.symm
    (SimplexCategory.const n.unop ⦋0⦌ 0))
  naturality n m f := by
    ext σ
    have h := ConcreteCategory.congr_hom (σ.1.naturality f (𝟙 n))
      (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
    refine Eq.trans ?_ h
    show σ.1.app m (f ≫ 𝟙 m) _ = σ.1.app m (𝟙 n ≫ f) _
    rw [Category.comp_id, Category.id_comp]
    exact congrArg _ (subsingleton_point _ _ _)

/-- There is one map out of the empty space. -/
theorem subsingleton_overSHom_noPoint (W : Over (Δ[0] : SSet.{u})) :
    Subsingleton ((overSHom noPoint W) _⦋0⦌) := by
  refine ⟨fun σ τ => Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_))⟩
  ext x
  exact absurd (fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ j⟩) x.2

/-- Restriction to the empty space is surjective and no equivalence for two points. -/
theorem surjective_and_not_isLocalAlong :
    leftFibrations twoPoints.{u}.hom ∧
      Function.Surjective ((overSHomPrecomp fromNoPoint twoPoints.{u}).app (op ⦋0⦌)) ∧
      ¬ IsLocalAlong fromNoPoint twoPoints.{u} := by
  have := subsingleton_overSHom_noPoint twoPoints.{u}
  refine ⟨leftFibrations_twoPoints, fun _ => ⟨constantPoint true, Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨-, -, G, ⟨h, h0, h1, -⟩, -⟩
  have hev : ∀ x : (overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints) _⦋0⦌,
      evaluation.app (op ⦋0⦌) x =
        evaluation.app (op ⦋0⦌) (G.app (op ⦋0⦌) ((overSHomPrecomp fromNoPoint _).app _ x)) := by
    intro x
    let g := h ≫ evaluation.{u}
    let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
    let q : (overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints ⊗ Δ[1]) _⦋1⦌ :=
      ((overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints).map (SimplexCategory.σ 0).op x, e)
    have hq : ∀ j : Fin 2, g.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm j) = g.app (op ⦋1⦌) q := by
      intro j
      refine Eq.trans (congrArg _ ?_)
        (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op q)
      refine Prod.ext ?_ ?_
      · have hc : (SimplexCategory.σ 0).op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
            𝟙 (op ⦋0⦌) := by
          rw [← op_comp, ← op_id]
          exact congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
        let F := overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) twoPoints
        exact ((ConcreteCategory.congr_hom (F.map_id (op ⦋0⦌)) x).symm.trans
          (ConcreteCategory.congr_hom (congrArg F.map hc).symm x)).trans
            (ConcreteCategory.congr_hom (F.map_comp _ _) x)
      · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl)
    have e0 := ConcreteCategory.congr_hom (congrArg (fun t => (t ≫ evaluation.{u}).app (op ⦋0⦌)) h0) x
    have e1 := ConcreteCategory.congr_hom (congrArg (fun t => (t ≫ evaluation.{u}).app (op ⦋0⦌)) h1) x
    have p0 : ι₀.app (op ⦋0⦌) x = (x, stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ => rfl))))
    have p1 : ι₁.app (op ⦋0⦌) x = (x, stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ => rfl))))
    exact (e0.symm.trans ((congrArg _ p0).trans ((hq 0).trans (hq 1).symm))).trans
      ((congrArg _ p1.symm).trans e1)
  have := (hev (constantPoint true)).trans
    ((congrArg _ (congrArg _ (Subsingleton.elim _ _))).trans (hev (constantPoint false)).symm)
  exact Bool.noConfusion (congrArg ULift.down this : true = false)

/-- The point over the target does not extend over the arrow: restriction along the inclusion of
the target is not surjective on points. -/
theorem not_surjective_overSHomPrecomp_target :
    ¬ Function.Surjective ((overSHomPrecomp target
      (Over.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).app (op ⦋0⦌)) := fun h => by
  obtain ⟨σ, -⟩ := h ((overSHomId _).app (op ⦋0⦌) PUnit.unit)
  have e := ConcreteCategory.congr_hom (σ.2 (op ⦋0⦌) (𝟙 _))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
  obtain ⟨a, ha⟩ : ∃ a, (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) a =
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) := ⟨_, e⟩
  obtain rfl : a = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd (congrArg (fun t => stdSimplex.obj₀Equiv t) ha : (1 : Fin 2) = 0) (by decide)

/-- The start of a path, over the point. -/
noncomputable def start :
    Over.mk ((horn.{u} 1 0).ι ≫ stdSimplex.isTerminalObj₀.from _) ⟶
      Over.mk (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  Over.homMk (horn.{u} 1 0).ι

/-- The codiscrete space on two points, over the point. -/
noncomputable def codiscBool : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from (codisc (ULift.{u} Bool)))

/-- A map over the base, as a point of the mapping space. -/
noncomputable def vertexOfMap {T W : Over B} (φ : T ⟶ W) : (overSHom T W) _⦋0⦌ :=
  ⟨{ app := fun m _ => φ.left.app m, naturality := fun {_ _} g _ => φ.left.naturality g },
    fun m _ => congr_app (Over.w φ) m⟩

/-- Restriction of paths in two isomorphic points to their start is an equivalence of mapping
spaces although different paths have the same start: it is no bijection of sets of maps. -/
theorem isLocalAlong_start_and_exists_ne :
    IsLocalAlong start codiscBool.{u} ∧
      ∃ φ ψ : Over.mk (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ⟶ codiscBool,
        φ ≠ ψ ∧ start ≫ φ = start ≫ ψ := by
  have := codisc.kanComplex (ULift.{u} Bool)
  have hW : leftFibrations codiscBool.{u}.hom := by
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (S := codisc (ULift.{u} Bool)) a
    exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  refine ⟨isLocalAlong_of_leftAnodyne start
    (fun _ _ _ hp => hp _ (leftHornInclusions.intro (n := 0) 0 (by decide))) hW, ?_⟩
  let label : Bool → (Δ[1] : SSet.{u}) _⦋0⦌ → ULift.{u} Bool := fun b a =>
    ULift.up (if stdSimplex.obj₀Equiv a = 0 then false else b)
  let path : Bool → (Over.mk (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ⟶ codiscBool) :=
    fun b => Over.homMk (codisc.ofVertices _ (label b)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e : start ≫ path false = start ≫ path true := by
    refine Over.OverMorphism.ext (codisc.hom_ext fun a => ?_)
    refine Eq.trans (codisc.ofVertices_app_zero _ (label false) a.1)
      (Eq.trans ?_ (codisc.ofVertices_app_zero _ (label true) a.1).symm)
    obtain ⟨j, hj⟩ : ∃ j, stdSimplex.obj₀Equiv a.1 = j := ⟨_, rfl⟩
    fin_cases j
    · exact congrArg ULift.up ((if_pos hj).trans (if_pos hj).symm)
    · exfalso
      refine a.2 (Set.eq_univ_of_forall fun k => ?_)
      fin_cases k
      exacts [Or.inr rfl, Or.inl ⟨0, hj⟩]
  refine ⟨path false, path true, fun h => ?_, e⟩
  have := congrArg (fun φ : _ ⟶ codiscBool => φ.left.app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0) h
  have key := (codisc.ofVertices_app_zero _ (label false) _).symm.trans
    (this.trans (codisc.ofVertices_app_zero _ (label true) _))
  have h1 : stdSimplex.obj₀Equiv
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) ≠ 0 := by
    rw [Equiv.apply_symm_apply]
    decide
  exact Bool.noConfusion
    ((if_neg (t := false) h1).symm.trans
      ((congrArg ULift.down key).trans (if_neg (t := false) h1)) : false = true)

/-- The inclusion of one of two points. -/
noncomputable def pointOf (b : Bool) : Over.mk (𝟙 (Δ[0] : SSet.{u})) ⟶ twoPoints :=
  Over.homMk { app := fun _ => ↾fun _ => ULift.up b, naturality := fun _ _ _ => rfl }
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The exchange of the two points. -/
noncomputable def exchange : twoPoints.{u} ⟶ twoPoints :=
  Over.homMk { app := fun _ => ↾fun x => ULift.up (!x.down), naturality := fun _ _ _ => rfl }
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The exchange restricted to one of the points has the other as its value. -/
theorem overSHomPrecomp_exchange (b : Bool) :
    evaluation.app (op ⦋0⦌) ((overSHomPrecomp (pointOf b) twoPoints).app (op ⦋0⦌)
      (vertexOfMap exchange.{u})) = ULift.up (!b) :=
  rfl

/-- The point is not the universal space on nothing: it sees only one of two points. -/
theorem not_isUniversalMapTo_fromNoPoint : ¬ IsUniversalMapTo ⊤ fromNoPoint.{u} := fun h =>
  surjective_and_not_isLocalAlong.2.2 (h.2.2 _ leftFibrations_twoPoints trivial)

/-- Into a space with one point over every simplex of the base, restriction is an isomorphism of
mapping spaces: there is one map over the base in every degree. -/
theorem isIso_overSHomPrecomp_of_isIso {T T' : Over B} (g : T ⟶ T') (W : Over B) [IsIso W.hom] :
    IsIso (overSHomPrecomp g W) := by
  have uniq : ∀ (S : Over B) n, Subsingleton ((overSHom S W).obj n) := fun S n =>
    ⟨fun σ τ => Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
      (cancel_mono (W.hom.app m)).1 ((σ.2 m f).trans (τ.2 m f).symm)))⟩
  let point : ∀ n, (overSHom T' W).obj n := fun n =>
    ⟨{ app := fun m _ => (T'.hom ≫ inv W.hom).app m
       naturality := fun h _ => (T'.hom ≫ inv W.hom).naturality h },
      fun m _ => by
        rw [← NatTrans.comp_app, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  let back : overSHom T W ⟶ overSHom T' W :=
    { app := fun n => ↾fun _ => point n
      naturality := fun n m f => by ext σ; exact (uniq T' m).elim _ _ }
  refine ⟨back, ?_, ?_⟩
  · ext n σ
    exact (uniq T' n).elim _ _
  · ext n σ
    exact (uniq T n).elim _ _

/-- The point is universal on nothing among spaces that are a single point, although it is not
universal among all spaces: only spaces with the property are tested. -/
theorem isUniversalMapTo_fromNoPoint_isIso :
    IsUniversalMapTo (fun W => IsIso W.hom) fromNoPoint.{u} ∧
      ¬ IsUniversalMapTo ⊤ fromNoPoint.{u} := by
  refine ⟨⟨leftFibrations_id _, (inferInstance : IsIso (𝟙 (Δ[0] : SSet.{u}))), fun W hW hP => ?_⟩,
    not_isUniversalMapTo_fromNoPoint⟩
  have : IsIso W.hom := hP
  have : KanComplex (overSHom noPoint W) := kanComplex_overSHom noPoint W hW
  have : KanComplex (overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) W) := kanComplex_overSHom _ W hW
  have := isIso_overSHomPrecomp_of_isIso fromNoPoint.{u} W
  exact InfinityCat.isEquivalence_of_isIso _

/-- The classifying space of a group, over the point. -/
noncomputable def classifying (G : Type u) [Group G] : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))

/-- The simplices of a space, as families of maps from the point. -/
noncomputable def constants (W : Over (Δ[0] : SSet.{u})) :
    W.left ⟶ overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) W where
  app n := ↾fun x =>
    ⟨{ app := fun m f => ↾fun _ => W.left.map f x
       naturality := fun g f => by ext; exact Functor.map_comp_apply W.left f g x },
      fun m _ => by ext; exact subsingleton_point _ _ _⟩
  naturality n m f := by
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun l => funext fun g => ?_))
    ext
    exact (Functor.map_comp_apply W.left f g x).symm

/-- The values at the point of families of maps from it. -/
noncomputable def values (W : Over (Δ[0] : SSet.{u})) :
    overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) W ⟶ W.left where
  app n := ↾fun σ => σ.1.app n (𝟙 n) (stdSimplex.objEquiv.symm
    (SimplexCategory.const n.unop ⦋0⦌ 0))
  naturality n m f := by
    ext σ
    have h := ConcreteCategory.congr_hom (σ.1.naturality f (𝟙 n))
      (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
    refine Eq.trans ?_ h
    show σ.1.app m (f ≫ 𝟙 m) _ = σ.1.app m (𝟙 n ≫ f) _
    rw [Category.comp_id, Category.id_comp]
    exact congrArg _ (subsingleton_point _ _ _)

/-- There is one family of maps out of the empty space in every degree. -/
theorem subsingleton_overSHom_noPoint_obj (W : Over (Δ[0] : SSet.{u})) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((overSHom noPoint W).obj n) := by
  refine ⟨fun σ τ => Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_))⟩
  ext x
  exact absurd (fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ j⟩) x.2

/-- A family of maps from the point is constant with its value. -/
theorem constants_app_values_app (W : Over (Δ[0] : SSet.{u})) (n : SimplexCategoryᵒᵖ)
    (σ : (overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) W).obj n) :
    (constants W).app n ((values W).app n σ) = σ := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_))
  ext x
  refine (ConcreteCategory.congr_hom (σ.1.naturality f (𝟙 n)) _).symm.trans ?_
  show σ.1.app m (𝟙 n ≫ f) _ = σ.1.app m f x
  rw [Category.id_comp]
  exact congrArg _ (subsingleton_point _ _ _)

/-- **Mapping spaces count beyond their components**: restriction to nothing of the classifying
space of a nontrivial group is a bijection of components, from one to one, and no equivalence. -/
theorem bijective_mapπ₀_and_not_isLocalAlong (G : Type u) [Group G] [Nontrivial G] :
    Function.Bijective (mapπ₀ (overSHomPrecomp fromNoPoint (classifying G))) ∧
      ¬ IsLocalAlong fromNoPoint (classifying G) := by
  constructor
  · have hv : Subsingleton ((nerve (SingleObj G) : SSet.{u}) _⦋0⦌) :=
      ⟨fun x y => ComposableArrows.ext₀ rfl⟩
    have h₁ : Subsingleton ((overSHom (Over.mk (𝟙 (Δ[0] : SSet.{u}))) (classifying G)) _⦋0⦌) :=
      ⟨fun σ τ => (constants_app_values_app _ _ σ).symm.trans ((congrArg _ (hv.elim _ _)).trans
        (constants_app_values_app _ _ τ))⟩
    have h₂ := subsingleton_overSHom_noPoint_obj (classifying G) (op ⦋0⦌)
    refine ⟨fun a b _ => ?_, fun b => ?_⟩
    · obtain ⟨a, rfl⟩ := a.mk_surjective
      obtain ⟨b, rfl⟩ := b.mk_surjective
      exact congrArg _ (h₁.elim a b)
    · obtain ⟨b, rfl⟩ := b.mk_surjective
      exact ⟨π₀.mk ((constants (classifying G)).app _
        (ComposableArrows.mk₀ (SingleObj.star G))), congrArg π₀.mk (h₂.elim _ _)⟩
  rintro ⟨-, -, K, ⟨h, h0, h1, -⟩, -⟩
  obtain ⟨F, F', α, hα⟩ := InfinityCat.exists_eq_nerveHomotopy (J := SingleObj G)
    (D := SingleObj G) (constants (classifying G) ▷ Δ[1] ≫ h ≫ values (classifying G))
  have e0 : nerveMap F = 𝟙 _ :=
    (InfinityCat.ι₀_nerveHomotopy α).symm.trans ((congrArg (ι₀ ≫ ·) hα.symm).trans
      ((ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (congrArg (· ≫ values _) h0)).trans
        (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
          Functor.map_id_apply (nerve (SingleObj G)) n x)))))
  have e1 : nerveMap F' = constants (classifying G) ≫ (overSHomPrecomp fromNoPoint _ ≫ K) ≫
      values (classifying G) :=
    (InfinityCat.ι₁_nerveHomotopy α).symm.trans ((congrArg (ι₁ ≫ ·) hα.symm).trans
      ((ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) (congrArg (· ≫ values _) h1))))
  let label : (nerve (SingleObj G) : SSet.{u}) _⦋1⦌ → G := fun e => ComposableArrows.hom e
  let edge : G → (nerve (SingleObj G) : SSet.{u}) _⦋1⦌ := fun g =>
    ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g)
  have f0 : ∀ g : G, F.map (show SingleObj.star G ⟶ SingleObj.star G from g) = g := fun g =>
    congrArg (fun φ : nerve (SingleObj G) ⟶ nerve (SingleObj G) => label (φ.app _ (edge g))) e0
  have f1 : ∀ g : G, F'.map (show SingleObj.star G ⟶ SingleObj.star G from g) = 𝟙 _ := fun g => by
    refine Eq.trans ?_ (F'.map_id (SingleObj.star G))
    have key : ∀ g : G, (nerveMap F').app _ (edge g) = (nerveMap F').app _ (edge 1) := fun g => by
      rw [e1]
      exact congrArg (fun t => (values _).app _ (K.app _ t))
        ((subsingleton_overSHom_noPoint_obj _ _).elim _ _)
    exact congrArg label (key g)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have e : (α.app (SingleObj.star G) : G) *
      F.map (show SingleObj.star G ⟶ SingleObj.star G from g) = α.app (SingleObj.star G) :=
    (α.naturality (show SingleObj.star G ⟶ SingleObj.star G from g)).trans
      ((congrArg (α.app _ ≫ ·) (f1 g)).trans (Category.comp_id _))
  exact hg ((f0 g).symm.trans (mul_eq_left.1 e))

end SSet.DescentSanity
