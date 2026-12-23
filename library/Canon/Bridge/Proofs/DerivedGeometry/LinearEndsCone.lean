import Canon.Bridge.Proofs.DerivedGeometry.PolynomialCone
import Canon.Bridge.Proofs.InfinityCat.NerveCone.CylinderBridge
import Canon.Bridge.Proofs.InfinityCat.NerveCone.InducedCocone
import Canon.Bridge.Proofs.InfinityCat.NerveCone.StrictTransport
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.CorollaInstances
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.AlgebraZeroTuples
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.OperationEdges
import Canon.Lemmas.DerivedGeometry.SymmetricPowers.SquareZero
import Canon.Lemmas.InfinityCat.SectionKan.LowPairs
import Canon.Lemmas.InfinityCat.SectionKan.LowPart
import Canon.Lemmas.InfinityCat.SectionKan.PointedDiagram

/-!
# The square-zero extension is free on a module and the unit

The inclusion of `kι` in `k ⊕ kι` and the tuples of this square-zero extension give a diagram on
the pointed stage of semi-inert maps.  It is free on the cospan: `k ⊕ kι` is the coproduct of `kι`
and of the unit `k`.

## Main definitions and results

* `DerivedGeometry.SymmetricPowers.squareZeroPointedStage`
* `DerivedGeometry.SymmetricPowers.isFreeOnCospan_squareZeroPointedStage`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan InfinityCat.NerveCone DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.SymmetricPowers

variable (k : Type u) [Field k] (ι : Type u)

/-- The module on the letters. -/
abbrev lettersModule : ModuleCat.{u} k := ModuleCat.of k (ι → k)

/-- The letters in the square-zero extension. -/
def lettersInr : lettersModule k ι ⟶ (algebraToModule k).obj (squareZero k ι) :=
  ModuleCat.ofHom (TrivSqZeroExt.inrHom k (ι → k))

/-- The inclusion of the letters, between tuples in degree zero. -/
def lettersTupleHom :
    (moduleZeroTuples k).obj (lettersModule k ι) ⟶
      (algebraZeroTuples (squareZero k ι)).obj (FinPtd.of.{u + 1} 1) :=
  (moduleZeroTuples k).map (lettersInr k ι)

/-- The diagram on the pointed stage of the inclusion of the letters. -/
def squareZeroPointedStage :
    Pointed FinPtd.semiInert.{u + 1} (FinPtd.of.{u + 1} 1) ⥤ (IsZeroTuple k).FullSubcategory :=
  pointedDiagram FinPtd.semiInert.{u + 1} (algebraZeroTuples (squareZero k ι)) (lettersTupleHom k ι)

/-- The diagram lies over the stage. -/
theorem squareZeroPointedStage_toFinPtd :
    squareZeroPointedStage k ι ⋙ (IsZeroTuple k).ι ⋙
        SemifreeOperators.toFinPtd (groundAlgebra k) =
      Stage.proj _ _ ⋙ subIncl FinPtd.semiInert.{u + 1} :=
  pointedDiagram_comp FinPtd.semiInert _ _ _ (algebraZeroTuples_toFinPtd _) rfl rfl

/-- The letters and the unit. -/
def endsModules : LowEnd.{u + 1} ⥤ ModuleCat.{u} k where
  obj
    | .atZero => lettersModule k ι
    | .unit => ModuleCat.of k k
  map f := eqToHom (by rw [f.down])
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

/-- Their inclusions in the square-zero extension. -/
def endsCocone : endsModules k ι ⟶
    (Functor.const LowEnd.{u + 1}).obj ((algebraToModule k).obj (squareZero k ι)) where
  app
    | .atZero => lettersInr k ι
    | .unit => ModuleCat.ofHom (Algebra.linearMap k (TrivSqZeroExt k (ι → k)))
  naturality a b f := by
    obtain rfl : a = b := f.down
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {k ι} in
/-- The map out of the square-zero extension with given values on the letters and the unit. -/
def endsSumDesc {P : ModuleCat.{u} k} (a : lettersModule k ι ⟶ P) (b : ModuleCat.of k k ⟶ P) :
    (algebraToModule k).obj (squareZero k ι) ⟶ P :=
  ModuleCat.ofHom (X := TrivSqZeroExt k (ι → k))
    (b.hom ∘ₗ (TrivSqZeroExt.fstHom k k (ι → k)).toLinearMap +
      a.hom ∘ₗ TrivSqZeroExt.sndHom k (ι → k))

/-- **The square-zero extension is the direct sum of the letters and the unit.** -/
def isColimitEndsCocone : IsColimit (Cocone.mk _ (endsCocone k ι)) where
  desc s := endsSumDesc (s.ι.app .atZero) (s.ι.app .unit)
  fac s j := by
    cases j with
    | atZero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun (v : ι → k) => ?_)
      refine (congrArg₂ (· + ·) (map_zero
        (show ModuleCat.of k k ⟶ s.pt from s.ι.app .unit).hom) rfl).trans ?_
      exact zero_add _
    | unit =>
      refine ModuleCat.hom_ext (LinearMap.ext fun (c : k) => ?_)
      refine (congrArg₂ (· + ·) rfl (map_zero
        (show lettersModule k ι ⟶ s.pt from s.ι.app .atZero).hom)).trans ?_
      exact add_zero _
  uniq s g hg := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : TrivSqZeroExt k (ι → k)) => ?_)
    refine (congrArg g.hom (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm).trans
      ((map_add g.hom _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · exact congrArg (fun φ : ModuleCat.of k k ⟶ s.pt => φ.hom (TrivSqZeroExt.fst x))
        (hg .unit)
    · exact congrArg (fun φ : lettersModule k ι ⟶ s.pt => φ.hom (TrivSqZeroExt.snd x))
        (hg .atZero)

/-- The cone of the inclusions, as tuples in degree zero. -/
abbrev endsCone : Join LowEnd.{u + 1} (Fin 1) ⥤ (IsZeroTuple k).FullSubcategory :=
  coneOfCocone (endsCocone k ι) ⋙ moduleZeroTuples k

/-- The cospan in the pointed stage. -/
abbrev stageCospan :
    Join LowEnd.{u + 1} (Fin 1) ⥤ Pointed FinPtd.semiInert.{u + 1} (FinPtd.of.{u + 1} 1) :=
  FinPtd.isPointedPair.{u + 1}.cospan ⋙ (isLow FinPtd.semiInert _ _).ι

/-- The fibres of a map out of the empty set are empty. -/
instance isEmpty_fibre_zero {m : ℕ} (f : FinPtd.of.{u} 0 ⟶ FinPtd.of m) (j : Fin m) :
    IsEmpty (fibre f j) :=
  ⟨fun a => Fin.elim0 a.1⟩

/-- The unit, from the empty tuple along a map of the empty set to the point. -/
def unitTupleHom (α : FinPtd.of.{u} 0 ⟶ FinPtd.of 1) :
    moduleTuple 0 (algebraFamily (squareZero k ι) 0) ⟶ moduleTuple 1 fun _ => ModuleCat.of k k :=
  moduleTupleHom α fun _ => _root_.MultilinearMap.constOfIsEmpty k _ (1 : k)

/-- The unit after its inclusion is the map of the empty set to the point. -/
theorem unitTupleHom_comp (f : FinPtd.of.{u + 1} 0 ⟶ FinPtd.of 1) :
    (algebraTuples (squareZero k ι)).map f =
      unitTupleHom k ι (fun i => Fin.elim0 i) ≫ moduleHomTuple ((endsCocone k ι).app .unit) := by
  refine (algebraTuples_map _ f).trans ?_
  have key : ∀ α : FinPtd.of.{u} 0 ⟶ FinPtd.of 1,
      linearTupleHom (LinearMap.id : squareZero k ι →ₗ[k] squareZero k ι) α =
        unitTupleHom k ι α ≫ moduleHomTuple ((endsCocone k ι).app .unit) := by
    intro α
    refine Eq.trans ?_ (moduleTupleHom_comp_moduleHomTuple _ _).symm
    refine moduleTupleHom_congr fun j v => ?_
    obtain rfl : v = fun a => (Fin.elim0 : Fin 0 → squareZero k ι) a.1 :=
      funext fun a => Fin.elim0 a.1
    refine (linearProduct_apply _ _ _).trans ((Finset.prod_eq_one fun a _ => Fin.elim0 a).trans ?_)
    exact (map_one (algebraMap k (TrivSqZeroExt k (ι → k)))).symm
  exact (key _).trans (congrArg (fun α => unitTupleHom k ι α ≫ _) (funext fun i => Fin.elim0 i))

/-- The cospan goes to the cone of the inclusions. -/
def toEndsCone : stageCospan.{u} ⋙ squareZeroPointedStage k ι ⟶ endsCone k ι where
  app z := match z with
    | .left .atZero => 𝟙 _
    | .left .unit => ObjectProperty.homMk (unitTupleHom k ι fun i => Fin.elim0 i)
    | .right _ => 𝟙 _
  naturality z z' f := by
    cases f with
    | left a b g =>
      obtain rfl : a = b := g.down
      obtain rfl : g = 𝟙 a := rfl
      change (stageCospan.{u} ⋙ squareZeroPointedStage k ι).map (𝟙 (Join.left a)) ≫ _ =
        _ ≫ (endsCone k ι).map (𝟙 (Join.left a))
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | right i j g =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      change (stageCospan.{u} ⋙ squareZeroPointedStage k ι).map (𝟙 (Join.right 0)) ≫ _ =
        _ ≫ (endsCone k ι).map (𝟙 (Join.right 0))
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | edge a j =>
      cases a with
      | atZero =>
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        change (lettersTupleHom k ι ≫ 𝟙 _) ≫ (algebraZeroTuples (squareZero k ι)).map (𝟙 _) =
          lettersTupleHom k ι
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        exact Category.comp_id _
      | unit =>
        refine (Category.comp_id _).trans (ObjectProperty.hom_ext _ ?_)
        exact unitTupleHom_comp k ι _

/-- The transport is coCartesian. -/
theorem isCoCartesianEdge_toEndsCone [CharZero k] (z : Join LowEnd.{u + 1} (Fin 1)) :
    IsCoCartesianEdge (connectiveVectProj k)
      ((zeroTupleForms k).app (op ⦋1⦌) (ComposableArrows.mk₁ ((toEndsCone k ι).app z))) := by
  refine isCoCartesianEdge_zeroTupleForms _ ?_
  rcases z with (_ | _) | j
  · exact isCoCartesianEdge_of_isIso (𝟙 _)
  · exact isCoCartesianEdge_moduleTupleHom _ _ fun j => (PiTensorProduct.isEmptyEquiv _).bijective
  · exact isCoCartesianEdge_of_isIso (𝟙 _)

variable [CharZero k]

/-- **The square-zero extension is free on the cospan.** -/
theorem isFreeOnCospan_squareZeroPointedStage
    (hsm : IsSymmetricMonoidal (connectiveVectProj k)) :
    FinPtd.isPointedPair.{u + 1}.IsFreeOnCospan
      (connectiveVectProj k : (connectiveVect k : SSet.{u + 1}) ⟶ nerve FinPtd.{u + 1})
      (nerveMap (lowProj FinPtd.semiInert.{u + 1} (FinPtd.of 1) (FinPtd.of 0)))
      (nerveMap (isLow FinPtd.semiInert.{u + 1} (FinPtd.of 1) (FinPtd.of 0)).ι ≫
        diagramChains (squareZeroPointedStage k ι) ≫ zeroTupleForms k) := by
  intro h
  let p : (connectiveVect k : SSet.{u + 1}) ⟶ nerve FinPtd.{u + 1} := connectiveVectProj k
  let γ : Join LowEnd.{u + 1} (Fin 1) ⥤ FinPtd.{u + 1} :=
    stageCospan.{u} ⋙ Stage.proj _ _ ⋙ subIncl FinPtd.semiInert
  have := quasicategory_connectiveComplexes k
  have : Finite LowEnd.{u + 1} :=
    Finite.of_surjective (fun b : Bool => if b then .atZero else .unit)
    fun e => by cases e <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  have hsum : IsColimitOver
      (terminal.from (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}))
      (diagramChains (coneOfCocone (endsCocone k ι)) ≫ moduleComplexes k) := by
    refine isColimitOver_of_isColimitCocone.{0, u + 1}
      (C := (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) terminalIsTerminal _ ?_
    rw [cylinder_diagramChains]
    exact isColimitCocone_moduleComplexes_of_discrete (fun {a b} f => by
      obtain ⟨h⟩ := f; subst h; exact ⟨rfl, rfl⟩) (endsCocone k ι)
      (isColimitEndsCocone k ι)
  -- the cone in the fibre is a colimit cone over the pullback
  have hfib : ∀ e, IsColimitOver (pullback.snd p (nerveMap γ))
      (pullback.lift (diagramChains (endsCone k ι) ≫ zeroTupleForms k)
        (SSet.const (nerveEquiv.symm (Join.right 0))) e) := by
    have key : ∀ (v : (nerve FinPtd.{u + 1}) _⦋0⦌), v = NFin.pt 1 →
        ∃ F : nerve (Join LowEnd.{u + 1} (Fin 1)) ⟶ (InfinityCat.fibre p v : SSet.{u + 1}),
          F ≫ (InfinityCat.fibre p v).ι = diagramChains (endsCone k ι) ≫ zeroTupleForms k ∧
            IsColimitOver (terminal.from (InfinityCat.fibre p v : SSet.{u + 1})) F := by
      rintro _ rfl
      exact ⟨_, rfl, hsum⟩
    obtain ⟨F, hF, hFc⟩ := key ((nerveMap γ).app _ (nerveEquiv.symm (Join.right 0)))
      (ComposableArrows.ext₀ rfl)
    intro e
    refine (congrArg (IsColimitOver _) (pullback.hom_ext ?_ ?_)).mp
      (isColimitOver_pullback_snd (nerveMap γ) hsm.isCoCartesianFibration
        (s := Join.right 0) (fun t φ => ?_) hFc)
    · exact (pullback.lift_fst _ _ _).trans (hF.trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    · rcases t with t | t
      · exact (Join.false_of_right_to_left φ).elim
      · obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact congrArg Arrow.mk (Subsingleton.elim _ _)
  have hγ' : endsCone k ι ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      position LowEnd.{u + 1} 0 ⋙ Join.inclRight LowEnd.{u + 1} (Fin 1) ⋙ γ := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' f => ?_
    · cases z <;> rfl
    · cases f <;> rfl
  have hγ : (stageCospan.{u} ⋙ squareZeroPointedStage k ι) ⋙ (IsZeroTuple k).ι ⋙
      SemifreeOperators.toFinPtd (groundAlgebra k) = γ :=
    congrArg (stageCospan.{u} ⋙ ·) (squareZeroPointedStage_toFinPtd k ι)
  exact isColimitOver_pullback_of_strict_transport (p := p) (zeroTupleForms k)
    ((IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k))
    (zeroTupleForms_app_proj k) hsm.isCoCartesianFibration γ (toEndsCone k ι)
    (isCoCartesianEdge_toEndsCone k ι) hγ hγ'
    (fun z => by
      rcases z with (_ | _) | j
      · rfl
      · exact heq_of_eq (funext fun i => Fin.elim0 i)
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl) hfib h

end DerivedGeometry.SymmetricPowers

end
