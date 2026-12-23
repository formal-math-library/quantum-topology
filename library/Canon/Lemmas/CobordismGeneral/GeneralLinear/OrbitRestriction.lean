import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift

/-!
# Restricting equivariant maps along a map of groups

Let `φ : H ⟶ G` be a map of simplicial groups, let `G` act on `Q` and `Y` and `H` on `Z`, with
`Y` acted on by `H` through `φ`, and let `q : Z ⟶ Q` be compatible with `φ`.  The `G`-equivariant
maps from `Q` to `Y` restrict along `q` to `H`-equivariant maps from `Z`.  When `Q` maps
equivariantly to a free `G`-space `P` with a Kan complex of orbits, both spaces of maps are spaces
of lifts to the orbits of `P ⊗ Y` over the orbits of `P`; so the orbits of `Q` themselves need
not be a Kan complex.  If `q` induces a monomorphism and weak equivalence of orbits, restriction
lifts against all monomorphisms; in particular it has a section that is a weak equivalence.

## Main results

* `CobordismGeneral.isSemilinear_id_iff`, `CobordismGeneral.semilinearOrbitMap_id`,
  `CobordismGeneral.semilinearLift_id`: along the identity, semilinear maps are the equivariant
  maps, with their maps of orbits and lifts.
* `CobordismGeneral.isIso_semilinearLift`: equivariant maps along `φ` are lifts over orbits.
* `CobordismGeneral.hasLiftingProperty_restrictAlong`: the lifting property of restriction.
* `CobordismGeneral.exists_section_restrictAlong`: the section.
* `CobordismGeneral.exists_equivariantHom_comparison`: lifting a weak equivalence onto the
  `H`-equivariant maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismGeneral

open CobordismLow (liftSpace orbitLift app_smulApp)

variable {G H P Q Z Y : SSet.{u}} [GrpObj G] [GrpObj H] [ModObj G P] [ModObj G Q] [ModObj H Z]
  [ModObj G Y] [ModObj H Y] {φ : H ⟶ G}

/-- A semilinear map followed by an equivariant map is semilinear. -/
theorem IsSemilinear.comp {q : Z ⟶ Q} (hq : IsSemilinear φ q) (v : Q ⟶ P)
    [IsModHom G v] : IsSemilinear φ (q ≫ v) := fun c h z =>
  (congrArg (v.app c) (hq c h z)).trans (app_smulApp v _ _)

/-- Maps of orbits compose. -/
theorem semilinearOrbitMap_comp (q : Z ⟶ Q) (hq : IsSemilinear φ q) (v : Q ⟶ P)
    [IsModHom G v] :
    semilinearOrbitMap q hq ≫ CobordismLow.orbitMap (G := G) v =
      semilinearOrbitMap (q ≫ v) (hq.comp v) := by
  ext c x
  induction x using Quot.ind with
  | _ z => rfl

section Identity

variable {Q' : SSet.{u}} [ModObj G Q'] (v : Q' ⟶ P)

/-- A map is semilinear along the identity exactly when it is equivariant. -/
theorem isSemilinear_id_iff : IsSemilinear (𝟙 G) v ↔ IsModHom G v :=
  (isModHom_iff_smulApp G Q' P v).symm

/-- Along the identity the map of orbits of a semilinear map is that of an equivariant map. -/
theorem semilinearOrbitMap_id [IsModHom G v] :
    semilinearOrbitMap v ((isSemilinear_id_iff v).2 inferInstance) =
      CobordismLow.orbitMap (G := G) v := by
  ext c x
  induction x using Quot.ind with
  | _ p => rfl

end Identity

section Lift

variable (hY : IsSemilinear φ (𝟙 Y)) (v : Z ⟶ P) (hv : IsSemilinear φ v)

/-- The lift of an `H`-equivariant map `a` over the orbits of `P` sends the orbit of `z` to the
orbit of the pair of `v z` and `a z`. -/
def semilinearLift : (equivariantHom H Z Y).toSSet ⟶
    (liftSpace (orbitFst G P Y) (semilinearOrbitMap v hv)).toSSet where
  app n := ↾fun a =>
    ⟨{ app := fun c b => ↾Quot.lift (fun z => orbitPair G P Y (v.app c z) (a.1.app c b z))
        (by
          rintro z _ ⟨h, rfl⟩
          rw [a.2 c b h z, hv c h z, show smulApp H Y h (a.1.app c b z) =
            smulApp G Y (φ.app c h) (a.1.app c b z) from hY c h _, orbitPair_smul])
       naturality := fun {c d} θ b => by
        ext x
        induction x using Quot.ind with
        | _ z =>
          refine Eq.trans ?_ (map_orbitPair G P Y θ _ _).symm
          exact congrArg₂ (orbitPair G P Y) (congrArg (fun t => t z) (v.naturality θ))
            (congrArg (fun t => t z) (a.1.naturality θ b)) },
      fun c b x => by
        induction x using Quot.ind with
        | _ z => rfl⟩
  naturality n m θ := by
    ext a
    rfl

/-- **Equivariant maps along `φ` are the lifts over the orbits**, for a free action on the
target of the comparison map. -/
theorem isIso_semilinearLift (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c => smulApp G P g p) :
    IsIso (semilinearLift hY v hv) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun a a' e => ?_, fun l => ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext z
    have e' : orbitPair G P Y (v.app c z) (a.1.app c b z) =
        orbitPair G P Y (v.app c z) (a'.1.app c b z) :=
      congrArg (fun l => l.1.app c b (Quot.mk (orbitRel H Z c) z)) e
    exact (existsUnique_orbitPair hfree (v.app c z) _ rfl).unique rfl e'
  · have hex : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (z : Z.obj c), ∃! y : Y.obj c,
        l.1.app c b (Quot.mk (orbitRel H Z c) z) = orbitPair G P Y (v.app c z) y := fun c b z =>
      existsUnique_orbitPair hfree _ _ (l.2 c b _)
    choose y hy huniq using hex
    refine ⟨⟨{ app := fun c b => ↾fun z => y c b z
               naturality := fun {c d} θ b => ?_ }, ?_⟩, ?_⟩
    · ext z
      refine (huniq d _ _ _ ?_).symm
      refine (congrArg (fun t => t (Quot.mk (orbitRel H Z c) z)) (l.1.naturality θ b)).trans ?_
      refine (congrArg ((orbitProd G P Y).map θ) (hy c b z)).trans
        ((map_orbitPair G P Y θ _ _).trans ?_)
      exact congrArg (fun r => orbitPair G P Y r _)
        (congrArg (fun t => t z) (v.naturality θ)).symm
    · intro c b h z
      refine (huniq c b _ _ ?_).symm
      have e : Quot.mk (orbitRel H Z c) z = Quot.mk (orbitRel H Z c) (smulApp H Z h z) :=
        Quot.sound ⟨h, rfl⟩
      refine Eq.trans ((congrArg (fun x => (l.1.app c b) x) e.symm).trans (hy c b z)) ?_
      exact ((congrArg₂ (orbitPair G P Y) (hv c h z) (hY c h _)).trans
        (orbitPair_smul G P Y (φ.app c h) (v.app c z) (y c b z))).symm
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext x
      induction x using Quot.ind with
      | _ z => exact (hy c b z).symm

end Lift

/-- Along the identity the lift over orbits is the lift of equivariant maps. -/
theorem semilinearLift_id {Q' : SSet.{u}} [ModObj G Q'] (v : Q' ⟶ P) [IsModHom G v] :
    semilinearLift (φ := 𝟙 G) (Y := Y) (fun _ _ _ => rfl) v
        ((isSemilinear_id_iff v).2 inferInstance) = orbitLift Y v := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext x
  induction x using Quot.ind with
  | _ p => rfl

/-- Restriction of equivariant maps is restriction on function complexes. -/
theorem restrictAlong_ι (hY : IsSemilinear φ (𝟙 Y)) (q : Z ⟶ Q)
    (hq : IsSemilinear φ q) :
    restrictAlong q hq hY ≫ (equivariantHom H Z Y).ι =
      (equivariantHom G Q Y).ι ≫ (MonoidalClosed.pre q).app Y := by
  rw [← CobordismLow.ihomPrecomp_eq_pre]
  exact SSet.Subcomplex.lift_ι _ _

/-- Restricting equivariant maps along `q` is restricting lifts along the map of orbits of
`q`. -/
theorem restrictAlong_comp_semilinearLift (hY : IsSemilinear φ (𝟙 Y)) (q : Z ⟶ Q)
    (hq : IsSemilinear φ q) (v : Q ⟶ P) [IsModHom G v] :
    restrictAlong q hq hY ≫ semilinearLift hY (q ≫ v) (hq.comp v) =
      orbitLift Y v ≫ liftSpace.precomp (semilinearOrbitMap q hq) (orbitFst G P Y)
        (semilinearOrbitMap_comp q hq v) := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext x
  induction x using Quot.ind with
  | _ z => rfl

variable (hY : IsSemilinear φ (𝟙 Y)) (q : Z ⟶ Q) (hq : IsSemilinear φ q)
  (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c => smulApp G P g p)
  (v : Q ⟶ P) [IsModHom G v]

include hY hfree v

/-- **Restriction of equivariant maps lifts against every monomorphism** when it is taken along a
map whose map of orbits is a monomorphism and a weak homotopy equivalence, for a source that
maps to a free space with a Kan complex of orbits and a Kan complex as target. -/
theorem hasLiftingProperty_restrictAlong [SSet.KanComplex (orbitSSet G P)] [SSet.KanComplex Y]
    [Mono (semilinearOrbitMap q hq)] (hw : HigherCat.IsWeakEquivalence (semilinearOrbitMap q hq))
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (restrictAlong q hq hY) := by
  have := CobordismLow.isIso_orbitLift (Y := Y) v hfree
  have := isIso_semilinearLift hY (q ≫ v) (hq.comp v) hfree
  have := CobordismLow.fibration_orbitFst (Y := Y) hfree
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp (semilinearOrbitMap q hq)
    (orbitFst G P Y) hw (semilinearOrbitMap_comp q hq v) i
  exact HasLiftingProperty.of_arrow_iso_right i
    (Arrow.isoMk (f := Arrow.mk (restrictAlong q hq hY))
      (g := Arrow.mk (liftSpace.precomp (semilinearOrbitMap q hq) (orbitFst G P Y)
        (semilinearOrbitMap_comp q hq v)))
      (asIso (orbitLift Y v)) (asIso (semilinearLift hY (q ≫ v) (hq.comp v)))
      (restrictAlong_comp_semilinearLift hY q hq v).symm).symm

/-- Under the same hypotheses restriction has a section that is a weak homotopy equivalence. -/
theorem exists_section_restrictAlong [SSet.KanComplex (orbitSSet G P)] [SSet.KanComplex Y]
    [Mono (semilinearOrbitMap q hq)] (hw : HigherCat.IsWeakEquivalence (semilinearOrbitMap q hq)) :
    ∃ s : (equivariantHom H Z Y).toSSet ⟶ (equivariantHom G Q Y).toSSet,
      s ≫ restrictAlong q hq hY = 𝟙 _ ∧ HigherCat.IsWeakEquivalence s := by
  have hr : HigherCat.IsWeakEquivalence (restrictAlong q hq hY) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
      hasLiftingProperty_restrictAlong hY q hq hfree v hw i
  let b : (⊥ : (equivariantHom H Z Y).toSSet.Subcomplex).toSSet ⟶
      (equivariantHom G Q Y).toSSet := SSet.Subcomplex.isInitialBot.to _
  have := hasLiftingProperty_restrictAlong hY q hq hfree v hw
    (⊥ : (equivariantHom H Z Y).toSSet.Subcomplex).ι
  have sq : CommSq b (⊥ : (equivariantHom H Z Y).toSSet.Subcomplex).ι
      (restrictAlong q hq hY) (𝟙 _) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_right, hr.of_comp_right ?_⟩
  rw [sq.fac_right]
  exact isWeakEquivalence_id _

/-- A weak homotopy equivalence onto the `H`-equivariant maps lifts to the `G`-equivariant maps,
on the nose, under the same hypotheses. -/
theorem exists_equivariantHom_comparison [SSet.KanComplex (orbitSSet G P)] [SSet.KanComplex Y]
    [Mono (semilinearOrbitMap q hq)] (hw : HigherCat.IsWeakEquivalence (semilinearOrbitMap q hq))
    {T : SSet.{u}} (f : T ⟶ (equivariantHom H Z Y).toSSet) (hf : HigherCat.IsWeakEquivalence f) :
    ∃ g : T ⟶ (equivariantHom G Q Y).toSSet, HigherCat.IsWeakEquivalence g ∧
      g ≫ (equivariantHom G Q Y).ι ≫ (MonoidalClosed.pre q).app Y =
        f ≫ (equivariantHom H Z Y).ι := by
  obtain ⟨s, hs, hs'⟩ := exists_section_restrictAlong hY q hq hfree v hw
  refine ⟨f ≫ s, hf.comp hs', ?_⟩
  rw [← restrictAlong_ι hY q hq, Category.assoc, reassoc_of% hs]

end CobordismGeneral
