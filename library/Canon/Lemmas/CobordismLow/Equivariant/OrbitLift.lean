import Canon.Lemmas.CobordismLow.Equivariant.FibreLift
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.FreeEquivariantLift

/-!
# Equivariant maps as lifts over orbits

Let a simplicial group `G` act freely on `P` and act on `Y`.  For an equivariant map `v` from
`P'` to `P`, the equivariant maps from `P'` to `Y` are the lifts of the induced map of orbits to
the orbits of `P ⊗ Y`, naturally in `P'`.  When `Y` is a Kan complex the projection from these
orbits to the orbits of `P` is a Kan fibration.

## Main results

* `CobordismLow.fibration_orbitFst`: the projection of the orbits of the product is a Kan
  fibration.
* `CobordismLow.orbitLift`: the map from equivariant maps to lifts, an isomorphism
  (`CobordismLow.isIso_orbitLift`), natural (`CobordismLow.precomp_comp_orbitLift`).
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {G P P' P'' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] [ModObj G P'']
  [ModObj G Y]

/-- An equivariant map commutes with the action on simplices. -/
theorem app_smulApp (v : P' ⟶ P) [IsModHom G v] {c : SimplexCategoryᵒᵖ} (g : G.obj c)
    (p : P'.obj c) : v.app c (smulApp G P' g p) = smulApp G P g (v.app c p) :=
  (isModHom_iff_smulApp G P' P v).1 inferInstance c g p

/-- An equivariant map, as a vertex of the simplicial set of equivariant maps. -/
def equivariantVertex (v : P' ⟶ P) [IsModHom G v] : (equivariantHom G P' P).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans v, fun _ _ g p => app_smulApp v g p⟩

/-- The map of orbits induced by an equivariant map. -/
def orbitMap (v : P' ⟶ P) [IsModHom G v] : orbitSSet G P' ⟶ orbitSSet G P where
  app c := ↾Quot.map (v.app c) fun _ _ ⟨g, hg⟩ =>
    ⟨g, (app_smulApp v g _).symm.trans (congrArg (v.app c) hg)⟩
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk (orbitRel G P d)) (congrArg (fun φ => φ p) (v.naturality θ))

/-- Maps of orbits compose. -/
theorem orbitMap_comp (w : P'' ⟶ P') (v : P' ⟶ P) [IsModHom G w] [IsModHom G v]
    [IsModHom G (w ≫ v)] : orbitMap (G := G) w ≫ orbitMap v = orbitMap (w ≫ v) := by
  ext c x
  induction x using Quot.ind with
  | _ p => rfl

section Fibration

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
  Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

/-- The projection of the orbits of the product lifts against the inclusion of a subcomplex of a
simplex from which maps to `Y` extend. -/
theorem hasLiftingProperty_orbitFst {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)
    (hA : ∀ f : (A : SSet.{u}) ⟶ Y, ∃ g : Δ[n] ⟶ Y, A.ι ≫ g = f) :
    HasLiftingProperty A.ι (orbitFst G P Y) := by
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  have hb : ∀ (c : SimplexCategoryᵒᵖ) (s : (Δ[n] : SSet.{u}).obj c),
      b.app c s = Quot.mk (orbitRel G P c) (P.map (SSet.stdSimplex.objEquiv s).op p) := by
    intro c s
    have h1 : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [h1, ← hp]
    rfl
  have hex : ∀ (c : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj c), ∃! y : Y.obj c,
      f.app c s = orbitPair G P Y (P.map (SSet.stdSimplex.objEquiv s.1).op p) y := fun c s =>
    existsUnique_orbitPair hfree _ _
      ((congrArg (fun φ => φ.app c s) sq.w).trans (hb c s.1))
  choose y hy huniq using hex
  let F : (A : SSet.{u}) ⟶ Y :=
    { app := fun c => ↾fun s => y c s
      naturality := fun c d θ => by
        ext s
        refine (huniq d _ _ ?_).symm
        refine ((congrArg (fun φ => φ s) (f.naturality θ)).trans
          ((congrArg ((orbitProd G P Y).map θ) (hy c s)).trans
            (map_orbitPair G P Y θ _ _))).trans ?_
        exact congrArg (fun q => orbitPair G P Y q _)
          (Functor.map_comp_apply P _ θ p).symm }
  obtain ⟨g, hg⟩ := hA F
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (orbitPair G P Y p (SSet.yonedaEquiv g))
      fac_left := ?_
      fac_right := ?_ }
  · ext c s
    refine (map_orbitPair G P Y _ p (SSet.yonedaEquiv g)).trans ?_
    refine Eq.trans (congrArg (orbitPair G P Y _) ?_) (hy c s).symm
    have h2 : g.app c s.1 = y c s := congrArg (fun φ => φ.app c s) hg
    refine Eq.trans ?_ h2
    conv_rhs => rw [← (Equiv.symm_apply_apply SSet.yonedaEquiv g)]
    rfl
  · ext c s
    exact (hb c s).symm

/-- **The projection from the orbits of the product with a Kan complex is a Kan fibration.** -/
theorem fibration_orbitFst [SSet.KanComplex Y] : Fibration (orbitFst G P Y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact hasLiftingProperty_orbitFst hfree _ fun f =>
    exists_extension_of_anodyneExtensions (SSet.anodyneExtensions.horn_ι k) f

end Fibration

section Lift

variable (Y) (v : P' ⟶ P) [IsModHom G v]

/-- The lift of an equivariant map `a` over the orbits sends the orbit of `p` to the orbit of the
pair of `v p` and `a p`. -/
def orbitLift : (equivariantHom G P' Y).toSSet ⟶
    (liftSpace (orbitFst G P Y) (orbitMap v)).toSSet where
  app n := ↾fun a =>
    ⟨{ app := fun c b => ↾Quot.lift (fun p => orbitPair G P Y (v.app c p) (a.1.app c b p))
        (by
          rintro p _ ⟨g, rfl⟩
          rw [a.2 c b g p, app_smulApp, orbitPair_smul])
       naturality := fun {c d} θ b => by
        ext x
        induction x using Quot.ind with
        | _ p =>
          refine Eq.trans ?_ (map_orbitPair G P Y θ _ _).symm
          exact congrArg₂ (orbitPair G P Y) (congrArg (fun φ => φ p) (v.naturality θ))
            (congrArg (fun φ => φ p) (a.1.naturality θ b)) },
      fun c b x => by
        induction x using Quot.ind with
        | _ p => rfl⟩
  naturality n m θ := by
    ext a
    rfl

variable {Y}

/-- **Equivariant maps are the lifts over orbits**, for a free action on the target of `v`. -/
theorem isIso_orbitLift (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c => smulApp G P g p) : IsIso (orbitLift (G := G) Y v) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun a a' h => ?_, fun l => ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    have h' : orbitPair G P Y (v.app c p) (a.1.app c b p) =
        orbitPair G P Y (v.app c p) (a'.1.app c b p) :=
      congrArg (fun l => l.1.app c b (Quot.mk (orbitRel G P' c) p)) h
    exact (existsUnique_orbitPair hfree (v.app c p) _ rfl).unique rfl h'
  · have hex : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : P'.obj c), ∃! y : Y.obj c,
        l.1.app c b (Quot.mk (orbitRel G P' c) p) = orbitPair G P Y (v.app c p) y := fun c b p =>
      existsUnique_orbitPair hfree _ _ (l.2 c b _)
    choose y hy huniq using hex
    refine ⟨⟨{ app := fun c b => ↾fun p => y c b p
               naturality := fun {c d} θ b => ?_ }, ?_⟩, ?_⟩
    · ext p
      refine (huniq d _ _ _ ?_).symm
      refine (congrArg (fun φ => φ (Quot.mk (orbitRel G P' c) p)) (l.1.naturality θ b)).trans ?_
      refine (congrArg ((orbitProd G P Y).map θ) (hy c b p)).trans
        ((map_orbitPair G P Y θ _ _).trans ?_)
      exact congrArg (fun q => orbitPair G P Y q _)
        (congrArg (fun φ => φ p) (v.naturality θ)).symm
    · intro c b g p
      refine (huniq c b _ _ ?_).symm
      have h : Quot.mk (orbitRel G P' c) p = Quot.mk (orbitRel G P' c) (smulApp G P' g p) :=
        Quot.sound ⟨g, rfl⟩
      refine Eq.trans ((congrArg (fun x => (l.1.app c b) x) h.symm).trans (hy c b p)) ?_
      refine ((congrArg (fun q => orbitPair G P Y q _) (app_smulApp v g p)).trans
        (orbitPair_smul G P Y g (v.app c p) (y c b p))).symm
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext x
      induction x using Quot.ind with
      | _ p => exact (hy c b p).symm

/-- **Naturality**: restricting equivariant maps along `w` is restricting lifts along the map of
orbits of `w`. -/
theorem precomp_comp_orbitLift (w : P'' ⟶ P') [IsModHom G w] [IsModHom G (w ≫ v)]
    (h : orbitMap w ≫ orbitMap v = orbitMap (G := G) (w ≫ v)) :
    equivariantHom.precomp (Y := Y) (equivariantVertex w) ≫ orbitLift Y (w ≫ v) =
      orbitLift Y v ≫ liftSpace.precomp (orbitMap w) (orbitFst G P Y) h := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext x
  induction x using Quot.ind with
  | _ p => rfl

end Lift

end CobordismLow
