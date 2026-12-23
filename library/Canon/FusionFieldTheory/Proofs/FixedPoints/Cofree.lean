/-
Homotopy fixed points of an action whose orbit maps identify it with a space of maps out of the
group.
-/
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.FusionFieldTheory.Proofs.FixedPoints.InducedEval
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Homotopy fixed points of cofree actions

The maps from a simplicial group `G` to `X` with the action by right translation are cofree: the
equivariant maps into them are all maps to `X`, so their homotopy fixed points are `X`. An action
of `G` on a Kan complex `R` with a map `e` to a Kan complex `X` whose adjunct into the maps from
`G` is a weak equivalence thus has homotopy fixed points weakly equivalent to `X`.

* `FusionFieldTheory.isIso_equivariantHom_cofree`: equivariant maps into the maps out of `G`.
* `FusionFieldTheory.isWeakEquivalence_forget_comp_of_adjunct`: the fixed points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra MonoidalClosed

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G X R : SSet.{u}} [GrpObj G]

set_option quotPrecheck false in

/-- The action of the trivial group commutes with multiplication. -/
theorem smulApp_tensorUnit_mulApp (c : SimplexCategoryᵒᵖ) (h : (𝟙_ SSet.{u}).obj c)
    (x g : G.obj c) :
    smulApp (𝟙_ SSet.{u}) G h (mulApp G x g) = mulApp G (smulApp (𝟙_ SSet.{u}) G h x) g :=
  rfl

/-- **Equivariant maps into a cofree space**: composition with the evaluation at the unit
identifies them with all maps. -/
theorem isIso_equivariantHom_cofree (P : SSet.{u}) [ModObj G P] :
    letI := coinducedModObj (Y := X) (H := 𝟙_ SSet.{u}) (G := G) smulApp_tensorUnit_mulApp
    IsIso ((equivariantHom G P (SSet.Subcomplex.toSSet (equivariantHom (𝟙_ SSet) G X))).ι ≫ (ihom
        P).map coinducedEval) := by
  let _ := coinducedModObj (Y := X) (H := 𝟙_ SSet.{u}) (G := G) smulApp_tensorUnit_mulApp
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun φ φ' h => ?_, fun ψ => ?_⟩
  · have key : ∀ (φ : (equivariantHom G P (SSet.Subcomplex.toSSet (equivariantHom (𝟙_ SSet) G
      X))).obj n) (c d : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (b' : c ⟶ d) (x : P.obj c) (p : G.obj d), (φ.1.app c b x).1.app d b' p =
        coinducedEval.app d (φ.1.app d (b ≫ b') (smulApp G P p (P.map b' x))) := by
      intro φ c d b b' x p
      rw [φ.2, ihom_app_map]
      change (φ.1.app c b x).1.app d b' p = ((φ.1.app c b x).1.app d (b' ≫ 𝟙 d))
        (mulApp G (oneApp G d) (G.map (𝟙 d) p))
      rw [Category.comp_id, oneApp_mulApp, Functor.map_id_apply]
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b' => ?_))
    ext p
    exact ((key φ c d b b' x p).trans
      (congrArg (fun f => f.app d (b ≫ b') (smulApp G P p (P.map b' x))) h)).trans
        (key φ' c d b b' x p).symm
  · let a : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (x : P.obj c), (SSet.Subcomplex.toSSet
      (equivariantHom (𝟙_ SSet) G X)).obj c := fun c b x =>
      ⟨{ app := fun d b' => ↾fun p => ψ.app d (b ≫ b') (smulApp G P p (P.map b' x))
         naturality := fun {d d'} θ b' => by
          ext p
          change ψ.app d' (b ≫ b' ≫ θ) (smulApp G P (G.map θ p) (P.map (b' ≫ θ) x)) =
            X.map θ (ψ.app d (b ≫ b') (smulApp G P p (P.map b' x)))
          rw [Functor.map_comp_apply, ← map_smulApp, ← Category.assoc, ihom_app_map] },
        fun _ _ _ _ => rfl⟩
    refine ⟨⟨{ app := fun c b => ↾fun x => a c b x
               naturality := fun {c c'} θ b => by
                ext x
                refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b' => ?_))
                ext p
                change ψ.app d ((b ≫ θ) ≫ b') (smulApp G P p (P.map b' (P.map θ x))) =
                  ψ.app d (b ≫ θ ≫ b') (smulApp G P p (P.map (θ ≫ b') x))
                rw [Category.assoc, Functor.map_comp_apply] },
      fun c b g x => ?_⟩, ?_⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b' => ?_))
      ext p
      change ψ.app d (b ≫ b') (smulApp G P p (P.map b' (smulApp G P g x))) =
        ψ.app d (b ≫ b') (smulApp G P (mulApp G p (G.map b' g)) (P.map b' x))
      rw [map_smulApp, mulApp_smulApp]
    · refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
      ext x
      change ψ.app c (b ≫ 𝟙 c) (smulApp G P (oneApp G c) (P.map (𝟙 c) x)) = ψ.app c b x
      rw [Category.comp_id, oneApp_smulApp, Functor.map_id_apply]

/-- Evaluation of the maps out of the universal space at its unit vertex is a weak equivalence. -/
theorem isWeakEquivalence_ihomEvalAt_universalSpaceUnit (G X : SSet.{u}) [MonObj G]
    [SSet.KanComplex X] :
    IsWeakEquivalence (ihomEvalAt (universalSpace G) X (universalSpaceUnit G)) := by
  have : IsIso (ihomConstMap (𝟙_ SSet.{u}) X) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨fun y y' h => ?_, fun a => ?_⟩
    · have h' := congrArg (fun a => a.app n (𝟙 n) PUnit.unit) h
      change X.map (𝟙 n) y = X.map (𝟙 n) y' at h'
      rwa [Functor.map_id_apply, Functor.map_id_apply] at h'
    · refine ⟨a.app n (𝟙 n) PUnit.unit, Functor.HomObj.ext (funext fun c => funext fun b => ?_)⟩
      ext p
      exact (ihom_app_map_id a b PUnit.unit).symm
  have h : IsWeakEquivalence (ihomConstMap (universalSpace G) X) := by
    rw [show ihomConstMap (universalSpace G) X = ihomConstMap (𝟙_ SSet.{u}) X ≫
      ihomPrecomp (toUnit (universalSpace G)) X from rfl, CobordismLow.ihomPrecomp_eq_pre]
    exact (isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_toUnit_universalSpace G).pre_app X)
  refine h.of_comp_left ?_
  rw [show ihomConstMap (universalSpace G) X ≫
      ihomEvalAt (universalSpace G) X (universalSpaceUnit G) = 𝟙 X from ?_]
  · exact isWeakEquivalence_id X
  ext n y
  exact Functor.map_id_apply X n y

variable [ModObj G R]

/-- **Fixed points of a cofree action**: if the adjunct of `e : R ⟶ X` into the maps from `G`
is a weak equivalence, so is the composite of the underlying point with `e`. -/
theorem isWeakEquivalence_forget_comp_of_adjunct [SSet.KanComplex R] [SSet.KanComplex X]
    (e : R ⟶ X) (hadj : IsWeakEquivalence
      (curry ((show G ⊗ R ⟶ R from ModObj.smul (M := G) (X := R)) ≫ e))) :
    IsWeakEquivalence (homotopyFixedPoints.forget G R ≫ e) := by
  have hG := smulApp_tensorUnit_mulApp (G := G)
  let _ := coinducedModObj (Y := X) (H := 𝟙_ SSet.{u}) hG
  let adj := coinducedOrbit (H := 𝟙_ SSet.{u}) (G := G) e fun _ _ _ _ => rfl
  have : IsModHom G adj := isModHom_coinducedOrbit e _ hG
  have : SSet.KanComplex (SSet.Subcomplex.toSSet (equivariantHom (𝟙_ SSet) G X)) :=
    kanComplex_equivariantHom_of_free fun _ _ _ _ _ => Subsingleton.elim (α := PUnit) _ _
  have : IsIso (equivariantHom (𝟙_ SSet.{u}) G X).ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun n => (isIso_iff_bijective _).2
      ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, fun _ _ _ _ => rfl⟩, rfl⟩⟩
  have hw : IsWeakEquivalence adj := by
    refine (isWeakEquivalence_of_isIso (equivariantHom (𝟙_ SSet.{u}) G X).ι).of_comp_right ?_
    rw [show adj ≫ (equivariantHom (𝟙_ SSet.{u}) G X).ι =
      curry ((show G ⊗ R ⟶ R from ModObj.smul (M := G) (X := R)) ≫ e) from ?_]
    · exact hadj
    apply uncurry_injective
    rw [uncurry_curry]
    ext c x
    exact congrArg (fun r => e.app c (smulApp G R x.1 r)) (Functor.map_id_apply R c x.2)
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : (universalSpace G).obj c),
      Function.Injective fun g : G.obj c => smulApp G (universalSpace G) g p := fun c p a b h =>
    mulApp_right_cancel G (congrFun h 0)
  have := isIso_equivariantHom_cofree (G := G) (X := X) (universalSpace G)
  have hev := isWeakEquivalence_ihomEvalAt_universalSpaceUnit G X
  rw [show homotopyFixedPoints.forget G R ≫ e =
    CobordismLow.equivariantPostcomp (G := G) (universalSpace G) adj ≫
      ((equivariantHom G (universalSpace G) (SSet.Subcomplex.toSSet (equivariantHom (𝟙_ SSet) G
          X))).ι ≫
        (ihom (universalSpace G)).map coinducedEval) ≫
        ihomEvalAt (universalSpace G) X (universalSpaceUnit G) from ?_]
  · exact (CobordismLow.isWeakEquivalence_equivariantPostcomp hfree adj hw).comp
      ((isWeakEquivalence_of_isIso _).comp hev)
  ext n φ
  exact (congrArg (fun f : R ⟶ X => f.app n
    (φ.1.app n (𝟙 n) ((universalSpace G).map (n.unop.const ⦋0⦌ 0).op (universalSpaceUnit G))))
    (coinducedOrbit_comp_coinducedEval (H := 𝟙_ SSet.{u}) e fun _ _ _ _ => rfl)).symm

end FusionFieldTheory
