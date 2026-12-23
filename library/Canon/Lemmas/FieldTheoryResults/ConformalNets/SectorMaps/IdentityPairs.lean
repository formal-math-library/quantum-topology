/-
Composition with identities as a braided functor.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Braided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityBraided

/-!
# Composition with identities as a braided functor

A defect and the identity defect of one of its nets form a composable pair, functorially and with
the symmetric monoidal structure of the two components. Followed by composition this gives the
symmetric monoidal structure of composition with an identity, and its comparisons are those of
splitting and of identity defects. So the identity sectors are compatible with tensor products.

## Main definitions

* `FieldTheoryResults.ConformalNets.leftPairs`, `FieldTheoryResults.ConformalNets.rightPairs`: the two pairings.
* `FieldTheoryResults.ConformalNets.Operations.leftPairBraided`,
  `FieldTheoryResults.ConformalNets.Operations.rightPairBraided`: composition with identities, braided.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.leftUnit_isTensorCompatible`,
  `FieldTheoryResults.ConformalNets.Operations.rightUnit_isTensorCompatible`: compatibility.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace FieldTheoryResults

namespace StrictPullback.Splitting

universe u v

variable {A B C D X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} D] [Category.{v} X] [MonoidalCategory A] [SymmetricCategory A]
  [MonoidalCategory B] [SymmetricCategory B] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalCategory X] [SymmetricCategory X]
  {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided] [IsStrictlyMonoidal F] [IsStrictlyMonoidal G]
  [IsIsofibration G] {H : StrictPullback F G ⥤ D} (S : Splitting H)

/-- After a splitting the comparison of a composite is the value at the comparisons of pairs. -/
theorem split_comp_μ (L : X ⥤ StrictPullback F G) [L.Braided] (x y : X) :
    letI := S.braided
    (S.split (L.obj x) (L.obj y)).hom ≫ μ (L ⋙ H) x y =
      H.map ((tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y) := by
  let := S.braided
  show (S.split _ _).hom ≫ ((S.split _ _).inv ≫ H.map (tensorIso _ _).inv) ≫ H.map (μ L x y) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, H.map_comp]

/-- After a splitting the comparison of units of a composite is the value at that of pairs. -/
theorem split_comp_ε (L : X ⥤ StrictPullback F G) [L.Braided] :
    letI := S.braided
    S.unit.hom ≫ ε (L ⋙ H) = H.map (unitIso.inv ≫ ε L) := by
  let := S.braided
  show S.unit.hom ≫ (S.unit.inv ≫ H.map unitIso.inv) ≫ H.map (ε L) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, H.map_comp]

end StrictPullback.Splitting

namespace ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided identityBraided
  Operations.compBraided

/-- The identity of the source of a defect is composable with it. -/
theorem leftPairs_w :
    (DefectObj.srcFunctor ⋙ identityFunctor) ⋙ DefectObj.tgtFunctor =
      𝟭 DefectObj ⋙ DefectObj.srcFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    show DefectObj.srcFunctor.map f = 𝟙 _ ≫ DefectObj.srcFunctor.map f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A defect is composable with the identity of its target. -/
theorem rightPairs_w :
    𝟭 DefectObj ⋙ DefectObj.tgtFunctor =
      (DefectObj.tgtFunctor ⋙ identityFunctor) ⋙ DefectObj.srcFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    show DefectObj.tgtFunctor.map f = 𝟙 _ ≫ DefectObj.tgtFunctor.map f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A defect with the identity of its source. -/
def leftPairs : DefectObj ⥤ DefectPairs :=
  StrictPullback.lift (DefectObj.srcFunctor ⋙ identityFunctor) (𝟭 DefectObj) leftPairs_w

/-- A defect with the identity of its target. -/
def rightPairs : DefectObj ⥤ DefectPairs :=
  StrictPullback.lift (𝟭 DefectObj) (DefectObj.tgtFunctor ⋙ identityFunctor) rightPairs_w

/-- The square of a defect and the identity of its source is monoidal. -/
theorem isMonoidal_leftPairs_w : NatTrans.IsMonoidal (eqToHom leftPairs_w) where
  unit := by
    rw [eqToHom_app]
    exact (Category.comp_id _).trans (by rfl)
  tensor X Y := by
    rw [eqToHom_app, eqToHom_app, eqToHom_app]
    refine (Category.comp_id _).trans ?_
    show 𝟙 _ ≫ (𝟙 (FiniteNet.tensor X.src Y.src) ≫ (identityComparison X.src Y.src).tgt) = _
    rw [tgt_identityComparison]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) (FiniteNet.tensorMap_id _ _).symm
        (Category.id_comp _).symm)))

/-- The square of a defect and the identity of its target is monoidal. -/
theorem isMonoidal_rightPairs_w : NatTrans.IsMonoidal (eqToHom rightPairs_w) where
  unit := by
    rw [eqToHom_app]
    exact (Category.comp_id _).trans (by rfl)
  tensor X Y := by
    rw [eqToHom_app, eqToHom_app, eqToHom_app]
    refine (Category.comp_id _).trans ?_
    show 𝟙 (FiniteNet.tensor X.tgt Y.tgt) ≫ 𝟙 _ =
      FiniteNet.tensorMap (𝟙 _) (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ (identityComparison X.tgt Y.tgt).src))
    rw [src_identityComparison]
    exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans
      (congrArg₂ (· ≫ ·) (FiniteNet.tensorMap_id _ _).symm
        ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))))

/-- The symmetric monoidal structure of the left pairing. -/
abbrev leftPairsBraided : leftPairs.Braided :=
  letI := isMonoidal_leftPairs_w
  ConcreteTwoCategory.liftBraided _ _ leftPairs_w

/-- The symmetric monoidal structure of the right pairing. -/
abbrev rightPairsBraided : rightPairs.Braided :=
  letI := isMonoidal_rightPairs_w
  ConcreteTwoCategory.liftBraided _ _ rightPairs_w

attribute [local instance] leftPairsBraided rightPairsBraided

namespace Operations

variable (O : Operations)

/-- Composition with the identity on the left is pairing followed by composition. -/
theorem leftPairFunctor_eq : O.leftPairFunctor = leftPairs ⋙ O.compFunctor :=
  rfl

/-- Composition with the identity on the right is pairing followed by composition. -/
theorem rightPairFunctor_eq : O.rightPairFunctor = rightPairs ⋙ O.compFunctor :=
  rfl

/-- **Composition with identities on the left as a symmetric monoidal functor.** -/
abbrev leftPairBraided : O.leftPairFunctor.Braided :=
  (inferInstance : (leftPairs ⋙ O.compFunctor).Braided)

/-- **Composition with identities on the right as a symmetric monoidal functor.** -/
abbrev rightPairBraided : O.rightPairFunctor.Braided :=
  (inferInstance : (rightPairs ⋙ O.compFunctor).Braided)

/-- The comparisons on the left are those of splitting and of identity defects. -/
theorem isLeftPairComparison_μ (X Y : DefectObj) :
    letI := O.leftPairBraided
    O.IsLeftPairComparison (μ O.leftPairFunctor X Y) := by
  let := O.leftPairBraided
  refine (O.compSplitting.split_comp_μ leftPairs X Y).trans ?_
  have := isMonoidal_leftPairs_w
  have h₁ := congrArg (fun c => c.toLaxMonoidal.μ X Y)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  have h₂ := congrArg (fun c => c.toLaxMonoidal.μ X Y)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  refine congrArg O.compFunctor.map (StrictPullback.hom_ext (g := (⟨(identityComparison X.src Y.src),
      (𝟙 (DefectObj.tensor X Y)),
      comp_eqToHom_of_id (tgt_identityComparison X.src Y.src) rfl⟩ : StrictPullback.tensorPair (leftPairs.obj X)
        (leftPairs.obj Y) ⟶ leftPairs.obj (DefectObj.tensor X Y))) ?_ ?_)
  · refine ((congrArg (fun p => p ≫ _) (StrictPullback.μ_fst _ _).symm).trans h₁).trans ?_
    exact (congrArg (identityComparison X.src Y.src ≫ ·) (identityFunctor.map_id _)).trans
      (Category.comp_id _)
  · exact (congrArg (fun p => p ≫ _) (StrictPullback.μ_snd _ _).symm).trans h₂

/-- The comparisons on the right are those of splitting and of identity defects. -/
theorem isRightPairComparison_μ (X Y : DefectObj) :
    letI := O.rightPairBraided
    O.IsRightPairComparison (μ O.rightPairFunctor X Y) := by
  let := O.rightPairBraided
  refine (O.compSplitting.split_comp_μ rightPairs X Y).trans ?_
  have := isMonoidal_rightPairs_w
  have h₁ := congrArg (fun c => c.toLaxMonoidal.μ X Y)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  have h₂ := congrArg (fun c => c.toLaxMonoidal.μ X Y)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  refine congrArg O.compFunctor.map (StrictPullback.hom_ext (g := (⟨(𝟙 (DefectObj.tensor X Y)),
      (identityComparison X.tgt Y.tgt),
      comp_eqToHom_of_id rfl (src_identityComparison X.tgt Y.tgt)⟩ : StrictPullback.tensorPair (rightPairs.obj X)
        (rightPairs.obj Y) ⟶ rightPairs.obj (DefectObj.tensor X Y))) ?_ ?_)
  · exact (congrArg (fun p => p ≫ _) (StrictPullback.μ_fst _ _).symm).trans h₁
  · refine ((congrArg (fun p => p ≫ _) (StrictPullback.μ_snd _ _).symm).trans h₂).trans ?_
    exact (congrArg (identityComparison X.tgt Y.tgt ≫ ·) (identityFunctor.map_id _)).trans
      (Category.comp_id _)

omit O in
/-- The identity composed with an isomorphism of nets is the isomorphism. -/
theorem netIso_id_comp {P Q : Net} (α : NetIso P Q) : (NetIso.id P).comp α = α :=
  NetIso.ext fun _ _ => rfl

/-- The comparisons of units on the left lie over identities of nets. -/
theorem leftPair_unit :
    letI := O.leftPairBraided
    DefectHom.src (ε O.leftPairFunctor) = NetIso.id _ ∧
      DefectHom.tgt (ε O.leftPairFunctor) = NetIso.id _ := by
  let := O.leftPairBraided
  have h := O.compSplitting.split_comp_ε leftPairs
  have := isMonoidal_leftPairs_w
  have h₁ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  have h₂ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  have e₁ : (StrictPullback.unitIso.inv ≫ ε leftPairs).fst =
      ε (leftPairs ⋙ StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor) :=
    (congrArg (· ≫ (ε leftPairs).fst) StrictPullback.ε_fst.symm :)
  have e₂ : (StrictPullback.unitIso.inv ≫ ε leftPairs).snd =
      ε (leftPairs ⋙ StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor) :=
    (congrArg (· ≫ (ε leftPairs).snd) StrictPullback.ε_snd.symm :)
  refine ⟨?_, ?_⟩
  · refine (netIso_id_comp (DefectHom.src (ε O.leftPairFunctor))).symm.trans
      ((congrArg (fun t => NetIso.comp t (DefectHom.src (ε O.leftPairFunctor)))
        O.compUnit_src).symm.trans ((congrArg DefectHom.src h).trans ?_))
    exact (congrArg DefectHom.src (e₁.trans h₁) :).trans (by rfl)
  · refine (netIso_id_comp (DefectHom.tgt (ε O.leftPairFunctor))).symm.trans
      ((congrArg (fun t => NetIso.comp t (DefectHom.tgt (ε O.leftPairFunctor)))
        O.compUnit_tgt).symm.trans ((congrArg DefectHom.tgt h).trans ?_))
    exact (congrArg DefectHom.tgt (e₂.trans h₂) :).trans (by rfl)

/-- The comparisons of units on the right lie over identities of nets. -/
theorem rightPair_unit :
    letI := O.rightPairBraided
    DefectHom.src (ε O.rightPairFunctor) = NetIso.id _ ∧
      DefectHom.tgt (ε O.rightPairFunctor) = NetIso.id _ := by
  let := O.rightPairBraided
  have h := O.compSplitting.split_comp_ε rightPairs
  have := isMonoidal_rightPairs_w
  have h₁ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  have h₂ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  have e₁ : (StrictPullback.unitIso.inv ≫ ε rightPairs).fst =
      ε (rightPairs ⋙ StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor) :=
    (congrArg (· ≫ (ε rightPairs).fst) StrictPullback.ε_fst.symm :)
  have e₂ : (StrictPullback.unitIso.inv ≫ ε rightPairs).snd =
      ε (rightPairs ⋙ StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor) :=
    (congrArg (· ≫ (ε rightPairs).snd) StrictPullback.ε_snd.symm :)
  refine ⟨?_, ?_⟩
  · refine (netIso_id_comp (DefectHom.src (ε O.rightPairFunctor))).symm.trans
      ((congrArg (fun t => NetIso.comp t (DefectHom.src (ε O.rightPairFunctor)))
        O.compUnit_src).symm.trans ((congrArg DefectHom.src h).trans ?_))
    exact (congrArg DefectHom.src (e₁.trans h₁) :).trans (by rfl)
  · refine (netIso_id_comp (DefectHom.tgt (ε O.rightPairFunctor))).symm.trans
      ((congrArg (fun t => NetIso.comp t (DefectHom.tgt (ε O.rightPairFunctor)))
        O.compUnit_tgt).symm.trans ((congrArg DefectHom.tgt h).trans ?_))
    exact (congrArg DefectHom.tgt (e₂.trans h₂) :).trans (by rfl)

variable {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- **Left identity sectors are compatible with tensor products.** -/
theorem leftUnit_isTensorCompatible
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space} (hu : O.IsLeftTwist hc u) :
    letI : (O.leftTwisting hu).pairFunctor.Braided := O.leftPairBraided
    (O.leftTwisting hu).IsTensorCompatible :=
  letI : (O.leftTwisting hu).pairFunctor.Braided := O.leftPairBraided
  O.leftTwisting_isTensorCompatible hu O.isLeftPairComparison_μ O.leftPair_unit.1
    O.leftPair_unit.2

/-- **Right identity sectors are compatible with tensor products.** -/
theorem rightUnit_isTensorCompatible
    {v : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space} (hv : O.IsRightTwist hc v) :
    letI : (O.rightTwisting hv).pairFunctor.Braided := O.rightPairBraided
    (O.rightTwisting hv).IsTensorCompatible :=
  letI : (O.rightTwisting hv).pairFunctor.Braided := O.rightPairBraided
  O.rightTwisting_isTensorCompatible hv O.isRightPairComparison_μ O.rightPair_unit.1
    O.rightPair_unit.2

end Operations

end ConformalNets

end FieldTheoryResults

end
