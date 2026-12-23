/-
Comparisons of identity sectors on twisted vacuum sectors and whiskers over identities of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs

/-!
# Identity sectors of tensor products on vectors

The comparison of twisted standard spaces carries a tensor product of two twisted vectors to the
twist of the comparison of their vacuum vectors, and a whisker of a morphism over the identity of
the middle net changes only the factor of the morphism.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.comparison_vacuumTwist`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.comparison_map_vacuumTwist`: the comparison.
* `FieldTheoryResults.ConformalNets.SectorObj.tensorMap_apply_map`: tensor products of morphisms.
* `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_tmul`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_tmul`: the whiskers.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The tensor product of two morphisms of sectors on any vector. -/
theorem SectorObj.tensorMap_apply_map {H K H' K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K')
    (v : (SectorObj.tensor H K).sector.sector.space) :
    (SectorObj.tensorMap f g).toCLM v =
      (SectorObj.space H' K').symm (map f.toCLM g.toCLM (SectorObj.space H K v)) := by
  have h : (SectorObj.tensorMap f g).toCLM ∘L
      (SectorObj.space H K).symm.toLinearIsometry.toContinuousLinearMap =
      (SectorObj.space H' K').symm.toLinearIsometry.toContinuousLinearMap ∘L
        map f.toCLM g.toCLM :=
    HilbertTensor.ext fun x y => (SectorObj.tensorMap_apply f g x y).trans
      (congrArg (SectorObj.space H' K').symm (map_tensorVector _ _ _ _).symm)
  exact (congrArg (SectorObj.tensorMap f g).toCLM
    ((SectorObj.space H K).symm_apply_apply v).symm).trans (DFunLike.congr_fun h _)

namespace Operations

variable {O : Operations}

/-- The comparison of twisted standard spaces on tensor products of twisted vacuum vectors. -/
theorem Twisting.comparison_vacuumTwist {T : O.Twisting} [T.pairFunctor.Braided]
    (hT : T.IsTensorCompatible) (X Y : DefectObj) (x : (O.vacuum X.defect).sector.space)
    (y : (O.vacuum Y.defect).sector.space) :
    (Twisting.comparison hT X Y).toCLM ((SectorObj.space (T.functor.obj X) (T.functor.obj Y)).symm
        (tensorVector ((O.vacuumIso X.defect).symm.trans (T.twist X.defect) x)
          ((O.vacuumIso Y.defect).symm.trans (T.twist Y.defect) y))) =
      (O.vacuumIso (DefectObj.tensor X Y).defect).symm.trans
        (T.twist (DefectObj.tensor X Y).defect)
        ((O.vacuumTensorSpace X Y).symm (tensorVector x y)) := by
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective x
  obtain ⟨b, rfl⟩ := (O.vacuumIso Y.defect).surjective y
  let t := (O.tensorStandardIso X Y).symm (tensorVector a b)
  have e : (O.vacuumTensorSpace X Y).symm
      (tensorVector (O.vacuumIso X.defect a) (O.vacuumIso Y.defect b)) =
      O.vacuumIso (DefectObj.tensor X Y).defect t :=
    (O.vacuumTensorSpace_symm X Y _).trans (O.vacuumComparison_apply a b)
  refine Eq.trans ?_ (congrArg (T.twist (DefectObj.tensor X Y).defect)
    ((congrArg (O.vacuumIso (DefectObj.tensor X Y).defect).symm e).trans
      ((O.vacuumIso (DefectObj.tensor X Y).defect).symm_apply_apply t))).symm
  refine Eq.trans ?_ ((Twisting.isTwistHom_comparison hT X Y).2.2 (isCanonicalUnitary_id _) t)
  have h₅ := tensorTwist_apply (O := O) (D := X.defect) (D' := Y.defect) (H := T.functor.obj X)
    (K := T.functor.obj Y) (T.twist X.defect) (T.twist Y.defect) a b
  refine congrArg (Twisting.comparison hT X Y).toCLM ?_
  exact (congrArg₂ (fun s r => (SectorObj.space (T.functor.obj X) (T.functor.obj Y)).symm
      (tensorVector s r))
    (congrArg (T.twist X.defect) ((O.vacuumIso X.defect).symm_apply_apply a))
    (congrArg (T.twist Y.defect) ((O.vacuumIso Y.defect).symm_apply_apply b))).trans h₅.symm

/-- The comparison of twisted standard spaces on the tensor product of two twisted vectors. -/
theorem Twisting.comparison_map_vacuumTwist {T : O.Twisting} [T.pairFunctor.Braided]
    (hT : T.IsTensorCompatible) (X Y : DefectObj)
    {a : (O.vacuum X.defect).sector.space →L[ℂ] (T.functor.obj X).sector.sector.space}
    {b : (O.vacuum Y.defect).sector.space →L[ℂ] (T.functor.obj Y).sector.sector.space}
    (ha : ∀ x, a x = (O.vacuumIso X.defect).symm.trans (T.twist X.defect) x)
    (hb : ∀ y, b y = (O.vacuumIso Y.defect).symm.trans (T.twist Y.defect) y)
    (z : HilbertTensor (O.vacuum X.defect).sector.space (O.vacuum Y.defect).sector.space) :
    (Twisting.comparison hT X Y).toCLM
        ((SectorObj.space (T.functor.obj X) (T.functor.obj Y)).symm (map a b z)) =
      (O.vacuumIso (DefectObj.tensor X Y).defect).symm.trans
        (T.twist (DefectObj.tensor X Y).defect) ((O.vacuumTensorSpace X Y).symm z) := by
  let bT := (O.vacuumIso (DefectObj.tensor X Y).defect).symm.trans
    (T.twist (DefectObj.tensor X Y).defect)
  have h : (Twisting.comparison hT X Y).toCLM ∘L
      (SectorObj.space (T.functor.obj X)
        (T.functor.obj Y)).symm.toLinearIsometry.toContinuousLinearMap ∘L map a b =
      bT.toLinearIsometry.toContinuousLinearMap ∘L
        (O.vacuumTensorSpace X Y).symm.toLinearIsometry.toContinuousLinearMap :=
    HilbertTensor.ext fun x y => (congrArg (fun t => (Twisting.comparison hT X Y).toCLM
      ((SectorObj.space (T.functor.obj X) (T.functor.obj Y)).symm t))
        ((map_tensorVector _ _ _ _).trans (congrArg₂ tensorVector (ha x) (hb y)))).trans
      (Twisting.comparison_vacuumTwist hT X Y x y)
  exact DFunLike.congr_fun h z

/-- A right whisker over the identity of the middle net changes only the sector. -/
theorem whiskerRightMap_tmul {A A' B : FiniteNet} {D D₂ : Defect A B} {D' D₂' : Defect A' B}
    {H : DefectSector D D₂} {H' : DefectSector D' D₂'} {C : FiniteNet} {E : Defect B C}
    (f : (⟨A, B, D, D₂, H⟩ : SectorObj) ⟶ ⟨A', B, D', D₂', H'⟩) (hf : f.tgt = 𝟙 B) (w)
    (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
    (ξ' : (O.middle B).boundedVectors H'.sector.firstBimodule)
    (η : (O.vacuum E).sector.space) (h : ∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) :
    (O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B, D', D₂', H'⟩) (Y := ⟨B, C, E⟩)
        (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w).toCLM
        ((O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ η)) =
      (O.rightFusion H' E).iso ((O.rightFusion H' E).product.tmul ξ' η) := by
  let Yo : DefectObj := ⟨B, C, E⟩
  have hg : castHom (Y := Yo) (Y' := Yo) rfl rfl f.tgt (𝟙 Yo) w = 𝟙 (castObj (Y := Yo) rfl) := by
    obtain ⟨_, t, _, _, _, _, _, _, _⟩ := f
    obtain rfl : t = 𝟙 B := hf
    exact castHom_id (Y := Yo) rfl w
  have hv : O.vacuumFunctor.map (castHom (Y := Yo) (Y' := Yo) rfl rfl f.tgt (𝟙 Yo) w) =
      𝟙 (O.vacuumFunctor.obj Yo) :=
    (congrArg O.vacuumFunctor.map hg).trans (O.vacuumFunctor.map_id _)
  have hk : IsHorizontalValue (O.rightFusion H E) (O.rightFusion H' E) f
      (𝟙 (O.vacuumFunctor.obj Yo))
      (O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B, D', D₂', H'⟩) (Y := Yo)
        (Y' := Yo) rfl rfl f (𝟙 _) w).toCLM :=
    (congrArg (fun v : O.vacuumFunctor.obj Yo ⟶ O.vacuumFunctor.obj Yo =>
      IsHorizontalValue (O.rightFusion H E) (O.rightFusion H' E) f v
      (O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B, D', D₂', H'⟩) (Y := Yo)
        (Y' := Yo) rfl rfl f (𝟙 _) w).toCLM) hv).mp
      (O.isRightWhiskerValue_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩)
        (H' := ⟨A', B, D', D₂', H'⟩) (Y := Yo) (Y' := Yo) rfl rfl f (𝟙 _) w)
  obtain ⟨W, hT⟩ := hk
  obtain rfl :=
    hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id (O.middle B))
  exact (O.rightFusion H' E).iso.symm.injective ((hT.map_tmul ξ ξ' η h).trans
    ((O.rightFusion H' E).iso.symm_apply_apply _).symm)

/-- A left whisker over the identity of the middle net changes only the sector. -/
theorem whiskerLeftMap_tmul {A B C C' : FiniteNet} {D : Defect A B} {E E₂ : Defect B C}
    {E' E₂' : Defect B C'} {H : DefectSector E E₂} {H' : DefectSector E' E₂'}
    (f : (⟨B, C, E, E₂, H⟩ : SectorObj) ⟶ ⟨B, C', E', E₂', H'⟩) (hf : f.src = 𝟙 B) (w)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule) (η : H.sector.space) :
    (O.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) (H := ⟨B, C, E, E₂, H⟩)
        (H' := ⟨B, C', E', E₂', H'⟩) rfl rfl (𝟙 _) f w).toCLM
        ((O.leftFusion D H).iso ((O.leftFusion D H).product.tmul ξ η)) =
      (O.leftFusion D H').iso ((O.leftFusion D H').product.tmul ξ (f.toCLM η)) := by
  let Xo : DefectObj := ⟨A, B, D⟩
  have hk := O.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo)
    (H := ⟨B, C, E, E₂, H⟩) (H' := ⟨B, C', E', E₂', H'⟩) rfl rfl (𝟙 _) f w
  dsimp only [IsLeftWhiskerValue] at hk
  rw [castSectorHom_eq_self (H := ⟨B, C, E, E₂, H⟩) (H' := ⟨B, C', E', E₂', H'⟩)
    (DefectHom.tgt (𝟙 Xo)) f w, CategoryTheory.Functor.map_id] at hk
  obtain ⟨W, hT⟩ := hk
  obtain ⟨s, _, _, _, _, _, _, _, _⟩ := f
  obtain rfl : s = 𝟙 B := hf
  obtain rfl :=
    hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id (O.middle B))
  exact (O.leftFusion D H').iso.symm.injective ((hT.map_tmul ξ ξ η fun _ => rfl).trans
    ((O.leftFusion D H').iso.symm_apply_apply _).symm)

end Operations

end FieldTheoryResults.ConformalNets
