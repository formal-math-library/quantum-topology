/-
Tests for tensor products of nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.TensorProducts
import Canon.Lemmas.FurtherNotions.ConformalNets.CentreRank
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumProducts
import Canon.Lemmas.FurtherNotions.ConformalNets.SetProducts
import Canon.Lemmas.FurtherNotions.ConformalNets.SimpleTensors
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Sectors
import Canon.Lemmas.FurtherNotions.ConformalNets.TwoPointVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationParts
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VacuumTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Sectors

/-!
# Tests for tensor products of nets, defects and sectors

Such products exist, and any two choices of them agree up to the isomorphisms that keep both
factors, which are unique. Whatever the choice:

* the nets, defects and sectors of functions on finite sets have those of the products of the sets
  as tensor products;
* products of nets distribute over direct sums, and the numbers of summands of two nets are
  multiplied, while a direct sum adds them;
* the white and black inclusions of a product of defects are those of the two defects, and the
  product of two defects acts on the product of two sectors factor by factor;
* the product of two vacuum sectors is a vacuum sector, and for the two-point net it has dimension
  four, so it is no fusion;
* products of nets are commutative, associative and unital, each by one isomorphism that respects
  the factors, and nets, defects and sectors form symmetric monoidal categories with these products.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.TensorProductsTests

open CategoryTheory VonNeumannAlgebra ConformalNet FurtherNotions.ConformalNets GroupVonNeumann EllTwo
open BiInterval (standard)
open FurtherNotions.TwoPoints (sector)
open scoped TensorProduct

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Nets, defects and sectors have tensor products.** -/
theorem nonempty_spatialTensor : Nonempty SpatialTensor := ⟨spatialTensor⟩

variable (T : SpatialTensor)

section Choices

variable (T' : SpatialTensor)

/-- **Another choice gives isomorphic products of nets**, by exactly one isomorphism that keeps both
factors. -/
theorem existsUnique_iso_net (A B : FiniteNet) :
    ∃! e : T.net A B ≅ T'.net A B, ∀ I, IsTensorMap ((T.product₀ A B).iso I)
      ((T'.product₀ A B).iso I) (.id _) (.id _) (NetIso.hom e.hom I) := by
  obtain ⟨γ, hγ, h⟩ := existsUnique_netIso_tensor (T.product₀ A B) (T'.product₀ A B) (NetIso.id _)
    (NetIso.id _)
  exact ⟨asIso (X := T.net A B) (Y := T'.net A B) γ, hγ, fun e he => Iso.ext (h e.hom he)⟩

/-- **Another choice gives isomorphic products of defects**, by exactly one isomorphism that keeps
both factors. -/
theorem existsUnique_iso_defect (X Y : DefectObj) :
    ∃! e : T'.obj₁ X Y ≅ T.obj₁ X Y, KeepsDefects T T' X Y e.hom :=
  ⟨asIso (defectComparison T T' X Y), keepsDefects_defectComparison T T' X Y,
    fun _ he => Iso.ext he.eq⟩

/-- **Another choice gives isomorphic products of sectors**, by exactly one isomorphism that keeps
both factors. -/
theorem existsUnique_iso_sector (H K : SectorObj) :
    ∃! e : T'.obj₂ H K ≅ T.obj₂ H K, KeepsSectors T T' H K e.hom :=
  ⟨sectorComparison T T' H K, keepsSectors_sectorComparison T T' H K, fun _ he => Iso.ext he.eq⟩

end Choices

section Sets

variable {X X' Y Y' S S' : Type} [DecidableEq X] [Finite X] [DecidableEq X'] [Finite X']
  [DecidableEq Y] [Finite Y] [DecidableEq Y'] [Finite Y'] [DecidableEq S] [Finite S]
  [DecidableEq S'] [Finite S']

variable (X X') in
/-- **The product of the nets of two finite sets is the net of their product.** -/
theorem nonempty_iso_setNet : Nonempty (T.net (setNet X) (setNet X') ≅ setNet (X × X')) := by
  obtain ⟨γ, -, -⟩ := existsUnique_netIso_tensor (T.product₀ (setNet X) (setNet X'))
    (setProduct X X') (NetIso.id _) (NetIso.id _)
  exact ⟨asIso (X := T.net (setNet X) (setNet X')) (Y := setNet (X × X')) γ⟩

/-- **The product of the defects of two finite sets is the defect of their product**, over the
isomorphisms of nets that keep the factors. -/
theorem exists_iso_setDefect (w : S → X) (k : S → Y) (w' : S' → X') (k' : S' → Y') :
    ∃ e : (⟨_, _, T.defect ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩⟩ : DefectObj) ≅
        ⟨_, _, setDefect (Prod.map w w') (Prod.map k k')⟩,
      (∀ I, IsTensorMap ((T.product₀ (setNet X) (setNet X')).iso I) ((setProduct X X').iso I)
        (.id _) (.id _) (NetIso.hom e.hom.src I)) ∧
      ∀ I, IsTensorMap ((T.product₀ (setNet Y) (setNet Y')).iso I) ((setProduct Y Y').iso I)
        (.id _) (.id _) (NetIso.hom e.hom.tgt I) := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_netIso_tensor (T.product₀ (setNet X) (setNet X'))
    (setProduct X X') (NetIso.id _) (NetIso.id _)
  obtain ⟨δ, hδ, -⟩ := existsUnique_netIso_tensor (T.product₀ (setNet Y) (setNet Y'))
    (setProduct Y Y') (NetIso.id _) (NetIso.id _)
  obtain ⟨η, -, -⟩ := existsUnique_defectIso_tensor
    (T.product₁ ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩) (setDefectProduct w k w' k')
    hγ hδ (DefectIsoOver.id _) (DefectIsoOver.id _)
  let e : (⟨_, _, T.defect ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩⟩ : DefectObj) ⟶
    ⟨_, _, setDefect (Prod.map w w') (Prod.map k k')⟩ := ⟨γ, δ, η⟩
  exact ⟨asIso e, hγ, hδ⟩

variable {R R' W W' : Type} [DecidableEq R] [Finite R] [DecidableEq R'] [Finite R'] [Finite W]
  [Finite W'] {w : S → X} {k : S → Y} {v : R → X} {l : R → Y} {w' : S' → X'} {k' : S' → Y'}
  {v' : R' → X'} {l' : R' → Y'} {p : W → S} {q : W → R} {p' : W' → S'} {q' : W' → R'}

/-- **Under the inclusion of a white interval functions are composed with `S → X`.** It carries the
function `x` in the first factor of the product of the nets to `x ∘ w` in that of the defects. -/
theorem white_setDefect {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) {z x x'}
    (hz : (T.product₀ (setNet X) (setNet X')).iso K z = leftFactor _ x)
    (hx : ∀ s, SubsetNet.value s x' = SubsetNet.value (w s) x) :
    (T.product₁ ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩).iso I
      ((T.defect ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩).net.white g z) =
        leftFactor _ x' :=
  ((T.product₁ ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩).white_left g z x hz).trans
    (congrArg (leftFactor _) (isCoordinates_value.ext fun s =>
      (value_restrict _ K x s).trans (hx s).symm))

/-- **The product of the sectors of two finite sets is the sector of their product.** -/
theorem nonempty_iso_setSector (hw : ∀ i, w (p i) = v (q i)) (hk : ∀ i, k (p i) = l (q i))
    (hw' : ∀ i, w' (p' i) = v' (q' i)) (hk' : ∀ i, k' (p' i) = l' (q' i)) :
    Nonempty ((⟨_, _, _, _, T.sector ⟨_, _, _, _, setSector p q hw hk⟩
        ⟨_, _, _, _, setSector p' q' hw' hk'⟩⟩ : SectorObj) ≅
      ⟨_, _, _, _, setSector (w := Prod.map w w') (k := Prod.map k k') (w' := Prod.map v v')
        (k' := Prod.map l l') (Prod.map p p') (Prod.map q q')
        (fun r => Prod.ext (hw r.1) (hw' r.2)) fun r => Prod.ext (hk r.1) (hk' r.2)⟩) := by
  let H : SectorObj := ⟨_, _, _, _, setSector p q hw hk⟩
  let K : SectorObj := ⟨_, _, _, _, setSector p' q' hw' hk'⟩
  let L : SectorObj := ⟨_, _, _, _, setSector (w := Prod.map w w') (k := Prod.map k k')
    (w' := Prod.map v v') (k' := Prod.map l l') (Prod.map p p') (Prod.map q q')
    (fun r => Prod.ext (hw r.1) (hw' r.2)) fun r => Prod.ext (hk r.1) (hk' r.2)⟩
  let U : L.sector.sector.space ≃ₗᵢ[ℂ] HilbertTensor (GroupL2 W) (GroupL2 W') :=
    (splitting (Equiv.refl (W × W'))).symm
  obtain ⟨c, -, -, -, -, hc⟩ := exists_sectorHom_tensor (X := H) (X' := K) (X₂ := H) (X₂' := K)
    (Z := ⟨_, _, _, _, T.sector H K⟩) (Z₂ := L) (U₂ := U) (T.isTensor H K)
    (isTensor_setSector hw hk hw' hk') (𝟙 H) (𝟙 K)
  have hb : c.toCLM = ((T.space H K).trans U.symm).toLinearIsometry.toContinuousLinearMap :=
    SectorObj.operator_ext (T.space H K) fun ξ η => U.injective ((hc ξ η).trans
      ((congrArg (fun v => U (U.symm v)) ((T.space H K).apply_symm_apply _)).trans
        (U.apply_symm_apply _)).symm)
  have := SectorObj.isIso_of_bijective (H := ⟨_, _, _, _, T.sector H K⟩) (K := L) c
    (hb ▸ ((T.space H K).trans U.symm).bijective)
  exact ⟨asIso (X := (⟨_, _, _, _, T.sector H K⟩ : SectorObj)) (Y := L) c⟩

end Sets

/-- **Products of nets distribute over direct sums.** -/
theorem isDirectSum_net {m n : ℕ} {A B : FiniteNet} {A' : Fin m → FiniteNet}
    {B' : Fin n → FiniteNet} (hA : A.net.IsDirectSum fun i => (A' i).net)
    (hB : B.net.IsDirectSum fun j => (B' j).net) :
    (T.net A B).net.IsDirectSum fun l : Fin (m * n) =>
      (T.net (A' (finProdFinEquiv.symm l).1) (B' (finProdFinEquiv.symm l).2)).net :=
  isDirectSum_tensorProduct (U := fun k => (T.net (A' k.1) (B' k.2)).net) (T.product₀ A B) hA hB
    fun k => T.product₀ (A' k.1) (B' k.2)

/-- **The numbers of summands are multiplied**, while a direct sum of nets would add them. -/
theorem centreRank_net (A B : FiniteNet) :
    centreRank (T.net A B).net = centreRank A.net * centreRank B.net :=
  centreRank_tensorProduct (T.product₀ A B) A.isConformal A.isFinite B.isConformal B.isFinite

section Actions

variable (H K : SectorObj) {I : BiInterval} {ξ : H.sector.sector.space} {η : K.sector.sector.space}

/-- **The product of the upper defects acts factor by factor**: `x ⊗ y` carries `ξ ⊗ η` to
`x ξ ⊗ y η`. -/
theorem upper_sector (h : I.IsUpper) {z x y}
    (hz : (T.product₁ ⟨_, _, H.upper⟩ ⟨_, _, K.upper⟩).iso I z =
      leftFactor _ x * rightFactor _ y) :
    T.space H K ((T.sector H K).sector.upper I h z
      ((T.space H K).symm (tensorVector ξ η))) =
        tensorVector (H.sector.sector.upper I h x ξ) (K.sector.sector.upper I h y η) := by
  obtain ⟨a, b, rfl, ha, hb⟩ :=
    exists_factors ((T.product₁ ⟨_, _, H.upper⟩ ⟨_, _, K.upper⟩).bijective I) hz
  have hT := (T.isTensor H K).2.2.1 I h
  refine (congrArg (T.space H K) (DFunLike.congr_fun
    (map_mul ((T.sector H K).sector.upper I h) a b) _)).trans
    (((hT a _).1 x ha).trans ((congrArg _ ((hT b _).2 y hb)).trans ?_))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg _ (rightAmp_tensorVector _ ξ η)).trans (leftAmp_tensorVector _ _ _)

/-- **The product of the lower defects acts factor by factor** too. -/
theorem lower_sector (h : I.IsLower) {z x y}
    (hz : (T.product₁ ⟨_, _, H.lower⟩ ⟨_, _, K.lower⟩).iso I z =
      leftFactor _ x * rightFactor _ y) :
    T.space H K ((T.sector H K).sector.lower I h z
      ((T.space H K).symm (tensorVector ξ η))) =
        tensorVector (H.sector.sector.lower I h x ξ) (K.sector.sector.lower I h y η) := by
  obtain ⟨a, b, rfl, ha, hb⟩ :=
    exists_factors ((T.product₁ ⟨_, _, H.lower⟩ ⟨_, _, K.lower⟩).bijective I) hz
  have hT := (T.isTensor H K).2.2.2 I h
  refine (congrArg (T.space H K) (DFunLike.congr_fun
    (map_mul ((T.sector H K).sector.lower I h) a b) _)).trans
    (((hT a _).1 x ha).trans ((congrArg _ ((hT b _).2 y hb)).trans ?_))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg _ (rightAmp_tensorVector _ ξ η)).trans (leftAmp_tensorVector _ _ _)

end Actions

/-- **The product of two vacuum sectors is a vacuum sector.** -/
theorem isVacuum_sector {X Y : DefectObj} {H : DefectSector X.defect X.defect}
    {K : DefectSector Y.defect Y.defect} (hH : H.sector.IsVacuum) (hK : K.sector.IsVacuum) :
    (T.sector ⟨_, _, _, _, H⟩ ⟨_, _, _, _, K⟩).sector.IsVacuum := by
  obtain ⟨S₁, U₁, h₁⟩ := hH
  obtain ⟨S₂, U₂, h₂⟩ := hK
  have := X.defect.separable standard
  have := Y.defect.separable standard
  obtain ⟨S, w, hw⟩ := exists_isTensorStandard _ ((T.product₁ X Y).bijective standard) S₁ S₂
  obtain ⟨V, u, hu⟩ := exists_vacuum_identified (T.defect X Y) S
  obtain ⟨Θ, W, hW, -⟩ := exists_vacuum_tensor (T.net X.src Y.src).isConformal
    (T.net X.tgt Y.tgt).isConformal (T.defect X Y).isDefect hw h₁ h₂ hu
    (T.isTensor ⟨_, _, _, _, H⟩ ⟨_, _, _, _, K⟩)
  refine ⟨S, u.trans W, fun x v => ?_, fun y v => ?_⟩
  · refine (congrArg W (hu.1 x v)).trans ((hW _).symm.trans ?_)
    exact (DFunLike.congr_fun (Θ.comm_upper _ _ x) (u v)).trans
      (congrArg (Sector.toBimodule _ |>.left x) (hW (u v)))
  · refine (congrArg W (hu.2 y v)).trans ((hW _).symm.trans ?_)
    exact (DFunLike.congr_fun (Θ.comm_lower _ _ _) (u v)).trans
      (congrArg (Sector.toBimodule _ |>.right y).unop (hW (u v)))

/-- **The product is no fusion**: that of the vacuum sector of the two-point net with itself has
dimension four, while the fusion is the vacuum sector, of dimension two. -/
theorem finrank_sector : Module.finrank ℂ (T.sector sector sector).sector.space = 4 := by
  have := FiniteDimensional.complete ℂ (Plane.Space ⊗[ℂ] Plane.Space)
  let c : Plane.Space ⊗[ℂ] Plane.Space →ₗᵢ[ℂ] HilbertTensor Plane.Space Plane.Space :=
    UniformSpace.Completion.toComplₗᵢ
  have hc : Function.Surjective c := fun z =>
    (c.isometry.isClosedEmbedding.isClosed_range.closure_eq ▸
      UniformSpace.Completion.denseRange_coe z : z ∈ Set.range c)
  refine ((T.space sector sector).toLinearEquiv.finrank_eq.trans
    (LinearIsometryEquiv.ofSurjective c hc).toLinearEquiv.finrank_eq.symm).trans ?_
  rw [Module.finrank_tensorProduct]
  simp

end FieldTheoryResults.ConformalNets.TensorProductsTests

/-! ### The symmetric monoidal categories, and values in few words -/

namespace Supplements.TensorProductsTests

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
  FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open scoped TensorProduct

variable (T : SpatialTensor)

/-- **The product of nets is commutative**, by exactly one isomorphism exchanging the factors. -/
theorem existsUnique_iso_exchange (A B : FiniteNet) :
    ∃! e : T.net A B ≅ T.net B A, ∀ I, IsExchangeMap ((T.product₀ A B).iso I)
      ((T.product₀ B A).iso I) (NetIso.hom e.hom I) := by
  obtain ⟨γ, hγ, h⟩ := existsUnique_netIso_exchange (T.product₀ A B) (T.product₀ B A)
  exact ⟨asIso (X := T.net A B) (Y := T.net B A) γ, hγ, fun e he => Iso.ext (h e.hom he)⟩

/-- **The product of nets is associative**, by exactly one isomorphism that keeps the factors. -/
theorem existsUnique_iso_reassociation (A B C : FiniteNet) :
    ∃! e : T.net (T.net A B) C ≅ T.net A (T.net B C), ∀ I,
      IsReassociationMap ((T.product₀ A B).iso I) ((T.product₀ (T.net A B) C).iso I)
        ((T.product₀ B C).iso I) ((T.product₀ A (T.net B C)).iso I) (NetIso.hom e.hom I) := by
  obtain ⟨γ, hγ, h⟩ := existsUnique_netIso_reassociation (T.product₀ A B) (T.product₀ _ C)
    (T.product₀ B C) (T.product₀ A _)
  exact ⟨asIso (X := T.net _ C) (Y := T.net A _) γ, hγ, fun e he => Iso.ext (h e.hom he)⟩

/-- **With these products nets form a symmetric monoidal category.** -/
theorem exists_symmetricCategory_net :
    ∃ (_ : MonoidalCategory FiniteNet) (_ : SymmetricCategory FiniteNet),
      ∀ A B : FiniteNet, A ⊗ B = T.net A B :=
  ⟨T.monoidalCategory₀, T.symmetricCategory₀, fun _ _ => rfl⟩

/-- **With these products defects form a symmetric monoidal category.** -/
theorem exists_symmetricCategory_defect :
    ∃ (_ : MonoidalCategory DefectObj) (_ : SymmetricCategory DefectObj),
      ∀ X Y : DefectObj, X ⊗ Y = ⟨_, _, T.defect X Y⟩ :=
  ⟨T.monoidalCategory₁, T.symmetricCategory₁, fun _ _ => rfl⟩

/-- **With these products sectors form a symmetric monoidal category.** -/
theorem exists_symmetricCategory_sector :
    ∃ (_ : MonoidalCategory SectorObj) (_ : SymmetricCategory SectorObj),
      ∀ H K : SectorObj, H ⊗ K = ⟨_, _, _, _, T.sector H K⟩ :=
  ⟨T.monoidalCategory₂, T.symmetricCategory₂, fun _ _ => rfl⟩

/-- **The trivial net is neutral**, by exactly one isomorphism that keeps the other factor. -/
theorem existsUnique_iso_unit (A : FiniteNet) :
    ∃! e : T.net A FiniteNet.trivial ≅ A, ∀ I,
      IsRightUnitMap ((T.product₀ A FiniteNet.trivial).iso I) (NetIso.hom e.hom I) := by
  obtain ⟨γ, hγ, h⟩ := existsUnique_netIso_rightUnit (T.product₀ A FiniteNet.trivial)
  exact ⟨asIso (X := T.net A FiniteNet.trivial) (Y := A) γ, hγ, fun e he => Iso.ext (h e.hom he)⟩

/-- **Finite sets are multiplied.** Every finite set `X` has a net with the algebra `ℂ^X` on all
intervals, and the product of those of `X` and `Y` is that of `X × Y`. -/
theorem exists_functionNet :
    ∃ P : ∀ (X : Type) [DecidableEq X] [Finite X], FiniteNet,
      (∀ (X : Type) [DecidableEq X] [Finite X] I,
        Nonempty (((P X).net.alg I).Elements ≃⋆ₐ[ℂ] (X → ℂ))) ∧
      ∀ (X Y : Type) [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y],
        Nonempty (T.net (P X) (P Y) ≅ P (X × Y)) := by
  refine ⟨fun X => setNet X, fun X _ _ I => ⟨?_⟩,
    fun X Y => TensorProductsTests.nonempty_iso_setNet T X Y⟩
  exact StarAlgEquiv.ofBijective (StarAlgHom.mk (AlgHom.pi fun k => (SubsetNet.value k).toAlgHom)
    fun x => funext fun k => map_star (SubsetNet.value k) x) ⟨fun x y h => isCoordinates_value.ext
      (congrFun h), fun c => (isCoordinates_value.exists_eq c (∑ᶠ k, ‖c k‖) fun k =>
        single_le_finsum k (Set.toFinite _) fun _ => norm_nonneg _).imp fun _ => funext⟩

/-- **The product of a net with itself may be another net.** -/
theorem exists_isEmpty_iso : ∃ A : FiniteNet, IsEmpty (T.net A A ≅ A) := by
  obtain ⟨P, hP, h⟩ := exists_functionNet T
  obtain ⟨f⟩ := h Bool Bool
  let I : Interval := ⟨0, 1, one_pos⟩
  obtain ⟨a⟩ := hP (Bool × Bool) I
  obtain ⟨b⟩ := hP Bool I
  refine ⟨P Bool, ⟨fun e => ?_⟩⟩
  have g := a.symm.toAlgEquiv.toLinearEquiv.trans ((LinearEquiv.ofBijective
    ((NetIso.hom (f.symm ≪≫ e).hom I).toStarAlgHom.toAlgHom.toLinearMap)
      (NetIso.bijective (f.symm ≪≫ e).hom I)).trans b.toAlgEquiv.toLinearEquiv)
  simpa using g.finrank_eq

/-- **Dimensions of sectors are multiplied.** -/
theorem finrank_sector (H K : SectorObj) [FiniteDimensional ℂ H.sector.sector.space]
    [FiniteDimensional ℂ K.sector.sector.space] :
    Module.finrank ℂ (T.sector H K).sector.space =
      Module.finrank ℂ H.sector.sector.space * Module.finrank ℂ K.sector.sector.space := by
  let E := H.sector.sector.space ⊗[ℂ] K.sector.sector.space
  have := FiniteDimensional.complete ℂ E
  let c : E →ₗᵢ[ℂ] HilbertTensor H.sector.sector.space K.sector.sector.space :=
    UniformSpace.Completion.toComplₗᵢ
  have hc : Function.Surjective c := fun z =>
    (c.isometry.isClosedEmbedding.isClosed_range.closure_eq ▸
      UniformSpace.Completion.denseRange_coe z : z ∈ Set.range c)
  exact ((T.space H K).toLinearEquiv.finrank_eq.trans
    (LinearIsometryEquiv.ofSurjective c hc).toLinearEquiv.finrank_eq.symm).trans
      (Module.finrank_tensorProduct ..)

/-- The elements of the algebra of a defect on an interval. -/
abbrev Alg (X : DefectObj) (I : BiInterval) : Type := (X.defect.net.alg I).Elements

/-- The product of two defects as a defect. -/
abbrev product (X Y : DefectObj) : DefectObj := ⟨_, _, T.defect X Y⟩

/-- `z` is the element `x ⊗ y` of the product of two defects. -/
def IsSimple {X Y : DefectObj} {I : BiInterval} (z : Alg (product T X Y) I) (x : Alg X I)
    (y : Alg Y I) : Prop :=
  (T.product₁ X Y).iso I z = leftFactor _ x * rightFactor _ y

variable {H K : SectorObj} {I : BiInterval}

/-- **Above, `x ⊗ y` carries `ξ ⊗ η` to `x ξ ⊗ y η`.** -/
theorem upper_tensor (h : I.IsUpper)
    {z : Alg (product T (SectorObj.upperFunctor.obj H) (SectorObj.upperFunctor.obj K)) I} {x y}
    (hz : IsSimple T z x y) (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    T.space H K ((T.sector H K).sector.upper I h z ((T.space H K).symm (tensorVector ξ η))) =
      tensorVector (H.sector.sector.upper I h x ξ) (K.sector.sector.upper I h y η) :=
  TensorProductsTests.upper_sector T H K h hz

/-- **Below, `x ⊗ y` carries `ξ ⊗ η` to `x ξ ⊗ y η`.** -/
theorem lower_tensor (h : I.IsLower)
    {z : Alg (product T (SectorObj.lowerFunctor.obj H) (SectorObj.lowerFunctor.obj K)) I} {x y}
    (hz : IsSimple T z x y) (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    T.space H K ((T.sector H K).sector.lower I h z ((T.space H K).symm (tensorVector ξ η))) =
      tensorVector (H.sector.sector.lower I h x ξ) (K.sector.sector.lower I h y η) :=
  TensorProductsTests.lower_sector T H K h hz

end Supplements.TensorProductsTests

end
