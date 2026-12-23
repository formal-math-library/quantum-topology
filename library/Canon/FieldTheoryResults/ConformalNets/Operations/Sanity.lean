/-
Tests for the composition and identity operations on nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.FieldTheoryResults.ConformalNets.Basic.Sanity
import Canon.FieldTheoryResults.ConformalNets.Composition.Sanity
import Canon.Models.ConformalNet.ConstantFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.ConnesFusionLaws
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteVertical
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteWhiskers
import Canon.Lemmas.FurtherNotions.ConformalNets.OperationChoices
import Canon.Lemmas.FurtherNotions.ConformalNets.ScalarFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.IsDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointFusion

/-!
# Tests for the operations of the 3-category of conformal nets

* A choice of operations exists. Under any choice the composites of the trivial line are nonzero,
  the vacuum sector of the trivial defect is a line and no plane, and vertical and horizontal
  composites, whiskers among them, are vertical and horizontal fusions. The composite of two defects
  acts faithfully on the fusion of their vacuum sectors.
* Two choices agree: exactly one isomorphism compares the composites of two defects, and over these
  the vacuum sectors, vertical and horizontal composites, whiskers and identity sectors are
  isomorphic.
* For finite sets every composite is a fibre product, and the vacuum sector of a set is the set.
* An isomorphism of algebras induces exactly one map of vacuum sectors, an isometry that respects
  both actions; identities and composites induce identities and composites. So an isomorphism of
  defects induces exactly one morphism of their vacuum sectors.
* Over the exchange of the entries of `ℂ²` the induced map is the exchange of coordinates, which no
  identity induces; when the vacuum sector is not read as a bimodule, nothing is induced.
* Two maps that are linear over an isomorphism induce exactly one map of fusions, with the same
  laws. So do two morphisms of sectors that agree on the middle defect. Over an identity it is the
  fused intertwiner. On the plane multiplications by `m` and `n` fuse to the multiplication by
  `m n`. On the line the negative is no induced map.
* The associators carry `(f ⊠ g) ⊠ h` to `f ⊠ (g ⊠ h)` and satisfy the pentagon. The exchange of
  coordinates fuses with itself over the exchange of the entries, with nothing over the identity.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.OperationsTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.Constant
open FurtherNotions.PlaneFusion
open scoped InnerProductSpace ComplexOrder ComplexConjugate

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **A real example: fusions over finite nets make up a choice of operations.** -/
theorem nonempty_operations : Nonempty Operations :=
  nonempty_operations_of_isDefect fun {A B C} D E F hF => by
    obtain ⟨φ⟩ := hF
    have := D.separable BiInterval.standard
    have := E.separable BiInterval.standard
    exact isDefect_fusion A.isConformal B.isConformal C.isConformal B.isFinite φ D.isDefect
      E.isDefect

/-- **The left identity sector of the trivial line is not zero.** -/
theorem leftUnit_ne_zero :
    ∀ O : Operations, ∃ v : (O.leftUnit Line.defect).sector.space, v ≠ 0 :=
  TrivialOperations.exists_ne_zero_leftUnit

/-- **The line fused vertically with itself is not zero.** -/
theorem vertical_ne_zero : ∀ O : Operations,
    ∃ v : (O.vertical (O.vacuum Line.defect) (O.vacuum Line.defect)).sector.space, v ≠ 0 :=
  TrivialOperations.exists_ne_zero_vertical

/-- **The whiskered line is not zero.** -/
theorem whiskerRight_ne_zero : ∀ O : Operations,
    ∃ v : (O.whiskerRight (O.vacuum Line.defect) Line.defect).sector.space, v ≠ 0 :=
  TrivialOperations.exists_ne_zero_whiskerRight

/-- **The vacuum sector of the trivial defect is a line.** -/
theorem vacuum_trivialDefect_line (O : Operations)
    {v w : (O.vacuum BasicTests.trivialDefect).sector.space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ⟪v, w⟫_ℂ ≠ 0 := fun h0 => by
  let u := O.vacuumIso BasicTests.trivialDefect
  have hS : IsScalar (BasicTests.trivialDefect.net.alg BiInterval.standard).alg := isScalar
  have h1 := hS.eq_inner_smul (O.standard BasicTests.trivialDefect) (v := u.symm v)
    ((u.symm.norm_map v).trans hv) (u.symm w)
  rw [u.symm.inner_map_map, h0, zero_smul] at h1
  have h2 := (u.symm.norm_map w).trans hw
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- **The plane is not the vacuum sector of the trivial defect.** -/
theorem vacuum_trivialDefect_ne_plane (O : Operations) :
    O.vacuum BasicTests.trivialDefect ≠
      ⟨lineSector StandardForm.C2,
        inferInstanceAs (TopologicalSpace.SeparableSpace StandardForm.C2)⟩ := fun h => by
  have key : ∀ X : DefectSector BasicTests.trivialDefect BasicTests.trivialDefect,
      X = O.vacuum BasicTests.trivialDefect → ∀ v w : X.sector.space, ‖v‖ = 1 → ‖w‖ = 1 →
        ⟪v, w⟫_ℂ ≠ 0 := fun X hX => by
    subst hX
    exact fun v w => vacuum_trivialDefect_line O
  exact key _ h.symm (EuclideanSpace.single 0 1 : StandardForm.C2)
    (EuclideanSpace.single 1 1 : StandardForm.C2)
    (show ‖(EuclideanSpace.single 0 1 : StandardForm.C2)‖ = 1 by simp)
    (show ‖(EuclideanSpace.single 1 1 : StandardForm.C2)‖ = 1 by simp)
    (show ⟪(EuclideanSpace.single 0 1 : StandardForm.C2),
      (EuclideanSpace.single 1 1 : StandardForm.C2)⟫_ℂ = 0 by
      simp [EuclideanSpace.inner_single_left])

/-- **The algebras of a composite are generated by those of the two defects.** -/
theorem isGeneratedBy_comp (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
    (I : BiInterval) : ((O.comp D E).net.alg I).alg.IsGeneratedBy
      (Set.range (fun x => ((O.fusion D E).left I x).1) ∪
        Set.range fun y => ((O.fusion D E).right I y).1) :=
  (O.fusion D E).generate I

/-- **The composite of two defects acts faithfully on the fusion of their vacuum sectors.** -/
theorem injective_upper_horizontal (O : Operations) {A B C : FiniteNet} (D : Defect A B)
    (E : Defect B C) : Function.Injective
      ((O.horizontal (O.vacuum D) (O.vacuum E)).sector.upper _ BiInterval.isUpper_standard) := by
  let c := O.horizontalFusion (O.vacuum D) (O.vacuum E)
  let L := (O.horizontal (O.vacuum D) (O.vacuum E)).sector
  have hn : IsNormalMap fun z => c.iso.symm.conjStarAlgEquiv.toStarAlgHom.comp
      (L.upper _ BiInterval.isUpper_standard) z := by
    have h := (L.upper_normal _ BiInterval.isUpper_standard).compress
      (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)
      c.iso.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [c.iso.adjoint_eq_symm] at h
  have h := injective_fused_standard (O.fusion D E) B.isConformal
    (H := (O.vacuum D).sector) (K := (O.vacuum E).sector)
    ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩
    ⟨O.standard E, O.vacuumIso E, O.isBimoduleUnitary_vacuumIso E⟩ ⟨O.middle B, c.product⟩
    (Φ := c.iso.symm.conjStarAlgEquiv.toStarAlgHom.comp (L.upper _ BiInterval.isUpper_standard))
    hn (c.isHorizontalFusionUnitary.upper_first _ BiInterval.isUpper_standard)
    (c.isHorizontalFusionUnitary.upper_second _ BiInterval.isUpper_standard)
  exact fun x y hxy => h (congrArg c.iso.symm.conjStarAlgEquiv hxy)

/-- **The vertical identity is the vacuum sector.** -/
theorem isVacuum_vacuum (O : Operations) {A B : FiniteNet} (D : Defect A B) :
    (O.vacuum D).sector.IsVacuum :=
  ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩

/-- **Vertical composition is vertical fusion.** -/
theorem isVerticalFusion_vertical (O : Operations) {A B : FiniteNet} {D E F : Defect A B}
    (H : DefectSector D E) (K : DefectSector E F) :
    Sector.IsVerticalFusion H.sector K.sector (O.vertical H K).sector :=
  ⟨_, (O.verticalFusion H K).product, (O.verticalFusion H K).iso,
    (O.verticalFusion H K).isBimoduleUnitary⟩

/-- **Horizontal composition is horizontal fusion**, for any two sectors. -/
theorem isHorizontalFusion_horizontal (O : Operations) {A B C : FiniteNet} {D D' : Defect A B}
    {E E' : Defect B C} (H : DefectSector D D') (K : DefectSector E E') :
    Sector.IsHorizontalFusion (O.fusion D E) (O.fusion D' E') H.sector K.sector
      (O.horizontal H K).sector :=
  (O.horizontalFusion H K).isHorizontalFusionUnitary.isHorizontalFusion

/-- **The right whisker is horizontal fusion with a vacuum sector.** -/
theorem isHorizontalFusion_whiskerRight (O : Operations) {A B C : FiniteNet} {D D' : Defect A B}
    (H : DefectSector D D') (E : Defect B C) :
    Sector.IsHorizontalFusion (O.fusion D E) (O.fusion D' E) H.sector (O.vacuum E).sector
      (O.whiskerRight H E).sector :=
  (O.rightFusion H E).isHorizontalFusionUnitary.isHorizontalFusion

/-- **The left whisker is horizontal fusion with a vacuum sector.** -/
theorem isHorizontalFusion_whiskerLeft (O : Operations) {A B C : FiniteNet} (D : Defect A B)
    {E E' : Defect B C} (K : DefectSector E E') :
    Sector.IsHorizontalFusion (O.fusion D E) (O.fusion D E') (O.vacuum D).sector K.sector
      (O.whiskerLeft D K).sector :=
  (O.leftFusion D K).isHorizontalFusionUnitary.isHorizontalFusion

/-! ### Two choices of operations -/

section Choices

open CategoryTheory

variable (O O' : Operations) {A B C : FiniteNet}

/-- **Composites of defects do not depend on the choice**: exactly one isomorphism matches both
defects. -/
theorem existsUnique_compIso (D : Defect A B) (E : Defect B C) :
    ∃! κ, IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net) κ :=
  O.existsUnique_comparison O' D E

/-- **Vacuum sectors do not depend on the choice.** -/
theorem exists_vacuumIso (D : Defect A B) :
    ∃ e : (⟨A, B, D, D, O.vacuum D⟩ : SectorObj) ≅ ⟨A, B, D, D, O'.vacuum D⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  O.exists_vacuum_iso (isVacuum_vacuum O' D)

/-- **Vertical composites do not depend on the choice.** -/
theorem exists_verticalIso {D E F : Defect A B} (H : DefectSector D E) (K : DefectSector E F) :
    ∃ e : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ≅ ⟨A, B, D, F, O'.vertical H K⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  O.exists_vertical_iso (isVerticalFusion_vertical O' H K)

/-- **Right whiskers do not depend on the choice**, over the isomorphisms of the composites. -/
theorem exists_whiskerRightIso {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C) {κ μ}
    (hκ : IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net) κ)
    (hμ : IsFusedIso (O.fusion D' E) (O'.fusion D' E) (DefectIsoOver.id D'.net)
      (DefectIsoOver.id E.net) μ) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight H E⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.whiskerRight H E⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) :=
  Operations.exists_whiskerRight_iso H E hκ hμ

/-- **Left whiskers do not depend on the choice**, over the isomorphisms of the composites. -/
theorem exists_whiskerLeftIso (D : Defect A B) {E E' : Defect B C} (K : DefectSector E E') {κ μ}
    (hκ : IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net) κ)
    (hμ : IsFusedIso (O.fusion D E') (O'.fusion D E') (DefectIsoOver.id D.net)
      (DefectIsoOver.id E'.net) μ) :
    ∃ e : (⟨A, C, _, _, O.whiskerLeft D K⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.whiskerLeft D K⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) :=
  Operations.exists_whiskerLeft_iso D K hκ hμ

/-- **Horizontal composites do not depend on the choice**, over the isomorphisms of the composites
of defects. -/
theorem exists_horizontalIso {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
    (K : DefectSector E E') {κ μ}
    (hκ : IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net) κ)
    (hμ : IsFusedIso (O.fusion D' E') (O'.fusion D' E') (DefectIsoOver.id D'.net)
      (DefectIsoOver.id E'.net) μ) :
    ∃ e : (⟨A, C, _, _, O.horizontal H K⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.horizontal H K⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) :=
  Operations.exists_horizontal_iso (isHorizontalFusion_horizontal O H K)
    (isHorizontalFusion_horizontal O' H K)
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩ hκ hμ

/-- **Left identity sectors do not depend on the choice**, over the isomorphism of the composites. -/
theorem exists_leftUnitIso (D : Defect A B) {κ}
    (hκ : IsFusedIso (O.fusion (Defect.identity A) D) (O'.fusion (Defect.identity A) D)
      (DefectIsoOver.id (Defect.identity A).net) (DefectIsoOver.id D.net) κ) :
    ∃ e : (⟨A, B, _, _, O.leftUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.leftUnit D⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id B.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  Operations.exists_leftUnit_iso D hκ

/-- **Right identity sectors do not depend on the choice**, over the isomorphism of the
composites. -/
theorem exists_rightUnitIso (D : Defect A B) {κ}
    (hκ : IsFusedIso (O.fusion D (Defect.identity B)) (O'.fusion D (Defect.identity B))
      (DefectIsoOver.id D.net) (DefectIsoOver.id (Defect.identity B).net) κ) :
    ∃ e : (⟨A, B, _, _, O.rightUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.rightUnit D⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id B.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  Operations.exists_rightUnit_iso D hκ

end Choices

/-! ### Finite sets

The functions on a finite set over two others are a defect, and those on a set over two such sets a
sector between them. -/

section FiniteSets

open CategoryTheory FurtherNotions.ConformalNets

variable (O : Operations) {X Y Z S S' S'' T T' : Type} [DecidableEq X] [Finite X] [DecidableEq Y]
  [Finite Y] [DecidableEq Z] [Finite Z] [DecidableEq S] [Finite S] [DecidableEq S'] [Finite S']
  [DecidableEq S''] [Finite S''] [DecidableEq T] [Finite T] [DecidableEq T'] [Finite T']
  {W W' : Type} [Finite W] [Finite W']

/-- **The composite of two sets is the fibre product** over the set in the middle. -/
theorem nonempty_compIso (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    Nonempty (DefectIsoOver (NetIso.id _) (NetIso.id _) (O.comp (setDefect w k) (setDefect v l)).net
      (setDefect (fun p : {p : S × T // k p.1 = v p.2} => w p.1.1) fun p => l p.1.2).net) :=
  ⟨(exists_compIso O w k v l).choose⟩

/-- **The vacuum sector of a set is the set itself.** -/
theorem nonempty_vacuumIso (w : S → X) (k : S → Y) :
    Nonempty ((⟨_, _, _, _, O.vacuum (setDefect w k)⟩ : SectorObj) ≅
      ⟨_, _, setDefect w k, setDefect w k, setSector id id (fun _ => rfl) fun _ => rfl⟩) :=
  nonempty_vacuum_iso O w k

/-- **The vertical composite of two sets is the fibre product** over the set in the middle. -/
theorem nonempty_verticalIso {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y} {w'' : S'' → X}
    {k'' : S'' → Y} (p : W → S) (q : W → S') (hw : ∀ i, w (p i) = w' (q i))
    (hk : ∀ i, k (p i) = k' (q i)) (p' : W' → S') (q' : W' → S'')
    (hw' : ∀ i, w' (p' i) = w'' (q' i)) (hk' : ∀ i, k' (p' i) = k'' (q' i)) :
    Nonempty ((⟨_, _, _, _, O.vertical (setSector p q hw hk) (setSector p' q' hw' hk')⟩ :
      SectorObj) ≅ ⟨_, _, setDefect w k, setDefect w'' k'',
        setSector (W := {r : W × W' // q r.1 = p' r.2}) (fun r => p r.1.1) (fun r => q' r.1.2)
          (fun r => (hw r.1.1).trans ((congrArg w' r.2).trans (hw' r.1.2)))
          fun r => (hk r.1.1).trans ((congrArg k' r.2).trans (hk' r.1.2))⟩) :=
  nonempty_vertical_iso p q hw hk p' q' hw' hk' O

/-- **The horizontal composite of two sets is the fibre product** over the set of the middle net. -/
theorem nonempty_horizontalIso {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y} (p : W → S)
    (q : W → S') (hw : ∀ i, w (p i) = w' (q i)) (hk : ∀ i, k (p i) = k' (q i)) {v : T → Y}
    {l : T → Z} {v' : T' → Y} {l' : T' → Z} (p' : W' → T) (q' : W' → T')
    (hv : ∀ i, v (p' i) = v' (q' i)) (hl : ∀ i, l (p' i) = l' (q' i)) :
    Nonempty ((⟨_, _, _, _, O.horizontal (setSector p q hw hk) (setSector p' q' hv hl)⟩ :
      SectorObj) ≅ ⟨_, _, fibreDefect w k v l, fibreDefect w' k' v' l',
        setSector (W := {r : W × W' // k (p r.1) = v (p' r.2)})
          (fun r => ⟨(p r.1.1, p' r.1.2), r.2⟩)
          (fun r => ⟨(q r.1.1, q' r.1.2), (hk r.1.1).symm.trans (r.2.trans (hv r.1.2))⟩)
          (fun r => hw r.1.1) fun r => hl r.1.2⟩) :=
  nonempty_iso_of_isHorizontalFusion
    (O.horizontalFusion (setSector p q hw hk)
      (setSector p' q' hv hl)).isHorizontalFusionUnitary.isHorizontalFusion
    (isHorizontalFusion_pointSector (φ := setFusion w k v l) (ψ := setFusion w' k' v' l')
      (d₁ := fun i => setPoint w k (p i)) (e₁ := fun i => setPoint w' k' (q i))
      (d₂ := fun i => setPoint v l (p' i)) (e₂ := fun i => setPoint v' l' (q' i))
      (j := fun i => k (p i)) (j' := fun i => v (p' i))
      (p := fun r : {r : W × W' // k (p r.1) = v (p' r.2)} => r.1.1) (q := fun r => r.1.2)
      (f₁ := fun r => fibrePoint w k v l ⟨(p r.1.1, p' r.1.2), r.2⟩)
      (f₂ := fun r => fibrePoint w' k' v' l'
        ⟨(q r.1.1, q' r.1.2), (hk r.1.1).symm.trans (r.2.trans (hv r.1.2))⟩)
      isPointNet_constantPoint (fun i => congrArg constantPoint (hw i))
      (fun i => congrArg constantPoint (hk i)) (fun i => congrArg constantPoint (hv i))
      (fun i => congrArg constantPoint (hl i)) (fun _ => rfl) (fun _ => rfl)
      (isFibreProduct_subtype (fun i => k (p i)) fun i => v (p' i))
      (fun r => isFusionPoint_fibrePoint w k v l ⟨(p r.1.1, p' r.1.2), r.2⟩)
      (fun r => isFusionPoint_fibrePoint w' k' v' l'
        ⟨(q r.1.1, q' r.1.2), (hk r.1.1).symm.trans (r.2.trans (hv r.1.2))⟩)
      (fun r => congrArg constantPoint (hw r.1.1)) fun r => congrArg constantPoint (hl r.1.2))
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The whiskers of a set are fibre products**, with a set on the black side and with one on the
white side. -/
theorem nonempty_whiskerIso {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y} (p : W → S)
    (q : W → S') (hw : ∀ i, w (p i) = w' (q i)) (hk : ∀ i, k (p i) = k' (q i)) (v : T → Y)
    (l : T → Z) (u : T' → Z) (m : T' → X) :
    Nonempty ((⟨_, _, _, _, O.whiskerRight (setSector p q hw hk) (setDefect v l)⟩ : SectorObj) ≅
        ⟨_, _, _, _, rightFibre p q hw hk v l⟩) ∧
      Nonempty ((⟨_, _, _, _, O.whiskerLeft (setDefect u m) (setSector p q hw hk)⟩ : SectorObj) ≅
        ⟨_, _, _, _, leftFibre u m p q hw hk⟩) :=
  ⟨nonempty_whiskerRight_iso p q hw hk v l O, nonempty_whiskerLeft_iso u m p q hw hk O⟩

end FiniteSets

section VacuumMaps

variable {M M' M'' : VonNeumannAlgCat.{0}} {S : StandardForm M.alg} {S' : StandardForm M'.alg}
  {S'' : StandardForm M''.alg} {X : Bimodule M.alg M.alg} {X' : Bimodule M'.alg M'.alg}
  {X'' : Bimodule M''.alg M''.alg} {σ : NormalStarAlgHom M.alg M'.alg}
  {u : S.space ≃ₗᵢ[ℂ] X.space} {u' : S'.space ≃ₗᵢ[ℂ] X'.space} {u'' : S''.space ≃ₗᵢ[ℂ] X''.space}
  {T : X.space →L[ℂ] X'.space}

/-- **An isomorphism of algebras induces exactly one map of vacuum sectors.** -/
theorem existsUnique_isVacuumMap (hσ : Function.Bijective σ.toStarAlgHom)
    (hu : IsBimoduleUnitary S.toBimodule X u) (hu' : IsBimoduleUnitary S'.toBimodule X' u') :
    ∃! T, IsVacuumMap σ u u' T := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S S' σ hσ
  let T : X.space →L[ℂ] X'.space := ((u.symm.trans W).trans u').toContinuousLinearEquiv
  have hT : IsVacuumMap σ u u' T :=
    ⟨hσ, hu, hu', W, hW, fun v => congrArg (fun z => u' (W z)) (u.symm_apply_apply v)⟩
  exact ⟨T, hT, fun T' h => h.unique hT⟩

/-- **Identities and composites induce identities and composites.** -/
theorem isVacuumMap_comp (h : IsVacuumMap σ u u' T) {τ : NormalStarAlgHom M'.alg M''.alg}
    {T' : X'.space →L[ℂ] X''.space} (h' : IsVacuumMap τ u' u'' T') :
    IsVacuumMap (NormalStarAlgHom.id M.alg) u u (ContinuousLinearMap.id ℂ X.space) ∧
      IsVacuumMap (τ.comp σ) u u'' (T' ∘L T) := by
  obtain ⟨hσ, hu, hu', W, hW, hT⟩ := h
  obtain ⟨hτ, -, hu'', W', hW', hT'⟩ := h'
  exact ⟨⟨Function.bijective_id, hu, hu, _, isCanonicalUnitary_id S, fun _ => rfl⟩,
    hτ.comp hσ, hu, hu'', _, hW.trans hW', fun v => (congrArg T' (hT v)).trans (hT' (W v))⟩

/-- **An induced map is an isometry and respects both actions.** -/
theorem isVacuumMap_comm (h : IsVacuumMap σ u u' T) :
    (∀ v, ‖T v‖ = ‖v‖) ∧ (∀ x v, T (X.left x v) = X'.left (σ x) (T v)) ∧
      ∀ y v, T ((X.right y).unop v) = (X'.right (σ y)).unop (T v) := by
  obtain ⟨-, hu, hu', W, hW, hT⟩ := h
  refine ⟨fun v => ?_, fun x v => ?_, fun y v => ?_⟩ <;> obtain ⟨v, rfl⟩ := u.surjective v
  · rw [hT, u'.norm_map, W.norm_map, u.norm_map]
  · exact (congrArg T (hu.1 x v).symm).trans ((hT _).trans ((congrArg u' (hW.1 x v)).trans
      ((hu'.1 _ _).trans (congrArg (X'.left (σ x)) (hT v).symm))))
  · exact (congrArg T (hu.2 y v).symm).trans ((hT _).trans ((congrArg u' (hW.right y v)).trans
      ((hu'.2 _ _).trans (congrArg (X'.right (σ y)).unop (hT v).symm))))

/-- **An isomorphism of defects induces exactly one morphism of their vacuum sectors** over it. -/
theorem existsUnique_vacuumHom (O : Operations) {D E : DefectObj} (f : D ⟶ E) :
    ∃! k : (⟨D.src, D.tgt, D.defect, D.defect, O.vacuum D.defect⟩ : SectorObj) ⟶
        ⟨E.src, E.tgt, E.defect, E.defect, O.vacuum E.defect⟩,
      SectorObj.upperFunctor.map k = f ∧ SectorObj.lowerFunctor.map k = f ∧
        IsVacuumMap (X := (O.vacuum D.defect).sector.toBimodule)
          (X' := (O.vacuum E.defect).sector.toBimodule) (f.iso.hom BiInterval.standard)
          (O.vacuumIso D.defect) (O.vacuumIso E.defect) (SectorHom.toCLM k) := by
  obtain ⟨k, hu, hl, h⟩ := O.exists_vacuumHom f
  exact ⟨k, ⟨hu, hl, h⟩, fun k' h' => O.vacuumHom_unique h'.1 h'.2.1 hu hl h'.2.2 h⟩

/-- On the line the negative is no such map. -/
theorem not_isVacuumMap_neg :
    ¬IsVacuumMap (M := ⟨ℂ, scalar⟩) (M' := ⟨ℂ, scalar⟩) (S := standard) (S' := standard)
      (X := standard.toBimodule) (X' := standard.toBimodule) (NormalStarAlgHom.id scalar)
      (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (-ContinuousLinearMap.id ℂ ℂ) := fun h => by
  obtain ⟨W, hW, hT⟩ := h.exists_isCanonicalUnitary
  have h2 : (0 : ℂ) ≤ (show ℂ from W (show standard.space from (1 : ℂ))) :=
    (hW.2 _).1 (show (0 : ℂ) ≤ 1 from zero_le_one)
  rw [show (show ℂ from W (show standard.space from (1 : ℂ))) = -1 from
    (hT (show standard.space from (1 : ℂ))).symm] at h2
  exact absurd h2 (by norm_num [Complex.le_def])

/-- **Over the exchange of entries the induced map exchanges the coordinates**, and over the
identity it does not. -/
theorem isVacuumMap_exchange_iff (σ : NormalStarAlgHom Exchange.alg.alg Exchange.alg.alg) :
    IsVacuumMap (M := Exchange.alg) (M' := Exchange.alg) (S := Plane.diagStandard)
        (S' := Plane.diagStandard) (X := bimodule) (X' := bimodule) σ
        (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
        (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) ↔
      ∀ x, σ x = exchangeHom x := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · obtain ⟨W, hW, hT⟩ := h.exists_isCanonicalUnitary
    obtain rfl : W = exchange := LinearIsometryEquiv.ext fun v => (hT v).symm
    refine Plane.diagStandard.rep_injective (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := exchange.surjective w
    exact (hW.1 x v).symm.trans (exchange_rep x v)
  · obtain rfl : σ = exchangeHom := NormalStarAlgHom.ext h
    have hu : IsBimoduleUnitary (M := Exchange.alg) (N := Exchange.alg) bimodule bimodule
      (LinearIsometryEquiv.refl ℂ _) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨bijective_exchangeHom, hu, hu, _, CompositionTests.isCanonicalUnitary_swap, fun _ => rfl⟩

/-- The exchange of the coordinates does not read the plane as its standard bimodule, so no map is
induced from there. -/
theorem not_isVacuumMap_source (T : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsVacuumMap (M := Exchange.alg) (M' := Exchange.alg) (S := Plane.diagStandard)
      (S' := Plane.diagStandard) (X := bimodule) (X' := bimodule) (NormalStarAlgHom.id _) exchange
      (LinearIsometryEquiv.refl ℂ _) T := fun h =>
  CompositionTests.not_isBimoduleUnitary_swap h.source_isBimoduleUnitary

/-- No map is induced to there. -/
theorem not_isVacuumMap_target (T : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsVacuumMap (M := Exchange.alg) (M' := Exchange.alg) (S := Plane.diagStandard)
      (S' := Plane.diagStandard) (X := bimodule) (X' := bimodule) (NormalStarAlgHom.id _)
      (LinearIsometryEquiv.refl ℂ _) exchange T := fun h =>
  CompositionTests.not_isBimoduleUnitary_swap h.target_isBimoduleUnitary

end VacuumMaps

section FusionMaps

variable {M M' M'' N N' N'' P P' P'' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {S'' : StandardForm N''.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {X'' : Bimodule M''.alg N''.alg} {Y'' : Bimodule N''.alg P''.alg} {L L' L'' : Type}
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
  [NormedAddCommGroup L''] [InnerProductSpace ℂ L''] {σ : NormalStarAlgHom N.alg N'.alg}
  {R : RelativeTensorProduct S X Y} {U : R.toBimodule.space ≃ₗᵢ[ℂ] L}
  {R' : RelativeTensorProduct S' X' Y'} {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
  {R'' : RelativeTensorProduct S'' X'' Y''} {U'' : R''.toBimodule.space ≃ₗᵢ[ℂ] L''}
  {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space} {T : L →L[ℂ] L'}

/-- **Two maps that are linear over an isomorphism induce exactly one map of fusions.** -/
theorem existsUnique_isConnesFusionMap (hσ : Function.Bijective σ.toStarAlgHom)
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left (σ n) ∘L g) :
    ∃! T, IsConnesFusionMap σ R U R' U' f g T := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S S' σ hσ
  obtain ⟨T, hT, -⟩ := FurtherNotions.ConformalNets.existsUnique_isFusedOperator R R' hW hf hg
  refine ⟨(U'.toContinuousLinearEquiv : R'.toBimodule.space →L[ℂ] L') ∘L T ∘L
    (U.symm.toContinuousLinearEquiv : L →L[ℂ] R.toBimodule.space), ?_, fun T' h => h.unique ?_⟩ <;>
  · refine ⟨W, ?_⟩
    convert hT using 1
    refine ContinuousLinearMap.ext fun v => ?_
    show U'.symm (U' (T (U.symm (U v)))) = T v
    rw [U'.symm_apply_apply, U.symm_apply_apply]

/-- **Identities and composites induce identities and composites.** -/
theorem isConnesFusionMap_comp (h : IsConnesFusionMap σ R U R' U' f g T)
    {τ : NormalStarAlgHom N'.alg N''.alg} {f' : X'.space →L[ℂ] X''.space}
    {g' : Y'.space →L[ℂ] Y''.space} {T' : L' →L[ℂ] L''}
    (h' : IsConnesFusionMap τ R' U' R'' U'' f' g' T') :
    IsConnesFusionMap (NormalStarAlgHom.id N.alg) R U R U (ContinuousLinearMap.id ℂ _)
        (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ L) ∧
      IsConnesFusionMap (τ.comp σ) R U R'' U'' (f' ∘L f) (g' ∘L g) (T' ∘L T) :=
  ⟨isConnesFusionMap_id R U, h.comp h'⟩

/-- **Over an identity a map of vertical fusions is the fused intertwiner.** -/
theorem isFused_iff {A B : Net} {D E F : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H H' : Sector D E} {K K' : Sector E F}
    {L L' : Sector D F} (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (f : Sector.Hom H H') (g : Sector.Hom K K') (h : Sector.Hom L L') :
    c.IsFused c' f g h ↔ IsConnesFusionMap (NormalStarAlgHom.id _) c.product c.iso c'.product
      c'.iso f.toCLM g.toCLM h.toCLM := by
  refine ⟨fun e => ⟨_, e⟩, fun ⟨W, hW⟩ => ?_⟩
  obtain rfl := hW.isCanonicalUnitary.unique hW.bijective (isCanonicalUnitary_id S)
  exact hW

/-- **Two morphisms of sectors over one isomorphism of the middle defect induce exactly one morphism
of the vertical composites** over their outer isomorphisms. -/
theorem existsUnique_verticalHom (O : Operations) {A B A' B' : FiniteNet} {D E F : Defect A B}
    {D' E' F' : Defect A' B'} {H : DefectSector D E} {K : DefectSector E F}
    {H' : DefectSector D' E'} {K' : DefectSector E' F'}
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A', B', E', F', K'⟩)
    (e : SectorObj.lowerFunctor.map f = SectorObj.upperFunctor.map g) :
    ∃! k : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A', B', D', F', O.vertical H' K'⟩,
      SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map f ∧
        SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map g ∧
        IsConnesFusionMap (M := D.net.alg BiInterval.standard)
          (M' := D'.net.alg BiInterval.standard) (P := F.net.alg BiInterval.standard)
          (P' := F'.net.alg BiInterval.standard)
          ((SectorHom.upper g).hom BiInterval.standard)
          (O.verticalFusion H K).product (O.verticalFusion H K).iso
          (O.verticalFusion H' K').product (O.verticalFusion H' K').iso (SectorHom.toCLM f)
          (SectorHom.toCLM g) (SectorHom.toCLM k) := by
  obtain ⟨k, hs, ht, hu, hl, hk⟩ := O.exists_verticalHom f g (congrArg DefectHom.src e :)
    (congrArg DefectHom.tgt e :)
    fun I x => (congrArg (fun d : DefectHom ⟨A, B, E⟩ ⟨A', B', E'⟩ => d.iso.hom I x) e :)
  have hu' : SectorObj.upperFunctor.map (X := ⟨A, B, D, F, O.vertical H K⟩)
      (Y := ⟨A', B', D', F', O.vertical H' K'⟩) k = SectorObj.upperFunctor.map f :=
    DefectHom.ext hs ht hu
  have hl' : SectorObj.lowerFunctor.map (X := ⟨A, B, D, F, O.vertical H K⟩)
      (Y := ⟨A', B', D', F', O.vertical H' K'⟩) k = SectorObj.lowerFunctor.map g :=
    DefectHom.ext (hs.trans (congrArg DefectHom.src e :)) (ht.trans (congrArg DefectHom.tgt e :)) hl
  refine ⟨k, ⟨hu', hl', hk⟩, fun k' ⟨hu₁, hl₁, hk₁⟩ => ?_⟩
  have e₁ := hu₁.trans hu'.symm
  have e₂ := hl₁.trans hl'.symm
  exact SectorHom.ext (congrArg DefectHom.src e₁ :) (congrArg DefectHom.tgt e₁ :)
    (fun I x => (congrArg (fun d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩ => d.iso.hom I x) e₁ :))
    (fun I x => (congrArg (fun d : DefectHom ⟨A, B, F⟩ ⟨A', B', F'⟩ => d.iso.hom I x) e₂ :))
    (hk₁.unique hk)

/-- **On the plane the multiplications by `m` and by `n` fuse to the multiplication by `m n`**, read
through the identifications of the two fusions. -/
theorem isConnesFusionMap_plane_iff (m n : Exchange.alg.Elements)
    (U U' : Plane.Space ≃ₗᵢ[ℂ] Plane.Space) (T : Plane.Space →L[ℂ] Plane.Space) :
    IsConnesFusionMap (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
        (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _)
        product U product U' (Plane.diagStandard.rep m) (Plane.diagStandard.rep n) T ↔
      ∀ v, T (U v) = U' (Plane.diagStandard.rep (m * n) v) := by
  let K : Plane.Space →L[ℂ] Plane.Space :=
    (U'.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) ∘L
      Plane.diagStandard.rep (m * n) ∘L
        (U.symm.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space)
  have key : IsConnesFusionMap (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
      (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _)
      product U product U' (Plane.diagStandard.rep m) (Plane.diagStandard.rep n) K :=
    ⟨LinearIsometryEquiv.refl ℂ _, (congrArg (IsFusedOperator (M := Exchange.alg)
      (M' := Exchange.alg) (N := Exchange.alg) (N' := Exchange.alg) (P := Exchange.alg)
      (P' := Exchange.alg) _ product product _ _ _) (ContinuousLinearMap.ext fun v =>
        (U'.symm_apply_apply _).trans (congrArg (Plane.diagStandard.rep (m * n))
          (U.symm_apply_apply v)))).mpr (CompositionTests.isFusedOperator_plane m n)⟩
  refine ⟨fun h v => (DFunLike.congr_fun (h.unique key) (U v)).trans
    (congrArg (fun w => U' (Plane.diagStandard.rep (m * n) w)) (U.symm_apply_apply v)), fun h => ?_⟩
  have e : T = K := ContinuousLinearMap.ext fun v =>
    (congrArg T (U.apply_symm_apply v)).symm.trans (h (U.symm v))
  exact e ▸ key

/-- On the line the negative is not fused from two identities over the identity. -/
theorem not_isConnesFusionMap_neg :
    ¬IsConnesFusionMap (M := ⟨ℂ, scalar⟩) (M' := ⟨ℂ, scalar⟩) (N := ⟨ℂ, scalar⟩)
      (N' := ⟨ℂ, scalar⟩) (P := ⟨ℂ, scalar⟩) (P' := ⟨ℂ, scalar⟩) (NormalStarAlgHom.id scalar)
      (LineFusion.lineRight (ofSpace ℂ)) (LinearIsometryEquiv.refl ℂ ℂ)
      (LineFusion.lineRight (ofSpace ℂ)) (LinearIsometryEquiv.refl ℂ ℂ)
      (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ)
      (-ContinuousLinearMap.id ℂ ℂ) := fun h => by
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) (h.unique (isConnesFusionMap_id (M := ⟨ℂ, scalar⟩)
    (N := ⟨ℂ, scalar⟩) (P := ⟨ℂ, scalar⟩) _ _))
  exact absurd h1 (by norm_num)

end FusionMaps

section FusionLaws

variable {M N P Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {T : StandardForm P.alg}
  {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg}
  {XY : RelativeTensorProduct S X Y} {YZ : RelativeTensorProduct T Y Z}

/-- **Connes fusion of maps is associative**: the associator carries `(f ⊠ g) ⊠ h` to
`f ⊠ (g ⊠ h)`. -/
theorem isConnesFusionMap_associator {L : RelativeTensorProduct T XY.toBimodule Z}
    {R : RelativeTensorProduct S X YZ.toBimodule}
    {a : L.toBimodule.space →L[ℂ] R.toBimodule.space}
    (ha : ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (θ : T.boundedVectors XY.toBimodule)
      (ζ : Z.space), (∀ v, θ.1 v = XY.tmul ξ (η.1 v)) →
        a (L.tmul θ ζ) = R.tmul ξ (YZ.tmul η ζ))
    {f : X.space →L[ℂ] X.space} {g : Y.space →L[ℂ] Y.space} {h : Z.space →L[ℂ] Z.space} {fg gh l r}
    (h₁ : IsConnesFusionMap (.id N.alg) XY (.refl ℂ _) XY (.refl ℂ _) f g fg)
    (h₂ : IsConnesFusionMap (.id P.alg) YZ (.refl ℂ _) YZ (.refl ℂ _) g h gh)
    (h₃ : IsConnesFusionMap (.id P.alg) L (.refl ℂ _) L (.refl ℂ _) fg h l)
    (h₄ : IsConnesFusionMap (.id N.alg) R (.refl ℂ _) R (.refl ℂ _) f gh r) (v) :
    a (l v) = r (a v) :=
  have ha' : IsVerticalAssociator XY (.refl ℂ _) YZ (.refl ℂ _) L R a :=
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ha⟩
  FurtherNotions.ConformalNets.connesFusionMap_associator ha' ha' h₁ h₂ h₃ h₄ v

/-- **The associators of Connes fusion satisfy the pentagon**, two of them fused with identities. -/
theorem isConnesFusionMap_pentagon {O : VonNeumannAlgCat.{0}} {R : StandardForm Q.alg}
    {A : Bimodule M.alg N.alg} {B : Bimodule N.alg P.alg} {C : Bimodule P.alg Q.alg}
    {D : Bimodule Q.alg O.alg} {AB : RelativeTensorProduct S A B} {BC : RelativeTensorProduct T B C}
    {CD : RelativeTensorProduct R C D} {AB_C : RelativeTensorProduct T AB.toBimodule C}
    {A_BC : RelativeTensorProduct S A BC.toBimodule}
    {BC_D : RelativeTensorProduct R BC.toBimodule D}
    {B_CD : RelativeTensorProduct T B CD.toBimodule}
    {AB_C_D : RelativeTensorProduct R AB_C.toBimodule D}
    {A_BC_D : RelativeTensorProduct R A_BC.toBimodule D}
    {A'BC_D : RelativeTensorProduct S A BC_D.toBimodule}
    {A'B_CD : RelativeTensorProduct S A B_CD.toBimodule}
    {AB_CD : RelativeTensorProduct T AB.toBimodule CD.toBimodule} {a b a₁ a₂ a₃ aD Ab}
    (ha : IsVerticalAssociator AB (.refl ℂ _) BC (.refl ℂ _) AB_C A_BC a)
    (hb : IsVerticalAssociator BC (.refl ℂ _) CD (.refl ℂ _) BC_D B_CD b)
    (h₁ : IsVerticalAssociator A_BC (.refl ℂ _) BC_D (.refl ℂ _) A_BC_D A'BC_D a₁)
    (h₂ : IsVerticalAssociator AB_C (.refl ℂ _) CD (.refl ℂ _) AB_C_D AB_CD a₂)
    (h₃ : IsVerticalAssociator AB (.refl ℂ _) B_CD (.refl ℂ _) AB_CD A'B_CD a₃)
    (haD : IsConnesFusionMap (.id Q.alg) AB_C_D (.refl ℂ _) A_BC_D (.refl ℂ _) a (.id ℂ _) aD)
    (hAb : IsConnesFusionMap (.id N.alg) A'BC_D (.refl ℂ _) A'B_CD (.refl ℂ _) (.id ℂ _) b Ab) :
    Ab ∘L a₁ ∘L aD = a₃ ∘L a₂ :=
  FurtherNotions.ConformalNets.connesFusionMap_pentagon ha hb h₁ h₂ h₃ (fun _ => rfl) haD
    (fun _ => rfl) hAb

/-- **Over the exchange of the entries the exchange of the coordinates fuses with itself to the
exchange**, and to nothing else. -/
theorem isConnesFusionMap_exchange_iff (T : Plane.Space →L[ℂ] Plane.Space) :
    IsConnesFusionMap (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
        (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) exchangeHom product
        (.refl ℂ _) product (.refl ℂ _)
        (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space)
        (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) T ↔
      ∀ v, T v = exchange v := by
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · have e : T = exchange.toContinuousLinearEquiv :=
      h.unique ⟨_, CompositionTests.isFusedOperator_swap⟩
    exact DFunLike.congr_fun e v
  obtain rfl : T = exchange.toContinuousLinearEquiv := ContinuousLinearMap.ext h
  exact ⟨_, CompositionTests.isFusedOperator_swap⟩

/-- **A map that is not linear over the middle algebra fuses with nothing**: the exchange of the
coordinates over the identity, on either side. -/
theorem not_isConnesFusionMap_exchange (g T : Plane.Space →L[ℂ] Plane.Space) :
    (¬IsConnesFusionMap (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
        (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _)
        product (.refl ℂ _) product (.refl ℂ _)
        (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) g T) ∧
      ¬IsConnesFusionMap (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
        (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _)
        product (.refl ℂ _) product (.refl ℂ _) g
        (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) T :=
  ⟨fun ⟨_, h⟩ => not_exchange_comm
      (DFunLike.congr_fun (h.first_linear Exchange.firstElement)),
    fun ⟨_, h⟩ => not_exchange_comm
      (DFunLike.congr_fun (h.second_linear Exchange.firstElement))⟩

end FusionLaws

end FieldTheoryResults.ConformalNets.OperationsTests

end
