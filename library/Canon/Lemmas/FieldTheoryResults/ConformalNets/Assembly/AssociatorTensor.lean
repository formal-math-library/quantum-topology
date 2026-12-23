/-
The associators of composable cells and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Split

/-!
# The associator of composable defects is monoidal

The associator of three tensor products of composable defects is the tensor product of the
associators, read through the comparisons of composites of tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_tensor`: this compatibility.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open DefectObj (tensor tensorProduct tensorMap)

namespace Operations

variable (O : Operations)

/-- The associator matches the maps of each of the three defects. -/
theorem compAssocIso_hom_apply {A B C N : FiniteNet} (D : Defect A B) (E : Defect B C)
    (G : Defect C N) :
    let X : DefectObj := ⟨A, B, D⟩
    let Y : DefectObj := ⟨B, C, E⟩
    let Z : DefectObj := ⟨C, N, G⟩
    ∀ I, (∀ x, (DefectHom.iso (O.compAssocIso X Y Z rfl rfl).hom).hom I
        ((O.compFusion (O.compObj X Y rfl) Z rfl).left I
          ((O.compFusion X Y rfl).left I.leftPart x)) =
          (O.compFusion X (O.compObj Y Z rfl) rfl).left I x) ∧
      (∀ x, (DefectHom.iso (O.compAssocIso X Y Z rfl rfl).hom).hom I
        ((O.compFusion (O.compObj X Y rfl) Z rfl).left I
          ((O.compFusion X Y rfl).right I.leftPart x)) =
          (O.compFusion X (O.compObj Y Z rfl) rfl).right I
            ((O.compFusion Y Z rfl).left I.rightPart x)) ∧
      ∀ x, (DefectHom.iso (O.compAssocIso X Y Z rfl rfl).hom).hom I
        ((O.compFusion (O.compObj X Y rfl) Z rfl).right I x) =
          (O.compFusion X (O.compObj Y Z rfl) rfl).right I
            ((O.compFusion Y Z rfl).right I.rightPart x) :=
  (O.exists_compAssociator D E G).choose_spec

/-- **The associator of composable defects is monoidal**: on tensor products it is the tensor
product of the associators. -/
theorem compAssocIso_tensor {X Y Z X' Y' Z' : DefectObj} (e₁ : X.tgt = Y.src)
    (e₂ : Y.tgt = Z.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src)
    (w : (𝟙 (tensor X X') : tensor X X' ⟶ tensor X X').tgt ≫
        eqToHom (tensor_composable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁') =
      eqToHom (tensor_composable e₁ e₁') ≫ (O.splitTensor e₂ e₂').src)
    (w' : (O.splitTensor e₁ e₁').tgt ≫ eqToHom (tensor_composable e₂ e₂') =
      eqToHom (tensor_composable e₂ e₂') ≫
        (𝟙 (tensor Z Z') : tensor Z Z' ⟶ tensor Z Z').src) :
    (O.compAssocIso (tensor X X') (tensor Y Y') (tensor Z Z') (tensor_composable e₁ e₁')
          (tensor_composable e₂ e₂')).hom ≫
        O.compMap (Y := O.compObj (tensor Y Y') (tensor Z Z') (tensor_composable e₂ e₂'))
          (Y' := tensor (O.compObj Y Z e₂) (O.compObj Y' Z' e₂')) (tensor_composable e₁ e₁')
          (tensor_composable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁')
          (𝟙 (tensor X X')) (O.splitTensor e₂ e₂') w ≫
          O.splitTensor (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' =
      O.compMap (X := O.compObj (tensor X X') (tensor Y Y') (tensor_composable e₁ e₁'))
          (X' := tensor (O.compObj X Y e₁) (O.compObj X' Y' e₁')) (tensor_composable e₂ e₂')
          (tensor_composable (X := O.compObj X Y e₁) (X' := O.compObj X' Y' e₁') e₂ e₂')
          (O.splitTensor e₁ e₁') (𝟙 (tensor Z Z')) w' ≫
        O.splitTensor (X := O.compObj X Y e₁) (X' := O.compObj X' Y' e₁') e₂ e₂' ≫
          tensorMap (O.compAssocIso X Y Z e₁ e₂).hom (O.compAssocIso X' Y' Z' e₁' e₂').hom := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁; cases e₂; cases e₁'; cases e₂'
  let X : DefectObj := ⟨A, B, D⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Z : DefectObj := ⟨C, N, G⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let Z' : DefectObj := ⟨C', N', G'⟩
  let XY := O.compObj X Y rfl
  let XY' := O.compObj X' Y' rfl
  let YZ := O.compObj Y Z rfl
  let YZ' := O.compObj Y' Z' rfl
  refine DefectHom.ext ?_ ?_ fun I z => ?_
  · show (NetIso.id (FiniteNet.tensor A A').net).comp ((NetIso.id _).comp
        (O.splitTensor (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl).src) =
      (O.splitTensor (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl).src.comp
        ((O.splitTensor (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl).src.comp
          (FiniteNet.tensorMap (𝟙 A) (𝟙 A')))
    rw [O.splitTensor_src (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl,
      O.splitTensor_src (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl,
      O.splitTensor_src (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl]
    erw [FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  · show (NetIso.id (FiniteNet.tensor N N').net).comp
        ((O.splitTensor (X := Y) (X' := Y') (Y := Z) (Y' := Z') rfl rfl).tgt.comp
        (O.splitTensor (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl).tgt) =
      (NetIso.id (FiniteNet.tensor N N').net).comp
        ((O.splitTensor (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl).tgt.comp
          (FiniteNet.tensorMap (𝟙 N) (𝟙 N')))
    rw [O.splitTensor_tgt (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl,
      O.splitTensor_tgt (X := Y) (X' := Y') (Y := Z) (Y' := Z') rfl rfl,
      O.splitTensor_tgt (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl]
    erw [FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  let α₀ := O.compAssocIso (tensor X X') (tensor Y Y') (tensor Z Z') rfl rfl
  let α := O.compAssocIso X Y Z rfl rfl
  let α' := O.compAssocIso X' Y' Z' rfl rfl
  let a₀ := O.compFusion (O.compObj (tensor X X') (tensor Y Y') rfl) (tensor Z Z') rfl
  let φ₀ := O.compFusion (tensor X X') (tensor Y Y') rfl
  let s₁₂ := O.splitTensor (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl
  let s₂₃ := O.splitTensor (X := Y) (X' := Y') (Y := Z) (Y' := Z') rfl rfl
  let sl := O.splitTensor (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl
  let sr := O.splitTensor (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl
  have h₀ := O.compAssocIso_hom_apply (tensor X X').defect (tensor Y Y').defect
    (tensor Z Z').defect I
  have h := O.compAssocIso_hom_apply D E G I
  have h' := O.compAssocIso_hom_apply D' E' G' I
  have hR := O.isFusedIso_compMap (X := tensor X X')
    (Y := O.compObj (tensor Y Y') (tensor Z Z') rfl) (X' := tensor X X') (Y' := tensor YZ YZ')
    rfl rfl (𝟙 (tensor X X')) s₂₃ w I
  have hL := O.isFusedIso_compMap (X := O.compObj (tensor X X') (tensor Y Y') rfl)
    (Y := tensor Z Z') (X' := tensor XY XY') (Y' := tensor Z Z') rfl rfl s₁₂ (𝟙 (tensor Z Z'))
    w' I
  have k₁₂ := O.isTensorMap_splitTensor (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl I.leftPart
  have k₂₃ := O.isTensorMap_splitTensor (X := Y) (X' := Y') (Y := Z) (Y' := Z') rfl rfl I.rightPart
  have kl := O.isTensorMap_splitTensor (X := XY) (X' := XY') (Y := Z) (Y' := Z') rfl rfl I
  have kr := O.isTensorMap_splitTensor (X := X) (X' := X') (Y := YZ) (Y' := YZ') rfl rfl I
  have ht := DefectObj.isTensorMap_tensorMap α.hom α'.hom I
  let T := tensor (O.compObj X YZ rfl) (O.compObj X' YZ' rfl)
  let U := tensorProduct (O.compObj X YZ rfl) (O.compObj X' YZ' rfl)
  let g : NormalStarAlgHom _ (T.defect.net.alg I).alg :=
    (sr.iso.hom I).comp (((O.compMap (X := tensor X X')
      (Y := O.compObj (tensor Y Y') (tensor Z Z') rfl) (X' := tensor X X')
      (Y' := tensor YZ YZ') rfl rfl (𝟙 (tensor X X')) s₂₃ w).iso.hom I).comp (α₀.hom.iso.hom I))
  let g' : NormalStarAlgHom _ (T.defect.net.alg I).alg :=
    ((DefectObj.tensorMap α.hom α'.hom).iso.hom I).comp ((sl.iso.hom I).comp
      ((O.compMap (X := O.compObj (tensor X X') (tensor Y Y') rfl) (Y := tensor Z Z')
        (X' := tensor XY XY') (Y' := tensor Z Z') rfl rfl s₁₂ (𝟙 (tensor Z Z')) w').iso.hom I))
  have hRr : ∀ y, (O.compMap (X := tensor X X') (Y := O.compObj (tensor Y Y') (tensor Z Z') rfl)
      (X' := tensor X X') (Y' := tensor YZ YZ') rfl rfl (𝟙 (tensor X X')) s₂₃ w).iso.hom I
        ((O.compFusion (tensor X X') (O.compObj (tensor Y Y') (tensor Z Z') rfl) rfl).right I y) =
      (O.compFusion (tensor X X') (tensor YZ YZ') rfl).right I (s₂₃.iso.hom I.rightPart y) := hR.2
  have hLr : ∀ y, (O.compMap (X := O.compObj (tensor X X') (tensor Y Y') rfl) (Y := tensor Z Z')
      (X' := tensor XY XY') (Y' := tensor Z Z') rfl rfl s₁₂ (𝟙 (tensor Z Z')) w').iso.hom I
        ((O.compFusion (O.compObj (tensor X X') (tensor Y Y') rfl) (tensor Z Z') rfl).right I y) =
      (O.compFusion (tensor XY XY') (tensor Z Z') rfl).right I y := hL.2
  have krr : IsTensorMap ((tensorProduct YZ YZ').iso I.rightPart)
      ((tensorProduct (O.compObj X YZ rfl) (O.compObj X' YZ' rfl)).iso I)
      ((O.compFusion X YZ rfl).right I) ((O.compFusion X' YZ' rfl).right I)
      ((sr.iso.hom I).comp ((O.compFusion (tensor X X') (tensor YZ YZ') rfl).right I)) := kr.2
  have klr : IsTensorMap ((tensorProduct Z Z').iso I.rightPart)
      ((tensorProduct (O.compObj XY Z rfl) (O.compObj XY' Z' rfl)).iso I)
      ((O.compFusion XY Z rfl).right I) ((O.compFusion XY' Z' rfl).right I)
      ((sl.iso.hom I).comp ((O.compFusion (tensor XY XY') (tensor Z Z') rfl).right I)) := kl.2
  have k₁₂r : IsTensorMap ((tensorProduct Y Y').iso I.leftPart.rightPart)
      ((tensorProduct XY XY').iso I.leftPart)
      ((O.compFusion X Y rfl).right I.leftPart) ((O.compFusion X' Y' rfl).right I.leftPart)
      ((s₁₂.iso.hom I.leftPart).comp
        ((O.compFusion (tensor X X') (tensor Y Y') rfl).right I.leftPart)) := k₁₂.2
  have k₂₃r : IsTensorMap ((tensorProduct Z Z').iso I.rightPart.rightPart)
      ((tensorProduct YZ YZ').iso I.rightPart)
      ((O.compFusion Y Z rfl).right I.rightPart) ((O.compFusion Y' Z' rfl).right I.rightPart)
      ((s₂₃.iso.hom I.rightPart).comp
        ((O.compFusion (tensor Y Y') (tensor Z Z') rfl).right I.rightPart)) := k₂₃.2
  let b := O.compFusion X YZ rfl
  let b' := O.compFusion X' YZ' rfl
  refine congr_elements z ((leftBracket φ₀ a₀).hom_ext
    (g := g) (g' := g') (fun x => ?_) (fun x => ?_) fun x => ?_)
  · -- on the first defect
    refine congr_elements x (IsTensorMap.hom_eq
      (e := (tensorProduct X X').iso I.leftPart) (e' := U.iso I)
      ((tensorProduct X X').bijective _) (U.bijective I) (ρ := b.left I) (θ := b'.left I)
      (Φ := g.comp ((leftBracket φ₀ a₀).left I)) (Ψ := g'.comp ((leftBracket φ₀ a₀).left I))
      ?_ ?_)
    · have key : ∀ q, g ((leftBracket φ₀ a₀).left I q) = sr.iso.hom I
          ((O.compFusion (tensor X X') (tensor YZ YZ') rfl).left I q) := fun q =>
        congrArg (sr.iso.hom I) ((congrArg _ (h₀.1 q)).trans (hR.1 q))
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans (kr.1.1 q y hq),
        fun q y hq => (congrArg (U.iso I) (key q)).trans (kr.1.2 q y hq), (tensorProduct X X').bijective _,
          U.bijective I⟩
    · have key : ∀ q, g' ((leftBracket φ₀ a₀).left I q) = (DefectObj.tensorMap
          α.hom α'.hom).iso.hom I (sl.iso.hom I
            ((O.compFusion (tensor XY XY') (tensor Z Z') rfl).left I
              (s₁₂.iso.hom I.leftPart (φ₀.left I.leftPart q)))) := fun q =>
        congrArg (fun v => (DefectObj.tensorMap α.hom α'.hom).iso.hom I (sl.iso.hom I v)) (hL.1 _)
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.1 _ _ (kl.1.1 _ _
          (k₁₂.1.1 q y hq))).trans (congrArg (leftFactor _) (h.1 y))),
        fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.2 _ _ (kl.1.2 _ _
          (k₁₂.1.2 q y hq))).trans (congrArg (rightFactor _) (h'.1 y))), (tensorProduct X X').bijective _,
          U.bijective I⟩
  · -- on the middle one
    refine congr_elements x (IsTensorMap.hom_eq
      (e := (tensorProduct Y Y').iso I.leftPart.rightPart) (e' := U.iso I)
      ((tensorProduct Y Y').bijective _) (U.bijective I)
      (ρ := (b.right I).comp ((O.compFusion Y Z rfl).left I.rightPart))
      (θ := (b'.right I).comp ((O.compFusion Y' Z' rfl).left I.rightPart))
      (Φ := g.comp ((leftBracket φ₀ a₀).middle I)) (Ψ := g'.comp ((leftBracket φ₀ a₀).middle I))
      ?_ ?_)
    · have key : ∀ q, g ((leftBracket φ₀ a₀).middle I q) = sr.iso.hom I
          ((O.compFusion (tensor X X') (tensor YZ YZ') rfl).right I (s₂₃.iso.hom I.rightPart
            ((O.compFusion (tensor Y Y') (tensor Z Z') rfl).left I.rightPart q))) := fun q =>
        congrArg (sr.iso.hom I) ((congrArg _ (h₀.2.1 q)).trans (hRr _))
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans (krr.1 _ _ (k₂₃.1.1 q y hq)),
        fun q y hq => (congrArg (U.iso I) (key q)).trans (krr.2 _ _ (k₂₃.1.2 q y hq)), (tensorProduct Y Y').bijective _,
          U.bijective I⟩
    · have key : ∀ q, g' ((leftBracket φ₀ a₀).middle I q) = (DefectObj.tensorMap
          α.hom α'.hom).iso.hom I (sl.iso.hom I
            ((O.compFusion (tensor XY XY') (tensor Z Z') rfl).left I
              (s₁₂.iso.hom I.leftPart (φ₀.right I.leftPart q)))) := fun q =>
        congrArg (fun v => (DefectObj.tensorMap α.hom α'.hom).iso.hom I (sl.iso.hom I v)) (hL.1 _)
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.1 _ _ (kl.1.1 _ _
          (k₁₂r.1 q y hq))).trans (congrArg (leftFactor _) (h.2.1 y))),
        fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.2 _ _ (kl.1.2 _ _
          (k₁₂r.2 q y hq))).trans (congrArg (rightFactor _) (h'.2.1 y))), (tensorProduct Y Y').bijective _,
          U.bijective I⟩
  · -- on the last one
    refine congr_elements x (IsTensorMap.hom_eq
      (e := (tensorProduct Z Z').iso I.rightPart) (e' := U.iso I)
      ((tensorProduct Z Z').bijective _) (U.bijective I)
      (ρ := (b.right I).comp ((O.compFusion Y Z rfl).right I.rightPart))
      (θ := (b'.right I).comp ((O.compFusion Y' Z' rfl).right I.rightPart))
      (Φ := g.comp ((leftBracket φ₀ a₀).right I)) (Ψ := g'.comp ((leftBracket φ₀ a₀).right I))
      ?_ ?_)
    · have key : ∀ q, g ((leftBracket φ₀ a₀).right I q) = sr.iso.hom I
          ((O.compFusion (tensor X X') (tensor YZ YZ') rfl).right I (s₂₃.iso.hom I.rightPart
            ((O.compFusion (tensor Y Y') (tensor Z Z') rfl).right I.rightPart q))) := fun q =>
        congrArg (sr.iso.hom I) ((congrArg _ (h₀.2.2 q)).trans (hRr _))
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans (krr.1 _ _ (k₂₃r.1 q y hq)),
        fun q y hq => (congrArg (U.iso I) (key q)).trans (krr.2 _ _ (k₂₃r.2 q y hq)), (tensorProduct Z Z').bijective _,
          U.bijective I⟩
    · have key : ∀ q, g' ((leftBracket φ₀ a₀).right I q) = (DefectObj.tensorMap
          α.hom α'.hom).iso.hom I (sl.iso.hom I
            ((O.compFusion (tensor XY XY') (tensor Z Z') rfl).right I q)) := fun q =>
        congrArg (fun v => (DefectObj.tensorMap α.hom α'.hom).iso.hom I (sl.iso.hom I v)) (hLr _)
      exact ⟨fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.1 _ _ (klr.1 _ _ hq)).trans
          (congrArg (leftFactor _) (h.2.2 y))),
        fun q y hq => (congrArg (U.iso I) (key q)).trans ((ht.2 _ _ (klr.2 _ _ hq)).trans
          (congrArg (rightFactor _) (h'.2.2 y))), (tensorProduct Z Z').bijective _,
          U.bijective I⟩

end Operations

end FieldTheoryResults.ConformalNets

end
