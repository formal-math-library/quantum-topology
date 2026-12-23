/-
Readings of the pinned oriented squares of the two signs of a saddle.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RegularMembers
import Canon.FusionFieldTheory.Proofs.Extension.SignValuation

/-!
# The squares of the signs as pinned oriented members

The square left of the cut of a sign, with labels of two components, and the whole member are
pinned oriented members, and the fold of the first is the first part of the second, whose second
part is degenerate up to components. The strands on the side of the sign move to a strand which
stands still, so their curve is joined to a still one. Hence the square left of the cut, the
saddle in the first component, has a reading.

## Main results

* `FusionFieldTheory.Extension.exists_signPins`: **the pinned members of a sign.**
* `FusionFieldTheory.Extension.exists_edge_stillCut`: **the curve of the side of a sign.**
* `FusionFieldTheory.Extension.nonempty_pairReading_first`, `nonempty_pairReading_second`:
  **readings for the two signs.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Sites.Exchange
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  {h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ}
  {v : Fin 2 → Fin 2 → ℝ} {hv : LinearIndependent ℝ v}

/-- A natural map commutes with maps of indices. -/
theorem app_map_index {A B : Local.Diagram 2} (c : A ⟶ B) {d d' : Local.Index 2} (f : d ⟶ d')
    {n : ℕ} (x : (A.obj d) _⦋n⦌) :
    (B.map f).app (op ⦋n⦌) ((c.app d).app (op ⦋n⦌) x) =
      (c.app d').app (op ⦋n⦌) ((A.map f).app (op ⦋n⦌) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality f) (op ⦋n⦌)) x).symm

section Pins

variable {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}

variable (h) in
/-- **The pinned members of a sign**: over the square left of the cut with relabelled components
and over the whole member, the fold of the former the first part of the latter, whose second part
is degenerate up to components. -/
theorem exists_signPins (S : SignSquares (saddleReading G) hv j cL cR) (ψ : twoLabel ⟶ twoLabel)
    (hψ : ψ ≫ gammaFold = gammaFold) {f : Fin 3 → Option (Fin 2)}
    (hf : ∀ i, f i = (leftLabels j i).bind (labelFun ψ))
    (hf' : ∀ i, allSheets i = (f i).bind (labelFun gammaFold)) :
    ∃ (z : ((orientedMembers h 2).Pins 1 1) _⦋0⦌) (zT : ((orientedMembers h 1).Pins 2 1) _⦋0⦌)
      (d : (((orientedMembers h 1).members).obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌),
      IsSaddlePins h (labelImage ψ S.left) (leftSquare hv j (atStart 0) leftLines leftLines_le
        OrderHom.id f (Or.inl fun _ ↦ rfl)) z ∧
      IsSaddlePins h S.total (totalMember hv (sideSign 0 j) (abs_sideSign_le j)
        (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq j x) OrderHom.id allSheets) zT ∧
      ((orientedLabelMap gammaFold h).pins 1 1).app (op ⦋0⦌) z =
        ((orientedMembers h 1).pinMap (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT ∧
      SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌)
          (((orientedMembers h 1).pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌)
            zT)) = SSet.π₀.mk (((orientedMembers h 1).members.map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d) := by
  obtain ⟨z, hz⟩ := exists_isSaddlePins h (k := labelImage ψ S.left)
    (x := leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f (Or.inl fun _ ↦ rfl))
    ((imageAt_labelImage _ _).trans ((congrArg (imageAt _) S.left_eq).trans
      ((imageAt_saddleValue _ _ _).trans (congrArg (saddleValue _)
        (map_label_leftSquare ψ hf (h' := Or.inl fun _ ↦ rfl))))))
  obtain ⟨zT, hT⟩ := exists_isSaddlePins h S.total_eq
  have hl : labelImage gammaFold (labelImage ψ S.left) =
      squareImage (SimplexCategory.δ (2 : Fin 3)) S.total :=
    (labelImage_labelImage hψ S.left).trans S.face_left.symm
  have hface := hT.face (SimplexCategory.δ (2 : Fin 3))
  obtain ⟨d, hd⟩ := exists_π₀_mk_rightSquare_member hv j gammaFold
  have hm : (saddleSub.toDiagram.map (labelIndex gammaFold (cellIndex 1 1))).app (op ⦋0⦌)
      (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f (Or.inl fun _ ↦ rfl)) =
      leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id allSheets
        (Or.inl fun _ ↦ rfl) :=
    map_label_leftSquare gammaFold hf' (h' := Or.inl fun _ ↦ rfl)
  have hm' : (saddleSub.toDiagram.map (firstIndex 1 (SimplexCategory.δ (2 : Fin 3)) 1)).app
      (op ⦋0⦌) (totalMember hv (sideSign 0 j) (abs_sideSign_le j)
        (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq j x) OrderHom.id allSheets) =
      leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id allSheets
        (Or.inl fun _ ↦ rfl) :=
    map_first_totalMember_leftSquare (SimplexCategory.δ (2 : Fin 3)) (by decide) fun _ ↦ rfl
  refine ⟨z, zT, d, hz, hT, IsSaddlePins.unique
    (k := squareImage (SimplexCategory.δ (2 : Fin 3)) S.total)
    ⟨(hz.label gammaFold).1.trans hl, (hz.label gammaFold).2⟩ hface (hm.trans hm'.symm), ?_⟩
  · refine (congrArg SSet.π₀.mk ((hT.face (SimplexCategory.δ (0 : Fin 3))).2.trans ?_)).trans hd
    refine Eq.trans (congrArg _ ?_) (app_map_index saddleOriented _ _).symm
    exact (map_first_totalMember_rightSquare (SimplexCategory.δ (0 : Fin 3)) (by decide)
      fun _ ↦ rfl).trans (map_label_rightSquare gammaFold (gammaFold_rightLabels j)).symm

variable {m : ℕ} [NeZero m] {f : Fin 3 → Option (Fin m)}

/-- **The curve of the side of a sign** is joined to one cut twice at one time: the strands move
to the strand far to the left. -/
theorem exists_edge_stillCut {k : ((pinned (labelCells Z m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : ((orientedMembers h m).Pins 1 1) _⦋0⦌}
    (hz : IsSaddlePins h k (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f
      (Or.inl fun _ ↦ rfl)) z) :
    ∃ κ₀, Nonempty (SSet.Edge (((orientedMembers h m).squareRow (sideLevel j) ≫
      (orientedMembers h m).curve 1).app (op ⦋0⦌) z) (stillCut 1 κ₀)) := by
  let S₁ := strandMember hv j (atStart 0) leftLines leftLines
    (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (fun i ↦ f (min i 1))
  let S₀ := strandMember hv j (atStart 0) (OrderHom.const (Fin 1) 0) (OrderHom.const (Fin 1) 0)
    (const_le (Fin.zero_le _)) (fun i ↦ f (min i 1))
  let E := strandMember hv j progress leftLines (OrderHom.const _ 0)
    (fun i ↦ ⟨leftLines_le i, Fin.zero_le _⟩) (fun i ↦ f (min i 1))
  let sl := ((saddleOriented.app (Local.Index.mk m (cellIndex 1 0))) ≫
    (orientedMembers h m).slice 1)
  refine ⟨((orientedMembers h m).slice 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) S₀),
    ⟨SSet.Edge.mk (sl.app (op ⦋1⦌) E) ?_ ?_⟩⟩
  · refine (SSet.δ_naturality_apply sl 1 E).symm.trans ((congrArg (sl.app (op ⦋0⦌))
      (map_simplex_strandMember (l₂ := leftLines) (hl₂ := fun i ↦ ⟨leftLines_le i, leftLines_le i⟩)
        1 rfl)).trans (Eq.symm ?_))
    refine congrArg (((orientedMembers h m).slice 1).app (op ⦋0⦌))
      ((hz.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel j))).2.trans (congrArg _ ?_))
    exact map_second_leftSquare rfl fun _ ↦ rfl
  · refine (SSet.δ_naturality_apply sl 0 E).symm.trans ((congrArg (sl.app (op ⦋0⦌))
      ((map_simplex_strandMember (l₂ := OrderHom.const _ 0)
        (hl₂ := const_le (Fin.zero_le _)) 0 rfl).trans
        (map_first_strandMember (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (hl := const_le (Fin.zero_le _)) (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)).symm)).trans ?_)
    refine (congrArg (((orientedMembers h m).slice 1).app (op ⦋0⦌))
      (app_map_index saddleOriented _ S₀).symm).trans ?_
    refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) S₀))
      ((orientedMembers h m).slice_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
    refine congrArg (fun θ ↦ ((orientedMembers h m).slice 1).app (op ⦋0⦌)
      (((fieldBord (structureClassType 2 (Signs 2))).map θ).app (op ⦋0⦌)
        ((saddleOriented.app _).app (op ⦋0⦌) S₀))) ?_
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))

/-- A sheet left of the cut away from the saddle is degenerate up to components, with any
labels. -/
theorem exists_π₀_mk_leftSquare_label {g : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (hg : (f 1).bind (labelFun g) = none) :
    ∃ d₀, SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (labelIndex g (cellIndex 1 1))).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
          (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f
            (Or.inl fun _ ↦ rfl)))) =
      SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) :=
  exists_π₀_mk_oriented_of_edge g
    (map_label_leftSquare (f' := fun i ↦ (f i).bind (labelFun g))
      (h' := Or.inl fun _ ↦ rfl) g fun _ ↦ rfl)
    (leftSquare hv j progress leftLines leftLines_le OrderHom.id
      (fun i ↦ (f i).bind (labelFun g)) (Or.inr hg))
    (leftSquare hv j (atEnd 0) leftLines leftLines_le (OrderHom.const _ 0)
      (fun i ↦ (f i).bind (labelFun g)) (Or.inr hg))
    (map_simplex_leftSquare _ fun x ↦ progress_map 1 x)
    ((map_simplex_leftSquare (h' := Or.inr hg) _ fun x ↦ progress_map 0 x).trans
      (map_second_leftSquare_end (h := hg) _).symm)

end Pins

section Readings

variable {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells Z 2)) 0}
  (hW : IsStrictBoundary φ W 2 h₂) (hu : imageAt (pinnedι _) u = headValue h₂ 0)
  (hF : Canon.IsInjectivelyFibrant Z) (hW₁ : IsStrictBoundary φ W 1 h₁)
  (hu₁ : imageAt (pinnedι _) (labelPin sndLabel u) = headValue h₁ 0)
  {e : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e)
  (hue : markOf (pinnedMark _) u = ue.pair.mark) {M : LabelBicat hZ threeLabel}
  {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {z : ((orientedMembers h 2).Pins 1 1) _⦋0⦌}

include hW₁ hu₁ hue in
/-- **The reading for sign one**: the upper side is idle. -/
theorem nonempty_pairReading_first (S : SignSquares (saddleReading G) hv 0 cL cR)
    (hz : IsSaddlePins h (labelImage TensorObj.swapLabel S.left) (leftSquare hv 0 (atStart 0)
      leftLines leftLines_le OrderHom.id
      (fun i ↦ (leftLabels 0 i).bind (labelFun TensorObj.swapLabel)) (Or.inl fun _ ↦ rfl)) z)
    {θ θ' : (outerRightTensor M).swap.pair ⟶ (outerRightTensor M).swap.pair}
    (hθ : edgeSource _ (labelImage TensorObj.swapLabel S.left) = θ.edge)
    (hθ' : edgeTarget _ (labelImage TensorObj.swapLabel S.left) = θ'.edge) :
    Nonempty ((orientedMembers h 2).PairReading hW hu hF ue (outerRightTensor M).swap z θ θ') := by
  have ht := (S.exists_π₀_mk_left_sheet fstLabel (by decide)).choose_spec
  obtain ⟨κ₀, ⟨γ⟩⟩ := exists_edge_stillCut hz
  obtain ⟨d, hd⟩ := exists_π₀_mk_leftSquare_label (hv := hv) (j := 0)
    (f := fun i ↦ (leftLabels 0 i).bind (labelFun TensorObj.swapLabel)) (g := sndLabel)
    (by decide)
  obtain ⟨x, hx⟩ := S.idle
  have hr := (congrArg SSet.π₀.mk (hθ'.symm.trans (edgeTarget_map _ S.left))).trans
    ((π₀_mk_app_eq (((labelSpace TensorObj.swapLabel).app (op ⦋1⦌)).app (op ⦋0⦌)) hx).trans
      (congrArg SSet.π₀.mk (faceAt_imageAt _ _ _).symm))
  obtain ⟨r⟩ := (nonempty_iso_id_of_π₀_mk_eq_σ θ' (labelPin TensorObj.swapLabel x) hr).map
    isoOfCell
  have := isIso_labelHom_map_edgeHom sndLabel (outerRightTensor M).swap.snd_eq
    (outerRightTensor M).swap.snd_eq _ (hz.1.symm ▸ hθ) (hz.1.symm ▸ hθ')
    ((congrArg SSet.π₀.mk (congrArg (imageAt _) ((congrArg (labelImage sndLabel) hz.1).trans
      (labelImage_labelImage (φ := TensorObj.swapLabel) (ψ := sndLabel) (χ := fstLabel)
        (SegalGamma.hom_ext (by decide +revert)) S.left)))).trans ht)
  exact RowMembers.nonempty_pairReading_upper hW hu hF ue _ hue (hz.1.symm ▸ hθ) (hz.1.symm ▸ hθ')
    hW₁ (orientedLabelMap sndLabel h) hu₁ d
    ((congrArg SSet.π₀.mk (congrArg _ hz.2)).trans hd) γ r

include hue in
/-- **The reading for sign minus one**: the lower side is idle. -/
theorem nonempty_pairReading_second (S : SignSquares (saddleReading G) hv 1 cL cR)
    (hz : IsSaddlePins h S.left (leftSquare hv 1 (atStart 0) leftLines leftLines_le OrderHom.id
      (leftLabels 1) (Or.inl fun _ ↦ rfl)) z)
    {θ θ' : (outerLeftTensor M).pair ⟶ (outerLeftTensor M).pair}
    (hθ : edgeSource _ S.left = θ.edge) (hθ' : edgeTarget _ S.left = θ'.edge) :
    Nonempty ((orientedMembers h 2).PairReading hW hu hF ue (outerLeftTensor M) z θ θ') := by
  obtain ⟨κ₀, ⟨γ⟩⟩ := exists_edge_stillCut hz
  obtain ⟨x, hx⟩ := S.idle
  obtain ⟨r⟩ := (nonempty_iso_id_of_π₀_mk_eq_σ θ x
    ((congrArg SSet.π₀.mk hθ.symm).trans hx)).map isoOfCell
  exact RowMembers.nonempty_pairReading_lower hW hu hF ue _ hue (hz.1.symm ▸ hθ) (hz.1.symm ▸ hθ')
    γ r

end Readings

end FusionFieldTheory.Extension
