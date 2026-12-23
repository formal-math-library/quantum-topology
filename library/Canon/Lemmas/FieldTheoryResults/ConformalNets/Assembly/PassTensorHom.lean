/-
The left identity pass at tensor products of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.CellTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison

/-!
# The left identity pass at a tensor product of sectors

As an equation of morphisms of sectors, the pass at a tensor product follows the comparison of
vertical composites above as the tensor product of the passes does.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passLeft_tensor`: the equation.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {A B A' B' P Q : FiniteNet} {D E G F : Defect A B}
  {D' E' G' F' : Defect A' B'} {D'' E'' G'' F'' : Defect P Q} {L : DefectSector D E}
  {K : DefectSector E F} {M : DefectSector D G} {N : DefectSector G F}
  {L' : DefectSector D' E'} {K' : DefectSector E' F'} {M' : DefectSector D' G'}
  {N' : DefectSector G' F'} {L'' : DefectSector D'' E''} {K'' : DefectSector E'' F''}
  {M'' : DefectSector D'' G''} {N'' : DefectSector G'' F''}

/-- **A family of morphisms of vertical composites at tensor products**, from its defects and its
value on vectors. -/
theorem vertMap_comp_tensor
    (a : SectorObj.tensor ⟨A, B, D, E, L⟩ ⟨A', B', D', E', L'⟩ ⟶ ⟨P, Q, D'', E'', L''⟩)
    (c : SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩ ⟶ ⟨P, Q, E'', F'', K''⟩)
    (d : SectorObj.tensor ⟨A, B, D, G, M⟩ ⟨A', B', D', G', M'⟩ ⟶ ⟨P, Q, D'', G'', M''⟩)
    (g : SectorObj.tensor ⟨A, B, G, F, N⟩ ⟨A', B', G', F', N'⟩ ⟶ ⟨P, Q, G'', F'', N''⟩)
    (ha : IsIso a) (hc : IsIso c) (hd : IsIso d) (hg : IsIso g)
    (hu : upperFunctor.map a = upperFunctor.map d) (hl : lowerFunctor.map c = lowerFunctor.map g)
    {e : (⟨A, B, D, F, O.vertical L K⟩ : SectorObj) ⟶ ⟨A, B, D, F, O.vertical M N⟩}
    (he : upperFunctor.map e = 𝟙 _ ∧ lowerFunctor.map e = 𝟙 _)
    {e' : (⟨A', B', D', F', O.vertical L' K'⟩ : SectorObj) ⟶ ⟨A', B', D', F', O.vertical M' N'⟩}
    (he' : upperFunctor.map e' = 𝟙 _ ∧ lowerFunctor.map e' = 𝟙 _)
    {e'' : (⟨P, Q, D'', F'', O.vertical L'' K''⟩ : SectorObj) ⟶
      ⟨P, Q, D'', F'', O.vertical M'' N''⟩}
    (he'' : upperFunctor.map e'' = 𝟙 _ ∧ lowerFunctor.map e'' = 𝟙 _)
    (k : SectorObj.tensor ⟨A, B, D, F, O.vertical M N⟩ ⟨A', B', D', F', O.vertical M' N'⟩ ⟶
      ⟨P, Q, D'', F'', O.vertical M'' N''⟩)
    (w : lowerFunctor.map a ≫ eqToHom (rfl : (⟨P, Q, E''⟩ : DefectObj) = ⟨P, Q, E''⟩) =
      eqToHom (rfl : DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩ = _) ≫ upperFunctor.map c)
    (w' : lowerFunctor.map d ≫ eqToHom (rfl : (⟨P, Q, G''⟩ : DefectObj) = ⟨P, Q, G''⟩) =
      eqToHom (rfl : DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩ = _) ≫ upperFunctor.map g)
    (hk : O.splitVert (H := ⟨A, B, D, G, M⟩) (K := ⟨A, B, G, F, N⟩) (H' := ⟨A', B', D', G', M'⟩)
        (K' := ⟨A', B', G', F', N'⟩) rfl rfl ≫ k =
      O.vertMap (H := SectorObj.tensor ⟨A, B, D, G, M⟩ ⟨A', B', D', G', M'⟩)
        (K := SectorObj.tensor ⟨A, B, G, F, N⟩ ⟨A', B', G', F', N'⟩)
        (H' := ⟨P, Q, D'', G'', M''⟩) (K' := ⟨P, Q, G'', F'', N''⟩) rfl rfl d g w')
    (hx : ∀ {f : (O.tensorVertObj L K L' K').sector.sector.space →L[ℂ]
          (O.vertical L'' K'').sector.space} (_ : O.IsVerticalValue a c f)
        {q : (O.tensorVertObj M N M' N').sector.sector.space →L[ℂ]
          (O.vertical M'' N'').sector.space} (_ : O.IsVerticalValue d g q)
        {S : (O.tensorVertObj L K L' K').sector.sector.space →L[ℂ]
          (SectorObj.tensor ⟨A, B, D, F, O.vertical L K⟩
            ⟨A', B', D', F', O.vertical L' K'⟩).sector.sector.space}
        (_ : O.IsVerticalSplit L K L' K' S)
        {R : (O.tensorVertObj M N M' N').sector.sector.space →L[ℂ]
          (SectorObj.tensor ⟨A, B, D, F, O.vertical M N⟩
            ⟨A', B', D', F', O.vertical M' N'⟩).sector.sector.space}
        (_ : O.IsVerticalSplit M N M' N' R)
        {T₂ : (O.vertical L'' K'').sector.space →L[ℂ]
          (SectorObj.tensor ⟨A, B, D, F, O.vertical L K⟩
            ⟨A', B', D', F', O.vertical L' K'⟩).sector.sector.space}
        (_ : ∀ y, T₂ (f y) = S y)
        {T₁ : (O.vertical M'' N'').sector.space →L[ℂ]
          (SectorObj.tensor ⟨A, B, D, F, O.vertical M N⟩
            ⟨A', B', D', F', O.vertical M' N'⟩).sector.sector.space}
        (_ : ∀ y, T₁ (q y) = R y) (z), T₁ (e''.toCLM z) = (SectorObj.tensorMap e e').toCLM (T₂ z)) :
    O.vertMap (H := SectorObj.tensor ⟨A, B, D, E, L⟩ ⟨A', B', D', E', L'⟩)
        (K := SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
        (H' := ⟨P, Q, D'', E'', L''⟩) (K' := ⟨P, Q, E'', F'', K''⟩) rfl rfl a c w ≫ e'' =
      O.splitVert (H := ⟨A, B, D, E, L⟩) (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', L'⟩)
        (K' := ⟨A', B', E', F', K'⟩) rfl rfl ≫ SectorObj.tensorMap e e' ≫ k := by
  obtain ⟨hFu, hFl, hFv⟩ := O.vertMap_spec (H := (SectorObj.tensor ⟨A, B, D, E, L⟩
    ⟨A', B', D', E', L'⟩).sector) (K := (SectorObj.tensor ⟨A, B, E, F, K⟩
    ⟨A', B', E', F', K'⟩).sector) (H' := L'') (K' := K'') a c w
  obtain ⟨hGu, hGl, hGv⟩ := O.vertMap_spec (H := (SectorObj.tensor ⟨A, B, D, G, M⟩
    ⟨A', B', D', G', M'⟩).sector) (K := (SectorObj.tensor ⟨A, B, G, F, N⟩
    ⟨A', B', G', F', N'⟩).sector) (H' := M'') (K' := N'') d g w'
  obtain ⟨hSu, hSl, hSv⟩ := O.splitVert_spec L K L' K'
  obtain ⟨hRu, hRl, hRv⟩ := O.splitVert_spec M N M' N'
  let φ : O.tensorVertObj L K L' K' ⟶ ⟨P, Q, D'', F'', O.vertical L'' K''⟩ :=
    O.vertMap (H := SectorObj.tensor ⟨A, B, D, E, L⟩ ⟨A', B', D', E', L'⟩)
    (K := SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (H' := ⟨P, Q, D'', E'', L''⟩) (K' := ⟨P, Q, E'', F'', K''⟩) rfl rfl a c w
  let ψ : O.tensorVertObj M N M' N' ⟶ ⟨P, Q, D'', F'', O.vertical M'' N''⟩ :=
    O.vertMap (H := SectorObj.tensor ⟨A, B, D, G, M⟩ ⟨A', B', D', G', M'⟩)
    (K := SectorObj.tensor ⟨A, B, G, F, N⟩ ⟨A', B', G', F', N'⟩)
    (H' := ⟨P, Q, D'', G'', M''⟩) (K' := ⟨P, Q, G'', F'', N''⟩) rfl rfl d g w'
  let S : O.tensorVertObj L K L' K' ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical L K⟩ ⟨A', B', D', F', O.vertical L' K'⟩ :=
    O.splitVert (H := ⟨A, B, D, E, L⟩) (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', L'⟩)
    (K' := ⟨A', B', E', F', K'⟩) rfl rfl
  let R : O.tensorVertObj M N M' N' ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical M N⟩ ⟨A', B', D', F', O.vertical M' N'⟩ :=
    O.splitVert (H := ⟨A, B, D, G, M⟩) (K := ⟨A, B, G, F, N⟩) (H' := ⟨A', B', D', G', M'⟩)
    (K' := ⟨A', B', G', F', N'⟩) rfl rfl
  have : IsIso φ := O.isIso_vertMap _ _ a c w
  have : IsIso ψ := O.isIso_vertMap _ _ d g w'
  refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun x => ?_)
  · refine ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hFu he''.1)).trans
      ((Category.comp_id _).trans (hu.trans (Eq.symm ?_)))
    refine (map_comp₃_eq upperFunctor hSu ((SectorObj.upper_tensorMap _ _).trans
      ((congrArg₂ DefectObj.tensorMap he.1 he'.1).trans (DefectObj.tensorMap_id _ _))) rfl).trans ?_
    refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ upperFunctor.map k) hRu.symm)).trans
      ((upperFunctor.map_comp _ _).symm.trans ((congrArg upperFunctor.map hk).trans hGu))
  · refine ((lowerFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) hFl he''.2)).trans
      ((Category.comp_id _).trans (hl.trans (Eq.symm ?_)))
    refine (map_comp₃_eq lowerFunctor hSl ((SectorObj.lower_tensorMap _ _).trans
      ((congrArg₂ DefectObj.tensorMap he.2 he'.2).trans (DefectObj.tensorMap_id _ _))) rfl).trans ?_
    refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ lowerFunctor.map k) hRl.symm)).trans
      ((lowerFunctor.map_comp _ _).symm.trans ((congrArg lowerFunctor.map hk).trans hGl))
  have key := hx hFv hGv hSv hRv (T₂ := (inv φ ≫ S).toCLM)
    (fun y => congrArg (fun f : SectorHom _ _ => f.toCLM y) (IsIso.hom_inv_id_assoc φ S))
    (T₁ := (inv ψ ≫ R).toCLM)
    (fun y => congrArg (fun f : SectorHom _ _ => f.toCLM y) (IsIso.hom_inv_id_assoc ψ R))
    (φ.toCLM x)
  have hR : (inv ψ ≫ R) ≫ k = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (inv ψ ≫ ·) hk).trans (IsIso.inv_hom_id ψ))
  refine (congrArg (fun f : SectorHom _ _ => f.toCLM (e''.toCLM (φ.toCLM x))) hR).symm.trans ?_
  exact congrArg k.toCLM (key.trans (congrArg (SectorObj.tensorMap e e').toCLM
    (congrArg (fun f : SectorHom _ _ => f.toCLM x) (IsIso.hom_inv_id_assoc φ S))))

end Operations

namespace Choices

variable (C : Choices)

set_option maxHeartbeats 1600000 in
-- the Connes fusion makes the unification of instances slow
/-- **The left identity pass at a tensor product**, through the comparisons of whiskers, of
identity sectors and of vertical composites, is the tensor product of the passes. -/
theorem passLeft_tensor (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    (h h' : SectorObj)
    (a : SectorObj.tensor (C.op.whiskerLeftObj (identityFunctor.obj h.src) h rfl)
        (C.op.whiskerLeftObj (identityFunctor.obj h'.src) h' rfl) ⟶
      C.op.whiskerLeftObj (identityFunctor.obj (h.src.tensor h'.src)) (SectorObj.tensor h h') rfl)
    (ha : C.op.splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj h.src)
        (Y' := identityFunctor.obj h'.src) (H := h) (H' := h') rfl rfl ≫ a =
      C.whiskerIdentitySplit h h')
    (wF : lowerFunctor.map a ≫ eqToHom (C.leftPass_above (SectorObj.tensor h h')) =
      eqToHom (Operations.tensor_vertComposable (C.leftPass_above h) (C.leftPass_above h')) ≫
        upperFunctor.map (C.leftUnitComparison (lowerFunctor.obj h) (lowerFunctor.obj h')))
    (k : SectorObj.tensor (C.op.vertObj (C.leftPass_below h)) (C.op.vertObj (C.leftPass_below h')) ⟶
      C.op.vertObj (C.leftPass_below (SectorObj.tensor h h')))
    (wk : lowerFunctor.map (C.leftUnitComparison (upperFunctor.obj h) (upperFunctor.obj h')) ≫
        eqToHom (C.leftPass_below (SectorObj.tensor h h')) =
      eqToHom (Operations.tensor_vertComposable (C.leftPass_below h) (C.leftPass_below h')) ≫
        upperFunctor.map (𝟙 (SectorObj.tensor h h')))
    (hk : C.op.splitVert (C.leftPass_below h) (C.leftPass_below h') ≫ k =
      C.op.vertMap (Operations.tensor_vertComposable (C.leftPass_below h) (C.leftPass_below h'))
        (C.leftPass_below (SectorObj.tensor h h'))
        (C.leftUnitComparison (upperFunctor.obj h) (upperFunctor.obj h'))
        (𝟙 (SectorObj.tensor h h')) wk) :
    C.op.vertMap (Operations.tensor_vertComposable (C.leftPass_above h) (C.leftPass_above h'))
        (C.leftPass_above (SectorObj.tensor h h')) a
        (C.leftUnitComparison (lowerFunctor.obj h) (lowerFunctor.obj h')) wF ≫
        (C.passLeft (SectorObj.tensor h h')).hom =
      C.op.splitVert (C.leftPass_above h) (C.leftPass_above h') ≫
        SectorObj.tensorMap (C.passLeft h).hom (C.passLeft h').hom ≫ k := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨A, B, E⟩
  let Y' : DefectObj := ⟨A', B', E'⟩
  let T := SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  let cD := C.leftUnitComparison X X'
  let cE := C.leftUnitComparison Y Y'
  obtain ⟨ia, hua, -⟩ := C.whiskerComparison_spec ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ a ha
  have ic : ∀ P Q, IsIso (C.leftUnitComparison P Q) := C.isIso_leftUnitComparison
  obtain ⟨hcDu, -⟩ := C.leftUnitComparison_boundary X X'
  obtain ⟨-, hcEl⟩ := C.leftUnitComparison_boundary Y Y'
  have haD : upperFunctor.map a = upperFunctor.map cD := by
    have := Functor.map_isIso lowerFunctor cD
    have : IsIso (C.op.splitTensor (X := identityFunctor.obj A) (Y := X)
        (X' := identityFunctor.obj A') (Y' := X') rfl rfl) := IsGroupoid.all_isIso _
    exact (cancel_epi (C.op.splitTensor (X := identityFunctor.obj A) (Y := X)
      (X' := identityFunctor.obj A') (Y' := X') rfl rfl)).1 (hua.trans hcDu.symm)
  have haE : lowerFunctor.map a = upperFunctor.map cE :=
    (Category.comp_id _).symm.trans (wF.trans (Category.id_comp _))
  exact C.op.vertMap_comp_tensor (L := C.op.whiskerLeft (Defect.identity A) H)
    (K := C.op.leftUnit E) (M := C.op.leftUnit D) (N := H)
    (L' := C.op.whiskerLeft (Defect.identity A') H') (K' := C.op.leftUnit E')
    (M' := C.op.leftUnit D') (N' := H')
    (L'' := C.op.whiskerLeft (Defect.identity (A.tensor A')) T.sector)
    (K'' := C.op.leftUnit T.lower) (M'' := C.op.leftUnit T.upper) (N'' := T.sector)
    a cE cD (𝟙 T) ia (ic Y Y') (ic X X') (IsIso.id T) haD
    (hcEl.trans (lowerFunctor.map_id T).symm)
    ⟨(C.leftPassIso_spec H).1, (C.leftPassIso_spec H).2.1⟩
    ⟨(C.leftPassIso_spec H').1, (C.leftPassIso_spec H').2.1⟩
    ⟨(C.leftPassIso_spec T.sector).1, (C.leftPassIso_spec T.sector).2.1⟩ k wF wk hk
    (fun hf _ hq _ hS _ hR _ hT₂ _ hT₁ z =>
      C.passLeft_tensor_apply hab hC H H' a ha haE hf hq hS hR hT₂ hT₁ z)

end Choices

end FieldTheoryResults.ConformalNets

end
