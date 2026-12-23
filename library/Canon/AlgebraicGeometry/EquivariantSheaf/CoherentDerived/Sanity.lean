/-
Tests for twists, pullbacks and tensor products of complexes of equivariant coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.CoherentDerived
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.CoherentOperations
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.OriginExcess
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.ShiftMap
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition

/-!
# Tests for twists, pullbacks and tensor products of complexes of coherent sheaves

On the line with the coordinate of weight one there is a map from the functions to their twist `{k}`
for `k ≥ 0` alone.  The pullback of the sheaf of the origin to the origin, and its tensor product
with itself, have the weight one in the degree minus one.  Pullbacks and tensor products have the
laws of derived functors: the structure sheaf is a unit and goes to the structure sheaf.
-/

noncomputable section

namespace FurtherTheory.EquivariantSheaf.CoherentDerivedSanity

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer FurtherNotions.CautisKamnitzer

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R} [IsSmoothVariety X] [IsSmoothVariety Y]
  [IsSmoothVariety Z]

/-! ### Twists -/

/-- **The part of weight `j` of `K{k}` is the part of weight `j + k` of `K`.** -/
theorem nonempty_weightPart_twist_iso (K : BoundedDerived X) (k i : ℤ) (U : P) (j : ℤ) :
    Nonempty (weightPart ((twist k).obj K) i ⟨U, j⟩ ≅ weightPart K i ⟨U, j + k⟩) := by
  obtain ⟨e⟩ := FurtherNotions.CautisKamnitzer.nonempty_weightPart_twist_iso
    ((twistToModules k).app K) i U j
  exact ⟨e ≪≫ eqToIso (by rw [sub_neg_eq_add])⟩

/-- Twists add. -/
theorem nonempty_twist_twist_iso (a b : ℤ) :
    Nonempty ((twist a : BoundedDerived X ⥤ _) ⋙ twist b ≅ twist (a + b)) :=
  ⟨twistAddIso rfl⟩

/-- The twist by zero changes nothing. -/
theorem nonempty_twist_zero_iso : Nonempty ((twist 0 : BoundedDerived X ⥤ _) ≅ 𝟭 _) :=
  ⟨twistZeroIso⟩

/-! ### Sheaves in one degree -/

/-- **A sheaf in the degree `n`, twisted by `k`**, has cohomology in the degree `n` alone, and its
weights are those of the sheaf lowered by `k`. -/
theorem nontrivial_ofSheaf_iff (F : X.Modules) (hF : IsCoherent F) (n k i : ℤ) (U : P) (j : ℤ) :
    Nontrivial (weightPart (ofSheaf F hF n k) i ⟨U, j⟩) ↔
      i = n ∧ Nontrivial (F.obj.obj ⟨U, j + k⟩) :=
  (nonempty_weightPart_twist_iso ((single X n).obj ⟨F, hF⟩) k i U
    j).some.toLinearEquiv.toEquiv.nontrivial_congr.trans
      (nontrivial_weightPart_single (F := ⟨F, hF⟩) (Iso.refl _) i ⟨U, j + k⟩)

/-- The sheaf of the origin of the line, in the degree `n` and twisted by `k`, has the weight `-k`
there and nothing else. -/
theorem nontrivial_ofSheaf_origin_iff (n k i j : ℤ) :
    Nontrivial (weightPart (ofSheaf originSheaf isCoherent_originSheaf n k) i (lineAt j)) ↔
      i = n ∧ j = -k :=
  (nontrivial_ofSheaf_iff _ _ n k i _ j).trans (and_congr_right fun _ =>
    (nontrivial_originSheaf_iff (j + k)).trans eq_neg_iff_add_eq_zero.symm)

/-- **The degree is that of the complex `F[-n]`.** -/
theorem nonempty_shift_ofSheaf_iso (F : X.Modules) (hF : IsCoherent F) (n k : ℤ) :
    Nonempty ((ofSheaf F hF 0 k)⟦-n⟧ ≅ ofSheaf F hF n k) :=
  ⟨(toModules X).preimageIso (((toModules X).commShiftIso (-n)).app _ ≪≫
    (shiftFunctor _ (-n)).mapIso (ofSheafSingleIso F hF 0 k) ≪≫
    ((DerivedCategory.singleFunctors X.Modules).shiftIso (-n) n 0 (by omega)).app _ ≪≫
    (ofSheafSingleIso F hF n k).symm)⟩

/-- Maps between sheaves in the same degree are the maps of the sheaves. -/
theorem nonempty_hom_ofSheaf_equiv {F G : X.Modules} (hF : IsCoherent F) (hG : IsCoherent G)
    (n k : ℤ) :
    Nonempty ((ofSheaf F hF n 0 ⟶ ofSheaf G hG n k) ≃ (F ⟶ (X.twist (-k)).obj G)) :=
  ⟨(Functor.FullyFaithful.ofFullyFaithful (toModules X)).homEquiv.trans
    ((Iso.homCongr (ofSheafZeroIso F hF n) (ofSheafSingleIso G hG n k)).trans
      (Functor.FullyFaithful.ofFullyFaithful
        (DerivedCategory.singleFunctor X.Modules n)).homEquiv.symm)⟩

/-- The functions on the line with the coordinate of weight one, twisted by `k`. -/
abbrev lineFunctions (k : ℤ) : BoundedDerived weightOneLine :=
  ofSheaf (Linear.RightModule.corep ℂ (lineAt 0)) (isCoherent_corep_line 0) 0 k

/-- **On the line with the coordinate of weight one there is a map from the functions to their twist
`{k}` for `k ≥ 0` alone**, the multiplication by the power `k` of the coordinate. -/
theorem nontrivial_hom_twist_iff (k : ℤ) :
    Nontrivial (lineFunctions 0 ⟶ (twist k).obj (lineFunctions 0)) ↔ 0 ≤ k := by
  let M := (weightOneLine.twist (-k)).obj (Linear.RightModule.corep ℂ (lineAt 0))
  let e : (twist k).obj (lineFunctions 0) ≅ lineFunctions k :=
    (FurtherNotions.CautisKamnitzer.twistAddIso (zero_add k)).app _
  let s : (Linear.RightModule.corep ℂ (lineAt 0) ⟶ M) ≃ M.obj.obj (lineAt 0) :=
    ⟨fun f => f.hom.app (lineAt 0) (𝟙 (lineAt 0)), fun x => corepDesc M x,
      fun f => corepDesc_section f, fun x => corepDesc_one M x⟩
  refine (e.homToEquiv.trans ((nonempty_hom_ofSheaf_equiv _ _ 0 k).some.trans
    s)).nontrivial_congr.trans ((nontrivial_lineHom_iff 0 (0 - -k)).trans ?_)
  rw [sub_neg_eq_add, zero_add]

/-- A line bundle of successive quotients on `Y_n`, with the action of the source. -/
abbrev lineBundle {N n : ℕ} (hn : n ≤ N) (i : Fin n) :
    BoundedDerived (chartDiagram hn (-2) ![-2, -2]) :=
  ofSheaf (lineBundleSheaf hn (-2) ![-2, -2] i) (isCoherent_lineBundleSheaf hn (-2) ![-2, -2] i) 0 0

/-- **The endomorphism `z` gives a map from each line bundle `E` of `Y_n` to the twist `{2}` of the
previous one.** -/
theorem nontrivial_hom_lineBundle {N n : ℕ} (hn : n + 2 ≤ N) (i : Fin (n + 1)) :
    Nontrivial (lineBundle hn i.succ ⟶ (twist 2).obj (lineBundle hn i.castSucc)) := by
  let X := chartDiagram hn (-2) ![-2, -2]
  let F := lineBundleSheaf hn (-2) ![-2, -2] i.succ
  let z := (shiftLinearHom hn (-2) ![-2, -2] i).toHomTwist
  let j : F ≅ (X.twist (-2)).obj ((X.twist 2).obj F) := (twistTwistIso F (by decide)).symm
  let e : (twist 2).obj (lineBundle hn i.castSucc) ≅ ofSheaf _ _ 0 2 :=
    (FurtherNotions.CautisKamnitzer.twistAddIso (zero_add 2)).app _
  exact (e.homToEquiv.trans (nonempty_hom_ofSheaf_equiv _ _ 0 2).some).nontrivial_congr.2
    (nontrivial_of_ne (j.hom ≫ (X.twist (-2)).map z) 0 fun h =>
      shiftLinearHom_ne_zero hn (-2) ![-2, -2] i (eq_zero_of_twist_map_eq_zero (-2)
        ((cancel_epi j.hom).1 (h.trans Limits.comp_zero.symm))))

/-! ### Pullbacks -/

/-- The structure sheaf pulls back to the structure sheaf. -/
theorem nonempty_pullback_structureSheaf_iso (φ : Map X Y) :
    Nonempty ((pullback φ).obj (structureSheaf Y) ≅ structureSheaf X) :=
  ⟨pullbackUnitIso φ⟩

/-- **The pullback is derived**: the sheaf of the origin of the line, restricted to the origin, has
the weight zero in the degree zero and the weight one in the degree minus one. -/
theorem nontrivial_pullback_origin_iff (i j : ℤ) :
    Nontrivial (weightPart ((pullback weightOneLineOrigin).obj
      (ofSheaf originSheaf isCoherent_originSheaf 0 0)) i ⟨PUnit.unit, j⟩) ↔
        i = 0 ∧ j = 0 ∨ i = -1 ∧ j = 1 :=
  (nonempty_weightPart_iso ((pullbackToModules weightOneLineOrigin).app _ ≪≫
    (derivedPullback weightOneLineOrigin).mapIso (ofSheafZeroIso _ _ 0)) i
      ⟨PUnit.unit, j⟩).some.toLinearEquiv.toEquiv.nontrivial_congr.trans
        (FurtherNotions.CautisKamnitzer.nontrivial_pullback_origin_iff i ⟨PUnit.unit, j⟩)

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem nonempty_pullback_comp_iso (φ : Map X Y) (ψ : Map Y Z) :
    Nonempty (pullback ψ ⋙ pullback φ ≅ pullback (φ.comp ψ)) :=
  ⟨pullbackCompIso φ ψ⟩

/-- Pullbacks commute with twists. -/
theorem nonempty_twist_pullback_iso (φ : Map X Y) (k : ℤ) :
    Nonempty (twist k ⋙ pullback φ ≅ pullback φ ⋙ twist k) :=
  ⟨twistPullbackIso φ k⟩

/-- The pullback along the identity changes nothing. -/
theorem nonempty_pullback_id_iso : Nonempty (pullback (Map.id X) ≅ 𝟭 _) :=
  ⟨pullbackIdIso⟩

/-- **The pullback along a projective factor is the left adjoint of the pushforward**, which is
computed by Čech complexes. -/
theorem nonempty_pullback_adjunction {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (W : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsSmoothProjective W] :
    Nonempty (pullback (Map.snd W Y) ⊣ pushforwardSnd W Y) :=
  ⟨pushforwardSndAdjunction W Y⟩

/-! ### Tensor products -/

/-- The structure sheaf is a unit. -/
theorem nonempty_tensor_structureSheaf_iso : Nonempty (tensor (structureSheaf X) ≅ 𝟭 _) :=
  ⟨tensorUnitIso⟩

/-- **The tensor product is derived**: the sheaf of the origin of the line, tensored with itself,
has the weight zero in the degree zero and the weight one in the degree minus one. -/
theorem nontrivial_tensor_origin_iff (i j : ℤ) :
    Nontrivial (weightPart ((tensor (ofSheaf originSheaf isCoherent_originSheaf 0 0)).obj
      (ofSheaf originSheaf isCoherent_originSheaf 0 0)) i (lineAt j)) ↔
        i = 0 ∧ j = 0 ∨ i = -1 ∧ j = 1 :=
  (nonempty_weightPart_iso (tensorObjToModules _ _ ≪≫
    ((derivedTensor weightOneLine).mapIso (ofSheafZeroIso _ _ 0)).app _ ≪≫
    ((derivedTensor weightOneLine).obj _).mapIso (ofSheafZeroIso _ _ 0)) i
      (lineAt j)).some.toLinearEquiv.toEquiv.nontrivial_congr.trans
        (FurtherNotions.CautisKamnitzer.nontrivial_tensor_origin_iff i (lineAt j))

/-- The tensor product is symmetric. -/
theorem nonempty_tensor_symm_iso (K L : BoundedDerived X) :
    Nonempty ((tensor L).obj K ≅ (tensor K).obj L) :=
  ⟨tensorSymmIso K L⟩

/-- The tensor product is associative. -/
theorem nonempty_tensor_assoc_iso (K L M : BoundedDerived X) :
    Nonempty ((tensor M).obj ((tensor L).obj K) ≅ (tensor ((tensor M).obj L)).obj K) :=
  ⟨tensorAssocIso K L M⟩

/-- The pullback of a tensor product is the tensor product of the pullbacks. -/
theorem nonempty_pullback_tensor_iso (φ : Map X Y) (K L : BoundedDerived Y) :
    Nonempty ((pullback φ).obj ((tensor L).obj K) ≅
      (tensor ((pullback φ).obj L)).obj ((pullback φ).obj K)) :=
  ⟨pullbackTensorIso φ K L⟩

/-- **The projection formula.** -/
theorem nonempty_projectionFormula_iso {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (W : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsSmoothProjective W]
    (K : BoundedDerived (W.prod Y)) (L : BoundedDerived Y) :
    Nonempty ((pushforwardSnd W Y).obj ((tensor ((pullback (Map.snd W Y)).obj L)).obj K) ≅
      (tensor L).obj ((pushforwardSnd W Y).obj K)) :=
  ⟨(toModules Y).preimageIso ((pushforwardSndToModules W Y).app _ ≪≫
    (derivedPushforwardSnd W Y).mapIso (tensorObjToModules K _ ≪≫
      ((derivedTensor _).obj _).mapIso ((pullbackToModules (Map.snd W Y)).app L)) ≪≫
    ((derivedProjectionFormulaIso W Y).app _).app _ ≪≫
    ((derivedTensor Y).mapIso ((pushforwardSndToModules W Y).app K).symm).app _ ≪≫
    (tensorObjToModules _ L).symm)⟩

/-- **The twist `{k}` is the tensor product with the twisted structure sheaf.** -/
theorem nonempty_tensor_twist_iso (k : ℤ) (K : BoundedDerived X) :
    Nonempty ((tensor ((twist k).obj (structureSheaf X))).obj K ≅ (twist k).obj K) :=
  ⟨tensorSymmIso K _ ≪≫ (twistTensorIso K k).app _ ≪≫
    (twist k).mapIso (tensorSymmIso _ K ≪≫ tensorUnitIso.app K)⟩

/-! ### Triangles -/

/-- Twists take triangles to triangles. -/
theorem exists_isTriangulated_twist (k : ℤ) :
    ∃ _ : (twist k : BoundedDerived X ⥤ _).CommShift ℤ,
      (twist k : BoundedDerived X ⥤ _).IsTriangulated := by
  let e : (twist k : BoundedDerived X ⥤ _) ⋙ toModules X ≅
    toModules X ⋙ (X.twist (-k)).mapDerivedCategory := twistToModules k
  let _ : (twist k : BoundedDerived X ⥤ _).CommShift ℤ := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact ⟨inferInstance, (Functor.isTriangulated_iff_comp_right e).2 inferInstance⟩

/-- Pullbacks take triangles to triangles. -/
theorem exists_isTriangulated_pullback (φ : Map X Y) :
    ∃ _ : (pullback φ).CommShift ℤ, (pullback φ).IsTriangulated := by
  let e := pullbackToModules φ
  let _ : (pullback φ).CommShift ℤ := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact ⟨inferInstance, (Functor.isTriangulated_iff_comp_right e).2 inferInstance⟩

/-- Tensor products with a complex take triangles to triangles. -/
theorem exists_isTriangulated_tensor (L : BoundedDerived X) :
    ∃ _ : (tensor L).CommShift ℤ, (tensor L).IsTriangulated := by
  let e := tensorToModules L
  let _ : (tensor L).CommShift ℤ := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact ⟨inferInstance, (Functor.isTriangulated_iff_comp_right e).2 inferInstance⟩

end FurtherTheory.EquivariantSheaf.CoherentDerivedSanity

end
