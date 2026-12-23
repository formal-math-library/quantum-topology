import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicBimodule
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections

/-!
# The transfer bimodule of an open immersion

For an open immersion `j : V ⟶ Y` the pullback of functions freely generates `D_{V→Y}` over `D_V`,
and `D_Y` acts on it through restriction of operators. So tensoring with `D_{V→Y}` is restriction.

## Main results

* `ClassicalLanglands.isCyclicOn_transferBimodule`
* `ClassicalLanglands.sheafTensorTransferIso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)

variable [IsOpenImmersion j.left]

/-- An operator `j⁻¹O_Y → O_V` on `U` as an endomorphism of functions on the opens inside `U`. -/
def operatorOfFamily {U : V.left.Opens} (φ : (functionSetting j).operators U) :
    SectionwiseEnd V U := fun W =>
  (φ.1 ⟨(j.left ''ᵁ W.1, W.1), W.2, (eq_preimage_image j W.1).le⟩) ∘ₗ
    (sectionsAlgEquiv j (j.left.image_le_opensRange W.1)
      (eq_preimage_image j W.1)).symm.toLinearMap

theorem isLocalOperator_operatorOfFamily {U : V.left.Opens}
    (φ : (functionSetting j).operators U) : IsLocalOperator V U (operatorOfFamily j φ) := by
  refine ⟨fun W W' h s => ?_, fun x hx => ?_⟩
  · refine (φ.2.1 ⟨(j.left ''ᵁ W.1, W.1), W.2, (eq_preimage_image j W.1).le⟩
      ⟨(j.left ''ᵁ W'.1, W'.1), W'.2, (eq_preimage_image j W'.1).le⟩ (j.left.image_mono h) h
      _).trans (congrArg (φ.1 _) ?_)
    exact restrict_sectionsAlgEquiv_symm j (j.left.image_le_opensRange W.1)
      (eq_preimage_image j W.1) (j.left.image_le_opensRange W'.1) (eq_preimage_image j W'.1)
      (j.left.image_mono h) h s
  · obtain ⟨W₀, hxW, n, hn⟩ := φ.2.2 x hx
    refine ⟨W₀, hxW, n, fun W hW => (isOrderLE_lmul_iff (B := Γ(V.left, W.1)) (C := Γ(V.left, W.1))).1 ?_⟩
    let e := sectionsAlgEquiv j (j.left.image_le_opensRange W.1) (eq_preimage_image j W.1)
    exact IsOrderLE.comp_restriction e.symm.toLinearMap (fun a => e.symm a)
      (fun a m => map_mul e.symm a m)
      (fun a => (congrArg (mulHom V W.1) (e.apply_symm_apply a)).symm)
      (hn ⟨(j.left ''ᵁ W.1, W.1), W.2, (eq_preimage_image j W.1).le⟩ hW)

/-- **An operator `j⁻¹O_Y → O_V` is an operator of `V` after the pullback of functions, in exactly
one way.** -/
theorem bijective_transferPostcompose_pullbackOperator (U : V.left.Opens) :
    Function.Bijective fun Q : differentialOperatorsOn V U =>
      transferPostcompose j Q (pullbackOperator j U) := by
  refine ⟨fun Q Q' h => Subtype.ext (funext fun W => LinearMap.ext fun a => ?_),
    fun φ => ⟨⟨operatorOfFamily j φ, isLocalOperator_operatorOfFamily j φ⟩,
      OperatorSetting.operators_ext fun p m => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := (sectionsAlgEquiv j (j.left.image_le_opensRange W.1)
      (eq_preimage_image j W.1)).surjective a
    exact congrArg (fun ψ : (functionSetting j).operators U =>
      ψ.1 ⟨(j.left ''ᵁ W.1, W.1), W.2, (eq_preimage_image j W.1).le⟩ s) h
  · obtain ⟨⟨W, U'⟩, hU, hW⟩ := p
    have hle : j.left ''ᵁ U' ≤ W := (j.left.image_mono hW).trans (j.left.image_preimage_le W)
    change φ.1 ⟨(j.left ''ᵁ U', U'), hU, (eq_preimage_image j U').le⟩
      ((sectionsAlgEquiv j (j.left.image_le_opensRange U') (eq_preimage_image j U')).symm
        (pullbackSections j hW m)) = φ.1 ⟨(W, U'), hU, hW⟩ m
    rw [(AlgEquiv.symm_apply_eq _).2 (pullbackSections_restrict j (eq_preimage_image j U').le hle m)]
    exact ((φ.2.1 ⟨(W, U'), hU, hW⟩ ⟨(j.left ''ᵁ U', U'), hU, (eq_preimage_image j U').le⟩ hle
      le_rfl m).symm.trans (restrictSections_self V _ _))

/-- On the pullback of functions the operators of `Y` act as their restrictions. -/
theorem transferPrecompose_pullbackOperator {U : V.left.Opens} {V₀ : Y.left.Opens}
    (h : U ≤ j.left ⁻¹ᵁ V₀) (P : differentialOperatorsOn Y V₀) :
    transferPrecompose j h P (pullbackOperator j U) =
      transferPostcompose j
        (restrictOperators V h (pullOperators j (j.left.image_preimage_le V₀) P))
        (pullbackOperator j U) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  obtain ⟨⟨W, U'⟩, hU, hW⟩ := p
  have hle : j.left ''ᵁ U' ≤ W ⊓ V₀ :=
    le_inf ((j.left.image_mono hW).trans (j.left.image_preimage_le W))
      ((j.left.image_mono (hU.trans h)).trans (j.left.image_preimage_le V₀))
  let m' : Γ(Y.left, W) := m
  change pullbackSections j _ (P.1 ⟨W ⊓ V₀, inf_le_right⟩ (restrictSections Y inf_le_left m')) =
    (pullOperators j (j.left.image_preimage_le V₀) P).1 ⟨U', hU.trans h⟩ (pullbackSections j hW m')
  rw [pullbackSections_restrict j (eq_preimage_image j U').le hle,
    P.2.1 ⟨W ⊓ V₀, inf_le_right⟩ ⟨j.left ''ᵁ U', hle.trans inf_le_right⟩ hle,
    restrictSections_restrictSections Y inf_le_left hle]
  refine Eq.trans ?_ (congrArg _ (pullbackSections_restrict j (eq_preimage_image j U').le
    (hle.trans inf_le_left) m')).symm
  exact (pullOperators_apply j (j.left.image_preimage_le V₀) P (hle.trans inf_le_right)
    (j.left.image_le_opensRange U') ⟨U', hU.trans h⟩ (eq_preimage_image j U') _).symm

/-- **The transfer bimodule of an open immersion is free on the pullback of functions**, with the
operators of `Y` acting through restriction. -/
theorem isCyclicOn_transferBimodule :
    (transferBimodule j).IsCyclicOn (R := differentialOperatorSheaf Y)
      (S := differentialOperatorSheaf V) (pullOperatorsHom j) (pullbackOperator j) where
  res _ := OperatorSetting.operators_ext fun _ _ => rfl
  bijective U := bijective_transferPostcompose_pullbackOperator j U
  act h r := transferPrecompose_pullbackOperator j h r

/-- **Tensoring with the transfer bimodule of an open immersion is restriction.** -/
def sheafTensorTransferIso :
    RelativeBimodule.sheafTensorOnSheaves (R := differentialOperatorSheaf Y)
      (S := differentialOperatorSheaf V) (transferBimodule j) ≅ restrictDModules j :=
  (isCyclicOn_transferBimodule j).sheafTensorIso (restrictDModulesAdjunction j)

end ClassicalLanglands
