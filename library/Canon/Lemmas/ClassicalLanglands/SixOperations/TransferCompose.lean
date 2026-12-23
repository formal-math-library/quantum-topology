import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections

/-!
# Composition of differential operators along maps

For maps `f : X ⟶ Y` and `g : Y ⟶ Z`, differential operators `f⁻¹O_Y → O_X` on `U` and
`g⁻¹O_Z → O_Y` on an open `V₀` containing the image of `U` compose to differential operators
`(f ≫ g)⁻¹O_Z → O_X` on `U`.  Composition commutes with restriction and with the operators of `X`
and of `Z`, is balanced over the operators of `Y`, and takes pullbacks to the pullback.

## Main definitions

* `ClassicalLanglands.composeOperators`: the composite.

## Main results

* `ClassicalLanglands.composeOperators_transferPrecompose`: balance over `D_Y`.
* `ClassicalLanglands.transferPostcompose_composeOperators`,
  `ClassicalLanglands.transferPrecompose_composeOperators`: linearity on both sides.
* `ClassicalLanglands.composeOperators_pullbackOperator`: pullbacks compose.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y} {g : Y ⟶ Z}
  {U : X.left.Opens} {V₀ : Y.left.Opens}

lemma pullbackSections_comp {W : X.left.Opens} {V : Y.left.Opens} {S : Z.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (hV : V ≤ g.left ⁻¹ᵁ S) (hWS : W ≤ (f ≫ g).left ⁻¹ᵁ S)
    (a : Γ(Z.left, S)) :
    pullbackSections (f ≫ g) hWS a = pullbackSections f hW (pullbackSections g hV a) :=
  (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE f.left g.left S V W hV hW) a).symm

/-- The middle open through which a composite is taken. -/
abbrev middleLeft (h : U ≤ f.left ⁻¹ᵁ V₀) (p : OperatorIndex (f ≫ g).left.base U) :
    OperatorIndex f.left.base U :=
  ⟨(V₀ ⊓ g.left ⁻¹ᵁ p.1.1, p.1.2), p.2.1, fun _ hy => ⟨h (p.2.1 hy), p.2.2 hy⟩⟩

/-- The middle open as an index for the second map. -/
abbrev middleRight (p : OperatorIndex (f ≫ g).left.base U) : OperatorIndex g.left.base V₀ :=
  ⟨(p.1.1, V₀ ⊓ g.left ⁻¹ᵁ p.1.1), inf_le_left, inf_le_right⟩

/-- The composite of two families. -/
abbrev composeFamily (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (functionSetting f).Family U)
    (ψ : (functionSetting g).Family V₀) : (functionSetting (f ≫ g)).Family U := fun p =>
  φ (middleLeft h p) ∘ₗ ψ (middleRight p)

/-- The composite may be taken through any open of `V₀` between. -/
lemma composeFamily_apply_of_le (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) (p : OperatorIndex (f ≫ g).left.base U)
    {V : Y.left.Opens} (hV : V ≤ V₀) (hVS : V ≤ g.left ⁻¹ᵁ p.1.1) (hWV : p.1.2 ≤ f.left ⁻¹ᵁ V)
    (m : Γ(Z.left, p.1.1)) :
    composeFamily h φ.1 ψ.1 p m =
      φ.1 ⟨(V, p.1.2), p.2.1, hWV⟩ (ψ.1 ⟨(p.1.1, V), hV, hVS⟩ m) := by
  refine (restrictSections_self X _ _).symm.trans ((φ.2.1 (middleLeft h p)
    ⟨(V, p.1.2), p.2.1, hWV⟩ (le_inf hV hVS) le_rfl _).trans (congrArg _ ?_))
  exact (ψ.2.1 (middleRight p) ⟨(p.1.1, V), hV, hVS⟩ le_rfl (le_inf hV hVS) m).trans
    (congrArg _ (restrictSections_self Z _ m))

/-- The composite of two operators is an operator. -/
lemma composeFamily_mem (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) :
    composeFamily h φ.1 ψ.1 ∈ (functionSetting (f ≫ g)).operators U := by
  refine ⟨fun p q hS hW m => ?_, fun x hx => ?_⟩
  · have hle : V₀ ⊓ g.left ⁻¹ᵁ q.1.1 ≤ V₀ ⊓ g.left ⁻¹ᵁ p.1.1 :=
      inf_le_inf_left V₀ fun _ hy => hS hy
    refine (φ.2.1 (middleLeft h p) (middleLeft h q) hle hW _).trans (congrArg _ ?_)
    exact ψ.2.1 (middleRight p) (middleRight q) hS hle m
  · obtain ⟨W, hxW, a, ha⟩ := φ.2.2 x hx
    obtain ⟨V', hxV', b, hb⟩ := ψ.2.2 (f.left x) (h hx)
    refine ⟨W ⊓ f.left ⁻¹ᵁ V', ⟨hxW, hxV'⟩, a + b, fun p hp => ?_⟩
    let T : Y.left.Opens := V₀ ⊓ g.left ⁻¹ᵁ p.1.1 ⊓ V'
    have hWT : p.1.2 ≤ f.left ⁻¹ᵁ T := fun y hy =>
      ⟨⟨h (p.2.1 hy), p.2.2 hy⟩, (hp hy).2⟩
    have hTS : T ≤ g.left ⁻¹ᵁ p.1.1 := inf_le_left.trans inf_le_right
    have e : composeFamily h φ.1 ψ.1 p = φ.1 ⟨(T, p.1.2), p.2.1, hWT⟩ ∘ₗ
        ψ.1 ⟨(p.1.1, T), inf_le_left.trans inf_le_left, hTS⟩ :=
      LinearMap.ext fun m => composeFamily_apply_of_le h φ ψ p
        (inf_le_left.trans inf_le_left) hTS hWT m
    rw [e]
    have hφ : IsOrderLE ((mulHom Y T).comp (pullbackSections g hTS))
        ((mulHom X p.1.2).comp (pullbackSections (f ≫ g) p.2.2)) a
        (φ.1 ⟨(T, p.1.2), p.2.1, hWT⟩) :=
      IsOrderLE.change (pullbackSections g hTS) (fun _ => rfl)
        (fun c => congrArg (mulHom X p.1.2) (pullbackSections_comp hWT hTS p.2.2 c))
        (ha ⟨(T, p.1.2), p.2.1, hWT⟩ (hp.trans inf_le_left))
    exact hφ.comp (hb ⟨(p.1.1, T), inf_le_left.trans inf_le_left, hTS⟩ inf_le_right)

/-- **Composition of differential operators along `f` and along `g`.** -/
def composeOperators (h : U ≤ f.left ⁻¹ᵁ V₀) :
    (functionSetting f).operators U →+ (functionSetting g).operators V₀ →+
      (functionSetting (f ≫ g)).operators U :=
  AddMonoidHom.mk' (fun φ => AddMonoidHom.mk'
    (fun ψ => ⟨composeFamily h φ.1 ψ.1, composeFamily_mem h φ ψ⟩)
    fun _ _ => Subtype.ext (funext fun _ => LinearMap.comp_add _ _ _))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (funext fun _ => LinearMap.add_comp _ _ _)

/-- The composite through any open of `V₀` between. -/
lemma composeOperators_apply_of_le (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) (p : OperatorIndex (f ≫ g).left.base U)
    {V : Y.left.Opens} (hV : V ≤ V₀) (hVS : V ≤ g.left ⁻¹ᵁ p.1.1) (hWV : p.1.2 ≤ f.left ⁻¹ᵁ V)
    (m : Γ(Z.left, p.1.1)) :
    (composeOperators h φ ψ).1 p m =
      φ.1 ⟨(V, p.1.2), p.2.1, hWV⟩ (ψ.1 ⟨(p.1.1, V), hV, hVS⟩ m) :=
  composeFamily_apply_of_le h φ ψ p hV hVS hWV m

/-- Composition commutes with restriction on the source. -/
lemma restrict_composeOperators {U' : X.left.Opens} (hU : U' ≤ U) (h : U ≤ f.left ⁻¹ᵁ V₀)
    (φ : (functionSetting f).operators U) (ψ : (functionSetting g).operators V₀) :
    (functionSetting (f ≫ g)).restrict hU (composeOperators h φ ψ) =
      composeOperators (hU.trans h) ((functionSetting f).restrict hU φ) ψ :=
  rfl

/-- Composition with a restricted operator of the second map. -/
lemma composeOperators_restrict {V₁ : Y.left.Opens} (hV : V₁ ≤ V₀) (h : U ≤ f.left ⁻¹ᵁ V₁)
    (h' : U ≤ f.left ⁻¹ᵁ V₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) :
    composeOperators h φ ((functionSetting g).restrict hV ψ) = composeOperators h' φ ψ :=
  OperatorSetting.operators_ext fun p m => (composeOperators_apply_of_le h' φ ψ p
    (inf_le_left.trans hV) inf_le_right (middleLeft h p).2.2 m).symm

/-- Composition is linear over `D_X`. -/
lemma transferPostcompose_composeOperators (h : U ≤ f.left ⁻¹ᵁ V₀)
    (Q : differentialOperatorsOn X U) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) :
    transferPostcompose (f ≫ g) Q (composeOperators h φ ψ) =
      composeOperators h (transferPostcompose f Q φ) ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

/-- Composition is linear over `D_Z`. -/
lemma transferPrecompose_composeOperators {S₀ : Z.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (hS : V₀ ≤ g.left ⁻¹ᵁ S₀) (hUS : U ≤ (f ≫ g).left ⁻¹ᵁ S₀)
    (P : differentialOperatorsOn Z S₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) :
    transferPrecompose (f ≫ g) hUS P (composeOperators h φ ψ) =
      composeOperators h φ (transferPrecompose g hS P ψ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  refine ((composeOperators_apply_of_le h φ (transferPrecompose g hS P ψ) p
    (V := V₀ ⊓ g.left ⁻¹ᵁ (p.1.1 ⊓ S₀)) inf_le_left (fun y hy => hy.2.1)
    (middleLeft h (OperatorSetting.shrink hUS p)).2.2 m).trans ?_).symm
  rfl

/-- Composition is balanced over `D_Y`. -/
theorem composeOperators_transferPrecompose (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y V₀) (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V₀) :
    composeOperators h (transferPrecompose f h P φ) ψ =
      composeOperators h φ (transferPostcompose g P ψ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  let p₁ : OperatorIndex f.left.base U := OperatorSetting.shrink h (middleLeft h p)
  change φ.1 p₁ (P.1 ⟨p₁.1.1, inf_le_right⟩
      (restrictSections Y inf_le_left (ψ.1 (middleRight p) m))) = _
  refine Eq.trans ?_ (composeOperators_apply_of_le h φ (transferPostcompose g P ψ) p (V := p₁.1.1)
    inf_le_right (inf_le_left.trans inf_le_right) p₁.2.2 m).symm
  refine congrArg (φ.1 p₁) (congrArg (P.1 ⟨p₁.1.1, inf_le_right⟩) ?_)
  exact (ψ.2.1 (middleRight p) ⟨(p.1.1, p₁.1.1), inf_le_right, inf_le_left.trans inf_le_right⟩
    le_rfl inf_le_left m).trans (congrArg _ (restrictSections_self Z _ m))

/-- **Pullbacks of functions compose.** -/
theorem composeOperators_pullbackOperator (h : U ≤ f.left ⁻¹ᵁ V₀) :
    composeOperators h (pullbackOperator f U) (pullbackOperator g V₀) =
      pullbackOperator (f ≫ g) U :=
  OperatorSetting.operators_ext fun p m =>
    (pullbackSections_comp (middleLeft h p).2.2 inf_le_right p.2.2 m).symm

end ClassicalLanglands
