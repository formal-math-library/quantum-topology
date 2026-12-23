/-
The category of a quantum group at a level is equivalent to a unitary category.
-/
import Canon.Bridge.Proofs.QuantumGroup.UnitaryModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.EquivalenceValue
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.ReshetikhinTuraev.Tilting.Proofs.Positive
import Canon.Tilting.Modular.Proofs

/-!
# The unitary category of a level

The category of the quantum group of a simple Lie algebra at a level, `k = 0` included, is
braided equivalent to a unitary category with positive dimensions, and the equivalence preserves
the twists.

## Main results

* `ReshetikhinTuraev.map_twist_of_isModular`: braided functors preserve the twists.
* `ReshetikhinTuraev.exists_unitaryEquivalence_quantumGroupCategory`: the unitary category.
-/

noncomputable section

open QuantumGroup CategoryTheory MonoidalCategory Limits

universe v₁ v₂ u₁ u₂

namespace ReshetikhinTuraev

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A functor to the quotient of the tilting modules by the negligible morphisms is one to the
category of the quantum group, for every braiding of the R-matrix on it. -/
theorem exists_functor_quotient_of_eq_isTilting (C : CartanDatum I) [Fact C.IsFiniteType] (s : ℂˣ)
    [BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
    (hθ : Tilting.IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))))
    [P.IsMonoidal] (hP : P = Tilting.isTilting C (s ^ C.index))
    (J : TensorIdeal ℂ P.FullSubcategory)
    (hJ : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho) (f ≫ g).hom.1 = 0)
    [b : BraidedCategory J.Quotient]
    (hb : ∀ w : List I, C.IsLongestWord w → ∀ X Y : P.FullSubcategory,
      ∃ c : X ⊗ Y ⟶ Y ⊗ X, c.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
        (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj Y)).hom = J.quotientFunctor.map c)
    {V : Type u₁} [Category.{v₁} V] [Preadditive V] [Linear ℂ V] [MonoidalCategory V]
    [BraidedCategory V]
    (F : V ⥤
      (TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory).Quotient)
    [F.Braided] (hF : F.IsEquivalence) (hF' : F.Additive) (hF'' : F.Linear ℂ) :
    ∃ (G : V ⥤ J.Quotient) (_ : G.Braided), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ := by
  subst hP
  obtain rfl := Tilting.eq_negligible_of_forall_mem_iff_trace_comp_eq_zero C (s ^ C.index) J hJ
  obtain ⟨w, hw⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C (Fact.out : C.IsFiniteType)
  have : TensorIdeal.Quotient.braidedCategory _ = b :=
    BraidedCategory.eq_of_braiding_eq _ _ fun X Y => by
      obtain ⟨c, hc, e⟩ := hb w hw X.as Y.as
      apply Iso.ext
      refine (congrArg (TensorIdeal.quotientFunctor _).map ?_).trans e.symm
      apply ObjectProperty.hom_ext
      apply Hopf.FDRep.hom_ext
      exact (hθ.braiding_hom_val hw X.as Y.as).trans hc.symm
  subst this
  exact ⟨F, inferInstance, hF, hF', hF''⟩

/-- A braided linear functor between modular categories with positive dimensions preserves the
twists. -/
theorem map_twist_of_isModular {Q : Type u₂} [Category.{v₂} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hmod : TensorCat.IsModular ℂ θ)
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (hpU : Canon.HasPositiveDimensions U) (F : U ⥤ Q) [F.Braided] [F.Additive] [F.Linear ℂ]
    (Y : U) : F.map (Canon.RibbonCategory.twist Y).hom = θ.hom.app (F.obj Y) := by
  have hF : TensorCat.IsFusion ℂ Q := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ Q := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory Q :=
    { toRightRigidCategory := ‹RightRigidCategory Q›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  have hrib := hmod.1.2
  let := TensorCat.toOtherRibbonCategory θ hrib
  have : Canon.IsModularCategory ℂ Q := hmod.toOtherModular ℂ
  have hpQ : Canon.HasPositiveDimensions Q := fun X hX => by
    obtain ⟨r, hr, hd⟩ := hpos X hX
    refine ⟨r, hr, ?_⟩
    rw [TensorCat.catDim_toOtherRibbonCategory _ hrib X, ← hd]
    exact (TensorCat.endScalar_smul_id_eq hF.unit_end (TensorCat.ribbonDim _ X)).symm
  exact Canon.map_twist_of_braided hpU hpQ F Y

open Tilting in
/-- For the category of the quantum group of a simple Lie algebra at a level, `k = 0` included,
with a modular structure of the R-matrix, there is a unitary modular category with positive
dimensions and a braided linear equivalence from it to the category which preserves the twists;
the dimensions of the simple objects of the category are positive. -/
theorem exists_unitaryEquivalence_quantumGroupCategory (C : CartanDatum I) (hC : C.IsSimple)
    (k : ℕ) (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [bQ : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (G : U ⥤ quantumGroupCategory C (s ^ C.index)) (_ : G.Braided),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
        (∀ Y, G.map (Canon.RibbonCategory.twist Y).hom = θ.hom.app (G.obj Y)) ∧
        ∀ X : quantumGroupCategory C (s ^ C.index), Simple X →
          ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have hκ : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ _
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by rw [hs, Nat.cast_add]
  obtain ⟨_, _, _, θ₀, hrib, -⟩ := isModular_quotient_negligible_proved C hC _ hκ s hs'
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, F, _, hU, hpU, hF, hF', hF''⟩ :=
    Tilting.exists_equivalence_levelCategory hC k hs hrib
  obtain ⟨G, iG, hG, hG', hG''⟩ : ∃ (G : U ⥤ quantumGroupCategory C (s ^ C.index))
      (_ : G.Braided), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ :=
    exists_functor_quotient_of_eq_isTilting C s θ₀ hrib
    (quantumGroupCategory.tilting C (s ^ C.index))
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hC.1)
    (quantumGroupCategory.negligible C (s ^ C.index))
    (fun _ _ f =>
      quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C (s ^ C.index) hC.1 f)
    (b := bQ)
    (fun w hw X Y => (hθ.forall_isLongestWord w hw X Y).1) F hF hF' hF''
  have hα := alcove_lacingNumber_mul_eq_levelWeights C hC k
  obtain ⟨-, -, -, hE⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs'
  have hpos : ∀ X : quantumGroupCategory C (s ^ C.index), Simple X →
      ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r := fun X hX => by
    obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hE X hX
    exact ⟨_, sinWeylDim_pos_of_mem_levelWeights C hC k (hα ▸ hx),
      (TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e).trans
        ((quantumGroupCategory.ribbonScalarDim_functor_obj C s hθ T).trans
          (quantumGroupCategory.trace_id_eq_sinWeylDim C hC hκ hs' hx hT))⟩
  exact ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, G, iG, hU, hpU, hG, hG', hG'',
    map_twist_of_isModular hmod hpos hpU G, hpos⟩

end ReshetikhinTuraev

end
