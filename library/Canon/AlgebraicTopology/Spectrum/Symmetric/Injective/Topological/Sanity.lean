import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective.Topological

universe u

namespace SymmetricSpectrum.InjectiveTopologicalSanity

open CategoryTheory HomotopicalAlgebra

/-- The one-point order `PUnit` as a successor order (`succ` the identity). -/
@[instance_reducible] def punitSuccOrder : SuccOrder PUnit.{u + 1} where
  succ := id
  le_succ _ := le_rfl
  max_of_succ_le _ _ _ := le_rfl
  succ_le_of_lt h := absurd h (lt_irrefl _)

attribute [local instance] punitSuccOrder

/-- An identity is a relative cell complex with no cells, indexed by `PUnit`. -/
def noCells {C : Type*} [Category C] {α : Type*} {A B : α → C} (g : (i : α) → A i ⟶ B i)
    (X : C) : RelativeCellComplex.{u} (fun (_ : PUnit.{u + 1}) => g) (𝟙 X) where
  toTransfiniteCompositionOfShape :=
    (MorphismProperty.TransfiniteCompositionOfShape.id (W := ⊤) X).toTransfiniteCompositionOfShape
      |>.ofOrderIso { toEquiv := Equiv.ofUnique PUnit.{u + 1} (Fin 1)
                      map_rel_iff' := iff_of_true (le_of_eq (Subsingleton.elim _ _))
                        (le_of_eq (Subsingleton.elim _ _)) }
  attachCells j hj := (hj fun b _ => (Subsingleton.elim b j).le).elim

/-- An identity of spaces is a cofibration (a relative cell complex with no cells). -/
theorem cellCofibrations_id (X : TopCat.{u}) : TopCat.cellCofibrations (𝟙 X) :=
  MorphismProperty.le_retracts _ _ ⟨PUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨noCells (fun n : ℕ => TopCat.diskBoundaryInclusion.{u} n) X⟩⟩

/-- A continuous map with a continuous two-sided inverse is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    have h' := congrArg (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ g)
      fun _ _ p => ZerothHomotopy.sound (p.map g.continuous)) h
    have h'' : ZerothHomotopy.mk (g (f a)) = ZerothHomotopy.mk (g (f b)) := h'
    rwa [hgf, hgf] at h''
  · induction b with | mk b => ?_
    exact ⟨ZerothHomotopy.mk (g b), congrArg ZerothHomotopy.mk (hfg b)⟩
  · induction a using Quotient.ind with | _ a => ?_
    induction b using Quotient.ind with | _ b => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have e : ∀ c : C(Fin n → unitInterval, X), g.comp (f.comp c) = c := fun c =>
      ContinuousMap.ext fun t => hgf _
    refine Quotient.sound ⟨?_⟩
    have H' := H.compContinuousMap g
    rw [e a.1, e b.1] at H'
    exact H'
  · induction b using Quotient.ind with | _ b => ?_
    refine ⟨Quotient.mk _ ⟨g.comp b.1, fun t ht => by
      simp only [ContinuousMap.comp_apply]; rw [b.2 t ht, hgf]⟩, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => hfg _))

/-- The map from the real line to the point is a weak homotopy equivalence (`ℝ` is path
connected, and any two maps into `ℝ` agreeing on a set are homotopic rel it, by the affine
homotopy). -/
theorem isWeakHomotopyEquiv_real_toPUnit :
    (ContinuousMap.const ℝ PUnit.unit).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact ZerothHomotopy.sound (PathConnectedSpace.joined a b).somePath
  · induction b with | mk b => ?_
    exact ⟨ZerothHomotopy.mk 0, rfl⟩
  · induction a using Quotient.ind with | _ a => ?_
    induction b using Quotient.ind with | _ b => ?_
    refine Quotient.sound ⟨{
      toFun := fun p => (1 - (p.1 : ℝ)) * a.1 p.2 + (p.1 : ℝ) * b.1 p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      map_one_left := fun y => by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      prop' := fun t y hy => ?_ }⟩
    change (1 - (t : ℝ)) * a.1 y + (t : ℝ) * b.1 y = a.1 y
    rw [a.2 y hy, b.2 y hy]
    ring
  · induction b using Quotient.ind with | _ b => ?_
    exact ⟨Quotient.mk _ GenLoop.const, rfl⟩

/-- The map from the indiscrete space on `Z` to the point. -/
def trivialToPt (Z : Type) : TopCat.trivial.obj Z ⟶ TopCat.of PUnit :=
  TopCat.ofHom (X := TopCat.trivial.obj Z) (Y := PUnit) ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The map from the indiscrete space on a nonempty `Z` to the point lifts against every
boundary inclusion `∂Dⁿ ⟶ Dⁿ`. -/
theorem rlp_trivialToPt (Z : Type) [Nonempty Z] :
    (MorphismProperty.ofHoms fun n : ℕ => TopCat.diskBoundaryInclusion.{0} n).rlp
      (trivialToPt Z) := by
  rintro _ _ _ ⟨n⟩
  have hi : Function.Injective (TopCat.diskBoundaryInclusion.{0} n) :=
    (TopCat.mono_iff_injective _).1 inferInstance
  exact ⟨fun {top _} _ => ⟨⟨{
    l := TopCat.ofHom (Y := TopCat.trivial.obj Z) ⟨Function.extend
      (TopCat.diskBoundaryInclusion.{0} n) top (fun _ => Classical.arbitrary Z), continuous_top⟩
    fac_left := TopCat.ext fun x =>
      hi.extend_apply (ConcreteCategory.hom top) (fun _ => Classical.arbitrary Z) x
    fac_right := TopCat.ext fun _ => rfl }⟩⟩⟩

/-- Every cofibration of spaces is injective (it lifts against maps from indiscrete
spaces to the point, which detect injectivity). -/
theorem injective_of_cellCofibrations {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : TopCat.cellCofibrations f) : Function.Injective f := by
  have key : TopCat.cellCofibrations.{0} ≤
      (MorphismProperty.ofHoms fun n : ℕ => TopCat.diskBoundaryInclusion.{0} n).rlp.llp := by
    refine MorphismProperty.retracts_le_iff.2 ?_
    rintro _ _ f ⟨J, _, _, _, _, ⟨c⟩⟩
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ J _
      (MorphismProperty.TransfiniteCompositionOfShape.mem _
        ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
          (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _))))
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun x => isEmptyElim x
  · let u : X ⟶ TopCat.trivial.obj X :=
      TopCat.ofHom (Y := TopCat.trivial.obj X) ⟨id, continuous_top⟩
    have := key _ hf (trivialToPt X) (rlp_trivialToPt X)
    have sq : CommSq u f (trivialToPt X)
        (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) := ⟨TopCat.ext fun _ => rfl⟩
    intro x y h
    have h1 : sq.lift (f x) = sq.lift (f y) := by rw [h]
    exact (ConcreteCategory.congr_hom sq.fac_left x).symm.trans
      (h1.trans (ConcreteCategory.congr_hom sq.fac_left y))

end SymmetricSpectrum.InjectiveTopologicalSanity

namespace SymmetricSpectrum

open CategoryTheory

/-- Test (spaces): every identity of a symmetric spectrum of spaces is a level acyclic
cofibration: each level `𝟙 Xₙ` is a cofibration (no cells) and a weak homotopy equivalence. -/
theorem levelAcyclicCofibrationsOfSpaces_id :
    ∀ X : SymmetricSpectrum.{u}, levelAcyclicCofibrationsOfSpaces (𝟙 X) := fun X =>
  ⟨fun n => InjectiveTopologicalSanity.cellCofibrations_id (TopCat.of (X.X n)),
    fun _ => InjectiveTopologicalSanity.isWeakHomotopyEquiv_of_inverse _ (ContinuousMap.id _)
      (fun _ => rfl) (fun _ => rfl)⟩

/-- Near miss (a level equivalence that is no level cofibration): the map from the symmetric
spectrum with the real line `ℝ` (based at `0`, trivial actions, structure maps constant at `0`)
in every level to the one-point spectrum is a level equivalence (`ℝ → ∗` is a weak homotopy
equivalence), and it is not a level acyclic cofibration: its level maps `ℝ → ∗` are not
injective, so no cofibrations. -/
theorem exists_levelEquivalences_not_levelAcyclicCofibrationsOfSpaces :
    ∃ (X Y : SymmetricSpectrum.{0}) (f : X ⟶ Y),
      levelEquivalences f ∧ ¬ levelAcyclicCofibrationsOfSpaces f := by
  let X : SymmetricSpectrum.{0} :=
    { X := fun _ => ℝ
      cg := fun _ => inferInstance
      wh := fun _ _ f => (isCompact_range f.continuous).isClosed
      base := fun _ => 0
      act := fun _ => 1
      act_base := fun _ _ => rfl
      σ := fun _ _ _ => 0
      kcont_σ := fun _ => Continuous.continuousGeneratedBy continuous_const
      σ_base := fun _ _ => rfl
      σ_infty := fun _ _ => rfl
      equivariant := fun n m _ τ x p => by
        rcases m with _ | m
        · rw [Subsingleton.elim τ 1, map_one]
          rfl
        · have h : ∀ q : OnePoint.sphere (m + 1),
              SymmetricSpectrum.iterStructureMap (X := fun _ => ℝ) (fun _ => 0)
                (fun _ _ _ => 0) n (m + 1) x q = 0 := fun q => by
            induction q using OnePoint.rec <;> rfl
          exact (h _).trans (h _).symm }
  let Y : SymmetricSpectrum.{0} :=
    { X := fun _ => PUnit
      cg := fun _ => inferInstance
      wh := fun _ _ _ => isClosed_discrete _
      base := fun _ => PUnit.unit
      act := fun _ => 1
      act_base := fun _ _ => rfl
      σ := fun _ _ _ => PUnit.unit
      kcont_σ := fun _ => Continuous.continuousGeneratedBy continuous_const
      σ_base := fun _ _ => rfl
      σ_infty := fun _ _ => rfl
      equivariant := fun _ _ _ _ _ _ => rfl }
  let f : X ⟶ Y :=
    ⟨fun _ => ContinuousMap.const _ PUnit.unit, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  refine ⟨X, Y, f, fun n => ?_, fun h => ?_⟩
  · exact InjectiveTopologicalSanity.isWeakHomotopyEquiv_real_toPUnit
  · have hinj := InjectiveTopologicalSanity.injective_of_cellCofibrations (h.1 0)
    exact zero_ne_one (hinj (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) rfl)

end SymmetricSpectrum
