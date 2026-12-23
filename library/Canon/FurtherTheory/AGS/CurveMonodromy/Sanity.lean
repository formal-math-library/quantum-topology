import Canon.AGS.Monodromy.Sanity
import Canon.DefectTQFT.AGS.CurveMonodromy.Sanity
import Canon.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.DefectTQFT.AGS.FramingValues
import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Lemmas.DefectTQFT.AGS.InvolutiveStrand
import Canon.Lemmas.FurtherTheory.AGS.CrossedThree
import Canon.Lemmas.FurtherTheory.AGS.GraphStarExists
import Canon.Lemmas.FurtherTheory.AGS.InducedComparison
import Canon.Lemmas.FurtherTheory.AGS.LoopAlgebraAction
import Canon.Lemmas.FurtherTheory.AGS.PathRoot
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SingleBraiding

/-!
# Tests for monodromies of elements of the fundamental group

* Every loop has an inverse matrix, so for a root of the ribbon element every element has exactly
  one monodromy; without the ribbon condition none.
* The product law: for reduced words the monodromy of a product is `κ^(±1)` times the product.
* A letter has the normalised matrix, inverse elements have inverse matrices, the loop around the
  cilium has the monodromy of the source in every genus, and on the torus `b a` and the commutator
  have the powers `-1` and `3`, with a marked point `l b a` has the power `-2`.
* With the weight of its ends a monodromy is the family in powers of the twist, and the quantum
  characters of a loop are the q-traces of its matrices in the coend.
* Another root of the ribbon element multiplies all monodromies but that of the trivial element by
  the same sign and leaves the quantum characters as they are.  Every root has the normalisation of
  the source up to signs, is unitary and has the positivity of the source for an adjoint of its
  kind; for `ℤ/3` exactly one has it without signs, and with it every element has exactly one
  monodromy.
* Endomorphisms compose, the identity lifts the identity, and for the automorphisms that fix the
  loop around the cilium the two normalisations agree.
* An endomorphism that carries the monodromies of the loops right need not be a lift.
* On the torus of the semions the twist about `a` lifts, and in one direction only.
* In the crossed sets of the Heisenberg group of order `27` the first letter acts first and the
  weight is seen.
-/

namespace FurtherTheory.AGS.CurveMonodromySanity

open CategoryTheory MonoidalCategory BraidedCategory MomentMapModels CategoryTheory.CrossedRel
open _root_.AGS _root_.AGS.MonodromySanity
open DefectTQFT (exponentSum)
open DefectTQFT.AGS (turnSum turnWeight endWeight boundaryWord)

attribute [local instance] MomentMapModels.isLeftAdjoint_actionLeft_unit

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ} {P : GluingPattern n}
  {κ θ : 𝟭 C ≅ 𝟭 C}

/-- The loops of the coend as invertible matrices. -/
theorem exists_coendUnits (F : CoendAlgebra C) (P : GluingPattern n) :
    ∃ x : Fin n → (Monodromy (GluingPattern.algebra P F).X)ˣ, ∀ i, (x i).1 = generator P F i :=
  ⟨fun i => (isUnit_generator P F i).unit, fun _ => rfl⟩

/-- For a root of the ribbon element every element has exactly one monodromy. -/
theorem existsUnique_path : TensorCat.IsRibbon (κ ≪≫ κ).symm →
    ∀ w, ∃! M, IsPathMonodromy κ P F w M := fun hr w => by
  obtain ⟨x, hx⟩ := exists_coendUnits F P
  have h := (isPathMonodromy_iff κ w _).2 ⟨hr, x, hx, rfl⟩
  exact ⟨_, h, fun M hM => isPathMonodromy_unique hM h⟩

/-- Monodromies exist only for a root of a ribbon element. -/
theorem path_isRibbon : ∀ (w : FreeGroup (Fin n)) (M : Monodromy (GluingPattern.algebra P F).X),
    IsPathMonodromy κ P F w M → TensorCat.IsRibbon (κ ≪≫ κ).symm := fun _ _ h => h.1

/-- A letter has the normalised matrix of its loop. -/
theorem path_letter (hr : TensorCat.IsRibbon (κ ≪≫ κ).symm) (i : Fin n)
    (M : Monodromy (GluingPattern.algebra P F).X) :
    IsPathMonodromy κ P F (FreeGroup.of i) M ↔ M = loopMonodromy κ P F i := by
  obtain ⟨x, hx⟩ := exists_coendUnits F P
  have h : IsPathMonodromy κ P F (FreeGroup.of i) (loopMonodromy κ P F i) := by
    refine (isPathMonodromy_iff κ _ _).2 ⟨hr, x, hx, ?_⟩
    rw [show turnSum P (FreeGroup.of i).toWord - exponentSum (FreeGroup.of i) = -1 by
      simp [turnSum, exponentSum], FreeGroup.lift_apply_of, hx, loopMonodromy_eq_scale hr]
  exact ⟨fun hM => isPathMonodromy_unique hM h, fun e => e ▸ h⟩

/-- The trivial element has the unit matrix. -/
theorem path_one (hr : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    (M : Monodromy (GluingPattern.algebra P F).X) : IsPathMonodromy κ P F 1 M ↔ M = 1 := by
  obtain ⟨x, hx⟩ := exists_coendUnits F P
  have h : IsPathMonodromy κ P F 1 1 := by
    refine (isPathMonodromy_iff κ _ _).2 ⟨hr, x, hx, ?_⟩
    rw [map_one, Units.val_one, show turnSum P (1 : FreeGroup (Fin n)).toWord - exponentSum 1 = 0 by
      simp [turnSum, exponentSum], Monodromy.scale_zero]
  exact ⟨fun hM => isPathMonodromy_unique hM h, fun e => e ▸ h⟩

/-- The weights of two words placed one after the other. -/
theorem turnSum_append {w₁ w₂ : FreeGroup (Fin n)} {x y : Fin n × Bool}
    (h : (w₁ * w₂).toWord = w₁.toWord ++ w₂.toWord) (hx : w₁.toWord.getLast? = some x)
    (hy : w₂.toWord.head? = some y) :
    turnSum P (w₁ * w₂).toWord = turnSum P w₁.toWord + turnWeight P x y + turnSum P w₂.toWord := by
  obtain ⟨A, hA⟩ : ∃ A, w₁.toWord = A ++ [x] := List.getLast?_eq_some_iff.1 hx
  obtain ⟨B, hB⟩ : ∃ B, w₂.toWord = y :: B := List.head?_eq_some_iff.1 hy
  have hxy : FreeGroup.IsReduced [x, y] := by
    have hr : FreeGroup.IsReduced (w₁.toWord ++ w₂.toWord) := h ▸ FreeGroup.isReduced_toWord
    refine hr.infix ?_
    exact ⟨A, B, by simp [hA, hB]⟩
  have ht : turnWeight P x y = DefectTQFT.turn (sourcePosition P) x y := by
    have e := turnSum_eq P [x, y] hxy
    simpa [turnSum, DefectTQFT.turnSum] using e
  rw [ht, turnSum_eq P _ FreeGroup.isReduced_toWord, turnSum_eq P _ FreeGroup.isReduced_toWord,
    turnSum_eq P _ FreeGroup.isReduced_toWord, h, hA, hB, DefectTQFT.turnSum_append]

/-- **The product law.** -/
theorem path_mul : ∀ {w₁ w₂ : FreeGroup (Fin n)} {x y : Fin n × Bool},
    (w₁ * w₂).toWord = w₁.toWord ++ w₂.toWord → w₁.toWord.getLast? = some x →
    w₂.toWord.head? = some y → ∀ {M₁ M₂ : Monodromy (GluingPattern.algebra P F).X},
    IsPathMonodromy κ P F w₁ M₁ → IsPathMonodromy κ P F w₂ M₂ →
    IsPathMonodromy κ P F (w₁ * w₂) (Monodromy.scale κ (turnWeight P x y) (M₁ * M₂)) := by
  intro w₁ w₂ x y h hx hy M₁ M₂ h₁ h₂
  obtain ⟨hr, u, hu, rfl⟩ := (isPathMonodromy_iff κ w₁ M₁).1 h₁
  obtain ⟨-, u', hu', rfl⟩ := (isPathMonodromy_iff κ w₂ M₂).1 h₂
  obtain rfl : u = u' := funext fun i => Units.ext ((hu i).trans (hu' i).symm)
  refine (isPathMonodromy_iff κ _ _).2 ⟨hr, u, hu, ?_⟩
  let z : ℤ → (Monodromy (GluingPattern.algebra P F).X)ˣ := Monodromy.scalarUnit κ
  have hs : ∀ (p : ℤ) (X : (Monodromy (GluingPattern.algebra P F).X)ˣ),
      Monodromy.scale κ p X.1 = (X * z p).1 := fun p X => (Monodromy.mul_scale_one κ p X.1).symm
  simp only [hs, ← Units.val_mul]
  refine congrArg Units.val ?_
  rw [_root_.map_mul, turnSum_append h hx hy, DefectTQFT.exponentSum_mul]
  simp only [_root_.mul_assoc]
  congr 1
  rw [← _root_.mul_assoc (z _) (FreeGroup.lift u w₂), (commute_scalarUnit_lift κ hu _ w₂).eq,
    _root_.mul_assoc, scalarUnit_mul, scalarUnit_mul]
  congr 2
  ring

/-- Inverse elements have inverse matrices. -/
theorem path_inv {w : FreeGroup (Fin n)} {M M' : Monodromy (GluingPattern.algebra P F).X}
    (h : IsPathMonodromy κ P F w M) (h' : IsPathMonodromy κ P F w⁻¹ M') :
    M * M' = 1 ∧ M' * M = 1 := by
  obtain ⟨-, u, hu, rfl⟩ := (isPathMonodromy_iff κ w M).1 h
  obtain ⟨-, u', hu', rfl⟩ := (isPathMonodromy_iff κ w⁻¹ M').1 h'
  obtain rfl : u = u' := funext fun i => Units.ext ((hu i).trans (hu' i).symm)
  let z : ℤ → (Monodromy (GluingPattern.algebra P F).X)ˣ := Monodromy.scalarUnit κ
  have hs : ∀ (p : ℤ) (X : (Monodromy (GluingPattern.algebra P F).X)ˣ),
      Monodromy.scale κ p X.1 = (X * z p).1 := fun p X => (Monodromy.mul_scale_one κ p X.1).symm
  have hT : turnSum P w⁻¹.toWord - exponentSum w⁻¹ = -(turnSum P w.toWord - exponentSum w) := by
    rw [turnSum_eq P _ FreeGroup.isReduced_toWord, turnSum_eq P _ FreeGroup.isReduced_toWord,
      FreeGroup.toWord_inv, DefectTQFT.turnSum_invRev, show exponentSum w⁻¹ = -exponentSum w by
        simp [exponentSum]]
    ring
  have hz : ∀ p, z p * z (-p) = 1 := fun p => by
    rw [scalarUnit_mul, add_neg_cancel]
    exact Units.ext (Monodromy.scale_zero κ 1)
  simp only [hs, hT, ← Units.val_mul, _root_.map_inv]
  constructor <;> refine Eq.trans (congrArg Units.val ?_) Units.val_one
  · rw [_root_.mul_assoc, ← _root_.mul_assoc (z _),
      ((commute_scalarUnit_lift κ hu _ w).inv_right).eq, _root_.mul_assoc, hz, _root_.mul_one,
      mul_inv_cancel]
  · rw [_root_.mul_assoc, ← _root_.mul_assoc (z _), (commute_scalarUnit_lift κ hu _ w).eq,
      _root_.mul_assoc, scalarUnit_mul, neg_add_cancel,
      show Monodromy.scalarUnit κ 0 = 1 from Units.ext (Monodromy.scale_zero κ 1), _root_.mul_one,
      inv_mul_cancel]

/-- With the weight of its ends a monodromy is the family of the element in powers of the twist,
which does not see the root. -/
theorem path_twist : ∀ {w : FreeGroup (Fin n)} {M : Monodromy (GluingPattern.algebra P F).X},
    κ ≪≫ κ = θ.symm → IsPathMonodromy κ P F w M →
    DefectTQFT.AGS.IsCurveMonodromy θ P F w (Monodromy.scale κ (endWeight P w) M) :=
  fun hκ hM => isCurveMonodromy_scale hκ hM

/-- The quantum characters of a loop are the q-traces of its matrices in the coend. -/
theorem character_letter : ∀ {i : Fin n} {M : Monodromy (GluingPattern.algebra P F).X},
    κ ≪≫ κ = θ.symm → IsPathMonodromy κ P F (FreeGroup.of i) M →
    ∀ X, quantumCharacter κ M X = quantumTrace θ (generator P F i) X := by
  intro i M hκ hM X
  obtain rfl := (path_letter hM.1 i M).1 hM
  rw [quantumCharacter, scale_loopMonodromy hM.1, hκ, Iso.symm_symm_eq]

/-- The identity lifts the identity. -/
theorem endomorphism_id (hr : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm) :
    IsMonodromyEndomorphism θ P F (MonoidHom.id _) (𝟙 (GluingPattern.algebra P F)) := by
  choose M hM _ using fun w =>
    existsUnique_path (P := P) (F := F) (κ := κ) (by rwa [hκ, Iso.symm_symm_eq]) w
  exact ⟨κ, hκ, M, hM, fun w V => Category.comp_id _⟩

/-- An endomorphism carries the normalised matrix of a loop to the monodromy of its image. -/
theorem endomorphism_loop : ∀ {ρ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    {φ : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F},
    IsMonodromyEndomorphism θ P F ρ φ →
    ∃ κ' : 𝟭 C ≅ 𝟭 C, κ' ≪≫ κ' = θ.symm ∧ ∀ i, IsPathMonodromy κ' P F (ρ (FreeGroup.of i))
      fun V => loopMonodromy κ' P F i V ≫ φ.hom := by
  rintro ρ φ ⟨κ', hκ', M, hM, h⟩
  refine ⟨κ', hκ', fun i => ?_⟩
  rw [← (path_letter (hM 1).1 i (M (FreeGroup.of i))).1 (hM _)]
  rw [show (fun V => M (FreeGroup.of i) V ≫ φ.hom) = M (ρ (FreeGroup.of i)) from funext (h _)]
  exact hM _

/-- Endomorphisms for one root compose in the order of the maps of the free group. -/
theorem endomorphism_comp {ρ ρ' : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    {φ φ' : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}
    {M M' : FreeGroup (Fin n) → Monodromy (GluingPattern.algebra P F).X}
    (hκ : κ ≪≫ κ = θ.symm) (hM : ∀ w, IsPathMonodromy κ P F w (M w))
    (hM' : ∀ w, IsPathMonodromy κ P F w (M' w)) (h : ∀ w V, M w V ≫ φ.hom = M (ρ w) V)
    (h' : ∀ w V, M' w V ≫ φ'.hom = M' (ρ' w) V) :
    IsMonodromyEndomorphism θ P F (ρ.comp ρ') (φ' ≫ φ) := by
  obtain rfl : M = M' := funext fun w => isPathMonodromy_unique (hM w) (hM' w)
  refine ⟨κ, hκ, M, hM, fun w V => ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom) (h' w V)).trans (h (ρ' w) V))

end General

section Root

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {κ κ' : 𝟭 C ≅ 𝟭 C}

/-- **The choice of the root is harmless**: any other root of the same ribbon element is `κ ε` with
`ε² = 1`.  It multiplies the monodromies of all elements but the trivial one by `ε` and leaves their
quantum characters as they are. -/
theorem path_root [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ}
    {P : GluingPattern n} (h : κ ≪≫ κ = κ' ≪≫ κ') :
    ∃ ε : 𝟭 C ≅ 𝟭 C, κ' = κ ≪≫ ε ∧ ε ≪≫ ε = Iso.refl _ ∧ ∀ {w : FreeGroup (Fin n)}, w ≠ 1 →
      ∀ {M M' : Monodromy (GluingPattern.algebra P F).X}, IsPathMonodromy κ P F w M →
        IsPathMonodromy κ' P F w M' → M' = Monodromy.scale ε 1 M ∧
          ∀ X, quantumCharacter κ' M' X = quantumCharacter κ M X := by
  have hc : ∀ X : C, κ.inv.app X ≫ κ'.hom.app X = κ'.hom.app X ≫ κ.inv.app X :=
    fun X => κ'.hom.naturality (κ.inv.app X)
  have hs : ∀ X : C, κ'.hom.app X ≫ κ'.hom.app X = κ.hom.app X ≫ κ.hom.app X :=
    fun X => congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app X) h.symm
  refine ⟨κ.symm ≪≫ κ', by simp, ?_, fun {w} hw {M M'} hM hM' => ?_⟩
  · ext X
    show (κ.inv.app X ≫ κ'.hom.app X) ≫ κ.inv.app X ≫ κ'.hom.app X = 𝟙 X
    rw [Category.assoc, ← reassoc_of% hc X, hs, ← Category.assoc]
    simp
  · have e := isPathMonodromy_root (θ := (κ ≪≫ κ).symm) (Iso.symm_symm_eq _).symm
      (h.symm.trans (Iso.symm_symm_eq _).symm) hw hM hM'
    refine ⟨?_, fun X => ?_⟩
    · rw [e, scale_scale_root h]
      have key : ∀ {V W A : C} (a b c : Aut V) (f : W ⊗ V ⟶ A), b.hom ≫ a.inv = c.hom →
          W ◁ (b ^ (1 : ℤ)).hom ≫ W ◁ (a ^ (-1 : ℤ)).hom ≫ f = W ◁ (c ^ (1 : ℤ)).hom ≫ f :=
        fun {V W A} a b c f e => by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, zpow_one, zpow_one, zpow_neg_one, ← e]
          rfl
      exact funext fun V => key (κ.app V) (κ'.app V) ((κ.symm ≪≫ κ').app V) (M V) (hc V).symm
    · rw [quantumCharacter, quantumCharacter, e, Monodromy.scale_scale, add_neg_cancel,
        Monodromy.scale_zero, h]

/-- **Every root has the normalisation of the source up to signs**: the braiding of `X` and `Y`,
divided by `κ_X κ_Y / κ_(X ⊗ Y)`, is an involution. -/
theorem root_involution (hr : TensorCat.IsRibbon (κ ≪≫ κ).symm) {S : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X}
    (hS : ∀ X Y, S X Y = κ.hom.app (X ⊗ Y) ≫ (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ (β_ X Y).hom)
    (X Y : C) : S X Y ≫ S Y X = 𝟙 (X ⊗ Y) := by
  have ht : κ.inv.app (X ⊗ Y) ≫ κ.inv.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫
    ((κ.inv.app X ≫ κ.inv.app X) ⊗ₘ (κ.inv.app Y ≫ κ.inv.app Y)) := hr.1 X Y
  have h1 : (β_ X Y).hom ≫ κ.hom.app (Y ⊗ X) = κ.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
    κ.hom.naturality (β_ X Y).hom
  have h2 : (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ κ.hom.app (X ⊗ Y) =
      κ.hom.app (X ⊗ Y) ≫ (κ.inv.app X ⊗ₘ κ.inv.app Y) := κ.hom.naturality _
  have h3 : ∀ X Y : C, (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ (β_ X Y).hom =
      (β_ X Y).hom ≫ (κ.inv.app Y ⊗ₘ κ.inv.app X) := fun X Y =>
    BraidedCategory.braiding_naturality _ _
  rw [hS, hS]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3 Y X, reassoc_of% h3 X Y, reassoc_of% h3 Y X]
  rw [tensorHom_comp_tensorHom, ← ht]
  simp

/-- In a unitary modular category every root is unitary, as the source's is. -/
theorem root_unitary {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [TensorCat.DaggerCategory C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [TensorCat.IsFusion ℂ C] [Fintype (TensorCat.SimpleClass C)] {κ : 𝟭 C ≅ 𝟭 C}
    (h : TensorCat.IsModular ℂ (κ ≪≫ κ).symm) (V : C) :
    TensorCat.DaggerCategory.dagger (κ.hom.app V) = κ.inv.app V :=
  dagger_root h V

end Root

section Standard

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {κ θ : 𝟭 C ≅ 𝟭 C}

/-- For lifts, which fix the element around the cilium, the two normalisations agree. -/
theorem endomorphism_iff_induced {g : ℕ} (hr : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm)
    (ρ : MulAut (FreeGroup (Fin (2 * g)))) (hρ : ρ (boundaryWord g) = boundaryWord g)
    (φ : GluingPattern.algebra (DefectTQFT.AGS.standardPattern g) F ⟶
      GluingPattern.algebra (DefectTQFT.AGS.standardPattern g) F) :
    IsMonodromyEndomorphism θ (DefectTQFT.AGS.standardPattern g) F ρ.toMonoidHom φ ↔
      DefectTQFT.AGS.IsInducedEndomorphism θ (DefectTQFT.AGS.standardPattern g) F
        ρ.toMonoidHom φ :=
  (isMonodromyEndomorphism_iff θ ρ hρ φ).trans
    ⟨fun h => h.2.2, fun h => ⟨hr, ⟨κ, hκ⟩, h⟩⟩

/-- The weights around the cilium sum to `4 g - 1`. -/
theorem turnSum_boundaryWord {g : ℕ} (hg : 1 ≤ g) :
    turnSum (GluingPattern.puncturedTorus.rep g) (boundaryWord g).toWord = 4 * g - 1 := by
  obtain ⟨-, -, hred, -⟩ := DefectTQFT.isBoundaryWord_handleBoundary hg
  have hlen : (DefectTQFT.handleBoundary g).length = 4 * g := by
    simp [DefectTQFT.handleBoundary]
  have hne : DefectTQFT.handleBoundary g ≠ [] := by
    rw [← List.length_pos_iff, hlen]; omega
  have hchain : (DefectTQFT.handleBoundary g).IsChain
      (fun x y => DefectTQFT.turn (DefectTQFT.handlePosition g) x y = 1) := by
    refine List.isChain_iff_getElem.2 fun j hj => ?_
    rw [hlen] at hj
    simp only [DefectTQFT.handleBoundary, List.getElem_ofFn]
    rw [DefectTQFT.turn, DefectTQFT.handlePosition_next (g := g)
      (j := (⟨j, by omega⟩ : Fin (4 * g))) (k := (⟨j + 1, hj⟩ : Fin (4 * g)))
      (Nat.mod_eq_of_lt hj).symm, Int.sign_eq_one_iff_pos.2]
    rw [DefectTQFT.handlePosition_letterInv_handleLetter]
    simp only
    rw [Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)]
    omega
  rw [DefectTQFT.turnSum_standard _ FreeGroup.isReduced_toWord,
    DefectTQFT.boundaryWord_eq_handleBoundary, FreeGroup.toWord_mk,
    (hred.infix (List.prefix_append _ _).isInfix).reduce_eq,
    DefectTQFT.turnSum_of_isChain _ hne hchain, hlen]
  push_cast
  ring

/-- **The loop around the cilium has the monodromy of the source in every genus.** -/
theorem path_boundary {g : ℕ} (hg : 1 ≤ g) (M : Monodromy (graphAlgebra F g).X) :
    IsPathMonodromy κ (GluingPattern.puncturedTorus.rep g) F (boundaryWord g) M ↔
      IsBoundaryMonodromy κ F g 0 M := by
  by_cases hr : TensorCat.IsRibbon (κ ≪≫ κ).symm
  swap
  · exact iff_of_false (fun h => hr h.1) fun h => hr h.1
  obtain ⟨x, hx⟩ := exists_coendUnits F (GluingPattern.puncturedTorus.rep g)
  have hv : ∀ i, (x i * Monodromy.scalarUnit κ (-1)).1 =
      loopMonodromy κ (GluingPattern.puncturedTorus.rep g) F i := fun i => by
    show (x i).1 * Monodromy.scale κ (-1) 1 = _
    rw [Monodromy.mul_scale_one, hx, loopMonodromy_eq_scale hr]
  let v : Fin (2 * g) → (Monodromy (graphAlgebra F g).X)ˣ :=
    fun i => x i * Monodromy.scalarUnit κ (-1)
  have e : Monodromy.scale κ (turnSum (GluingPattern.puncturedTorus.rep g) (boundaryWord g).toWord)
      (FreeGroup.lift v (boundaryWord g)).1 = Monodromy.scale κ ((4 * g + (0 : ℕ) : ℤ) - 1)
      (((List.finRange g).map fun i : Fin g => v ⟨2 * i, by omega⟩ * (v ⟨2 * i + 1, by omega⟩)⁻¹ *
        (v ⟨2 * i, by omega⟩)⁻¹ * v ⟨2 * i + 1, by omega⟩).prod.1 *
        ((List.finRange 0).map fun j => loopMonodromy κ (graphPattern g 0) F
          (Fin.natAdd (2 * g) j)).prod) := by
    rw [turnSum_boundaryWord hg]
    simp [boundaryWord, map_list_prod, List.map_map, Function.comp_def]
  rw [isPathMonodromy_iff_of_units hv]
  constructor
  · rintro ⟨-, rfl⟩
    exact ⟨hr, fun i => v ⟨2 * i, by omega⟩, fun i => v ⟨2 * i + 1, by omega⟩, fun i => hv _,
      fun i => hv _, e⟩
  · rintro ⟨-, B, A, hB, hA, rfl⟩
    refine ⟨hr, Eq.trans ?_ e.symm⟩
    obtain rfl : B = fun i : Fin g => v ⟨2 * i, by omega⟩ :=
      funext fun i => Units.ext ((hB i).trans (hv _).symm)
    obtain rfl : A = fun i : Fin g => v ⟨2 * i + 1, by omega⟩ :=
      funext fun i => Units.ext ((hA i).trans (hv _).symm)
    rfl

/-- On the torus `b a` has the power `-1` of `κ` and the commutator the power `3`. -/
theorem path_torus {M : Monodromy (graphAlgebra F 1).X}
    {u : Fin 2 → (Monodromy (graphAlgebra F 1).X)ˣ}
    (hu : ∀ i, (u i).1 = loopMonodromy κ (GluingPattern.puncturedTorus.rep 1) F i) :
    (IsPathMonodromy κ (GluingPattern.puncturedTorus.rep 1) F (FreeGroup.of 0 * FreeGroup.of 1) M →
      M = Monodromy.scale κ (-1) (u 0 * u 1).1) ∧
    (IsPathMonodromy κ (GluingPattern.puncturedTorus.rep 1) F
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1) M →
      M = Monodromy.scale κ 3 (u 0 * (u 1)⁻¹ * (u 0)⁻¹ * u 1).1) := by
  rw [isPathMonodromy_iff_of_units hu, isPathMonodromy_iff_of_units hu]
  constructor <;> rintro ⟨-, rfl⟩
  · simp only [_root_.map_mul, FreeGroup.lift_apply_of]
    exact congrArg (Monodromy.scale κ · _) (by decide)
  · simp only [_root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of]
    exact congrArg (Monodromy.scale κ · _) (by decide)

/-- The example of the source: on the torus with one marked point, whose loop comes after the handle
at the vertex, `l b a` has the monodromy `κ⁻² M(l) M(b) M(a)`. -/
theorem path_marked {M : Monodromy (graphAlgebra F 1 1).X}
    {u : Fin 3 → (Monodromy (graphAlgebra F 1 1).X)ˣ}
    (hu : ∀ i, (u i).1 = loopMonodromy κ (graphPattern 1 1) F i) :
    IsPathMonodromy κ (graphPattern 1 1) F (FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 1) M →
      M = Monodromy.scale κ (-2) (u 2 * u 0 * u 1).1 := by
  rw [isPathMonodromy_iff_of_units hu]
  rintro ⟨-, rfl⟩
  simp only [_root_.map_mul, FreeGroup.lift_apply_of]
  exact congrArg (Monodromy.scale κ · _) (by decide)

/-- On the sphere with two marked points the loop around both has the power `1` of `κ`. -/
theorem path_two_marked {M : Monodromy (graphAlgebra F 0 2).X}
    {u : Fin 2 → (Monodromy (graphAlgebra F 0 2).X)ˣ}
    (hu : ∀ i, (u i).1 = loopMonodromy κ (graphPattern 0 2) F i) :
    IsPathMonodromy κ (graphPattern 0 2) F (FreeGroup.of 0 * FreeGroup.of 1) M →
      M = Monodromy.scale κ 1 (u 0 * u 1).1 := by
  rw [isPathMonodromy_iff_of_units hu]
  rintro ⟨-, rfl⟩
  simp only [_root_.map_mul, FreeGroup.lift_apply_of]
  exact congrArg (Monodromy.scale κ · _) (by decide)

end Standard

section Heisenberg

/-- The twist of degrees of the Heisenberg group, its own framing factor. -/
noncomputable abbrev κ₃ : 𝟭 (CrossedRel Heisenberg) ≅ 𝟭 (CrossedRel Heisenberg) :=
  degreeTwist Heisenberg

/-- The torus. -/
abbrev P₁ : GluingPattern (2 * 1) := GluingPattern.puncturedTorus.rep 1

/-- The word of the two loops of the torus, the first of the pattern first. -/
abbrev ab : FreeGroup (Fin (2 * 1)) := FreeGroup.of 0 * FreeGroup.of 1

/-- The unit of the loop algebra is not empty. -/
theorem exists_unit_point (n : ℕ) (P : GluingPattern n) :
    ∃ q, Hom.rel (MonObj.one (X := (GluingPattern.algebra P (crossedCoend Heisenberg)).X))
      PUnit.unit q :=
  ⟨_, (rel_tensorPowUnit_iff n _).2 ⟨fun _ => 1, rfl⟩⟩

/-- The root is a ribbon root and monodromies exist. -/
theorem exists_path : (κ₃ ≪≫ κ₃ = κ₃.symm) ∧ TensorCat.IsRibbon (κ₃ ≪≫ κ₃).symm ∧
    ∀ w, ∃ M, IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) w M :=
  ⟨degreeTwist_root Heisenberg.cube, isRibbon_root Heisenberg.cube,
    fun w => (existsUnique_path (isRibbon_root Heisenberg.cube) w).exists⟩

/-- A letter has `κ⁻¹` times the matrices of its loop. -/
theorem path_letter_crossed : IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) (FreeGroup.of 0)
    (loopMonodromy κ₃ P₁ (crossedCoend Heisenberg) 0) :=
  (path_letter (isRibbon_root Heisenberg.cube) 0 _).2 rfl

/-- The product of the two loops of the torus has the power `-1` of `κ`. -/
theorem path_product : ∃ u : Fin (2 * 1) →
      (Monodromy (GluingPattern.algebra P₁ (crossedCoend Heisenberg)).X)ˣ,
    (∀ i, (u i).1 = loopMonodromy κ₃ P₁ (crossedCoend Heisenberg) i) ∧
    IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) ab (Monodromy.scale κ₃ (-1) (u 0 * u 1).1) := by
  obtain ⟨M, hM⟩ := exists_path.2.2 ab
  exact ⟨loopUnit κ₃ P₁ _, fun _ => rfl,
    (path_torus (u := loopUnit κ₃ P₁ _) fun _ => rfl).1 hM ▸ hM⟩

/-- The weight is seen: the monodromy of the product is not the bare product. -/
theorem path_weight : ∀ u : Fin (2 * 1) →
      (Monodromy (GluingPattern.algebra P₁ (crossedCoend Heisenberg)).X)ˣ,
    (∀ i, (u i).1 = loopMonodromy κ₃ P₁ (crossedCoend Heisenberg) i) →
    ¬ IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) ab (u 0 * u 1).1 := fun u hu h => by
  have e := (path_torus (M := (u 0 * u 1).1) hu).1 h
  conv_lhs at e => rw [← Monodromy.scale_zero κ₃ (u 0 * u 1).1]
  exact absurd (three_dvd_sub_of_scale_eq Heisenberg.cube (exists_unit_point _ P₁) _ e)
    (by decide)

/-- The first letter acts first: on the free crossed set of degree `1` the monodromy of the
product carries the element of the second loop times that of the first. -/
theorem path_order : ∀ M, IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) ab M →
    IsFreeValue (P := P₁) Heisenberg M fun c => c 1 * c 0 := fun M hM => by
  obtain ⟨hr, x, hx, rfl⟩ := (isPathMonodromy_iff κ₃ ab M).1 hM
  intro v w q
  rw [show turnSum P₁ ab.toWord - exponentSum ab = -3 by decide]
  have hid : ((show Aut (orbit (1 : Heisenberg)) from κ₃.app _) ^ (-3 : ℤ)).hom = 𝟙 _ := by
    rw [show (show Aut (orbit (1 : Heisenberg)) from κ₃.app (orbit (1 : Heisenberg))) = 1 from
      degTwist_app_free Heisenberg, one_zpow]
    rfl
  show Hom.rel ((_ : CrossedRel Heisenberg) ◁ _ ≫ _) _ _ ↔ _
  rw [hid, MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]
  simp only [_root_.map_mul, FreeGroup.lift_apply_of, Units.val_mul, hx]
  exact isFreeValue_mul Heisenberg (flips_rep Heisenberg 1 one_le_two)
    (isFreeValue_generator Heisenberg 0) (isFreeValue_generator Heisenberg 1) v w q

/-- The matrices of the coend are not the monodromy of a letter. -/
theorem path_letter_ne : ¬ IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) (FreeGroup.of 0)
    (generator P₁ (crossedCoend Heisenberg) 0) := fun h => by
  obtain ⟨x, hx⟩ := exists_coendUnits (crossedCoend Heisenberg) P₁
  have e := (path_letter (isRibbon_root Heisenberg.cube) 0 _).1 h
  rw [loopMonodromy_eq_scale (isRibbon_root Heisenberg.cube), ← hx] at e
  conv_lhs at e => rw [← Monodromy.scale_zero κ₃ (x 0).1]
  exact absurd (three_dvd_sub_of_scale_eq Heisenberg.cube (exists_unit_point _ P₁) _ e) (by decide)

/-- The trivial twist is no ribbon structure of these crossed sets. -/
theorem not_isRibbon_refl : ¬ TensorCat.IsRibbon (Iso.refl (𝟭 (CrossedRel Heisenberg))) := by
  intro hr
  have e := hr.1 (orbit (⟨1, 0, 0⟩ : Heisenberg)) (orbit (⟨0, 1, 0⟩ : Heisenberg))
  have hrel : Hom.rel
      (𝟙 (orbit (⟨1, 0, 0⟩ : Heisenberg) ⊗ orbit (⟨0, 1, 0⟩ : Heisenberg)))
      (((1 : Heisenberg), (1 : Heisenberg)) : Heisenberg × Heisenberg)
      (((1 : Heisenberg), (1 : Heisenberg)) : Heisenberg × Heisenberg) := rfl
  have e' : (𝟙 (orbit (⟨1, 0, 0⟩ : Heisenberg) ⊗ orbit (⟨0, 1, 0⟩ : Heisenberg))) =
      (β_ _ _).hom ≫ (β_ _ _).hom ≫ (𝟙 (orbit (⟨1, 0, 0⟩ : Heisenberg)) ⊗ₘ
        𝟙 (orbit (⟨0, 1, 0⟩ : Heisenberg))) := by
    simpa using e
  rw [e', id_tensorHom_id, Category.comp_id] at hrel
  obtain ⟨z, hz, hz'⟩ := hrel
  obtain rfl := hz
  have := congrArg _root_.Prod.snd hz'
  revert this
  decide

/-- With a trivial root there is no monodromy, in any genus. -/
theorem path_refl : ∀ (g : ℕ) w M, ¬ IsPathMonodromy (Iso.refl (𝟭 (CrossedRel Heisenberg)))
    (GluingPattern.puncturedTorus.rep g) (crossedCoend Heisenberg) w M := fun g w M h =>
  not_isRibbon_refl (by simpa using h.1)

/-- With a trivial twist nothing lifts the identity, in any genus. -/
theorem endomorphism_refl : ∀ g : ℕ,
    ¬ IsMonodromyEndomorphism (Iso.refl (𝟭 (CrossedRel Heisenberg)))
      (GluingPattern.puncturedTorus.rep g) (crossedCoend Heisenberg) (MonoidHom.id _) (𝟙 _) := by
  rintro g ⟨κ, hκ, M, hM, -⟩
  have h := (hM 1).1
  rw [hκ, Iso.symm_symm_eq] at h
  exact not_isRibbon_refl h

/-- In crossed sets of a group of exponent three the matrices of a loop have cube `1`. -/
theorem generator_cube {G : Type} [Group G] (hG : ∀ a : G, a * a * a = 1) {n : ℕ}
    (P : GluingPattern n) (i : Fin n) : generator P (crossedCoend G) i ^ 3 = 1 := by
  let _ := coendMonObj (crossedCoend G)
  have := isMonHom_factorIncl (crossedCoend G) P i
  let x : Monodromy (crossedCoend G).X := fun V => (crossedCoend G).ι V
  suffices h : x ^ 3 = 1 by
    exact (map_pow (pushHom (B := (GluingPattern.algebra P (crossedCoend G)).X)
      (factorIncl (crossedCoend G).one n i)) x 3).symm.trans ((congrArg _ h).trans (map_one _))
  refine monodromy_hom_ext G fun V v w q => ?_
  have hx : ∀ (v w : V.α) (q : CoendPt G), Hom.rel (x V) ((v, w) : V.α × V.α) q ↔
      q.base = V.deg v ∧ w = q.move • v := fun v w q =>
    ⟨fun ⟨_, h, hb, hm⟩ => by obtain rfl : v = _ := h; exact ⟨hb, hm⟩, fun h => ⟨v, rfl, h⟩⟩
  -- the third power of the move `m` at a point of degree `s`
  have key : ∀ (m s : G) (p' r' p r : CoendPt G), p' = ⟨s, m⟩ → r' = ⟨m * s * m⁻¹, m * p'.twist⟩ →
      p = p'.mul r' → r = ⟨r'.move * m * s * m⁻¹ * r'.move⁻¹, m * p.twist⟩ →
      r.move * (r'.move * m) = 1 ∧ (p.mul r).base = 1 := by
    rintro m s _ _ _ _ rfl rfl rfl rfl
    simp only [CoendPt.mul, CoendPt.twist]
    constructor
    · trans (m * s⁻¹) * (m * s⁻¹) * (m * s⁻¹) * (s * s * s)
      · group
      · rw [hG, hG, one_mul]
    · trans (m * m * m) * ((m⁻¹ * s) * (m⁻¹ * s) * (m⁻¹ * s))
      · group
      · rw [hG, hG, one_mul]
  rw [pow_succ, pow_two, rel_monodromy_mul, rel_monodromy_one]
  constructor
  · rintro ⟨u, p, r, h, h', hr, rfl⟩
    obtain ⟨u', p', r', h1, h2, hr', rfl⟩ := (rel_monodromy_mul G x x V v u p).1 h
    obtain ⟨hb, rfl⟩ := (hx _ _ _).1 h1
    obtain ⟨hb', rfl⟩ := (hx _ _ _).1 h2
    obtain ⟨hb'', rfl⟩ := (hx _ _ _).1 h'
    have h0 : r'.move = p'.move * p'.twist := hr'
    have h3 : r.move = p'.move * (p'.mul r').twist := hr
    obtain ⟨e, e'⟩ := key p'.move (V.deg v) p' r' _ r (CoendPt.ext hb rfl)
      (CoendPt.ext (by rw [hb', V.deg_smul]) h0) rfl
      (CoendPt.ext (by rw [hb'', V.deg_smul, V.deg_smul]; group) h3)
    refine ⟨?_, e'⟩
    rw [smul_smul, smul_smul, mul_assoc, e, one_smul]
  · rintro ⟨rfl, h⟩
    let p' : CoendPt G := ⟨V.deg v, q.move⟩
    let r' : CoendPt G := ⟨q.move * V.deg v * q.move⁻¹, q.move * p'.twist⟩
    let r : CoendPt G := ⟨r'.move * q.move * V.deg v * q.move⁻¹ * r'.move⁻¹,
      q.move * (p'.mul r').twist⟩
    obtain ⟨e, e'⟩ := key q.move (V.deg v) p' r' _ r rfl rfl rfl rfl
    refine ⟨r'.move • q.move • v, p'.mul r', r, (rel_monodromy_mul G x x V v _ _).2
      ⟨q.move • v, p', r', (hx _ _ _).2 ⟨rfl, rfl⟩, (hx _ _ _).2 ⟨?_, rfl⟩, rfl, rfl⟩,
      (hx _ _ _).2 ⟨?_, ?_⟩, rfl, CoendPt.ext ((h : q.base = 1).trans e'.symm) rfl⟩
    · rw [V.deg_smul]
    · rw [V.deg_smul, V.deg_smul]
      show r'.move * q.move * V.deg v * q.move⁻¹ * r'.move⁻¹ = _
      group
    · rw [smul_smul, smul_smul, mul_assoc, e, one_smul]

/-- The words `a⁻² b³` and `b` for the two loops of the torus. -/
abbrev cubeWords : FreeGroup (Fin (2 * 1)) →* FreeGroup (Fin (2 * 1)) :=
  FreeGroup.lift ![(FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹ *
    (FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 1), FreeGroup.of 1]

/-- **The loops alone do not make a lift.**  On the torus of the crossed sets of the Heisenberg
group the identity carries the monodromies of both loops to those of their images under
`a ↦ a⁻² b³`, `b ↦ b`; but it does not lift this map, since it fails on `b⁻¹ a`. -/
theorem endomorphism_word :
    (∃ M : FreeGroup (Fin (2 * 1)) →
        Monodromy (GluingPattern.algebra P₁ (crossedCoend Heisenberg)).X,
      (∀ w, IsPathMonodromy κ₃ P₁ (crossedCoend Heisenberg) w (M w)) ∧
        (∀ i, M (cubeWords (FreeGroup.of i)) = M (FreeGroup.of i))) ∧
      ¬ IsMonodromyEndomorphism κ₃ P₁ (crossedCoend Heisenberg) cubeWords (𝟙 _) := by
  obtain ⟨-, hr, hex⟩ := exists_path
  choose M hM using hex
  obtain ⟨x, hx⟩ := exists_coendUnits (crossedCoend Heisenberg) P₁
  have hx3 : ∀ i, x i * x i * x i = 1 := fun i => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hx, ← pow_two, ← pow_succ]
    exact generator_cube Heisenberg.cube P₁ i)
  have hw : ∀ w, M w = Monodromy.scale κ₃ (turnSum P₁ w.toWord - exponentSum w)
      (FreeGroup.lift x w).1 := fun w => by
    obtain ⟨-, u, hu, h⟩ := (isPathMonodromy_iff κ₃ w _).1 (hM w)
    obtain rfl : u = x := funext fun i => Units.ext ((hu i).trans (hx i).symm)
    exact h
  have hi : x 0 = (x 0)⁻¹ * (x 0)⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc, hx3]
  refine ⟨⟨M, hM, fun i => ?_⟩, ?_⟩
  · rw [hw, hw]
    refine congrArg₂ (fun p (X : (Monodromy _)ˣ) => Monodromy.scale κ₃ p X.1)
      (by revert i; decide) ?_
    fin_cases i <;> simp [hx3, ← hi]
  · rintro ⟨κ', hκ', M', hM', h⟩
    have hroot : κ₃ ≪≫ κ₃ = κ' ≪≫ κ' := exists_path.1.trans hκ'.symm
    obtain ⟨ε, -, -, hε⟩ := path_root (F := crossedCoend Heisenberg) (P := P₁) hroot
    let w : FreeGroup (Fin (2 * 1)) := (FreeGroup.of 1)⁻¹ * FreeGroup.of 0
    have e : M w = M (cubeWords w) := by
      have e1 := (hε (w := w) (by decide) (hM _) (hM' _)).1
      have e2 := (hε (w := cubeWords w) (by decide) (hM _) (hM' _)).1
      have e3 : M' w = M' (cubeWords w) :=
        funext fun V => (Category.comp_id _).symm.trans (h w V)
      rw [e1, e2] at e3
      have e4 := congrArg (Monodromy.scale ε (-1)) e3
      rwa [Monodromy.scale_scale, Monodromy.scale_scale, neg_add_cancel, Monodromy.scale_zero,
        Monodromy.scale_zero] at e4
    rw [hw, hw] at e
    have e0 : FreeGroup.lift x (cubeWords w) = FreeGroup.lift x w := by
      simp [w, hx3, ← hi]
    rw [e0] at e
    exact absurd (three_dvd_sub_of_scale_eq Heisenberg.cube (exists_unit_point _ P₁) _ e)
      (by decide)

end Heisenberg

section Cube

open TensorCat groupCohomology
open DefectTQFT (cubeCocycle cubeRoot orderOf_cubeRoot)

/-- The line of degree `g` in the category of `ℤ/3`. -/
noncomputable abbrev cubeLine (g : Multiplicative (ZMod 3)) :
    VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle) :=
  VecG.single ℂ _ g

/-- An automorphism of the identity functor is a scalar on each line, and the same one on the
products of lines of that degree. -/
theorem exists_scalar (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _) :
    ∃ a : Multiplicative (ZMod 3) → ℂ, (∀ g, κ.hom.app (cubeLine g) = a g • 𝟙 (cubeLine g)) ∧
      ∀ g h, κ.hom.app (cubeLine g ⊗ cubeLine h) = a (g * h) • 𝟙 (cubeLine g ⊗ cubeLine h) := by
  have ha : ∀ g, κ.hom.app (cubeLine g) =
      VecG.mat (κ.hom.app (cubeLine g)) PUnit.unit PUnit.unit • 𝟙 (cubeLine g) :=
    fun g => VecG.single_hom_eq_smul_id _
  refine ⟨_, ha, fun g h => ?_⟩
  have e := κ.hom.naturality (VecG.singleTensorIso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle cubeCocycle) g h).hom
  rw [ha] at e
  simp only [Functor.id_obj, Functor.id_map, Linear.comp_smul, Category.comp_id] at e
  rw [← cancel_mono (VecG.singleTensorIso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle cubeCocycle) g h).hom, ← e]
  simp

/-- **In the category of `ℤ/3` exactly one root has the normalisation of the source**: the braiding
of the lines of degrees `g` and `h` is `κ_g κ_h / κ_(g h)`. -/
theorem existsUnique_root_cube :
    ∃! κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _,
      κ ≪≫ κ = (VecG.twist cubeCocycle).symm ∧
        ∀ g h, (κ.hom.app (cubeLine g) ⊗ₘ κ.hom.app (cubeLine h)) =
          (cubeCocycle.1.2 g h : ℂ) • κ.hom.app (cubeLine g ⊗ cubeLine h) := by
  have hω : cubeRoot ^ 3 = 1 := by rw [← orderOf_cubeRoot, pow_orderOf_eq_one]
  have hb : ∀ g h, cubeCocycle.1.2 g h = cubeRoot ^ (g.toAdd.val * h.toAdd.val) := fun _ _ => rfl
  have hbs : ∀ g h, cubeCocycle.1.2 g h = cubeCocycle.1.2 h g := fun g h => by
    rw [hb, hb, mul_comm]
  have hbm : ∀ g, cubeCocycle.1.2 (g * g) g = cubeCocycle.1.2 g g ^ 2 := fun g => by
    have h : ∀ a : ZMod 3, (a + a).val * a.val % 3 = a.val * a.val * 2 % 3 := by decide
    rw [hb, hb, ← pow_mul, ← pow_mod_orderOf, ← pow_mod_orderOf _ (_ * 2), orderOf_cubeRoot]
    exact congrArg _ (h g.toAdd)
  have hv3 : ∀ g h, (cubeCocycle.1.2 g h : ℂ) * (cubeCocycle.1.2 g h * cubeCocycle.1.2 g h) = 1 :=
    fun g h => by
      have h3 : ((cubeCocycle.1.2 g h : ℂˣ) : ℂ) ^ 3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hb, ← pow_mul, mul_comm, pow_mul, hω, one_pow,
          Units.val_one]
      linear_combination h3
  have hext : ∀ κ κ' : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _,
      (∀ g, κ.hom.app (cubeLine g) = κ'.hom.app (cubeLine g)) → κ = κ' := fun κ κ' h =>
    natIso_id_ext_of_simple fun S hS => by
      obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple S
      rw [← cancel_epi (VecG.incl S i)]
      exact (κ.hom.naturality _).trans ((congrArg (· ≫ VecG.incl S i) (h _)).trans
        (κ'.hom.naturality _).symm)
  have ht : ∀ g, (VecG.twist cubeCocycle).hom.app (cubeLine g) =
    (cubeCocycle.1.2 g g : ℂ) • 𝟙 (cubeLine g) := VecG.twist_hom_app_single cubeCocycle
  refine ⟨VecG.twist cubeCocycle, ⟨hext _ _ fun g => ?_, fun g h => ?_⟩, fun κ ⟨h1, h2⟩ =>
    hext _ _ fun g => ?_⟩
  · refine (cancel_epi ((VecG.twist cubeCocycle).hom.app (cubeLine g))).1 ?_
    rw [Iso.symm_hom, Iso.hom_inv_id_app, Iso.trans_hom, NatTrans.comp_app, ht]
    simp [smul_smul, mul_assoc, hv3]
  · rw [VecG.isTwist_twist cubeCocycle (k := ℂ) (cubeLine g) (cubeLine h), ← Category.assoc,
      VecG.double_braiding_single, Linear.smul_comp, Category.id_comp, smul_smul, hbs h g,
      Units.val_mul, hv3, one_smul]
  · obtain ⟨a, ha, ha'⟩ := exists_scalar κ
    have hn : ∀ g h, 𝟙 (cubeLine g ⊗ cubeLine h) ≠ 0 := VecG.id_single_tensor_single_ne_zero
    have hn' : ∀ g, 𝟙 (cubeLine g) ≠ 0 := VecG.id_single_ne_zero
    have hm : ∀ g h, a g * a h = cubeCocycle.1.2 g h * a (g * h) := fun g h => by
      have e := h2 g h
      rw [ha, ha, ha'] at e
      refine smul_id_injective ℂ (hn g h) ?_
      simpa [MonoidalCategory.tensorHom_def, smul_smul, mul_comm] using e
    have hs : ∀ g, a g * (a g * cubeCocycle.1.2 g g) = 1 := fun g => by
      have e : κ.hom.app (cubeLine g) ≫ κ.hom.app (cubeLine g) ≫
          (VecG.twist cubeCocycle).hom.app (cubeLine g) = 𝟙 _ := by
        have := congrArg (fun t : 𝟭 _ ≅ 𝟭 _ =>
          t.hom.app (cubeLine g) ≫ (VecG.twist cubeCocycle).hom.app (cubeLine g)) h1
        simpa using this
      rw [ha, ht] at e
      refine smul_id_injective ℂ (hn' g) ?_
      simpa [smul_smul, mul_comm, mul_left_comm] using e
    have h0 : a 1 = 1 := by
      have m := hm 1 1
      have n := hs 1
      rw [show cubeCocycle.1.2 1 1 = 1 from rfl, Units.val_one] at m n
      rw [_root_.one_mul, _root_.one_mul] at m
      rwa [_root_.mul_one, m] at n
    have h3 : ∀ g : Multiplicative (ZMod 3), g * g * g = 1 := by decide
    have m := hm (g * g) g
    rw [h3, h0, hbm] at m
    rw [ha, ht]
    congr 1
    push_cast at m
    linear_combination -a g * hs g + a g * cubeCocycle.1.2 g g * hm g g +
      (cubeCocycle.1.2 g g) ^ 2 * m + (cubeCocycle.1.2 g g) * hv3 g g

end Cube

section Semion

open DefectTQFT (twistA twistA_apply handleA handleB)
open TensorCat groupCohomology

/-- **The twist about `a` lifts, in one direction only**: on the torus of the semions there is an
endomorphism that carries every monodromy to that of the twisted element and none to that of the
element twisted back. -/
theorem endomorphism_twist :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (φ : graphAlgebra F 1 ⟶ graphAlgebra F 1),
      IsMonodromyEndomorphism (VecG.twist VecG.semion) (DefectTQFT.AGS.standardPattern 1) F
          (twistA (0 : Fin 1)).toMonoidHom φ ∧
        ¬ IsMonodromyEndomorphism (VecG.twist VecG.semion) (DefectTQFT.AGS.standardPattern 1) F
          (twistA (0 : Fin 1))⁻¹.toMonoidHom φ := by
  obtain ⟨F, hadj, M₀, π, f, f', K, s, ⟨κ, hκ, -⟩, hf, hf', -, -, hN⟩ :=
    DefectTQFT.exists_semion_twistA_conjugation
  obtain ⟨M, hM, hN₁⟩ := hf (handleB 0)
  rw [(twistA_apply (0 : Fin 1) 0).2, if_pos rfl] at hN₁
  obtain ⟨M', hM', hN₂⟩ := hf' (handleB 0)
  obtain rfl := DefectTQFT.curveMonodromy_unique hM hM'
  have hb : twistA (0 : Fin 1) (boundaryWord 1) = boundaryWord 1 :=
    DefectTQFT.twistA_boundaryWord 0
  have hw : (twistA (0 : Fin 1))⁻¹ (handleB 0) = (handleA 0)⁻¹ * handleB 0 := by
    apply (twistA (0 : Fin 1)).injective
    rw [MulAut.apply_inv_self, _root_.map_mul, _root_.map_inv, (twistA_apply _ _).1,
      (twistA_apply _ _).2, if_pos rfl, inv_mul_cancel_left]
  rw [hw] at hN₂
  obtain ⟨hneg, hne⟩ := hN _ _ hN₁ hN₂
  refine ⟨F, hadj, f, (endomorphism_iff_induced VecG.isModular_semion.1.2 hκ _ hb f).2
    (DefectTQFT.isInducedEndomorphism_iff.2 hf), fun hinv => ?_⟩
  have hb' : (twistA (0 : Fin 1))⁻¹ (boundaryWord 1) = boundaryWord 1 := by
    conv_lhs => rw [← hb, MulAut.inv_apply_self]
  obtain ⟨N, hN', hN₃⟩ := DefectTQFT.isInducedEndomorphism_iff.1
    ((endomorphism_iff_induced VecG.isModular_semion.1.2 hκ _ hb' f).1 hinv) (handleB 0)
  obtain rfl := DefectTQFT.curveMonodromy_unique hM hN'
  rw [MulEquiv.coe_toMonoidHom, hw] at hN₃
  refine hne ?_
  rw [← DefectTQFT.quantumTrace_comp ⟨M, hM, hN₂⟩ hM hN₂ s]
  exact congrArg π ((DefectTQFT.quantumTrace_comp ⟨M, hM, hN₂⟩ hM hN₂ s).trans
    ((DefectTQFT.quantumTrace_comp ⟨M, hM, hN₃⟩ hM hN₂ s).symm.trans
      (DefectTQFT.quantumTrace_comp ⟨M, hM, hN₁⟩ hM hN₁ s)))

end Semion

end FurtherTheory.AGS.CurveMonodromySanity

namespace Supplements.PathMonodromySanity

open CategoryTheory MonoidalCategory BraidedCategory
open _root_.AGS FurtherTheory.AGS FurtherTheory.AGS.CurveMonodromySanity
open TensorCat groupCohomology
open DefectTQFT (cubeCocycle)

section Root

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ} {P : GluingPattern n}
  {κ : 𝟭 C ≅ 𝟭 C}

/-- **A root with monodromies has the normalisation of the source up to signs**: the braiding of
`X` and `Y`, divided by `κ_X κ_Y / κ_(X ⊗ Y)`, is an involution. -/
theorem path_involution {w : FreeGroup (Fin n)} {M : Monodromy (GluingPattern.algebra P F).X}
    (hM : IsPathMonodromy κ P F w M) {S : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X}
    (hS : ∀ X Y, S X Y = κ.hom.app (X ⊗ Y) ≫ (κ.inv.app X ⊗ₘ κ.inv.app Y) ≫ (β_ X Y).hom)
    (X Y : C) : S X Y ≫ S Y X = 𝟙 (X ⊗ Y) :=
  root_involution hM.1 hS X Y

end Root

/-- In a unitary modular category a root of the ribbon element is unitary, as the source asks, and
every element has exactly one monodromy for it. -/
theorem path_unitary {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [TensorCat.DaggerCategory C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [TensorCat.IsFusion ℂ C] [Fintype (TensorCat.SimpleClass C)]
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ} {P : GluingPattern n}
    {κ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsModular ℂ (κ ≪≫ κ).symm) :
    (∀ V, TensorCat.DaggerCategory.dagger (κ.hom.app V) = κ.inv.app V) ∧
      ∀ w, ∃! M, IsPathMonodromy κ P F w M :=
  ⟨root_unitary h, existsUnique_path h.1.2⟩

open DaggerCategory in
/-- **Every root has the positivity of the source for an adjoint of its kind**: as the `*`-operation
of the source reverses tensor products, the adjoint of a map `X ⊗ Y ⟶ Z` is a map `Z ⟶ Y ⊗ X`.  Any
root `κ` with monodromies has such adjoints, natural in the three objects, for which the adjoint of
`c'`, the braiding and `c` compose to `κ_X κ_Y / κ_Z` times the scalar product of `c` and `c'`. -/
theorem path_positive {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    [IsUnitaryBraidedFusion C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ}
    {P : GluingPattern n} {κ : 𝟭 C ≅ 𝟭 C} {w : FreeGroup (Fin n)}
    {M : Monodromy (GluingPattern.algebra P F).X} (hM : IsPathMonodromy κ P F w M) :
    ∃ adj : ∀ {X Y Z : C}, (X ⊗ Y ⟶ Z) → (Z ⟶ Y ⊗ X),
      (∀ {X Y Z X' Y' Z' : C} (f : X' ⟶ X) (g : Y' ⟶ Y) (c : X ⊗ Y ⟶ Z) (h : Z ⟶ Z'),
        adj ((f ⊗ₘ g) ≫ c ≫ h) = dagger h ≫ adj c ≫ (dagger g ⊗ₘ dagger f)) ∧
      ∀ {X Y Z : C} {a b k : ℂ}, κ.hom.app X = a • 𝟙 X → κ.hom.app Y = b • 𝟙 Y →
        κ.hom.app Z = k • 𝟙 Z → ∀ c c' : X ⊗ Y ⟶ Z,
          adj c' ≫ (β_ Y X).hom ≫ c = (a * b / k) • (dagger c' ≫ c) :=
  hM.exists_adjoint

/-- The category of `ℤ/3` has left duals. -/
local instance (X : VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) :
    (tensorLeft X).IsLeftAdjoint :=
  have := VecG.isFusion (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle cubeCocycle)
  isLeftAdjoint_tensorLeft ℂ X

/-- On lines the normalisation of the source is an equation of numbers. -/
theorem tensor_eq_smul_iff
    (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _)
    (g h : Multiplicative (ZMod 3)) :
    (κ.hom.app (cubeLine g) ⊗ₘ κ.hom.app (cubeLine h)) =
        (cubeCocycle.1.2 g h : ℂ) • κ.hom.app (cubeLine g ⊗ cubeLine h) ↔
      VecG.mat (κ.hom.app (cubeLine g)) ⟨⟩ ⟨⟩ * VecG.mat (κ.hom.app (cubeLine h)) ⟨⟩ ⟨⟩ =
        VecG.mat (β_ (cubeLine g) (cubeLine h)).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
          VecG.mat (κ.hom.app (cubeLine g ⊗ cubeLine h)) (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) := by
  refine ⟨fun e => congrFun₂ (congrArg VecG.mat e) (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩), fun e => VecG.hom_ext ?_⟩
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  exact e

/-- **With the normalisation of the source no choice is left**: in the category of `ℤ/3` every
element has exactly one monodromy for the roots `κ` of the ribbon element for which the braiding of
the lines of degrees `g` and `h` is `κ_g κ_h / κ_(g h)`. -/
theorem existsUnique_path_normalised
    (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))) {n : ℕ}
    (P : GluingPattern n) (w : FreeGroup (Fin n)) :
    ∃! M, ∃ κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _,
      κ ≪≫ κ = (VecG.twist cubeCocycle).symm ∧
        (∀ g h, VecG.mat (κ.hom.app (cubeLine g)) ⟨⟩ ⟨⟩ *
            VecG.mat (κ.hom.app (cubeLine h)) ⟨⟩ ⟨⟩ =
          VecG.mat (β_ (cubeLine g) (cubeLine h)).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
            VecG.mat (κ.hom.app (cubeLine g ⊗ cubeLine h)) (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩)) ∧
        IsPathMonodromy κ P F w M := by
  obtain ⟨κ, ⟨h1, h2⟩, hκ⟩ := existsUnique_root_cube
  obtain ⟨M, hM, hM'⟩ := existsUnique_path (P := P) (F := F) (κ := κ)
    (by rw [h1, Iso.symm_symm_eq]; exact VecG.isRibbon_twist cubeCocycle) w
  refine ⟨M, ⟨κ, h1, fun g h => (tensor_eq_smul_iff κ g h).1 (h2 g h), hM⟩, ?_⟩
  rintro M₁ ⟨κ₁, h1', h2', hM₁⟩
  obtain rfl := hκ κ₁ ⟨h1', fun g h => (tensor_eq_smul_iff κ₁ g h).2 (h2' g h)⟩
  exact hM' M₁ hM₁

/-- The coend of the category of `ℤ/3` is an algebra, so that there are such monodromies. -/
theorem exists_path_normalised {n : ℕ} (P : GluingPattern n) (w : FreeGroup (Fin n)) :
    ∃ (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)))
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) ≅ 𝟭 _) (M : _),
      IsPathMonodromy κ P F w M := by
  have := VecG.isFusion (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle cubeCocycle)
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ)
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))
  obtain ⟨M, ⟨κ, -, -, hM⟩, -⟩ := existsUnique_path_normalised F P w
  exact ⟨F, κ, M, hM⟩

end Supplements.PathMonodromySanity
