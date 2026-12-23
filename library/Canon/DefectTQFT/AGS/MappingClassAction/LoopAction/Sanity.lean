import Canon.DefectTQFT.AGS.CurveMonodromy.Sanity
import Canon.DefectTQFT.AGS.FatGraph.Sanity
import Canon.DefectTQFT.AGS.MappingClassAction.LoopAction
import Canon.DefectTQFT.AGS.MappingClassAction.Sanity
import Canon.FurtherTheory.AGS.CurveMonodromy.Sanity
import Canon.Lemmas.DefectTQFT.AGS.InvolutiveStrand
import Canon.Lemmas.FurtherTheory.AGS.HandleAction
import Canon.Lemmas.FurtherTheory.AGS.InducedComparison
import Canon.Lemmas.FurtherTheory.AGS.MarkedValues
import Canon.Lemmas.FurtherTheory.AGS.MatrixUnit
import Canon.Lemmas.FurtherTheory.AGS.ModuliAction
import Canon.Lemmas.FurtherTheory.AGS.PureAction
import Canon.Lemmas.FurtherTheory.AGS.SemionTwist
import Canon.Lemmas.FurtherTheory.AGS.TwoPoints
import Canon.Lemmas.Supplements.AGS.ModuliProjection

/-!
# Tests for the action of the mapping classes on the loop algebra and on the moduli algebra

* **Induced endomorphisms.** An automorphism of the free group on the loops induces at most one
  endomorphism of the loop algebra; the trivial one induces the identity, inverse ones induce
  inverse ones, and they compose in the order of the automorphisms.  On the line with twist `1` the
  identity is induced exactly by the substitutions that keep every framing exponent.
* **The action on the loop algebra.**  Elements fix the monodromy around the cilium and, if they are
  pure, the q-traces of the loops around the marked points.  Half a turn of two marked points
  carries the matrices of one loop to those of the other; the twist about the disc fixes the
  invariant elements.  The twist `a₁ ↦ b₁ a₁` of the torus carries the matrices `A₁` to `κ⁻¹ B₁ A₁`
  and, with a marked point, `κ⁻¹ M₁ A₁` to `κ⁻² M₁ B₁ A₁`; in the semion category it acts otherwise
  than its inverse, and these powers of `κ` cannot be left out or inverted.
* **Pure elements.**  They are the kernel of the action on the marked points, and act on the moduli
  algebra by the automorphisms of the loop algebra: the quantum character of a holonomy goes to that
  of its image.  Half a turn of two points whose labels differ does not restrict to the moduli
  algebra.
* **Mapping classes.**  They act in at most one way, as the automorphisms of the loop algebra over
  them do, and act as soon as the pure elements over the identity act trivially.  In every modular
  category those of the torus act, and so do those of the plane for every label; those of the sphere
  act trivially.  On the sphere with two punctures exactly those act that do not exchange them.  In
  the semion category a twist of the torus carries the q-trace of a holonomy to the opposite of what
  its inverse does.
-/

namespace DefectTQFT.AGS.MappingClassActionSanity

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open scoped Manifold ContDiff
open _root_.AGS
open FurtherTheory.AGS (algebra_hom_ext isCurveMonodromy_unique isMonodromyEndomorphism_iff
  isUnit_generator)

noncomputable section

section Induced

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ} {P : GluingPattern n}
  {ρ ρ' : FreeGroup (Fin n) →* FreeGroup (Fin n)}
  {φ φ' : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}

/-- An endomorphism induced by an automorphism carries the monodromy of a loop to that of its
image. -/
theorem induced_loop (h : IsInducedEndomorphism θ P F ρ φ) (i : Fin n) :
    IsCurveMonodromy θ P F (ρ (FreeGroup.of i)) fun V => generator P F i V ≫ φ.hom := by
  obtain ⟨M, hM, hM'⟩ := isInducedEndomorphism_iff.1 h (FreeGroup.of i)
  obtain rfl := (CurveMonodromySanity.of_iff (u := fun i => (isUnit_generator P F i).unit)
    (fun _ => rfl) i M).1.1 hM
  exact hM'

/-- The identity is induced by the trivial automorphism. -/
theorem induced_id : IsInducedEndomorphism θ P F (MonoidHom.id _) (𝟙 _) := by
  refine isInducedEndomorphism_iff.2 fun w => ?_
  obtain ⟨M, hM, -⟩ := CurveMonodromySanity.existsUnique_of_units (θ := θ) (P := P) (F := F)
    (u := fun i => (isUnit_generator P F i).unit) (fun _ => rfl) w
  refine ⟨M, hM, ?_⟩
  rw [MonoidHom.id_apply]
  exact (show (fun V => M V ≫ 𝟙 (GluingPattern.algebra P F).X) = M from
    funext fun V => Category.comp_id (M V)).symm ▸ hM

/-- An automorphism induces at most one endomorphism: the loops generate the loop algebra. -/
theorem induced_unique (h : IsInducedEndomorphism θ P F ρ φ)
    (h' : IsInducedEndomorphism θ P F ρ φ') : φ = φ' :=
  Mon.Hom.ext (algebra_hom_ext P F fun i V =>
    congrFun (isCurveMonodromy_unique (induced_loop h i) (induced_loop h' i)) V)

/-- Induced endomorphisms compose in the order of the automorphisms: the one of `ρ'` first gives
the one of `ρ ∘ ρ'`. -/
theorem induced_comp (h : IsInducedEndomorphism θ P F ρ φ)
    (h' : IsInducedEndomorphism θ P F ρ' φ') :
    IsInducedEndomorphism θ P F (ρ.comp ρ') (φ' ≫ φ) := by
  refine isInducedEndomorphism_iff.2 fun w => ?_
  obtain ⟨M, hM, hM'⟩ := isInducedEndomorphism_iff.1 h' w
  obtain ⟨N, hN, hN'⟩ := isInducedEndomorphism_iff.1 h (ρ' w)
  obtain rfl := isCurveMonodromy_unique hN hM'
  refine ⟨M, hM, ?_⟩
  exact (congrArg (IsCurveMonodromy θ P F _)
    (funext fun V => (Category.assoc (M V) φ'.hom φ.hom).symm)).mpr hN'

/-- The endomorphisms induced by an automorphism and by its inverse are inverse to each other, so
both are automorphisms of the loop algebra. -/
theorem induced_inverse {σ : MulAut (FreeGroup (Fin n))}
    (h : IsInducedEndomorphism θ P F σ.toMonoidHom φ)
    (h' : IsInducedEndomorphism θ P F (σ⁻¹).toMonoidHom φ') : φ ≫ φ' = 𝟙 _ ∧ φ' ≫ φ = 𝟙 _ := by
  have h₁ := induced_comp h' h
  have h₂ := induced_comp h h'
  rw [show (σ⁻¹).toMonoidHom.comp σ.toMonoidHom = MonoidHom.id _ from
    MonoidHom.ext fun w => MulAut.inv_apply_self _ σ w] at h₁
  rw [show σ.toMonoidHom.comp (σ⁻¹).toMonoidHom = MonoidHom.id _ from
    MonoidHom.ext fun w => MulAut.apply_inv_self _ σ w] at h₂
  exact ⟨induced_unique h₁ induced_id, induced_unique h₂ induced_id⟩

end Induced

section Line

open SingleObjLine MonodromySanity

attribute [local instance] SingleObj.commMonoidalCategory lineBraided lineRightRigid lineTensorLeft

/-- On the line the unit matrix is the identity. -/
theorem unit_line {n : ℕ} (P : GluingPattern n) (V : SingleObj (Multiplicative ℤ)) :
    (show Multiplicative ℤ from (1 : Monodromy (GluingPattern.algebra P lineCoend).X) V) = 1 := by
  show (show Multiplicative ℤ from GluingPattern.tensorPowUnit lineCoend.one n) * 1 = 1
  rw [tensorPowUnit_line]
  rfl

/-- On the line with twist `1` the monodromy of an element is the power `-N` of the twist. -/
theorem monodromy_line {n : ℕ} (P : GluingPattern n) (w : FreeGroup (Fin n)) :
    IsCurveMonodromy lineTwist P lineCoend w
      fun _ => Multiplicative.ofAdd (-framingExponent P w) := by
  refine ⟨1, fun j => (generator_line _ _).symm, fun V => ?_⟩
  have hg : FreeGroup.lift (1 : Fin n → (Monodromy (GluingPattern.algebra P lineCoend).X)ˣ) = 1 :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of ..
  have h2 : ∀ (N : ℤ) (V : SingleObj (Multiplicative ℤ)),
      (show Multiplicative ℤ from ((show Aut V from lineTwist.app V) ^ N).hom) =
        Multiplicative.ofAdd N := by
    intro N V
    obtain ⟨m, rfl | rfl⟩ := N.eq_nat_or_neg
    · rw [zpow_natCast]
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, ofAdd_add, ← ih]
        rfl
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, neg_add, ofAdd_add, ← ih]
        rfl
  simp only [hg, MonoidHom.one_apply, Units.val_one]
  refine (h2 (-framingExponent P w) V).symm.trans ?_
  generalize ((show Aut V from lineTwist.app V) ^ (-framingExponent P w)).hom = f
  generalize hx : (1 : Monodromy (GluingPattern.algebra P lineCoend).X) V = x
  have hx1 : (show Multiplicative ℤ from x) = 1 := by subst hx; exact unit_line P V
  change (show Multiplicative ℤ from f) =
    (show Multiplicative ℤ from x) * (show Multiplicative ℤ from f)
  rw [hx1, _root_.one_mul]

/-- On the line with twist `1` the identity is induced exactly by the substitutions that keep
every framing exponent. -/
theorem induced_line_iff {n : ℕ} (P : GluingPattern n)
    (ρ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    IsInducedEndomorphism lineTwist P lineCoend ρ (𝟙 _) ↔
      ∀ w, framingExponent P (ρ w) = framingExponent P w := by
  have uniq := fun (w : FreeGroup (Fin n))
      (M : Monodromy (GluingPattern.algebra P lineCoend).X)
      (hM : IsCurveMonodromy lineTwist P lineCoend w M) =>
    (CurveMonodromySanity.existsUnique_of_units (θ := lineTwist) (P := P) (u := 1)
      (fun j => (generator_line _ _).symm) w).unique hM (monodromy_line P w)
  rw [isInducedEndomorphism_iff]
  constructor
  · intro h w
    obtain ⟨M, hM, hM'⟩ := h w
    obtain rfl := uniq w M hM
    have e := congrFun (uniq (ρ w) _ hM') (SingleObj.star _)
    change (1 : Multiplicative ℤ) * Multiplicative.ofAdd (-framingExponent P w) =
      Multiplicative.ofAdd (-framingExponent P (ρ w)) at e
    rw [_root_.one_mul] at e
    exact (neg_injective (Multiplicative.ofAdd.injective e)).symm
  · intro hN w
    refine ⟨_, monodromy_line P w, ?_⟩
    refine (congrArg (IsCurveMonodromy lineTwist P lineCoend (ρ w))
      (funext fun V => ?_ :)).mpr (monodromy_line P (ρ w))
    rw [hN w]
    exact _root_.one_mul (M := Multiplicative ℤ) _

/-- On the line with twist `1` the identity is not induced by `a ↦ a b`. -/
theorem not_induced_line :
    ¬ IsInducedEndomorphism lineTwist (standardPattern 1) lineCoend
      (FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 1]) (𝟙 _) := fun h =>
  absurd ((induced_line_iff _ _).1 h (FreeGroup.of 0)) (by decide)

/-- On the line with twist `1` conjugation with `b` keeps the framing exponents of the loops, but
does not induce the identity: it takes `b⁻¹ a b`, of exponent `-2`, to `a`. -/
theorem not_induced_line_conj :
    (∀ i, framingExponent (standardPattern 1)
      (MulAut.conj (FreeGroup.of (1 : Fin (2 * 1))) (FreeGroup.of i)) = 0) ∧
      ¬ IsInducedEndomorphism lineTwist (standardPattern 1) lineCoend
        (MulAut.conj (FreeGroup.of (1 : Fin (2 * 1)))).toMonoidHom (𝟙 _) :=
  ⟨by decide, fun h => absurd ((induced_line_iff _ _).1 h
    ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)) (by decide)⟩

/-- On the line the identity is induced by the trivial automorphism. -/
theorem induced_line :
    IsInducedEndomorphism lineTwist (standardPattern 1) lineCoend (MonoidHom.id _) (𝟙 _) :=
  (induced_line_iff _ _).2 fun _ => rfl

/-- Without the twist the identity of the line is induced by every substitution. -/
theorem induced_line_refl {n : ℕ} (P : GluingPattern n)
    (ρ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    IsInducedEndomorphism (Iso.refl (𝟭 _)) P lineCoend ρ (𝟙 _) := by
  have h : ∀ w, IsCurveMonodromy (Iso.refl (𝟭 _)) P lineCoend w
      fun _ => (1 : Multiplicative ℤ) := fun w => by
    refine ⟨1, fun j => (generator_line _ _).symm, fun V => ?_⟩
    have hg : FreeGroup.lift (1 : Fin n → (Monodromy (GluingPattern.algebra P lineCoend).X)ˣ) =
        1 := FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of ..
    have hr : ((show Aut V from (Iso.refl (𝟭 (SingleObj (Multiplicative ℤ)))).app V) ^
        (-framingExponent P w)).hom = 𝟙 V := by
      rw [show (show Aut V from (Iso.refl (𝟭 (SingleObj (Multiplicative ℤ)))).app V) = 1 from rfl,
        one_zpow]
      rfl
    simp only [hg, MonoidHom.one_apply, Units.val_one, hr]
    exact ((_root_.mul_one (M := Multiplicative ℤ) _).trans (unit_line P V)).symm
  refine isInducedEndomorphism_iff.2 fun w => ⟨_, h w, ?_⟩
  exact (congrArg (IsCurveMonodromy (Iso.refl (𝟭 (SingleObj (Multiplicative ℤ)))) P lineCoend (ρ w))
    (funext fun V => _root_.one_mul (M := Multiplicative ℤ) _ :)).mpr (h (ρ w))

end Line

section Crossed

open CategoryTheory.CrossedRel MonodromySanity MomentMapModels

attribute [local instance] MomentMapModels.isLeftAdjoint_actionLeft_unit

variable (G : Type) [CommGroup G]

/-- In crossed sets the identity is not induced by an automorphism that takes `a` to `1`. -/
theorem not_induced_crossed [Nontrivial G] :
    ¬ IsInducedEndomorphism (degTwist G) (standardPattern 1) (crossedCoend G)
      (FreeGroup.lift ![1, FreeGroup.of 0]) (𝟙 _) := by
  intro h
  choose u hu using fun i : Fin (2 * 1) =>
    exists_unit_generator G (standardPattern 1) i
  have h0 := induced_loop h 0
  rw [FreeGroup.lift_apply_of, Matrix.cons_val_zero] at h0
  replace h0 := (CurveMonodromySanity.of_iff hu 0 _).2.1 h0
  refine generator_zero_ne_one G (funext fun V => ?_)
  exact (Category.comp_id _).symm.trans (congrFun h0 V)

end Crossed

section Twist

open TensorCat

/-- On the loop algebra of the torus in the semion category the twist about `a` induces an
endomorphism that is not the identity and is not induced by the inverse twist. -/
theorem exists_induced_twist :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (φ : graphAlgebra F 1 ⟶ graphAlgebra F 1),
      IsInducedEndomorphism (VecG.twist VecG.semion) (standardPattern 1) F
          (twistA (0 : Fin 1)).toMonoidHom φ ∧
        φ.hom ≠ 𝟙 _ ∧
        ¬ IsInducedEndomorphism (VecG.twist VecG.semion) (standardPattern 1) F
          (twistA (0 : Fin 1))⁻¹.toMonoidHom φ := by
  obtain ⟨F, hadj, M₀, π, f, f', K, s, -, hf, hf', hK, hK', hN⟩ :=
    exists_semion_twistA_conjugation
  obtain ⟨M, hM, hN₁⟩ := hf (handleB 0)
  rw [(twistA_apply (0 : Fin 1) 0).2, if_pos rfl] at hN₁
  obtain ⟨M', hM', hN₂⟩ := hf' (handleB 0)
  obtain rfl := curveMonodromy_unique hM hM'
  have hw : (twistA (0 : Fin 1))⁻¹ (handleB 0) = (handleA 0)⁻¹ * handleB 0 := by
    apply (twistA (0 : Fin 1)).injective
    rw [MulAut.apply_inv_self, _root_.map_mul, _root_.map_inv, (twistA_apply _ _).1,
      (twistA_apply _ _).2, if_pos rfl, inv_mul_cancel_left]
  rw [hw] at hN₂
  obtain ⟨hneg, hne⟩ := hN _ _ hN₁ hN₂
  refine ⟨F, hadj, f, isInducedEndomorphism_iff.2 hf, fun hid => ?_, fun hinv => ?_⟩
  · let q := π (quantumTrace (VecG.twist VecG.semion) M s)
    have e₁ : π (quantumTrace (VecG.twist VecG.semion) M s ≫ f.hom) = K.conj q := hK _
    have e₂ : π (quantumTrace (VecG.twist VecG.semion) M s ≫ f'.hom) = K.symm.conj q := hK' _
    have e₀ : K.conj q = q := by rw [← e₁, hid, Category.comp_id]
    rw [quantumTrace_comp ⟨M, hM, hN₁⟩ hM hN₁ s] at e₁
    rw [quantumTrace_comp ⟨M, hM, hN₂⟩ hM hN₂ s] at e₂
    refine hne ?_
    rw [e₁, e₂, e₀]
    conv_lhs => rw [← e₀]
    exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]
  · obtain ⟨N, hN', hN₃⟩ := isInducedEndomorphism_iff.1 hinv (handleB 0)
    obtain rfl := curveMonodromy_unique hM hN'
    rw [MulEquiv.coe_toMonoidHom, hw] at hN₃
    refine hne ?_
    rw [← quantumTrace_comp ⟨M, hM, hN₂⟩ hM hN₂ s]
    exact congrArg π ((quantumTrace_comp ⟨M, hM, hN₂⟩ hM hN₂ s).trans
      ((quantumTrace_comp ⟨M, hM, hN₃⟩ hM hN₂ s).symm.trans
        (quantumTrace_comp ⟨M, hM, hN₁⟩ hM hN₁ s)))

end Twist

section LoopAction

open FurtherTheory.AGS (IsMonodromyEndomorphism)
open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ}

/-- An action on the loop algebra that carries the monodromies of all elements to those of their
images is this one. -/
theorem loopAction_unique (hθ : TensorCat.IsModular k θ)
    {Φ : boundaryMod g m →* Aut (graphAlgebra F g m)}
    (h : ∀ ρ, IsMonodromyEndomorphism θ (graphPattern g m) F ρ.1.toMonoidHom (Φ ρ).hom) :
    Φ = loopAction hθ F g m :=
  (existsUnique_loopAction hθ F g m).unique h (isMonodromyEndomorphism_loopAction hθ)

/-- An element that carries the `i`-th loop to the `j`-th carries the matrices of the one to those
of the other. -/
theorem generator_loopAction (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod g m)
    {i j : Fin (2 * g + m)} (h : ρ.1 (FreeGroup.of i) = FreeGroup.of j) (V : C) :
    generator (graphPattern g m) F i V ≫ (loopAction hθ F g m ρ).hom.hom =
      generator (graphPattern g m) F j V := by
  obtain ⟨κ, -, M, hM, hρ⟩ := isMonodromyEndomorphism_loopAction (F := F) hθ ρ
  have hl : ∀ i, M (FreeGroup.of i) =
      Monodromy.scale κ (-1) (generator (graphPattern g m) F i) := fun i => by
    have h0 : turnSum (graphPattern g m) (FreeGroup.of i).toWord = 0 := by simp [turnSum]
    rw [(hM _).2, FreeGroup.lift_apply_of, h0, Monodromy.scale_zero]
    exact (FurtherTheory.AGS.isUnit_loopMonodromy κ (graphPattern g m) F i).unit_spec.trans
      (loopMonodromy_eq_scale (hM 1).1 _ F i)
  let N : Monodromy (GluingPattern.algebra (graphPattern g m) F).X := fun V =>
    generator (graphPattern g m) F i V ≫ (loopAction hθ F g m ρ).hom.hom
  have e : Monodromy.scale κ (-1) N =
      Monodromy.scale κ (-1) (generator (graphPattern g m) F j) := by
    funext V
    rw [← hl j, ← h]
    refine (FurtherTheory.AGS.scale_comp κ _ _ _ V).symm.trans (Eq.trans ?_ (hρ (FreeGroup.of i) V))
    rw [hl i]
  have e' := congrArg (Monodromy.scale κ 1) e
  rw [Monodromy.scale_scale, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero,
    Monodromy.scale_zero] at e'
  exact congrFun e' V

/-- Half a turn of two marked points of the sphere, `l₀ ↦ l₀ l₁ l₀⁻¹` and `l₁ ↦ l₀`, carries the
matrices of the second loop to those of the first. -/
theorem exists_loopAction_halfTurn (hθ : TensorCat.IsModular k θ) (F : CoendAlgebra C) :
    ∃ σ : boundaryMod 0 2, σ.1 (.of 0) = .of 0 * .of 1 * (.of 0)⁻¹ ∧ σ.1 (.of 1) = .of 0 ∧
      σ ∉ pureBoundaryMod 0 2 ∧ ∀ V, generator (graphPattern 0 2) F 1 V ≫
        (loopAction hθ F 0 2 σ).hom.hom = generator (graphPattern 0 2) F 0 V := by
  obtain ⟨σ, hσ, h0, h, hp, -⟩ := exists_halfTurn
  exact ⟨⟨σ, hσ⟩, h0, h, hp, generator_loopAction hθ _ h⟩

/-- The boundary of the disc stays fixed: every element fixes the monodromy around the cilium. -/
theorem loopAction_boundary (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod g m)
    (hκ : κ ≪≫ κ = θ.symm) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (V : C) :
    M V ≫ (loopAction hθ F g m ρ).hom.hom = M V :=
  FurtherTheory.AGS.boundaryMonodromy_comp
    (FurtherTheory.AGS.eq_partialBoundary (R := markedBoundaryWord g) rfl (fun _ => rfl) m ▸ ρ.2.1)
    (isMonodromyEndomorphism_loopAction hθ ρ) hκ hM V

/-- Pure elements fix the q-traces of the loops around the marked points. -/
theorem loopAction_marked (hθ : TensorCat.IsModular k θ) {ρ : boundaryMod g m}
    (hρ : IsPureLift g m ρ.1) (j : Fin m) (a : TensorCat.SimpleClass C) :
    quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out ≫
        (loopAction hθ F g m ρ).hom.hom =
      quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out := by
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨act, ha⟩ := FurtherTheory.AGS.exists_markedAction hθ F g m
  obtain ⟨U, hU⟩ := FurtherTheory.AGS.exists_generator_comp
    (isMonodromyEndomorphism_loopAction (F := F) hθ ρ) (hρ j)
  exact ha.quantumTrace_comp _ hθ hU a

/-- The twist about the disc on the torus with one marked point is conjugation with the commutator
of the handle times the loop of the point.  It fixes the q-traces of that loop. -/
theorem exists_loopAction_disc (hθ : TensorCat.IsModular k θ) (F : CoendAlgebra C) :
    ∃ τ : boundaryMod 1 1, τ.1 = MulAut.conj (.of 0 * (.of 1)⁻¹ * (.of 0)⁻¹ * .of 1 * .of 2) ∧
      τ ∈ pureBoundaryMod 1 1 ∧ ∀ a : TensorCat.SimpleClass C,
        quantumTrace θ (generator (graphPattern 1 1) F 2) a.out ≫ (loopAction hθ F 1 1 τ).hom.hom =
          quantumTrace θ (generator (graphPattern 1 1) F 2) a.out := by
  obtain ⟨h, h'⟩ := conj_boundary 1 1
  exact ⟨⟨_, h⟩, congrArg MulAut.conj markedBoundaryWord_one.2, h', loopAction_marked hθ h' 0⟩

/-- The twist about the cilium, conjugation with the element around it, fixes the invariant
elements. -/
theorem loopAction_conj_boundaryWord (hθ : TensorCat.IsModular k θ) (τ : boundaryMod g 0)
    (hτ : τ.1 = MulAut.conj (boundaryWord g)⁻¹) (x : 𝟙_ C ⟶ (graphAlgebra F g).X) :
    x ≫ (loopAction hθ F g 0 τ).hom.hom = x :=
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  FurtherTheory.AGS.comp_conj_boundaryWord hθ
    (hτ ▸ isMonodromyEndomorphism_loopAction hθ τ) x

/-- On the loop algebra of the torus in the semion category the twist about `a` does not act like
its inverse. -/
theorem exists_loopAction_twist :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint) (τ : boundaryMod 1 0), τ.1 = twistA (0 : Fin 1) ∧
      loopAction VecG.isModular_semion F 1 0 τ ≠ loopAction VecG.isModular_semion F 1 0 τ⁻¹ := by
  obtain ⟨F, hadj, φ, hφ, -, hφ'⟩ := exists_induced_twist
  let τ : boundaryMod 1 0 := ⟨twistA (0 : Fin 1), boundaryMod_torus.1⟩
  refine ⟨F, hadj, τ, rfl, fun h => hφ' ?_⟩
  have key := fun ρ : boundaryMod 1 0 => (isMonodromyEndomorphism_iff _ _ ρ.2.1 _).1
    (isMonodromyEndomorphism_loopAction (F := F) VecG.isModular_semion ρ)
  obtain rfl := induced_unique hφ (key τ).2.2
  rw [h]
  exact (key τ⁻¹).2.2

/-- **The monodromy of a product.**  On the torus with one marked point, with the normalised
matrices `B₁`, `A₁` and `M₁` of the loops `b₁`, `a₁` and `l₁`, the twist `a₁ ↦ b₁ a₁` carries `A₁`
to `κ⁻¹ B₁ A₁` and the monodromy `κ⁻¹ M₁ A₁` of `l₁ a₁` to the monodromy `κ⁻² M₁ B₁ A₁` of
`l₁ b₁ a₁`. -/
theorem exists_loopAction_product (hθ : TensorCat.IsModular k θ) (F : CoendAlgebra C)
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) : ∃ τ : boundaryMod 1 1,
      let X := loopMonodromy κ (graphPattern 1 1) F
      (∀ V, X 1 V ≫ (loopAction hθ F 1 1 τ).hom.hom = Monodromy.scale κ (-1) (X 0 * X 1) V) ∧
        ∀ V, Monodromy.scale κ (-1) (X 2 * X 1) V ≫ (loopAction hθ F 1 1 τ).hom.hom =
          Monodromy.scale κ (-2) (X 2 * X 0 * X 1) V := by
  obtain ⟨τ, hτ, h0, h1, h2⟩ := exists_twist_marked
  refine ⟨⟨τ, hτ⟩, ?_⟩
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm := by rw [hκ, Iso.symm_symm_eq]; exact hθ.1.2
  let u := FurtherTheory.AGS.loopUnit κ (graphPattern 1 1) F
  have hu : ∀ i, (u i).1 = loopMonodromy κ (graphPattern 1 1) F i := fun i => IsUnit.unit_spec _
  let M : FreeGroup (Fin 3) → Monodromy (graphAlgebra F 1 1).X := fun w =>
    Monodromy.scale κ (turnSum (graphPattern 1 1) w.toWord) (FreeGroup.lift u w).1
  have h : ∀ w V, M w V ≫ (loopAction hθ F 1 1 ⟨τ, hτ⟩).hom.hom = M (τ w) V :=
    (isMonodromyEndomorphism_loopAction (F := F) hθ ⟨τ, hτ⟩).root hκ fun w => ⟨hr, rfl⟩
  have hM : ∀ w n, turnSum (graphPattern 1 1) w.toWord = n →
      M w = Monodromy.scale κ n (FreeGroup.lift u w).1 := fun w n h => by rw [← h]
  have e1 : M (.of 1) = loopMonodromy κ (graphPattern 1 1) F 1 := by
    rw [hM _ 0 (by decide), Monodromy.scale_zero, FreeGroup.lift_apply_of, hu]
  refine ⟨fun V => ?_, fun V => ?_⟩
  · have e := h (.of 1) V
    rw [e1, h1, hM _ (-1) (by decide)] at e
    simpa [hu] using e
  · have e2 := h (.of 2 * .of 1) V
    rw [_root_.map_mul, h1, h2, hM _ (-1) (by decide), hM _ (-2) (by decide)] at e2
    simpa [hu, _root_.mul_assoc] using e2

/-- **The weights matter.**  In the semion category the twist `a₁ ↦ b₁ a₁` of the torus carries the
matrices `A₁` to `κ⁻¹ B₁ A₁`, it does not act like its inverse, and `κ⁻¹ B₁ A₁` is neither `B₁ A₁`
nor `κ B₁ A₁`. -/
theorem exists_loopAction_weight :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _)
      (τ : boundaryMod 1 0),
      let X := loopMonodromy κ (graphPattern 1 0) F
      let N := X 0 * X 1
      κ ≪≫ κ = (VecG.twist VecG.semion).symm ∧ τ.1 = twistA (0 : Fin 1) ∧
        loopAction VecG.isModular_semion F 1 0 τ ≠ loopAction VecG.isModular_semion F 1 0 τ⁻¹ ∧
        (∀ V, X 1 V ≫ (loopAction VecG.isModular_semion F 1 0 τ).hom.hom =
          Monodromy.scale κ (-1) N V) ∧
        Monodromy.scale κ (-1) N ≠ N ∧ Monodromy.scale κ (-1) N ≠ Monodromy.scale κ 1 N := by
  obtain ⟨F, hadj, τ, hτ, hne⟩ := exists_loopAction_twist
  obtain ⟨κ, hκ, -⟩ := isMonodromyEndomorphism_loopAction (F := F) VecG.isModular_semion τ
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm := by
    rw [hκ, Iso.symm_symm_eq]
    exact VecG.isModular_semion.1.2
  let u := FurtherTheory.AGS.loopUnit κ (graphPattern 1 0) F
  have hu : ∀ i, (u i).1 = loopMonodromy κ (graphPattern 1 0) F i := fun i => IsUnit.unit_spec _
  have hN : IsUnit
      (loopMonodromy κ (graphPattern 1 0) F 0 * loopMonodromy κ (graphPattern 1 0) F 1) :=
    hu 0 ▸ hu 1 ▸ (u 0 * u 1).isUnit
  have hw : ∀ n : ℤ, n = 0 ∨ n = 1 → Monodromy.scale κ (-1)
      (loopMonodromy κ (graphPattern 1 0) F 0 * loopMonodromy κ (graphPattern 1 0) F 1) ≠
        Monodromy.scale κ n
          (loopMonodromy κ (graphPattern 1 0) F 0 * loopMonodromy κ (graphPattern 1 0) F 1) :=
    fun n hn h => hne (Iso.ext (Mon.Hom.ext
      (FurtherTheory.AGS.eq_of_scale_eq_semion hκ hN hn (congrFun h) _ _)))
  refine ⟨F, hadj, κ, τ, hκ, hτ, hne, fun V => ?_, ?_, hw 1 (.inr rfl)⟩
  · have e := (isMonodromyEndomorphism_loopAction (F := F) VecG.isModular_semion τ).root hκ
      (M' := fun w => Monodromy.scale κ (turnSum (graphPattern 1 0) w.toWord)
        (FreeGroup.lift u w).1) (fun w => ⟨hr, rfl⟩) (.of 1) V
    have h1 : τ.1 (.of 1) = .of 0 * .of 1 := by
      rw [hτ]
      decide
    have e1 : turnSum (graphPattern 1 0) (FreeGroup.of (1 : Fin 2)).toWord = 0 := by decide
    have e2 : turnSum (graphPattern 1 0) (FreeGroup.of (0 : Fin 2) * .of 1).toWord = -1 := by decide
    rw [h1] at e
    simp only [e1, e2, Monodromy.scale_zero] at e
    simpa [hu] using e
  · have h := hw 0 (.inl rfl)
    rwa [Monodromy.scale_zero] at h

end LoopAction

section Pure

open TensorCat

/-- **The pure elements** are the kernel of the homomorphism that tells how an element permutes the
marked points. -/
theorem exists_permutation (g m : ℕ) : ∃ p : boundaryMod g m →* Equiv.Perm (Fin m),
    (∀ ρ j, IsConj (ρ.1 (FreeGroup.of (Fin.natAdd (2 * g) j)))
      (FreeGroup.of (Fin.natAdd (2 * g) (p ρ j)))) ∧ p.ker = pureBoundaryMod g m := by
  have inj : ∀ i j : Fin m, IsConj (FreeGroup.of (Fin.natAdd (2 * g) i))
      (FreeGroup.of (Fin.natAdd (2 * g) j)) → i = j := fun i j h => by
    let N : FreeGroup (Fin (2 * g + m)) →* Multiplicative ℤ :=
      FreeGroup.lift fun l => Multiplicative.ofAdd (if l = Fin.natAdd (2 * g) i then 1 else 0)
    have e := isConj_iff_eq.1 (N.map_isConj h)
    by_contra hij
    simp [N, Ne.symm hij] at e
  choose σ hσ using fun ρ : boundaryMod g m => ρ.2.2
  refine ⟨⟨⟨σ, Equiv.ext fun j => (inj _ _ (hσ 1 j)).symm⟩, fun ρ ρ' => Equiv.ext fun j =>
    inj _ _ ((hσ (ρ * ρ') j).symm.trans
      ((ρ.1.toMonoidHom.map_isConj (hσ ρ' j)).trans (hσ ρ _)))⟩, hσ, ?_⟩
  ext ρ
  constructor
  · intro h j
    have e : σ ρ = 1 := h
    simpa [e] using hσ ρ j
  · exact fun h => Equiv.ext fun j => inj _ _ ((hσ ρ j).symm.trans (h j))

/-- **Only pure elements restrict.**  Half a turn of two points of the sphere, labelled by the dual
of a class of `ℤ/3` and the class, gives no automorphism of the moduli algebra. -/
theorem exists_not_restrict :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle
        VecG.cyclicThreeComplex)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex),
        (tensorLeft X).IsLeftAdjoint) (x : VecG.ClassThreeComplex) (𝔸 : Type) (_ : Ring 𝔸)
      (_ : Algebra ℂ 𝔸) (π : (𝟙_ _ ⟶ (graphAlgebra F 0 2).X) →ₗ[ℂ] 𝔸)
      (hπ : IsModuliProjection ℂ (VecG.twist VecG.cyclicThreeComplex) F 0
        ![SimpleClass.dual ℂ x, x] π) (σ : boundaryMod 0 2),
      σ ∉ pureBoundaryMod 0 2 ∧ ∀ α : 𝔸 ≃ₐ[ℂ] 𝔸,
        ¬ ∀ y, α (π y) = π (y ≫ (loopAction hπ.1 F 0 2 σ).hom.hom) := by
  obtain ⟨F, hadj, κ, M, x, π, hκ, hM, hc, hne⟩ := FurtherTheory.AGS.exists_cornerMap_cyclicThree
  have : IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle
    VecG.cyclicThreeComplex)) := VecG.isFusion
  let _ := VecG.fintypeClassThreeComplex
  have hθ := VecG.isModular_cyclicThreeComplex
  have hx : ![SimpleClass.dual ℂ x, x] ∘ Fin.rev = ![x, SimpleClass.dual ℂ x] := by
    ext i
    fin_cases i <;> rfl
  have hπ := Supplements.AGS.isModuliProjection
    (K := ![SimpleClass.dual ℂ x, x]) hθ hκ hM (by rw [hx]; exact hc)
  obtain ⟨σ, hσ, -, h, hp, -⟩ := exists_halfTurn
  refine ⟨F, hadj, x, _, _, _, π, hπ, ⟨σ, hσ⟩, hp, fun α hα => hne ?_⟩
  have e := FurtherTheory.AGS.isCornerMap_quantumCharacter hθ hκ hM hc hκ 1 x
  have hr : IsRibbon (κ ≪≫ κ).symm := by
    rw [hκ, Iso.symm_symm_eq]
    exact hθ.1.2
  have hl := fun i => (FurtherTheory.AGS.CurveMonodromySanity.path_letter (F := F)
    (P := graphPattern 0 2) hr i _).2 rfl
  refine Eq.trans (congrArg π ?_) ((hα _).symm.trans ((congrArg α e).trans (α.commutes _)))
  exact (quantumCharacter_loopAction hθ ⟨σ, hσ⟩ hκ (hl 1) (h ▸ hl 0) x.out).symm

end Pure

section Action

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {θ κ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C}
  {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) S} {e : FatGraph (graphPattern g m) o}
  {H : Subgroup (Surface.Mod o (∅ : Set S))} {f : Surface.diffeoGroup o (∅ : Set S)}

/-- **The action on holonomies.**  A pure element carries the quantum character of the monodromy of
an element `w` to that of its image. -/
theorem moduliAction_quantumCharacter (hπ : IsModuliProjection ℂ θ F g K π)
    (ρ : pureBoundaryMod g m) (hκ : κ ≪≫ κ = θ.symm) {w : FreeGroup (Fin (2 * g + m))}
    {M M' : Monodromy (graphAlgebra F g m).X}
    (hM : FurtherTheory.AGS.IsPathMonodromy κ (graphPattern g m) F w M)
    (hM' : FurtherTheory.AGS.IsPathMonodromy κ (graphPattern g m) F (ρ.1.1 w) M') (V : C) :
    moduliAction hπ ρ (π (quantumCharacter κ M V)) = π (quantumCharacter κ M' V) := by
  rw [moduliAction_apply]
  exact congrArg π (quantumCharacter_loopAction hπ.1 ρ.1 hκ hM hM' V)

/-- The mapping classes act in at most one way: the action is determined by the projection. -/
theorem action_unique : Subsingleton (MappingClassAction θ F g K e π H) :=
  ⟨MappingClassAction.unique⟩

/-- A class acts by the automorphism of the loop algebra of any pure element over it. -/
theorem action_apply (A : MappingClassAction θ F g K e π H) (hf : QuotientGroup.mk f ∈ H)
    (ρ : pureBoundaryMod g m) (hρ : IsLift g m e f ρ.1.1) (x) : A.onModuliAlgebra ⟨_, hf⟩ (π x) =
      π (x ≫ (loopAction A.isModuliProjection.1 F g m ρ.1).hom.hom) := by
  rw [A.onModuliAlgebra_mk f hf ρ hρ, moduliAction_apply]

/-- The pure elements over the identity, as the twist about the disc on the torus, act trivially on
the moduli algebra, though not on the loop algebra; if they do, the pure mapping classes act. -/
theorem nonempty_action_iff (hπ : IsModuliProjection ℂ θ F g K π) :
    Nonempty (MappingClassAction θ F g K e π H) ↔
      (∀ f, QuotientGroup.mk f ∈ H ↔ ∃ ρ : pureBoundaryMod g m, IsLift g m e f ρ.1.1) ∧
        ∀ τ : pureBoundaryMod g m, IsLift g m e 1 τ.1.1 → moduliAction hπ τ = 1 :=
  nonempty_mappingClassAction_iff hπ

/-- On a closed surface mapping classes carry the q-trace of the holonomy of an element `w` to that
of its image. -/
theorem action_quantumTrace {π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[ℂ] 𝔸}
    {e : FatGraph (graphPattern g 0) o} (A : MappingClassAction θ F g Fin.elim0 e π H)
    (hf : QuotientGroup.mk f ∈ H) {ρ : MulAut (FreeGroup (Fin (2 * g)))} (hρ : IsLift g 0 e f ρ)
    {w : FreeGroup (Fin (2 * g))} {M M' : Monodromy (graphAlgebra F g).X}
    (hM : IsCurveMonodromy θ (standardPattern g) F w M)
    (hM' : IsCurveMonodromy θ (standardPattern g) F (ρ w) M') (V : C) :
    A.onModuliAlgebra ⟨_, hf⟩ (π (quantumTrace θ M V)) = π (quantumTrace θ M' V) :=
  (action_apply A hf ⟨⟨ρ, hρ.2.2.1⟩, fun j => j.elim0⟩ hρ _).trans
    (congrArg π (quantumTrace_loopAction A.isModuliProjection.1 ⟨ρ, hρ.2.2.1⟩ hM hM' V))

/-- On the plane, the sphere with one puncture, the mapping classes act for every label in every
modular category, and all are pure.  With the cilium in the disc round the puncture there is no
action. -/
theorem exists_action_plane {K : Fin 1 → TensorCat.SimpleClass C}
    {π : (𝟙_ C ⟶ (graphAlgebra F 0 1).X) →ₗ[ℂ] 𝔸} (hπ : IsModuliProjection ℂ θ F 0 K π) :
    ∃ e e' : FatGraph (graphPattern 0 1) (Manifold.Orientation.euclidean 2),
      (∀ H, Nonempty (MappingClassAction θ F 0 K e π H) ↔ H = ⊤) ∧
        ∀ H, IsEmpty (MappingClassAction θ F 0 K e' π H) := by
  obtain ⟨e, e', -, -, -, -, he, he'⟩ := isLift_plane
  have h1 : ∀ f, ∃ ρ : pureBoundaryMod 0 1, IsLift 0 1 e f ρ.1.1 := fun f => ⟨1, (he f 1).2 rfl⟩
  refine ⟨e, e', fun H => ?_, fun H => ⟨fun A => ?_⟩⟩
  · rw [nonempty_action_iff hπ, eq_top_iff, and_iff_left]
    · refine ⟨fun h x _ => ?_, fun h f => iff_of_true (h trivial) (h1 f)⟩
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
      exact (h f).2 (h1 f)
    · intro τ hτ
      obtain rfl : τ = 1 := Subtype.ext (Subtype.ext ((he _ _).1 hτ))
      exact map_one _
  · obtain ⟨ρ, hρ⟩ := (A.mem_iff 1).1 (one_mem H)
    exact he' _ _ hρ

/-- On the sphere with two punctures the classes of pure elements act for all labels in every
modular category.  Another class, that of an inversion, has lifts, but is not among them. -/
theorem exists_action_exchange {K : Fin 2 → TensorCat.SimpleClass C}
    {π : (𝟙_ C ⟶ (graphAlgebra F 0 2).X) →ₗ[ℂ] 𝔸} (hπ : IsModuliProjection ℂ θ F 0 K π) :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (e : FatGraph (graphPattern 0 2) ((Manifold.Orientation.euclidean 2).restrictOpens U))
      (f : Surface.diffeoGroup ((Manifold.Orientation.euclidean 2).restrictOpens U) (∅ : Set U))
      (H : Subgroup (Surface.Mod ((Manifold.Orientation.euclidean 2).restrictOpens U) (∅ : Set U))),
      (U : Set (EuclideanSpace ℝ (Fin 2))) = {0}ᶜ ∧ (∃ ρ, IsLift 0 2 e f ρ) ∧
      QuotientGroup.mk f ∉ H ∧ ∀ H', Nonempty (MappingClassAction θ F 0 K e π H') ↔ H' = H := by
  obtain ⟨U, e, f, hU, -, h1, h⟩ := isLift_exchange
  let H : Subgroup (Surface.Mod ((Manifold.Orientation.euclidean 2).restrictOpens U) (∅ : Set U)) :=
    { carrier := {x | ∃ f, QuotientGroup.mk f = x ∧ ∃ ρ : pureBoundaryMod 0 2, IsLift 0 2 e f ρ.1.1}
      one_mem' := ⟨1, rfl, 1, (h1 _).2 ⟨one_mem _, (1 : pureBoundaryMod 0 2).2⟩⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl, ρ, hρ⟩ ⟨f', rfl, ρ', hρ'⟩
        exact ⟨f * f', rfl, ρ * ρ', hρ.mul hρ'⟩
      inv_mem' := by
        rintro _ ⟨f, rfl, ρ, hρ⟩
        exact ⟨f⁻¹, rfl, ρ⁻¹, hρ.inv⟩ }
  have hH : ∀ f', QuotientGroup.mk f' ∈ H ↔ ∃ ρ : pureBoundaryMod 0 2, IsLift 0 2 e f' ρ.1.1 :=
    fun f' => ⟨fun ⟨f'', hf, ρ, hρ⟩ => ⟨ρ, (isLift_iff_of_mk_eq hf).1 hρ⟩,
      fun ⟨ρ, hρ⟩ => ⟨f', rfl, ρ, hρ⟩⟩
  refine ⟨U, e, f, H, hU, ?_, fun hf => ?_, fun H' => ?_⟩
  · obtain ⟨σ, hσ, -, -, hp, -⟩ := exists_halfTurn
    exact ⟨σ, (h σ).2 ⟨hσ, hp⟩⟩
  · obtain ⟨ρ, hρ⟩ := (hH f).1 hf
    exact ((h _).1 hρ).2 ρ.2
  · rw [nonempty_action_iff hπ, and_iff_left]
    · refine ⟨fun h' => Subgroup.ext fun x => ?_, fun h' => h' ▸ hH⟩
      obtain ⟨f', rfl⟩ := QuotientGroup.mk_surjective x
      exact (h' f').trans (hH f').symm
    · refine fun τ _ => AlgEquiv.ext fun y => ?_
      obtain ⟨c, rfl⟩ := surjective_algebraMap_of_two_points hπ y
      exact AlgEquiv.commutes _ c

end Action

section SphereAction

open TensorCat

/-- The mapping classes of the sphere act on the moduli algebra of the semion category, the field,
and they act trivially; all are pure.  On a zero map in place of the projection nothing acts. -/
theorem exists_action_sphere :
    ∃ (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : FatGraph (graphPattern 0 0) o)
      (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] ℂ)
      (A : MappingClassAction (VecG.twist VecG.semion) F 0 Fin.elim0 e π ⊤),
      (∀ f, A.onModuliAlgebra f = 1) ∧
      (∀ H, Nonempty (MappingClassAction (VecG.twist VecG.semion) F 0 Fin.elim0 e π H) → H = ⊤) ∧
        ∀ H, IsEmpty (MappingClassAction (VecG.twist VecG.semion) F 0 Fin.elim0 e
          (0 : (𝟙_ _ ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] ℂ) H) := by
  obtain ⟨o, ⟨e⟩⟩ := FatGraphSanity.nonempty_fatGraph (standardPattern 0)
  obtain ⟨F, hadj, π, h⟩ := exists_moduliProjection_semion
  have : IsEmpty (Fin (2 * 0 + 0)) := Fin.isEmpty
  have h1 : ∀ ρ : pureBoundaryMod 0 0, ρ = 1 := fun ρ =>
    Subtype.ext (Subtype.ext (MulEquiv.ext fun w => Subsingleton.elim _ _))
  have hl : ∀ f, ∃ ρ : pureBoundaryMod 0 0, IsLift 0 0 e f ρ.1.1 := fun f =>
    ⟨1, isLift_sphere e f⟩
  let A : MappingClassAction (VecG.twist VecG.semion) F 0 Fin.elim0 e π ⊤ :=
    { isModuliProjection := h
      mem_iff := fun f => iff_of_true trivial (hl f)
      onModuliAlgebra := 1
      onModuliAlgebra_mk := fun f _ ρ _ => by
        rw [h1 ρ, map_one]
        rfl }
  refine ⟨o, e, F, hadj, π, A, fun f => rfl, fun H ⟨A⟩ => eq_top_iff.2 fun x _ => ?_,
    fun H => ⟨fun A => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    exact (A.mem_iff f).2 (hl f)
  · obtain ⟨-, -, _, M, -, -, ⟨-, -, h1, -⟩, -⟩ := A.isModuliProjection
    exact zero_ne_one h1

end SphereAction

section TorusAction

open TensorCat
open Manifold (FlatTorus)

/-- **The mapping classes of the torus act** on its moduli algebra in every modular category; all
are pure. -/
theorem nonempty_action_torus_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C]
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {𝔸 : Type*}
    [Semiring 𝔸] [Algebra ℂ 𝔸] {π : (𝟙_ C ⟶ (graphAlgebra F 1).X) →ₗ[ℂ] 𝔸}
    (e : FatGraph (graphPattern 1 0) (FlatTorus.orientation 2))
    (hπ : IsModuliProjection ℂ θ F 1 Fin.elim0 π) (H : Subgroup _) :
    Nonempty (MappingClassAction θ F 1 Fin.elim0 e π H) ↔ H = ⊤ := by
  have h1 : ∀ f, ∃ ρ : pureBoundaryMod 1 0, IsLift 1 0 e f ρ.1.1 := fun f => by
    obtain ⟨ρ, hρ⟩ := FurtherTheory.AGS.exists_isLift_torus e f
    exact ⟨⟨⟨ρ, hρ.2.2.1⟩, fun j => j.elim0⟩, hρ⟩
  rw [nonempty_action_iff hπ, eq_top_iff, and_iff_left]
  · refine ⟨fun h x _ => ?_, fun h f => iff_of_true (h trivial) (h1 f)⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    exact (h f).2 (h1 f)
  · exact fun τ hτ => (moduliAction_eq_iff hπ τ 1).2 fun x => congrArg π
      (FurtherTheory.AGS.comp_loopAction_of_isLift_one e hπ.1 τ.1 hτ x).symm

/-- **A twist of the torus in the semion category** carries the q-trace of the holonomy of an
element to that of its image, which is another and is opposite to the one for the inverse twist. -/
theorem exists_action_torus :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (e : FatGraph (graphPattern 1 0) (FlatTorus.orientation 2))
      (π : (𝟙_ _ ⟶ (graphAlgebra F 1).X) →ₗ[ℂ]
        Module.End ℂ (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1))
      (A : MappingClassAction (VecG.twist VecG.semion) F 1 Fin.elim0 e π ⊤)
      (f : Surface.diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
      (ρ : MulAut (FreeGroup (Fin (2 * 1)))) (w : FreeGroup (Fin (2 * 1)))
      (M M₁ M₂ : Monodromy (graphAlgebra F 1).X)
      (V : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)),
      let θ := VecG.twist VecG.semion
      let φ := A.onModuliAlgebra ⟨QuotientGroup.mk f, trivial⟩
      IsLift 1 0 e f ρ ∧ IsCurveMonodromy θ (standardPattern 1) F w M ∧
        IsCurveMonodromy θ (standardPattern 1) F (ρ w) M₁ ∧
        IsCurveMonodromy θ (standardPattern 1) F (ρ⁻¹ w) M₂ ∧
        φ (π (quantumTrace θ M V)) = π (quantumTrace θ M₁ V) ∧
        φ⁻¹ (π (quantumTrace θ M V)) = π (quantumTrace θ M₂ V) ∧
        π (quantumTrace θ M₂ V) = -π (quantumTrace θ M₁ V) ∧ π (quantumTrace θ M₁ V) ≠ 0 ∧
        π (quantumTrace θ M₁ V) ≠ π (quantumTrace θ M V) := by
  obtain ⟨e⟩ := FatGraphSanity.nonempty_fatGraph_torus (FlatTorus.orientation 2)
  obtain ⟨F, hadj, π, f, ρ, w, M, M₁, M₂, V, hπ, hρ, hM, hM₁, hM₂, h⟩ :=
    FurtherTheory.AGS.exists_semion_torusTwist e
  obtain ⟨A⟩ := (nonempty_action_torus_iff e hπ ⊤).2 rfl
  refine ⟨F, hadj, e, π, A, f, ρ, w, M, M₁, M₂, V, hρ, hM, hM₁, hM₂,
    action_quantumTrace A trivial hρ hM hM₁ V, ?_, h⟩
  exact (DFunLike.congr_fun (map_inv A.onModuliAlgebra ⟨QuotientGroup.mk f, trivial⟩) _).symm.trans
    (action_quantumTrace A (f := f⁻¹) trivial hρ.inv hM hM₂ V)

/-- In the semion category a mapping class of the torus acts on the moduli algebra, neither
trivially nor like its inverse. -/
theorem exists_action_torus_ne :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (e : FatGraph (graphPattern 1 0) (FlatTorus.orientation 2)) (𝔸 : Type) (_ : Ring 𝔸)
      (_ : Algebra ℂ 𝔸) (π : (𝟙_ _ ⟶ (graphAlgebra F 1).X) →ₗ[ℂ] 𝔸)
      (A : MappingClassAction (VecG.twist VecG.semion) F 1 Fin.elim0 e π ⊤) (x : _) (a : 𝔸),
      A.onModuliAlgebra x a ≠ a ∧ A.onModuliAlgebra x⁻¹ a ≠ A.onModuliAlgebra x a := by
  obtain ⟨F, hadj, e, π, A, f, ρ, w, M, M₁, M₂, V, -, -, -, -, h₁, h₂, h, h0, hne⟩ :=
    exists_action_torus
  refine ⟨F, hadj, e, _, _, _, π, A, ⟨QuotientGroup.mk f, trivial⟩,
    π (quantumTrace (VecG.twist VecG.semion) M V), h₁ ▸ hne, fun h' => h0 ?_⟩
  rw [map_inv] at h'
  have h3 := h₂.symm.trans (h'.trans h₁)
  rw [h] at h3
  exact (smul_eq_zero.1 ((two_smul ℂ _).trans (eq_neg_iff_add_eq_zero.1 h3.symm))).resolve_left
    two_ne_zero

end TorusAction

end

end DefectTQFT.AGS.MappingClassActionSanity
