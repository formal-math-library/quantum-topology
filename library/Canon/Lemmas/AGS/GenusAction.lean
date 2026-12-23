import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.AGS.GenusFamilies
import Canon.Lemmas.AGS.Normalisation
import Mathlib.Algebra.Group.Pi.Units

/-!
# The loop algebra of a standard graph acts faithfully on a tensor power of the coend

The loop algebra of the standard graph of genus `g` acts on the `g`-th tensor power of the coend.
The action is faithful, so a family of matrices is known by its operators; the monodromy of the
loop around the cilium then exists and acts by the double braiding.

## Main results

* `AGS.exists_loopAction`: the action and the operators of the loops.
* `AGS.exists_boundaryAction`: the boundary monodromy and its operators.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- The operator of a matrix preceded by a map of `V`. -/
theorem matrixOperator_whiskerLeft {A W W' : C} (act : A ⊗ W ⟶ W') {V : C} [HasRightDual V]
    (f : V ⟶ V) (x : (Vᘁ : C) ⊗ V ⟶ A) :
    matrixOperator act ((Vᘁ : C) ◁ f ≫ x) = f ▷ W ≫ matrixOperator act x := by
  refine matrixOperator_eq _ _ ?_
  rw [comp_whiskerRight_assoc, whiskerRight_comp_eq act x, associator_naturality_middle_assoc,
    whiskerLeft_dualEval]

omit [BraidedCategory C] in
/-- Under a faithful action a matrix is known by its operator, and every map is an operator. -/
theorem IsFaithfulAction.bijective_matrixOperator {L W : C} [HasRightDual W] {act : L ⊗ W ⟶ W}
    (h : IsFaithfulAction act) (V : C) [HasRightDual V] :
    Function.Bijective fun x : (Vᘁ : C) ⊗ V ⟶ L => matrixOperator act x :=
  (Equiv.bijective _).comp <| Function.Bijective.comp
    ⟨fun _ _ e => (cancel_epi (α_ (Vᘁ : C) V W).inv).1 e,
      fun y => ⟨(α_ (Vᘁ : C) V W).hom ≫ y, by simp⟩⟩ (h.bijective _)

omit [BraidedCategory C] in
/-- The double braiding and a strand passing an evaluation, in the form of a linked crossing. -/
theorem linked_evaluation [BraidedCategory C] (U V : C) [HasRightDual U] :
    𝟙 _ ⊗≫ (β_ V (Uᘁ : C)).inv ▷ U ⊗≫ V ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 V =
      (Uᘁ : C) ◁ ((β_ U V).inv ≫ (β_ U V).hom ≫ (β_ V U).hom) ⊗≫
        ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V := by
  have hn := braiding_naturality_right V (ε_ U (Uᘁ : C))
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
  rw [Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (β_ V (Uᘁ : C)).inv ▷ U ⊗≫
        (V ◁ ε_ U (Uᘁ : C) ≫ (ρ_ V).hom ≫ (λ_ V).inv) ⊗≫ 𝟙 V := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ V (Uᘁ : C)).inv ≫ (β_ V (Uᘁ : C)).hom) ▷ U ⊗≫
          (Uᘁ : C) ◁ (β_ V U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V := by
        rw [hn]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable [RightRigidCategory C] (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- When the pairing of two linked loops is non-degenerate, every genus has a handle family on
the tensor power of the coend. -/
theorem exists_handleFamily {t : ∀ V : C, V ⟶ V}
    (ht : ∀ V : C, η_ V (Vᘁ : C) ≫ t V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C))
    (hnd : ∀ (loop : ∀ X : C, F.X ⊗ X ⟶ X) (ω : F.X ⊗ F.X ⟶ 𝟙_ C),
      (∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
        (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom)) →
      (∀ (X : C) [HasRightDual X], F.X ◁ F.ι X ≫ ω = (α_ F.X (Xᘁ : C) X).inv ≫
        (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫
          ε_ X (Xᘁ : C)) →
      ∀ Z : C, Function.Bijective fun x : Z ⟶ F.X => x ▷ F.X ≫ ω) :
    ∀ g : ℕ, ∃ φ : ℕ → ∀ V : C, V ⊗ GluingPattern.tensorPow F.X g ⟶
      V ⊗ GluingPattern.tensorPow F.X g, IsHandleFamily F t g φ
  | 0 => ⟨_, isHandleFamily_zero F t⟩
  | g + 1 => by
    obtain ⟨φ, hφ⟩ := exists_handleFamily ht hnd g
    obtain ⟨Ψ, hΨa, hΨ⟩ := exists_loopFamily F
    obtain ⟨B, hB⟩ := exists_action_of_natural F Ψ hΨa.natural
    obtain ⟨loop, ω, hloop, hω⟩ := exists_loopPairing F
    exact hφ.exists_succ F t hΨa hΨ hB
      (isFaithfulAction_torus F hΨ hB hloop hω (hnd loop ω hloop hω)) ht

/-- **The loop algebra acts faithfully.** The operators of the `i`-th loop form a handle
family. -/
theorem exists_loopAction {t : ∀ V : C, V ⟶ V} {g : ℕ} {W : C}
    {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsHandleFamily F t g φ) :
    ∃ act : (graphAlgebra F g).X ⊗ W ⟶ W,
      μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act ∧
      η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom ∧ IsFaithfulAction act ∧
      ∀ (i : Fin (2 * g)) (V : C),
        matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V := by
  have hex : ∀ i, ∃ a : F.X ⊗ W ⟶ W, i < 2 * g → ∀ (V : C) [HasRightDual V],
      F.ι V ▷ W ≫ a = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ i V) := fun i => by
    by_cases h : i < 2 * g
    · obtain ⟨a, ha⟩ := exists_action_of_natural F (φ i) (hφ.action i h).natural
      exact ⟨a, fun _ => ha⟩
    · obtain ⟨a, -⟩ := exists_action_of_natural F (fun V => 𝟙 (V ⊗ W)) (by simp)
      exact ⟨a, fun h' => absurd h' h⟩
  choose b hb using hex
  have hop : ∀ i < 2 * g, ∀ (V : C) [HasRightDual V], matrixOperator (b i) (F.ι V) = φ i V :=
    fun i h V _ => matrixOperator_eq _ _ (hb i h V)
  have hone : ∀ i < 2 * g, F.one ▷ W ≫ b i = (λ_ W).hom :=
    fun i h => (hφ.action i h).one_comp (hb i h)
  refine ⟨iterAction b (2 * g), ?_, ?_, hφ.faithful b hb, fun i V => ?_⟩
  · refine tensorPowMul_comp_iterAction (2 * g) (fun i h => (hφ.action i h).mul_comp (hb i h))
      fun i j hij hj => ?_
    have hx := hφ.exchange i j hij hj
    rw [crossing_rep_puncturedTorus F.linkedCrossing F.nestedCrossing hij hj]
    by_cases hh : i / 2 = j / 2
    · rw [if_pos hh]
      refine exchange_of_crossing (b i) (b j) _ (fun U V _ _ => (β_ V (Uᘁ : C)).inv)
        (fun U V => (β_ U V).hom ≫ (β_ V U).hom) (fun U V _ _ => ?_)
        (fun U V _ _ => linked_evaluation U V) fun U V _ _ => ?_
      · rw [F.ι_linkedCrossing_hom V U, linkedBraid_eq_innerCrossing]
      · rw [hop i (by omega) V, hop j hj U]
        simpa only [if_pos hh] using hx U V
    · rw [if_neg hh]
      refine exchange_of_crossing (b i) (b j) _ (fun U V _ _ => (β_ (Uᘁ : C) V).hom)
        (fun U V => 𝟙 (U ⊗ V)) (fun U V _ _ => ?_) (fun U V _ _ => ?_) fun U V _ _ => ?_
      · rw [braiding_naturality, braiding_eq_innerCrossing]
      · simpa using (braiding_inv_comp_evaluation V U).symm
      · rw [hop i (by omega) V, hop j hj U]
        simpa only [if_neg hh] using hx U V
  · exact tensorPowUnit_comp_iterAction (2 * g) hone
  · refine matrixOperator_eq _ _ ?_
    change (F.ι V ≫ factorIncl F.one (2 * g) i) ▷ W ≫ iterAction b (2 * g) = _
    rw [comp_whiskerRight_assoc, factorIncl_comp_iterAction (2 * g) hone, hb i i.isLt V]

/-- **The boundary monodromy exists and acts by the double braiding.** -/
theorem exists_boundaryAction {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {g : ℕ} {W : C}
    {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ) :
    ∃ (act : (graphAlgebra F g).X ⊗ W ⟶ W) (M : Monodromy (graphAlgebra F g).X),
      (∀ κ : 𝟭 C ≅ 𝟭 C, κ ≪≫ κ = θ.symm →
        IsBoundaryMonodromy κ F g 0 (Monodromy.scale κ (-1) M)) ∧
      μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act ∧
      η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom ∧ IsFaithfulAction act ∧
      ∀ V : C, matrixOperator act (M V) = (β_ V W).hom ≫ (β_ W V).hom := by
  obtain ⟨act, hmul, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  let e : Monodromy (graphAlgebra F g).X →* ∀ V : C, End (V ⊗ W) :=
    { toFun := fun M V => matrixOperator act (M V)
      map_one' := funext fun V => matrixOperator_monodromy_one act hone V
      map_mul' := fun M N => funext fun V => matrixOperator_monodromy_mul act hmul M N V }
  have hebij : Function.Bijective e := by
    refine ⟨fun M N h => funext fun V => (hfaith.bijective_matrixOperator V).1 (congrFun h V),
      fun f => ?_⟩
    choose M hM using fun V : C => (hfaith.bijective_matrixOperator V).2 (f V)
    exact ⟨M, funext hM⟩
  have hu : ∀ i : Fin (2 * g),
      IsUnit (generator (GluingPattern.puncturedTorus.rep g) F i) := fun i => by
    refine (isUnit_map_iff (MulEquiv.ofBijective e hebij) _).1 (Pi.isUnit_iff.2 fun V => ?_)
    change IsUnit (show End (V ⊗ W) from matrixOperator act _)
    rw [hgen i V]
    exact (isUnit_iff_isIso _).2 ((hφ.action i i.isLt).isIso V)
  let a : Fin g → (Monodromy (graphAlgebra F g).X)ˣ := fun i => (hu ⟨2 * i, by omega⟩).unit
  let a' : Fin g → (Monodromy (graphAlgebra F g).X)ˣ := fun i => (hu ⟨2 * i + 1, by omega⟩).unit
  let p : Monodromy (graphAlgebra F g).X :=
    ((List.finRange g).map fun i => a i * (a' i)⁻¹ * (a i)⁻¹ * a' i).prod.1
  refine ⟨act, fun V => (Vᘁ : C) ◁ ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫ p V,
    fun κ hκ => (isBoundaryMonodromy_unmarked_iff F hκ g _).2
      ⟨hθ, a, a', fun i => rfl, fun i => rfl, fun V =>
        (congrFun (Monodromy.scale_scale κ 1 (-1) _) V).trans
          (congrFun (Monodromy.scale_zero κ _) V)⟩,
    hmul, hone, hfaith, fun V => ?_⟩
  obtain ⟨A, A', hA, hprod⟩ := hφ.commutator V
  let ev : Monodromy (graphAlgebra F g).X →* End (V ⊗ W) :=
    (Pi.evalMonoidHom (fun V : C => End (V ⊗ W)) V).comp e
  have hp : matrixOperator act (p V) = End.asHom
      (End.of (θ.hom.app V ≫ θ.hom.app V) ^ g) ▷ W ≫ (β_ V W).hom ≫ (β_ W V).hom := by
    rw [← hprod]
    change ((Units.map ev) ((List.finRange g).map fun i =>
      a i * (a' i)⁻¹ * (a i)⁻¹ * a' i).prod).1 = _
    rw [map_list_prod, List.map_map]
    refine congrArg (fun l : List (End (V ⊗ W))ˣ => l.prod.1) (List.map_congr_left fun i _ => ?_)
    have h₁ : Units.map ev (a i) = A i :=
      Units.ext ((hgen ⟨2 * i, by omega⟩ V).trans (hA i).1.symm)
    have h₂ : Units.map ev (a' i) = A' i :=
      Units.ext ((hgen ⟨2 * i + 1, by omega⟩ V).trans (hA i).2.symm)
    simp only [Function.comp_apply, map_mul, map_inv, h₁, h₂]
  refine (matrixOperator_whiskerLeft act _ (p V)).trans ?_
  rw [hp, ← comp_whiskerRight_assoc]
  have hcancel : ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫
      End.asHom (End.of (θ.hom.app V ≫ θ.hom.app V) ^ g) = 𝟙 V := by
    let h : End V := θ.hom.app V
    let h' : End V := θ.inv.app V
    have hh : Commute h h' := by
      change θ.inv.app V ≫ θ.hom.app V = θ.hom.app V ≫ θ.inv.app V
      simp
    change (h * h) ^ g * h' ^ (2 * g) = 1
    rw [← pow_two, ← pow_mul, ← hh.mul_pow]
    rw [show h * h' = 1 from θ.inv_hom_id_app V, one_pow]
  rw [hcancel, id_whiskerRight, Category.id_comp]

end AGS
