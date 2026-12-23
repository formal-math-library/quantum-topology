import Canon.Lemmas.AGS.Normalisation
import Canon.Lemmas.AGS.GenusAction
import Canon.Lemmas.DefectTQFT.AGS.HandleImplementation
import Canon.Lemmas.DefectTQFT.AGS.InnerEndomorphism

/-!
# Implemented automorphisms act on the loop algebra

A faithful action of the loop algebra of the standard graph turns the monodromy of a curve into
the corrected product of the operators of its letters.  Hence an implemented automorphism of the
free group induces an endomorphism of the loop algebra, which is conjugation by the implementer.

## Main results

* `DefectTQFT.exists_loopUnits`: the monodromies of the loops are units.
* `DefectTQFT.matrixOperator_curveMonodromy`: the operators of the monodromy of a curve.
* `DefectTQFT.matrixOperator_boundaryMonodromy`: the loop around the cilium.
* `DefectTQFT.exists_inducedEndomorphism`: the endomorphism of an implemented automorphism.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory MonObj _root_.AGS

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)
  {act : (graphAlgebra F g).X ⊗ W ⟶ W}
  (hmul : μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act)
  (hone : η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom) (hfaith : IsFaithfulAction act)
  (hgen : ∀ (i : Fin (2 * g)) (V : C),
    matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V)

include hmul hone hfaith hgen

/-- The monodromies of the loops are invertible and their products act by the operators of the
loops. -/
theorem exists_loopUnits :
    ∃ u : Fin (2 * g) → (Monodromy (graphAlgebra F g).X)ˣ,
      (∀ i, (u i).1 = generator (GluingPattern.puncturedTorus.rep g) F i) ∧
      ∀ (w : FreeGroup (Fin (2 * g))) (V : C),
        matrixOperator act ((FreeGroup.lift u w).1 V) = (handleLoopHom hφ w V).hom := by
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
  refine ⟨fun i => (hu i).unit, fun i => rfl, fun w V => ?_⟩
  have h : (Units.map ((Pi.evalMonoidHom (fun V : C => End (V ⊗ W)) V).comp e)).comp
      (FreeGroup.lift fun i => (hu i).unit) =
      ((Aut.unitsEndEquivAut (V ⊗ W)).symm.toMonoidHom.comp (Pi.evalMonoidHom _ V)).comp
        (handleLoopHom hφ) :=
    FreeGroup.ext_hom _ _ fun i => Units.ext <| by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, handleLoopHom_of]
      exact hgen i V
  exact congrArg Units.val (DFunLike.congr_fun h w)

omit hmul hone hfaith hgen [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A power of the twist of the strand. -/
theorem strandTwist_zpow_hom (θ : 𝟭 C ≅ 𝟭 C) (W : C) (n : ℤ) (V : C) :
    ((strandTwist θ W ^ n) V).hom = ((show Aut V from θ.app V) ^ n).hom ▷ W := by
  have h := map_zpow ((tensorRight W).mapAut V) (show Aut V from θ.app V) n
  rw [Pi.pow_apply]
  exact (congrArg Iso.hom h).symm

/-- **The operators of a curve monodromy.** -/
theorem matrixOperator_curveMonodromy {w : FreeGroup (Fin (2 * g))}
    {M : Monodromy (graphAlgebra F g).X}
    (hM : AGS.IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F w M) (V : C) :
    matrixOperator act (M V) = ((strandTwist θ W ^
        (-AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w) *
          handleLoopHom hφ w) V).hom := by
  obtain ⟨u, hu, hM⟩ := hM
  obtain ⟨u', hu', hop⟩ := exists_loopUnits hφ hmul hone hfaith hgen
  obtain rfl : u = u' := funext fun i => Units.ext ((hu i).trans (hu' i).symm)
  have hc := congrFun ((commute_strandTwist_loopHom θ (φ := fun m : Fin (2 * g) => φ m)
    (fun m => hφ.action m m.isLt) w).zpow_left
      (-AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w)).eq V
  rw [hM V]
  erw [matrixOperator_whiskerLeft]
  rw [hop]
  rw [← strandTwist_zpow_hom θ W]
  exact (congrArg Iso.hom hc).symm

include hφ in
/-- Every element has a curve monodromy. -/
theorem exists_curveMonodromy (w : FreeGroup (Fin (2 * g))) :
    ∃ M, AGS.IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F w M := by
  obtain ⟨u, hu, -⟩ := exists_loopUnits hφ hmul hone hfaith hgen
  exact ⟨_, u, hu, fun V => rfl⟩

/-- **An implemented automorphism induces an endomorphism of the loop algebra**, conjugation by
the implementer: it carries the monodromy of every element to that of its image. -/
theorem exists_inducedEndomorphism {ρ : MulAut (FreeGroup (Fin (2 * g)))} {K : Aut W}
    (hK : Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K) :
    ∃ f : (graphAlgebra F g).X ⟶ (graphAlgebra F g).X, IsMonHom f ∧
      (∀ w, ∃ M, AGS.IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F w M ∧
        AGS.IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F (ρ w)
          (fun V => M V ≫ f)) ∧
      ∀ x : 𝟙_ C ⟶ (graphAlgebra F g).X,
        invariantOperator act (x ≫ f) = K.inv ≫ invariantOperator act x ≫ K.hom := by
  obtain ⟨f, hf, -, hx, -⟩ := exists_endomorphism_of_iso hmul hone hfaith (show W ≅ W from K)
  refine ⟨f, hf, fun w => ?_, fun x => ?_⟩
  · obtain ⟨M, hM⟩ := exists_curveMonodromy hφ hmul hone hfaith hgen w
    obtain ⟨M', hM'⟩ := exists_curveMonodromy hφ hmul hone hfaith hgen (ρ w)
    refine ⟨M, hM, ?_⟩
    suffices h : (fun V => M V ≫ f) = M' by exact h ▸ hM'
    refine funext fun V => (hfaith.bijective_matrixOperator V).1 ?_
    refine Eq.trans ?_ (matrixOperator_curveMonodromy hφ hmul hone hfaith hgen hM' V).symm
    have hm := matrixOperator_curveMonodromy hφ hmul hone hfaith hgen hM V
    set N := AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
    have hw : operatorLift W K * (strandTwist θ W ^ (-N w) * handleLoopHom hφ w) *
        (operatorLift W K)⁻¹ = strandTwist θ W ^ (-N (ρ w)) * handleLoopHom hφ (ρ w) := by
      rw [← _root_.mul_assoc (operatorLift W K),
        ((commute_operatorLift_strandTwist θ K).zpow_right (-N w)).eq, _root_.mul_assoc,
        _root_.mul_assoc, ← _root_.mul_assoc (operatorLift W K) (handleLoopHom hφ w), hK w,
        ← _root_.mul_assoc, ← zpow_add]
      congr 2
      ring
    refine Eq.trans ?_ (congrArg Iso.hom (congrFun hw V))
    refine matrixOperator_eq _ _ ?_
    refine (hx (M V)).trans ?_
    erw [whiskerRight_comp_eq act (M V), hm]
    have key : ∀ (h : V ⊗ W ⟶ V ⊗ W) (p q : W ⟶ W),
        ((Vᘁ : C) ⊗ V) ◁ p ≫ ((α_ (Vᘁ : C) V W).hom ≫ dualEval V h) ≫ q =
          (α_ (Vᘁ : C) V W).hom ≫ dualEval V (V ◁ p ≫ h ≫ V ◁ q) := fun h p q => by
      simp only [dualEval_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_right_assoc, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
      simp
    exact key _ K.inv K.hom
  · simp only [invariantOperator, hx, Category.assoc]
    rw [← leftUnitor_inv_naturality_assoc]

omit hmul hone hfaith hgen hφ in
/-- The monodromy of the loop around the cilium acts by the double braiding. -/
theorem matrixOperator_boundaryMonodromy {act : (graphAlgebra F g).X ⊗ W ⟶ W}
    (hmul : μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act)
    (hone : η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom) (hfaith : IsFaithfulAction act)
    (hgen : ∀ (i : Fin (2 * g)) (V : C),
      matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V)
    (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) {M : Monodromy (graphAlgebra F g).X}
    (hM : IsBoundaryMonodromy κ F g 0 M) (V : C) :
    matrixOperator act (Monodromy.scale κ 1 M V) = (β_ V W).hom ≫ (β_ W V).hom := by
  obtain ⟨-, a, b, ha, hb, hM⟩ := (isBoundaryMonodromy_unmarked_iff F hκ g M).1 hM
  obtain ⟨u, hu, hop⟩ := exists_loopUnits hφ hmul hone hfaith hgen
  have ha' : ∀ i : Fin g, a i = u ⟨2 * i, by omega⟩ := fun i =>
    Units.ext ((ha i).trans (hu _).symm)
  have hb' : ∀ i : Fin g, b i = u ⟨2 * i + 1, by omega⟩ := fun i =>
    Units.ext ((hb i).trans (hu _).symm)
  have hR : ((List.finRange g).map fun i => a i * (b i)⁻¹ * (a i)⁻¹ * b i).prod =
      FreeGroup.lift u (AGS.boundaryWord g) := by
    simp [AGS.boundaryWord, map_list_prod, List.map_map, Function.comp_def, ha', hb']
  have he := congrFun (handleLoopHom_boundaryWord hφ) V
  rw [hM V, hR]
  erw [matrixOperator_whiskerLeft, hop, he]
  have hpow : ((strandTwist θ W ^ (2 * g)) V).hom =
      End.asHom ((show End V from θ.hom.app V) ^ (2 * g)) ▷ W := by
    rw [Pi.pow_apply]
    induction 2 * g with
    | zero => exact (id_whiskerRight V W).symm
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change θ.hom.app V ▷ W ≫ ((strandTwist θ W V) ^ n).hom = _
      rw [ih, ← comp_whiskerRight]
      rfl
  show ((show End V from θ.inv.app V) ^ (2 * g) : End V) ▷ W ≫
    ((strandTwist θ W ^ (2 * g)) V).hom ≫ (β_ V W).hom ≫ (β_ W V).hom = _
  rw [hpow, ← comp_whiskerRight_assoc]
  have hcancel : ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫
      End.asHom ((show End V from θ.hom.app V) ^ (2 * g)) = 𝟙 V := by
    let h : End V := θ.hom.app V
    let h' : End V := θ.inv.app V
    have hh : Commute h h' := by
      change θ.inv.app V ≫ θ.hom.app V = θ.hom.app V ≫ θ.inv.app V
      simp
    change h ^ (2 * g) * h' ^ (2 * g) = 1
    rw [← hh.mul_pow, show h * h' = 1 from θ.inv_hom_id_app V, one_pow]
  rw [hcancel, id_whiskerRight, Category.id_comp]

end DefectTQFT
