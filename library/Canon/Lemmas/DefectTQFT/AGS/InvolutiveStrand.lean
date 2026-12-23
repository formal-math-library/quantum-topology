import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.AGS.StateSpaceTransport
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.DefectTQFT.AGS.GeneratorExt
import Canon.Lemmas.DefectTQFT.AGS.InducedEndomorphism
import Canon.Lemmas.DefectTQFT.AGS.ModuliConjugation
import Canon.Lemmas.DefectTQFT.AGS.RibbonElementOperator
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# A twist of the torus moves the characters of an involutive strand

Let `s` be an object with `s ⊗ s ≅ 𝟙` in a modular category and `θ_s = c` with `c ^ 2 = -1`, as
for the semion.  The operators of the loops of the torus at `s` square to the identity, while the
curves `a b` and `a⁻¹ b` have the framing exponents `-1` and `1`.  Hence on the moduli algebra of
the torus the quantum characters at `s` of these two curves are opposite and different, so the
twist about `a` and its inverse act differently.

## Main results

* `AGS.IsActionFamily.comp_self_of_tensorIso`: the operator at an involutive object squares to
  the identity.
* `DefectTQFT.exists_twistA_conjugation`: the twist about `a`, its inverse and the characters.
* `DefectTQFT.exists_semion_twistA_conjugation`: the example of the semion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory
  TensorCat MonObj _root_.AGS

universe w v u v'

noncomputable section

namespace AGS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The operator of a multiplicative family at an object that is its own tensor inverse, with a
scalar braiding, squares to the identity. -/
theorem IsActionFamily.comp_self_of_tensorIso {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsActionFamily φ) {s : C} (e : s ⊗ s ≅ 𝟙_ C) {b : k}
    (hb : (β_ s s).hom = b • 𝟙 (s ⊗ s)) : φ s ≫ φ s = 𝟙 _ := by
  have hinv : b • (β_ s s).inv = 𝟙 (s ⊗ s) := by
    conv_rhs => rw [← (β_ s s).hom_inv_id, hb, Linear.smul_comp, Category.id_comp]
  have hconj : BraidedCategory.conjLeft s (φ s) = s ◁ φ s := by
    have h : BraidedCategory.conjLeft s (φ s) =
        (α_ s s W).inv ≫ (α_ s s W).hom ≫ s ◁ φ s ≫ (α_ s s W).inv ≫
        (b • (β_ s s).inv) ▷ W ≫ (α_ s s W).hom := by
      simp only [BraidedCategory.conjLeft, hb, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    rw [h, hinv]
    simp
  have hnat := hφ.natural e.hom
  rw [hφ.unit, Category.comp_id, hφ.tensor, hconj, ← MonoidalCategory.whiskerLeft_comp] at hnat
  have h1 : s ◁ (φ s ≫ φ s) = 𝟙 _ := by
    have := (cancel_mono (e.hom ▷ W)).1 (hnat.symm.trans (Category.id_comp _).symm)
    rwa [← cancel_epi (α_ s s W).hom, ← cancel_mono (α_ s s W).inv, Category.comp_id,
      Iso.hom_inv_id, Category.assoc]
  -- `s ◁` is faithful, `s` being invertible
  have key : ∀ f : s ⊗ W ⟶ s ⊗ W, f = (λ_ (s ⊗ W)).inv ≫ e.inv ▷ (s ⊗ W) ≫
      (α_ s s (s ⊗ W)).hom ≫ s ◁ (s ◁ f) ≫ (α_ s s (s ⊗ W)).inv ≫ e.hom ▷ (s ⊗ W) ≫
        (λ_ (s ⊗ W)).hom := fun f => by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp [← comp_whiskerRight_assoc]
  rw [key (φ s ≫ φ s), h1, key (𝟙 _)]
  simp only [MonoidalCategory.whiskerLeft_id]

end AGS

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- An element has only one curve monodromy. -/
theorem curveMonodromy_unique {n : ℕ} {P : GluingPattern n} {w : FreeGroup (Fin n)}
    {M M' : Monodromy (GluingPattern.algebra P F).X}
    (h : AGS.IsCurveMonodromy θ P F w M) (h' : AGS.IsCurveMonodromy θ P F w M') : M = M' := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u', hu', h'⟩ := h'
  obtain rfl : u = u' := funext fun i => Units.ext ((hu i).trans (hu' i).symm)
  exact funext fun V => (h V).trans (h' V).symm

/-- A map of algebras that carries the monodromy of `w` to that of `w'` carries the quantum
character of the one to that of the other. -/
theorem quantumTrace_comp {n : ℕ} {P : GluingPattern n} {w w' : FreeGroup (Fin n)}
    {f : (GluingPattern.algebra P F).X ⟶ (GluingPattern.algebra P F).X}
    (h : ∃ M, AGS.IsCurveMonodromy θ P F w M ∧ AGS.IsCurveMonodromy θ P F w' fun V => M V ≫ f)
    {M M' : Monodromy (GluingPattern.algebra P F).X} (hM : AGS.IsCurveMonodromy θ P F w M)
    (hM' : AGS.IsCurveMonodromy θ P F w' M') (V : C) :
    quantumTrace θ M V ≫ f = quantumTrace θ M' V := by
  obtain ⟨M₀, h₀, h₀'⟩ := h
  obtain rfl := curveMonodromy_unique h₀ hM
  obtain rfl := curveMonodromy_unique h₀' hM'
  exact Category.assoc _ _ _

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The closing of a strand is linear. -/
theorem strandTrace_neg (V : C) {W : C} (h : V ⊗ W ⟶ V ⊗ W) :
    strandTrace θ V (-h) = -strandTrace θ V h := by
  have hn : (Vᘁ : C) ◁ (-h) = -((Vᘁ : C) ◁ h) := (tensorLeft (Vᘁ : C)).map_neg
  simp [strandTrace, dualEval_eq, hn]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] [Preadditive C] [MonoidalPreadditive C] in
/-- The closing of an invertible operator on an invertible strand is invertible. -/
theorem isIso_strandTrace {s W : C} (e : s ⊗ s ≅ 𝟙_ C) (h : s ⊗ W ⟶ s ⊗ W) [IsIso h] :
    IsIso (strandTrace θ s h) := by
  obtain ⟨_, _⟩ := ExactPairing.isIso_of_tensorIso (X := s) (Y' := (sᘁ : C)) e e
  rw [strandTrace, twistedCup, dualEval_eq]
  infer_instance

variable [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include k in
/-- The invariant vectors of the coend do not all vanish. -/
theorem exists_unit_hom_coend_ne_zero (F : CoendAlgebra C) : ∃ v : 𝟙_ C ⟶ F.X, v ≠ 0 := by
  have := IsFusion.simple_unit k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨a, -⟩ : ∃ a : TensorCat.SimpleClass C, a = SimpleClass.mk (𝟙_ C) := ⟨_, rfl⟩
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend k F
  refine ⟨η_ a.out (a.outᘁ : C) ≫ (β_ a.out (a.outᘁ : C)).hom ≫
    biproduct.ι (fun b : TensorCat.SimpleClass C => (b.outᘁ : C) ⊗ b.out) a ≫ e.hom, fun h => ?_⟩
  have hη : η_ a.out (a.outᘁ : C) = 0 := by
    have h' := congrArg (fun f => f ≫ e.inv ≫
      biproduct.π (fun b : TensorCat.SimpleClass C => (b.outᘁ : C) ⊗ b.out) a ≫
        (β_ a.out (a.outᘁ : C)).inv) h
    simpa using h'
  refine id_nonzero a.out ?_
  have hz := ExactPairing.evaluation_coevaluation a.out (a.outᘁ : C)
  rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
  calc 𝟙 a.out = (λ_ a.out).inv ≫ ((λ_ a.out).hom ≫ (ρ_ a.out).inv) ≫ (ρ_ a.out).hom := by simp
    _ = 0 := by rw [← hz]; simp

/-- **The twist about `a` on the moduli algebra of the torus.**  Endomorphisms of the loop
algebra induced by the twist and by its inverse act as conjugation with an element and its
inverse, and at an object `s` with `s ⊗ s ≅ 𝟙` and twist `c`, `c ^ 2 = -1`, the projected
characters of `a b` and `a⁻¹ b` are opposite and different. -/
theorem exists_twistA_conjugation (hθ : IsModular k θ) {s : C} (e : s ⊗ s ≅ 𝟙_ C) {c : k}
    (hc : θ.hom.app s = c • 𝟙 s) (hc2 : c * c = -1) (h2 : (2 : k) ≠ 0)
    {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍] {M₀ : Monodromy (graphAlgebra F 1).X}
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (hM₀ : IsBoundaryMonodromy κ F 1 0 M₀)
    (π : (𝟙_ C ⟶ (graphAlgebra F 1).X) →ₗ[k] Module.End k 𝕍) (hsurj : Function.Surjective π)
    (hmul : ∀ x y, π (invariantMul x y) = π x * π y)
    (hker : ∀ x, π x = 0 ↔
      invariantMul (traceProjection k θ (Monodromy.scale κ 1 M₀)) x = 0) :
    ∃ (f f' : graphAlgebra F 1 ⟶ graphAlgebra F 1) (K : 𝕍 ≃ₗ[k] 𝕍),
      (∀ w, ∃ M, AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F w M ∧
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F (twistA (0 : Fin 1) w)
          fun V => M V ≫ f.hom) ∧
      (∀ w, ∃ M, AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F w M ∧
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F ((twistA (0 : Fin 1))⁻¹ w)
          fun V => M V ≫ f'.hom) ∧
      (∀ x, π (x ≫ f.hom) = K.conj (π x)) ∧ (∀ x, π (x ≫ f'.hom) = K.symm.conj (π x)) ∧
      ∀ N N', AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F
          (handleA (0 : Fin 1) * handleB 0) N →
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F ((handleA 0)⁻¹ * handleB 0) N' →
        π (quantumTrace θ N' s) = -π (quantumTrace θ N s) ∧
          π (quantumTrace θ N' s) ≠ π (quantumTrace θ N s) := by
  obtain ⟨q, hq⟩ := exists_biproduct_iso_coend k F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
    (coevaluation_comp_twist_sq hθ.1.2)
    (fun loop ω hloop hω => bijective_linkPairing hθ F q hq loop ω hloop hω) 1
  obtain ⟨act, hact, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  have hop := matrixOperator_boundaryMonodromy hact hone hfaith hgen hφ hκ hM₀
  obtain ⟨ψ, hψ⟩ := exists_moduliCoordinates hθ hact hfaith (Monodromy.scale κ 1 M₀) hop π
    hsurj hmul hker
  have hK := implements_twistA hφ hθ le_rfl (0 : Fin 1)
  generalize twistAut hθ F _ = K at hK
  have hK' := hK.inv fun a => commute_operatorLift_strandTwist θ a
  obtain ⟨f, hf, hfw, hfx⟩ := exists_inducedEndomorphism hφ hact hone hfaith hgen hK
  obtain ⟨f', hf', hfw', hfx'⟩ := exists_inducedEndomorphism hφ hact hone hfaith hgen hK'
  let L := ψ.symm ≪≫ₗ Linear.homCongr k (Iso.refl _)
    (show GluingPattern.tensorPow F.X 1 ≅ _ from K) ≪≫ₗ ψ
  refine ⟨⟨f⟩, ⟨f'⟩, L, hfw, hfw', moduliProjection_comp_endomorphism hψ K hfx, fun x => ?_,
    fun N N' hN hN' => ?_⟩
  · exact (moduliProjection_comp_endomorphism hψ K⁻¹ hfx' x).trans
      (congrArg (fun l : 𝕍 ≃ₗ[k] 𝕍 => l.conj (π x)) (LinearEquiv.ext fun y => by
        simp [L]
        show ((Iso.refl _).inv ≫ ψ.symm y) ≫ K.inv = (Iso.refl _).hom ≫ ψ.symm y ≫ K.inv
        simp))
  obtain ⟨r, hr⟩ := exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C))
    (e.inv ≫ (β_ s s).hom ≫ e.hom)
  have hb : (β_ s s).hom = r • 𝟙 (s ⊗ s) := by
    calc (β_ s s).hom = e.hom ≫ (e.inv ≫ (β_ s s).hom ≫ e.hom) ≫ e.inv := by simp
      _ = r • 𝟙 _ := by simp [← hr]
  have hsq := (hφ.action 0 (by norm_num)).comp_self_of_tensorIso e hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc2
  -- the operators of the two curves at `s`
  have hN1 : matrixOperator act (N s) = c • (φ 1 s ≫ φ 0 s) := by
    rw [matrixOperator_curveMonodromy hφ hact hone hfaith hgen hN s,
      (framingExponent_twist_images (0 : Fin 1)).1, _root_.map_mul, handleLoopHom_of,
      handleLoopHom_of, neg_neg, zpow_one]
    show (φ 1 s ≫ φ 0 s) ≫ θ.hom.app s ▷ _ = _
    rw [hc]
    simp
  have hN2 : matrixOperator act (N' s) = -matrixOperator act (N s) := by
    have hinv : θ.inv.app s = -(c • 𝟙 s) := by
      have h : θ.hom.app s ≫ (-(c • 𝟙 s)) = 𝟙 _ := by
        simp [hc, smul_smul, hc2]
      calc θ.inv.app s = θ.inv.app s ≫ θ.hom.app s ≫ (-(c • 𝟙 s)) := by
            rw [h]; exact (Category.comp_id _).symm
        _ = _ := by simp
    have hN : AGS.framingExponent (GluingPattern.puncturedTorus.rep 1)
        ((handleA (0 : Fin 1))⁻¹ * handleB 0) = 1 := by decide
    rw [hN1, matrixOperator_curveMonodromy hφ hact hone hfaith hgen hN' s, hN,
      _root_.map_mul, _root_.map_inv, handleLoopHom_of, handleLoopHom_of, zpow_neg_one]
    show (φ 1 s ≫ (familyAut (hφ.action 0 (by norm_num)) s).inv) ≫ θ.inv.app s ▷ _ = _
    have hi : ∀ h, (familyAut (φ := φ 0) h s).inv = φ 0 s := fun h => by
      have h' := Iso.inv_hom_id_assoc (familyAut h s) (φ 0 s)
      rw [familyAut_hom, hsq, Category.comp_id] at h'
      exact h'
    rw [hi, hinv]
    have hn : ∀ (X : C) (p : s ⟶ s), (-p) ▷ X = -(p ▷ X) := fun X p => (tensorRight X).map_neg
    simp [hn, MonoidalLinear.smul_whiskerRight]
  let T := fun (M : Monodromy (graphAlgebra F 1).X) =>
    invariantOperator_quantumTrace_strandTrace (θ := θ) (act := act) (M := M)
      (fun V => rfl) s
  have hneg : π (quantumTrace θ N' s) = -π (quantumTrace θ N s) := by
    rw [← map_neg]
    refine congrArg π (hfaith.bijective_invariantOperator.1 ?_)
    rw [(isLinearMap_invariantOperator (k := k) act).map_neg, T, T, hN2, strandTrace_neg]
  refine ⟨hneg, fun heq => ?_⟩
  -- two opposite equal elements vanish, the characteristic not being `2`
  have h0 : π (quantumTrace θ N s) = 0 := by
    refine (smul_eq_zero.1 (?_ : (2 : k) • π (quantumTrace θ N s) = 0)).resolve_left h2
    rw [two_smul]
    nth_rw 1 [← heq, hneg]
    exact neg_add_cancel _
  have := (hφ.action 0 (by norm_num)).isIso s
  have := (hφ.action 1 (by norm_num)).isIso s
  have : IsIso (strandTrace θ s (matrixOperator act (N s))) := by
    have : IsIso (matrixOperator act (N s)) := by
      rw [hN1]
      exact ⟨c⁻¹ • inv (φ 1 s ≫ φ 0 s), by simp [smul_smul, hc0], by simp [smul_smul, hc0]⟩
    exact isIso_strandTrace e _
  obtain ⟨v, hv⟩ := exists_unit_hom_coend_ne_zero (k := k) F
  let v' : 𝟙_ C ⟶ GluingPattern.tensorPow F.X 1 := v ≫ (λ_ F.X).inv
  have h1 := hψ (quantumTrace θ N s) v'
  rw [h0, LinearMap.zero_apply, T, eq_comm, ψ.map_eq_zero_iff] at h1
  refine hv ?_
  have : v' = 0 := (cancel_mono (strandTrace θ s (matrixOperator act (N s)))).1
    (h1.trans zero_comp.symm)
  exact (cancel_mono (λ_ F.X).inv).1 (this.trans zero_comp.symm)

/-- **The semion category.**  On the moduli algebra of the torus the twist about `a` and its
inverse send the character of `b` to opposite elements, which are different. -/
theorem exists_semion_twistA_conjugation :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (M₀ : Monodromy (graphAlgebra F 1).X)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 1).X) →ₗ[ℂ]
        Module.End ℂ (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1))
      (f f' : graphAlgebra F 1 ⟶ graphAlgebra F 1)
      (K : (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1) ≃ₗ[ℂ]
        (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1))
      (s : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)),
      let θ := VecG.twist VecG.semion
      (∃ κ : 𝟭 _ ≅ 𝟭 _, κ ≪≫ κ = θ.symm ∧ IsBoundaryMonodromy κ F 1 0 M₀ ∧
        Function.Surjective π ∧ (∀ x y, π (invariantMul x y) = π x * π y) ∧
        π (traceProjection ℂ θ (Monodromy.scale κ 1 M₀)) = 1 ∧
        ∀ x, π x = 0 ↔ invariantMul (traceProjection ℂ θ (Monodromy.scale κ 1 M₀)) x = 0) ∧
      (∀ w, ∃ M, AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F w M ∧
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F (twistA (0 : Fin 1) w)
          fun V => M V ≫ f.hom) ∧
      (∀ w, ∃ M, AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F w M ∧
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F ((twistA (0 : Fin 1))⁻¹ w)
          fun V => M V ≫ f'.hom) ∧
      (∀ x, π (x ≫ f.hom) = K.conj (π x)) ∧ (∀ x, π (x ≫ f'.hom) = K.symm.conj (π x)) ∧
      ∀ N N', AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F
          (handleA (0 : Fin 1) * handleB 0) N →
        AGS.IsCurveMonodromy θ (AGS.standardPattern 1) F ((handleA 0)⁻¹ * handleB 0) N' →
        π (quantumTrace θ N' s) = -π (quantumTrace θ N s) ∧
          π (quantumTrace θ N' s) ≠ π (quantumTrace θ N s) := by
  let D := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := _root_.AGS.nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := _root_.AGS.exists_sqrt_natIso ℂ (VecG.twist VecG.semion (k := ℂ)).symm
  obtain ⟨M, hM₀, -, -, -, -, -, π, hs, hm, h1, hk⟩ := exists_boundary_cornerAlgebra
    VecG.isModular_semion hκ F 1 (LinearEquiv.refl ℂ (𝟙_ D ⟶ GluingPattern.tensorPow F.X 1))
  let s := VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo
  obtain ⟨f, f', K, h₁, h₂, h₃, h₄, h₅⟩ := exists_twistA_conjugation VecG.isModular_semion
    (s := s) (VecG.singleTensorIso VecG.genTwo VecG.genTwo ≪≫
      eqToIso (congrArg (VecG.single ℂ _) VecG.genTwo_mul_genTwo :))
    (c := Complex.I) (by
      rw [VecG.twist_hom_app_single, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
      rfl) Complex.I_mul_I two_ne_zero hκ hM₀ π hs hm
      (fun x => by rw [hk x, ← flatnessProjection_eq_traceProjection ℂ hκ])
  exact ⟨F, hadj, M, π, f, f', K, s,
    ⟨κ, hκ, hM₀, hs, hm, by rw [← flatnessProjection_eq_traceProjection ℂ hκ]; exact h1,
      fun x => by rw [hk x, ← flatnessProjection_eq_traceProjection ℂ hκ]⟩, h₁, h₂, h₃, h₄, h₅⟩

end DefectTQFT
