import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.DerivedGeometry.VectorFields
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Canon.Lemmas.SatakeCategory.InverseImageSections

/-!
# Restricting an inverse image to a slice

Let `s` be a section of `p : Z → X`. An inverse image `N` along `p` of a quasi-coherent D-module
`M` restricts to `M` along `s`, semilinearly, sending the image of a section to that section, and
a vector field near a point of the slice restricting to one on `X` acts compatibly.

## Main definitions

* `DerivedGeometry.DModuleMap.IsUniversal.sliceHom`: the restriction to the slice.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

section Operators

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A vector field times a function is the function times it plus its value on the function. -/
theorem IsVectorField.mul_mulOn {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (b : Γ(X.left, U)) :
    v * mulOn X U b = mulOn X U (v.1 ⟨U, le_rfl⟩ b) + mulOn X U b * v := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun f => ?_)
  change v.1 V (restrictSections X V.2 b * f) =
    restrictSections X V.2 (v.1 ⟨U, le_rfl⟩ b) * f + restrictSections X V.2 b * v.1 V f
  rw [hv V, v.2.1 ⟨U, le_rfl⟩ V V.2]
  ring

/-- Vector fields add up. -/
theorem IsVectorField.sum {U : X.left.Opens} {ι : Type*} (t : Finset ι)
    {v : ι → differentialOperatorsOn X U} (hv : ∀ i ∈ t, IsVectorField (v i)) :
    IsVectorField (∑ i ∈ t, v i) := by
  intro V a b
  have e : ∀ f, (∑ i ∈ t, v i : differentialOperatorsOn X U).1 V f = ∑ i ∈ t, (v i).1 V f := by
    intro f
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
  rw [e, e, e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hv i hi V a b

end Operators

section Action

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

/-- The action is additive in the operator. -/
theorem add_operatorSMul (P Q : differentialOperatorsOn X U) (m : DSections M U) :
    operatorSMul M (P + Q) m = operatorSMul M P m + operatorSMul M Q m :=
  add_smul (R := differentialOperatorsOn X U) (M := sectionsModule X M U) P Q m

/-- A product of operators acts as the composite. -/
theorem mul_operatorSMul (P Q : differentialOperatorsOn X U) (m : DSections M U) :
    operatorSMul M (P * Q) m = operatorSMul M P (operatorSMul M Q m) :=
  mul_smul (α := differentialOperatorsOn X U) (β := sectionsModule X M U) P Q m

/-- A sum of operators acts as the sum. -/
theorem sum_operatorSMul {ι : Type*} (t : Finset ι) (P : ι → differentialOperatorsOn X U)
    (m : DSections M U) : operatorSMul M (∑ i ∈ t, P i) m = ∑ i ∈ t, operatorSMul M (P i) m :=
  Finset.sum_smul (R := differentialOperatorsOn X U) (M := sectionsModule X M U)

end Action

namespace DModuleMap.IsUniversal

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] {p : Z ⟶ X} {s : X ⟶ Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {ψ : DModuleMap p M N}
  (hψ : ψ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent] (hs : s ≫ p = 𝟙 X)

/-- The restriction of an inverse image along `p` to the slice `s`. -/
def sliceHom : (forgetAction Z).obj N ⟶
    (Scheme.Modules.pushforward s.left).obj ((forgetAction X).obj M) :=
  haveI := hψ.isIso_pullbackHom
  inv ψ.pullbackHom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction p.left).homEquiv _ _).symm
    ((Scheme.Modules.pushforwardId X.left).inv.app _ ≫
      (Scheme.Modules.pushforwardCongr (show 𝟙 X.left = s.left ≫ p.left by
        rw [← Over.comp_left, hs]; rfl)).hom.app _ ≫
      (Scheme.Modules.pushforwardComp s.left p.left).inv.app _)

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
include hs in
theorem preimage_le_of_le_preimage {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) : s.left ⁻¹ᵁ V ≤ U :=
  fun x hx => by
    have e : p.left (s.left x) = x := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]; rfl
    exact e ▸ h hx

/-- The restriction to the slice sends the image of a section to that section. -/
theorem sliceHom_app {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (m : DSections M U) :
    (hψ.sliceHom hs).app V (restrictDSection N h (ψ.app U m)) =
      restrictDSection M (preimage_le_of_le_preimage hs h) m := by
  have := hψ.isIso_pullbackHom
  rw [← ψ.pullbackHom_app_pullbackSection h m]
  change (ψ.pullbackHom.app V ≫ (hψ.sliceHom hs).app V) _ = _
  rw [← Scheme.Modules.Hom.comp_app, sliceHom, IsIso.hom_inv_id_assoc]
  refine (Scheme.Modules.homEquiv_symm_app_pullbackSection p.left
    (M := (forgetAction X).obj M) _ h m).trans ?_
  change ((forgetAction X).obj M).presheaf.map _ (((forgetAction X).obj M).presheaf.map _ m) = _
  refine
    (ConcreteCategory.congr_hom (((forgetAction X).obj M).presheaf.map_comp _ _) _).symm.trans ?_
  exact congrArg (fun i => (M.val.presheaf.map i) m) (Subsingleton.elim _ _)

/-- The restriction to the slice is semilinear. -/
theorem sliceHom_functionSMul {V : Z.left.Opens} (b : Γ(Z.left, V)) (n : DSections N V) :
    (hψ.sliceHom hs).app V (functionSMul N b n) =
      functionSMul M (s.left.app V b) ((hψ.sliceHom hs).app V n) :=
  Scheme.Modules.Hom.app_smul (hψ.sliceHom hs) b n

/-- The restriction to the slice commutes with restriction. -/
theorem sliceHom_restrict {V V' : Z.left.Opens} (h : V' ≤ V) (n : DSections N V) :
    (hψ.sliceHom hs).app V' (restrictDSection N h n) =
      restrictDSection M (s.left.preimage_mono h) ((hψ.sliceHom hs).app V n) :=
  ConcreteCategory.congr_hom ((hψ.sliceHom hs).mapPresheaf.naturality (homOfLE h).op) n

/-- The restriction to the slice intertwines two vector fields that agree on functions. -/
theorem sliceHom_vectorField {U : X.left.Opens} (hU : IsAffineOpen U) {d : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin d)) {V : Z.left.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ p.left ⁻¹ᵁ U) {v : differentialOperatorsOn Z V} (hv : IsVectorField v)
    {w : differentialOperatorsOn X (s.left ⁻¹ᵁ V)} (hw : IsVectorField w)
    (hvw : ∀ f, s.left.app V (v.1 ⟨V, le_rfl⟩ f) = w.1 ⟨_, le_rfl⟩ (s.left.app V f))
    (n : DSections N V) :
    (hψ.sliceHom hs).app V (operatorSMul N v n) =
      operatorSMul M w ((hψ.sliceHom hs).app V n) := by
  let R : DSections N V →+ DSections M (s.left ⁻¹ᵁ V) := ((hψ.sliceHom hs).app V).hom
  change R (operatorSMul N v n) = operatorSMul M w (R n)
  have hspan : n ∈ (⊤ : Submodule Γ(Z.left, V) Γ((forgetAction Z).obj N, V)) := trivial
  rw [← (hψ.isBaseChangeMap hU hV hVU).span_range] at hspan
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    have hT : s.left ⁻¹ᵁ V ≤ U := preimage_le_of_le_preimage hs hVU
    let D (i : Fin d) : differentialOperatorsOn X U := (differentialFrameOn X hU c).op i
    have hrep : RepresentsDerivative M U m c.coord fun i => operatorSMul M (D i) m := by
      intro U' hU' v' hv'
      refine (congrArg (fun P => operatorSMul M P (restrictDSection M hU' m))
        (vectorField_eq_sum hU c hU' hv')).trans ?_
      refine (sum_operatorSMul _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
      refine (mul_operatorSMul _ _ _).trans ?_
      exact congrArg (functionSMul M _)
        (PresheafOfModules.map_smul M.val (homOfLE hU').op (D l) m).symm
    refine (congrArg R (ψ.app_derivative U m _ _ hrep V hVU v hv)).trans ?_
    refine ((map_sum R _ _).trans ?_).trans
      (((congrArg (operatorSMul M w) (hψ.sliceHom_app hs hVU m)).trans
        (hrep _ hT w hw)).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (hψ.sliceHom_functionSMul hs _ _).trans
      (congrArg₂ (functionSMul M) ?_ (hψ.sliceHom_app hs hVU _))
    rw [hvw]
    refine congrArg (w.1 ⟨_, le_rfl⟩) ?_
    change (p.left.app U ≫ Z.left.presheaf.map (homOfLE hVU).op ≫ s.left.app V) (c.coord i) = _
    rw [← Category.assoc]
    change (p.left.appLE U V hVU ≫ s.left.app V) (c.coord i) = _
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have e : s.left ≫ p.left = 𝟙 X.left := by rw [← Over.comp_left, hs]; rfl
    simp only [e]
    rfl
  | zero =>
    exact ((congrArg R (smul_zero (A := N.val.obj (Opposite.op V))
      (show (differentialOperatorSheaf Z).obj.obj (Opposite.op V) from v))).trans
        ((map_zero R).trans ((smul_zero (A := M.val.obj (Opposite.op (s.left ⁻¹ᵁ V)))
          (show (differentialOperatorSheaf X).obj.obj (Opposite.op (s.left ⁻¹ᵁ V)) from w)).symm
            |>.trans
            (congrArg (operatorSMul M w) (map_zero R).symm))))
  | add x y _ _ hx hy =>
    refine ((congrArg R (smul_add (A := N.val.obj (Opposite.op V))
      (show (differentialOperatorSheaf Z).obj.obj (Opposite.op V) from v) x y)).trans
        (map_add R _ _)).trans ?_
    refine (congrArg₂ (· + ·) hx hy).trans (Eq.symm ?_)
    exact (congrArg (operatorSMul M w) (map_add R x y)).trans
      (smul_add (A := M.val.obj (Opposite.op (s.left ⁻¹ᵁ V))) _ _ _)
  | smul b x _ hx =>
    have hl : operatorSMul N v (functionSMul N b x) =
        functionSMul N (v.1 ⟨V, le_rfl⟩ b) x + functionSMul N b (operatorSMul N v x) := by
      refine (mul_operatorSMul _ _ _).symm.trans
        ((congrArg (fun P => operatorSMul N P x) (hv.mul_mulOn b)).trans ?_)
      exact (add_operatorSMul _ _ _).trans (congrArg (_ + ·) (mul_operatorSMul _ _ _))
    have hr : operatorSMul M w (functionSMul M (s.left.app V b) (R x)) =
        functionSMul M (w.1 ⟨_, le_rfl⟩ (s.left.app V b)) (R x) +
          functionSMul M (s.left.app V b) (operatorSMul M w (R x)) := by
      refine (mul_operatorSMul _ _ _).symm.trans
        ((congrArg (fun P => operatorSMul M P (R x)) (hw.mul_mulOn _)).trans ?_)
      exact (add_operatorSMul _ _ _).trans (congrArg (_ + ·) (mul_operatorSMul _ _ _))
    refine (congrArg R hl).trans ((map_add R _ _).trans ?_)
    refine (congrArg₂ (· + ·) (hψ.sliceHom_functionSMul hs _ _)
      ((hψ.sliceHom_functionSMul hs _ _).trans (congrArg (functionSMul M _) hx))).trans ?_
    rw [hvw]
    exact hr.symm.trans (congrArg (operatorSMul M w) (hψ.sliceHom_functionSMul hs b x).symm)

omit [Smooth X.hom] [Smooth Z.hom] hψ hs in
/-- Near the slice every vector field on it extends. -/
theorem exists_vectorField_lift [IsClosedImmersion s.left] {V : Z.left.Opens}
    (hV : IsAffineOpen V) {m : ℕ} (e : CoordinateSystem k Γ(Z.left, V) (Fin m))
    {w : differentialOperatorsOn X (s.left ⁻¹ᵁ V)} (hw : IsVectorField w) :
    ∃ v : differentialOperatorsOn Z V, IsVectorField v ∧
      ∀ f, s.left.app V (v.1 ⟨V, le_rfl⟩ f) = w.1 ⟨_, le_rfl⟩ (s.left.app V f) := by
  classical
  choose b hb using fun i => s.left.app_surjective V hV
    (w.1 ⟨_, le_rfl⟩ (s.left.app V (e.coord i)))
  refine ⟨∑ i, mulOn Z V (b i) * (differentialFrameOn Z hV e).op i,
    IsVectorField.sum _ fun i _ => IsVectorField.mulOn_mul
      (isVectorField_restrictOperators_op hV e le_rfl i) _, fun f => ?_⟩
  let : Algebra Γ(Z.left, V) Γ(X.left, s.left ⁻¹ᵁ V) := (s.left.app V).hom.toAlgebra
  have hk : ∀ c : k, s.left.app V (algebraMap k Γ(Z.left, V) c) = algebraMap k _ c := fun c => by
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Z.hom.appLE ⊤ V (le_top.trans_eq Z.hom.preimage_top.symm) ≫ s.left.app V).hom c = _
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [Over.w s]
    rfl
  have : IsScalarTower k Γ(Z.left, V) Γ(X.left, s.left ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq fun c => (hk c).symm
  let dl : Derivation k Γ(Z.left, V) Γ(X.left, s.left ⁻¹ᵁ V) :=
    (Algebra.linearMap Γ(Z.left, V) Γ(X.left, s.left ⁻¹ᵁ V)).compDer
      (∑ i, b i • e.deriv i)
  let dw : Derivation k Γ(X.left, s.left ⁻¹ᵁ V) Γ(X.left, s.left ⁻¹ᵁ V) :=
    Derivation.mk' (w.1 ⟨_, le_rfl⟩) (hw ⟨_, le_rfl⟩)
  have hd : dl = dw.compAlgebraMap Γ(Z.left, V) := e.derivation_ext fun j => by
    change s.left.app V ((∑ i, b i • e.deriv i) (e.coord j)) = _
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply,
      CoordinateSystem.deriv_coord, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j b, if_pos (Finset.mem_univ j), hb]
    rfl
  refine Eq.trans ?_ (Derivation.congr_fun hd f)
  refine congrArg (s.left.app V) ?_
  rw [Derivation.coeFn_coe, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    LinearMap.sum_apply, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change restrictSections Z le_rfl (b i) * ((differentialFrameOn Z hV e).op i).1 ⟨V, le_rfl⟩ f =
    b i * e.deriv i f
  rw [restrictSections_self, differentialFrameOn_op_apply]

end DModuleMap.IsUniversal

end DerivedGeometry
