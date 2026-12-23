import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FreeModule
import Canon.Lemmas.ClassicalLanglands.TopForm.DualityGenerator

/-!
# D-modules on the rational point

On a scheme over `ℚ` with one point, whose functions are the constants, a D-module is free of rank
one as soon as its global sections are non-zero and embed additively into `ℚ`. So the tensor
product of the transfer bimodule of the identity with `D`, and `D ⊗ ω⁻¹`, are both `D`.

## Main results

* `ClassicalLanglands.RelativeBimodule.sheafTensorUnitIso`
* `ClassicalLanglands.RationalPoint.nonempty_iso_unit_of_injective`
* `ClassicalLanglands.RationalPoint.nonempty_pushforwardModules_id_iso_unit`
* `ClassicalLanglands.RationalPoint.nonempty_supported_dualityTarget_iso_unit`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace ClassicalLanglands

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj)

/-- `t ↦ t ⊗ 1`. -/
def tmulOne (U : Opens X) : T.carrier.obj (op U) →+ T.TensorObj (PresheafOfModules.unit R.obj) U :=
  AddMonoidHom.mk' (fun t => T.tmul (M := PresheafOfModules.unit R.obj) ⟨⊤, fun _ _ => trivial⟩ t (1 : R.obj.obj (op ⊤)))
    fun t t' => T.add_tmul _ t t' _

/-- The right action, as a biadditive map. -/
def actMap {U : Opens X} (V : Nhds f U) :
    T.carrier.obj (op U) →+ R.obj.obj (op V.1) →+ T.carrier.obj (op U) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun r => T.act V.2 (MulOpposite.op r) t)
      fun r r' => by rw [MulOpposite.op_add, map_add]; rfl)
    fun t t' => AddMonoidHom.ext fun r => map_add (T.act V.2 (MulOpposite.op r)) t t'

set_option maxHeartbeats 1000000 in
-- the sections of the free module and of the ring agree only after unfolding
/-- `t ⊗ r ↦ t r`. -/
def tensorUnitApp (U : Opens X) :
    T.TensorObj (PresheafOfModules.unit R.obj) U →ₗ[S.obj.obj (op U)] T.carrier.obj (op U) :=
  T.lift (RingHom.id _) (fun V => T.actMap V)
    (fun V s t r => (T.act V.2 (MulOpposite.op r)).map_smul s t)
    (fun V r t m => by
      change T.act V.2 (MulOpposite.op m) (T.act V.2 (MulOpposite.op r) t) =
        T.act V.2 (MulOpposite.op ((show R.obj.obj (op V.1) from r) *
          (show R.obj.obj (op V.1) from m))) t
      rw [MulOpposite.op_mul, map_mul]
      rfl)
    fun V V' j t m => (T.act_map_right j V'.2 m t).symm

set_option maxHeartbeats 1000000 in
-- the sections of the free module and of the ring agree only after unfolding
theorem tensorUnitApp_tmul {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U))
    (r : R.obj.obj (op V.1)) :
    T.tensorUnitApp U (T.tmul (M := PresheafOfModules.unit R.obj) V t r) =
      T.act V.2 (MulOpposite.op r) t := by
  unfold tensorUnitApp
  exact (T.lift_tmul (M := PresheafOfModules.unit R.obj) _ _ _ _ _ V t r).trans rfl

theorem tensorUnitApp_tmulOne {U : Opens X} (t : T.carrier.obj (op U)) :
    T.tensorUnitApp U (T.tmulOne U t) = t := by
  change T.tensorUnitApp U (T.tmul (M := PresheafOfModules.unit R.obj)
    (⟨⊤, fun _ _ => trivial⟩ : Nhds f U) t (1 : R.obj.obj (op ⊤))) = t
  rw [T.tensorUnitApp_tmul]
  rw [MulOpposite.op_one, map_one]
  rfl

theorem tmulOne_tensorUnitApp {U : Opens X} (z : T.TensorObj (PresheafOfModules.unit R.obj) U) :
    T.tmulOne U (T.tensorUnitApp U z) = z := by
  refine DFunLike.congr_fun (T.tensor_ext (φ := (T.tmulOne U).comp (T.tensorUnitApp U).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun V t r => ?_) z
  change T.tmul (M := PresheafOfModules.unit R.obj) (⟨⊤, fun _ _ => trivial⟩ : Nhds f U)
    (T.tensorUnitApp U (T.tmul (M := PresheafOfModules.unit R.obj) V t r)) (1 : R.obj.obj (op ⊤)) =
      T.tmul (M := PresheafOfModules.unit R.obj) V t r
  rw [T.tensorUnitApp_tmul V t r]
  refine ((T.tmul_map (M := PresheafOfModules.unit R.obj) _ (V' := V) (homOfLE le_top) _ _).symm.trans ?_)
  refine (T.act_tmul (M := PresheafOfModules.unit R.obj) V r t _).trans ?_
  refine congrArg (T.tmul (M := PresheafOfModules.unit R.obj) V t) ?_
  change (show R.obj.obj (op V.1) from r) *
    R.obj.map (homOfLE le_top : V.1 ⟶ ⊤).op (1 : R.obj.obj (op ⊤)) = r
  rw [map_one, mul_one]

/-- The tensor product of a bimodule with the free module is the bimodule. -/
def tensorUnitIso : T.tensorObj (PresheafOfModules.unit R.obj) ≅ T.carrier :=
  PresheafOfModules.isoMk (fun U => (LinearEquiv.ofBijective (T.tensorUnitApp U.unop)
      ⟨fun a b h => (T.tmulOne_tensorUnitApp a).symm.trans
        ((congrArg (T.tmulOne U.unop) h).trans (T.tmulOne_tensorUnitApp b)),
      fun t => ⟨_, T.tensorUnitApp_tmulOne t⟩⟩).toModuleIso)
    fun U V i => by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      exact DFunLike.congr_fun (T.tensor_ext
        (φ := (T.tensorUnitApp V.unop).toAddMonoidHom.comp (T.restrict i.unop).toAddMonoidHom)
        (ψ := (T.res i.unop).comp (T.tensorUnitApp U.unop).toAddMonoidHom) fun W t r => by
          change T.tensorUnitApp _ (T.restrict i.unop (T.tmul W t r)) =
            T.res i.unop (T.tensorUnitApp _ (T.tmul W t r))
          rw [T.restrict_tmul, T.tensorUnitApp_tmul W t r]
          exact (T.tensorUnitApp_tmul (nhdsMap i.unop W) _ r).trans
            (T.res_act i.unop W.2 r t).symm) z

variable (hT : Presheaf.IsSheaf (Opens.grothendieckTopology X) T.carrier.presheaf)

/-- A bimodule which is a sheaf is its tensor product with the free sheaf of rank one. -/
def sheafTensorUnitIso :
    T.sheafTensor.obj (PresheafOfModules.unit R.obj) ≅ (⟨T.carrier, hT⟩ : SheafOfModules.{u} S) :=
  (PresheafOfModules.sheafification (𝟙 S.obj)).mapIso T.tensorUnitIso ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit).app
      (⟨T.carrier, hT⟩ : SheafOfModules.{u} S)

end RelativeBimodule

attribute [local instance] sectionsAlgebra

namespace RationalPoint

section Unit

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

theorem eq_bot_or_eq_top [Subsingleton X.left] (U : X.left.Opens) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 h
    refine Or.inr (Opens.ext (Set.eq_univ_of_forall fun y => ?_))
    exact Subsingleton.elim x y ▸ hx

theorem subsingleton_sections_bot {R : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u}}
    (M : SheafOfModules.{u} R) : Subsingleton (M.val.obj (op (⊥ : X.left.Opens))) :=
  ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq' (X := X.left.toTopCat)
    ((SheafOfModules.toSheaf _).obj M) (fun i : PEmpty.{1} => i.elim) ⊥
    (fun i => i.elim) bot_le s t fun i => i.elim⟩

/-- On one point a module is free of rank one if a global section of it is a free generator. -/
theorem nonempty_iso_unit_of_bijective [Subsingleton X.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (y : M.val.obj (op ⊤))
    (hy : Function.Bijective fun P : (differentialOperatorSheaf X).obj.obj (op ⊤) => P • y) :
    Nonempty (SheafOfModules.unit (differentialOperatorSheaf X) ≅ M) := by
  let s : M.sections := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE le_top).op y) fun U V i => by
      rw [← PresheafOfModules.map_comp_apply]
      rfl
  let g := M.unitHomEquiv.symm s
  have hg : ∀ U, Function.Bijective (g.val.app (op U)) := fun U => by
    rcases eq_bot_or_eq_top U with rfl | rfl
    · have := subsingleton_sections_bot M
      have := subsingleton_sections_bot (SheafOfModules.unit (differentialOperatorSheaf X))
      exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
    · have h1 : g.val.app (op ⊤) (1 : (differentialOperatorSheaf X).obj.obj (op ⊤)) = y := by
        refine ((M.unitHomEquiv_apply_coe g (op ⊤)).symm.trans
          (congrArg (fun t : M.sections => t.val (op ⊤))
            (Equiv.apply_symm_apply M.unitHomEquiv s))).trans ?_
        exact congrArg (fun φ => φ y) (M.val.presheaf.map_id (op ⊤))
      refine Eq.mpr (congrArg Function.Bijective (funext fun (P : (differentialOperatorSheaf X).obj.obj (op ⊤)) => ?_)) hy
      refine (congrArg (g.val.app (op ⊤))
        (mul_one (P : (differentialOperatorSheaf X).obj.obj (op ⊤))).symm).trans ?_
      exact ((g.val.app (op ⊤)).hom.map_smul P _).trans (congrArg (P • ·) h1)
  let G := SheafOfModules.forget (differentialOperatorSheaf X) ⋙ PresheafOfModules.toPresheaf _
  have : ∀ U, IsIso ((G.map g).app U) := fun U => (ConcreteCategory.isIso_iff_bijective _).2 (hg U.unop)
  have : IsIso (G.map g) := NatIso.isIso_of_isIso_app _
  have : IsIso g := isIso_of_reflects_iso g G
  exact ⟨asIso g⟩

end Unit

section Rational

variable {X : Over (Spec (CommRingCat.of ℚ))} [Subsingleton X.left] [Nonempty X.left]

/-- On one point with constant functions every operator is a rational constant. -/
theorem algebraMap_differentialOperatorsOn_surjective
    (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤))) :
    Function.Surjective (algebraMap ℚ (differentialOperatorsOn X (⊤ : X.left.Opens))) := by
  intro P
  obtain ⟨c, hc⟩ := hk (P.1 ⟨⊤, le_rfl⟩ 1)
  refine ⟨c, Subtype.ext (funext fun V => LinearMap.ext fun a => ?_)⟩
  rcases eq_bot_or_eq_top V.1 with hV | hV
  · exact @Subsingleton.elim _ (show Subsingleton Γ(X.left, V.1) from hV ▸ inferInstance) _ _
  · obtain rfl : V = ⟨⊤, le_rfl⟩ := Subtype.ext hV
    obtain ⟨d, rfl⟩ := hk a
    change c • algebraMap ℚ Γ(X.left, ⊤) d = P.1 ⟨⊤, le_rfl⟩ (algebraMap ℚ Γ(X.left, ⊤) d)
    rw [Algebra.algebraMap_eq_smul_one d, map_smul, ← hc, smul_comm,
      Algebra.algebraMap_eq_smul_one c]

/-- **On the rational point a module whose sections are non-zero and embed additively in `ℚ` is
free of rank one.** -/
theorem nonempty_iso_unit_of_injective (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤)))
    (M : SheafOfModules.{0} (differentialOperatorSheaf X)) (y : M.val.obj (op ⊤)) (hy : y ≠ 0)
    (v : M.val.obj (op ⊤) →+ ℚ) (hv : Function.Injective v) :
    Nonempty (SheafOfModules.unit (differentialOperatorSheaf X) ≅ M) := by
  refine nonempty_iso_unit_of_bijective M y ?_
  let e := algebraMap ℚ (differentialOperatorsOn X (⊤ : X.left.Opens))
  let act : ℚ →+ ℚ := AddMonoidHom.mk'
    (fun c => v ((e c : (differentialOperatorSheaf X).obj.obj (op ⊤)) • y)) fun a b => by
      rw [map_add]
      exact (congrArg v (add_smul (e a : (differentialOperatorSheaf X).obj.obj (op ⊤)) (e b) y)).trans
        (map_add v _ _)
  have h1 : act 1 = v y :=
    congrArg v ((congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op ⊤) => P • y)
      (map_one e)).trans (one_smul _ y))
  have hact : ∀ c, act c = c * v y := fun c => by
    rw [← h1]
    simpa using map_rat_smul act c 1
  have hvy : v y ≠ 0 := fun h => hy (hv (h.trans (map_zero v).symm))
  refine ⟨fun P Q h => ?_, fun t => ⟨e (v t / v y), hv ?_⟩⟩
  · obtain ⟨a, rfl⟩ := algebraMap_differentialOperatorsOn_surjective hk P
    obtain ⟨b, rfl⟩ := algebraMap_differentialOperatorsOn_surjective hk Q
    have h' : act a = act b := congrArg v h
    rw [hact, hact, mul_left_inj' hvy] at h'
    rw [h']
  · exact (hact _).trans (div_mul_cancel₀ _ hvy)

variable [Smooth X.hom]

/-- Over one point a form of dimension zero is its constant value. -/
theorem topForm_ext_of_dimensionLocus_zero (hX : dimensionLocus X 0 = ⊤) {η θ : TopForm X ⊤}
    (h : η.eval 0 ⟨⊤, le_inf le_rfl hX.ge⟩ Fin.elim0 = θ.eval 0 ⟨⊤, le_inf le_rfl hX.ge⟩ Fin.elim0) :
    η = θ := by
  apply Subtype.ext
  funext i
  obtain ⟨n, W, hW⟩ := i
  refine AlternatingMap.ext fun v => ?_
  have key : ∀ W' : X.left.Opens, W' = ⊥ → Subsingleton Γ(X.left, W') := by
    rintro _ rfl
    infer_instance
  refine Or.elim (eq_bot_or_eq_top (X := X) W) (fun hW' => ?_) (fun hW' => ?_)
  · exact @Subsingleton.elim _ (key W hW') _ _
  · subst hW'
    let x : X.left := Classical.arbitrary X.left
    have hn : n = 0 := dimensionLocus_unique
      (show x ∈ dimensionLocus X n from (hW (Opens.mem_top x)).2)
      (show x ∈ dimensionLocus X 0 from hX.ge trivial)
    subst hn
    rw [show v = Fin.elim0 from funext fun i => i.elim0]
    exact h

/-- The form of degree zero with value one. -/
def unitForm (U : X.left.Opens) : TopForm X U :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => AlternatingMap.constLinearEquivOfIsEmpty 1
    | ⟨_ + 1, _⟩ => 0,
  fun n W W' h v => by
    cases n with
    | zero => exact map_one _
    | succ n => exact map_zero _⟩

/-- The value of a form on one point. -/
def pointValue (hX : dimensionLocus X 0 = ⊤) (η : TopForm X ⊤) : Γ(X.left, ⊤) :=
  η.eval 0 ⟨⊤, le_inf le_rfl hX.ge⟩ Fin.elim0

theorem eq_smul_unitForm (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤)))
    (hX : dimensionLocus X 0 = ⊤) (η : TopForm X ⊤) :
    ∃ c : ℚ, η = algebraMap ℚ Γ(X.left, ⊤) c • unitForm ⊤ := by
  obtain ⟨c, hc⟩ := hk (pointValue hX η)
  refine ⟨c, topForm_ext_of_dimensionLocus_zero hX ?_⟩
  refine (hc.symm.trans ?_)
  refine (Eq.symm ?_ : _ = _)
  refine (eval_formSMul _ _ 0 ⟨⊤, le_inf le_rfl hX.ge⟩ Fin.elim0).trans ?_
  exact (congrArg (· * _) (restrictSections_self X ⊤ _)).trans (mul_one _)

/-- An additive map on the forms of the rational point which kills the constant form is zero. -/
theorem addMonoidHom_topForm_eq_zero (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤)))
    (hX : dimensionLocus X 0 = ⊤) {A : Type*} [AddCommGroup A] [Module ℚ A]
    (φ : TopForm X ⊤ →+ A) (h : φ (unitForm ⊤) = 0) (η : TopForm X ⊤) : φ η = 0 := by
  obtain ⟨c, rfl⟩ := eq_smul_unitForm hk hX η
  let g : ℚ →+ A :=
    AddMonoidHom.mk' (fun a => φ (algebraMap ℚ Γ(X.left, ⊤) a • unitForm ⊤)) fun a b => by
      rw [map_add, add_smul, map_add]
  have h1 : g 1 = 0 := by
    change φ (algebraMap ℚ Γ(X.left, ⊤) 1 • unitForm ⊤) = 0
    rw [map_one, one_smul, h]
  have h2 := map_rat_smul g c 1
  rw [h1, smul_zero, smul_eq_mul, mul_one] at h2
  exact h2

theorem subsingleton_topForm_bot : Subsingleton (TopForm X (⊥ : X.left.Opens)) := by
  refine ⟨fun η θ => TopForm.ext fun n W v => ?_⟩
  have key : ∀ W' : X.left.Opens, W' = ⊥ → Subsingleton Γ(X.left, W') := by
    rintro _ rfl
    infer_instance
  exact @Subsingleton.elim _ (key W.1 (le_bot_iff.1 (W.2.trans inf_le_left))) _ _

omit [Smooth X.hom] [Subsingleton X.left] in
theorem nontrivial_sections_top : Nontrivial Γ(X.left, ⊤) :=
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, trivial⟩⟩
  inferInstance

/-- The rational number which a function on the rational point is. -/
def constantValue (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤))) :
    Γ(X.left, ⊤) ≃+ ℚ :=
  have := nontrivial_sections_top (X := X)
  (RingEquiv.ofBijective (algebraMap ℚ Γ(X.left, ⊤))
    ⟨(algebraMap ℚ Γ(X.left, ⊤)).injective, hk⟩).symm.toAddEquiv

/-- Evaluation of forms on a point of dimension zero is an operator from forms to functions. -/
def pointEvaluation (hX : dimensionLocus X 0 = ⊤) : formHomsOn X ⊤ :=
  let L : ∀ V : X.left.Opens, TopForm X V →ₗ[Γ(X.left, V)] Γ(X.left, V) := fun V =>
    { toFun := fun η => η.eval 0 ⟨V, le_inf le_rfl (le_top.trans hX.ge)⟩ Fin.elim0
      map_add' := fun η θ => eval_add η θ 0 _ _
      map_smul' := fun a η => (eval_formSMul a η 0 _ _).trans
        (congrArg (· * _) (restrictSections_self X V a)) }
  have hL : ∀ {V V' : X.left.Opens} (h : V' ≤ V) (η : TopForm X V),
      restrictSections X h (L V η) = L V' (TopForm.restrict h η) := fun {V V'} h η =>
    (TopForm.restrict_eval η (W := ⟨V, le_inf le_rfl (le_top.trans hX.ge)⟩)
      (W' := ⟨V', le_inf h (le_top.trans hX.ge)⟩) h Fin.elim0).trans
      (congrArg (η.eval 0 ⟨V', le_inf h (le_top.trans hX.ge)⟩) (funext fun i => i.elim0))
  ⟨fun V => (L V.1).restrictScalars ℚ, fun _ _ h η => hL h η, fun V η => by
    have e : formHomEval (fun V : {V : X.left.Opens // V ≤ ⊤} => (L V.1).restrictScalars ℚ) V η =
        (mulOn X V.1 (L V.1 η)).1 :=
      funext fun W => LinearMap.ext fun a =>
        (((L W.1).map_smul a (TopForm.restrict W.2 η)).trans (mul_comm _ _)).trans
          (congrArg (· * a) (hL W.2 η).symm)
    rw [e]; exact SetLike.coe_mem _⟩

theorem dualityTargetSection_top_surjective :
    Function.Surjective (dualityTargetSection X (⊤ : X.left.Opens)) := fun t => by
  let x : X.left := Classical.arbitrary X.left
  obtain ⟨V, h, hx, Ψ, hΨ⟩ := exists_dualityTargetSection_eq X t (Opens.mem_top x)
  have hV : V = ⊤ := by
    ext y
    exact iff_of_true (Subsingleton.elim x y ▸ hx) trivial
  subst hV
  exact ⟨Ψ, hΨ.trans (restrictSection_self (dualityTarget X) t)⟩

theorem formHomsOn_eq_zero (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤)))
    (hX : dimensionLocus X 0 = ⊤) (Φ : formHomsOn X ⊤)
    (h : Φ.1 ⟨⊤, le_rfl⟩ (unitForm ⊤) = 0) : Φ = 0 := by
  refine formHomsOn_ext fun V η => ?_
  obtain ⟨V, hV⟩ := V
  refine Or.elim (eq_bot_or_eq_top (X := X) V) (fun hV' => ?_) (fun hV' => ?_)
  · subst hV'
    exact @Subsingleton.elim Γ(X.left, ⊥) inferInstance _ _
  · subst hV'
    exact addMonoidHom_topForm_eq_zero hk hX (Φ.1 ⟨⊤, le_rfl⟩).toAddMonoidHom h η

/-- **On the rational point `D ⊗ ω⁻¹` with the second action is `D`.** -/
theorem nonempty_supported_dualityTarget_iso_unit
    (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤))) (hX : dimensionLocus X 0 = ⊤)
    {L : X.left.Opens} (hL : L = ⊤) :
    Nonempty (SheafOfModules.unit (differentialOperatorSheaf X) ≅
      (SheafOfModules.restrictScalars (secondFactor X)).obj
        (sectionsSupportedIn (dualityTarget X) L)) := by
  subst hL
  let e : formHomsOn X ⊤ ≃+ (dualityTarget X).val.obj (op (⊤ : X.left.Opens)) :=
    AddEquiv.ofBijective (dualityTargetSection X ⊤)
      ⟨dualityTargetSection_injective X ⊤, dualityTargetSection_top_surjective⟩
  let w : formHomsOn X ⊤ →+ ℚ := AddMonoidHom.mk'
    (fun Φ => constantValue hk (Φ.1 ⟨⊤, le_rfl⟩ (unitForm ⊤)))
    fun Φ Φ' => map_add (constantValue hk) _ _
  let v : ((SheafOfModules.restrictScalars (secondFactor X)).obj
      (sectionsSupportedIn (dualityTarget X) ⊤)).val.obj (op ⊤) →+ ℚ := AddMonoidHom.mk'
    (fun s : (sectionsSupportedIn (dualityTarget X) ⊤).val.obj (op ⊤) => w (e.symm s.1))
    fun s s' => (congrArg w (map_add e.symm _ _)).trans (map_add w _ _)
  refine nonempty_iso_unit_of_injective hk _
    (⟨e (pointEvaluation hX), fun x _ hx => absurd trivial hx⟩ :
      (sectionsSupportedIn (dualityTarget X) ⊤).val.obj (op ⊤)) (fun h => ?_) v
    ((injective_iff_map_eq_zero v).2 fun s hs => ?_)
  · have := nontrivial_sections_top (X := X)
    have h' : pointEvaluation hX = 0 := e.injective ((congrArg Subtype.val h).trans (map_zero e).symm)
    exact one_ne_zero (α := Γ(X.left, ⊤))
      (congrArg (fun Φ : formHomsOn X ⊤ => Φ.1 ⟨⊤, le_rfl⟩ (unitForm ⊤)) h')
  · have h0 := formHomsOn_eq_zero hk hX _
      ((constantValue hk).injective ((hs : w _ = 0).trans (map_zero _).symm))
    refine Subtype.ext ?_
    exact (e.apply_symm_apply _).symm.trans ((congrArg e h0).trans (map_zero e))

/-- **On the rational point `D_{X←X}` is `D`.** -/
theorem nonempty_pushforwardModules_id_iso_unit
    (hk : Function.Surjective (algebraMap ℚ Γ(X.left, ⊤))) (hX : dimensionLocus X 0 = ⊤) :
    Nonempty (SheafOfModules.unit (differentialOperatorSheaf X) ≅
      (pushforwardModules (𝟙 X)).obj
        (⟨(transferBimoduleLeft (𝟙 X)).carrier, (formRelativeAction (𝟙 X)).isSheaf⟩)) := by
  let y : (formSetting (𝟙 X)).operators ⊤ := ⟨fun p => restrictFormLinear X p.2.2,
    fun _ _ _ _ _ => rfl, fun _ _ => ⟨⊤, trivial, 0, fun p _ =>
      isOrderLE_zero_iff.2 fun a η => TopForm.restrict_smul p.2.2 a η⟩⟩
  have := nontrivial_sections_top (X := X)
  let v : (formSetting (𝟙 X)).operators ⊤ →+ ℚ := AddMonoidHom.mk'
    (fun φ => constantValue hk (pointValue hX (φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ (unitForm ⊤))))
    fun φ φ' => by
      refine Eq.trans (congrArg (constantValue hk) ?_) (map_add (constantValue hk) _ _)
      rfl
  have hy : y ≠ 0 := fun h => one_ne_zero (α := Γ(X.left, ⊤))
    (congrArg (fun φ : (formSetting (𝟙 X)).operators ⊤ =>
      pointValue hX (φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ (unitForm ⊤))) h)
  have hv : ∀ φ, v φ = 0 → φ = 0 := fun φ hφ => by
    refine OperatorSetting.operators_ext fun p η => ?_
    refine Or.elim (eq_bot_or_eq_top (X := X) p.1.2) (fun hB' => ?_) (fun hB' => ?_)
    · exact @Subsingleton.elim _ (by rw [hB']; exact subsingleton_topForm_bot) _ _
    · have hA : p.1.1 = ⊤ := top_le_iff.1 ((hB'.symm.le.trans p.2.2))
      obtain rfl : p = ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ := Subtype.ext (Prod.ext hA hB')
      let φ' : TopForm X ⊤ →+ Γ(X.left, ⊤) := AddMonoidHom.mk'
        (fun θ => pointValue hX (φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ θ))
        fun θ θ' => (congrArg (pointValue hX) (map_add _ θ θ')).trans (eval_add _ _ 0 _ _)
      exact topForm_ext_of_dimensionLocus_zero hX (addMonoidHom_topForm_eq_zero hk hX φ'
        ((constantValue hk).injective ((hφ : constantValue hk _ = 0).trans (map_zero _).symm)) η)
  exact nonempty_iso_unit_of_injective hk _ y hy v ((injective_iff_map_eq_zero v).2 hv)

end Rational

end RationalPoint

end ClassicalLanglands

end
