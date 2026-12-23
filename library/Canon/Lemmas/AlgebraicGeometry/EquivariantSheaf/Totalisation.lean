import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The module of sections of a graded module at an open

At an open `U` of a diagram of graded rings, the direct sum over all weights of the values of a
module is a module over the ring of functions on `U`, a function of weight `i` raising weights by
`i`.  This is functorial in the module and exact, and restrictions to smaller opens are semilinear.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.Tot M U`: the sum of the values.
* `AlgebraicGeometry.GradedRingDiagram.totFunctor`: functoriality in the module; it is exact
  (`exact_map_totFunctor`).
* `AlgebraicGeometry.GradedRingDiagram.totRes`: restriction to a smaller open, natural in the
  module (`totRes_totMap`).
-/

open CategoryTheory LaurentPolynomial LaurentCoaction DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Composites act by the products of the functions. -/
theorem map_map_eq (M : X.Modules) {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (h : B.pos ≤ D.pos) (hk : k.1 = X.res h f.1 * g.1) (x : M.obj.obj A) :
    M.obj.map g (M.obj.map f x) = M.obj.map k x := by
  rw [map_comp_elem, show f ≫ g = k from Subtype.ext ((Site.comp_coe_eq f g h).trans hk.symm)]

/-- The component of a function on `V` that is a morphism `(U, d) ⟶ (V, e)`. -/
def homComponent {U V : P} (h : U ≤ V) (d e : ℤ) :
    X.ring V →ₗ[ℂ] ((⟨U, d⟩ : X.Site) ⟶ ⟨V, e⟩) where
  toFun f := Site.homMk h (coeff_mem_piece (X.isCoaction V) f (e - d))
  map_add' f g := Subtype.ext <| by
    show (X.coaction V (f + g)).coeff (e - d) = _
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rfl
  map_smul' r f := Subtype.ext <| by
    show (X.coaction V (r • f)).coeff (e - d) = _
    rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    rfl

/-- The component of a homogeneous function is that function. -/
theorem homComponent_coe {U V : P} (h : U ≤ V) {d e : ℤ} {f : X.ring V}
    (hf : f ∈ X.piece V (e - d)) : (homComponent (X := X) h d e f).1 = f := by
  show (X.coaction V f).coeff (e - d) = f
  rw [(mem_piece _).1 hf, coeff_C_mul_T, if_pos rfl]

variable (M : X.Modules) (U : P)

/-- The sum of the values at `U` over all weights. -/
abbrev Tot : Type := ⨁ d : ℤ, M.obj.obj (⟨U, d⟩ : X.Site)

/-- An element of weight `d` as an element of the sum. -/
abbrev totOf (d : ℤ) : M.obj.obj (⟨U, d⟩ : X.Site) →ₗ[ℂ] Tot M U :=
  DirectSum.lof ℂ ℤ (fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) d

variable {M U} in
/-- Elements of the same weight are equal if they are after a change of the weight. -/
theorem totOf_map_eq {d e e' : ℤ} (he : e = e') (x : M.obj.obj (⟨U, d⟩ : X.Site))
    (a : (⟨U, d⟩ : X.Site) ⟶ ⟨U, e⟩) (b : (⟨U, d⟩ : X.Site) ⟶ ⟨U, e'⟩) (hab : a.1 = b.1) :
    totOf M U e (M.obj.map a x) = totOf M U e' (M.obj.map b x) := by
  subst he
  rw [Subtype.ext hab]

/-- The action on the elements of weight `d` of the components of weight `i`. -/
def actComponent (d i : ℤ) :
    X.ring U →ₗ[ℂ] (M.obj.obj (⟨U, d⟩ : X.Site) →ₗ[ℂ] Tot M U) where
  toFun f := totOf M U (d + i) ∘ₗ (M.obj.map (homComponent le_rfl d (d + i) f)).hom
  map_add' f g := by
    rw [map_add, Functor.map_add, ModuleCat.hom_add, LinearMap.comp_add]
  map_smul' r f := by
    rw [map_smul, RingHom.id_apply,
      show M.obj.map (r • homComponent le_rfl d (d + i) f) =
          r • M.obj.map (homComponent le_rfl d (d + i) f) by
        simpa using M.property r (homComponent le_rfl d (d + i) f) 0,
      ModuleCat.hom_smul, LinearMap.comp_smul]

/-- The action on the elements of weight `d`. -/
def actOn (d : ℤ) : X.ring U →ₗ[ℂ] (M.obj.obj (⟨U, d⟩ : X.Site) →ₗ[ℂ] Tot M U) where
  toFun f := (X.coaction U f).coeff.sum fun i a => actComponent M U d i a
  map_add' f g := by
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp
  map_smul' r f := by
    rw [map_smul, AddMonoidAlgebra.coeff_smul, RingHom.id_apply,
      Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp

/-- The action. -/
def act : X.ring U →ₗ[ℂ] Module.End ℂ (Tot M U) where
  toFun f := DirectSum.toModule ℂ ℤ (Tot M U) fun d => actOn M U d f
  map_add' f g := by
    refine DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => ?_
    simp [DirectSum.toModule_lof]
  map_smul' r f := by
    refine DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => ?_
    simp [DirectSum.toModule_lof]

variable {M U}

/-- A function of weight `i` maps weight `d` to weight `e = d + i`. -/
theorem act_totOf {i d e : ℤ} (he : d + i = e) {f : X.ring U} (hf : f ∈ X.piece U i)
    (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    act M U f (totOf M U d x) =
      totOf M U e (M.obj.map
        (Site.homMk le_rfl (show f ∈ X.piece U (e - d) by rwa [← he, add_sub_cancel_left])) x) := by
  show DirectSum.toModule ℂ ℤ (Tot M U) (fun d => actOn M U d f) (totOf M U d x) = _
  rw [DirectSum.toModule_lof]
  show ((X.coaction U f).coeff.sum fun j a => actComponent M U d j a) x = _
  rw [(mem_piece _).1 hf, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  exact totOf_map_eq he x _ _ (homComponent_coe le_rfl (by rwa [add_sub_cancel_left]))

theorem act_one : act M U 1 = 1 := by
  refine DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => ?_
  show act M U 1 (totOf M U d x) = totOf M U d x
  rw [act_totOf (add_zero d) (one_mem_piece U),
    show Site.homMk le_rfl (show (1 : X.ring U) ∈ X.piece U (d - d) by
      rw [sub_self]; exact one_mem_piece U) = 𝟙 (⟨U, d⟩ : X.Site) from Subtype.ext rfl,
    M.obj.map_id]
  rfl

theorem act_mul (f g : X.ring U) : act M U (f * g) = act M U f * act M U g := by
  induction f using piece_induction with
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hpiece i a ha =>
    induction g using piece_induction with
    | hadd b c hb hc => simp only [mul_add, map_add, hb, hc]
    | hpiece j b hb =>
      refine DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => ?_
      show act M U (a * b) (totOf M U d x) = act M U a (act M U b (totOf M U d x))
      rw [act_totOf rfl (mul_mem_piece ha hb), act_totOf rfl hb, act_totOf rfl ha, map_comp_elem]
      refine totOf_map_eq (by ring) x _ _ ?_
      show a * b = Site.compVal (⟨U, d⟩ : X.Site) (B := ⟨U, d + j⟩) (D := ⟨U, d + j + i⟩) b a
      refine Eq.symm ((Site.compVal_eq (A := (⟨U, d⟩ : X.Site)) (B := ⟨U, d + j⟩)
        (D := ⟨U, d + j + i⟩) (f := b) (fun h => absurd le_rfl h) a le_rfl).trans ?_)
      rw [X.res_self, mul_comm]

/-- The functions on `U` act. -/
def actHom : X.ring U →+* Module.End ℂ (Tot M U) where
  toFun := act M U
  map_one' := act_one
  map_mul' := act_mul
  map_zero' := map_zero _
  map_add' := map_add _

instance instModuleTot : Module (X.ring U) (Tot M U) :=
  Module.compHom (Tot M U) (actHom (M := M) (U := U))

instance : IsScalarTower ℂ (X.ring U) (Tot M U) :=
  ⟨fun r f x => by
    show act M U (r • f) x = r • act M U f x
    rw [map_smul]
    rfl⟩

/-- The action of a homogeneous function. -/
theorem smul_totOf {i d e : ℤ} (he : d + i = e) {f : X.ring U} (hf : f ∈ X.piece U i)
    (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    f • totOf M U d x =
      totOf M U e (M.obj.map
        (Site.homMk le_rfl (show f ∈ X.piece U (e - d) by rwa [← he, add_sub_cancel_left])) x) :=
  act_totOf he hf x

/-- The components of a multiple of an element of weight `d`. -/
theorem smul_totOf_apply (f : X.ring U) (d e : ℤ) (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    (f • totOf M U d x) e = M.obj.map (homComponent le_rfl d e f) x := by
  induction f using piece_induction with
  | hadd a b ha hb =>
    rw [add_smul, DirectSum.add_apply, ha, hb, map_add, Functor.map_add]
    rfl
  | hpiece i f hf =>
    rw [smul_totOf rfl hf]
    by_cases he : d + i = e
    · subst he
      rw [DirectSum.lof_apply]
      exact congrArg (fun a => M.obj.map a x) (Subtype.ext (homComponent_coe le_rfl
        (show f ∈ X.piece U (d + i - d) by rwa [add_sub_cancel_left])).symm)
    · rw [show homComponent (X := X) le_rfl d e f = 0 from Subtype.ext <| by
          show (X.coaction U f).coeff (e - d) = 0
          rw [(mem_piece _).1 hf, coeff_C_mul_T, if_neg (by omega)],
        Functor.map_zero]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)

/-! ### Restriction -/

variable {V W : P}

variable (M) in
/-- Restriction to a smaller open. -/
def totRes (h : U ≤ V) : Tot M U →ₛₗ[(X.res h).toRingHom] Tot M V where
  toFun := DirectSum.toModule ℂ ℤ (Tot M V) fun d =>
    totOf M V d ∘ₗ (M.obj.map (homComponent h d d 1)).hom
  map_add' := map_add _
  map_smul' f y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | of d x =>
      induction f using piece_induction with
      | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
      | hpiece i a ha =>
        show DirectSum.toModule ℂ ℤ (Tot M V) _ (a • totOf M U d x) =
          X.res h a • DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U d x)
        rw [smul_totOf rfl ha, DirectSum.toModule_lof, DirectSum.toModule_lof]
        show totOf M V (d + i) (M.obj.map _ (M.obj.map _ x)) =
          X.res h a • totOf M V d (M.obj.map _ x)
        rw [smul_totOf rfl (res_mem_piece h ha)]
        let k : (⟨U, d⟩ : X.Site) ⟶ ⟨V, d + i⟩ :=
          Site.homMk h (show X.res h a ∈ X.piece V (d + i - d) by
            rw [add_sub_cancel_left]; exact res_mem_piece h ha)
        refine congrArg (totOf M V (d + i)) ?_
        refine (map_map_eq M (A := (⟨U, d⟩ : X.Site)) (B := ⟨U, d + i⟩) (D := ⟨V, d + i⟩)
          _ _ k h ?_ x).trans (map_map_eq M (A := (⟨U, d⟩ : X.Site)) (B := ⟨V, d⟩)
          (D := ⟨V, d + i⟩) _ _ k le_rfl ?_ x).symm
        · show X.res h a = X.res h a * (homComponent h (d + i) (d + i) 1).1
          rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), mul_one]
        · show X.res h a = X.res le_rfl (homComponent h d d 1).1 * X.res h a
          rw [X.res_self, homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), one_mul]

/-- A function on a smaller open times a restricted element of weight `w`, componentwise. -/
theorem smul_totRes_totOf_apply (h : U ≤ V) (f : X.ring V) (w e : ℤ)
    (x : M.obj.obj (⟨U, w⟩ : X.Site)) :
    (f • totRes M h (totOf M U w x)) e = M.obj.map (homComponent h w e f) x := by
  show (f • DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U w x)) e = _
  rw [DirectSum.toModule_lof]
  show (f • totOf M V w (M.obj.map (homComponent h w w 1) x)) e = _
  rw [smul_totOf_apply]
  refine map_map_eq M (A := (⟨U, w⟩ : X.Site)) (B := ⟨V, w⟩) (D := ⟨V, e⟩) _ _ _ le_rfl ?_ x
  show (X.coaction V f).coeff (e - w) =
    X.res le_rfl (homComponent h w w 1).1 * (X.coaction V f).coeff (e - w)
  rw [X.res_self, homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), one_mul]

/-- The restricted generator times a morphism is the value of the morphism. -/
theorem smul_totRes_totOf (h : U ≤ V) {w e : ℤ} (a : (⟨U, w⟩ : X.Site) ⟶ ⟨V, e⟩)
    (x : M.obj.obj (⟨U, w⟩ : X.Site)) :
    a.1 • totRes M h (totOf M U w x) = totOf M V e (M.obj.map a x) := by
  refine DFinsupp.ext fun e' => ?_
  show (a.1 • totRes M h (totOf M U w x)) e' = (totOf M V e (M.obj.map a x)) e'
  rw [smul_totRes_totOf_apply]
  by_cases he : e = e'
  · subst he
    rw [DirectSum.lof_apply]
    exact congrArg (fun b => M.obj.map b x) (Subtype.ext (homComponent_coe h a.2.1))
  · rw [show homComponent (X := X) h w e' a.1 = 0 from Subtype.ext <| by
        show (X.coaction V a.1).coeff (e' - w) = 0
        rw [(mem_piece _).1 a.2.1, coeff_C_mul_T, if_neg (by show ¬e' - w = e - w; omega)],
      Functor.map_zero]
    exact (DirectSum.of_eq_of_ne (β := fun d : ℤ => M.obj.obj (⟨V, d⟩ : X.Site)) e e' _
      (Ne.symm he)).symm

/-- Restriction to the same open is the identity. -/
theorem totRes_self (y : Tot M U) : totRes M (le_refl U) y = y := by
  induction y using DirectSum.induction_on with
  | zero => exact map_zero _
  | add y z hy hz => rw [map_add, hy, hz]
  | of d x =>
    refine DFinsupp.ext fun e => ?_
    show (totRes M le_rfl (totOf M U d x)) e = (totOf M U d x) e
    rw [← one_smul (X.ring U) (totRes M le_rfl (totOf M U d x)), smul_totRes_totOf_apply,
      ← smul_totOf_apply, one_smul]

/-- Restrictions compose. -/
theorem totRes_trans (h : U ≤ V) (h' : V ≤ W) (y : Tot M U) :
    totRes M h' (totRes M h y) = totRes M (h.trans h') y := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | of d x =>
    have hone (U' : P) : (1 : X.ring U') ∈ X.piece U' (d - d) := by
      rw [sub_self]; exact one_mem_piece U'
    show DirectSum.toModule ℂ ℤ (Tot M W) _ (DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U d x)) =
      DirectSum.toModule ℂ ℤ (Tot M W) _ (totOf M U d x)
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    refine (DirectSum.toModule_lof ℂ d _).trans ?_
    refine congrArg (totOf M W d) (map_map_eq M (A := (⟨U, d⟩ : X.Site)) (B := ⟨V, d⟩)
      (D := ⟨W, d⟩) _ _ (homComponent (h.trans h') d d 1) h' ?_ x)
    rw [homComponent_coe _ (hone W)]
    show (1 : X.ring W) = X.res h' (homComponent h d d 1).1 * (homComponent h' d d 1).1
    rw [homComponent_coe _ (hone V), map_one, homComponent_coe _ (hone W), one_mul]

/-! ### Functoriality in the module -/

variable {N L : X.Modules}

variable (U) in
/-- The map of the sums induced by a map of modules, as a linear map of vector spaces. -/
def totMapLin (φ : M ⟶ N) : Tot M U →ₗ[ℂ] Tot N U :=
  DirectSum.lmap fun d => (φ.hom.app (⟨U, d⟩ : X.Site)).hom

@[simp]
theorem totMapLin_apply (φ : M ⟶ N) (y : Tot M U) (d : ℤ) :
    totMapLin U φ y d = φ.hom.app (⟨U, d⟩ : X.Site) (y d) :=
  DirectSum.lmap_apply _ y d

@[simp]
theorem totMapLin_totOf (φ : M ⟶ N) (d : ℤ) (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    totMapLin U φ (totOf M U d x) = totOf N U d (φ.hom.app (⟨U, d⟩ : X.Site) x) := by
  refine DFinsupp.ext fun e => (totMapLin_apply φ _ e).trans ?_
  by_cases he : d = e
  · subst he
    simp [DirectSum.lof_apply]
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]

variable (U) in
/-- The map of the sums induced by a map of modules. -/
def totMap (φ : M ⟶ N) : Tot M U →ₗ[X.ring U] Tot N U where
  toFun := totMapLin U φ
  map_add' := map_add _
  map_smul' f y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | of d x =>
      refine DirectSum.ext_component ℂ fun e => ?_
      show totMapLin U φ (f • totOf M U d x) e = (f • totMapLin U φ (totOf M U d x)) e
      rw [totMapLin_apply, smul_totOf_apply, totMapLin_totOf, smul_totOf_apply]
      exact app_map φ _ x

/-- The sum of the values at `U`, as a functor to modules over the functions on `U`. -/
def totFunctor (U : P) : X.Modules ⥤ ModuleCat.{0} (X.ring U) where
  obj M := ModuleCat.of (X.ring U) (Tot M U)
  map φ := ModuleCat.ofHom (totMap U φ)
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => totMapLin_apply (𝟙 M) y d
  map_comp {M N L} φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => by
      show totMapLin U (φ ≫ ψ) y d = totMapLin U ψ (totMapLin U φ y) d
      rw [totMapLin_apply, totMapLin_apply, totMapLin_apply]
      rfl

instance (U : P) : (totFunctor (X := X) U).Additive where
  map_add {M N φ ψ} := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => by
      show totMapLin U (φ + ψ) y d = (totMapLin U φ y + totMapLin U ψ y) d
      rw [DirectSum.add_apply, totMapLin_apply, totMapLin_apply, totMapLin_apply]
      rfl

/-- Taking the sum of the values is exact. -/
theorem exact_map_totFunctor (U : P) (S : ShortComplex X.Modules) (hS : S.Exact) :
    (S.map (totFunctor U)).Exact := by
  classical
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  change Tot S.X₂ U at y
  have h (d : ℤ) : ∃ x, S.f.hom.app (⟨U, d⟩ : X.Site) x = y d := by
    refine exists_of_exact hS _ _ ?_
    have := congrArg (fun z : Tot S.X₃ U => z d) hy
    exact (totMapLin_apply S.g (y : Tot S.X₂ U) d).symm.trans this

  choose x hx using h
  refine ⟨∑ d ∈ DFinsupp.support (y : Tot S.X₂ U), totOf S.X₁ U d (x d), ?_⟩
  refine Eq.trans (map_sum (totMapLin U S.f) _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (DirectSum.sum_support_of (y : Tot S.X₂ U))
  rw [totMapLin_totOf]
  exact congrArg (DirectSum.of _ d) (hx d)

/-- Restriction is natural in the module. -/
theorem totRes_totMap (h : U ≤ V) (φ : M ⟶ N) (y : Tot M U) :
    totMap V φ (totRes M h y) = totRes N h (totMap U φ y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | of d x =>
    show totMapLin V φ (DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U d x)) =
      DirectSum.toModule ℂ ℤ (Tot N V) _ (totMapLin U φ (totOf M U d x))
    rw [DirectSum.toModule_lof, totMapLin_totOf, DirectSum.toModule_lof]
    refine (totMapLin_totOf φ d _).trans ?_
    exact congrArg (totOf N V d) (app_map φ _ x)

end AlgebraicGeometry.GradedRingDiagram
