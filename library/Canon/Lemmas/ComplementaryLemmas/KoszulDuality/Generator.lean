import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.FreeRankOne
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction

/-!
# Koszul duality for a differential graded algebra as a module over itself

Let `A` be a differential graded algebra and `P` the free module of rank one in the differential
graded category of modules over `A`.  A map out of `P` is determined by its value at `1`, so the
functor `Hom(P, -)` of Koszul duality loses nothing: it is an equivalence from the modules over `A`
to the modules over the opposite of the endomorphisms of `P`.

## Main results

All names are in `ComplementaryLemmas.KoszulDuality`.

* `value`: the maps from `P` to a module are the elements of the module.
* `isEquivalence_koszulDuality_free`: Koszul duality for `P` is an equivalence of categories.
-/

universe u v

open CategoryTheory MulOpposite

namespace ComplementaryLemmas.KoszulDuality

open DerivedGeometry DerivedGeometry.DGModule ChainDGCategory

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

attribute [local instance] scalarModule

section Scale

variable (M : DGModule A) (s t : ℤ → ℤ)

/-- The operator that multiplies the part of degree `n` by `s n`. -/
noncomputable def scale : M.carrier →+ M.carrier :=
  let _ := M.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => s n • (M.deg n).subtype).comp
    (DirectSum.decomposeAddEquiv M.deg).toAddMonoidHom

variable {M}

/-- The operator on a homogeneous element. -/
theorem scale_of_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) : scale M s x = s n • x := by
  let _ := M.isInternal.chooseDecomposition
  change DirectSum.toAddMonoid _ (DirectSum.decompose M.deg x) = _
  rw [DirectSum.decompose_of_mem M.deg hx, DirectSum.toAddMonoid_of]
  rfl

/-- The operator keeps degrees. -/
theorem scale_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) : scale M s x ∈ M.deg n := by
  rw [scale_of_mem s hx]
  exact zsmul_mem hx _

/-- Scaling by signs twice is the identity. -/
theorem scale_scale (hs : ∀ n, s n * s n = 1) (x : M.carrier) : scale M s (scale M s x) = x := by
  induction x using M.induction_on with
  | h₀ => rw [map_zero, map_zero]
  | hmem n x hx => rw [scale_of_mem s hx, map_zsmul, scale_of_mem s hx, smul_smul, hs, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]

end Scale

section Value

variable (A) in
/-- The free module of rank one, as an object of the differential graded category. -/
abbrev free : DGModuleCat A := ⟨DGModule.self A⟩

variable (A) in
/-- The generator of the free module of rank one. -/
abbrev unit : (DGModule.self A).carrier := (1 : A.carrier)

/-- The generator has degree zero. -/
theorem unit_mem : unit A ∈ (DGModule.self A).deg 0 := SetLike.one_mem_graded A.deg

/-- Every homogeneous element is a multiple of the generator. -/
theorem exists_smul_unit {e : ℤ} {x : (DGModule.self A).carrier}
    (hx : x ∈ (DGModule.self A).deg e) : ∃ a ∈ A.deg e, a • unit A = x :=
  ⟨x, hx, mul_one (M := A.carrier) x⟩

/-- **A map out of the free module of rank one is determined by its value at `1`.** -/
theorem apply_smul_unit {M : DGModule A} {f : (DGModule.self A).carrier →+ M.carrier}
    (hf : f ∈ homTotal (DGModule.self A) M) {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) :
    f (a • unit A) = a • scale M (fun n => (n * e).negOnePow) (f (unit A)) := by
  refine Submodule.iSup_induction _
    (motive := fun f => f (a • unit A) = a • scale M (fun n => (n * e).negOnePow) (f (unit A))) hf
    (fun n f hf => ?_) ?_ fun f g hf hg => ?_
  · have h1 : f (unit A) ∈ M.deg n := by
      have := hf.1 unit_mem
      rwa [zero_add] at this
    rw [scale_of_mem _ h1, smul_comm, ← hf.2 ha]
  · rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero, smul_zero]
  · rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hg, map_add, smul_add]

/-- Maps out of the free module that agree at `1` are equal. -/
theorem hom_ext_unit {M : DGModuleCat A} {f g : free A ⟶ M} (h : f.1 (unit A) = g.1 (unit A)) :
    f = g := by
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  refine (DGModule.self A).induction_on (C := fun x => f.1 x = g.1 x) x ?_ (fun e x hx => ?_)
    fun x y hx hy => ?_
  · rw [map_zero, map_zero]
  · obtain ⟨a, ha, rfl⟩ := exists_smul_unit hx
    rw [apply_smul_unit f.2 ha, apply_smul_unit g.2 ha, h]
  · rw [map_add, map_add, hx, hy]

/-- A map of degree `n` with a given value of degree `n` at `1`. -/
theorem exists_value_of_mem {M : DGModuleCat A} {n : ℤ} {x : M.module.carrier}
    (hx : x ∈ M.module.deg n) : ∃ f : free A ⟶ M, f ∈ homDeg (free A) M n ∧ f.1 (unit A) = x :=
  ⟨⟨rightMul M.module n x, homPart_le_homTotal _ _ n (rightMul_mem M.module hx)⟩,
    rightMul_mem M.module hx, rightMul_one M.module n x⟩

/-- **The maps from the free module of rank one to a module are its elements.** -/
noncomputable def value (M : DGModuleCat A) : (free A ⟶ M) ≃+ M.module.carrier :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f : free A ⟶ M => f.1 (unit A)) fun _ _ => rfl)
    ⟨fun _ _ h => hom_ext_unit h, fun x => by
      refine M.module.induction_on (C := fun x => ∃ f : free A ⟶ M, f.1 (unit A) = x) x
        ⟨0, rfl⟩ (fun _ _ hx => (exists_value_of_mem hx).imp fun _ hf => hf.2) ?_
      rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f + g, rfl⟩⟩

/-- The value of a map is its value at `1`. -/
theorem value_apply {M : DGModuleCat A} (f : free A ⟶ M) : value M f = f.1 (unit A) := rfl

/-- The map with a given value of degree `n` has degree `n`. -/
theorem value_symm_mem {M : DGModuleCat A} {n : ℤ} {x : M.module.carrier}
    (hx : x ∈ M.module.deg n) : (value M).symm x ∈ homDeg (free A) M n := by
  obtain ⟨f, hf, rfl⟩ := exists_value_of_mem hx
  rwa [← value_apply, AddEquiv.symm_apply_apply]

/-- The value of a map of degree `n` has degree `n`. -/
theorem value_mem {M : DGModuleCat A} {n : ℤ} {f : free A ⟶ M} (hf : f ∈ homDeg (free A) M n) :
    value M f ∈ M.module.deg n := by
  have := hf.1 unit_mem
  rwa [zero_add] at this

end Value

section Functor

/-- The value of a map at a homogeneous multiple of the generator. -/
theorem value_comp {M : DGModuleCat A} {n e : ℤ} {r : free A ⟶ free A} {a : A.carrier}
    (ha : a ∈ A.deg e) (hr : value (free A) r = a • unit A) {f : free A ⟶ M}
    (hf : f ∈ homDeg (free A) M n) :
    value M (r ≫ f) = ((n * e).negOnePow : ℤ) • (a • value M f) := by
  change f.1 (value (free A) r) = _
  rw [hr]
  exact hf.2 ha (unit A)

/-- The value and the differential. -/
theorem value_signedD {M : DGModuleCat A} {n : ℤ} {f : free A ⟶ M} (hf : f ∈ homDeg (free A) M n) :
    value M (signedD (k := k) (free A) M f) = (n.negOnePow : ℤ) • M.module.d (value M f) := by
  have h1 : A.d (1 : A.carrier) = 0 := by
    simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  rw [signedD_of_mem hf, map_zsmul]
  congr 1
  change (DGModuleCat.differential (free A) M f).1 (unit A) = _
  rw [DGModuleCat.differential_of_mem hf]
  change M.module.d (f.1 (unit A)) - (n.negOnePow : ℤ) • f.1 (A.d (1 : A.carrier)) = _
  rw [h1]
  change _ - (n.negOnePow : ℤ) • f.1 0 = _
  rw [map_zero, smul_zero, sub_zero]
  rfl

instance : (koszulDuality (k := k) (free A)).Faithful where
  map_injective {M N f g} h := by
    refine WideSubcategory.hom_ext _ (Subtype.ext (AddMonoidHom.ext fun x => ?_))
    have e := congrArg (fun t => value N.obj (t.toLinearMap ((value M.obj).symm x))) h
    change f.hom.1 (value M.obj ((value M.obj).symm x)) =
      g.hom.1 (value M.obj ((value M.obj).symm x)) at e
    rwa [AddEquiv.apply_symm_apply] at e

variable {M N : DGModuleCat A} (H : homModule (k := k) (free A) M ⟶ homModule (free A) N)

/-- A map between the modules of maps, as a map of additive groups. -/
noncomputable def onMaps : (free A ⟶ M) →+ (free A ⟶ N) := H.toLinearMap.toAddMonoidHom

/-- It keeps degrees. -/
theorem onMaps_mem {n : ℤ} {f : free A ⟶ M} (hf : f ∈ homDeg (free A) M n) :
    onMaps H f ∈ homDeg (free A) N n :=
  H.map_mem hf

/-- It commutes with precomposition. -/
theorem onMaps_comp (r : free A ⟶ free A) (f : free A ⟶ M) :
    onMaps H (r ≫ f) = r ≫ onMaps H f :=
  H.toLinearMap.map_smul (op r) f

/-- It commutes with the differentials. -/
theorem onMaps_signedD (f : free A ⟶ M) :
    onMaps H (signedD (free A) M f) = signedD (free A) N (onMaps H f) :=
  H.map_d f

/-- The map of modules that belongs to a map between the modules of maps. -/
noncomputable def onValues : M.module.carrier →+ N.module.carrier :=
  (value N).toAddMonoidHom.comp ((onMaps H).comp (value M).symm.toAddMonoidHom)

/-- It sends values to values. -/
theorem onValues_value (f : free A ⟶ M) : onValues H (value M f) = value N (onMaps H f) := by
  change value N (onMaps H ((value M).symm (value M f))) = _
  rw [AddEquiv.symm_apply_apply]

/-- A homogeneous element is the value of a homogeneous map. -/
theorem exists_value_eq {n : ℤ} {x : M.module.carrier} (hx : x ∈ M.module.deg n) :
    ∃ f ∈ homDeg (free A) M n, value M f = x :=
  ⟨_, value_symm_mem hx, AddEquiv.apply_symm_apply _ _⟩

/-- The square of a sign is one. -/
theorem sign_mul_sign (n : ℤ) : (n.negOnePow : ℤ) * n.negOnePow = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- It is a map of degree zero. -/
theorem onValues_mem : onValues H ∈ gradedHom M.module N.module 0 := by
  refine ⟨fun {n x} hx => ?_, fun {e a} ha x => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_value_eq hx
    rw [onValues_value, add_zero]
    exact value_mem (onMaps_mem H hf)
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    obtain ⟨r, hr⟩ := (value (free A)).surjective (a • unit A)
    refine M.module.induction_on (C := fun x => onValues H (a • x) = a • onValues H x) x ?_
      (fun n x hx => ?_) fun x y hx hy => ?_
    · rw [smul_zero, map_zero, smul_zero]
    · obtain ⟨f, hf, rfl⟩ := exists_value_eq hx
      have h1 : a • value M f = ((n * e).negOnePow : ℤ) • value M (r ≫ f) := by
        rw [value_comp ha hr hf, smul_smul, sign_mul_sign, one_smul]
      rw [h1, map_zsmul, onValues_value, onValues_value, onMaps_comp,
        value_comp ha hr (onMaps_mem H hf), smul_smul, sign_mul_sign, one_smul]
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- It commutes with the differentials. -/
theorem onValues_d (x : M.module.carrier) :
    onValues H (M.module.d x) = N.module.d (onValues H x) := by
  refine M.module.induction_on
    (C := fun x => onValues H (M.module.d x) = N.module.d (onValues H x)) x ?_
    (fun n x hx => ?_) fun x y hx hy => ?_
  · rw [map_zero, map_zero, map_zero]
  · obtain ⟨f, hf, rfl⟩ := exists_value_eq hx
    have h1 : M.module.d (value M f) =
        (n.negOnePow : ℤ) • value M (signedD (k := k) (free A) M f) := by
      rw [value_signedD hf, smul_smul, sign_mul_sign, one_smul]
    rw [h1, map_zsmul, onValues_value, onValues_value, onMaps_signedD,
      value_signedD (onMaps_mem H hf), smul_smul, sign_mul_sign, one_smul]
  · rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The map of modules is closed of degree zero, and composing with it is the given map. -/
theorem exists_closed : ∃ f : M ⟶ N, closedDegZero (DGModuleCat A) f ∧ ∀ φ, φ ≫ f = onMaps H φ := by
  let f : M ⟶ N := ⟨onValues H, homPart_le_homTotal _ _ 0 (onValues_mem H)⟩
  refine ⟨f, ⟨onValues_mem H, ?_⟩, fun φ => hom_ext_unit (onValues_value H φ)⟩
  change DGModuleCat.differential M N f = 0
  rw [DGModuleCat.differential_of_mem (f := f) (onValues_mem H)]
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  change N.module.d (onValues H x) - ((0 : ℤ).negOnePow : ℤ) • onValues H (M.module.d x) = 0
  rw [onValues_d, Int.negOnePow_zero, Units.val_one, one_smul, sub_self]

instance : (koszulDuality (k := k) (free A)).Full where
  map_surjective H :=
    let ⟨f, hf, h⟩ := exists_closed H
    ⟨⟨f, hf⟩, DGModule.hom_ext h⟩

end Functor

section Surjective

/-- The sign `(-1)^(n (n + 1) / 2)`. -/
def triSign (n : ℤ) : ℤ := (n * (n + 1) / 2).negOnePow

/-- The sign of a sum. -/
theorem triSign_add (m n : ℤ) :
    triSign (m + n) = triSign m * triSign n * ((m * n).negOnePow : ℤ) := by
  have h (l : ℤ) : 2 * (l * (l + 1) / 2) = l * (l + 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_mul_succ_self l))
  have e : (m + n) * (m + n + 1) / 2 = m * (m + 1) / 2 + n * (n + 1) / 2 + m * n := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination h (m + n) - h m - h n
  rw [triSign, e, Int.negOnePow_add, Int.negOnePow_add, Units.val_mul, Units.val_mul]
  rfl

/-- The square of the sign. -/
theorem triSign_mul_self (n : ℤ) : triSign n * triSign n = 1 := sign_mul_sign _

/-- The sign in degree zero. -/
theorem triSign_zero : triSign 0 = 1 := rfl

/-- The sign one degree lower. -/
theorem triSign_sub_one (n : ℤ) : triSign (n - 1) = triSign n * (n.negOnePow : ℤ) := by
  have h1 : triSign (-1) = 1 := rfl
  rw [sub_eq_add_neg, triSign_add, h1, mul_one, mul_neg, mul_one, Int.negOnePow_neg]

variable (A) in
/-- The endomorphism of the free module that belongs to an element: right multiplication by it, with
a sign. -/
noncomputable def endo : A.carrier →+ (free A ⟶ free A) :=
  (value (free A)).symm.toAddMonoidHom.comp (scale (DGModule.self A) triSign)

/-- Its value at `1` for a homogeneous element. -/
theorem value_endo {n : ℤ} {a : A.carrier} (ha : a ∈ A.deg n) :
    value (free A) (endo A a) = (triSign n • a) • unit A := by
  change value (free A) ((value (free A)).symm (scale (DGModule.self A) triSign a)) = _
  rw [AddEquiv.apply_symm_apply]
  refine (scale_of_mem (M := DGModule.self A) triSign ha).trans ?_
  exact (mul_one (M := A.carrier) (triSign n • a)).symm

/-- It has the degree of the element. -/
theorem endo_mem {n : ℤ} {a : A.carrier} (ha : a ∈ A.deg n) :
    endo A a ∈ homDeg (free A) (free A) n :=
  value_symm_mem (M := free A) (scale_mem (M := DGModule.self A) triSign ha)

/-- It sends `1` to the identity. -/
theorem endo_one : endo A 1 = 𝟙 (free A) := by
  refine (value (free A)).injective ?_
  rw [value_endo (SetLike.one_mem_graded A.deg), triSign_zero, one_smul, one_smul]
  rfl

/-- It sends products to composites. -/
theorem endo_mul (a b : A.carrier) : endo A (a * b) = endo A a ≫ endo A b := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => rw [zero_mul, map_zero, Limits.zero_comp]
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, Preadditive.add_comp]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn A.deg with
    | zero => rw [mul_zero, map_zero, Limits.comp_zero]
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, Preadditive.comp_add]
    | @homogeneous n b =>
      refine (value (free A)).injective ?_
      rw [value_endo (SetLike.mul_mem_graded a.2 b.2),
        value_comp (zsmul_mem a.2 (triSign m)) (value_endo a.2) (endo_mem b.2), value_endo b.2,
        triSign_add, smul_smul, ← smul_assoc, smul_mul_smul_comm, mul_comm n m]
      congr 1
      rw [smul_smul, mul_comm]

/-- The differential of a multiple of the generator. -/
theorem d_smul_unit (a : A.carrier) : (DGModule.self A).d (a • unit A) = A.d a • unit A := by
  change A.d (a * 1) = A.d a * 1
  rw [mul_one, mul_one]

/-- It commutes with the differentials. -/
theorem endo_d (a : A.carrier) : endo A (A.d a) = signedD (free A) (free A) (endo A a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', map_add, map_add]
  | @homogeneous n a =>
    refine (value (free A)).injective ?_
    rw [value_endo (A.d_mem a.2), value_signedD (endo_mem a.2), value_endo a.2, triSign_sub_one,
      d_smul_unit, map_zsmul, ← smul_assoc, smul_smul, mul_comm]

variable (A) in
/-- **A differential graded algebra maps to the opposite of the endomorphisms of its free module of
rank one.** -/
noncomputable def toEndOp : A ⟶ endOp (k := k) (free A) where
  toAlgHom :=
    { toFun := fun a => op (endo A a)
      map_one' := congrArg op endo_one
      map_mul' := fun a b => congrArg op (endo_mul a b)
      map_zero' := congrArg op (map_zero (endo A))
      map_add' := fun a b => congrArg op (map_add (endo A) a b)
      commutes' := fun c => congrArg op <| (value (free A)).injective <| by
        rw [value_endo (SetLike.algebraMap_mem_graded A.deg c), triSign_zero, one_smul]
        rfl }
  map_mem ha := ⟨_, endo_mem ha, rfl⟩
  map_d a := congrArg op (endo_d a)

/-- Maps of dg modules commute with taking homogeneous parts. -/
theorem map_component {B : DGAlgCat.{u} k} {M N : DGModule B} (f : M ⟶ N) (n : ℤ)
    (x : M.carrier) : f.toLinearMap (M.component n x) = N.component n (f.toLinearMap x) := by
  refine M.induction_on
    (C := fun x => f.toLinearMap (M.component n x) = N.component n (f.toLinearMap x)) x ?_
    (fun m x hx => ?_) fun x y hx hy => ?_
  · rw [map_zero, map_zero, map_zero]
  · rcases eq_or_ne m n with rfl | h
    · rw [component_of_mem hx, component_of_mem (f.map_mem hx)]
    · rw [component_of_mem_ne hx h, component_of_mem_ne (f.map_mem hx) h, map_zero]
  · rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **A bijective map of dg modules is an isomorphism.** -/
noncomputable def isoOfBijective {B : DGAlgCat.{u} k} {M N : DGModule B} (f : M ⟶ N)
    (hf : Function.Bijective f.toLinearMap) : M ≅ N :=
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have he (y : N.carrier) : f.toLinearMap (e.symm y) = y := e.apply_symm_apply y
  { hom := f
    inv :=
      { toLinearMap := e.symm
        map_mem := fun {n y} hy => by
          have h : M.component n (e.symm y) = e.symm y := hf.1 <| by
            rw [map_component, he, component_of_mem hy]
          exact h ▸ M.component_mem n (e.symm y)
        map_d := fun y => hf.1 <| (he _).trans <| by
          rw [f.map_d]
          exact congrArg N.d (he y).symm }
    hom_inv_id := DGModule.hom_ext e.symm_apply_apply
    inv_hom_id := DGModule.hom_ext he }

variable (X : DGModule (endOp (k := k) (free A)))

/-- A module over the opposite of the endomorphisms, as a module over the algebra. -/
noncomputable abbrev restricted : DGModuleCat A := ⟨DGModule.restrictScalars (toEndOp A) X⟩

/-- An endomorphism of the free module as an element of the opposite algebra. -/
abbrev toOp (r : free A ⟶ free A) : (endOp (k := k) (free A)).carrier := op r

/-- The value of a map into the restricted module, as an element of the given module. -/
noncomputable def valueIn : (free A ⟶ restricted X) →+ X.carrier :=
  (value (restricted X)).toAddMonoidHom

/-- The values have the degrees of the maps. -/
theorem valueIn_mem {n : ℤ} {f : free A ⟶ restricted X}
    (hf : f ∈ homDeg (free A) (restricted X) n) : valueIn X f ∈ X.deg n :=
  value_mem (M := restricted X) hf

/-- The value of a composite. -/
theorem valueIn_comp {n p : ℤ} {r : free A ⟶ free A} (hr : r ∈ homDeg (free A) (free A) p)
    {f : free A ⟶ restricted X} (hf : f ∈ homDeg (free A) (restricted X) n) :
    valueIn X (r ≫ f) =
      ((n * p).negOnePow : ℤ) • triSign p • (toOp r • valueIn X f : X.carrier) := by
  obtain ⟨a, ha, hra⟩ := exists_smul_unit (value_mem (M := free A) hr)
  have h : endo A a = triSign p • r := (value (free A)).injective <| by
    rw [value_endo ha, map_zsmul, ← hra, smul_assoc]
  refine (value_comp ha hra.symm hf).trans ?_
  change ((n * p).negOnePow : ℤ) • (toOp (endo A a) • valueIn X f : X.carrier) = _
  rw [h]
  exact congrArg _ (smul_assoc (triSign p) (toOp r) (valueIn X f))

/-- The value of a map into the restricted module, with a sign. -/
noncomputable def given : (free A ⟶ restricted X) →+ X.carrier :=
  (scale X triSign).comp (valueIn X)

/-- The signed value of a map of degree `n`. -/
theorem given_of_mem {n : ℤ} {f : free A ⟶ restricted X}
    (hf : f ∈ homDeg (free A) (restricted X) n) : given X f = triSign n • valueIn X f :=
  scale_of_mem triSign (valueIn_mem X hf)

/-- The signed value commutes with the action of the endomorphisms. -/
theorem given_comp (r : free A ⟶ free A) (f : free A ⟶ restricted X) :
    given X (r ≫ f) = toOp r • given X f := by
  induction r using DirectSum.Decomposition.inductionOn (homDeg (free A) (free A)) with
  | zero =>
    rw [Limits.zero_comp, map_zero]
    exact (zero_smul (endOp (k := k) (free A)).carrier _).symm
  | add r r' hr hr' =>
    rw [Preadditive.add_comp, map_add, hr, hr']
    exact (add_smul (toOp r) (toOp r') _).symm
  | @homogeneous p r =>
    induction f using DirectSum.Decomposition.inductionOn (homDeg (free A) (restricted X)) with
    | zero => rw [Limits.comp_zero, map_zero, smul_zero]
    | add f f' hf hf' => rw [Preadditive.comp_add, map_add, hf, hf', map_add, smul_add]
    | @homogeneous n f =>
      rw [given_of_mem X (comp_mem r.2 f.2), given_of_mem X f.2, valueIn_comp X r.2 f.2,
        triSign_add, smul_smul, smul_smul, smul_comm (toOp r.1), mul_comm n p]
      congr 1
      linear_combination (triSign n * ((p * n).negOnePow * (p * n).negOnePow : ℤ)) *
        triSign_mul_self p + triSign n * sign_mul_sign (p * n)

/-- The signed value commutes with the differentials. -/
theorem given_signedD (f : free A ⟶ restricted X) :
    given X (signedD (k := k) (free A) (restricted X) f) = X.d (given X f) := by
  induction f using DirectSum.Decomposition.inductionOn (homDeg (free A) (restricted X)) with
  | zero => rw [map_zero, map_zero, map_zero]
  | add f f' hf hf' => rw [map_add, map_add, hf, hf', map_add, map_add]
  | @homogeneous n f =>
    have h : valueIn X (signedD (k := k) (free A) (restricted X) f) =
        (n.negOnePow : ℤ) • X.d (valueIn X f) := value_signedD f.2
    rw [given_of_mem X (signedD_mem f.2), given_of_mem X f.2, h, triSign_sub_one, smul_smul,
      mul_assoc, sign_mul_sign, mul_one, map_zsmul]

/-- The map from the module of maps into the restricted module to the given module. -/
noncomputable def toGiven : homModule (k := k) (free A) (restricted X) ⟶ X where
  toLinearMap :=
    { toFun := given X
      map_add' := map_add (given X)
      map_smul' := fun r f => given_comp X r.unop f }
  map_mem hf := scale_mem triSign (valueIn_mem X hf)
  map_d := given_signedD X

/-- It is bijective. -/
theorem bijective_toGiven : Function.Bijective (toGiven X).toLinearMap :=
  (Function.Involutive.bijective (scale_scale (M := X) triSign triSign_mul_self)).comp
    (value (restricted X)).bijective

instance : (koszulDuality (k := k) (free A)).EssSurj where
  mem_essImage X := ⟨⟨restricted X⟩, ⟨isoOfBijective (toGiven X) (bijective_toGiven X)⟩⟩

variable (A) in
/-- **Koszul duality for a differential graded algebra as a module over itself is an equivalence of
categories.** -/
theorem isEquivalence_koszulDuality_free : (koszulDuality (k := k) (free A)).IsEquivalence where

end Surjective

end ComplementaryLemmas.KoszulDuality
