/-
Cochains of the base changes of a module to the rings of a nerve over a base.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.LocalBound
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Canon.Lemmas.ModuleCat.ExtendScalarsSquare

/-!
# Cochains of base changes along a nerve over a base

Let `V` be a functor of finite sets to algebras over a ring `A` with `V (T + pt) = V T ⊗ V pt`,
flat at the point. The base changes of an `A`-module `N` form a functor on finite sets. Its
cochains, augmented by `N`, are exact at the primes of the image of `Spec (V pt)`, and over a
Noetherian base of bounded dimension their cohomology vanishes beyond a bound depending only on
the dimension.

## Main results

* `DerivedGeometry.SupportConditions.exists_notMem_smul_homology_baseChange_eq_zero`
* `DerivedGeometry.SupportConditions.exists_notMem_smul_mem_range_baseChangeAugmentation`
* `DerivedGeometry.SupportConditions.isZero_homology_baseChange_of_height_le`
-/

open CategoryTheory Limits FintypeCat ModuleCat TensorProduct MonoidalCategory

universe u

section Pushout

variable {A G S W N : Type u} [CommRing A] [CommRing G] [CommRing S] [CommRing W] [Algebra A G]
  [Algebra A S] [Algebra A W] [AddCommGroup N] [Module A N] {ι : S →ₐ[A] W} {κ : G →ₐ[A] W}
  (h : IsPushout (CommRingCat.ofHom (algebraMap A S)) (CommRingCat.ofHom (algebraMap A G))
    (CommRingCat.ofHom ι.toRingHom) (CommRingCat.ofHom κ.toRingHom))

/-- For a pushout `W` of `S` and `G`, base change to `S` and then along `G` is base change to
`W`. -/
private noncomputable def pushoutTensorEquiv : G ⊗[A] (S ⊗[A] N) ≃ₗ[A] W ⊗[A] N :=
  letI := ι.toRingHom.toAlgebra
  letI := κ.toRingHom.toAlgebra
  haveI : IsScalarTower A S W := .of_algebraMap_eq fun a => (ι.commutes a).symm
  haveI : IsScalarTower A G W := .of_algebraMap_eq fun a => (κ.commutes a).symm
  haveI : Algebra.IsPushout A S G W := CommRingCat.isPushout_iff_isPushout.mp h
  (TensorProduct.assoc A G S N).symm ≪≫ₗ TensorProduct.congr
    (TensorProduct.comm A G S ≪≫ₗ
      (Algebra.IsPushout.equiv A S G W).toLinearEquiv.restrictScalars A) (LinearEquiv.refl A N)

private lemma pushoutTensorEquiv_tmul (g : G) (s : S) (n : N) :
    pushoutTensorEquiv h (g ⊗ₜ (s ⊗ₜ n)) = (ι s * κ g) ⊗ₜ n := by
  let _ := ι.toRingHom.toAlgebra
  let _ := κ.toRingHom.toAlgebra
  have : IsScalarTower A S W := .of_algebraMap_eq fun a => (ι.commutes a).symm
  have : IsScalarTower A G W := .of_algebraMap_eq fun a => (κ.commutes a).symm
  have : Algebra.IsPushout A S G W := CommRingCat.isPushout_iff_isPushout.mp h
  exact congrArg (· ⊗ₜ n) (Algebra.IsPushout.equiv_tmul A S G W s g)

end Pushout

namespace DerivedGeometry.SupportConditions

variable {A : CommRingCat.{u}} {V : FintypeCat.{0} ⥤ CommRingCat.{u}}
  (η : (Functor.const FintypeCat.{0}).obj A ⟶ V) (N : ModuleCat.{u} A)

/-- The structure map of a value of a functor under a constant ring. -/
abbrev baseHom (T : FintypeCat.{0}) : A ⟶ V.obj T := η.app T


/-- The transition map of the base changes of a module. -/
noncomputable def baseChangeMap {T T' : FintypeCat.{0}} (f : T ⟶ T') :
    (extendScalars (baseHom η T).hom).obj N →+ (extendScalars (baseHom η T').hom).obj N :=
  extendSquareAddHom (η.naturality f).symm
    (ofSemilinearAddHom (N := N) (AddMonoidHom.id N) fun _ _ => rfl)

open ChangeOfRings in
/-- The transition map on a pure tensor. -/
theorem baseChangeMap_tmul {T T' : FintypeCat.{0}} (f : T ⟶ T') (v : V.obj T) (n : N) :
    baseChangeMap η N f (v ⊗ₜ[A,(baseHom η T).hom] n) = V.map f v ⊗ₜ[A,(baseHom η T').hom] n :=
  extendSquareAddHom_tmul _ _ v n

open ChangeOfRings in
/-- The base changes of a module as a functor of finite sets. -/
noncomputable def baseChangeFunctor : FintypeCat.{0} ⥤ ModuleCat.{u} A where
  obj T := (restrictScalars (baseHom η T).hom).obj ((extendScalars (baseHom η T).hom).obj N)
  map {T T'} f := ofSemilinearAddHom (N := (extendScalars (baseHom η T').hom).obj N)
    (M := (restrictScalars (baseHom η T).hom).obj ((extendScalars (baseHom η T).hom).obj N))
    (baseChangeMap η N f) fun a z =>
    (extendSquareAddHom_smul _ _ ((baseHom η T).hom a) z).trans
      (congrArg (· • baseChangeMap η N f z) (congr($(η.naturality f) a)).symm)
  map_id T := ModuleCat.hom_ext <| LinearMap.ext fun z => DFunLike.congr_fun
    (show baseChangeMap η N (𝟙 T) = AddMonoidHom.id _ from extendScalars_addHom_ext fun v n =>
      (baseChangeMap_tmul η N (𝟙 T) v n).trans
        (congrArg (fun c : V.obj T => c ⊗ₜ[A,(baseHom η T).hom] n) congr($(V.map_id T) v))) z
  map_comp {_ _ T''} f g := ModuleCat.hom_ext <| LinearMap.ext fun z => DFunLike.congr_fun
    (show baseChangeMap η N (f ≫ g) = (baseChangeMap η N g).comp (baseChangeMap η N f) from
      extendScalars_addHom_ext fun v n => (baseChangeMap_tmul η N (f ≫ g) v n).trans
        (Eq.trans (congrArg (fun c : V.obj T'' => c ⊗ₜ[A,(baseHom η T'').hom] n)
            congr($(V.map_comp f g) v))
          ((baseChangeMap_tmul η N g (V.map f v) n).symm.trans
            (congrArg (baseChangeMap η N g) (baseChangeMap_tmul η N f v n).symm)))) z

/-- The augmentation `n ↦ 1 ⊗ n` of the cochains of the base changes. -/
noncomputable def baseChangeAugmentation : N ⟶ (baseChangeFunctor η N).obj (of (Fin 1)) :=
  (extendRestrictScalarsAdj (baseHom η (of (Fin 1))).hom).unit.app N

/-- The augmentation is natural in the vertex. -/
theorem baseChangeAugmentation_map {T : FintypeCat.{0}} (f g : of (Fin 1) ⟶ T) :
    baseChangeAugmentation η N ≫ (baseChangeFunctor η N).map f =
      baseChangeAugmentation η N ≫ (baseChangeFunctor η N).map g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
  refine (baseChangeMap_tmul η N f 1 n).trans (Eq.trans ?_ (baseChangeMap_tmul η N g 1 n).symm)
  rw [map_one, map_one]

/-- The augmentation lands in the cocycles. -/
theorem baseChangeAugmentation_d :
    baseChangeAugmentation η N ≫ (cochains.obj (baseChangeFunctor η N)).d 0 1 = 0 := by
  rw [cochains_obj_d]
  change baseChangeAugmentation η N ≫ ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
    (baseChangeFunctor η N).map
      (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2)) = 0
  rw [Preadditive.comp_sum, Fin.sum_univ_two, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    baseChangeAugmentation_map η N (homMk (Fin.succAbove 0) : of (Fin 1) ⟶ of (Fin 2))
      (homMk (Fin.succAbove 1) : of (Fin 1) ⟶ of (Fin 2))]
  simp

variable {η}
variable (hV : ∀ T, IsPushout (baseHom η T) (η.app point) (V.map (inlHom T point))
  (V.map (inrHom T point)))

section

variable [Algebra A (V.obj point)] (hη : algebraMap A (V.obj point) = (baseHom η point).hom)

/-- With a point added, the base change is the further base change to the point. -/
private noncomputable def appendEquiv (T : FintypeCat.{0}) :
    (tensorLeft (ModuleCat.of A (V.obj point))).obj ((baseChangeFunctor η N).obj T) ≅
      (baseChangeFunctor η N).obj ((appendRight point).obj T) :=
  letI : Algebra A (V.obj T) := (baseHom η T).hom.toAlgebra
  letI : Algebra A (V.obj ((appendRight point).obj T)) :=
    (baseHom η ((appendRight point).obj T)).hom.toAlgebra
  let ι : V.obj T →ₐ[A] V.obj ((appendRight point).obj T) :=
    { toRingHom := (V.map (inlHom T point)).hom
      commutes' := fun a => congr($(η.naturality (inlHom T point)) a).symm }
  let κ : V.obj point →ₐ[A] V.obj ((appendRight point).obj T) :=
    { toRingHom := (V.map (inrHom T point)).hom
      commutes' := fun a => (congrArg (V.map (inrHom T point)).hom congr($hη a)).trans
        congr($(η.naturality (inrHom T point)) a).symm }
  let e := pushoutTensorEquiv (N := N) (ι := ι) (κ := κ) (by
    have h : CommRingCat.ofHom (algebraMap A (V.obj point)) = baseHom η point :=
      CommRingCat.hom_ext hη
    rw [h]
    exact hV T)
  let X₁ : ModuleCat.{u} A := (tensorLeft (ModuleCat.of A (V.obj point))).obj
    ((baseChangeFunctor η N).obj T)
  let X₂ : ModuleCat.{u} A := (baseChangeFunctor η N).obj ((appendRight point).obj T)
  let e' : X₁ ≃ₗ[A] X₂ :=
    { e.toAddEquiv with
      map_smul' := fun a z => map_smul e a z }
  e'.toModuleIso

open ChangeOfRings in
private lemma appendEquiv_tmul (T : FintypeCat.{0}) (g : V.obj point) (v : V.obj T) (n : N) :
    (appendEquiv N hV hη T).hom (g ⊗ₜ (v ⊗ₜ[A,(baseHom η T).hom] n)) =
      (V.map (inlHom T point) v * V.map (inrHom T point) g) ⊗ₜ[A,
        (baseHom η ((appendRight point).obj T)).hom] n :=
  by
    let _ : Algebra A (V.obj T) := (baseHom η T).hom.toAlgebra
    let _ : Algebra A (V.obj ((appendRight point).obj T)) :=
      (baseHom η ((appendRight point).obj T)).hom.toAlgebra
    dsimp only [appendEquiv]
    apply pushoutTensorEquiv_tmul
    have h : CommRingCat.ofHom (algebraMap A (V.obj point)) = baseHom η point :=
      CommRingCat.hom_ext hη
    rw [h]
    exact hV T

open ChangeOfRings in
private lemma appendEquiv_naturality {T T' : FintypeCat.{0}} (f : T ⟶ T') :
    (tensorLeft (ModuleCat.of A (V.obj point))).map ((baseChangeFunctor η N).map f) ≫
        (appendEquiv N hV hη T').hom =
      (appendEquiv N hV hη T).hom ≫ (baseChangeFunctor η N).map ((appendRight point).map f) := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun (g : V.obj point) w => ?_)
  let φ := (tensorLeft (ModuleCat.of A (V.obj point))).map ((baseChangeFunctor η N).map f) ≫
    (appendEquiv N hV hη T').hom
  let ψ := (appendEquiv N hV hη T).hom ≫ (baseChangeFunctor η N).map ((appendRight point).map f)
  refine DFunLike.congr_fun (show φ.hom.toAddMonoidHom.comp
      (TensorProduct.mk A (V.obj point) ((baseChangeFunctor η N).obj T) g).toAddMonoidHom =
    ψ.hom.toAddMonoidHom.comp
      (TensorProduct.mk A (V.obj point) ((baseChangeFunctor η N).obj T) g).toAddMonoidHom from
    extendScalars_addHom_ext fun v n => ?_) w
  refine (congrArg (appendEquiv N hV hη T').hom
    (congrArg (g ⊗ₜ ·) (baseChangeMap_tmul η N f v n))).trans ?_
  refine (appendEquiv_tmul N hV hη T' g (V.map f v) n).trans (Eq.trans ?_
    ((baseChangeMap_tmul η N ((appendRight point).map f) _ n).symm.trans
      (congrArg (baseChangeMap η N ((appendRight point).map f))
        (appendEquiv_tmul N hV hη T g v n).symm)))
  refine congrArg (fun c : V.obj ((appendRight point).obj T') =>
    c ⊗ₜ[A,(baseHom η ((appendRight point).obj T')).hom] n) ?_
  simp only [map_mul, ← ConcreteCategory.comp_apply, ← V.map_comp]
  rfl

/-- The isomorphisms `appendEquiv` on the simplices. -/
private noncomputable def appendIso :
    ofSimplex ⋙ appendRight point ⋙ baseChangeFunctor η N ≅
      ofSimplex ⋙ baseChangeFunctor η N ⋙ tensorLeft (ModuleCat.of A (V.obj point)) :=
  (NatIso.ofComponents (fun n => appendEquiv N hV hη (ofSimplex.obj n))
    (fun f => appendEquiv_naturality N hV hη (ofSimplex.map f))).symm

include hV hη in
/-- The cochains of the base changes are exact in positive degrees at the primes of the image. -/
private lemma exact_aux (hflat : Module.Flat A (V.obj point)) (P : Ideal (V.obj point))
    [P.IsPrime] {j : ℕ} (hj : 1 ≤ j) (x : (cochains.obj (baseChangeFunctor η N)).homology j) :
    ∃ a ∉ P.comap (baseHom η point).hom, a • x = 0 :=
  hη ▸ exists_notMem_smul_homology_cochains_eq_zero (appendIso N hV hη) P hj x

open ChangeOfRings in
include hV hη in
private lemma augmentation_aux (hflat : Module.Flat A (V.obj point)) (P : Ideal (V.obj point))
    [P.IsPrime] :
    (∀ x, (baseChangeAugmentation η N).hom x = 0 →
        ∃ a ∉ P.comap (baseHom η point).hom, a • x = 0) ∧
      ∀ z, ((cochains.obj (baseChangeFunctor η N)).d 0 1).hom z = 0 →
        ∃ a ∉ P.comap (baseHom η point).hom,
          a • z ∈ LinearMap.range (baseChangeAugmentation η N).hom := by
  let X₁ : ModuleCat.{u} A := (tensorLeft (ModuleCat.of A (V.obj point))).obj N
  let X₂ : ModuleCat.{u} A := (baseChangeFunctor η N).obj point
  let R : ModuleCat.{u} A :=
    (restrictScalars (baseHom η point).hom).obj (ModuleCat.of (V.obj point) (V.obj point))
  let γ : ModuleCat.of A (V.obj point) ≃ₗ[A] R :=
      { toFun := fun g => g
        invFun := fun g => g
        map_add' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_smul' := fun a g =>
          (Algebra.smul_def a g).trans (congrArg (· * g) congr($hη a)) }
  let t : X₁ ≃ₗ[A] TensorProduct A R N :=
    TensorProduct.congr γ (LinearEquiv.refl A N)
  let j : X₁ ≃ₗ[A] X₂ :=
    { t.toAddEquiv with
      map_smul' := fun a z => map_smul t a z }
  refine hη ▸ exists_notMem_smul_mem_range_augmentation (appendIso N hV hη) P
    (baseChangeAugmentation η N) (baseChangeAugmentation_d η N) j.toModuleIso ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun (g : V.obj point) (n : N) => ?_)
  refine (appendEquiv_tmul N hV hη (of (Fin 1)) g 1 n).trans (Eq.trans ?_
    (baseChangeMap_tmul η N (inrHom (of (Fin 1)) point) g n).symm)
  rw [map_one, one_mul]

include hV hη in
private lemma bound_aux (hflat : Module.Flat A (V.obj point)) [IsNoetherianRing A] {n : ℕ}
    (hn : ∀ q : Ideal A, q.IsPrime → q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j) :
    IsZero ((cochains.obj (baseChangeFunctor η N)).homology j) := by
  refine isZero_homology_cochains_of_height_le (appendIso N hV hη) (fun m => ?_) hn hj
  -- the point acts through the first vertex
  let v : V.obj point →+* V.obj (of (Fin (m + 1))) := (V.map (vertex (0 : of (Fin (m + 1))))).hom
  let E : ModuleCat (V.obj (of (Fin (m + 1)))) :=
    (extendScalars (baseHom η (of (Fin (m + 1)))).hom).obj N
  refine ⟨{
    toFun := fun g =>
      { toFun := fun z : E => v g • z
        map_add' := fun z w : E => smul_add (v g) z w
        map_smul' := fun a (z : E) => smul_comm (v g) ((baseHom η (of (Fin (m + 1)))).hom a) z }
    map_add' := fun g g' => LinearMap.ext fun z : E =>
      (congrArg (· • z) (map_add v g g')).trans (add_smul _ _ _)
    map_smul' := fun a g => LinearMap.ext fun z : E => ?_ }, ?_⟩
  · refine (congrArg (· • z) ((congrArg v ((Algebra.smul_def a g).trans
      (congrArg (· * g) congr($hη a)))).trans (map_mul v _ g))).trans ((mul_smul _ _ z).trans ?_)
    exact congrArg (· • (v g • z)) (congr($(η.naturality (vertex (0 : of (Fin (m + 1))))) a)).symm
  · exact LinearMap.ext fun z : E => (congrArg (· • z) (map_one v)).trans (one_smul _ z)

end

variable (hflat : (baseHom η point).hom.Flat)
include hV hflat

/-- At the primes of the image of the point the cochains of the base changes are exact in
positive degrees. -/
theorem exists_notMem_smul_homology_baseChange_eq_zero (P : Ideal (V.obj point)) [P.IsPrime]
    {j : ℕ} (hj : 1 ≤ j) (x : (cochains.obj (baseChangeFunctor η N)).homology j) :
    ∃ a ∉ P.comap (baseHom η point).hom, a • x = 0 :=
  letI := (baseHom η point).hom.toAlgebra
  exact_aux N hV rfl hflat P hj x

/-- At the primes of the image of the point the module is the zeroth cohomology of the cochains
of its base changes. -/
theorem exists_notMem_smul_mem_range_baseChangeAugmentation (P : Ideal (V.obj point))
    [P.IsPrime] :
    (∀ x, (baseChangeAugmentation η N).hom x = 0 →
        ∃ a ∉ P.comap (baseHom η point).hom, a • x = 0) ∧
      ∀ z, ((cochains.obj (baseChangeFunctor η N)).d 0 1).hom z = 0 →
        ∃ a ∉ P.comap (baseHom η point).hom,
          a • z ∈ LinearMap.range (baseChangeAugmentation η N).hom :=
  letI := (baseHom η point).hom.toAlgebra
  augmentation_aux N hV rfl hflat P

/-- Over a Noetherian base whose primes have height at most `n` the cochains of the base changes
have no cohomology from degree `n ^ 2 + 1` on. -/
theorem isZero_homology_baseChange_of_height_le [IsNoetherianRing A] {n : ℕ}
    (hn : ∀ q : Ideal A, q.IsPrime → q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j) :
    IsZero ((cochains.obj (baseChangeFunctor η N)).homology j) :=
  letI := (baseHom η point).hom.toAlgebra
  bound_aux N hV rfl hflat hn hj

end DerivedGeometry.SupportConditions
