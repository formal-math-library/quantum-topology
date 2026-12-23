import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConeNat
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Squares of split extensions as families over semifree algebras

Let `S₀` be a semifree algebra with `e : H₀(S₀) ≅ T` and let `N` be a `T`-module.  A semifree
algebra `S` under `S₀` gives the algebra `H₀(S)` and the module `H₀(S) ⊗_T N`, so the squares of
their split extensions form a family of cones over the semifree algebras under `S₀`.

## Main definitions

* `DerivedGeometry.ExtendedModule`: the base change of a module along a map of algebras.
* `DerivedGeometry.underZeroMap`: the map `T → H₀(S)`.
* `DerivedGeometry.splitFamily`: the family.
-/

universe u

open CategoryTheory Limits TensorProduct TrivSqZeroExt

noncomputable section

namespace DerivedGeometry

open CommDGAlgCat DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T]

/-- The base change of a module along a map of algebras. -/
def ExtendedModule {A : Type u} [CommRing A] [Algebra k A] (φ : T →ₐ[k] A) (N : Type u)
    [AddCommGroup N] [Module T N] : Type u :=
  letI := φ.toRingHom.toAlgebra
  A ⊗[T] N

namespace ExtendedModule

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {φ : T →ₐ[k] A}
  {φ' : T →ₐ[k] B} {N : Type u} [AddCommGroup N] [Module T N]

instance : AddCommGroup (ExtendedModule φ N) :=
  @TensorProduct.addCommGroup T _ A N _ _ φ.toRingHom.toAlgebra.toModule _

instance : Module A (ExtendedModule φ N) :=
  letI := φ.toRingHom.toAlgebra
  (inferInstance : Module A (A ⊗[T] N))

instance : Module k (ExtendedModule φ N) :=
  Module.compHom _ (algebraMap k A)

instance : Module Aᵐᵒᵖ (ExtendedModule φ N) :=
  Module.compHom _ ((RingHom.id A).fromOpposite fun x y => mul_comm x y)

instance : IsCentralScalar A (ExtendedModule φ N) := ⟨fun _ _ => rfl⟩

instance : IsScalarTower k A (ExtendedModule φ N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (φ) in
/-- The element `a ⊗ n`. -/
def tmul (a : A) (n : N) : ExtendedModule φ N :=
  letI := φ.toRingHom.toAlgebra
  a ⊗ₜ[T] n

theorem induction_on {P : ExtendedModule φ N → Prop} (x : ExtendedModule φ N) (h₀ : P 0)
    (ht : ∀ a n, P (tmul φ a n)) (ha : ∀ x y, P x → P y → P (x + y)) : P x :=
  letI := φ.toRingHom.toAlgebra
  TensorProduct.induction_on x h₀ ht ha

/-- The scalars act on the left factor. -/
theorem smul_tmul (a b : A) (n : N) : a • tmul φ b n = tmul φ (a * b) n :=
  letI := φ.toRingHom.toAlgebra
  (TensorProduct.smul_tmul' (R := T) a b n).trans rfl

/-- The map of base changes along a map of algebras under `T`. -/
def map (g : A →ₐ[k] B) (h : g.comp φ = φ') : ExtendedModule φ N →+ ExtendedModule φ' N :=
  letI := φ.toRingHom.toAlgebra
  letI := φ'.toRingHom.toAlgebra
  (LinearMap.rTensor N ({ g.toRingHom with commutes' := fun t => AlgHom.congr_fun h t } :
    A →ₐ[T] B).toLinearMap).toAddMonoidHom

/-- The map on `a ⊗ n`. -/
theorem map_tmul (g : A →ₐ[k] B) (h : g.comp φ = φ') (a : A) (n : N) :
    map g h (tmul φ a n) = tmul φ' (g a) n :=
  rfl

/-- The map is semilinear. -/
theorem map_smul (g : A →ₐ[k] B) (h : g.comp φ = φ') (a : A) (x : ExtendedModule φ N) :
    map g h (a • x) = g a • map g h x := by
  induction x using induction_on with
  | h₀ => rw [smul_zero, map_zero, smul_zero]
  | ht b n => rw [smul_tmul, map_tmul, map_tmul, smul_tmul, map_mul]
  | ha x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The map along the identity is the identity. -/
theorem map_id {g : A →ₐ[k] A} (hg : ∀ a, g a = a) (h : g.comp φ = φ) (x : ExtendedModule φ N) :
    map g h x = x := by
  induction x using induction_on with
  | h₀ => exact map_zero _
  | ht a n => rw [map_tmul, hg]
  | ha x y hx hy => rw [map_add, hx, hy]

/-- The maps compose. -/
theorem map_comp {C : Type u} [CommRing C] [Algebra k C] {φ'' : T →ₐ[k] C} (g : A →ₐ[k] B)
    (g' : B →ₐ[k] C) (g'' : A →ₐ[k] C) (hg : ∀ a, g'' a = g' (g a)) (h : g.comp φ = φ')
    (h' : g'.comp φ' = φ'') (h'' : g''.comp φ = φ'') (x : ExtendedModule φ N) :
    map g'' h'' x = map g' h' (map g h x) := by
  induction x using induction_on with
  | h₀ => simp only [map_zero]
  | ht a n => rw [map_tmul, map_tmul, map_tmul, hg]
  | ha x y hx hy => simp only [map_add, hx, hy]

end ExtendedModule

variable {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] T) (N : Type u) [AddCommGroup N]
  [Module T N] (m : ℕ)

/-- The map `T → H₀(S)` of a semifree algebra under `S₀`. -/
abbrev underZeroMap (c : Under S₀) : T →ₐ[k] c.right.obj.zeroHomology :=
  (zeroHomologyMap c.hom.hom).comp e.symm.toAlgHom

variable {e} in
/-- The maps `T → H₀(S)` commute with maps under `S₀`. -/
theorem zeroHomologyMap_comp_underZeroMap {c c' : Under S₀} (f : c ⟶ c') :
    (zeroHomologyMap f.right.hom).comp (underZeroMap e c) = underZeroMap e c' := by
  rw [underZeroMap, ← AlgHom.comp_assoc, ← zeroHomologyMap_comp]
  exact congrArg (fun g : S₀ ⟶ c'.right => (zeroHomologyMap g.hom).comp e.symm.toAlgHom) (Under.w f)

/-- The module `H₀(S) ⊗_T N`. -/
abbrev underModule (c : Under S₀) : Type u :=
  ExtendedModule (underZeroMap e c) N

/-- The map of modules of a map under `S₀`. -/
abbrev underModuleMap {c c' : Under S₀} (f : c ⟶ c') :
    underModule e N c →+ underModule e N c' :=
  ExtendedModule.map _ (zeroHomologyMap_comp_underZeroMap f)

/-- The map of split extensions of a map under `S₀`. -/
abbrev underShiftNat {c c' : Under S₀} (f : c ⟶ c') (j : ℤ) :
    squareZeroShift k c.right.obj.zeroHomology (underModule e N c) j ⟶
      squareZeroShift k c'.right.obj.zeroHomology (underModule e N c') j :=
  shiftNat _ (underModuleMap e N f) (ExtendedModule.map_smul _ _) j

/-- The identity gives the identity of split extensions. -/
theorem underShiftNat_id (c : Under S₀) (j : ℤ) : underShiftNat e N (𝟙 c) j = 𝟙 _ :=
  hom_ext_apply fun x => TrivSqZeroExt.ext
    ((fst_extensionMap _ (underModuleMap e N (𝟙 c)) (ExtendedModule.map_smul _ _) x).trans
      (AlgHom.congr_fun zeroHomologyMap_id _))
    ((snd_extensionMap _ (underModuleMap e N (𝟙 c)) (ExtendedModule.map_smul _ _) x).trans
      (ExtendedModule.map_id (fun a => AlgHom.congr_fun zeroHomologyMap_id a) _ _))

/-- The maps of split extensions compose. -/
theorem underShiftNat_comp {c c' c'' : Under S₀} (f : c ⟶ c') (g : c' ⟶ c'') (j : ℤ) :
    underShiftNat e N (f ≫ g) j = underShiftNat e N f j ≫ underShiftNat e N g j := by
  have h : ∀ a, zeroHomologyMap (f ≫ g).right.hom a =
      zeroHomologyMap g.right.hom (zeroHomologyMap f.right.hom a) := fun a =>
    AlgHom.congr_fun (zeroHomologyMap_comp f.right.hom g.right.hom) a
  refine hom_ext_apply fun (x : TrivSqZeroExt c.right.obj.zeroHomology (underModule e N c)) => ?_
  show extensionMap _ (underModuleMap e N (f ≫ g)) (ExtendedModule.map_smul _ _) x =
    extensionMap _ (underModuleMap e N g) (ExtendedModule.map_smul _ _)
      (extensionMap _ (underModuleMap e N f) (ExtendedModule.map_smul _ _) x)
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_extensionMap, h]
  · simp only [snd_extensionMap]
    exact ExtendedModule.map_comp _ _ _ h _ _ _ _

/-- **The squares of split extensions over the semifree algebras under `S₀`.** -/
def splitFamily : Under S₀ ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj c := coneFunctor
    (splitSquareZero k c.right.obj.zeroHomology (underModule e N c) m).squareCone
  map {c c'} f := splitConeNat (zeroHomologyMap f.right.hom) (underModuleMap e N f)
    (ExtendedModule.map_smul _ _) m
  map_id c := by
    have h := underShiftNat_id e N c m
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun z => by
        refine (splitSquareZero k _ _ m).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun z =>
        congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
        (splitSquareZero k _ _ m).toBase.hom.toAlgHom ?_)
      refine (splitSquareZero k _ _ m).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
  map_comp {c c' c''} f g := by
    have h := underShiftNat_comp e N f g m
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun z => by
        refine (splitSquareZero k _ _ m).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun z =>
        congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
        (splitSquareZero k _ _ m).toBase.hom.toAlgHom ?_)
      refine (splitSquareZero k _ _ m).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _

end DerivedGeometry

end
