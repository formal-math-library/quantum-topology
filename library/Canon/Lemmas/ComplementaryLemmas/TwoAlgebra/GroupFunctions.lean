import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Elements
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Functions on a finite group as a 2-algebra

Let `G` be a finite monoid, for instance a finite group. The algebra of functions on `G` has the
comultiplication `(Δ f)(g, h) = f (g h)`, and this multiplies modules: the product of two `G`-graded
modules is their tensor product, with degrees multiplied. A function `p` of three elements of `G`
with invertible values is an associator for this product. For five such functions the pentagon
equation is the equation of a 3-cocycle, in which each function appears at its own place.

## Main definitions

* `ComplementaryLemmas.TwoAlgebra.groupMul k G`, `ComplementaryLemmas.TwoAlgebra.groupUnit k G`: the product of
  graded modules and its unit.
* `ComplementaryLemmas.TwoAlgebra.groupAssoc k p`: the associator of `p`.

## Main results

* `ComplementaryLemmas.TwoAlgebra.pentagon_groupAssoc_iff`
* `ComplementaryLemmas.TwoAlgebra.triangle_groupAssoc_iff`
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebra

open Based (base)

section Characters

variable {k : Type u} [CommRing k] {A B C A' B' : Alg2.{u} k}

/-- The product of two characters of algebras, a character of the tensor product. -/
def prodChar (α : A.carrier →ₐ[k] k) (β : B.carrier →ₐ[k] k) :
    ((tensorAssociator k).tensorObj A B).carrier →ₐ[k] k :=
  Algebra.TensorProduct.productMap α β

variable (α : A.carrier →ₐ[k] k) (β : B.carrier →ₐ[k] k) (γ : C.carrier →ₐ[k] k)

theorem prodChar_tensorElement (a : A.carrier) (b : B.carrier) :
    prodChar α β (tensorElement a b) = α a * β b :=
  Algebra.TensorProduct.productMap_apply_tmul α β a b

theorem prodChar_comp_tensorAlgHom (φ : A'.carrier →ₐ[k] A.carrier)
    (ψ : B'.carrier →ₐ[k] B.carrier) :
    (prodChar α β).comp (tensorAlgHom φ ψ) = prodChar (α.comp φ) (β.comp ψ) :=
  Algebra.TensorProduct.ext' fun _ _ => rfl

theorem prodChar_tensorAlgHom (φ : A'.carrier →ₐ[k] A.carrier) (ψ : B'.carrier →ₐ[k] B.carrier)
    (z : ((tensorAssociator k).tensorObj A' B').carrier) :
    prodChar α β (tensorAlgHom φ ψ z) = prodChar (α.comp φ) (β.comp ψ) z :=
  DFunLike.congr_fun (prodChar_comp_tensorAlgHom α β φ ψ) z

theorem prodChar_comp_assocEquiv :
    (prodChar α (prodChar β γ)).comp (assocEquiv A B C).toAlgHom = prodChar (prodChar α β) γ :=
  AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun a b c =>
    (mul_assoc (α a) (β b) (γ c)).symm)

theorem prodChar_assocEquiv (z) :
    prodChar α (prodChar β γ) (assocEquiv A B C z) = prodChar (prodChar α β) γ z :=
  DFunLike.congr_fun (prodChar_comp_assocEquiv α β γ) z

variable (k) in
/-- The character of the ground ring. -/
def unitChar : (tensorUnit k).unit.carrier →ₐ[k] k :=
  AlgHom.id k k

theorem comp_leftEquiv : β.comp (leftEquiv B).toAlgHom = prodChar (unitChar k) β :=
  Algebra.TensorProduct.ext' fun (c : k) b => map_smul β c b

theorem comp_rightEquiv : α.comp (rightEquiv A).toAlgHom = prodChar α (unitChar k) :=
  Algebra.TensorProduct.ext' fun a (c : k) => (map_smul α c a).trans (mul_comm c (α a))

end Characters

variable (k : Type u) [CommRing k]

/-- The algebra of functions on `P`. -/
abbrev functions (P : Type u) : Alg2.{u} k :=
  Alg2.of k (P → k)

/-- The value of functions at `p`. -/
def valueAt {P : Type u} (p : P) : (functions k P).carrier →ₐ[k] k :=
  Pi.evalAlgHom k (fun _ => k) p

/-- The tensor product of the functions on `P` with an algebra `B` is the algebra of functions from
`P` to `B`. -/
def functionsTensorEquiv (P : Type u) [Fintype P] [DecidableEq P] (B : Alg2.{u} k) :
    ((tensorAssociator k).tensorObj (functions k P) B).carrier ≃ₐ[k] (P → B.carrier) :=
  (Algebra.TensorProduct.comm k (P → k) B.carrier).trans
    (Algebra.TensorProduct.piScalarRight k k B.carrier P)

theorem apply_functionsTensorEquiv {P : Type u} [Fintype P] [DecidableEq P] {B : Alg2.{u} k}
    (β : B.carrier →ₐ[k] k) (p : P) (z) :
    β (functionsTensorEquiv k P B z p) = prodChar (valueAt k p) β z := by
  refine DFunLike.congr_fun (?_ : (β.comp (Pi.evalAlgHom k (fun _ => B.carrier) p)).comp
    (functionsTensorEquiv k P B).toAlgHom = _) z
  exact Algebra.TensorProduct.ext' fun (f : P → k) b => map_smul β (f p) b

/-- The algebra of the functions of three elements of `P`. -/
def tripleEquiv (P : Type u) [Fintype P] [DecidableEq P] :
    ((tensorAssociator k).tensorObj (functions k P)
      ((tensorAssociator k).tensorObj (functions k P) (functions k P))).carrier ≃ₐ[k]
        (P → P → P → k) :=
  (functionsTensorEquiv k P _).trans
    (AlgEquiv.piCongrRight fun _ => functionsTensorEquiv k P (functions k P))

theorem tripleEquiv_apply {P : Type u} [Fintype P] [DecidableEq P] (z) (p q r : P) :
    tripleEquiv k P z p q r = prodChar (valueAt k p) (prodChar (valueAt k q) (valueAt k r)) z := by
  rw [← apply_functionsTensorEquiv, ← apply_functionsTensorEquiv]
  rfl

section Twist

variable {k} {A B : Alg2.{u} k} (f : A ⟶ B) (b : B.carrierˣ)

theorem rsmul_inv_rsmul (x : f.carrier) :
    f.str.rsmul (op ((b⁻¹ : B.carrierˣ) : B.carrier)) (f.str.rsmul (op (b : B.carrier)) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, ← op_mul, Units.mul_inv, op_one, map_one]
  rfl

theorem rsmul_rsmul_inv (x : f.carrier) :
    f.str.rsmul (op (b : B.carrier)) (f.str.rsmul (op ((b⁻¹ : B.carrierˣ) : B.carrier)) x) = x :=
  rsmul_inv_rsmul f b⁻¹ x

/-- Right multiplication by a central unit of the target algebra, an automorphism of a bimodule. -/
def twist (hb : ∀ c : B.carrier, b * c = c * b) : f ≅ f :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap (f.str.rsmul (op (b : B.carrier)))
      (f.str.rsmul (op ((b⁻¹ : B.carrierˣ) : B.carrier)))
      (LinearMap.ext (rsmul_rsmul_inv f b)) (LinearMap.ext (rsmul_inv_rsmul f b)))
    ⟨fun a x => (f.str.lsmul_rsmul a _ x).symm, fun c x => by
      show f.str.rsmul (op (b : B.carrier)) (f.str.rsmul c x) =
        f.str.rsmul c (f.str.rsmul (op (b : B.carrier)) x)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      exact congrArg (fun t => f.str.rsmul (op t) x) (hb c.unop).symm⟩

instance multipliesBy_twist (hb) [Based f] : MultipliesBy (twist f b hb).hom (b : B.carrier) :=
  ⟨rfl⟩

end Twist

variable (G : Type u) [Fintype G] [DecidableEq G]

section Values

variable {G}

/-- A function on `G` with invertible values, as a unit of the algebra of functions. -/
def singleUnit (l : G → kˣ) : (functions k G).carrierˣ :=
  ⟨fun g => l g, fun g => ((l g)⁻¹ : kˣ), by
    ext g
    exact (l g).mul_inv, by
    ext g
    exact (l g).inv_mul⟩

/-- A function of three elements of `G` with invertible values, as a unit of an algebra. -/
def tripleUnit (p : G → G → G → kˣ) : ((tensorAssociator k).tensorObj (functions k G)
    ((tensorAssociator k).tensorObj (functions k G) (functions k G))).carrierˣ :=
  Units.map (tripleEquiv k G).symm.toMonoidHom
    ⟨fun g h x => p g h x, fun g h x => ((p g h x)⁻¹ : kˣ), by
      ext g h x
      exact (p g h x).mul_inv, by
      ext g h x
      exact (p g h x).inv_mul⟩

/-- The value of the unit of a function of three elements. -/
theorem prodChar_tripleUnit (p : G → G → G → kˣ) (g h x : G) :
    prodChar (valueAt k g) (prodChar (valueAt k h) (valueAt k x)) (tripleUnit k p).val =
      p g h x := by
  rw [← tripleEquiv_apply]
  exact congrFun (congrFun (congrFun ((tripleEquiv k G).apply_symm_apply _) g) h) x

/-- Elements of a tensor product of two algebras of functions are equal when their values are. -/
theorem eq_iff_prodChar₂ {z z' : ((tensorAssociator k).tensorObj (functions k G)
    (functions k G)).carrier} :
    z = z' ↔ ∀ g h, prodChar (valueAt k g) (valueAt k h) z =
      prodChar (valueAt k g) (valueAt k h) z' := by
  refine ⟨fun h _ _ => h ▸ rfl, fun h => (functionsTensorEquiv k G _).injective
    (funext fun g => funext fun h' => ?_)⟩
  exact (apply_functionsTensorEquiv k (valueAt k h') g z).trans
    ((h g h').trans (apply_functionsTensorEquiv k (valueAt k h') g z').symm)

/-- Elements of a tensor product of four algebras of functions are equal when their values are. -/
theorem eq_iff_prodChar₄ {z z' : ((tensorAssociator k).tensorObj (functions k G)
    ((tensorAssociator k).tensorObj (functions k G)
      ((tensorAssociator k).tensorObj (functions k G) (functions k G)))).carrier} :
    z = z' ↔ ∀ g h x y, prodChar (valueAt k g) (prodChar (valueAt k h) (prodChar (valueAt k x)
      (valueAt k y))) z = prodChar (valueAt k g) (prodChar (valueAt k h) (prodChar (valueAt k x)
        (valueAt k y))) z' := by
  refine ⟨fun h _ _ _ _ => h ▸ rfl, fun h => (functionsTensorEquiv k G _).injective (funext fun g =>
    (tripleEquiv k G).injective (funext fun h' => funext fun x => funext fun y => ?_))⟩
  rw [tripleEquiv_apply, tripleEquiv_apply, apply_functionsTensorEquiv, apply_functionsTensorEquiv]
  exact h g h' x y

end Values

variable [Monoid G]

/-- The comultiplication of the functions on `G`: the value of `Δ f` at `(g, h)` is `f (g * h)`. -/
def comulHom : (functions k G).carrier →ₐ[k]
    ((tensorAssociator k).tensorObj (functions k G) (functions k G)).carrier :=
  (functionsTensorEquiv k G (functions k G)).symm.toAlgHom.comp
    (AlgHom.pi fun g => AlgHom.pi fun h => valueAt k (g * h))

/-- The counit of the functions on `G`: the value at `1`. -/
def counitHom : (functions k G).carrier →ₐ[k] (tensorUnit k).unit.carrier :=
  valueAt k (1 : G)

variable {G}

theorem prodChar_comp_comulHom (g h : G) :
    (prodChar (valueAt k g) (valueAt k h)).comp (comulHom k G) = valueAt k (g * h) := by
  refine AlgHom.ext fun f =>
    (apply_functionsTensorEquiv k (valueAt k h) g (comulHom k G f)).symm.trans ?_
  show valueAt k h (functionsTensorEquiv k G (functions k G)
    ((functionsTensorEquiv k G (functions k G)).symm _) g) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

variable (G)

/-- The comultiplication of the functions on `G` is coassociative. -/
theorem comulHom_coassoc :
    (tensorAlgHom (AlgHom.id k (functions k G).carrier) (comulHom k G)).comp (comulHom k G) =
      ((assocEquiv (functions k G) (functions k G) (functions k G)).toAlgHom.comp (tensorAlgHom
        (comulHom k G) (AlgHom.id k (functions k G).carrier))).comp (comulHom k G) := by
  refine AlgHom.ext fun f => (tripleEquiv k G).injective (funext fun g => funext fun h =>
    funext fun x => ?_)
  rw [tripleEquiv_apply, tripleEquiv_apply]
  refine DFunLike.congr_fun (?_ : ((prodChar (valueAt k g) (prodChar (valueAt k h)
    (valueAt k x))).comp (tensorAlgHom (AlgHom.id k _) (comulHom k G))).comp (comulHom k G) =
      (((prodChar (valueAt k g) (prodChar (valueAt k h) (valueAt k x))).comp
        (assocEquiv _ _ _).toAlgHom).comp (tensorAlgHom (comulHom k G) (AlgHom.id k _))).comp
          (comulHom k G)) f
  rw [prodChar_comp_assocEquiv, prodChar_comp_tensorAlgHom, prodChar_comp_tensorAlgHom,
    AlgHom.comp_id, AlgHom.comp_id, prodChar_comp_comulHom, prodChar_comp_comulHom,
    prodChar_comp_comulHom, prodChar_comp_comulHom, mul_assoc]

/-- The value at `1` is a left counit. -/
theorem comulHom_counit_left :
    ((leftEquiv (functions k G)).toAlgHom.comp (tensorAlgHom (counitHom k G)
      (AlgHom.id k (functions k G).carrier))).comp (comulHom k G) = AlgHom.id k _ := by
  refine AlgHom.ext fun f => funext fun g => DFunLike.congr_fun (?_ : ((valueAt k g).comp
    (leftEquiv _).toAlgHom).comp ((tensorAlgHom (counitHom k G) (AlgHom.id k _)).comp
      (comulHom k G)) = valueAt k g) f
  rw [comp_leftEquiv, ← AlgHom.comp_assoc, prodChar_comp_tensorAlgHom, AlgHom.comp_id]
  exact (prodChar_comp_comulHom k 1 g).trans (congrArg (valueAt k) (one_mul g))

/-- The value at `1` is a right counit. -/
theorem comulHom_counit_right :
    ((rightEquiv (functions k G)).toAlgHom.comp (tensorAlgHom
      (AlgHom.id k (functions k G).carrier) (counitHom k G))).comp (comulHom k G) =
        AlgHom.id k _ := by
  refine AlgHom.ext fun f => funext fun g => DFunLike.congr_fun (?_ : ((valueAt k g).comp
    (rightEquiv _).toAlgHom).comp ((tensorAlgHom (AlgHom.id k _) (counitHom k G)).comp
      (comulHom k G)) = valueAt k g) f
  rw [comp_rightEquiv, ← AlgHom.comp_assoc, prodChar_comp_tensorAlgHom, AlgHom.comp_id]
  exact (prodChar_comp_comulHom k g 1).trans (congrArg (valueAt k) (mul_one g))

/-- The product of modules over the functions on `G`: the tensor product of `G`-graded modules. -/
abbrev groupMul : functions k G ⟶ (tensorAssociator k).tensorObj (functions k G) (functions k G) :=
  homCell (comulHom k G)

/-- The unit of the product of modules over the functions on `G`: the ground ring in degree `1`. -/
abbrev groupUnit : functions k G ⟶ (tensorUnit k).unit :=
  homCell (counitHom k G)

variable {G}

/-- The associator of a function of three elements of `G` with invertible values. -/
def groupAssoc (p : G → G → G → kˣ) :
    groupMul k G ≫ (tensorAssociator k).tensorHom (𝟙 (functions k G)) (groupMul k G) ≅
      groupMul k G ≫ (tensorAssociator k).tensorHom (groupMul k G) (𝟙 (functions k G)) ≫
        (tensorAssociator k).assocApp (functions k G) (functions k G) (functions k G) :=
  ((HomMarking.refl (comulHom k G)).comp ((HomMarking.id _).tensor (.refl (comulHom k G)))).cell
      ((HomMarking.refl (comulHom k G)).comp
        (((HomMarking.refl (comulHom k G)).tensor (.id _)).comp (.companion (assocEquiv _ _ _))))
      (comulHom_coassoc k G) ≪≫
    twist _ (tripleUnit k p) fun c => (tripleEquiv k G).injective (by
      rw [map_mul, map_mul, mul_comm])

/-- The left unitor of a function on `G` with invertible values. -/
def groupLeftUnit (l : G → kˣ) :
    groupMul k G ≫ (tensorAssociator k).tensorHom (groupUnit k G) (𝟙 (functions k G)) ≫
      (tensorUnit k).lApp (functions k G) ≅ 𝟙 (functions k G) :=
  ((HomMarking.refl (comulHom k G)).comp (((HomMarking.refl (counitHom k G)).tensor (.id _)).comp
      (.companion (leftEquiv _)))).cell (.id _) (comulHom_counit_left k G) ≪≫
    twist _ (singleUnit k l) fun c => mul_comm (G := G → k) _ c

/-- The right unitor of a function on `G` with invertible values. -/
def groupRightUnit (r : G → kˣ) :
    groupMul k G ≫ (tensorAssociator k).tensorHom (𝟙 (functions k G)) (groupUnit k G) ≫
      (tensorUnit k).rApp (functions k G) ≅ 𝟙 (functions k G) :=
  ((HomMarking.refl (comulHom k G)).comp (((HomMarking.id _).tensor (.refl (counitHom k G))).comp
      (.companion (rightEquiv _)))).cell (.id _) (comulHom_counit_right k G) ≪≫
    twist _ (singleUnit k r) fun c => mul_comm (G := G → k) _ c

instance multipliesBy_groupAssoc (p : G → G → G → kˣ) :
    MultipliesBy (groupAssoc k p).hom (tripleUnit k p).val := by
  have := preserves_companionAssoc k (functions k G) (functions k G) (functions k G)
  unfold groupAssoc
  exact ⟨MultipliesBy.map_base.trans (by rw [mul_one])⟩

instance multipliesBy_groupLeftUnit (l : G → kˣ) :
    MultipliesBy (groupLeftUnit k l).hom (singleUnit k l).val := by
  have := preserves_companionLeft k (functions k G)
  unfold groupLeftUnit
  exact ⟨MultipliesBy.map_base.trans (by rw [mul_one])⟩

instance multipliesBy_groupRightUnit (r : G → kˣ) :
    MultipliesBy (groupRightUnit k r).hom (singleUnit k r).val := by
  have := preserves_companionRight k (functions k G)
  unfold groupRightUnit
  exact ⟨MultipliesBy.map_base.trans (by rw [mul_one])⟩

/-- The pentagon equation for five functions of three elements of `G`. -/
theorem pentagon_groupAssoc_iff (p₁ p₂ p₃ p₄ p₅ : G → G → G → kˣ) :
    TwoAlgebraLaws.Pentagon (pentagonator k) (groupAssoc k p₁) (groupAssoc k p₂) (groupAssoc k p₃)
        (groupAssoc k p₄) (groupAssoc k p₅) ↔
      ∀ g h x y, p₂ h x y * (p₄ g (h * x) y * p₁ g h x) = p₅ g h (x * y) * p₃ (g * h) x y := by
  rw [pentagon_iff_mul, eq_iff_prodChar₄]
  refine forall₄_congr fun g h x y => ?_
  rw [map_mul, map_mul, map_mul, prodChar_tensorAlgHom, prodChar_tensorAlgHom,
    prodChar_comp_assocEquiv, AlgHom.comp_id, prodChar_assocEquiv, prodChar_tensorElement,
    prodChar_tripleUnit, prodChar_tensorAlgHom, prodChar_comp_tensorAlgHom, AlgHom.comp_id,
    AlgHom.comp_id, prodChar_comp_comulHom, prodChar_tripleUnit, prodChar_tensorElement,
    prodChar_tripleUnit, prodChar_assocEquiv, prodChar_tensorAlgHom, prodChar_comp_comulHom,
    prodChar_comp_tensorAlgHom, AlgHom.comp_id, AlgHom.comp_id, prodChar_tripleUnit,
    prodChar_tensorAlgHom, prodChar_comp_tensorAlgHom, prodChar_comp_comulHom, AlgHom.comp_id,
    AlgHom.comp_id, prodChar_tripleUnit, map_one, map_one, mul_one, one_mul, mul_comm,
    mul_comm (p₁ g h x : k), mul_comm (p₃ (g * h) x y : k), Units.ext_iff]
  simp only [Units.val_mul]

/-- The triangle equation for a function of three elements of `G` and two functions on `G`. -/
theorem triangle_groupAssoc_iff (p : G → G → G → kˣ) (l r : G → kˣ) :
    TwoAlgebraLaws.Triangle (twoUnitors k) (groupAssoc k p) (groupLeftUnit k l)
      (groupRightUnit k r) ↔ ∀ g x, l x = p g 1 x * r g := by
  rw [triangle_iff_mul, eq_iff_prodChar₂]
  refine forall₂_congr fun g x => ?_
  rw [map_mul, prodChar_tensorElement, prodChar_tensorElement, prodChar_tensorAlgHom,
    comp_leftEquiv, AlgHom.comp_id, prodChar_tensorAlgHom, prodChar_comp_tensorAlgHom,
    AlgHom.comp_id, AlgHom.comp_id, map_one, map_one, one_mul, mul_one, mul_comm, Units.ext_iff,
    Units.val_mul, ← prodChar_tripleUnit]
  rfl

end ComplementaryLemmas.TwoAlgebra
