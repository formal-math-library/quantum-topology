/-
External tensor products of modules as tensor products of extensions of scalars.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# External tensor products as tensor products of extensions of scalars

For algebras `A` and `B` over `k`, a module over `A ⊗ B` whose underlying space is the tensor
product over `k` of an `A`-module `M` and a `B`-module `N`, acted on factor by factor, is the
tensor product over `A ⊗ B` of the extensions of scalars of `M` and `N`.

## Main definitions and results

* `ModuleCat.externalProductIso`
* `ModuleCat.flat_rightRingHom`, `ModuleCat.flat_restrictScalars_extendScalars`: over a field the
  second factor is flat, and the extension of a module from it is flat over the first.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ModuleCat

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

variable (k A B) in
/-- The first factor. -/
abbrev leftRingHom : A →+* A ⊗[k] B :=
  Algebra.TensorProduct.includeLeftRingHom

variable (k A B) in
/-- The second factor. -/
abbrev rightRingHom : B →+* A ⊗[k] B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom

variable {M : ModuleCat.{u} A} {N : ModuleCat.{u} B} [Module k M] [Module k N]
  [IsScalarTower k A M] [IsScalarTower k B N] {W : ModuleCat.{u} (A ⊗[k] B)}

/-- The element `1 ⊗ x` of the extension of scalars. -/
def extendOne {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (M : ModuleCat.{u} R) :
    M ⟶ (restrictScalars f).obj ((extendScalars f).obj M) :=
  (extendRestrictScalarsAdj f).unit.app M

/-- The pair of `1 ⊗ x` and `1 ⊗ y`. -/
def pairOne : M ⊗[k] N →+
    ↑((extendScalars (leftRingHom k A B)).obj M ⊗ (extendScalars (rightRingHom k A B)).obj N) :=
  let u := extendOne (leftRingHom k A B) M
  let v := extendOne (rightRingHom k A B) N
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
        (fun y => (show (extendScalars (leftRingHom k A B)).obj M from u x) ⊗ₜ[A ⊗[k] B]
          (show (extendScalars (rightRingHom k A B)).obj N from v y))
        (fun y y' => (congrArg _ (map_add v.hom y y')).trans (TensorProduct.tmul_add _ _ _)))
      (fun x x' => AddMonoidHom.ext fun y =>
        (congrArg (fun z : (extendScalars (leftRingHom k A B)).obj M => z ⊗ₜ[A ⊗[k] B]
          (show (extendScalars (rightRingHom k A B)).obj N from v y)) (map_add u.hom x x')).trans
            (TensorProduct.add_tmul _ _ _)))
    fun c x y => by
      show (show (extendScalars (leftRingHom k A B)).obj M from u (c • x)) ⊗ₜ[A ⊗[k] B] _ =
        _ ⊗ₜ[A ⊗[k] B] (show (extendScalars (rightRingHom k A B)).obj N from v (c • y))
      rw [← IsScalarTower.algebraMap_smul A c x, ← IsScalarTower.algebraMap_smul B c y]
      erw [map_smul u.hom, map_smul v.hom]
      show (leftRingHom k A B (algebraMap k A c) •
          (show (extendScalars (leftRingHom k A B)).obj M from u x)) ⊗ₜ[A ⊗[k] B] _ =
        _ ⊗ₜ[A ⊗[k] B] (rightRingHom k A B (algebraMap k B c) •
          (show (extendScalars (rightRingHom k A B)).obj N from v y))
      rw [TensorProduct.smul_tmul]
      refine congrArg (fun r : A ⊗[k] B => _ ⊗ₜ[A ⊗[k] B] (r • _)) ?_
      show algebraMap k A c ⊗ₜ[k] (1 : B) = (1 : A) ⊗ₜ[k] algebraMap k B c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem pairOne_tmul (x : M) (y : N) :
    pairOne (k := k) (x ⊗ₜ y) =
      (show (extendScalars (leftRingHom k A B)).obj M from
          extendOne (leftRingHom k A B) M x) ⊗ₜ[A ⊗[k] B]
        (show (extendScalars (rightRingHom k A B)).obj N from
          extendOne (rightRingHom k A B) N y) :=
  rfl

theorem pairOne_smul_tmul (a : A) (b : B) (x : M) (y : N) :
    pairOne (k := k) ((a • x) ⊗ₜ (b • y)) = (a ⊗ₜ[k] b) • pairOne (k := k) (x ⊗ₜ y) := by
  rw [pairOne_tmul, pairOne_tmul]
  erw [map_smul (extendOne (leftRingHom k A B) M).hom, map_smul (extendOne (rightRingHom k A B) N).hom]
  show (leftRingHom k A B a • (show (extendScalars (leftRingHom k A B)).obj M from
      extendOne (leftRingHom k A B) M x)) ⊗ₜ[A ⊗[k] B] (rightRingHom k A B b •
        (show (extendScalars (rightRingHom k A B)).obj N from
          extendOne (rightRingHom k A B) N y)) = _
  rw [TensorProduct.smul_tmul_smul]
  refine congrArg (fun r : A ⊗[k] B => r • _) ?_
  show (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = a ⊗ₜ[k] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (ι : M ⊗[k] N ≃+ W)
  (hι : ∀ (a : A) (b : B) (x : M) (y : N),
    ι ((a • x) ⊗ₜ[k] (b • y)) = (a ⊗ₜ[k] b) • ι (x ⊗ₜ[k] y))

include hι in
/-- Pairing with a fixed element of `N`. -/
def partialLeft (y : N) : (extendScalars (leftRingHom k A B)).obj M ⟶ W :=
  ((extendRestrictScalarsAdj (leftRingHom k A B)).homEquiv M W).symm
    (ofHom (Y := (restrictScalars (leftRingHom k A B)).obj W)
      { toFun := fun x => ι (x ⊗ₜ y)
        map_add' := fun x x' => by rw [TensorProduct.add_tmul, map_add]; rfl
        map_smul' := fun a x => by
          have h := hι a 1 x y
          rw [one_smul] at h
          exact h })

omit [IsScalarTower k A M] [IsScalarTower k B N] in
theorem partialLeft_one (y : N) (x : M) :
    partialLeft ι hι y (show (extendScalars (leftRingHom k A B)).obj M from
      extendOne (leftRingHom k A B) M x) = ι (x ⊗ₜ y) := by
  show (partialLeft ι hι y).hom _ = _
  exact one_smul (A ⊗[k] B) _

/-- Maps out of an extension of scalars agree if they do on the elements `1 ⊗ x`. -/
theorem extend_hom_ext {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {M : ModuleCat.{u} R} {W : ModuleCat.{u} S} {g g' : (extendScalars f).obj M ⟶ W}
    (h : ∀ x : M, g (show (extendScalars f).obj M from extendOne f M x) =
      g' (show (extendScalars f).obj M from extendOne f M x)) : g = g' :=
  ((extendRestrictScalarsAdj f).homEquiv M W).injective <| by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact hom_ext (LinearMap.ext h)

/-- The map out of the tensor product of the extensions. -/
def unpair : (extendScalars (leftRingHom k A B)).obj M ⊗
    (extendScalars (rightRingHom k A B)).obj N ⟶ W :=
  let P := (extendScalars (leftRingHom k A B)).obj M
  let H : ModuleCat.{u} (A ⊗[k] B) := of (A ⊗[k] B) (P →ₗ[A ⊗[k] B] W)
  let g : N ⟶ (restrictScalars (rightRingHom k A B)).obj H :=
    ofHom (Y := (restrictScalars (rightRingHom k A B)).obj H)
      { toFun := fun y => show P →ₗ[A ⊗[k] B] W from (partialLeft ι hι y).hom
        map_add' := fun y y' => by
          refine congrArg Hom.hom (extend_hom_ext _ (W := W)
            (g' := partialLeft ι hι y + partialLeft ι hι y') fun x => ?_)
          show _ = partialLeft ι hι y _ + partialLeft ι hι y' _
          rw [partialLeft_one, partialLeft_one, partialLeft_one, TensorProduct.tmul_add, map_add]
        map_smul' := fun b y => by
          refine congrArg Hom.hom (extend_hom_ext _ (W := W)
            (g' := rightRingHom k A B b • partialLeft ι hι y) fun x => ?_)
          show _ = rightRingHom k A B b • partialLeft ι hι y _
          rw [partialLeft_one, partialLeft_one]
          have h := hι 1 b x y
          rw [one_smul] at h
          exact h }
  let G : (extendScalars (rightRingHom k A B)).obj N →ₗ[A ⊗[k] B] P →ₗ[A ⊗[k] B] W :=
    (((extendRestrictScalarsAdj (rightRingHom k A B)).homEquiv N H).symm g).hom
  ofHom (X := P ⊗ (extendScalars (rightRingHom k A B)).obj N) (TensorProduct.lift G.flip)

theorem unpair_pairOne (z : M ⊗[k] N) : unpair ι hι (pairOne (k := k) z) = ι z := by
  induction z using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero ι).symm)
  | add z z' hz hz' =>
    exact (congrArg _ (map_add _ _ _)).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans (map_add ι _ _).symm))
  | tmul x y =>
    refine Eq.trans ?_ (partialLeft_one ι hι y x)
    exact congr($(one_smul (A ⊗[k] B) (show ↑((extendScalars (leftRingHom k A B)).obj M) →ₗ[A ⊗[k] B]
      W from (partialLeft ι hι y).hom)) _)

include hι in
/-- Transporting the pairs gives a linear map. -/
theorem pairOne_symm_smul (r : A ⊗[k] B) (w : W) :
    pairOne (k := k) (ι.symm (r • w)) = r • pairOne (k := k) (ι.symm w) := by
  obtain ⟨z, rfl⟩ := ι.surjective w
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, smul_zero, map_zero]
    exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (smul_zero r)).symm
  | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
  | tmul x y =>
    induction r using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul, map_zero]
      exact (map_zero _).trans (zero_smul _ _).symm
    | add r r' hr hr' => simp only [add_smul, map_add, hr, hr']
    | tmul a b =>
      rw [← hι, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      exact pairOne_smul_tmul a b x y

/-- Maps out of the tensor product of the extensions agree if they do on the pairs. -/
theorem hom_ext_pairOne {X : ModuleCat.{u} (A ⊗[k] B)}
    {f g : (extendScalars (leftRingHom k A B)).obj M ⊗
      (extendScalars (rightRingHom k A B)).obj N ⟶ X}
    (h : ∀ z, f (pairOne (k := k) (M := M) (N := N) z) = g (pairOne (k := k) z)) : f = g := by
  let P := (extendScalars (leftRingHom k A B)).obj M
  let Q := (extendScalars (rightRingHom k A B)).obj N
  let f' : P →ₗ[A ⊗[k] B] Q →ₗ[A ⊗[k] B] X :=
    TensorProduct.curry (show P ⊗[A ⊗[k] B] Q →ₗ[A ⊗[k] B] X from f.hom)
  let g' : P →ₗ[A ⊗[k] B] Q →ₗ[A ⊗[k] B] X :=
    TensorProduct.curry (show P ⊗[A ⊗[k] B] Q →ₗ[A ⊗[k] B] X from g.hom)
  have h' : f' = g' := congrArg Hom.hom (extend_hom_ext _
    (W := of (A ⊗[k] B) (Q →ₗ[A ⊗[k] B] X)) (g := ofHom (X := P) f') (g' := ofHom (X := P) g')
    fun x => congrArg Hom.hom (extend_hom_ext _ (W := X)
      (g := ofHom (X := Q) (f' (show P from extendOne (leftRingHom k A B) M x)))
      (g' := ofHom (X := Q) (g' (show P from extendOne (leftRingHom k A B) M x)))
      fun y => h (x ⊗ₜ y)))
  exact hom_ext (TensorProduct.ext h')

/-- **The external tensor product** is the tensor product of the extensions of scalars. -/
def externalProductIso : W ≅ (extendScalars (leftRingHom k A B)).obj M ⊗
    (extendScalars (rightRingHom k A B)).obj N where
  hom := ofHom (Y := (extendScalars (leftRingHom k A B)).obj M ⊗
    (extendScalars (rightRingHom k A B)).obj N)
    { toFun := fun w => pairOne (k := k) (ι.symm w)
      map_add' := fun w w' => by rw [map_add, map_add]
      map_smul' := pairOne_symm_smul ι hι }
  inv := unpair ι hι
  hom_inv_id := hom_ext <| LinearMap.ext fun w =>
    (unpair_pairOne ι hι _).trans (ι.apply_symm_apply w)
  inv_hom_id := hom_ext_pairOne fun z =>
    congrArg (pairOne (k := k)) ((congrArg ι.symm (unpair_pairOne ι hι z)).trans
      (ι.symm_apply_apply z))

section Field

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

variable (k A B) in
/-- Over a field the second factor is flat. -/
theorem flat_rightRingHom : (rightRingHom k A B).Flat := by
  show @Module.Flat B (A ⊗[k] B) _ _ (rightRingHom k A B).toAlgebra.toModule
  let := (rightRingHom k A B).toAlgebra
  refine Module.Flat.of_linearEquiv (N := A ⊗[k] B) (M := B ⊗[k] A)
    ({ (TensorProduct.comm k A B).toAddEquiv with map_smul' := fun b x => ?_ } :
      (A ⊗[k] B) ≃ₗ[B] B ⊗[k] A)
  show TensorProduct.comm k A B (rightRingHom k A B b * x) = b • TensorProduct.comm k A B x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | tmul a c =>
    show TensorProduct.comm k A B (((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ c)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- Over a field the extension of a module from the second factor is flat over the first. -/
theorem flat_restrictScalars_extendScalars (N : ModuleCat.{u} B) [Module k N]
    [IsScalarTower k B N] :
    Module.Flat A ((restrictScalars (leftRingHom k A B)).obj
      ((extendScalars (rightRingHom k A B)).obj N)) := by
  let := (rightRingHom k A B).toAlgebra
  let P := (extendScalars (rightRingHom k A B)).obj N
  let u := extendOne (rightRingHom k A B) N
  let act (y : N) : A ⊗[k] B →ₗ[k] A ⊗[k] N :=
    TensorProduct.map LinearMap.id
      { toFun := fun b => b • y
        map_add' := fun b b' => add_smul b b' y
        map_smul' := fun c b => smul_assoc c b y }
  let g : (A ⊗[k] B) ⊗[B] N →+ A ⊗[k] N :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun y => act y t) fun y y' => by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add s s' hs hs' => simp only [map_add, hs, hs']; abel
          | tmul a b =>
            show a ⊗ₜ[k] (b • (y + y')) = a ⊗ₜ[k] (b • y) + a ⊗ₜ[k] (b • y')
            rw [smul_add, TensorProduct.tmul_add])
        fun t t' => AddMonoidHom.ext fun y => map_add (act y) t t')
      fun b t y => by
        show act y (rightRingHom k A B b * t) = act (b • y) t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' => rw [mul_add, map_add, map_add, hs, hs']
        | tmul a c =>
          show act y (((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] c)) = a ⊗ₜ[k] (c • b • y)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_smul, mul_comm c b]
          rfl
  let f : A ⊗[k] N →+ (A ⊗[k] B) ⊗[B] N :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun (a : A) => AddMonoidHom.mk'
          (fun (y : N) => ((a ⊗ₜ[k] (1 : B)) ⊗ₜ[B] y : (A ⊗[k] B) ⊗[B] N))
          fun y y' => TensorProduct.tmul_add _ _ _)
        fun a a' => AddMonoidHom.ext fun y => by
          show ((a + a') ⊗ₜ[k] (1 : B)) ⊗ₜ[B] y = _
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
          rfl)
      fun c a y => by
        show ((c • a) ⊗ₜ[k] (1 : B)) ⊗ₜ[B] y = (a ⊗ₜ[k] (1 : B)) ⊗ₜ[B] (c • y)
        rw [← IsScalarTower.algebraMap_smul B c y, ← TensorProduct.smul_tmul]
        refine congrArg (· ⊗ₜ[B] y) ?_
        show (c • a) ⊗ₜ[k] (1 : B) = ((1 : A) ⊗ₜ[k] algebraMap k B c) * (a ⊗ₜ[k] (1 : B))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
  refine Module.Flat.of_linearEquiv (M := A ⊗[k] N)
    ({ toFun := fun x => g (show (A ⊗[k] B) ⊗[B] N from x)
       invFun := fun z => show P from f z
       map_add' := fun x y => map_add g _ _
       map_smul' := fun a x => ?_
       left_inv := fun x => ?_
       right_inv := fun z => ?_ } :
      (restrictScalars (leftRingHom k A B)).obj P ≃ₗ[A] A ⊗[k] N)
  · change (A ⊗[k] B) ⊗[B] N at x
    show g (leftRingHom k A B a • x) = a • g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | tmul t y =>
      show act y (leftRingHom k A B a * t) = a • act y t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => rw [mul_add, map_add, map_add, hs, hs', smul_add]
      | tmul a' b =>
        show act y ((a ⊗ₜ[k] (1 : B)) * (a' ⊗ₜ[k] b)) = a • (a' ⊗ₜ[k] (b • y))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
        rfl
  · change (A ⊗[k] B) ⊗[B] N at x
    show f (g x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul t y =>
      show f (act y t) = t ⊗ₜ[B] y
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => rw [map_add, map_add, hs, hs', TensorProduct.add_tmul]
      | tmul a b =>
        show (a ⊗ₜ[k] (1 : B)) ⊗ₜ[B] (b • y) = (a ⊗ₜ[k] b) ⊗ₜ[B] y
        rw [← TensorProduct.smul_tmul]
        refine congrArg (· ⊗ₜ[B] y) ?_
        show ((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : B)) = a ⊗ₜ[k] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · show g (f z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a y =>
      show a ⊗ₜ[k] ((1 : B) • y) = a ⊗ₜ[k] y
      rw [one_smul]

end Field

end ModuleCat
