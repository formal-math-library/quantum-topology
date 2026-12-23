/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Spencer
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransferGrowth
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.RingTheory.Flat.Basic

/-!
# Direct image in coordinates of a resolved holonomic module

Let `T` be an `(E, D')`-bimodule that is flat over the functions of a frame `Φ'` of `D'`. Applying
`T ⊗_{D'} -` to the Spencer resolution of a bounded above complex of projective modules resolving
`M` gives the Koszul complex of the derivations on `T ⊗ M` over the functions, which so computes
`T ⊗^L M`. If `T` is the transfer module of a map in coordinates and `M` has growth the rank of
`Φ'`, its cohomology is holonomic over the frame of `E`.

## Main results

* `BalancedTensorProduct.leftTensor`: `T ⊗_D -` to the modules over a second ring.
* `DifferentialFrame.projective_inducedFunctor_obj`: induction keeps projective modules.
* `DifferentialFrame.hasCharDimLE_homology_leftTensor`: the direct image is holonomic.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace BalancedTensorProduct

variable (E D : Type u) [Ring E] [Ring D] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]

/-- The left action on a bimodule acts on the tensor product. -/
def leftAction (N : Type u) [AddCommGroup N] [Module D N] :
    E →+* AddMonoid.End (BalancedTensorProduct D T N) where
  toFun P := BalancedTensorProduct.map (DistribSMul.toLinearMap Dᵐᵒᵖ T P) LinearMap.id
  map_one' := addHom_ext fun t n => by simp; rfl
  map_mul' P Q := addHom_ext fun t n => by simp [mul_smul]; rfl
  map_zero' := addHom_ext fun t n => by simp; rfl
  map_add' P Q := addHom_ext fun t n => by simp [add_smul]; rfl

/-- The tensor product with a bimodule, as a module over the left ring. -/
def leftTensorObj (N : ModuleCat.{u} D) : ModuleCat.{u} E :=
  letI := Module.compHom (BalancedTensorProduct D T N) (leftAction E D T N)
  ModuleCat.of E (BalancedTensorProduct D T N)

/-- The tensor product with a bimodule as a functor to the modules over the left ring. -/
def leftTensor : ModuleCat.{u} D ⥤ ModuleCat.{u} E where
  obj N := leftTensorObj E D T N
  map {N N'} g :=
    letI := Module.compHom (BalancedTensorProduct D T N) (leftAction E D T N)
    letI := Module.compHom (BalancedTensorProduct D T N') (leftAction E D T N')
    ModuleCat.ofHom (X := BalancedTensorProduct D T N) (Y := BalancedTensorProduct D T N')
      { BalancedTensorProduct.map LinearMap.id g.hom with
        map_smul' := fun P z => DFunLike.congr_fun (addHom_ext
          (φ := (BalancedTensorProduct.map LinearMap.id g.hom).comp (leftAction E D T N P))
          (ψ := (leftAction E D T N' P).comp (BalancedTensorProduct.map LinearMap.id
              g.hom)) fun t n => by
            simp [leftAction]; rfl) z }
  map_id N := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun z => ?_)
    exact BalancedTensorProduct.map_id z
  map_comp {N N' N''} g g' := by
    refine ModuleCat.hom_ext (DFunLike.ext _ _ fun z => ?_)
    exact DFunLike.congr_fun (addHom_ext (φ := BalancedTensorProduct.map LinearMap.id (g ≫ g').hom)
      (ψ := (BalancedTensorProduct.map LinearMap.id g'.hom).comp
          (BalancedTensorProduct.map LinearMap.id g.hom)) fun t n => by simp) z

instance : (leftTensor E D T).Additive where
  map_add {N N' g g'} := ModuleCat.hom_ext <| LinearMap.ext fun z => by
    exact DFunLike.congr_fun (addHom_ext (φ := BalancedTensorProduct.map LinearMap.id (g + g').hom)
      (ψ := BalancedTensorProduct.map LinearMap.id g.hom + BalancedTensorProduct.map LinearMap.id
          g'.hom) fun t n => by simp) z

variable {E D T}

/-- An elementary tensor in the value of the functor. -/
def leftTmul {N : ModuleCat.{u} D} (t : T) (n : N) : (leftTensor E D T).obj N :=
  tmulHom D T N t n

@[simp]
theorem leftTensor_map_leftTmul {N N' : ModuleCat.{u} D} (g : N ⟶ N') (t : T) (n : N) :
    ((leftTensor E D T).map g).hom (leftTmul t n) = leftTmul t (g.hom n) :=
  rfl

theorem smul_leftTmul {N : ModuleCat.{u} D} (P : E) (t : T) (n : N) :
    P • leftTmul t n = (leftTmul (P • t) n : (leftTensor E D T).obj N) :=
  rfl

theorem leftTmul_smul {N : ModuleCat.{u} D} (Q : D) (t : T) (n : N) :
    (leftTmul (op Q • t) n : (leftTensor E D T).obj N) = leftTmul t (Q • n) :=
  tmulHom_balanced t Q n

/-- Linear maps out of the tensor product agree if they do on elementary tensors. -/
theorem leftTensor_hom_ext {N : ModuleCat.{u} D} {Z : ModuleCat.{u} E}
    {φ ψ : (leftTensor E D T).obj N ⟶ Z}
    (h : ∀ t n, φ.hom (leftTmul t n) = ψ.hom (leftTmul t n)) : φ = ψ :=
  ModuleCat.hom_ext <| LinearMap.ext fun z =>
    DFunLike.congr_fun (addHom_ext (φ := φ.hom.toAddMonoidHom) (ψ := ψ.hom.toAddMonoidHom) h) z

end BalancedTensorProduct

namespace DifferentialFrame

open BalancedTensorProduct

variable {R' D' : Type u} [CommRing R'] [Ring D'] {d : ℕ} (Φ' : DifferentialFrame R' D' d)

/-- A module projective over the operators is projective over the functions. -/
theorem projective_coeffModule (X : ModuleCat.{u} D') [Projective X] :
    letI := Φ'.coeffModule X
    Module.Projective R' X := by
  let := Φ'.coeffModule X
  let : Module R' D' := Module.compHom D' Φ'.coeff
  let b : Module.Basis (Fin d →₀ ℕ) R' D' := (MvPolynomial.basisMonomials (Fin d) R').map
    { Φ'.nf with
      map_smul' := fun r s => by
        change Φ'.nf (r • s) = Φ'.coeff r * Φ'.nf s
        rw [← MvPolynomial.C_mul', nf_C_mul] }
  have : Module.Free R' D' := Module.Free.of_basis b
  have : Module.Projective D' X := (IsProjective.iff_projective (R := D') X).2 inferInstance
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective D' X›
  let s' : X →ₗ[R'] (X →₀ D') :=
    { s with map_smul' := fun r x => (s.map_smul (Φ'.coeff r) x).trans (Finsupp.ext fun _ => rfl) }
  let p : (X →₀ D') →ₗ[R'] X :=
    { Finsupp.linearCombination D' (id : X → X) with
      map_smul' := fun r v => by
        change Finsupp.linearCombination D' id (r • v) =
          Φ'.coeff r • Finsupp.linearCombination D' id v
        rw [← map_smul]
        exact congrArg _ (Finsupp.ext fun _ => rfl) }
  exact Module.Projective.of_split s' p (LinearMap.ext fun x => LinearMap.congr_fun hs x)

/-- Induction of a module projective over the functions is projective. -/
theorem projective_inducedFunctor_obj (X : ModuleCat.{u} D') [Projective X] :
    Projective (Φ'.inducedFunctor.obj X) := by
  let := Φ'.coeffModule X
  have := Φ'.projective_coeffModule X
  refine ⟨fun {E₀ X₀} g f _ => ?_⟩
  let : Module R' E₀ := Φ'.coeffModule E₀
  let : Module R' X₀ := Φ'.coeffModule X₀
  let f' : E₀ →ₗ[R'] X₀ :=
    { f.hom with map_smul' := fun r m => f.hom.map_smul (Φ'.coeff r) m }
  let g' : X →ₗ[R'] X₀ :=
    { toFun := fun x => g.hom (Φ'.toRight 1 ⊗ₜ[R'] x)
      map_add' := fun x y => (congrArg g.hom (tmul_add _ x y)).trans (map_add g.hom _ _)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← smul_tmul, smul_toRight, one_mul]
        exact (congrArg g.hom (show Φ'.toRight (Φ'.coeff r) ⊗ₜ[R'] x =
          Φ'.coeff r • (Φ'.toRight 1 ⊗ₜ[R'] x) by
            rw [smul_tmul']
            exact congrArg (fun P => Φ'.toRight P ⊗ₜ[R'] x) (mul_one _).symm)).trans
          (g.hom.map_smul _ _) }
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f' g' 
    ((ModuleCat.epi_iff_surjective f).1 ‹_›)
  let L : Φ'.Induced X →ₗ[D'] E₀ :=
    { toFun := liftAddHom
        (AddMonoidHom.mk' (fun P => (DistribSMul.toAddMonoidHom E₀ (Φ'.toRight.symm P)).comp
            l.toAddMonoidHom)
          fun P Q => AddMonoidHom.ext fun x => add_smul (Φ'.toRight.symm P) _ (l x))
        (fun r P x => by
          change (Φ'.toRight.symm P * Φ'.coeff r) • l x = Φ'.toRight.symm P • l (r • x)
          rw [mul_smul, map_smul]
          rfl)
      map_add' := map_add _
      map_smul' := fun P z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul Q x => exact mul_smul P (Φ'.toRight.symm Q) (l x)
        | add a b ha hb =>
          simp only [RingHom.id_apply] at ha hb ⊢
          rw [smul_add, map_add, map_add, ha, hb, smul_add] }
  refine ⟨ModuleCat.ofHom L, ModuleCat.hom_ext <| LinearMap.ext fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul P x =>
    obtain ⟨P, rfl⟩ := Φ'.toRight.surjective P
    refine ((f.hom.map_smul P (l x)).trans ((congrArg (P • ·)
      (show f.hom (l x) = g.hom (Φ'.toRight 1 ⊗ₜ[R'] x) from LinearMap.congr_fun hl x)).trans
        ((g.hom.map_smul P _).symm.trans (congrArg g.hom ?_))))
    exact (smul_tmul' P (Φ'.toRight 1) x).trans
      (congrArg (fun Q => Φ'.toRight Q ⊗ₜ[R'] x) (mul_one P))
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)

/-- Iterated cones of bounded above complexes of projective modules are K-projective. -/
theorem isKProjective_iteratedCone {C : Type*} [Category C] [Abelian C] :
    ∀ (m : ℕ) {L : CochainComplex C ℤ} [L.IsKProjective] (f : Fin m → (L ⟶ L))
      (h : ∀ i j, f i ≫ f j = f j ≫ f i), (CochainComplex.iteratedCone m L f h).IsKProjective
  | 0, _, hL, _, _ => hL
  | m + 1, L, _, f, _ => by
    have : (CochainComplex.mappingCone (f 0)).IsKProjective := by
      rw [CochainComplex.isKProjective_iff_leftOrthogonal]
      exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
        (HomotopyCategory.mappingCone_triangleh_distinguished (f 0))
        (CochainComplex.IsKProjective.leftOrthogonal L)
        (CochainComplex.IsKProjective.leftOrthogonal L)
    exact isKProjective_iteratedCone m _ _

variable {E : Type u} [Ring E] (T : Type u) [AddCommGroup T] [Module E T] [Module D'ᵐᵒᵖ T]
  [SMulCommClass E D'ᵐᵒᵖ T] [Module R' T] [SMulCommClass R' E T]
  (hT : ∀ (r : R') (t : T), r • t = MulOpposite.op (Φ'.coeff r) • t)
  (X : ModuleCat.{u} D')

section AddEquiv

variable (Q : Type u) [AddCommGroup Q] [Module R' Q]

/-- The right action on the generators, out of `D' ⊗ Q`. -/
def inducedPairing : T →+ Φ'.Induced Q →+ T ⊗[R'] Q :=
  AddMonoidHom.mk'
    (fun t => liftAddHom
      (AddMonoidHom.mk'
        (fun P =>
          (TensorProduct.mk R' T Q (MulOpposite.op (Φ'.toRight.symm P) • t)).toAddMonoidHom)
        fun P P' => AddMonoidHom.ext fun x => by
          change (MulOpposite.op (Φ'.toRight.symm P + Φ'.toRight.symm P') • t) ⊗ₜ[R'] x = _
          rw [MulOpposite.op_add, add_smul, add_tmul]
          rfl)
      fun r P x => by
        change (MulOpposite.op (Φ'.toRight.symm P * Φ'.coeff r) • t) ⊗ₜ[R'] x =
          (MulOpposite.op (Φ'.toRight.symm P) • t) ⊗ₜ[R'] (r • x)
        rw [MulOpposite.op_mul, mul_smul, ← hT, smul_tmul])
    fun t t' => AddMonoidHom.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul P x =>
        change (MulOpposite.op (Φ'.toRight.symm P) • (t + t')) ⊗ₜ[R'] x =
          (MulOpposite.op (Φ'.toRight.symm P) • t) ⊗ₜ[R'] x +
            (MulOpposite.op (Φ'.toRight.symm P) • t') ⊗ₜ[R'] x
        rw [smul_add, add_tmul]
      | add a b ha hb =>
        simp only [map_add, AddMonoidHom.add_apply] at ha hb ⊢
        rw [ha, hb, add_add_add_comm]

theorem inducedPairing_tmul (t : T) (P : D') (x : Q) :
    inducedPairing Φ' T hT Q t (Φ'.toRight P ⊗ₜ[R'] x) =
      (MulOpposite.op P • t) ⊗ₜ[R'] x :=
  rfl

/-- The pairing is balanced. -/
theorem inducedPairing_smul (t : T) (P : D') (z : Φ'.Induced Q) :
    inducedPairing Φ' T hT Q (MulOpposite.op P • t) z =
      inducedPairing Φ' T hT Q t (P • z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, map_zero]
  | tmul P' x =>
    change (MulOpposite.op (Φ'.toRight.symm P') • MulOpposite.op P • t) ⊗ₜ[R'] x =
      (MulOpposite.op (P * Φ'.toRight.symm P') • t) ⊗ₜ[R'] x
    rw [smul_smul, ← MulOpposite.op_mul]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb]

/-- `T ⊗_{D'} (D' ⊗ Q) = T ⊗ Q` over the functions. -/
def balancedInducedEquiv : BalancedTensorProduct D' T (Φ'.Induced Q) ≃+ T ⊗[R'] Q :=
  AddMonoidHom.toAddEquiv
    (BalancedTensorProduct.lift (inducedPairing Φ' T hT Q) (inducedPairing_smul Φ' T hT Q))
    (liftAddHom
      (AddMonoidHom.mk' (fun t => (tmulHom D' T (Φ'.Induced Q) t).comp
        (TensorProduct.mk R' Φ'.RightModule Q (Φ'.toRight 1)).toAddMonoidHom)
        fun t t' => AddMonoidHom.ext fun x => by simp)
      fun r t x => by
        change tmulHom D' T (Φ'.Induced Q) (r • t) (Φ'.toRight 1 ⊗ₜ[R'] x) =
          tmulHom D' T (Φ'.Induced Q) t (Φ'.toRight 1 ⊗ₜ[R'] (r • x))
        rw [hT, tmulHom_balanced, ← smul_tmul, smul_tmul']
        refine congrArg (fun P => tmulHom D' T (Φ'.Induced Q) t (P ⊗ₜ[R'] x)) ?_
        exact congrArg Φ'.toRight ((mul_one _).trans (one_mul _).symm))
    (addHom_ext fun t w => by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | tmul P x =>
        change tmulHom D' T (Φ'.Induced Q) (MulOpposite.op (Φ'.toRight.symm P) • t)
          (Φ'.toRight 1 ⊗ₜ[R'] x) = tmulHom D' T (Φ'.Induced Q) t (P ⊗ₜ[R'] x)
        rw [tmulHom_balanced, smul_tmul']
        exact congrArg (fun P' => tmulHom D' T (Φ'.Induced Q) t (P' ⊗ₜ[R'] x))
          (congrArg Φ'.toRight (mul_one _))
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb])
    (AddMonoidHom.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul t x =>
        change (MulOpposite.op (1 : D') • t) ⊗ₜ[R'] x = t ⊗ₜ[R'] x
        rw [MulOpposite.op_one, one_smul]
      | add a b ha hb => rw [map_add, map_add, ha, hb])

end AddEquiv

/-- `T ⊗_{D'} (D' ⊗ X) = T ⊗ X` over the functions, linearly over the left ring. -/
def leftTensorInducedEquiv :
    letI := Φ'.coeffModule X
    (leftTensor E D' T).obj (Φ'.inducedFunctor.obj X) ≃ₗ[E] T ⊗[R'] X :=
  letI := Φ'.coeffModule X
  { toFun := balancedInducedEquiv Φ' T hT X
    invFun := (balancedInducedEquiv Φ' T hT X).symm
    left_inv := (balancedInducedEquiv Φ' T hT X).left_inv
    right_inv := (balancedInducedEquiv Φ' T hT X).right_inv
    map_add' := map_add (balancedInducedEquiv Φ' T hT X)
    map_smul' := fun P z => DFunLike.congr_fun (addHom_ext
      (φ := (balancedInducedEquiv Φ' T hT X).toAddMonoidHom.comp
        (leftAction E D' T (Φ'.Induced X) P))
      (ψ := (DistribSMul.toAddMonoidHom (T ⊗[R'] X) P).comp
        (balancedInducedEquiv Φ' T hT X).toAddMonoidHom) fun t w => by
        change inducedPairing Φ' T hT X (P • t) w = P • inducedPairing Φ' T hT X t w
        induction w using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, smul_zero]
        | tmul Q x =>
          change (MulOpposite.op (Φ'.toRight.symm Q) • P • t) ⊗ₜ[R'] x =
            P • ((MulOpposite.op (Φ'.toRight.symm Q) • t) ⊗ₜ[R'] x)
          rw [smul_tmul', smul_comm P (MulOpposite.op (Φ'.toRight.symm Q)) t]
        | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]) z }

@[simp]
theorem leftTensorInducedEquiv_leftTmul (t : T) (P : D') (x : X) :
    letI := Φ'.coeffModule X
    leftTensorInducedEquiv Φ' T hT X
        (leftTmul (E := E) (N := Φ'.inducedFunctor.obj X) t (Φ'.toRight P ⊗ₜ[R'] x)) =
      (MulOpposite.op P • t) ⊗ₜ[R'] x :=
  rfl

include hT in
/-- Tensoring an induced module with a bimodule flat over the functions is exact. -/
theorem preservesHomology_induced_leftTensor [Module.Flat R' T] :
    (Φ'.inducedFunctor ⋙ leftTensor E D' T).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  let := Φ'.coeffModule S.X₁
  let := Φ'.coeffModule S.X₂
  let := Φ'.coeffModule S.X₃
  let f : S.X₁ →ₗ[R'] S.X₂ := { S.f.hom with map_smul' := fun r x => S.f.hom.map_smul _ x }
  let g : S.X₂ →ₗ[R'] S.X₃ := { S.g.hom with map_smul' := fun r x => S.g.hom.map_smul _ x }
  have hnat : ∀ {A B : ModuleCat.{u} D'} (h : A ⟶ B),
      letI := Φ'.coeffModule A
      letI := Φ'.coeffModule B
      ∀ (h' : A →ₗ[R'] B), (∀ x, h' x = h.hom x) → ∀ z,
        leftTensorInducedEquiv Φ' T hT B 
            (((Φ'.inducedFunctor ⋙ leftTensor E D' T).map h).hom z) =
          h'.lTensor T (leftTensorInducedEquiv Φ' T hT A z) := by
    intro A B h
    let := Φ'.coeffModule A
    let := Φ'.coeffModule B
    intro h' hh z
    refine DFunLike.congr_fun (addHom_ext
      (φ := ((leftTensorInducedEquiv Φ' T hT B).toLinearMap.comp
        ((Φ'.inducedFunctor ⋙ leftTensor E D' T).map h).hom).toAddMonoidHom)
      (ψ := (h'.lTensor T).toAddMonoidHom.comp
        (leftTensorInducedEquiv Φ' T hT A).toLinearMap.toAddMonoidHom) fun t w => ?_) z
    change leftTensorInducedEquiv Φ' T hT B
        (((Φ'.inducedFunctor ⋙ leftTensor E D' T).map h).hom (leftTmul t w)) =
      h'.lTensor T (leftTensorInducedEquiv Φ' T hT A (leftTmul t w))
    change inducedPairing Φ' T hT B t ((Φ'.inducedFunctor.map h).hom w) =
      h'.lTensor T (inducedPairing Φ' T hT A t w)
    induction w using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg (inducedPairing Φ' T hT B t)
          (map_zero (Φ'.inducedFunctor.map h).hom)).trans
        (map_zero (inducedPairing Φ' T hT B t))).trans
          ((congrArg (h'.lTensor T) (map_zero (inducedPairing Φ' T hT A t))).trans
            (map_zero (h'.lTensor T))).symm
    | tmul P x =>
      change (MulOpposite.op (Φ'.toRight.symm P) • t) ⊗ₜ[R'] h.hom x =
        (MulOpposite.op (Φ'.toRight.symm P) • t) ⊗ₜ[R'] h' x
      rw [hh]
    | add a b ha hb =>
      exact (((congrArg _ (map_add (Φ'.inducedFunctor.map h).hom a b)).trans
        (map_add (inducedPairing Φ' T hT B t) _ _)).trans (congrArg₂ (· + ·) ha hb)).trans
        ((map_add (h'.lTensor T) _ _).symm.trans
          (congrArg _ (map_add (inducedPairing Φ' T hT A t) a b).symm))
  have hex : Function.Exact (f.lTensor T) (g.lTensor T) :=
    Module.Flat.lTensor_exact T (f := f) (g := g) hS
  intro z
  let z' : (Φ'.inducedFunctor ⋙ leftTensor E D' T).obj S.X₂ := z
  change ((Φ'.inducedFunctor ⋙ leftTensor E D' T).map S.g).hom z' = 0 ↔
    z' ∈ Set.range ((Φ'.inducedFunctor ⋙ leftTensor E D' T).map S.f).hom
  refine ((leftTensorInducedEquiv Φ' T hT S.X₃).map_eq_zero_iff.symm.trans
    ((Eq.congr_left (hnat S.g g (fun _ => rfl) z')).trans (hex _))).trans ?_
  refine ⟨fun ⟨w, hw⟩ => ⟨(leftTensorInducedEquiv Φ' T hT S.X₁).symm w, ?_⟩,
    fun ⟨w, hw⟩ => ?_⟩
  · refine (leftTensorInducedEquiv Φ' T hT S.X₂).injective
      ((hnat S.f f (fun _ => rfl) _).trans ?_)
    rw [LinearEquiv.apply_symm_apply, hw]
  · exact ⟨leftTensorInducedEquiv Φ' T hT S.X₁ w,
      ((hnat S.f f (fun _ => rfl) w).symm.trans (congrArg _ hw))⟩

section Resolution

open CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {A : Type*} [Category* A] [Abelian A] (U : C ⥤ C)
  [U.Additive] (G : C ⥤ A) [G.Additive]

/-- Let the iterated cone of commuting endomorphisms of a functor `U`, taken at a complex `P` of
projective objects, resolve `P`, and let `P` resolve `M`. If `G` after `U` is exact, then `G` takes
`P` to a complex with the homology of the Koszul complex of the endomorphisms at `M`. -/
theorem nonempty_homology_iso_koszulComplex (hF : (U ⋙ G).PreservesHomology) {d : ℕ}
    (σ : Fin d → (U ⟶ U)) (P : CochainComplex C ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ q, Projective (P.X q)] (hU : ∀ q, Projective (U.obj (P.X q)))
    (s : Fin d → ((U.mapHomologicalComplex _).obj P ⟶ (U.mapHomologicalComplex _).obj P))
    (hs : ∀ i, s i = (NatTrans.mapHomologicalComplex (σ i) _).app P)
    (hc : ∀ i j, s i ≫ s j = s j ≫ s i) (aug : iteratedCone d _ s hc ⟶ P) (haug : QuasiIso aug)
    {M : C} (ε : P ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) [QuasiIso ε]
    (f : Fin d → (G.obj (U.obj M) ⟶ G.obj (U.obj M))) (hf : ∀ i, f i = G.map ((σ i).app M))
    (hfc : ∀ i j, f i ≫ f j = f j ≫ f i) (p : ℤ) :
    Nonempty (((G.mapHomologicalComplex _).obj P).homology p ≅
      (koszulComplex d f hfc).homology p) := by
  let F := U ⋙ G
  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : F.PreservesHomology := hF
  -- the resolution of `P` stays one after applying `G`
  have : P.IsKProjective := isKProjective_of_projective P b
  have : ∀ q, Projective (((U.mapHomologicalComplex _).obj P).X q) := hU
  have : IsKProjective ((U.mapHomologicalComplex _).obj P) :=
    isKProjective_of_projective ((U.mapHomologicalComplex _).obj P) b
  have := isKProjective_iteratedCone d s hc
  obtain ⟨h, hh⟩ := (IsKProjective.quasiIso_iff aug).1 haug
  have h₁ : QuasiIso (Gc.map aug) := by
    rw [← hh]
    exact (G.mapHomotopyEquiv h).quasiIso_hom
  let c := iteratedConeMapIso G d s hc
  -- and maps to the Koszul complex by a quasi-isomorphism
  let e := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M
  let ε' : Gc.obj ((U.mapHomologicalComplex _).obj P) ⟶
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj (F.obj M) :=
    Fc.map ε ≫ e.hom
  have hε' : QuasiIso ε' := inferInstanceAs (QuasiIso (Fc.map ε ≫ e.hom))
  have hnat : ∀ i, Gc.map (s i) ≫ ε' = ε' ≫ endInDegreeZero f i := fun i => by
    let ν : F ⟶ F := Functor.whiskerRight (σ i) G
    let νc := NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)
    have h₁ : νc.app _ ≫ e.hom = e.hom ≫
        (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map (ν.app M) := by
      refine HomologicalComplex.to_single_hom_ext ?_
      simp [νc, e, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self]
      refine ((NatTrans.naturality_assoc ν
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom _).symm.trans ?_).trans
        (Category.assoc _ _ _).symm
      exact congrArg (F.map _ ≫ ·) (Iso.inv_hom_id_assoc
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj M)) _).symm
    have h₂ : νc.app P ≫ Fc.map ε = Fc.map ε ≫ νc.app _ := (νc.naturality ε).symm
    rw [hs, endInDegreeZero, hf]
    change νc.app P ≫ Fc.map ε ≫ e.hom = (Fc.map ε ≫ e.hom) ≫ _
    rw [reassoc_of% h₂, h₁, Category.assoc]
    rfl
  let q := iteratedConeMap d _ _
    (fun i j => by simp only [← Functor.map_comp, hc])
    (fun i j => by simp only [endInDegreeZero, ← Functor.map_comp, hfc]) ε' hnat
  have : QuasiIso q := quasiIso_iteratedConeMap d _ _ _ _ ε' hnat hε'
  have hq : IsIso (HomologicalComplex.homologyMap q p) :=
    (quasiIsoAt_iff_isIso_homologyMap q p).1 inferInstance
  exact ⟨(asIso (HomologicalComplex.homologyMap (Gc.map aug) p)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ p).mapIso c ≪≫
    @asIso _ _ _ _ (HomologicalComplex.homologyMap q p) hq⟩

end Resolution

section Spencer

variable {Φ' T}

variable (E) in
/-- A Spencer endomorphism, tensored with the bimodule. -/
def spencerLeftTensor (i : Fin d) :
    Φ'.inducedFunctor ⋙ leftTensor E D' T ⟶ Φ'.inducedFunctor ⋙ leftTensor E D' T :=
  Functor.whiskerRight (Φ'.spencerNat i) (leftTensor E D' T)

omit [Module R' T] [SMulCommClass R' E T] in
theorem spencerLeftTensor_comm (i j : Fin d) (M : ModuleCat.{u} D') :
    (spencerLeftTensor E (Φ' := Φ') (T := T) i).app M ≫ (spencerLeftTensor E j).app M =
      (spencerLeftTensor E (Φ' := Φ') (T := T) j).app M ≫ (spencerLeftTensor E i).app M := by
  let := Φ'.coeffModule M
  refine ((leftTensor E D' T).map_comp _ _).symm.trans
    (Eq.trans ?_ ((leftTensor E D' T).map_comp _ _))
  exact congrArg (leftTensor E D' T).map
    (ModuleCat.hom_ext (Φ'.spencerEnd_comm M (Φ'.coeffModule_smul M) j i))

include hT in
/-- **`T ⊗_{D'} P` computes the Koszul complex of the Spencer endomorphisms on `T ⊗ M`.** -/
theorem nonempty_homology_leftTensor_iso_koszulComplex [Module.Flat R' T]
    (P : CochainComplex (ModuleCat.{u} D') ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ p, Projective (P.X p)] {M : ModuleCat.{u} D'}
    (ε : P ⟶ (HomologicalComplex.single (ModuleCat.{u} D') (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso ε] (p : ℤ) :
    Nonempty ((((leftTensor E D' T).mapHomologicalComplex _).obj P).homology p ≅
      (CochainComplex.koszulComplex d (fun i => (spencerLeftTensor E (Φ' := Φ') i).app M)
        fun i j => spencerLeftTensor_comm (E := E) (T := T) i j M).homology p) :=
  nonempty_homology_iso_koszulComplex Φ'.inducedFunctor (leftTensor E D' T)
    (preservesHomology_induced_leftTensor Φ' T hT) Φ'.spencerNat P b
    (fun q => Φ'.projective_inducedFunctor_obj (P.X q)) (Φ'.spencerMap P) (fun _ => rfl)
    (Φ'.spencerMap_comm P) (Φ'.spencerAug P) (Φ'.quasiIso_spencerAug P) ε _ (fun _ => rfl) _ p

end Spencer

attribute [local instance] SMulCommClass.symm

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra k E] {n : ℕ}
  [Algebra k R'] [Algebra k D'] (Φ : DifferentialFrame R E n) {σ σ' : Type*} [Finite σ]
  {g : σ → R} {g' : σ' → R'}

include hT in
/-- **The direct image is holonomic.** For a bounded above projective resolution `P` of a module
`M` of growth the rank of `Φ'`, the cohomology of `T ⊗ P` has characteristic variety of dimension
at most the rank of `Φ`. -/
theorem hasCharDimLE_homology_leftTensor [Module.Flat R' T]
    (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k E c) (x : Fin n → R)
    (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hk' : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c) (x' : Fin d → R')
    (hx' : ∀ i j, Φ'.der i (x' j) = if i = j then 1 else 0)
    (hg' : Algebra.adjoin k (Set.range g') = ⊤)
    (φ : R →+* R') (hφ : ∀ c, φ (algebraMap k R c) = algebraMap k R' c)
    (e : T) (he : ∀ r, Φ.coeff r • e = φ r • e)
    (hspan : Submodule.span R' (Set.range fun a => Φ.opMonomial a • e) = ⊤)
    (a : Fin d → Fin n → R')
    (hθe : ∀ i, MulOpposite.op (Φ'.op i) • e = ∑ l, a i l • (Φ.op l • e))
    (P : CochainComplex (ModuleCat.{u} D') ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ p, Projective (P.X p)] {M : ModuleCat.{u} D'}
    (ε : P ⟶ (HomologicalComplex.single (ModuleCat.{u} D') (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso ε] [Module k M] [IsScalarTower k D' M] (hM : Φ'.HasGrowth k g' M d) (p : ℤ) :
    Φ.HasCharDimLE
      ((((leftTensor E D' T).mapHomologicalComplex _).obj P).homology p : ModuleCat.{u} E) n := by
  let := Φ'.coeffModule M
  let := Module.compHom (T ⊗[R'] M) (algebraMap k E)
  have : IsScalarTower k E (T ⊗[R'] M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hθ : ∀ i (r : R') (t : T),
      DistribSMul.toLinearMap E T (MulOpposite.op (Φ'.op i)) (r • t) =
        r • DistribSMul.toLinearMap E T (MulOpposite.op (Φ'.op i)) t - Φ'.der i r • t :=
    fun i r t => by
      simp only [DistribSMul.toLinearMap_apply, hT, smul_smul, ← MulOpposite.op_mul, Φ'.op_coeff,
        MulOpposite.op_add, add_smul, add_sub_cancel_right]
  let X : Fin d → (T ⊗[R'] M →ₗ[E] T ⊗[R'] M) := fun i => -(x' i) • LinearMap.id
  have hX : ∀ i t m, X i (t ⊗ₜ[R'] m) = t ⊗ₜ[R'] (-(x' i) • m) := fun i t m => by
    change (-(x' i)) • (t ⊗ₜ[R'] m) = _
    rw [tmul_smul]
  let S : Fin d → (T ⊗[R'] M →ₗ[E] T ⊗[R'] M) := fun i =>
    -transferDerivation Φ' (Φ'.coeffModule_smul M) i _ (hθ i)
  have hS : ∀ i t m, S i (t ⊗ₜ[R'] m) =
      (MulOpposite.op (Φ'.op i) • t) ⊗ₜ[R'] m - t ⊗ₜ[R'] (Φ'.op i • m) := fun i t m => by
      simp only [S, LinearMap.neg_apply, transferDerivation_tmul, neg_sub,
        DistribSMul.toLinearMap_apply]
  have hgrowth : Φ.HasFibreGrowth k g X S := by
    obtain ⟨F, c, hF, hFX, hFS, hc⟩ :=
      hasFibreGrowth_transfer Φ Φ' (Φ'.coeffModule_smul M) g g'
      hk hg hk' hg' hM φ hφ e he hspan _ hθ a hθe (fun i => -x' i) X hX
    exact ⟨F, c, hF, hFX, fun l j m hm => neg_mem (hFS l j m hm), hc⟩
  have hSS : ∀ i j z, S i (S j z) = S j (S i z) := fun i j z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      simp only [hS, map_sub, smul_smul, ← MulOpposite.op_mul, (Φ'.op_commute i j).eq]
      abel
    | add y z hy hz => simp only [map_add, hy, hz]
  have hSX : ∀ i j z, S i (X j z) = X j (S i z) + if i = j then z else 0 := fun i j z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      have hmul : Φ'.op i • (-x' j) • m =
          (-x' j) • Φ'.op i • m + -(if i = j then (1 : R') else 0) • m := by
        rw [← Φ'.coeffModule_smul M, smul_smul, Φ'.op_coeff, add_smul, mul_smul, 
          map_neg (Φ'.der i), hx']
        rfl
      simp only [hS, hX, map_sub, hmul, tmul_add]
      split_ifs <;>
        simp only [neg_smul, one_smul, neg_zero, zero_smul, tmul_neg, tmul_zero, add_zero]
      abel
    | add y z hy hz =>
      simp only [map_add, hy, hz]
      split_ifs <;> abel
  have hc : ∀ i j, ModuleCat.ofHom (S i) ≫ ModuleCat.ofHom (S j) =
      ModuleCat.ofHom (S j) ≫ ModuleCat.ofHom (S i) := fun i j =>
    ModuleCat.hom_ext (LinearMap.ext fun z => (hSS i j z).symm)
  have hH := hasCharDimLE_homology_koszulComplex hk x hx hg (X := X) (T := S) hSS hSX hgrowth hc p
  obtain ⟨i₁⟩ := nonempty_homology_leftTensor_iso_koszulComplex (E := E) hT P b ε p
  let e₂ := (leftTensorInducedEquiv Φ' T hT M (E := E)).toModuleIso
  let i₂ := CochainComplex.iteratedConeIso d
    (CochainComplex.endInDegreeZero fun i => (spencerLeftTensor E (Φ' := Φ') (T := T) i).app M)
    (CochainComplex.endInDegreeZero fun i => ModuleCat.ofHom (S i))
    (fun i j => by simp only [CochainComplex.endInDegreeZero, ← Functor.map_comp,
      spencerLeftTensor_comm])
    (fun i j => by simp only [CochainComplex.endInDegreeZero, ← Functor.map_comp, hc])
    ((HomologicalComplex.single (ModuleCat.{u} E) (ComplexShape.up ℤ) 0).mapIso e₂)
    fun i => by
      have h : (spencerLeftTensor E (Φ' := Φ') i).app M ≫ e₂.hom =
          e₂.hom ≫ ModuleCat.ofHom (S i) :=
        leftTensor_hom_ext fun t w => by
          change inducedPairing Φ' T hT M t (Φ'.spencerEnd M (Φ'.coeffModule_smul M) i w) =
            S i (inducedPairing Φ' T hT M t w)
          induction w using TensorProduct.induction_on with
          | zero => rw [map_zero, map_zero, map_zero]
          | tmul Q m =>
            obtain ⟨Q, rfl⟩ := Φ'.toRight.surjective Q
            rw [spencerEnd_tmul, map_sub, inducedPairing_tmul, inducedPairing_tmul,
              inducedPairing_tmul, hS, smul_smul, ← MulOpposite.op_mul]
          | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      simp only [CochainComplex.endInDegreeZero, Functor.mapIso_hom, ← Functor.map_comp, h]
  let i₃ := (i₁ ≪≫ (HomologicalComplex.homologyFunctor (ModuleCat.{u} E)
    (ComplexShape.up ℤ) p).mapIso i₂).symm.toLinearEquiv
  exact hH.of_surjective i₃.toLinearMap i₃.surjective

end DifferentialFrame
