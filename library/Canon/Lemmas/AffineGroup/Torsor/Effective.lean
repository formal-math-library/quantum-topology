/-
Effective descent of affine torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.Torsor.Descent

/-!
# Effective descent of affine torsors

For an algebra `R'` over `R` a descent datum on an `R'`-algebra `A'` is a map
`θ : A' → R' ⊗[R] A'` that is counital and coassociative; in geometric terms the second
projection of an action of the relation `Spec R' ×_R Spec R'` on `Spec A'`.  When `R'` is
faithfully flat the algebra `A'` is the base change of `A = {a | θ a = 1 ⊗ a}`, and if `A'` is a
torsor and `θ` commutes with the action then `A` is a torsor over `R`.

* `Algebra.IsDescentDatum`, `Algebra.descended`: descent data and the descended algebra.
* `Algebra.IsDescentDatum.bijective_lift`: effectivity for algebras.
* `RightComodule.IsAlgebraCoaction.IsTorsor.exists_descended`: effectivity for torsors.
-/

noncomputable section

open Coalgebra TensorProduct

namespace Algebra

variable {R R' A' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
  [CommRing A'] [Algebra R A'] [Algebra R' A'] [IsScalarTower R R' A']

/-- A descent datum on an algebra over `R'` relative to `R`. -/
structure IsDescentDatum (θ : A' →ₐ[R'] R' ⊗[R] A') : Prop where
  /-- The counit law: the datum restricts to the identity on the diagonal. -/
  counit : ∀ a, TensorProduct.lift (Algebra.ofId R' A') (AlgHom.id R A')
    (fun _ _ ↦ Commute.all _ _) (θ a) = a
  /-- The cocycle condition. -/
  cocycle : ∀ a, TensorProduct.map (AlgHom.id R R') (θ.restrictScalars R) (θ a) =
    TensorProduct.map (AlgHom.id R R')
      (TensorProduct.includeRight : A' →ₐ[R] R' ⊗[R] A') (θ a)

/-- The algebra descended along a datum. -/
def descended (θ : A' →ₐ[R'] R' ⊗[R] A') : Subalgebra R A' :=
  AlgHom.equalizer (θ.restrictScalars R) TensorProduct.includeRight

/-- Membership in the descended algebra. -/
theorem mem_descended {θ : A' →ₐ[R'] R' ⊗[R] A'} {a : A'} :
    a ∈ descended θ ↔ θ a = 1 ⊗ₜ a :=
  Iff.rfl

/-- Descent of algebras is effective. -/
theorem IsDescentDatum.bijective_lift [Module.FaithfullyFlat R R'] {θ : A' →ₐ[R'] R' ⊗[R] A'}
    (hθ : IsDescentDatum θ) :
    Function.Bijective (TensorProduct.lift (S := R') (Algebra.ofId R' A') (descended θ).val
      fun _ _ ↦ Commute.all _ _ : R' ⊗[R] descended θ →ₐ[R'] A') := by
  set e := (TensorProduct.lift (S := R') (Algebra.ofId R' A') (descended θ).val
      fun _ _ ↦ Commute.all _ _ : R' ⊗[R] descended θ →ₐ[R'] A')
  let ν : R' ⊗[R] descended θ →ₐ[R'] R' ⊗[R] A' :=
    TensorProduct.map (AlgHom.id R' R') (descended θ).val
  have hθe : ∀ w, θ (e w) = ν w := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul r a =>
      have : θ (a : A') = 1 ⊗ₜ (a : A') := a.2
      simp [e, ν, this, Algebra.ofId_apply, ← Algebra.smul_def, smul_tmul']
  have hν : Function.Injective ν :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R')
      (descended θ).val.toLinearMap Subtype.val_injective
  refine ⟨fun u v huv ↦ hν (by rw [← hθe, ← hθe, huv]), fun a ↦ ?_⟩
  let f : A' →ₗ[R] R' ⊗[R] A' := (θ.restrictScalars R).toLinearMap
  let f' : A' →ₗ[R] R' ⊗[R] A' := (TensorProduct.includeRight : A' →ₐ[R] R' ⊗[R] A').toLinearMap
  have hmem : θ a ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor R R' f)
      (AlgebraTensorModule.lTensor R R' f') := hθ.cocycle a
  rw [Module.Flat.eqLocus_lTensor_eq] at hmem
  obtain ⟨z, hz⟩ := hmem
  let φ : LinearMap.eqLocus f f' →ₗ[R] descended θ :=
    LinearMap.codRestrict (Subalgebra.toSubmodule (descended θ))
      (LinearMap.eqLocus f f').subtype fun b ↦ b.2
  refine ⟨φ.lTensor R' z, ?_⟩
  have hz' : ν (φ.lTensor R' z) = θ a := by
    rw [← hz]
    show (descended θ).val.toLinearMap.lTensor R' (φ.lTensor R' z) = _
    rw [← LinearMap.lTensor_comp_apply]
    rfl
  have hcomp : ∀ w, TensorProduct.lift (Algebra.ofId R' A') (AlgHom.id R A')
      (fun _ _ ↦ Commute.all _ _) (ν w) = e w := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r b => simp [ν, e]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [← hcomp, hz', hθ.counit]

end Algebra

/-- Faithful flatness descends along faithfully flat algebras. -/
theorem Module.FaithfullyFlat.of_faithfullyFlat_tensorProduct (R S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.FaithfullyFlat S (S ⊗[R] M)] : Module.FaithfullyFlat R M := by
  have : Module.Flat R M := .of_flat_tensorProduct R _ S
  have : Module.FaithfullyFlat R (S ⊗[R] M) := .trans R S _
  refine Module.FaithfullyFlat.iff_flat_and_lTensor_faithful _ _ |>.2
    ⟨inferInstance, fun N _ _ hN ↦ ?_⟩
  refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
  have := Module.FaithfullyFlat.lTensor_nontrivial R (S ⊗[R] M) N
  exact not_subsingleton (TensorProduct R (S ⊗[R] M) N)
    (TensorProduct.assoc R S M N).subsingleton

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R R' A' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  [CommRing A'] [Algebra k A'] [Algebra R' A'] [IsScalarTower k R' A']
  [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower k R A']
  {P : RightComodule k H A'} {hP : P.IsAlgebraCoaction}

omit [Algebra k R] [IsScalarTower k R R'] [IsScalarTower k R A'] in
/-- A torsor over `R'` fixes every ring below `R'`. -/
theorem isInvariantOver_of_tower (h : hP.IsTorsor R') : P.IsInvariantOver R := fun r ↦ by
  rw [IsScalarTower.algebraMap_apply R R' A']
  exact h.isInvariantOver _

/-- The shear map of an algebra over `R` is bijective when it is so after a faithfully flat base
change. -/
theorem bijective_relShear_of_baseChange (h : hP.IsTorsor R') [Module.FaithfullyFlat R R']
    {B : Type*} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    {Q : RightComodule k H B} (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R)
    (e : R' ⊗[R] B ≃ₐ[R'] A') (v : B →ₐ[k] A') (hv : ∀ b, e (1 ⊗ₜ b) = v b)
    (hvQ : Q.IsEquivariant P v.toLinearMap) : Function.Bijective (hQ.relShear hQR) := by
  have he : ∀ r b, e (r ⊗ₜ b) = algebraMap R' A' r * v b := fun r b ↦ by
    rw [show (r ⊗ₜ b : R' ⊗[R] B) = r • (1 ⊗ₜ b) by simp [smul_tmul'], map_smul, hv, Algebra.smul_def]
  let eH : R' ⊗[R] (B ⊗[k] H) ≃ₗ[R] A' ⊗[k] H :=
    (TensorProduct.AlgebraTensorModule.assoc k R R R' B H).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (e.toLinearEquiv.restrictScalars R)
        (LinearEquiv.refl k H))
  have heH : ∀ (r : R') (z : B ⊗[k] H),
      eH (r ⊗ₜ z) = (algebraMap R' A' r ⊗ₜ[k] (1 : H)) * v.toLinearMap.rTensor H z := fun r z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [eH, he]
    | add z z' hz hz' => simp only [tmul_add, map_add, mul_add, hz, hz']
  let D : R' ⊗[R] (B ⊗[R] B) ≃ₗ[R'] (R' ⊗[R] B) ⊗[R'] (R' ⊗[R] B) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange R R' B B
  let c : (R' ⊗[R] B) ⊗[R'] (R' ⊗[R] B) ≃ₗ[R'] A' ⊗[R'] A' :=
    TensorProduct.congr e.toLinearEquiv e.toLinearEquiv
  let F : R' ⊗[R] (B ⊗[R] B) ≃ₗ[R'] A' ⊗[R'] A' := D.trans c
  have hF : ∀ r a b, F (r ⊗ₜ (a ⊗ₜ b)) = (algebraMap R' A' r * v a) ⊗ₜ[R'] v b := fun r a b ↦ by
    simp [F, D, c, he]
  let s := (hQ.relShear hQR).toLinearMap
  have hcomp : ∀ z, eH (s.lTensor R' z) = hP.relShear h.isInvariantOver (F z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul r w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, heH, hF, relShear_tmul]
        show _ * v.toLinearMap.rTensor H ((a ⊗ₜ[k] (1 : H)) * Q.coact b) = _
        rw [show P.coact (v b) = v.toLinearMap.rTensor H (Q.coact b) from (hvQ.apply b).symm]
        induction Q.coact b using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul x y => simp [mul_assoc]
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := R) (M := R') s).mp ?_
  refine (Function.Bijective.of_comp_iff' eH.bijective _).mp ?_
  rw [show (eH : _ → _) ∘ s.lTensor R' = hP.relShear h.isInvariantOver ∘ F from funext hcomp]
  exact h.bijective_relShear.comp F.bijective

/-- A torsor over a faithfully flat algebra `R'` with an equivariant descent datum is the base
change of a torsor over `R`. -/
theorem exists_descended (h : hP.IsTorsor R') [Module.FaithfullyFlat R R']
    {θ : A' →ₐ[R'] R' ⊗[R] A'} (hθ : Algebra.IsDescentDatum θ)
    (hequiv : P.IsEquivariant
      ((isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := R')).relTensor
        (fun _ ↦ rfl) hP (h.isInvariantOver_of_tower (R := R)))
      (θ.restrictScalars k).toLinearMap) :
    ∃ (Q : RightComodule k H (Algebra.descended θ)) (hQ : Q.IsAlgebraCoaction), hQ.IsTorsor R ∧
      Q.IsEquivariant P ((Algebra.descended θ).val.restrictScalars k).toLinearMap := by
  classical
  have hR : P.IsInvariantOver R := h.isInvariantOver_of_tower
  set B := Algebra.descended θ
  let v : B →ₗ[k] A' := (B.val.restrictScalars k).toLinearMap
  let d : A' →ₗ[k] R' ⊗[R] A' := (θ.restrictScalars k).toLinearMap -
    ((Algebra.TensorProduct.includeRight : A' →ₐ[R] R' ⊗[R] A').restrictScalars k).toLinearMap
  have hexact : Function.Exact v d := fun a ↦ by
    refine ⟨fun ha ↦ ⟨⟨a, Algebra.mem_descended.2 (sub_eq_zero.1 ha)⟩, rfl⟩, ?_⟩
    rintro ⟨b, rfl⟩
    exact sub_eq_zero.2 (Algebra.mem_descended.1 b.2)
  have hvinj : Function.Injective (v.rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap v Subtype.val_injective
  have hmem : ∀ b : B, P.coact (b : A') ∈ Set.range (v.rTensor H) := fun b ↦ by
    refine (Module.Flat.rTensor_exact H hexact _).1 ?_
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero, hequiv.apply]
    have hb : θ (b : A') = 1 ⊗ₜ (b : A') := b.2
    show _ = ((Algebra.TensorProduct.includeRight :
      A' →ₐ[R] R' ⊗[R] A').restrictScalars k).toLinearMap.rTensor H _
    rw [← relTensorAlgHom_one_tmul isAlgebraCoaction_trivialAlgebra (R := R) (fun _ ↦ rfl) hP hR]
    show (relTensor _ _ hP hR).coact (θ (b : A')) = _
    rw [hb]
    rfl
  choose ρ₀ hρ₀ using hmem
  let j : B ⊗[k] H →ₐ[R] A' ⊗[k] H :=
    Algebra.TensorProduct.map (R := k) (S := R) B.val (AlgHom.id k H)
  have hj : ∀ z, j z = v.rTensor H z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [j, v]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hjinj : Function.Injective j := by
    rw [show (j : B ⊗[k] H → A' ⊗[k] H) = v.rTensor H from funext hj]
    exact hvinj
  let ρ : B →ₐ[R] B ⊗[k] H :=
    { toFun := ρ₀
      map_one' := hjinj (by rw [map_one, hj, hρ₀]; simpa using hP.coact_one)
      map_mul' := fun b b' ↦ hjinj (by
        rw [map_mul, hj, hj, hj, hρ₀, hρ₀, hρ₀]
        exact hP.coact_mul b b')
      map_zero' := hjinj (by rw [map_zero, hj, hρ₀]; simp)
      map_add' := fun b b' ↦ hjinj (by
        rw [map_add, hj, hj, hj, hρ₀, hρ₀, hρ₀]
        exact map_add P.coact (b : A') b')
      commutes' := fun r ↦ hjinj (by rw [AlgHom.commutes, hj, hρ₀]; exact hR r) }
  have hρ : ∀ b, v.rTensor H (ρ b) = P.coact (b : A') := hρ₀
  let Q : RightComodule k H B := ofAlgHom (ρ.restrictScalars k)
    (LinearMap.ext fun b ↦ by
      have hassoc : ∀ z : (B ⊗[k] H) ⊗[k] H, v.rTensor (H ⊗[k] H) (TensorProduct.assoc k B H H z) =
          TensorProduct.assoc k A' H H ((v.rTensor H).rTensor H z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
          | tmul a e => simp
      refine Module.Flat.rTensor_preserves_injective_linearMap (M := H ⊗[k] H) v
        Subtype.val_injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hassoc,
        ← LinearMap.rTensor_comp_apply]
      rw [show v.rTensor H ∘ₗ (ρ.restrictScalars k).toLinearMap = P.coact ∘ₗ v from
        LinearMap.ext hρ, LinearMap.rTensor_comp_apply]
      show TensorProduct.assoc k A' H H (P.coact.rTensor H (v.rTensor H (ρ b))) = _
      rw [hρ, P.assoc_rTensor_coact, ← hρ, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
      rfl)
    (LinearMap.ext fun b ↦ Subtype.val_injective (by
      show v (TensorProduct.rid k B ((counit (R := k) (A := H)).lTensor B (ρ b))) = _
      rw [← rid_lTensor_rTensor, hρ, P.rid_lTensor_counit_coact]
      rfl))
  have hQ : Q.IsAlgebraCoaction := isAlgebraCoaction_ofAlgHom _ _
  have hQR : Q.IsInvariantOver R := fun r ↦ ρ.commutes r
  let e : R' ⊗[R] B ≃ₐ[R'] A' := AlgEquiv.ofBijective _ hθ.bijective_lift
  have he : ∀ r b, e (r ⊗ₜ b) = algebraMap R' A' r * (b : A') := fun r b ↦ by
    rw [AlgEquiv.ofBijective_apply, Algebra.TensorProduct.lift_tmul]
    rfl
  have := h.faithfullyFlat
  have : Module.FaithfullyFlat R' (R' ⊗[R] B) := .of_linearEquiv _ _ e.toLinearEquiv
  exact ⟨Q, hQ, ⟨hQR, .of_faithfullyFlat_tensorProduct R R' B,
    h.bijective_relShear_of_baseChange hQ hQR e (B.val.restrictScalars k)
      (fun b ↦ by rw [he, map_one, one_mul]; rfl) (LinearMap.ext hρ)⟩, LinearMap.ext hρ⟩

end RightComodule.IsAlgebraCoaction.IsTorsor
