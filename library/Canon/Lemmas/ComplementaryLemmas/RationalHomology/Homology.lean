/-
The rational homology of a complex abelian variety, with its Hodge structure, is determined by the
abelian variety.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.ExponentialMap

/-!
# `H₁` of a complex abelian variety

A homomorphism `f : A → B` of complex abelian varieties corresponds under the exponential maps to
exactly one linear map, its derivative at `0`. It maps the kernel `H₁(A, ℤ)` of the exponential map
of `A` to `H₁(B, ℤ)`, which makes `H₁(A, ℚ)` with its Hodge structure a functor on the isogeny
category.

* `ComplementaryLemmas.Homology.existsUnique_linearMap`: the derivative.
* `ComplementaryLemmas.Homology.comparison_injective`: `H₁(A, ℚ) → V_f A` is injective.
* `ComplementaryLemmas.Homology.existsUnique_hodgeStructureH1`: every exponential map of `A` has exactly
  one `HodgeStructureH1`.
* `ComplementaryLemmas.Homology.exists_linearEquiv`: two of them are isomorphic.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Homology

section Tangent

variable {A B C : Over (Spec (.of ℂ))} [GrpObj A] [GrpObj B] [GrpObj C]

/-- The tangent map at `0` of a homomorphism of group schemes. -/
def tangentMap (f : A ⟶ B) [IsMonHom f] : tangentSpace A →* tangentSpace B where
  toFun t := ⟨t.1 ≫ f, by
    change dualNumberPoint.closed ℂ ≫ t.1 ≫ f = 1
    rw [← Category.assoc, show dualNumberPoint.closed ℂ ≫ t.1 = 1 from t.2, MonObj.one_comp]⟩
  map_one' := Subtype.ext (MonObj.one_comp f)
  map_mul' s t := Subtype.ext (MonObj.mul_comp _ _ f)

/-- The tangent map is compatible with scalars. -/
theorem tangentMap_smul (f : A ⟶ B) [IsMonHom f] (c : ℂ) (t : tangentSpace A) :
    tangentMap f (c • t) = c • tangentMap f t :=
  Subtype.ext (Category.assoc _ _ _)

/-- The image of the exponential map under a homomorphism of group schemes is the exponential map
for the tangent map. -/
theorem isExponentialMap_comp [IsCommMonObj A] [IsCommMonObj B] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {d : V → tangentSpace A} {e : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ A)}
    (he : IsExponentialMap d e) (f : A ⟶ B) [IsMonHom f] :
    IsExponentialMap (fun v => tangentMap f (d v))
      ((MonoidHom.toAdditive (IsMonHom.monoidHom f (𝟙_ (Over (Spec (.of ℂ)))))).comp e) := by
  intro U g hU
  have hη : η[A].left ≫ f.left = η[B].left := congrArg (·.left) (IsMonHom.one_hom f)
  obtain ⟨D, hD, hD'⟩ := he (f.left.app U g) (by rwa [← hη] at hU)
  exact ⟨D, fun v => (hD v).trans
    (congrArg TrivSqZeroExt.snd (ExponentialMap.pointValue_comp _ _ g).symm),
    hD'.congr_of_eventuallyEq
      (.of_forall fun v => ExponentialMap.pointValue_comp _ _ g)⟩

end Tangent

section Derivative

variable {A B C : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A] [GrpObj B]
  [IsCommMonObj B] [IsAbelianVariety B] [GrpObj C] [IsCommMonObj C] [IsAbelianVariety C]
  (E : ExponentialUniformization A) (E' : ExponentialUniformization B)
  (E'' : ExponentialUniformization C)

/-- The derivative at `0` of a homomorphism of complex abelian varieties, a linear map of the spaces
on which the exponential maps are defined. -/
def derivative (f : A ⟶ B) [IsMonHom f] : E.Lie →ₗ[ℂ] E'.Lie where
  toFun v := E'.tangent.symm (.ofMul (tangentMap f (E.tangent v).toMul))
  map_add' v w := by
    rw [← map_add]
    congr 1
    rw [map_add, toMul_add, map_mul, ofMul_mul]
  map_smul' c v := by
    apply E'.tangent.injective
    apply Additive.toMul.injective
    rw [AddEquiv.apply_symm_apply, RingHom.id_apply, E'.tangent_smul, AddEquiv.apply_symm_apply,
      E.tangent_smul, toMul_ofMul, toMul_ofMul, tangentMap_smul]

/-- A homomorphism of complex abelian varieties corresponds to its derivative under the exponential
maps. -/
theorem exp_derivative (f : A ⟶ B) [IsMonHom f] (v : E.Lie) :
    (E'.exp (derivative E E' f v)).toMul = (E.exp v).toMul ≫ f := by
  have h := ExponentialMap.comp_linear E'.isExponentialMap
    (derivative E E' f).toContinuousLinearMap
  have h' : (fun v => (E'.tangent (derivative E E' f v)).toMul) =
      fun v => tangentMap f (E.tangent v).toMul :=
    funext fun v => congrArg Additive.toMul (E'.tangent.apply_symm_apply _)
  exact congrArg Additive.toMul (DFunLike.congr_fun (ExponentialMap.eq_of_isExponentialMap
    (h' ▸ h) (isExponentialMap_comp E.isExponentialMap f)) v)

/-- A vector all of whose fractions `v / n` go to `0` under the exponential map is `0`. -/
theorem eq_zero_of_forall_exp {v : E.Lie} (h : ∀ n : ℕ+, E.exp ((n : ℂ)⁻¹ • v) = 0) : v = 0 := by
  obtain ⟨⟨r, e, he, hL⟩, -⟩ := E.isFull
  let b := (Module.Basis.span (he.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hL)
  let w (n : ℕ+) : AddSubgroup.toIntSubmodule E.exp.ker := ⟨(n : ℂ)⁻¹ • v, h n⟩
  have hw (n : ℕ+) : (n : ℤ) • w n = w 1 := Subtype.ext (by
    change (n : ℤ) • ((n : ℂ)⁻¹ • v) = ((1 : ℕ+) : ℂ)⁻¹ • v
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.ne_zero), PNat.one_coe, Nat.cast_one, inv_one])
  have h1 : w 1 = 0 := b.repr.injective (Finsupp.ext fun j => by
    rw [map_zero, Finsupp.zero_apply]
    let n : ℕ+ := ⟨(b.repr (w 1) j).natAbs + 1, Nat.succ_pos _⟩
    refine Int.eq_zero_of_abs_lt_dvd (m := n) ⟨b.repr (w n) j, ?_⟩ ?_
    · rw [← hw n, map_smul, Finsupp.smul_apply, smul_eq_mul]
    · simp [n])
  have h2 := congrArg Subtype.val h1
  change ((1 : ℕ+) : ℂ)⁻¹ • v = 0 at h2
  rwa [PNat.one_coe, Nat.cast_one, inv_one, one_smul] at h2

/-- A linear map is the derivative of a homomorphism of complex abelian varieties if it corresponds
to it under the exponential maps. -/
theorem eq_derivative {f : A ⟶ B} [IsMonHom f] {α : E.Lie →ₗ[ℂ] E'.Lie}
    (h : ∀ v, (E'.exp (α v)).toMul = (E.exp v).toMul ≫ f) : α = derivative E E' f := by
  refine LinearMap.ext fun v => sub_eq_zero.1 (eq_zero_of_forall_exp E' fun n => ?_)
  rw [← LinearMap.sub_apply, ← map_smul, LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact Additive.toMul.injective ((h _).trans (exp_derivative E E' f _).symm)

/-- **A homomorphism of complex abelian varieties corresponds to exactly one linear map** under the
exponential maps. -/
theorem existsUnique_linearMap (f : A ⟶ B) [IsMonHom f] : ∃! α : E.Lie →ₗ[ℂ] E'.Lie,
    ∀ v, (E'.exp (α v)).toMul = (E.exp v).toMul ≫ f :=
  ⟨derivative E E' f, exp_derivative E E' f, fun _ h => eq_derivative E E' h⟩

/-- The derivative of the identity. -/
theorem derivative_id : derivative E E (𝟙 A) = LinearMap.id :=
  (eq_derivative E E fun _ => (Category.comp_id _).symm).symm

/-- The derivative of a composition. -/
theorem derivative_comp (f : A ⟶ B) (g : B ⟶ C) [IsMonHom f] [IsMonHom g] :
    derivative E E'' (f ≫ g) = derivative E' E'' g ∘ₗ derivative E E' f :=
  (eq_derivative E E'' fun v => by
    rw [LinearMap.comp_apply, exp_derivative, exp_derivative, Category.assoc]).symm

/-- The derivative of a sum. -/
theorem derivative_add (f g : HomGroup A B) :
    derivative E E' (f + g).hom = derivative E E' f.hom + derivative E E' g.hom :=
  (eq_derivative E E' fun v => by
    rw [LinearMap.add_apply, map_add, toMul_add, exp_derivative, exp_derivative]
    exact (MonObj.comp_mul _ _ _).symm).symm

/-- The map `H₁(A, ℤ) → H₁(B, ℤ)` of a homomorphism of complex abelian varieties: the restriction of
its derivative to the kernels of the exponential maps. -/
def latticeMap (f : A ⟶ B) [IsMonHom f] : E.torus.L →+ E'.torus.L where
  toFun v := ⟨derivative E E' f v.1, Additive.toMul.injective
    ((exp_derivative E E' f v.1).trans ((congrArg (fun x => Additive.toMul x ≫ f) v.2).trans
      (MonObj.one_comp f)))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' v w := Subtype.ext (map_add _ v.1 w.1)

/-- The map `latticeMap`, additive in the homomorphism. -/
def latticeHom : HomGroup A B →ₗ[ℤ] (E.torus.L →ₗ[ℤ] E'.torus.L) :=
  (AddMonoidHom.mk' (fun f : HomGroup A B => (latticeMap E E' f.hom).toIntLinearMap) fun f g =>
    LinearMap.ext fun v =>
      Subtype.ext (DFunLike.congr_fun (derivative_add E E' f g) v.1)).toIntLinearMap

/-- The map from `H₁(A, ℤ)` to the Tate module is natural. -/
theorem periodTateMap_latticeMap (f : A ⟶ B) [IsMonHom f] (v : E.torus.L) :
    periodTateMap E' (latticeMap E E' f v) = .ofMul (adelicTateModule.map
      (IsMonHom.monoidHom f (geometricPointOver ℂ)) (periodTateMap E v).toMul) := by
  have key (n : ℕ+) (w : E.Lie) : toUnit (geometricPointOver ℂ) ≫
      (E'.exp ((n : ℂ)⁻¹ • derivative E E' f w)).toMul =
        (toUnit _ ≫ (E.exp ((n : ℂ)⁻¹ • w)).toMul) ≫ f := by
    rw [← map_smul, exp_derivative, Category.assoc]
  exact congrArg Additive.ofMul (Subtype.ext (funext fun n => key n v.1))

omit [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A] in
/-- A complex point of the group is determined by the geometric point it gives. -/
theorem toUnit_comp_injective :
    Function.Injective fun x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A =>
      toUnit (geometricPointOver ℂ) ≫ x := by
  let s : 𝟙_ (Over (Spec (.of ℂ))) ⟶ geometricPointOver ℂ :=
    Over.homMk (Spec.map (CommRingCat.ofHom
      (IsAlgClosed.lift : AlgebraicClosure ℂ →ₐ[ℂ] ℂ).toRingHom)) (by
        change Spec.map _ ≫ Spec.map _ = 𝟙 _
        rw [← Spec.map_comp, ← Spec.map_id]
        exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
          (IsAlgClosed.lift : AlgebraicClosure ℂ →ₐ[ℂ] ℂ).comp_algebraMap)
  intro x y h
  have hs : s ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  rw [← Category.id_comp x, ← Category.id_comp y, ← hs, Category.assoc, Category.assoc]
  exact congrArg (s ≫ ·) h

/-- The map from `H₁(A, ℤ)` to the Tate module is injective. -/
theorem periodTateMap_injective : Function.Injective (periodTateMap E) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
  refine eq_zero_of_forall_exp E fun n => Additive.toMul.injective (toUnit_comp_injective ?_)
  exact (congrFun (congrArg Subtype.val (congrArg Additive.toMul hv)) n).trans
    (MonObj.comp_one _).symm

/-- The map `H₁(A, ℤ) → H₁(B, ℤ)` is a morphism of Hodge structures. -/
theorem latticeMap_mem_component (f : A ⟶ B) [IsMonHom f] (pq : ℤ × ℤ) {x : ℂ ⊗[ℤ] E.torus.L}
    (hx : x ∈ E.torus.hodgeStructureH1.component pq) :
    (latticeMap E E' f).toIntLinearMap.baseChange ℂ x ∈
      E'.torus.hodgeStructureH1.component pq := by
  let F := (latticeMap E E' f).toIntLinearMap.baseChange ℂ
  let α : E.torus.V →ₗ[ℂ] E'.torus.V := derivative E E' f
  have ha (y : ℂ ⊗[ℤ] E.torus.L) : E'.torus.L.subtype.liftBaseChange ℂ (F y) =
      α (E.torus.L.subtype.liftBaseChange ℂ y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul z v => exact (map_smul α z v.1).symm
  have hc (y : ℂ ⊗[ℤ] E.torus.L) : TensorProduct.complexConj ℤ E'.torus.L (F y) =
      F (TensorProduct.complexConj ℤ E.torus.L y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul z v => rfl
  simp only [ComplexTorus.hodgeStructureH1] at hx ⊢
  split_ifs at hx ⊢ with h1 h2
  · change E'.torus.L.subtype.liftBaseChange ℂ (TensorProduct.complexConj ℤ _ (F x)) = 0
    rw [hc, ha]
    exact (congrArg _ hx).trans (map_zero _)
  · exact (ha x).trans ((congrArg _ hx).trans (map_zero _))
  · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact zero_mem _

end Derivative

section Rational

variable {A B C : IsogenyCategory ℂ ℚ} (E : ExponentialUniformization A.toOver)
  (E' : ExponentialUniformization B.toOver) (E'' : ExponentialUniformization C.toOver)

/-- The map `H₁(A, ℚ) → H₁(B, ℚ)` of a morphism of the isogeny category. -/
def homologyMap : (A ⟶ B) →ₗ[ℚ] (ℚ ⊗[ℤ] E.torus.L →ₗ[ℚ] ℚ ⊗[ℤ] E'.torus.L) :=
  LinearMap.liftBaseChange ℚ (LinearMap.baseChangeHom ℤ ℚ _ _ ∘ₗ latticeHom E E')

/-- The value of `homologyMap` on pure tensors. -/
theorem homologyMap_tmul (r s : ℚ) (f : HomGroup A.toOver B.toOver) (v : E.torus.L) :
    homologyMap E E' (r ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver B.toOver) (s ⊗ₜ v) =
      (r * s) ⊗ₜ latticeMap E E' f.hom v :=
  rfl

/-- The identity acts as the identity. -/
theorem homologyMap_id : homologyMap E E (𝟙 A) = LinearMap.id := by
  refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
  refine (homologyMap_tmul E E 1 s (HomGroup.mk (𝟙 A.toOver)) v).trans ?_
  rw [_root_.one_mul, LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun (derivative_id E) v.1))

/-- The map of a composition. -/
theorem homologyMap_comp (u : A ⟶ B) (w : B ⟶ C) :
    homologyMap E E'' (u ≫ w) = homologyMap E' E'' w ∘ₗ homologyMap E E' u := by
  induction w using TensorProduct.induction_on with
  | zero => exact (congrArg _ Limits.comp_zero).trans (by rw [map_zero, map_zero,
      LinearMap.zero_comp])
  | add x y hx hy => exact (congrArg _ (Preadditive.comp_add A B C u x y)).trans (by
      rw [map_add, map_add, LinearMap.add_comp, hx, hy])
  | tmul s g =>
    induction u using TensorProduct.induction_on with
    | zero => exact (congrArg _ Limits.zero_comp).trans (by rw [map_zero, map_zero,
        LinearMap.comp_zero])
    | add x y hx hy => exact (congrArg _ (Preadditive.add_comp A B C x y _)).trans (by
        rw [map_add, map_add, LinearMap.comp_add, hx, hy])
    | tmul r f =>
      refine TensorProduct.AlgebraTensorModule.ext fun t v => ?_
      rw [LinearMap.comp_apply, homologyMap_tmul, homologyMap_tmul]
      refine (homologyMap_tmul E E'' (s * r) t (HomGroup.mk (f.hom ≫ g.hom)) v).trans ?_
      rw [_root_.mul_assoc]
      exact congrArg _ (Subtype.ext (DFunLike.congr_fun
        (derivative_comp E E' E'' f.hom g.hom) v.1))

/-- The comparison `H₁(A, ℚ) → V_f A` is natural for the isogeny category. -/
theorem comparison_homologyMap (u : A ⟶ B) (h : ℚ ⊗[ℤ] E.torus.L) :
    (periodTateMap E').toIntLinearMap.baseChange ℚ (homologyMap E E' u h) =
      IsogenyCategory.tateMap u ((periodTateMap E).toIntLinearMap.baseChange ℚ h) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy]
    exact (LinearMap.add_apply _ _ _).symm.trans (DFunLike.congr_fun
      (map_add IsogenyCategory.tateMap x y).symm _)
  | tmul r f =>
    induction h using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v =>
      rw [homologyMap_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact congrArg ((r * s) ⊗ₜ[ℤ] ·) (periodTateMap_latticeMap E E' f.hom v)

/-- The comparison `H₁(A, ℚ) → V_f A` is injective. -/
theorem comparison_injective :
    Function.Injective ((periodTateMap E).toIntLinearMap.baseChange ℚ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (periodTateMap_injective E)

/-- The map `H₁(A, ℚ) → H₁(B, ℚ)` is a morphism of Hodge structures. -/
theorem map_mem_component (u : A ⟶ B) (pq : ℤ × ℤ) {x : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] E.torus.L)}
    (hx : x ∈ (rationalHodgeStructure E.torus.hodgeStructureH1).component pq) :
    (homologyMap E E' u).baseChange ℂ x ∈
      (rationalHodgeStructure E'.torus.hodgeStructureH1).component pq := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.baseChange_zero]
    exact zero_mem _
  | add u w hu hw =>
    rw [map_add, LinearMap.baseChange_add]
    exact add_mem hu hw
  | tmul r f =>
    let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ E.torus.L
    let e' := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ E'.torus.L
    have he (y) : e' ((homologyMap E E' (r ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver B.toOver)).baseChange
        ℂ y) = (r : ℂ) • (latticeMap E E' f.hom).toIntLinearMap.baseChange ℂ (e y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | add y z hy hz => simp only [map_add, hy, hz, smul_add]
      | tmul z t =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
        | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz, smul_add]
        | tmul s v =>
          change ((r * s) • z) ⊗ₜ[ℤ] latticeMap E E' f.hom v =
            ((r : ℂ) * (s • z)) ⊗ₜ[ℤ] latticeMap E E' f.hom v
          rw [mul_smul, Rat.smul_def r]
    change e' _ ∈ E'.torus.hodgeStructureH1.component pq
    rw [he]
    exact Submodule.smul_mem _ _ (latticeMap_mem_component E E' f.hom pq hx)

/-- The action of `End⁰(A)` on `H₁(A, ℚ)`. -/
def endAction : End A →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] E.torus.L) :=
  AlgHom.ofLinearMap (homologyMap E E) (homologyMap_id E) fun u w => homologyMap_comp E E E w u

/-- The Hodge structure of `H₁(A, ℚ)` for a given exponential map. -/
def hodgeStructureH1 : A.HodgeStructureH1 where
  uniformization := E
  endAction := endAction E
  comparison_endAction := comparison_homologyMap E E
  map_component_endAction u pq _ hx := map_mem_component E E u pq hx

end Rational

section Uniqueness

variable {A : IsogenyCategory ℂ ℚ}

/-- The identity acts as the identity on `V_f A`. -/
theorem tateMap_id (x : rationalAdelicTateModule A.toOver) :
    IsogenyCategory.tateMap (𝟙 A) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul s y =>
    refine (congrArg (· ⊗ₜ[ℤ] _) (_root_.one_mul s)).trans (congrArg (s ⊗ₜ[ℤ] ·) ?_)
    refine Additive.toMul.injective (Subtype.ext (funext fun n => ?_))
    exact (Category.comp_id (y.toMul.1 n) : y.toMul.1 n ≫ 𝟙 A.toOver = y.toMul.1 n)

/-- The comparison `H₁(A, ℚ) → V_f A` is injective. -/
theorem injective_comparison (d : A.HodgeStructureH1) : Function.Injective d.comparison :=
  comparison_injective d.uniformization

/-- The action of `End⁰(A)` on `H₁(A, ℚ)` is the one given by the derivatives. -/
theorem endAction_apply (d : A.HodgeStructureH1) (u : End A) :
    d.endAction u = homologyMap d.uniformization d.uniformization u :=
  LinearMap.ext fun h => injective_comparison d ((d.comparison_endAction u h).trans
    (comparison_homologyMap d.uniformization d.uniformization u h).symm)

/-- Maps of `H₁` are compatible with the actions of the endomorphisms. -/
theorem homologyMap_endAction {B : IsogenyCategory ℂ ℚ} (d : A.HodgeStructureH1)
    (d' : B.HodgeStructureH1) {f : A ⟶ B} {u : End A} {v : End B} (h : u ≫ f = f ≫ v) (x : d.H1) :
    homologyMap d.uniformization d'.uniformization f (d.endAction u x) =
      d'.endAction v (homologyMap d.uniformization d'.uniformization f x) := by
  have h1 := homologyMap_comp d.uniformization d.uniformization d'.uniformization u f
  have h2 := homologyMap_comp d.uniformization d'.uniformization d'.uniformization f v
  rw [endAction_apply, endAction_apply, ← LinearMap.comp_apply, ← h1, h, h2, LinearMap.comp_apply]

/-- **`H₁(A, ℚ)` with its Hodge structure is determined by `A`, I**: for every exponential map of
`A` there is exactly one such datum. -/
theorem existsUnique_hodgeStructureH1 (E : ExponentialUniformization A.toOver) :
    ∃! d : A.HodgeStructureH1, d.uniformization = E := by
  refine ⟨hodgeStructureH1 E, rfl, fun d hd => ?_⟩
  subst hd
  obtain ⟨E, a, h, h'⟩ := d
  have ha : a = endAction E := AlgHom.ext fun u => endAction_apply ⟨E, a, h, h'⟩ u
  subst ha
  rfl

/-- **`H₁(A, ℚ)` with its Hodge structure is determined by `A`, II**: two such data are isomorphic,
compatibly with the maps to `V_f A`, the actions of `End⁰(A)` and the Hodge structures. -/
theorem exists_linearEquiv (d d' : A.HodgeStructureH1) :
    ∃ i : d.H1 ≃ₗ[ℚ] d'.H1, (∀ h, d'.comparison (i h) = d.comparison h) ∧
      (∀ u h, i (d.endAction u h) = d'.endAction u (i h)) ∧
      ∀ pq x, x ∈ d.hodge.component pq ↔ i.baseChange ℚ ℂ _ _ x ∈ d'.hodge.component pq := by
  let E := d.uniformization
  let E' := d'.uniformization
  have hE (E E' : ExponentialUniformization A.toOver) :
      homologyMap E' E (𝟙 A) ∘ₗ homologyMap E E' (𝟙 A) = LinearMap.id := by
    rw [← homologyMap_comp, Category.id_comp, homologyMap_id]
  let i : d.H1 ≃ₗ[ℚ] d'.H1 :=
    LinearEquiv.ofLinearMap (homologyMap E E' (𝟙 A)) (homologyMap E' E (𝟙 A)) (hE E' E) (hE E E')
  refine ⟨i, fun h => ?_, fun u h => ?_, fun pq x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (comparison_homologyMap E E' (𝟙 A) h).trans (tateMap_id _)
  · rw [endAction_apply, endAction_apply]
    change (homologyMap E E' (𝟙 A) ∘ₗ homologyMap E E u) h =
      (homologyMap E' E' u ∘ₗ homologyMap E E' (𝟙 A)) h
    rw [← homologyMap_comp, ← homologyMap_comp, Category.comp_id, Category.id_comp]
  · exact map_mem_component E E' (𝟙 A) pq hx
  · have h := map_mem_component E' E (𝟙 A) pq hx
    change (homologyMap E' E (𝟙 A)).baseChange ℂ ((homologyMap E E' (𝟙 A)).baseChange ℂ x) ∈ _ at h
    rwa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hE, LinearMap.baseChange_id] at h

end Uniqueness

end ComplementaryLemmas.Homology
