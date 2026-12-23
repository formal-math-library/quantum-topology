/-
Push-forwards of field theories along a functor with a normal form are field theories.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.NormalForm
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Retract
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer

/-!
# Splitting of push-forwards

Over a field, if a fully faithful functor has a normal form then the push-forward of every field
theory is a field theory: filtered by weight, its comparison map is a sum of retracts of the
comparison maps of the theory.

* `isHSplit_inducedModule`, `hasUnitHomology_inducedModule`.
-/

universe u

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open DerivedExtension.GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {s : Splitting f} (N : NormalForm s)
  (M : LeftModule.{u, u, u, u} R A)

section Pair

variable {b b' : B} (i : N.Index b) (i' : N.Index b')

/-- The sign `(-1) ^ (|x| n')` that moves an element past the second generator. -/
def pairSign : M.obj (N.base i) →ₗ[R] M.obj (N.base i) :=
  (ofFamily M.toComplexFamily (N.base i)).scale fun q => koszul R (q * N.genDeg i')

theorem pairSign_of_mem {q : ℤ} {x : M.obj (N.base i)} (hx : x ∈ M.deg _ q) :
    pairSign N M i i' x = koszul R (q * N.genDeg i') • x :=
  (ofFamily M.toComplexFamily (N.base i)).scale_apply _ hx

theorem pairSign_pairSign (x : M.obj (N.base i)) :
    pairSign N M i i' (pairSign N M i i' x) = x := by
  refine (ofFamily M.toComplexFamily (N.base i)).induction
    (P := fun x => pairSign N M i i' (pairSign N M i i' x) = x) (by simp) (fun {q x} hx => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb]) x
  rw [pairSign_of_mem N M i i' hx, map_smul, pairSign_of_mem N M i i' hx, smul_smul, koszul_self,
    one_smul]

/-- The differential of the pair of values, with the degrees of the generators. -/
def pairD : M.obj (N.base i) ⊗[R] M.obj (N.base i') →ₗ[R]
    M.obj (N.base i) ⊗[R] M.obj (N.base i') :=
  koszul R (N.genDeg i) • (TensorProduct.map (M.d (N.base i)) LinearMap.id +
    koszul R (N.genDeg i') •
      TensorProduct.map (degreeSign M.toComplexFamily (N.base i)) (M.d (N.base i')))

theorem pairD_tmul {q : ℤ} {x : M.obj (N.base i)} (hx : x ∈ M.deg _ q)
    (y : M.obj (N.base i')) :
    pairD N M i i' (x ⊗ₜ y) = koszul R (N.genDeg i) • (M.d _ x ⊗ₜ y +
      (koszul R (N.genDeg i') * koszul R q) • (x ⊗ₜ M.d _ y)) := by
  simp [pairD, degreeSign_apply M.toComplexFamily hx, negOnePow_smul (R := R),
    TensorProduct.smul_tmul', smul_smul, mul_assoc]

/-- The comparison of a pair of values with the value at the pair. -/
def pairMap : M.obj (N.base i) ⊗[R] M.obj (N.base i') →ₗ[R]
    M.obj (N.base (N.pair b b' (i, i'))) :=
  M.act (N.relabel i i').hom ∘ₗ M.μ _ _ ∘ₗ TensorProduct.map (pairSign N M i i') LinearMap.id

theorem pairMap_tmul {q : ℤ} {x : M.obj (N.base i)} (hx : x ∈ M.deg _ q)
    (y : M.obj (N.base i')) :
    pairMap N M i i' (x ⊗ₜ y) =
      koszul R (q * N.genDeg i') • M.act (N.relabel i i').hom (M.μ _ _ (x ⊗ₜ y)) := by
  rw [pairMap, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    pairSign_of_mem N M i i' hx, LinearMap.id_apply, ← TensorProduct.smul_tmul', map_smul,
    map_smul]

theorem isHomologyIso_pairMap (hM : IsHSplit M) :
    IsHomologyIso (pairD N M i i')
      (koszul R (N.genDeg (N.pair b b' (i, i'))) • M.d _) (pairMap N M i i') := by
  let θ := TensorProduct.map (pairSign N M i i') (LinearMap.id : M.obj (N.base i') →ₗ[R] _)
  have hθ : ∀ t, θ (θ t) = t := fun t => LinearMap.congr_fun (TensorProduct.ext' fun x y => by
    simp [θ, pairSign_pairSign] : θ ∘ₗ θ = LinearMap.id) t
  let c : Rˣ := ⟨koszul R (N.genDeg i + N.genDeg i'), koszul R (N.genDeg i + N.genDeg i'),
    koszul_self _, koszul_self _⟩
  have h₁ : IsHomologyIso (pairD N M i i')
      ((c : R) • tensorD M.toComplexFamily M.toComplexFamily _ _) θ := by
    refine IsHomologyIso.of_bijective ?_
      (Function.bijective_iff_has_inverse.2 ⟨θ, hθ, hθ⟩)
    refine LinearMap.ext fun t => tensor_induction (ofFamily M.toComplexFamily (N.base i))
      (ofFamily M.toComplexFamily (N.base i'))
      (P := fun t => (θ ∘ₗ pairD N M i i') t =
        (((c : R) • tensorD M.toComplexFamily M.toComplexFamily _ _) ∘ₗ θ) t) (by simp)
      (fun {q r x y} hx _ => ?_) (fun a b ha hb => by simp only [map_add, ha, hb]) t
    simp only [θ, LinearMap.comp_apply, LinearMap.smul_apply, pairD_tmul N M i i' hx,
      map_smul, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      pairSign_of_mem N M i i' hx, pairSign_of_mem N M i i' (M.d_mem hx),
      ← TensorProduct.smul_tmul', tensorD_tmul M.toComplexFamily M.toComplexFamily hx,
      negOnePow_smul (R := R), smul_add, smul_smul, c, ← koszul_add]
    congr 2 <;> exact koszul_congr (by
      simp only [Int.even_sub, Int.even_add, Int.even_mul, Int.not_even_one, iff_false]
      tauto)
  have h₂ : IsHomologyIso (tensorD M.toComplexFamily M.toComplexFamily _ _)
      (M.d (N.base (N.pair b b' (i, i'))))
      (M.act (N.relabel i i').hom ∘ₗ M.μ (N.base i) (N.base i')) := by
    refine (hM _ _).comp (IsHomologyIso.of_bijective
      (LinearMap.ext fun x => (act_d M (N.relabel_mem i i') x).symm) ?_)
    refine Function.bijective_iff_has_inverse.2 ⟨M.act (N.relabel i i').inv,
      fun x => ?_, fun x => ?_⟩
    · rw [← M.act_comp, Iso.hom_inv_id, M.act_id]
    · rw [← M.act_comp, Iso.inv_hom_id, M.act_id]
  have h₃ := h₁.comp (isHomologyIso_smul c h₂)
  rwa [show (c : R) = koszul R (N.genDeg (N.pair b b' (i, i'))) by rw [N.genDeg_pair],
    LinearMap.comp_assoc] at h₃

theorem pairMap_map_proj (t : M.obj (N.base i) ⊗[R] M.obj (N.base i')) :
    pairMap N M i i' (TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t) =
      M.act (N.proj (N.pair b b' (i, i'))) (pairMap N M i i' t) := by
  refine tensor_induction (ofFamily M.toComplexFamily (N.base i))
    (ofFamily M.toComplexFamily (N.base i'))
    (P := fun t => pairMap N M i i' (TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t) =
      M.act (N.proj (N.pair b b' (i, i'))) (pairMap N M i i' t)) (by simp)
    (fun {q r x y} hx _ => ?_) (fun a b ha hb => by simp only [map_add, ha, hb]) t
  have hx' : M.act (N.proj i) x ∈ M.deg _ q := by
    simpa using M.act_mem (N.proj_mem i).1 hx
  rw [TensorProduct.map_tmul, pairMap_tmul N M i i' hx', pairMap_tmul N M i i' hx,
    M.μ_act _ y hx (N.proj_mem i').1, mul_zero, Int.negOnePow_zero, one_smul, ← M.act_comp,
    N.proj_pair, map_smul, M.act_comp]

/-- The comparison on nondegenerate parts. -/
def partMap : (N.Part M i) ⊗[R] (N.Part M i') →ₗ[R] N.Part M (N.pair b b' (i, i')) :=
  N.toPart M _ ∘ₗ pairMap N M i i' ∘ₗ
    TensorProduct.map (N.Part M i).subtype (N.Part M i').subtype

/-- The differential of a pair of nondegenerate parts. -/
def partPairD : (N.Part M i) ⊗[R] (N.Part M i') →ₗ[R] (N.Part M i) ⊗[R] (N.Part M i') :=
  TensorProduct.map (N.toPart M i) (N.toPart M i') ∘ₗ pairD N M i i' ∘ₗ
    TensorProduct.map (N.Part M i).subtype (N.Part M i').subtype

theorem map_proj_pairD (t : M.obj (N.base i) ⊗[R] M.obj (N.base i')) :
    TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) (pairD N M i i' t) =
      pairD N M i i' (TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t) := by
  refine tensor_induction (ofFamily M.toComplexFamily (N.base i))
    (ofFamily M.toComplexFamily (N.base i'))
    (P := fun t => TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) (pairD N M i i' t) =
      pairD N M i i' (TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t)) (by simp)
    (fun {q r x y} hx _ => ?_) (fun a b ha hb => by simp only [map_add, ha, hb]) t
  have hx' : M.act (N.proj i) x ∈ M.deg _ q := by
    simpa using M.act_mem (N.proj_mem i).1 hx
  simp only [pairD_tmul N M i i' hx, pairD_tmul N M i i' hx', map_smul, map_add,
    TensorProduct.map_tmul, act_d M (N.proj_mem i), act_d M (N.proj_mem i')]

theorem subtype_toPart_pair (t : M.obj (N.base i) ⊗[R] M.obj (N.base i')) :
    TensorProduct.map (N.Part M i).subtype (N.Part M i').subtype
      (TensorProduct.map (N.toPart M i) (N.toPart M i') t) =
        TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem map_toPart_act_proj (t : M.obj (N.base i) ⊗[R] M.obj (N.base i')) :
    TensorProduct.map (N.toPart M i) (N.toPart M i')
      (TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) t) =
        TensorProduct.map (N.toPart M i) (N.toPart M i') t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hx : N.toPart M i (M.act (N.proj i) x) = N.toPart M i x :=
      Subtype.ext (N.act_proj_act_proj M i x)
    have hy : N.toPart M i' (M.act (N.proj i') y) = N.toPart M i' y :=
      Subtype.ext (N.act_proj_act_proj M i' y)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hx, hy]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem isHomologyIso_partMap (hM : IsHSplit M) :
    IsHomologyIso (partPairD N M i i')
      (koszul R (N.genDeg (N.pair b b' (i, i'))) • N.partD M _) (partMap N M i i') := by
  let ι₂ := TensorProduct.map (N.Part M i).subtype (N.Part M i').subtype
  let ρ₂ := TensorProduct.map (N.toPart M i) (N.toPart M i')
  have hρι : ρ₂ ∘ₗ ι₂ = LinearMap.id := TensorProduct.ext' fun v w =>
    congrArg₂ (· ⊗ₜ[R] ·) (N.toPart_coe M i v) (N.toPart_coe M i' w)
  have hfix : ∀ v, TensorProduct.map (M.act (N.proj i)) (M.act (N.proj i')) (ι₂ v) = ι₂ v := by
    intro v
    rw [← subtype_toPart_pair]
    exact congrArg ι₂ (LinearMap.congr_fun hρι v)
  refine isHomologyIso_of_retract ι₂ ρ₂ (N.Part M _).subtype (N.toPart M _) hρι
    (LinearMap.ext fun v => N.toPart_coe M _ v) (LinearMap.ext fun v => ?_)
    (LinearMap.ext fun t => ?_) (LinearMap.ext fun v => ?_) (LinearMap.ext fun y => ?_)
    (LinearMap.ext fun v => ?_) (LinearMap.ext fun t => ?_) (isHomologyIso_pairMap N M i i' hM)
  · show ι₂ (ρ₂ (pairD N M i i' (ι₂ v))) = pairD N M i i' (ι₂ v)
    rw [subtype_toPart_pair, map_proj_pairD, hfix]
  · show ρ₂ (pairD N M i i' t) = ρ₂ (pairD N M i i' (ι₂ (ρ₂ t)))
    rw [subtype_toPart_pair, ← map_proj_pairD, map_toPart_act_proj]
  · rfl
  · show N.toPart M _ (koszul R _ • M.d _ y) = koszul R _ • N.partD M _ (N.toPart M _ y)
    rw [map_smul, N.partD_toPart]
  · show pairMap N M i i' (ι₂ v) = M.act (N.proj _) (pairMap N M i i' (ι₂ v))
    rw [← pairMap_map_proj, hfix]
  · show N.toPart M _ (pairMap N M i i' t) = N.toPart M _ (pairMap N M i i' (ι₂ (ρ₂ t)))
    rw [subtype_toPart_pair, pairMap_map_proj]
    exact Subtype.ext (N.act_proj_act_proj M _ _).symm

end Pair

/-- The values of the push-forward in the coordinates of the generators. -/
def normalEquiv (b : B) : (⨁ i : N.Index b, N.Part M i) ≃ₗ[R]
    (inducedComplex f (RelMorphisms.top R A) M b).carrier :=
  LinearEquiv.ofBijective (N.normalMap M b) (N.bijective_normalMap M b)

/-- Pairs of values of the push-forward in the coordinates of pairs of generators. -/
def normalPairEquiv (b b' : B) :
    (⨁ p : N.Index b × N.Index b', N.Part M p.1 ⊗[R] N.Part M p.2) ≃ₗ[R]
      (inducedComplex f (RelMorphisms.top R A) M b).carrier ⊗[R]
        (inducedComplex f (RelMorphisms.top R A) M b').carrier :=
  (TensorProduct.directSum R R (fun i : N.Index b => N.Part M i)
    (fun i : N.Index b' => N.Part M i)).symm ≪≫ₗ
      TensorProduct.congr (normalEquiv N M b) (normalEquiv N M b')

theorem normalPairEquiv_lof {b b' : B} (p : N.Index b × N.Index b') (v : N.Part M p.1)
    (w : N.Part M p.2) :
    normalPairEquiv N M b b'
        (DirectSum.lof R _ (fun p : N.Index b × N.Index b' => N.Part M p.1 ⊗[R] N.Part M p.2) p
          (v ⊗ₜ w)) =
      N.normalMap M b (DirectSum.lof R _ (fun i => N.Part M i) p.1 v) ⊗ₜ
        N.normalMap M b' (DirectSum.lof R _ (fun i => N.Part M i) p.2 w) := by
  obtain ⟨i, j⟩ := p
  rw [normalPairEquiv, LinearEquiv.trans_apply]
  refine congrArg (TensorProduct.congr (normalEquiv N M b) (normalEquiv N M b'))
    (TensorProduct.directSum_symm_lof_tmul R R (M₁ := fun i : N.Index b => N.Part M i)
      (M₂ := fun i : N.Index b' => N.Part M i) i v j w)

/-- Two maps out of pairs of parts agree if they agree on projections of homogeneous elements. -/
theorem part_tmul_ext {b b' : B} {i : N.Index b} {i' : N.Index b'} {T : Type*} [AddCommGroup T]
    [Module R T] {F G : N.Part M i ⊗[R] N.Part M i' →ₗ[R] T}
    (h : ∀ (q r : ℤ) (x : M.obj (N.base i)) (y : M.obj (N.base i')), x ∈ M.deg _ q →
      y ∈ M.deg _ r → F (N.toPart M i x ⊗ₜ N.toPart M i' y) =
        G (N.toPart M i x ⊗ₜ N.toPart M i' y)) :
    F = G := by
  refine TensorProduct.ext' fun v w => ?_
  rw [← N.toPart_coe M i v, ← N.toPart_coe M i' w]
  exact tensor_induction (ofFamily M.toComplexFamily (N.base i))
    (ofFamily M.toComplexFamily (N.base i'))
    (P := fun t => F (TensorProduct.map (N.toPart M i) (N.toPart M i') t) =
      G (TensorProduct.map (N.toPart M i) (N.toPart M i') t)) (by simp)
    (fun hx hy => h _ _ _ _ hx hy) (fun a b ha hb => by simp only [map_add, ha, hb])
    ((v : M.obj (N.base i)) ⊗ₜ (w : M.obj (N.base i')))

theorem normalMap_pairMap {b b' : B} (i : N.Index b) (i' : N.Index b') {q : ℤ}
    {x : M.obj (N.base i)} (hx : x ∈ M.deg _ q) (y : M.obj (N.base i')) :
    inducedMul s (RelMorphisms.top R A) M b b'
        (inducedClass f (RelMorphisms.top R A) M b (N.base i) (N.gen i) x)
        (inducedClass f (RelMorphisms.top R A) M b' (N.base i') (N.gen i') y) =
      N.normalMap M _ (DirectSum.lof R _ (fun j => N.Part M j) (N.pair b b' (i, i'))
        (N.toPart M _ (pairMap N M i i' (x ⊗ₜ y)))) := by
  rw [inducedMul_class s _ M (N.gen i) hx (N.gen_mem i'), N.gen_pair,
    inducedClass_rel f M _ (by rw [RelMorphisms.span_top]; exact Submodule.mem_top),
    pairMap_tmul N M i i' hx, map_smul, map_smul, map_smul, N.normalMap_lof]

/-- The comparison map of the push-forward on a pair of classes of generators. -/
theorem μ_class {b b' : B} (i : N.Index b) (i' : N.Index b') {q : ℤ} {x : M.obj (N.base i)}
    (hx : x ∈ M.deg _ q) (y : M.obj (N.base i'))
    (z : (inducedModule s (RelMorphisms.top R A) M).obj b)
    (z' : (inducedModule s (RelMorphisms.top R A) M).obj b')
    (hz : z = inducedClass f (RelMorphisms.top R A) M b (N.base i) (N.gen i) x)
    (hz' : z' = inducedClass f (RelMorphisms.top R A) M b' (N.base i') (N.gen i') y) :
    (inducedModule s (RelMorphisms.top R A) M).μ b b' (z ⊗ₜ[R] z') =
      N.normalMap M _ (DirectSum.lof R _ (fun j => N.Part M j) (N.pair b b' (i, i'))
        (N.toPart M _ (pairMap N M i i' (x ⊗ₜ y)))) := by
  subst hz hz'
  show TensorProduct.lift (inducedMul s (RelMorphisms.top R A) M b b') (_ ⊗ₜ _) = _
  exact normalMap_pairMap N M i i' hx y

/-- Elements of smaller weight give pairs of smaller weight. -/
theorem tmul_mem_filtration {b b' : B} (p : N.Index b × N.Index b')
    {z : ⨁ i : N.Index b, N.Part M i}
    (hz : z ∈ weightFiltration R (fun i => N.Part M i) N.weight (N.weight p.1))
    (w : N.Part M p.2) :
    (normalPairEquiv N M b b').symm (N.normalMap M b z ⊗ₜ
        N.normalMap M b' (DirectSum.lof R _ (fun i => N.Part M i) p.2 w)) ∈
      weightFiltration R (fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
        (fun q => N.weight q.1 + N.weight q.2) (N.weight p.1 + N.weight p.2) := by
  refine (weightFiltration_le (S := Submodule.comap
    ((normalPairEquiv N M b b').symm.toLinearMap ∘ₗ
      (TensorProduct.mk R _ _).flip (N.normalMap M b'
        (DirectSum.lof R _ (fun i => N.Part M i) p.2 w)) ∘ₗ N.normalMap M b)
    (weightFiltration R (fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
      (fun q => N.weight q.1 + N.weight q.2) (N.weight p.1 + N.weight p.2)))
    fun k hk v => ?_) hz
  rw [Submodule.mem_comap]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe]
  rw [← normalPairEquiv_lof N M (k, p.2) v w, LinearEquiv.symm_apply_apply]
  refine lof_mem_weightFiltration (R := R)
    (V := fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
    (wt := fun q : N.Index b × N.Index b' =>
    N.weight q.1 + N.weight q.2) (i := (k, p.2)) ?_ _
  show N.weight k + N.weight p.2 < _
  omega

/-- Elements of smaller weight give pairs of smaller weight. -/
theorem tmul_mem_filtration' {b b' : B} (p : N.Index b × N.Index b') (v : N.Part M p.1)
    {z : ⨁ i : N.Index b', N.Part M i}
    (hz : z ∈ weightFiltration R (fun i => N.Part M i) N.weight (N.weight p.2)) :
    (normalPairEquiv N M b b').symm
        (N.normalMap M b (DirectSum.lof R _ (fun i => N.Part M i) p.1 v) ⊗ₜ
          N.normalMap M b' z) ∈
      weightFiltration R (fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
        (fun q => N.weight q.1 + N.weight q.2) (N.weight p.1 + N.weight p.2) := by
  refine (weightFiltration_le (S := Submodule.comap
    ((normalPairEquiv N M b b').symm.toLinearMap ∘ₗ
      TensorProduct.mk R _ _ (N.normalMap M b
        (DirectSum.lof R _ (fun i => N.Part M i) p.1 v)) ∘ₗ N.normalMap M b')
    (weightFiltration R (fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
      (fun q => N.weight q.1 + N.weight q.2) (N.weight p.1 + N.weight p.2)))
    fun k hk w => ?_) hz
  rw [Submodule.mem_comap]
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
  rw [← normalPairEquiv_lof N M (p.1, k) v w, LinearEquiv.symm_apply_apply]
  refine lof_mem_weightFiltration (R := R)
    (V := fun q : N.Index b × N.Index b' => N.Part M q.1 ⊗[R] N.Part M q.2)
    (wt := fun q : N.Index b × N.Index b' =>
    N.weight q.1 + N.weight q.2) (i := (p.1, k)) ?_ _
  show N.weight p.1 + N.weight k < _
  omega

include N in
/-- **The push-forward of an h-split module is h-split.** -/
theorem isHSplit_inducedModule (hM : IsHSplit M) :
    IsHSplit (inducedModule s (RelMorphisms.top R A) M) := by
  intro b b'
  let E := inducedModule s (RelMorphisms.top R A) M
  let Ω : (⨁ p : N.Index b × N.Index b', N.Part M p.1 ⊗[R] N.Part M p.2) ≃ₗ[R]
      E.obj b ⊗[R] E.obj b' := normalPairEquiv N M b b'
  let Ψ : (⨁ k : N.Index (tensorObj b b'), N.Part M k) ≃ₗ[R] E.obj (tensorObj b b') :=
    normalEquiv N M (tensorObj b b')
  let T := tensorD E.toComplexFamily E.toComplexFamily b b'
  let D := Ω.symm.toLinearMap ∘ₗ T ∘ₗ Ω.toLinearMap
  let D' := Ψ.symm.toLinearMap ∘ₗ E.d (tensorObj b b') ∘ₗ Ψ.toLinearMap
  let Φ := Ψ.symm.toLinearMap ∘ₗ E.μ b b' ∘ₗ Ω.toLinearMap
  have hμ := μ_comp_tensorD E b b'
  have hT : ∀ t, T (T t) = 0 := fun t => LinearMap.congr_fun
    (twistedTensorD_sq (LinearMap.ext E.d_d) (LinearMap.ext E.d_d) (d_degreeSign E b)) t
  refine IsHomologyIso.conj (M := ⨁ p : N.Index b × N.Index b', N.Part M p.1 ⊗[R] N.Part M p.2)
    (M' := ⨁ k : N.Index (tensorObj b b'), N.Part M k) Ω.symm Ψ.symm (dM := D) (dM' := D') (f := Φ)
    (fun t => ?_)
    (fun t => ?_) (fun t => ?_) ?_
  · exact congrArg (fun z => Ω.symm (T z)) (Ω.apply_symm_apply t).symm
  · exact congrArg (fun z => Ψ.symm (E.d _ z)) (Ψ.apply_symm_apply t).symm
  · exact congrArg (fun z => Ψ.symm (E.μ b b' z)) (Ω.apply_symm_apply t).symm
  let V₁ : (⨁ i : N.Index b, N.Part M i) →ₗ[R] E.obj b := N.normalMap M b
  let V₂ : (⨁ i : N.Index b', N.Part M i) →ₗ[R] E.obj b' := N.normalMap M b'
  have hΩ : ∀ (p : N.Index b × N.Index b') (v : N.Part M p.1) (w : N.Part M p.2),
      Ω (DirectSum.lof R _ (fun p : N.Index b × N.Index b' => N.Part M p.1 ⊗[R] N.Part M p.2) p
        (v ⊗ₜ w)) = V₁ (DirectSum.lof R _ (fun i => N.Part M i) p.1 v) ⊗ₜ[R]
          V₂ (DirectSum.lof R _ (fun i => N.Part M i) p.2 w) :=
    fun p v w => normalPairEquiv_lof N M p v w
  refine isHomologyIso_of_triangular (fun p : N.Index b × N.Index b' => N.weight p.1 + N.weight p.2)
    N.weight (N.pair b b') (fun p => N.weight_pair p.1 p.2) (fun p => partPairD N M p.1 p.2)
    (fun k => koszul R (N.genDeg k) • N.partD M k) D D' ?_ ?_ Φ
    (fun p => partMap N M p.1 p.2) ?_ ?_ ?_ ?_ fun p => isHomologyIso_partMap N M p.1 p.2 hM
  · refine LinearMap.ext fun t => ?_
    show Ω.symm (T (Ω (Ω.symm (T (Ω t))))) = 0
    rw [Ω.apply_symm_apply, hT, map_zero]
  · refine LinearMap.ext fun t => ?_
    show Ψ.symm (E.d _ (Ψ (Ψ.symm (E.d _ (Ψ t))))) = 0
    rw [Ψ.apply_symm_apply, E.d_d, map_zero]
  · refine LinearMap.ext fun t => ?_
    show Ψ.symm (E.μ b b' (Ω (Ω.symm (T (Ω t))))) =
      Ψ.symm (E.d _ (Ψ (Ψ.symm (E.μ b b' (Ω t)))))
    rw [Ω.apply_symm_apply, Ψ.apply_symm_apply]
    exact congrArg Ψ.symm (LinearMap.congr_fun hμ (Ω t))
  · intro p t q hpq
    let lofP := DirectSum.lof R (N.Index b × N.Index b')
      (fun p : N.Index b × N.Index b' => N.Part M p.1 ⊗[R] N.Part M p.2) p
    refine LinearMap.congr_fun (f := DirectSum.component R _ _ q ∘ₗ D ∘ₗ lofP)
      (g := DirectSum.component R _ _ q ∘ₗ lofP ∘ₗ partPairD N M p.1 p.2)
      (part_tmul_ext N M fun r r' x y hx hy => ?_) t
    show (Ω.symm (T (Ω (DirectSum.lof R _ _ p (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y))))) q = _
    obtain ⟨z₁, hz₁, e₁⟩ := N.d_normalMap_lof M p.1 (N.toPart M p.1 x)
    obtain ⟨z₂, hz₂, e₂⟩ := N.d_normalMap_lof M p.2 (N.toPart M p.2 y)
    have hmem : V₁ (DirectSum.lof R _ (fun i => N.Part M i) p.1 (N.toPart M p.1 x)) ∈
        E.deg b (N.genDeg p.1 + r) := by
      rw [show V₁ (DirectSum.lof R _ (fun i => N.Part M i) p.1 (N.toPart M p.1 x)) = _ from
        N.normalMap_lof M p.1 x]
      exact inducedClass_mem f _ M b (N.gen_mem p.1) hx rfl
    have key : T (Ω (DirectSum.lof R _ _ p (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y))) =
        Ω (DirectSum.lof R _ _ p (partPairD N M p.1 p.2 (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y))) +
          (V₁ z₁ ⊗ₜ[R] V₂ (DirectSum.lof R _ (fun i => N.Part M i) p.2 (N.toPart M p.2 y)) +
            koszul R (N.genDeg p.1 + r) •
              (V₁ (DirectSum.lof R _ (fun i => N.Part M i) p.1 (N.toPart M p.1 x)) ⊗ₜ[R]
                V₂ z₂)) := by
      have hpart : partPairD N M p.1 p.2 (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y) =
          koszul R (N.genDeg p.1) • ((N.partD M p.1 (N.toPart M p.1 x)) ⊗ₜ N.toPart M p.2 y +
            (koszul R (N.genDeg p.2) * koszul R r) •
              (N.toPart M p.1 x ⊗ₜ N.partD M p.2 (N.toPart M p.2 y))) := by
        have hx' : (N.toPart M p.1 x : M.obj (N.base p.1)) ∈ M.deg _ r := by
          rw [N.coe_toPart]
          simpa using M.act_mem (N.proj_mem p.1).1 hx
        show TensorProduct.map _ _ (pairD N M p.1 p.2 (_ ⊗ₜ _)) = _
        rw [Submodule.subtype_apply, Submodule.subtype_apply, pairD_tmul N M p.1 p.2 hx']
        simp only [map_smul, map_add, TensorProduct.map_tmul, ← N.partD_toPart, N.toPart_coe]
      rw [hpart]
      simp only [map_smul, map_add, hΩ]
      refine (tensorD_tmul E.toComplexFamily E.toComplexFamily hmem _).trans ?_
      rw [show E.d b (V₁ (DirectSum.lof R _ (fun i => N.Part M i) p.1 (N.toPart M p.1 x))) =
          V₁ (_ + z₁) from e₁,
        show E.d b' (V₂ (DirectSum.lof R _ (fun i => N.Part M i) p.2 (N.toPart M p.2 y))) =
          V₂ (_ + z₂) from e₂, negOnePow_smul (R := R)]
      simp only [map_add, map_smul, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', koszul_add, mul_smul]
      module
    rw [key, map_add, Ω.symm_apply_apply, map_add, map_smul, DirectSum.add_apply,
      DirectSum.add_apply, DirectSum.smul_apply,
      show Ω.symm (V₁ z₁ ⊗ₜ[R] V₂ _) q = 0 from
        tmul_mem_filtration N M p hz₁ (N.toPart M p.2 y) q hpq,
      show Ω.symm (V₁ _ ⊗ₜ[R] V₂ z₂) q = 0 from
        tmul_mem_filtration' N M p (N.toPart M p.1 x) hz₂ q hpq, smul_zero, add_zero, add_zero]
    rfl
  · intro i v j hij
    exact N.triangular M (N.bijective_normalMap M _)
      (fun t => Ψ.apply_symm_apply (E.d _ (Ψ t))) i v j hij
  · intro p t j _
    refine LinearMap.congr_fun (f := DirectSum.component R _ _ j ∘ₗ Φ ∘ₗ DirectSum.lof R
        (N.Index b × N.Index b')
        (fun p : N.Index b × N.Index b' => N.Part M p.1 ⊗[R] N.Part M p.2) p)
      (g := DirectSum.component R _ _ j ∘ₗ
        DirectSum.lof R _ (fun k : N.Index (tensorObj b b') => N.Part M k) (N.pair b b' p) ∘ₗ
          partMap N M p.1 p.2) (part_tmul_ext N M fun r r' x y hx hy => ?_) t
    show (Φ (DirectSum.lof R (N.Index b × N.Index b')
      (fun p : N.Index b × N.Index b' => N.Part M p.1 ⊗[R] N.Part M p.2) p
        (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y))) j =
      DirectSum.lof R _ (fun k : N.Index (tensorObj b b') => N.Part M k) (N.pair b b' p)
        (partMap N M p.1 p.2 (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y)) j
    refine congrArg (fun z : ⨁ k : N.Index (tensorObj b b'), N.Part M k => z j) ?_
    show Ψ.symm (E.μ b b' (Ω (DirectSum.lof R _ _ p (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y)))) = _
    rw [LinearEquiv.symm_apply_eq, hΩ]
    refine (μ_class N M p.1 p.2 hx y _ _ (N.normalMap_lof M p.1 x)
      (N.normalMap_lof M p.2 y)).trans ?_
    refine congrArg (fun v => N.normalMap M _ (DirectSum.lof R _ (fun j => N.Part M j) _ v)) ?_
    show N.toPart M _ (pairMap N M p.1 p.2 (x ⊗ₜ y)) =
      N.toPart M _ (pairMap N M p.1 p.2 (TensorProduct.map (N.Part M p.1).subtype
        (N.Part M p.2).subtype (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y)))
    rw [show TensorProduct.map (N.Part M p.1).subtype (N.Part M p.2).subtype
        (N.toPart M p.1 x ⊗ₜ N.toPart M p.2 y) =
      TensorProduct.map (M.act (N.proj p.1)) (M.act (N.proj p.2)) (x ⊗ₜ y) from rfl,
      pairMap_map_proj]
    exact Subtype.ext (N.act_proj_act_proj M _ _).symm

/-- The push-forward of a module with the homology of the ground field at `e` has it at `f e`. -/
theorem hasUnitHomology_inducedModule
    (hff : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _)) {e : A}
    (hM : HasUnitHomology M e) :
    HasUnitHomology (inducedModule s (RelMorphisms.top R A) M) (f.obj e) := by
  obtain ⟨x, hx, hiso⟩ := hM
  refine ⟨LeftModule.Hom.app (inducedEta s M) e x, (inducedEta s M).app_mem hx, ?_⟩
  have h := hiso.comp (quasiIso_inducedEta s M hff e)
  rwa [show LeftModule.Hom.app (inducedEta s M) e ∘ₗ LinearMap.toSpanSingleton R (M.obj e) x =
    LinearMap.toSpanSingleton R (((restrict f).obj
       (inducedModule s (RelMorphisms.top R A) M)).obj e)
      (LeftModule.Hom.app (inducedEta s M) e x) from LinearMap.ext_ring (by simp)] at h

end ChainFactorization.AnnulusFreeness
