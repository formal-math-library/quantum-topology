import Canon.AlgebraicTopology.TQFT.Defect.ReshetikhinTuraev
import Canon.QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open Set Topology CategoryTheory MonoidalCategory Manifold TensorProduct
open scoped Manifold ContDiff
open QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface

noncomputable section

namespace ReshetikhinTuraevDefectSanity

/-- The coordinate sign change of `ℝ³` negating the coordinates where `s` is `true`. -/
def signIso (s : Fin 3 → Bool) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem signIso_apply (s : Fin 3 → Bool) (v : E3) (i : Fin 3) :
    signIso s v i = if s i then -v i else v i := by
  simp only [signIso, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> rfl

theorem signIso_signIso (s : Fin 3 → Bool) (v : E3) : signIso s (signIso s v) = v := by
  ext i; simp only [signIso_apply]; split_ifs <;> simp

/-- Its restriction to `S²`. -/
def sphereSign (s : Fin 3 → Bool) : S2 → S2 := fun x =>
  ⟨signIso s x, by simp⟩

theorem sphereSign_sphereSign (s : Fin 3 → Bool) (x : S2) : sphereSign s (sphereSign s x) = x :=
  Subtype.ext (signIso_signIso s x)

theorem contMDiff_sphereSign (s : Fin 3 → Bool) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereSign s) :=
  ContMDiff.codRestrict_sphere (n := 2)
    (((signIso s).toContinuousLinearEquiv.contDiff).contMDiff.comp contMDiff_coe_sphere) _

/-- The differential of the restriction is the restriction of the differential. -/
theorem inclDeriv_mfderiv_sphereSign (s : Fin 3 → Bool) (x : S2) (v : TangentSpace (𝓡 2) x) :
    inclDeriv (sphereSign s x) (mfderiv (𝓡 2) (𝓡 2) (sphereSign s) x v) =
      signIso s (inclDeriv x v) := by
  have h1 := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) (x := x)
    (g := (Subtype.val : S2 → E3)) (f := sphereSign s)
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_sphereSign s).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, E3)) (x := x)
    (g := ((signIso s).toContinuousLinearEquiv : E3 → E3)) (f := (Subtype.val : S2 → E3))
    ((signIso s).toContinuousLinearEquiv.mdifferentiableAt)
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero) v
  have h3 : (Subtype.val ∘ sphereSign s : S2 → E3) =
      ((signIso s).toContinuousLinearEquiv : E3 → E3) ∘ Subtype.val := rfl
  rw [h3, h2, ContinuousLinearEquiv.mfderiv_eq] at h1
  exact h1.symm

/-- `det(σ u, σ v, σ w) = (∏ signs) det(u, v, w)`, checked on the two maps used. -/
theorem vol3_signIso (s : Fin 3 → Bool) (v : Fin 3 → E3) :
    vol3 (fun i => signIso s (v i)) =
      (if s 0 then -1 else 1) * (if s 1 then -1 else 1) * (if s 2 then -1 else 1) * vol3 v := by
  simp only [vol3, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, signIso_apply]
  split_ifs <;> ring

/-- The differentials of a diffeomorphism and of its inverse are mutually inverse. -/
theorem mfderiv_symm_comp {M N : ClosedOrientedManifold.{0} 2} (f : M ≃ₜ N)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm) (x : M) :
    ∀ v, mfderiv (𝓡 2) (𝓡 2) f.symm (f x) (mfderiv (𝓡 2) (𝓡 2) f x v) = v := by
  intro v
  have h := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (x := x) (g := f.symm) (f := f)
    (hf'.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) v
  rw [Homeomorph.symm_comp_self, mfderiv_id] at h
  exact h.symm

theorem mfderiv_comp_symm {M N : ClosedOrientedManifold.{0} 2} (f : M ≃ₜ N)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm) (x : M) :
    ∀ v, mfderiv (𝓡 2) (𝓡 2) f x (mfderiv (𝓡 2) (𝓡 2) f.symm (f x) v) = v := by
  intro v
  have h := mfderiv_comp_apply_of_eq (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (x := f x) (g := f)
    (f := f.symm) (hf.mdifferentiableAt (by simp)) (hf'.mdifferentiableAt (by simp))
    (f.symm_apply_apply x) v
  rw [Homeomorph.self_comp_symm, mfderiv_id] at h
  exact h.symm

/-- The differential of a diffeomorphism as a linear isomorphism. -/
def derivEquiv {M N : ClosedOrientedManifold.{0} 2} (f : M ≃ₜ N)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm) (x : M) :
    TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) (f x) :=
  LinearEquiv.ofLinearMap (mfderiv (𝓡 2) (𝓡 2) f x).toLinearMap
    (mfderiv (𝓡 2) (𝓡 2) f.symm (f x)).toLinearMap
    (LinearMap.ext (mfderiv_comp_symm f hf hf' x)) (LinearMap.ext (mfderiv_symm_comp f hf hf' x))

/-- `rot`: the rotation by `π` about the `z`-axis; `refl`: the reflection `x ↦ -x`. -/
def rot : Fin 3 → Bool := ![true, true, false]

/-- The reflection `(x, y, z) ↦ (-x, y, z)`. -/
def refl : Fin 3 → Bool := ![true, false, false]

/-- The restriction of a coordinate sign change as a homeomorphism of `S²`. -/
def sphereSignHomeo (s : Fin 3 → Bool) : sphereSurface ≃ₜ sphereSurface where
  toFun := sphereSign s
  invFun := sphereSign s
  left_inv := sphereSign_sphereSign s
  right_inv := sphereSign_sphereSign s
  continuous_toFun := (contMDiff_sphereSign s).continuous
  continuous_invFun := (contMDiff_sphereSign s).continuous

theorem mfderiv_sphereSign_eq (s : Fin 3 → Bool) (x y : S2) (hy : sphereSign s x = y)
    (v : TangentSpace (𝓡 2) x) (w : TangentSpace (𝓡 2) y)
    (h : signIso s (inclDeriv x v) = inclDeriv y w) :
    mfderiv (𝓡 2) (𝓡 2) (sphereSign s) x v = w := by
  subst hy
  exact injective_mvfderiv_subtypeVal_sphere (n := 2) _
    ((inclDeriv_mfderiv_sphereSign s x v).trans h)

theorem areaForm_sphereSign (s : Fin 3 → Bool) (x : S2) (b : Fin 2 → TangentSpace (𝓡 2) x)
    (b' : Fin 2 → TangentSpace (𝓡 2) (sphereSign s x))
    (hb : ∀ i, b' i = mfderiv (𝓡 2) (𝓡 2) (sphereSign s) x (b i)) :
    areaForm (sphereSign s x) b' =
      (if s 0 then -1 else 1) * (if s 1 then -1 else 1) * (if s 2 then -1 else 1) *
        areaForm x b := by
  rw [areaForm_apply, areaForm_apply, ← vol3_signIso]
  congr 1
  ext i : 1
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Matrix.cons_val_succ]
  rw [hb j, inclDeriv_mfderiv_sphereSign]

theorem isPreservedBy_sphereSign_rot :
    sphereOrientation.IsPreservedBy sphereOrientation (sphereSign rot) := by
  intro x b b' hb
  change b.orientation = orientationAt x ↔ b'.orientation = orientationAt (sphereSign rot x)
  rw [orientation_eq_orientationAt_iff, orientation_eq_orientationAt_iff,
    areaForm_sphereSign rot x b b' hb]
  simp [rot]

theorem not_isPreservedBy_sphereSign_refl :
    ¬ sphereOrientation.IsPreservedBy sphereOrientation (sphereSign refl) := by
  intro h
  let b := stdBasis northPole
  let b' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (sphereSign refl northPole)) :=
    b.map (derivEquiv (sphereSignHomeo refl) (contMDiff_sphereSign refl)
    (contMDiff_sphereSign refl) northPole)
  have h1 := h northPole b b' fun i => rfl
  change b.orientation = orientationAt _ ↔ b'.orientation = orientationAt (sphereSign refl _) at h1
  rw [orientation_eq_orientationAt_iff, orientation_eq_orientationAt_iff,
    areaForm_sphereSign refl northPole b b' fun i => rfl] at h1
  have hA := areaForm_ne_zero northPole b
  have e0 : refl 0 = true := rfl
  have e1 : refl 1 = false := rfl
  have e2 : refl 2 = false := rfl
  simp only [e0, e1, e2, if_true, Bool.false_eq_true, if_false, mul_one, neg_mul, one_mul,
    Left.neg_pos_iff] at h1
  rcases hA.lt_or_gt with hA | hA
  · exact absurd (h1.2 (by linarith)) (not_lt.2 hA.le)
  · exact absurd (h1.1 hA) (by linarith)

/-- The projected `e_y` at `x ∈ S²`: `e_y - ⟨e_y, x⟩ x`. -/
def projEy (x : E3) : E3 :=
  EuclideanSpace.single 1 1 - inner ℝ (EuclideanSpace.single 1 (1 : ℝ)) x • x

theorem signIso_rot_projEy (x : E3) : signIso rot (projEy x) = -projEy (signIso rot x) := by
  ext i
  fin_cases i <;> simp [projEy, signIso_apply, rot, EuclideanSpace.inner_single_left] <;> ring

theorem exists_inclDeriv_eq_projEy (x : S2) :
    ∃ v : TangentSpace (𝓡 2) x, inclDeriv x v = projEy x := by
  have hmem : projEy x ∈ LinearMap.range
      (inclDeriv x : TangentSpace (𝓡 2) x →ₗ[ℝ] E3) := by
    rw [show LinearMap.range (inclDeriv x : TangentSpace (𝓡 2) x →ₗ[ℝ] E3) =
      (ℝ ∙ (x : E3))ᗮ from range_mvfderiv_subtypeVal (n := 2) x,
      Submodule.mem_orthogonal_singleton_iff_inner_right, projEy, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    have : ‖(x : E3)‖ = 1 := by simp
    rw [this]
    ring
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv⟩

theorem projEy_ne_zero (x : E3) (hx : 0 < x 2) : projEy x ≠ 0 := by
  intro h
  have h1 := congrArg (fun y : E3 => y 1) h
  have h2 := congrArg (fun y : E3 => y 2) h
  simp [projEy, EuclideanSpace.inner_single_left] at h1 h2
  rcases h2 with h2 | h2
  · rw [h2] at h1
    norm_num at h1
  · exact absurd h2 hx.ne'

/-- `c^ε`: `c⁺ = c`, `c⁻ = cᘁ`. -/
def signedObj (x : FGModuleCat ℚ × ℤˣ) : FGModuleCat ℚ := if x.2 = 1 then x.1 else x.1ᘁ

/-- The underlying vector space of `c^ε`. -/
abbrev W (x : FGModuleCat ℚ × ℤˣ) : Type := signedObj x

/-- Transport along an equality of labels. -/
def castW {x y : FGModuleCat ℚ × ℤˣ} (h : x = y) : W x ≃ₗ[ℚ] W y := by
  subst h
  exact LinearEquiv.refl ℚ _

theorem castW_castW {x y z : FGModuleCat ℚ × ℤˣ} (h : x = y) (h' : y = z) (v : W x) :
    castW h' (castW h v) = castW (h.trans h') v := by
  subst h h'
  rfl

theorem castW_self {x : FGModuleCat ℚ × ℤˣ} (h : x = x) (v : W x) : castW h v = v := rfl

section Perm

variable {ι ι' ι'' : Type}

/-- The permutation of tensor factors along `σ : ι ≃ ι'`, for labels with `b ∘ σ = a`. -/
def perm (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) : (⨂[ℚ] i, W (a i)) ≃ₗ[ℚ] ⨂[ℚ] j, W (b j) :=
  (PiTensorProduct.reindex ℚ (fun i => W (a i)) σ).trans
    (PiTensorProduct.congr fun j => castW ((h (σ.symm j)).symm.trans
      (congrArg b (σ.apply_symm_apply j))))

theorem perm_tprod (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) (m : ∀ i, W (a i)) :
    perm a b σ h (PiTensorProduct.tprod ℚ m) = PiTensorProduct.tprod ℚ fun j =>
      castW ((h (σ.symm j)).symm.trans (congrArg b (σ.apply_symm_apply j))) (m (σ.symm j)) := by
  simp only [perm, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod]

theorem perm_ext {a : ι → FGModuleCat ℚ × ℤˣ} {b : ι' → FGModuleCat ℚ × ℤˣ}
    {e e' : (⨂[ℚ] i, W (a i)) ≃ₗ[ℚ] ⨂[ℚ] j, W (b j)}
    (H : ∀ m : ∀ i, W (a i), e (PiTensorProduct.tprod ℚ m) = e' (PiTensorProduct.tprod ℚ m)) :
    e = e' :=
  LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext H))

/-- The permutation action does not depend on how `σ` is presented. -/
theorem perm_congr (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ σ' : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) (h' : ∀ i, b (σ' i) = a i) (hσ : ∀ i, σ i = σ' i) :
    perm a b σ h = perm a b σ' h' := by
  obtain rfl : σ = σ' := Equiv.ext hσ
  rfl

/-- The identity permutation acts trivially. -/
theorem perm_refl (a : ι → FGModuleCat ℚ × ℤˣ) (h : ∀ i, a (Equiv.refl ι i) = a i) :
    perm a a (Equiv.refl ι) h = LinearEquiv.refl ℚ _ :=
  perm_ext fun m => by rw [perm_tprod]; rfl

/-- A permutation fixing every index acts trivially. -/
theorem perm_eq_refl (a : ι → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι) (h : ∀ i, a (σ i) = a i)
    (hσ : ∀ i, σ i = i) : perm a a σ h = LinearEquiv.refl ℚ _ :=
  (perm_congr a a σ (Equiv.refl ι) h (fun _ => rfl) hσ).trans (perm_refl a fun _ => rfl)

/-- The permutation action is functorial. -/
theorem perm_trans (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ)
    (c : ι'' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι') (τ : ι' ≃ ι'') (h : ∀ i, b (σ i) = a i)
    (h' : ∀ i, c (τ i) = b i) (h'' : ∀ i, c ((σ.trans τ) i) = a i) :
    perm a c (σ.trans τ) h'' = (perm a b σ h).trans (perm b c τ h') :=
  perm_ext fun m => by
    rw [LinearEquiv.trans_apply, perm_tprod, perm_tprod, perm_tprod]
    congr 1
    funext j
    rw [castW_castW]
    rfl

end Perm

/-- `Unit ⊕ Fin n ≃ Fin (n + 1)`, the first factor going to `0`. -/
def consEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (_ | j) <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `c_t ≅ ⨂ᵢ cᵢ^{εᵢ}` as vector spaces (right bracketing, `c_∅ = ℚ`). -/
def tensorListEquiv : (t : List (FGModuleCat ℚ × ℤˣ)) →
    FGModuleCat.carrier (tensorList (t.map signedObj)) ≃ₗ[ℚ] ⨂[ℚ] i : Fin t.length, W (t.get i)
  | [] => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | [x] => (PiTensorProduct.subsingletonEquiv (s := fun i : Fin 1 => W ([x].get i)) 0).symm
  | x :: y :: l =>
    ((TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Unit => W x) ()).symm
        (tensorListEquiv (y :: l))).trans
      (PiTensorProduct.tmulEquivDep ℚ
        (fun i : Unit ⊕ Fin (y :: l).length => W (Sum.elim (fun _ => x) (y :: l).get i)))).trans
      (perm _ (x :: y :: l).get (consEquiv _) (by rintro (_ | j) <;> rfl))

/-- `Hom(𝟙, X) ≅ X`, `f ↦ f 1`. -/
def homUnitEquiv (X : FGModuleCat ℚ) : (𝟙_ (FGModuleCat ℚ) ⟶ X) ≃ₗ[ℚ] X where
  toFun f := f.hom.hom (1 : ℚ)
  invFun v := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    simp [ObjectProperty.homMk]
  right_inv v := by
    simp only [ObjectProperty.homMk]
    exact one_smul ℚ v

/-- `S²` with one marked point, the north pole, labelled `(c, ε)` with tangent vector `v`. -/
def oneMarkedSphere {C : Type*} (c : C) (ε : ℤˣ) (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) :
    CMarkedSurface C where
  surface := sphereSurface
  Point := Unit
  point _ := northPole
  point_injective _ _ _ := rfl
  label _ := c
  sign _ := ε
  tangent _ := v
  tangent_ne_zero _ := hv

/-- A nonzero tangent vector at the north pole (in the chart). -/
def chartTangent : TangentSpace (𝓡 2) northPole := EuclideanSpace.single 0 1

/-- The identity of `S²`, from the marked sphere with tangent `v` to that with tangent `2 v`. -/
def scaleEquiv {C : Type} (c : C) (ε : ℤˣ) (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0)
    (hv' : (2 : ℝ) • v ≠ 0) : (oneMarkedSphere c ε v hv).Equiv (oneMarkedSphere c ε _ hv') where
  toHomeomorph := Homeomorph.refl _
  pointEquiv := Equiv.refl _
  map_point _ := rfl
  label_eq _ := rfl
  sign_eq _ := rfl

/-- The empty closed oriented surface. -/
def emptySurface : ClosedOrientedManifold.{0} 2 :=
  letI := ChartedSpace.empty (EuclideanSpace ℝ (Fin 2)) Empty
  { carrier := Empty
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩ }

/-- The empty `C`-marked surface. -/
def emptyMarkedSurface (C : Type*) : CMarkedSurface C where
  surface := emptySurface
  Point := Empty
  point p := p.elim
  point_injective p := p.elim
  label p := p.elim
  sign p := p.elim
  tangent p := p.elim
  tangent_ne_zero p := p.elim

variable {C : Type*} {S S' S'' : CMarkedSurface C}

/-- The identity equivalence. -/
def equivRefl (S : CMarkedSurface C) : S.Equiv S where
  toHomeomorph := Homeomorph.refl _
  pointEquiv := Equiv.refl _
  map_point _ := rfl
  label_eq _ := rfl
  sign_eq _ := rfl

/-- The inverse equivalence. -/
def equivSymm (f : S.Equiv S') : S'.Equiv S where
  toHomeomorph := f.toHomeomorph.symm
  pointEquiv := f.pointEquiv.symm
  map_point p := by rw [Homeomorph.symm_apply_eq, f.map_point, Equiv.apply_symm_apply]
  label_eq p := by rw [← f.label_eq, Equiv.apply_symm_apply]
  sign_eq p := by rw [← f.sign_eq, Equiv.apply_symm_apply]

/-- The composite equivalence. -/
def equivTrans (f : S.Equiv S') (g : S'.Equiv S'') : S.Equiv S'' where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  pointEquiv := f.pointEquiv.trans g.pointEquiv
  map_point p := by
    rw [Homeomorph.trans_apply, f.map_point, g.map_point, Equiv.trans_apply]
  label_eq p := by rw [Equiv.trans_apply, g.label_eq, f.label_eq]
  sign_eq p := by rw [Equiv.trans_apply, g.sign_eq, f.sign_eq]

/-- The identity of `S²`, from the marked sphere with tangent `v` to that with tangent `w`. -/
def idEquiv {C : Type} (c : C) (ε : ℤˣ) (v w : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0)
    (hw : w ≠ 0) : (oneMarkedSphere c ε v hv).Equiv (oneMarkedSphere c ε w hw) where
  toHomeomorph := Homeomorph.refl _
  pointEquiv := Equiv.refl _
  map_point _ := rfl
  label_eq _ := rfl
  sign_eq _ := rfl

theorem sphereSign_refl_northPole : sphereSign refl northPole = northPole :=
  Subtype.ext (by ext i; fin_cases i <;> simp [sphereSign, signIso_apply, refl, northPole])

/-- The reflection `(x, y, z) ↦ (-x, y, z)` as a self-equivalence of the one-point sphere: it
fixes the north pole. -/
def reflEquiv {C : Type} (c : C) (ε : ℤˣ) (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) :
    (oneMarkedSphere c ε v hv).Equiv (oneMarkedSphere c ε v hv) where
  toHomeomorph := sphereSignHomeo refl
  pointEquiv := Equiv.refl _
  map_point _ := sphereSign_refl_northPole
  label_eq _ := rfl
  sign_eq _ := rfl

theorem standardSpherePoint_mem (m : ℕ) (j : Fin m) :
    CMarkedSurface.standardSpherePoint m j ∈ Metric.sphere (0 : E3) 1 := by
  have key : ∀ w : E3, w 2 = 1 / 2 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E3) 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm]
    refine norm_smul_inv_norm (𝕜 := ℝ) fun h => ?_
    rw [h] at hw
    norm_num at hw
  exact key _ (by simp)

theorem standardSpherePoint_pos (m : ℕ) (j : Fin m) :
    0 < CMarkedSurface.standardSpherePoint m j 2 := by
  have key : ∀ w : E3, w 2 = 1 / 2 → 0 < (‖w‖⁻¹ • w) 2 := by
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    rw [PiLp.smul_apply, hw, smul_eq_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw0)) (by norm_num)
  exact key _ (by simp)

/-- For `|t| = 2` the first point lies on the side `y > 0`: the points run from `(½, 1, 1)` towards
`(½, 0, 1)`. -/
theorem standardSpherePoint_two_zero_pos : 0 < (CMarkedSurface.standardSpherePoint 2 0) 1 := by
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → 0 < w 1 → 0 < (‖w‖⁻¹ • w) 1 :=
    fun w hw h1 => mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) h1
  refine key _ ?_ ?_
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at this
  · simp
    norm_num

/-- The two points of `S_t` for `|t| = 2`, on `S²`. -/
def twoPt (j : Fin 2) : S2 :=
  ⟨CMarkedSurface.standardSpherePoint 2 j, standardSpherePoint_mem 2 j⟩

theorem standardSpherePoint_two_one : CMarkedSurface.standardSpherePoint 2 1 =
    signIso rot (CMarkedSurface.standardSpherePoint 2 0) := by
  have key : ∀ w w' : E3, w' = signIso rot w → ‖w'‖⁻¹ • w' = signIso rot (‖w‖⁻¹ • w) := by
    rintro w _ rfl
    rw [LinearIsometryEquiv.norm_map, map_smul]
  exact key _ _ (by ext i; fin_cases i <;> simp [signIso_apply, rot] <;> norm_num)

theorem twoPt_one : twoPt 1 = sphereSign rot (twoPt 0) :=
  Subtype.ext standardSpherePoint_two_one

theorem sphereSign_rot_twoPt (j : Fin 2) :
    sphereSign rot (twoPt j) = twoPt (Equiv.swap 0 1 j) := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Equiv.swap_apply_left, twoPt_one]
  · rw [Equiv.swap_apply_right, twoPt_one, sphereSign_sphereSign]

theorem twoPt_injective : Function.Injective twoPt := by
  have h01 : twoPt 0 ≠ twoPt 1 := fun h => by
    have h1 := congrArg (fun x : S2 => (x : E3) 1) h
    rw [twoPt_one] at h1
    simp only [sphereSign, signIso_apply, rot] at h1
    have := standardSpherePoint_two_zero_pos
    change 0 < (twoPt 0 : E3) 1 at this
    norm_num at h1
    linarith
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h h01
  · exact absurd h.symm h01
  · rfl

/-- The tangent vector at `p_j` mapping to the projected `e_y`. -/
def twoTangent (j : Fin 2) : TangentSpace (𝓡 2) (twoPt j) :=
  (exists_inclDeriv_eq_projEy (twoPt j)).choose

theorem twoTangent_spec (j : Fin 2) : inclDeriv (twoPt j) (twoTangent j) = projEy (twoPt j) :=
  (exists_inclDeriv_eq_projEy (twoPt j)).choose_spec

theorem twoTangent_ne_zero (j : Fin 2) : twoTangent j ≠ 0 := fun h =>
  projEy_ne_zero (twoPt j : E3) (standardSpherePoint_pos 2 j)
    (by rw [← twoTangent_spec, h, map_zero])

theorem signIso_rot_twoTangent (p : Fin 2) :
    signIso rot (inclDeriv (twoPt p) (twoTangent p)) =
      inclDeriv (twoPt (Equiv.swap 0 1 p)) ((-1 : ℝ) • twoTangent (Equiv.swap 0 1 p)) := by
  rw [map_smul, twoTangent_spec, twoTangent_spec, signIso_rot_projEy, ← sphereSign_rot_twoPt p,
    neg_one_smul]
  rfl

/-- `S²` with the two points of `S_t` (`|t| = 2`), both labelled `(c, +)`, tangents mapping to
the projected `e_y`. -/
def twoPointSphere {C : Type*} (c : C) : CMarkedSurface C where
  surface := sphereSurface
  Point := Fin 2
  point := twoPt
  point_injective := twoPt_injective
  label _ := c
  sign _ := 1
  tangent := twoTangent
  tangent_ne_zero := twoTangent_ne_zero

/-- `V = ℚ²` in `FGModuleCat ℚ`. -/
abbrev V : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- `1`-dimensional undecorated data: one bulk label, no point labels. -/
def undecData : DefectData.{0} 1 :=
  (⟨(⟨PUnit, ⟨PUnit.unit⟩⟩ : {L : Type // Nonempty L}), PEmpty,
    ⟨fun x => x.elim, fun x => x.elim⟩⟩ : (defectLevel 0).NextData)

/-- `1`-dimensional data with one bulk label and one point label, `f₀ ≡ (unit, unit)`. -/
def pointData : DefectData.{0} 1 :=
  (⟨(⟨PUnit, ⟨PUnit.unit⟩⟩ : {L : Type // Nonempty L}), PUnit,
    ⟨fun _ _ => (PUnit.unit, PUnit.unit), fun _ => rfl⟩⟩ : (defectLevel 0).NextData)

/-- A nondegenerate `C`-marked surface: `S²` with one marked point. -/
def chartMarkedSphere : CMarkedSurface Bool :=
  oneMarkedSphere true 1 chartTangent (by
    change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0
    rw [Ne, PiLp.single_eq_zero_iff]
    exact one_ne_zero)

/-- A nondegenerate equivalence of `C`-marked surfaces: the rotation by `π` about the `z`-axis of
the two-point sphere, which swaps the marked points and negates their tangent vectors. -/
def swapEquiv {C : Type*} (c : C) : (twoPointSphere c).Equiv (twoPointSphere c) where
  toHomeomorph := sphereSignHomeo rot
  pointEquiv := (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
  map_point p := sphereSign_rot_twoPt p
  label_eq _ := rfl
  sign_eq _ := rfl

/-- A marked point never carries the zero tangent vector. -/
theorem tangent_ne_zero_of_marked {C : Type} (S : CMarkedSurface C) (p : S.Point) :
    S.tangent p ≠ 0 :=
  S.tangent_ne_zero p

/-- Equivalences preserve signs: the north pole labelled `(c, +)` is not equivalent to the north
pole labelled `(c, −)`. -/
theorem isEmpty_equiv_sign {C : Type} (c : C) (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) :
    IsEmpty ((oneMarkedSphere c 1 v hv).Equiv (oneMarkedSphere c (-1) v hv)) :=
  ⟨fun f => absurd (f.sign_eq ()) (show (-1 : ℤˣ) ≠ 1 by rw [Ne, Units.ext_iff]; norm_num)⟩

/-- The empty surface is not equivalent to the one-point sphere (no homeomorphism `∅ ≅ S²`). -/
theorem isEmpty_equiv_empty_oneMarkedSphere {C : Type} (c : C) (ε : ℤˣ)
    (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) :
    IsEmpty ((emptyMarkedSurface C).Equiv (oneMarkedSphere c ε v hv)) :=
  ⟨fun f => (f.toHomeomorph.symm northPole).elim⟩

/-- The identity `S² → S²` preserves tangent vectors up to the nonzero scalar `½` when the target
carries `2 v`. -/
theorem preservesTangents_scaleEquiv {C : Type} (c : C) (ε : ℤˣ)
    (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) (hv' : (2 : ℝ) • v ≠ 0) :
    (scaleEquiv c ε v hv hv').PreservesTangents := by
  intro p
  refine ⟨mdifferentiableAt_id, 1 / 2, by norm_num, ?_⟩
  change mfderiv (𝓡 2) (𝓡 2) id northPole v = (1 / 2 : ℝ) • (2 : ℝ) • v
  rw [mfderiv_id, smul_smul]
  norm_num

/-- The identity of `S²` does not preserve tangent vectors from `e₀` to the non-parallel `e₁`. -/
theorem not_preservesTangents_idEquiv {C : Type} (c : C) (ε : ℤˣ) (hv : chartTangent ≠ 0)
    (hw : (EuclideanSpace.single 1 1 : TangentSpace (𝓡 2) northPole) ≠ 0) :
    ¬ (idEquiv c ε chartTangent _ hv hw).PreservesTangents := by
  intro h
  obtain ⟨-, a, -, ha⟩ := h ()
  change mfderiv (𝓡 2) (𝓡 2) id northPole chartTangent =
    a • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) at ha
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at ha
  have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) ha
  simp [chartTangent] at this

theorem isAdmissible_refl (S : CMarkedSurface C) : (equivRefl S).IsAdmissible := by
  refine ⟨contMDiff_id, contMDiff_id, fun x b b' hb => ?_, fun p => ?_⟩
  · have : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i]
      exact congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x => L (b i))
        (mfderiv_id (I := 𝓡 2) (x := x))
    subst this
    rfl
  · refine ⟨mdifferentiableAt_id, 1, one_ne_zero, ?_⟩
    change mfderiv (𝓡 2) (𝓡 2) id (S.point p) (S.tangent p) = (1 : ℝ) • S.tangent p
    rw [mfderiv_id, one_smul]
    rfl

theorem isAdmissible_trans {f : S.Equiv S'} {g : S'.Equiv S''} (hf : f.IsAdmissible)
    (hg : g.IsAdmissible) : (equivTrans f g).IsAdmissible := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  have hD : ∀ x v, mfderiv (𝓡 2) (𝓡 2) (equivTrans f g).toHomeomorph x v =
      mfderiv (𝓡 2) (𝓡 2) g.toHomeomorph (f.toHomeomorph x)
        (mfderiv (𝓡 2) (𝓡 2) f.toHomeomorph x v) := fun x v =>
    mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (x := x) (g := g.toHomeomorph)
      (f := f.toHomeomorph) (hg1.mdifferentiableAt (by simp)) (hf1.mdifferentiableAt (by simp)) v
  refine ⟨hg1.comp hf1, hf2.comp hg2, fun x b b'' hb'' => ?_, fun p => ?_⟩
  · let b' := b.map (derivEquiv f.toHomeomorph hf1 hf2 x)
    exact (hf3 x b b' fun i => rfl).trans
      (hg3 (f.toHomeomorph x) b' b'' fun i => (hb'' i).trans (hD x (b i)))
  · obtain ⟨-, c, hc, hfc⟩ := hf4 p
    obtain ⟨-, c', hc', hgc⟩ := hg4 (f.pointEquiv p)
    refine ⟨(hg1.comp hf1).mdifferentiableAt (by simp), c' * c, mul_ne_zero hc' hc, ?_⟩
    have key : ∀ y (_ : y = S'.point (f.pointEquiv p)),
        mfderiv (𝓡 2) (𝓡 2) g.toHomeomorph y (S'.tangent (f.pointEquiv p)) =
          c' • S''.tangent (g.pointEquiv (f.pointEquiv p)) := by
      rintro _ rfl
      exact hgc
    rw [hD, hfc]
    refine ((mfderiv (𝓡 2) (𝓡 2) g.toHomeomorph (f.toHomeomorph (S.point p))).map_smul c
      (S'.tangent (f.pointEquiv p))).trans ?_
    rw [key _ (f.map_point p)]
    exact (smul_smul (α := TangentSpace (𝓡 2) (S''.point (g.pointEquiv (f.pointEquiv p)))) c c'
      _).trans (by rw [mul_comm]; rfl)

theorem isAdmissible_symm {f : S.Equiv S'} (hf : f.IsAdmissible) :
    (equivSymm f).IsAdmissible := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  refine ⟨hf2, by simpa [equivSymm] using hf1, fun y b b' hb' => ?_, fun p' => ?_⟩
  · obtain ⟨x, rfl⟩ := f.toHomeomorph.surjective y
    revert b' hb'
    rw [show (equivSymm f).toHomeomorph (f.toHomeomorph x) = x from
      f.toHomeomorph.symm_apply_apply x]
    intro b' hb'
    refine (hf3 x b' b fun i => ?_).symm
    rw [hb' i]
    exact (mfderiv_comp_symm f.toHomeomorph hf1 hf2 x (b i)).symm
  · obtain ⟨p, rfl⟩ := f.pointEquiv.surjective p'
    obtain ⟨-, c, hc, hfc⟩ := hf4 p
    refine ⟨hf2.mdifferentiableAt (by simp), c⁻¹, inv_ne_zero hc, ?_⟩
    have key : ∀ y, f.toHomeomorph (S.point p) = y → ∀ q, p = q →
        mfderiv (𝓡 2) (𝓡 2) f.toHomeomorph.symm y (S'.tangent (f.pointEquiv p)) =
          c⁻¹ • S.tangent q := by
      rintro _ rfl _ rfl
      have e : S'.tangent (f.pointEquiv p) = c⁻¹ • (c • S'.tangent (f.pointEquiv p)) :=
        (inv_smul_smul₀ hc _).symm
      rw [e, ← hfc]
      refine ((mfderiv (𝓡 2) (𝓡 2) f.toHomeomorph.symm (f.toHomeomorph (S.point p))).map_smul
        c⁻¹ _).trans ?_
      rw [mfderiv_symm_comp f.toHomeomorph hf1 hf2]
      rfl
    exact key _ (f.map_point p) _ (f.pointEquiv.symm_apply_apply p).symm

/-- The reflection `x ↦ -x` fixes the north pole and preserves a tangent vector mapping to `e_y`:
it is a tangent-preserving self-equivalence of `S_{((c, ε))}`. -/
theorem preservesTangents_reflEquiv {C : Type} (c : C) (ε : ℤˣ)
    (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0)
    (h : inclDeriv northPole v = EuclideanSpace.single 1 1) :
    (reflEquiv c ε v hv).PreservesTangents := by
  intro _
  refine ⟨(contMDiff_sphereSign refl).mdifferentiableAt (by simp), 1, one_ne_zero, ?_⟩
  change mfderiv (𝓡 2) (𝓡 2) (sphereSign refl) northPole v = (1 : ℝ) • v
  rw [mfderiv_sphereSign_eq refl northPole northPole sphereSign_refl_northPole v v ?_]
  · exact (one_smul ℝ v).symm
  · rw [h]
    ext i
    fin_cases i <;> simp [signIso_apply, refl]

/-- The reflection is not admissible: it reverses the orientation of `S²` (the tangent-preserving
reflection the RT action must not see). -/
theorem not_isAdmissible_reflEquiv {C : Type} (c : C) (ε : ℤˣ)
    (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0) : ¬ (reflEquiv c ε v hv).IsAdmissible :=
  fun h => not_isPreservedBy_sphereSign_refl h.2.2.1

/-- The rotation by `π` about the `z`-axis is admissible: an orientation-preserving
diffeomorphism sending each tangent vector to `-1` times the tangent at the image point. -/
theorem isAdmissible_swapEquiv {C : Type*} (c : C) : (swapEquiv c).IsAdmissible := by
  refine ⟨contMDiff_sphereSign rot, contMDiff_sphereSign rot, isPreservedBy_sphereSign_rot,
    fun p => ⟨(contMDiff_sphereSign rot).mdifferentiableAt (by simp), -1, by norm_num, ?_⟩⟩
  change mfderiv (𝓡 2) (𝓡 2) (sphereSign rot) (twoPt p) (twoTangent p) =
    (-1 : ℝ) • twoTangent ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) p)
  exact mfderiv_sphereSign_eq rot _ _ (sphereSign_rot_twoPt p) _ _ (signIso_rot_twoTangent p)

/-- The one point of `S_t` for `|t| = 1` is the north pole `(0, 0, 1)`, the centre of the top face
projected radially. -/
theorem standardSpherePoint_one_zero :
    CMarkedSurface.standardSpherePoint 1 0 = EuclideanSpace.single 2 (1 : ℝ) := by
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), w = (1 / 2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) →
      ‖w‖⁻¹ • w = EuclideanSpace.single 2 (1 : ℝ) := by
    rintro w rfl
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by norm_num), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact key _ (by ext i; fin_cases i <;> norm_num [PiLp.single_apply, Fin.ext_iff])

/-- `S²` with the north pole labelled `(c, ε)` and tangent `v` mapping to `e_y` is the standard
marked sphere `S_{((c, ε))}`. -/
theorem isStandardSphere_oneMarkedSphere {C : Type*} (c : C) (ε : ℤˣ)
    (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0)
    (h : inclDeriv northPole v = EuclideanSpace.single 1 1) :
    (oneMarkedSphere c ε v hv).IsStandardSphere [(c, ε)] := by
  have hp : ∀ j : Fin 1,
      CMarkedSurface.standardSpherePoint 1 j = EuclideanSpace.single 2 (1 : ℝ) := fun j => by
    rw [Subsingleton.elim j 0]; exact standardSpherePoint_one_zero
  refine ⟨((↑) : S2 → E3), Equiv.ofUnique Unit (Fin 1), contMDiff_coe_sphere,
    Subtype.val_injective, Subtype.range_coe,
    fun x => injective_mvfderiv_subtypeVal_sphere (n := 2) x, ?_, ?_⟩
  · intro x b
    refine (orientation_eq_orientationAt_iff x b).trans
      (iff_of_eq (congrArg (fun r : ℝ => 0 < r) ?_))
    change vol3 (Matrix.vecCons _ fun i => inclDeriv x (b i)) = vol3 _
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  · intro p
    refine ⟨(hp _).symm, rfl, 1, one_pos, ?_⟩
    have hq : CMarkedSurface.standardSpherePoint [(c, ε)].length (Equiv.ofUnique Unit (Fin 1) p) =
        EuclideanSpace.single 2 (1 : ℝ) := hp _
    have hi : inner ℝ (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg (by decide)]
      simp
    have key : ∀ q : EuclideanSpace ℝ (Fin 3), q = EuclideanSpace.single 2 (1 : ℝ) →
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
          (1 : ℝ) • (EuclideanSpace.single 1 1 -
            inner ℝ (EuclideanSpace.single 1 (1 : ℝ)) q • q) := by
      rintro q rfl
      simp [hi]
    exact h.trans (key _ hq)

/-- The standard sphere of the one-point tuple exists: some tangent vector at the north pole maps
to `e_y`. -/
theorem exists_isStandardSphere_one {C : Type*} (c : C) (ε : ℤˣ) :
    ∃ (v : TangentSpace (𝓡 2) northPole) (hv : v ≠ 0),
      (oneMarkedSphere c ε v hv).IsStandardSphere [(c, ε)] := by
  have hmem : EuclideanSpace.single 1 (1 : ℝ) ∈ LinearMap.range
      (inclDeriv northPole : TangentSpace (𝓡 2) northPole →ₗ[ℝ] E3) := by
    rw [show LinearMap.range (inclDeriv northPole : TangentSpace (𝓡 2) northPole →ₗ[ℝ] E3) =
      (ℝ ∙ ((northPole : S2) : E3))ᗮ from range_mvfderiv_subtypeVal (n := 2) northPole]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [northPole, EuclideanSpace.inner_single_left]
  obtain ⟨v, hv⟩ := hmem
  have hv0 : v ≠ 0 := by
    rintro rfl
    have := congrArg (fun x : E3 => x 1) hv
    simp at this
  exact ⟨v, hv0, isStandardSphere_oneMarkedSphere c ε v hv0 hv⟩

/-- The one-point sphere is not the standard sphere of the empty tuple. -/
theorem not_isStandardSphere_nil {C : Type} (c : C) (ε : ℤˣ) (v : TangentSpace (𝓡 2) northPole)
    (hv : v ≠ 0) : ¬ (oneMarkedSphere c ε v hv).IsStandardSphere [] := by
  rintro ⟨φ, e, -⟩
  exact (e ()).elim0

/-- The standard marked sphere `S_{((true, +))}`: `S²` with the north pole labelled `(true, +)`
and its tangent vector mapping to `e_y`. -/
def standardOneSphere : CMarkedSurface Bool :=
  oneMarkedSphere true 1 (Classical.choose (exists_isStandardSphere_one true 1))
    (Classical.choose (Classical.choose_spec (exists_isStandardSphere_one true 1)))

theorem isStandardSphere_standardOneSphere : standardOneSphere.IsStandardSphere [(true, 1)] :=
  Classical.choose_spec (Classical.choose_spec (exists_isStandardSphere_one true 1))

/-- The two-point sphere is the standard marked sphere `S_{((c, +), (c, +))}`. -/
theorem isStandardSphere_twoPointSphere {C : Type*} (c : C) :
    (twoPointSphere c).IsStandardSphere [(c, 1), (c, 1)] := by
  refine ⟨((↑) : S2 → E3), Equiv.refl _, contMDiff_coe_sphere, Subtype.val_injective,
    Subtype.range_coe, fun x => injective_mvfderiv_subtypeVal_sphere (n := 2) x, ?_,
    fun p => ⟨rfl, ?_, 1, one_pos, ?_⟩⟩
  · intro x b
    refine (orientation_eq_orientationAt_iff x b).trans
      (iff_of_eq (congrArg (fun r : ℝ => 0 < r) ?_))
    change vol3 (Matrix.vecCons _ fun i => inclDeriv x (b i)) = vol3 _
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  · fin_cases p <;> rfl
  · exact (twoTangent_spec p).trans (one_smul ℝ _).symm

/-- A nondegenerate standard presentation: `S_{((true, +))}` (`S²`, one marked point) presented by
itself, `t = ((true, +))`, through the identity equivalence (admissible). -/
def onePtPresentation : standardOneSphere.StandardPresentation where
  tuple := [(true, 1)]
  sphere := standardOneSphere
  isStandard := isStandardSphere_standardOneSphere
  equiv := equivRefl _
  equiv_isAdmissible := isAdmissible_refl _

/-- `F(S_t) = Hom(𝟙, c_t) ≅ ⨂ᵢ cᵢ^{εᵢ}`. -/
def stateEquiv (t : List (FGModuleCat ℚ × ℤˣ)) :
    ReshetikhinTuraev.standardStateSpace ℚ t ≃ₗ[ℚ] ⨂[ℚ] i : Fin t.length, W (t.get i) :=
  (homUnitEquiv (tupleObject t)).trans (tensorListEquiv t)

section VectFunctor

variable {C : Type*} {S S' S'' : CMarkedSurface C} {t t' t'' : List (C × ℤˣ)}

/-- The ordering of the marked points of a standard sphere `S_t` by the entries of `t`. -/
def pointOrder (h : S.IsStandardSphere t) : S.Point ≃ Fin t.length :=
  Classical.choose (Classical.choose_spec h)

theorem pointOrder_spec (h : S.IsStandardSphere t) (p : S.Point) :
    (S.label p, S.sign p) = t.get (pointOrder h p) :=
  ((Classical.choose_spec (Classical.choose_spec h)).2.2.2.2.2 p).2.1

/-- The permutation `Fin |t| ≃ Fin |t'|` by which `f : S_t → S_t'` moves the marked points. -/
def pointPerm (h : S.IsStandardSphere t) (h' : S'.IsStandardSphere t') (f : S.Equiv S') :
    Fin t.length ≃ Fin t'.length :=
  (pointOrder h).symm.trans (f.pointEquiv.trans (pointOrder h'))

theorem pointPerm_spec (h : S.IsStandardSphere t) (h' : S'.IsStandardSphere t')
    (f : S.Equiv S') (i : Fin t.length) : t'.get (pointPerm h h' f i) = t.get i := by
  have hp := pointOrder_spec h ((pointOrder h).symm i)
  rw [Equiv.apply_symm_apply] at hp
  rw [← hp, pointPerm, Equiv.trans_apply, Equiv.trans_apply, ← pointOrder_spec h',
    f.label_eq, f.sign_eq]

/-- An equivalence fixing every point of `Σ` fixes every marked point. -/
theorem pointEquiv_eq_self (f : S.Equiv S) (hf : ∀ x, f.toHomeomorph x = x) (p : S.Point) :
    f.pointEquiv p = p :=
  S.point_injective (by rw [← f.map_point, hf])

/-- Marked points move compatibly under a composite. -/
theorem pointEquiv_comp (f : S.Equiv S') (g : S'.Equiv S'') (fg : S.Equiv S'')
    (hfg : ∀ x, fg.toHomeomorph x = g.toHomeomorph (f.toHomeomorph x)) (p : S.Point) :
    fg.pointEquiv p = g.pointEquiv (f.pointEquiv p) :=
  S''.point_injective (by rw [← fg.map_point, hfg, f.map_point, g.map_point])

/-- The RT state-space functor on equivalences of standard marked spheres for the trivial modular
category `Vect_ℚ^fd`: `F(f)` permutes the tensor factors of `Hom(𝟙, c_t) ≅ ⨂ᵢ cᵢ^{εᵢ}` as `f`
permutes the marked points (the braiding of `Vect` is the flip, the twist trivial).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)); `C = Vect_ℚ^fd`, the trivial modular category. -/
def vectSphereFunctor : ReshetikhinTuraev.StandardSphereFunctor ℚ (C := FGModuleCat ℚ) where
  map {t t' _ _} h h' f _ := (stateEquiv t).trans
    ((perm t.get t'.get (pointPerm h h' f) (pointPerm_spec h h' f)).trans (stateEquiv t').symm)
  map_id {t _} h f _ hid := by
    rw [perm_eq_refl t.get _ _ (fun i => by simp [pointPerm, pointEquiv_eq_self f hid])]
    ext x
    simp
  map_comp {t t' t''} _ _ _ h h' h'' f g fg _ _ _ hc := by
    rw [perm_congr t.get t''.get (pointPerm h h'' fg) ((pointPerm h h' f).trans
      (pointPerm h' h'' g)) _ (fun i => by rw [Equiv.trans_apply, pointPerm_spec,
        pointPerm_spec]) (fun i => by simp [pointPerm, pointEquiv_comp f g fg hc]),
      perm_trans t.get t'.get t''.get _ _ (pointPerm_spec h h' f) (pointPerm_spec h' h'' g)]
    ext x
    simp

end VectFunctor

/-- `c_t` for `t = ((V, +), (V, −))` is `V ⊗ Vᘁ`: `c⁺ = c`, `c⁻` the dual, in the order of `t`. -/
theorem tupleObject_pos_neg : tupleObject [(V, 1), (V, -1)] = V ⊗ Vᘁ := rfl

/-- `c_∅ = 𝟙`. -/
theorem tupleObject_nil {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] :
    tupleObject ([] : List (C × ℤˣ)) = 𝟙_ C := rfl

/-- `F(S_{((V, +))}) = Hom(𝟙, V)` as a `ℚ`-module (Mathlib's `ModuleCat.of`). -/
theorem standardStateSpace_singleton :
    ReshetikhinTuraev.standardStateSpace ℚ [(V, 1)] = ModuleCat.of ℚ (𝟙_ (FGModuleCat ℚ) ⟶ V) :=
  rfl

/-- `F(S_∅) = End(𝟙) = ℚ` is one-dimensional. -/
theorem finrank_standardStateSpace_nil :
    Module.finrank ℚ (ReshetikhinTuraev.standardStateSpace ℚ ([] : List (FGModuleCat ℚ × ℤˣ))) =
      1 :=
  (LinearEquiv.finrank_eq (homUnitEquiv (tupleObject ([] : List (FGModuleCat ℚ × ℤˣ))))).trans
    (Module.finrank_self ℚ)

/-- The empty surface has no standard presentation (`S_t` is a sphere). -/
theorem isEmpty_standardPresentation_empty {C : Type} :
    IsEmpty (emptyMarkedSurface C).StandardPresentation := by
  refine ⟨fun P => ?_⟩
  obtain ⟨φ, e, -, -, hr, -⟩ := P.isStandard
  have : EuclideanSpace.single 2 (1 : ℝ) ∈ range φ := by rw [hr]; simp
  obtain ⟨y, -⟩ := this
  exact (P.equiv.toHomeomorph y).elim

/-- The transition `S_{t_P} → S_{t_Q}` between two presentations. -/
def transition (P Q : S.StandardPresentation) : P.sphere.Equiv Q.sphere :=
  equivTrans P.equiv (equivSymm Q.equiv)

theorem isAdmissible_transition (P Q : S.StandardPresentation) :
    (transition P Q).IsAdmissible :=
  isAdmissible_trans P.equiv_isAdmissible (isAdmissible_symm Q.equiv_isAdmissible)

theorem transition_comm (P Q : S.StandardPresentation) (y : P.sphere.surface) :
    Q.equiv.toHomeomorph ((transition P Q).toHomeomorph y) = P.equiv.toHomeomorph y :=
  Q.equiv.toHomeomorph.apply_symm_apply _

section Presentation

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] {S : CMarkedSurface C}

/-- The projection of the RT state space of `S` to the component
of a presentation `P : S_t → S` is a linear isomorphism onto `F(S_t)`. -/
theorem bijective_proj_sphereStateSpace (F : ReshetikhinTuraev.StandardSphereFunctor k (C := C))
    (P : S.StandardPresentation) :
    Function.Bijective ((LinearMap.proj P).comp
      (ReshetikhinTuraev.sphereStateSpace k F S).subtype) := by
  have hx : ∀ x ∈ ReshetikhinTuraev.sphereStateSpace k F S, ∀ Q, x Q =
      F.map P.isStandard Q.isStandard (transition P Q) (isAdmissible_transition P Q) (x P) :=
    fun x hx Q => (hx P Q _ _ (transition_comm P Q)).symm
  refine ⟨fun x x' h => Subtype.ext (funext fun Q => ?_), fun v => ?_⟩
  · rw [hx x x.2 Q, hx x' x'.2 Q]
    exact congrArg _ h
  · refine ⟨⟨fun Q => F.map P.isStandard Q.isStandard (transition P Q)
      (isAdmissible_transition P Q) v, ?_⟩, ?_⟩
    · intro Q R g hg hc
      beta_reduce
      rw [F.map_comp P.isStandard Q.isStandard R.isStandard (transition P Q) g (transition P R)
        (isAdmissible_transition P Q) hg (isAdmissible_transition P R) fun y =>
          R.equiv.toHomeomorph.injective (by rw [transition_comm, hc, transition_comm])]
      rfl
    · exact LinearEquiv.congr_fun (F.map_id P.isStandard (transition P P) _ fun y =>
        P.equiv.toHomeomorph.symm_apply_apply y) v

end Presentation

/-- `S_{((V, +))}`: `S²` with the north pole labelled `(V, +)`, tangent mapping to `e_y`. -/
def vOneSphere : CMarkedSurface (FGModuleCat ℚ) :=
  oneMarkedSphere V 1 (Classical.choose (exists_isStandardSphere_one V 1))
    (Classical.choose (Classical.choose_spec (exists_isStandardSphere_one V 1)))

theorem isStandardSphere_vOneSphere : vOneSphere.IsStandardSphere [(V, 1)] :=
  Classical.choose_spec (Classical.choose_spec (exists_isStandardSphere_one V 1))

/-- `S_{((V, +))}` presented by itself. -/
def vOnePresentation : vOneSphere.StandardPresentation where
  tuple := [(V, 1)]
  sphere := vOneSphere
  isStandard := isStandardSphere_vOneSphere
  equiv := equivRefl _
  equiv_isAdmissible := isAdmissible_refl _

/-- The RT state space of `S_{((V, +))}` for `Vect_ℚ^fd` is `Hom(𝟙, V) ≅ V`, of dimension `2`. -/
theorem finrank_sphereStateSpace_vOneSphere :
    Module.finrank ℚ (ReshetikhinTuraev.sphereStateSpace ℚ vectSphereFunctor vOneSphere) = 2 :=
  (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _
    (bijective_proj_sphereStateSpace vectSphereFunctor vOnePresentation))).trans
    ((LinearEquiv.finrank_eq (homUnitEquiv V)).trans (Module.finrank_fin_fun ℚ))

/-- The RT state space of a one-point sphere labelled by `V` (`Hom(𝟙, V) ≠ 0`) is not zero. -/
theorem sphereStateSpace_vOneSphere_ne_bot :
    ReshetikhinTuraev.sphereStateSpace ℚ vectSphereFunctor vOneSphere ≠ ⊥ := fun h => by
  have := finrank_sphereStateSpace_vOneSphere
  rw [h, finrank_bot] at this
  exact absurd this (by norm_num)

/-- `t = ((V, +), (V, +))`. -/
abbrev tVV : List (FGModuleCat ℚ × ℤˣ) := [(V, 1), (V, 1)]

theorem tVV_get (i : Fin tVV.length) : tVV.get i = (V, 1) := by
  fin_cases i <;> rfl

/-- `c^+ = V` is `ℚ²`. -/
def wV : W (V, 1) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.refl ℚ _

theorem castW_symm_apply {x y : FGModuleCat ℚ × ℤˣ} (h : x = y) (v : W y) :
    (castW h).symm v = castW h.symm v := by
  subst h
  rfl

/-- The `i`-th coordinate of the `i`-th tensor factor of `V ⊗ V`. -/
def vvCoord (i : Fin tVV.length) : W (tVV.get i) →ₗ[ℚ] ℚ :=
  (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) i).comp
    (wV.toLinearMap.comp (castW (tVV_get i)).toLinearMap)

/-- `u ⊗ w ↦ u₀ w₁` on `V ⊗ V`. -/
def vvForm : (⨂[ℚ] i : Fin tVV.length, W (tVV.get i)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin tVV.length) ℚ).compLinearMap vvCoord)

theorem vvCoord_castW (i j : Fin tVV.length) (H : tVV.get i = tVV.get j) (u : Fin 2 → ℚ) :
    vvCoord j (castW H ((castW (tVV_get i)).symm (wV.symm u))) = u j := by
  simp only [vvCoord, LinearMap.comp_apply, LinearEquiv.coe_coe, castW_symm_apply, castW_castW,
    castW_self]
  rfl

/-- M9 killer: the RT action of `Vect_ℚ^fd` on the admissible point-swapping rotation of
`S_{((V, +), (V, +))}` is the flip of `V ⊗ V`, not the identity. -/
theorem vectSphereFunctor_map_swapEquiv_ne_refl :
    vectSphereFunctor.map (isStandardSphere_twoPointSphere V) (isStandardSphere_twoPointSphere V)
      (swapEquiv V) (isAdmissible_swapEquiv V) ≠ LinearEquiv.refl ℚ _ := by
  intro h
  have hS := isStandardSphere_twoPointSphere V
  have key : ∀ e : Equiv.Perm (Fin 2), e.symm.trans ((Equiv.swap 0 1).trans e) =
      Equiv.swap 0 1 := by decide
  have hσ : ∀ i, pointPerm hS hS (swapEquiv V) i = Equiv.swap (0 : Fin tVV.length) 1 i :=
    fun i => DFunLike.congr_fun (key (pointOrder hS)) i
  have hp : perm tVV.get tVV.get (Equiv.swap 0 1) (fun i => by rw [tVV_get, tVV_get]) =
      LinearEquiv.refl ℚ _ := by
    rw [← perm_congr tVV.get tVV.get _ _ (pointPerm_spec hS hS (swapEquiv V)) _ hσ]
    refine LinearEquiv.ext fun x => (stateEquiv tVV).symm.injective ?_
    have := LinearEquiv.congr_fun h ((stateEquiv tVV).symm x)
    simpa only [vectSphereFunctor, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.refl_apply] using this
  let m : ∀ i : Fin tVV.length, W (tVV.get i) := fun i =>
    (castW (tVV_get i)).symm (wV.symm (Pi.single i 1))
  have h1 : vvForm (PiTensorProduct.tprod ℚ m) = 1 := by
    rw [vvForm, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    refine (Fin.prod_univ_two _).trans ?_
    rw [show vvCoord 0 (m 0) = 1 from vvCoord_castW 0 0 rfl _,
      show vvCoord 1 (m 1) = 1 from vvCoord_castW 1 1 rfl _, one_mul]
  have h2 : vvForm (perm tVV.get tVV.get (Equiv.swap 0 1) (fun i => by rw [tVV_get, tVV_get])
      (PiTensorProduct.tprod ℚ m)) = 0 := by
    rw [perm_tprod, vvForm, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    refine (Fin.prod_univ_two _).trans ?_
    rw [vvCoord_castW, vvCoord_castW]
    simp
  rw [hp, LinearEquiv.refl_apply, h1] at h2
  exact one_ne_zero h2

/-- `undecData` is undecorated. -/
theorem isUndecorated_undecData : undecData.IsUndecorated :=
  ⟨fun j hj => match j, hj with
    | 0, _ => inferInstanceAs (IsEmpty PEmpty)
    | 1, hj => absurd rfl hj
    | _ + 2, _ => inferInstanceAs (IsEmpty PEmpty),
    ⟨inferInstanceAs (Unique PUnit)⟩⟩

/-- Data with a point label is not undecorated. -/
theorem not_isUndecorated_pointData : ¬ pointData.IsUndecorated :=
  fun h => (h.1 0 (by decide)).false (show pointData.labels 0 from PUnit.unit)

/-- A TQFT on undecorated data is a defect extension of itself. -/
theorem isDefectExtension_trivial_undecData (B : DefectBordismFamily.{0, 0, 0} 0) :
    (DefectTQFT.trivial (B := B) (k := ℚ) undecData).IsDefectExtension
      fun _ => DefectTQFT.trivial (B := B) (k := ℚ) undecData := by
  intro α
  refine ⟨isUndecorated_undecData, 𝟙 _, fun _ => rfl,
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (B.mapId _).symm _, ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    (DefectTQFT.Hom.fiber (𝟙 (DefectTQFT.trivial (B := B) (k := ℚ) undecData))))

/-- A TQFT on decorated data is not a defect extension of any family containing itself: the
`Z_α` must be TQFTs on `Bord_{n+1}`. -/
theorem not_isDefectExtension_trivial_pointData (B : DefectBordismFamily.{0, 0, 0} 0) :
    ¬ (DefectTQFT.trivial (B := B) (k := ℚ) pointData).IsDefectExtension
      fun _ => DefectTQFT.trivial (B := B) (k := ℚ) pointData :=
  fun h => not_isUndecorated_pointData (h (show pointData.labels 1 from PUnit.unit)).1

end ReshetikhinTuraevDefectSanity

