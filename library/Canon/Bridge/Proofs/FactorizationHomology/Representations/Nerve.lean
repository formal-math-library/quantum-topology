/-
The nerve of the external product on finite-dimensional representations is fully faithful.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Generators
import Canon.Bridge.Proofs.FactorizationHomology.Representations.InternalHom
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseFamily

/-!
# Representations of a product are seen by external products

For small dense families of finite-dimensional representations of the two factors, a representation
of the product is determined, with its maps, by the linear maps out of the external products of
members of the families.
-/

universe u

open CategoryTheory Opposite TensorProduct

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {α : G ⟶ G₁} {β : G ⟶ G₂} (h : IsPointsProduct α β)
  {U₁ : CommAlgCat.{u} k} {w₁ : G₁.obj U₁} (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁)
  {𝒜 : Type u} [SmallCategory 𝒜] (i : 𝒜 ⥤ AlgebraicRep G₁)
  {ℬ : Type u} [SmallCategory ℬ] (j : ℬ ⥤ AlgebraicRep G₂)

variable (α β) in
/-- The external products of the members of two families. -/
abbrev externalFamily : 𝒜 × ℬ ⥤ AlgebraicRep G :=
  i.prod j ⋙ Functor.uncurry.obj (externalProduct α β)

theorem externalFamily_map_left {a a' : 𝒜} (f : a ⟶ a') (b : ℬ) :
    (externalFamily α β i j).map (Prod.mkHom f (𝟙 b)) =
      ((externalProduct α β).map (i.map f)).app (j.obj b) := by
  refine AlgebraicRep.hom_ext (TensorProduct.ext' fun v y ↦ ?_)
  show (i.map f).hom v ⊗ₜ[k] (j.map (𝟙 b)).hom y = (i.map f).hom v ⊗ₜ[k] y
  rw [j.map_id]
  rfl

theorem externalFamily_map_right (a : 𝒜) {b b' : ℬ} (g : b ⟶ b') :
    (externalFamily α β i j).map (Prod.mkHom (𝟙 a) g) =
      ((externalProduct α β).obj (i.obj a)).map (j.map g) := by
  refine AlgebraicRep.hom_ext (TensorProduct.ext' fun v y ↦ ?_)
  show (i.map (𝟙 a)).hom v ⊗ₜ[k] (j.map g).hom y = v ⊗ₜ[k] (j.map g).hom y
  rw [i.map_id]
  rfl

variable [∀ b, Module.Finite k (j.obj b).module]
  (hi : ∀ (V : AlgebraicRep G₁) (v : V.module),
    ∃ (a : 𝒜) (f : i.obj a ⟶ V) (x : (i.obj a).module), f.hom x = v)
  (hj : ∀ (V : AlgebraicRep G₂) (v : V.module),
    ∃ (b : ℬ) (f : j.obj b ⟶ V) (x : (j.obj b).module), f.hom x = v)

include hw₁ hi in
/-- Every map from a member of the second family is a partial map of one out of an external
product. -/
theorem exists_partialLeft_eq {X : AlgebraicRep G} {b : ℬ}
    (χ : j.obj b ⟶ (AlgebraicRep.restrict h.right).obj X) :
    ∃ (a : 𝒜) (ψ : ((externalProduct α β).obj (i.obj a)).obj (j.obj b) ⟶ X)
      (x : (i.obj a).module), partialLeft h ψ x = χ := by
  obtain ⟨a, f, x, hx⟩ := hi _ ((internalHomEquiv h X (j.obj b) hw₁).symm χ)
  refine ⟨a, (internalHomAdjEquiv h hw₁ (i.obj a)).symm f, x, ?_⟩
  rw [← internalHomEquiv_adjEquiv h hw₁, LinearEquiv.apply_symm_apply, hx,
    LinearEquiv.apply_symm_apply]

include h hw₁ hi hj in
theorem faithful_linearNerve_externalFamily :
    (linearNerve k (externalFamily α β i j)).Faithful := by
  refine ⟨fun {X Y f f'} e ↦ AlgebraicRep.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  obtain ⟨b, χ, y, rfl⟩ := hj ((AlgebraicRep.restrict h.right).obj X) x
  obtain ⟨a, ψ, v, rfl⟩ := exists_partialLeft_eq h hw₁ i j hi χ
  have hψ : ψ ≫ f = ψ ≫ f' := congr(($e).app (op (a, b)) ψ)
  exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom hψ) (v ⊗ₜ[k] y)

variable [i.IsDense] [j.IsDense]

include h hw₁ hi hj in
theorem full_linearNerve_externalFamily :
    (linearNerve k (externalFamily α β i j)).Full := by
  refine ⟨fun {X Y} τ ↦ ?_⟩
  let t (a : 𝒜) (b : ℬ) :
      (((externalProduct α β).obj (i.obj a)).obj (j.obj b) ⟶ X) →ₗ[k]
        (((externalProduct α β).obj (i.obj a)).obj (j.obj b) ⟶ Y) :=
    (τ.app (op (a, b))).hom
  have ht₁ {a a' : 𝒜} (f : a ⟶ a') (b : ℬ) (ψ) :
      t a b (((externalProduct α β).map (i.map f)).app (j.obj b) ≫ ψ) =
        ((externalProduct α β).map (i.map f)).app (j.obj b) ≫ t a' b ψ := by
    have := τ.naturality_apply (Prod.mkHom f (𝟙 b)).op ψ
    rw [← externalFamily_map_left i j f b]
    exact this
  have ht₂ (a : 𝒜) {b b' : ℬ} (g : b ⟶ b') (ψ) :
      t a b (((externalProduct α β).obj (i.obj a)).map (j.map g) ≫ ψ) =
        ((externalProduct α β).obj (i.obj a)).map (j.map g) ≫ t a b' ψ := by
    have := τ.naturality_apply (Prod.mkHom (𝟙 a) g).op ψ
    rw [← externalFamily_map_right i j a g]
    exact this
  let HX (b : ℬ) := internalHom h X (j.obj b) hw₁
  let HY (b : ℬ) := internalHom h Y (j.obj b) hw₁
  let N (b : ℬ) : (linearNerve k i).obj (HX b) ⟶ (linearNerve k i).obj (HY b) :=
    { app := fun a ↦ ModuleCat.ofHom (X := i.obj a.unop ⟶ HX b) (Y := i.obj a.unop ⟶ HY b)
        ((internalHomAdjEquiv h hw₁ (i.obj a.unop)).toLinearMap ∘ₗ t a.unop b ∘ₗ
          (internalHomAdjEquiv h hw₁ (i.obj a.unop)).symm.toLinearMap)
      naturality := fun a a' f ↦ by
        ext (u : i.obj a.unop ⟶ HX b)
        show internalHomAdjEquiv h hw₁ _ (t a'.unop b
            ((internalHomAdjEquiv h hw₁ _).symm (i.map f.unop ≫ u))) =
          i.map f.unop ≫ internalHomAdjEquiv h hw₁ _ (t a.unop b
            ((internalHomAdjEquiv h hw₁ _).symm u))
        rw [← internalHomAdjEquiv_natural, ← ht₁]
        congr 2
        rw [LinearEquiv.symm_apply_eq, internalHomAdjEquiv_natural,
          LinearEquiv.apply_symm_apply] }
  choose g hg using fun b ↦ (linearNerve k i).map_surjective (N b)
  have hg' (a : 𝒜) (b : ℬ) (ψ) :
      internalHomAdjEquiv h hw₁ (i.obj a) ψ ≫ g b = internalHomAdjEquiv h hw₁ (i.obj a) (t a b ψ) :=
    ((congr(($(hg b)).app (op a) (internalHomAdjEquiv h hw₁ (i.obj a) ψ)) :
      internalHomAdjEquiv h hw₁ (i.obj a) ψ ≫ g b = internalHomAdjEquiv h hw₁ (i.obj a)
        (t a b ((internalHomAdjEquiv h hw₁ (i.obj a)).symm
          (internalHomAdjEquiv h hw₁ (i.obj a) ψ))))).trans (by rw [LinearEquiv.symm_apply_apply])
  let σ (b : ℬ) : (j.obj b ⟶ (AlgebraicRep.restrict h.right).obj X) →ₗ[k]
      (j.obj b ⟶ (AlgebraicRep.restrict h.right).obj Y) :=
    (internalHomEquiv h Y (j.obj b) hw₁).toLinearMap ∘ₗ (g b).hom ∘ₗ
      (internalHomEquiv h X (j.obj b) hw₁).symm.toLinearMap
  have hσ (a : 𝒜) (b : ℬ) (ψ) (x : (i.obj a).module) :
      σ b (partialLeft h ψ x) = partialLeft h (t a b ψ) x := by
    rw [← internalHomEquiv_adjEquiv h hw₁ ψ, ← internalHomEquiv_adjEquiv h hw₁ (t a b ψ),
      ← hg' a b ψ]
    exact congrArg (fun z ↦ internalHomEquiv h Y (j.obj b) hw₁ ((g b).hom z))
      (LinearEquiv.symm_apply_apply _ _)
  let M : (linearNerve k j).obj ((AlgebraicRep.restrict h.right).obj X) ⟶
      (linearNerve k j).obj ((AlgebraicRep.restrict h.right).obj Y) :=
    { app := fun b ↦ ModuleCat.ofHom (σ b.unop)
      naturality := fun b b' f ↦ by
        ext (χ : j.obj b.unop ⟶ (AlgebraicRep.restrict h.right).obj X)
        show σ b'.unop (j.map f.unop ≫ χ) = j.map f.unop ≫ σ b.unop χ
        obtain ⟨a, ψ, x, rfl⟩ := exists_partialLeft_eq h hw₁ i j hi χ
        have hp : ∀ {Z : AlgebraicRep G}
            (φ : ((externalProduct α β).obj (i.obj a)).obj (j.obj b.unop) ⟶ Z),
            j.map f.unop ≫ partialLeft h φ x =
              partialLeft h (((externalProduct α β).obj (i.obj a)).map (j.map f.unop) ≫ φ) x :=
          fun φ ↦ AlgebraicRep.hom_ext (LinearMap.ext fun y ↦ rfl)
        rw [hp, hσ, hσ, hp, ht₂] }
  obtain ⟨f₂, hf₂⟩ := (linearNerve k j).map_surjective M
  have hf₂' {b : ℬ} (χ : j.obj b ⟶ (AlgebraicRep.restrict h.right).obj X) : χ ≫ f₂ = σ b χ :=
    congr(($hf₂).app (op b) χ)
  let φ : X.module →ₗ[k] Y.module := f₂.hom
  have hleft (R : CommAlgCat.{u} k) (p : G₁.obj R) (x : X.module) :
      φ.lTensor R (X.action R (h.left.app R p) (1 ⊗ₜ x)) =
        Y.action R (h.left.app R p) (1 ⊗ₜ φ x) := by
    obtain ⟨b, χ, y, rfl⟩ := hj ((AlgebraicRep.restrict h.right).obj X) x
    let P := internalEval h X (j.obj b) hw₁ y
    let Q := g b ≫ internalEval h Y (j.obj b) hw₁ y
    let v := (internalHomEquiv h X (j.obj b) hw₁).symm χ
    have hP : P.hom v = χ.hom y := by
      refine (internalEval_hom h X (j.obj b) hw₁ y v).trans ?_
      rw [LinearEquiv.apply_symm_apply]
    have hPQ : φ ∘ₗ P.hom = Q.hom := by
      refine LinearMap.ext fun z ↦ ?_
      refine (congrArg φ (internalEval_hom h X (j.obj b) hw₁ y z)).trans ?_
      refine Eq.trans ?_ (internalEval_hom h Y (j.obj b) hw₁ y ((g b).hom z)).symm
      refine (LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom
        (hf₂' (internalHomEquiv h X (j.obj b) hw₁ z))) y).trans ?_
      show (internalHomEquiv h Y (j.obj b) hw₁ ((g b).hom ((internalHomEquiv h X (j.obj b) hw₁).symm
        (internalHomEquiv h X (j.obj b) hw₁ z)))).hom y = _
      rw [LinearEquiv.symm_apply_apply]
    rw [← hP]
    have e := P.comm R p (1 ⊗ₜ v)
    have e' := Q.comm R p (1 ⊗ₜ v)
    refine (congrArg (φ.lTensor R) e.symm).trans ?_
    refine (LinearMap.lTensor_comp_apply R φ P.hom _).symm.trans ?_
    rw [hPQ]
    refine e'.trans ?_
    rw [← hPQ]
    rfl
  refine ⟨h.homOfFactors φ (fun R p z ↦ ?_) (fun R p z ↦ f₂.comm R p z), ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul r x =>
      have hs : ∀ (s : R) (w : R ⊗[k] X.module), φ.lTensor R (s • w) = s • φ.lTensor R w :=
        fun s w ↦ (φ.baseChange R).map_smul s w
      rw [show r ⊗ₜ[k] x = r • ((1 : R) ⊗ₜ[k] x) by rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul, hs, hs, map_smul, LinearMap.lTensor_tmul, hleft]
  · ext ⟨a, b⟩ (ψ : ((externalProduct α β).obj (i.obj a)).obj (j.obj b) ⟶ X)
    refine AlgebraicRep.hom_ext (TensorProduct.ext' fun v y ↦ ?_)
    have hψ : partialLeft h ψ v ≫ f₂ = partialLeft h (t a b ψ) v :=
      (hf₂' (partialLeft h ψ v)).trans (hσ a b ψ v)
    exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom hψ) y

end FactorizationHomology.Bridge

end
