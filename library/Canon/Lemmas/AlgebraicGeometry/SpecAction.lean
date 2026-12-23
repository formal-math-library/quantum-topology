import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.Points
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.OverCover
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Actions of affine monoid schemes

For a bialgebra `H` over `k` and a `k`-algebra `A`, a coassociative and counital map of algebras
`ρ : A → H ⊗ A` is an action of the monoid scheme `Spec H` on `Spec A`: `(ρ a)(g, x) = a (g x)`.
Actions on the members of an open cover that agree on the intersections glue.

## Main definitions and results

* `AlgebraicGeometry.SpecAction.productIso`: the product of affine schemes is the spectrum of the
  tensor product; an isomorphism of monoid schemes if the factors are monoid schemes.
* `AlgebraicGeometry.SpecAction.modObjOfCoaction`: the action given by `ρ`.
* `AlgebraicGeometry.SpecAction.exists_modObj`: the gluing of actions.
-/

noncomputable section

universe v u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SpecAction

open ComplementaryLemmas ComplementaryLemmas.CameralPresentation

/-- The identity is a cover. -/
theorem isOverCover_id {S : Scheme.{u}} (G : Over S) :
    IsOverCover fun _ : PUnit.{v + 1} => 𝟙 G where
  isOpenImmersion _ := inferInstanceAs (IsOpenImmersion (𝟙 G.left))
  exists_eq x := ⟨PUnit.unit, x, rfl⟩

variable {k : Type u} [CommRing k] {H A B : Type u} [CommRing H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {T : Over (Spec (.of k))}

/-- The morphism of spectra of a map of algebras. -/
def specMap (φ : A →ₐ[k] B) : specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ?_)
    exact φ.comp_algebraMap)

theorem comorphism_specMap (φ : A →ₐ[k] B) (f : T ⟶ specOver k B) (a : A) :
    comorphism (f ≫ specMap φ) a = comorphism f (φ a) := by
  have h : (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop ≫
      f.left.appTop = CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (.of B)).inv ≫
        f.left.appTop := (Scheme.ΓSpecIso_inv_naturality_assoc _ _).symm
  exact congrArg (fun g => g.hom a) h

section Pair

variable [Algebra k H]

variable (k H A) in
/-- The product of two affine schemes is the spectrum of the tensor product. -/
def productIso : specOver k H ⊗ specOver k A ≅ specOver k (H ⊗[k] A) :=
  Over.isoMk (pullbackSpecIso k H A) (pullbackSpecIso_hom_base _ _ _)

theorem productIso_hom_fst : (productIso k H A).hom ≫
    specMap (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] A) = fst _ _ :=
  Over.OverMorphism.ext (pullbackSpecIso_hom_fst _ _ _)

theorem productIso_hom_snd : (productIso k H A).hom ≫
    specMap (Algebra.TensorProduct.includeRight : A →ₐ[k] H ⊗[k] A) = snd _ _ :=
  Over.OverMorphism.ext (pullbackSpecIso_hom_snd _ _ _)

theorem comorphism_lift (f : T ⟶ specOver k H) (g : T ⟶ specOver k A) (h : H) (a : A) :
    comorphism (lift f g ≫ (productIso k H A).hom) (h ⊗ₜ a) = comorphism f h * comorphism g a := by
  have e : h ⊗ₜ[k] a = (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] A) h *
      (Algebra.TensorProduct.includeRight : A →ₐ[k] H ⊗[k] A) a := by simp
  rw [e, map_mul, ← comorphism_specMap, ← comorphism_specMap, Category.assoc, Category.assoc,
    productIso_hom_fst, productIso_hom_snd, lift_fst, lift_snd]

end Pair

variable (k H) in
/-- The spectrum of a bialgebra is a monoid scheme. -/
abbrev monObjSpecOver [Bialgebra k H] : MonObj (specOver k H) :=
  inferInstanceAs (MonObj ((Spec (.of H)).asOver (Spec (.of k))))

attribute [local instance] monObjSpecOver

section Action

variable [Bialgebra k H]

theorem comorphism_one (h : H) :
    comorphism (1 : T ⟶ specOver k H) h = scalars T (Coalgebra.counit h) := by
  have e : (1 : T ⟶ specOver k H).left =
      T.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k H).toRingHom) := rfl
  have e' : (Scheme.ΓSpecIso (.of H)).inv ≫ (1 : T ⟶ specOver k H).left.appTop =
      CommRingCat.ofHom (Bialgebra.counitAlgHom k H).toRingHom ≫
        (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop := by
    rw [e, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun g => g.hom h) e'

theorem comorphism_mul (f g : T ⟶ specOver k H) (h : H) : comorphism (f * g) h =
    comorphism (lift f g ≫ (productIso k H H).hom) (Coalgebra.comul h) := by
  have e : μ[specOver k H] = (productIso k H H).hom ≫ specMap (Bialgebra.comulAlgHom k H) :=
    Over.OverMorphism.ext mul_spec_asOver_spec_left
  rw [Hom.mul_def, e, ← Category.assoc, comorphism_specMap]
  rfl

/-- The morphism `Spec H × Spec A ⟶ Spec A` of a map `A → H ⊗ A`. -/
def coactionHom (ρ : A →ₐ[k] H ⊗[k] A) : specOver k H ⊗ specOver k A ⟶ specOver k A :=
  (productIso k H A).hom ≫ specMap ρ

theorem comorphism_coactionHom (ρ : A →ₐ[k] H ⊗[k] A) (g : T ⟶ specOver k H)
    (x : T ⟶ specOver k A) (a : A) : comorphism (lift g x ≫ coactionHom ρ) a =
      comorphism (lift g x ≫ (productIso k H A).hom) (ρ a) := by
  rw [coactionHom, ← Category.assoc, comorphism_specMap]

theorem lift_one_coactionHom {ρ : A →ₐ[k] H ⊗[k] A}
    (counit : ∀ a, TensorProduct.lid k A (Coalgebra.counit.rTensor A (ρ a)) = a)
    (x : T ⟶ specOver k A) : lift 1 x ≫ coactionHom ρ = x := by
  refine comorphism_injective (RingHom.ext fun a => ?_)
  rw [comorphism_coactionHom]
  refine Eq.trans ?_ (congrArg (comorphism x) (counit a))
  induction ρ a with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | tmul h b =>
    rw [comorphism_lift, comorphism_one, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      Algebra.smul_def, map_mul, comorphism_algebraMap]

theorem lift_mul_coactionHom {ρ : A →ₐ[k] H ⊗[k] A}
    (coassoc : ∀ a, TensorProduct.assoc k H H A (Coalgebra.comul.rTensor A (ρ a)) =
      ρ.toLinearMap.lTensor H (ρ a))
    (f g : T ⟶ specOver k H) (x : T ⟶ specOver k A) :
    lift (f * g) x ≫ coactionHom ρ = lift f (lift g x ≫ coactionHom ρ) ≫ coactionHom ρ := by
  refine comorphism_injective (RingHom.ext fun a => ?_)
  rw [comorphism_coactionHom, comorphism_coactionHom]
  let c := comorphism (lift f (lift g x ≫ (productIso k H A).hom) ≫
    (productIso k H (H ⊗[k] A)).hom)
  have h₁ (y : H ⊗[k] A) : comorphism (lift (f * g) x ≫ (productIso k H A).hom) y =
      c (TensorProduct.assoc k H H A (Coalgebra.comul.rTensor A y)) := by
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    | tmul h b =>
      rw [comorphism_lift, comorphism_mul, LinearMap.rTensor_tmul]
      induction Coalgebra.comul (R := k) h with
      | zero => simp
      | add y z hy hz => rw [map_add, TensorProduct.add_tmul, map_add, map_add, add_mul, hy, hz]
      | tmul h₁ h₂ =>
        rw [TensorProduct.assoc_tmul, comorphism_lift, comorphism_lift, comorphism_lift, mul_assoc]
  have h₂ (y : H ⊗[k] A) : comorphism (lift f (lift g x ≫ coactionHom ρ) ≫
      (productIso k H A).hom) y = c (ρ.toLinearMap.lTensor H y) := by
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | tmul h b =>
      rw [comorphism_lift, comorphism_coactionHom, LinearMap.lTensor_tmul, comorphism_lift]
      rfl
  rw [h₁, h₂, coassoc]

/-- A map of algebras that commutes with the coactions is equivariant. -/
theorem coactionHom_naturality {ρ : A →ₐ[k] H ⊗[k] A} {ρ' : B →ₐ[k] H ⊗[k] B} (φ : A →ₐ[k] B)
    (h : ∀ a, ρ' (φ a) = φ.toLinearMap.lTensor H (ρ a)) :
    coactionHom ρ' ≫ specMap φ = specOver k H ◁ specMap φ ≫ coactionHom ρ := by
  refine comorphism_injective (RingHom.ext fun a => ?_)
  have e : specOver k H ◁ specMap φ =
      lift (fst _ _) (snd (specOver k H) (specOver k B) ≫ specMap φ) := by
    ext <;> simp
  rw [comorphism_specMap, e, comorphism_coactionHom, ← Category.id_comp (coactionHom ρ'),
    ← lift_fst_snd, comorphism_coactionHom, h]
  induction ρ a with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul g b =>
    rw [LinearMap.lTensor_tmul, comorphism_lift, comorphism_lift, comorphism_specMap]
    rfl

/-- **The action of `Spec H` on `Spec A`** given by a coaction. -/
@[instance_reducible]
def modObjOfCoaction (ρ : A →ₐ[k] H ⊗[k] A)
    (counit : ∀ a, TensorProduct.lid k A (Coalgebra.counit.rTensor A (ρ a)) = a)
    (coassoc : ∀ a, TensorProduct.assoc k H H A (Coalgebra.comul.rTensor A (ρ a)) =
      ρ.toLinearMap.lTensor H (ρ a)) : ModObj (specOver k H) (specOver k A) :=
  modObjOfCover (isOverCover_id.{0} _) (isOverCover_id.{0} _) (coactionHom ρ)
    (fun _ => lift_one_coactionHom counit _)
    (fun _ _ _ _ f g x => by
      simpa using lift_mul_coactionHom coassoc f g x)

end Action

section Product

variable {H' : Type u} [CommRing H'] [Bialgebra k H] [Bialgebra k H']

theorem comorphism_productIso (f : T ⟶ specOver k H ⊗ specOver k H') (h : H) (h' : H') :
    comorphism (f ≫ (productIso k H H').hom) (h ⊗ₜ h') =
      comorphism (f ≫ fst _ _) h * comorphism (f ≫ snd _ _) h' := by
  rw [← comorphism_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

theorem mul_comp_productIso (f g : T ⟶ specOver k H ⊗ specOver k H') :
    (f * g) ≫ (productIso k H H').hom =
      (f ≫ (productIso k H H').hom) * (g ≫ (productIso k H H').hom) := by
  refine comorphism_injective (RingHom.ext fun y => ?_)
  rw [comorphism_mul]
  induction y with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul h h' =>
    rw [comorphism_productIso, MonObj.mul_comp, MonObj.mul_comp, comorphism_mul, comorphism_mul,
      TensorProduct.comul_tmul]
    induction Coalgebra.comul (R := k) h with
    | zero => simp
    | add y z hy hz => rw [map_add, add_mul, hy, hz, TensorProduct.add_tmul, map_add, map_add]
    | tmul a b =>
      induction Coalgebra.comul (R := k) h' with
      | zero => simp
      | add y z hy hz => rw [map_add, mul_add, hy, hz, TensorProduct.tmul_add, map_add, map_add]
      | tmul a' b' =>
        rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, comorphism_lift,
          comorphism_lift, comorphism_lift, comorphism_productIso, comorphism_productIso]
        ring

/-- The product of two affine monoid schemes is the spectrum of the tensor product, as a monoid. -/
instance : IsMonHom (productIso k H H').hom where
  one_hom := by
    refine comorphism_injective (RingHom.ext fun y => ?_)
    have e {M : Over (Spec (.of k))} [MonObj M] : η[M] = 1 := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [e, e, comorphism_one]
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | tmul h h' =>
      rw [comorphism_productIso, MonObj.one_comp, MonObj.one_comp, comorphism_one, comorphism_one,
        ← map_mul, TensorProduct.counit_tmul, mul_comm]
      rfl
  mul_hom := by
    have h := mul_comp_productIso (fst (specOver k H ⊗ specOver k H') _) (snd _ _)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp] at h
    rw [h]
    congr 1

end Product

section Glue

variable {S : Scheme.{u}}

variable {I : Type v} {U : I → Over S} {G X : Over S} [MonObj G] {j : ∀ i, U i ⟶ X}
  [∀ i, ModObj G (U i)]

/-- **Actions on the members of an open cover glue** if they agree on the intersections. -/
theorem exists_modObj (hj : IsOverCover j)
    (w : ∀ (i k : I) (T : Over S) (m : T ⟶ G) (a : T ⟶ U i) (b : T ⟶ U k),
      a ≫ j i = b ≫ j k → (m • a) ≫ j i = (m • b) ≫ j k) :
    ∃ _ : ModObj G X, ∀ i, IsModHom G (j i) := by
  have hd (i k : I) (T : Over S) (a : T ⟶ G ⊗ U i) (b : T ⟶ G ⊗ U k)
      (h : a ≫ (𝟙 G ⊗ₘ j i) = b ≫ (𝟙 G ⊗ₘ j k)) :
      a ≫ γ[G, U i] ≫ j i = b ≫ γ[G, U k] ≫ j k := by
    have h₁ : a ≫ fst _ _ = b ≫ fst _ _ := by
      simpa using congrArg (· ≫ fst _ _) h
    have h₂ : (a ≫ snd _ _) ≫ j i = (b ≫ snd _ _) ≫ j k := by
      simpa using congrArg (· ≫ snd _ _) h
    have e := w i k T (a ≫ fst _ _) _ _ h₂
    rw [Hom.smul_def, Hom.smul_def] at e
    have ha : lift (a ≫ fst _ _) (a ≫ snd _ _) = a := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have hb : lift (a ≫ fst _ _) (b ≫ snd _ _) = b := by
      rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    rwa [ha, hb, Category.assoc, Category.assoc] at e
  obtain ⟨act, hact⟩ := ((isOverCover_id.{v} G).tensorHom hj).exists_desc
    (fun p => γ[G, U p.2] ≫ j p.2) fun p q => hd p.2 q.2
  have key (i : I) (T : Over S) (m : T ⟶ G) (x : T ⟶ U i) :
      lift m (x ≫ j i) ≫ act = (m • x) ≫ j i := by
    have := congrArg (lift m x ≫ ·) (hact (PUnit.unit, i))
    simpa [Hom.smul_def] using this
  let : ModObj G X := modObjOfCover (isOverCover_id.{v} G) hj act
    (fun i => by simpa using key i _ 1 (𝟙 _))
    (fun _ _ i T g h x => by rw [key, key, key, mul_smul])
  exact ⟨this, fun i => ⟨(hact (PUnit.unit, i)).symm⟩⟩

end Glue

end AlgebraicGeometry.SpecAction
