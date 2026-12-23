import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology
import Mathlib.RingTheory.Flat.Basic

/-!
# Resolutions of a tensor product of ordinary algebras

For algebras `R` and `A` with `R` flat over the ground ring, the tensor product of semifree
resolutions of `R` and of `A` resolves `R ⊗ A`.

## Main definitions

* `CommDGAlgCat.tensorToOfAlgebra f g`: the map to `R ⊗ A`.

## Main results

* `CommDGAlgCat.surjective_tensorToOfAlgebra`, `CommDGAlgCat.exists_primitive_tensorToOfAlgebra`.
-/

universe u

open CategoryTheory DerivedGeometry
open scoped TensorProduct

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] {X Y : CommDGAlgCat.{u} k} (f : X ⟶ ofAlgebra k R) (g : Y ⟶ ofAlgebra k A)

variable (R A) in
/-- The tensor product of two algebras in degree zero, mapped to their tensor product. -/
def tensorOfAlgebra : tensor (ofAlgebra k R) (ofAlgebra k A) ⟶ ofAlgebra k (R ⊗[k] A) :=
  tensorDesc (ofAlgebraMap Algebra.TensorProduct.includeLeft)
    (ofAlgebraMap Algebra.TensorProduct.includeRight)

/-- The map of a tensor product to the tensor product of algebras. -/
def tensorToOfAlgebra : tensor X Y ⟶ ofAlgebra k (R ⊗[k] A) :=
  tensorMap f g ≫ tensorOfAlgebra R A

/-- The map on the first factor. -/
theorem tensorLeft_tensorToOfAlgebra : tensorLeft X Y ≫ tensorToOfAlgebra f g =
    f ≫ ofAlgebraMap Algebra.TensorProduct.includeLeft := by
  rw [tensorToOfAlgebra, ← Category.assoc, tensorLeft_tensorMap, Category.assoc, tensorOfAlgebra,
    tensorLeft_tensorDesc]

/-- The map on the second factor. -/
theorem tensorRight_tensorToOfAlgebra : tensorRight X Y ≫ tensorToOfAlgebra f g =
    g ≫ ofAlgebraMap Algebra.TensorProduct.includeRight := by
  rw [tensorToOfAlgebra, ← Category.assoc, tensorRight_tensorMap, Category.assoc, tensorOfAlgebra,
    tensorRight_tensorDesc]

/-- The map on a product of two elements. -/
theorem tensorToOfAlgebra_tm (x : X.obj.carrier) (y : Y.obj.carrier) :
    (tensorToOfAlgebra f g).hom.toAlgHom (tm x y) =
      (f.hom.toAlgHom x : R) ⊗ₜ[k] (g.hom.toAlgHom y : A) := by
  refine (tensorDescAlgHom_tm (A := ofAlgebra k R) (B := ofAlgebra k A)
    (C := ofAlgebra k (R ⊗[k] A)) _ _ (f.hom.toAlgHom x) (g.hom.toAlgHom y)).trans ?_
  change (f.hom.toAlgHom x ⊗ₜ[k] (1 : A)) * ((1 : R) ⊗ₜ[k] g.hom.toAlgHom y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {f g}

/-- The map to the tensor product of the algebras is surjective. -/
theorem surjective_tensorToOfAlgebra (hf : Function.Surjective f.hom.toAlgHom)
    (hg : Function.Surjective g.hom.toAlgHom) :
    Function.Surjective (tensorToOfAlgebra f g).hom.toAlgHom := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul r a =>
    obtain ⟨x, rfl⟩ := hf r
    obtain ⟨y, rfl⟩ := hg a
    exact ⟨tm x y, tensorToOfAlgebra_tm f g x y⟩
  | add z z' hz hz' =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨x', rfl⟩ := hz'
    exact ⟨x + x', map_add _ _ _⟩

/-- Over a flat algebra in degree zero, tensoring keeps acyclic kernels. -/
theorem exists_primitive_tensorToOfAlgebra_id [Module.Flat k R]
    (hker : ∀ a, g.hom.toAlgHom a = 0 → Y.obj.d a = 0 →
      ∃ c, g.hom.toAlgHom c = 0 ∧ Y.obj.d c = a)
    (a : TensorCarrier (ofAlgebra k R) Y)
    (ha : (tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g).hom.toAlgHom a = 0)
    (hda : tensorD (ofAlgebra k R) Y a = 0) :
    ∃ c, (tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g).hom.toAlgHom c = 0 ∧
      tensorD (ofAlgebra k R) Y c = a := by
  let G : Y.obj.carrier →ₗ[k] A := g.hom.toAlgHom.toLinearMap
  let φ : LinearMap.ker G →ₗ[k] Y.obj.carrier := Y.obj.d ∘ₗ (LinearMap.ker G).subtype
  let ψ : Y.obj.carrier →ₗ[k] Y.obj.carrier × A := LinearMap.prod Y.obj.d G
  have hex : Function.Exact φ ψ := by
    intro y
    constructor
    · intro hy
      obtain ⟨c, hc, hdc⟩ := hker y (congrArg Prod.snd hy) (congrArg Prod.fst hy)
      exact ⟨⟨c, LinearMap.mem_ker.2 hc⟩, hdc⟩
    · rintro ⟨c, rfl⟩
      refine Prod.ext (Y.obj.d_d _) ?_
      exact (g.hom.map_d _).trans rfl
  let e : R ⊗[k] Y.obj.carrier ≃ₗ[k] TensorCarrier (ofAlgebra k R) Y :=
    GradedTensorProduct.of k (ofAlgebra k R).obj.deg Y.obj.deg
  have he : ∀ (r : R) y, e (r ⊗ₜ y) = tm r y := fun _ _ => rfl
  have hD : ∀ z, tensorD (ofAlgebra k R) Y (e z) = e (Y.obj.d.lTensor R z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r y =>
      rw [LinearMap.lTensor_tmul, he, he, tensorD_tm y (mem_degreeZeroDeg_zero r),
        Int.negOnePow_zero, Units.val_one, one_smul]
      exact (congrArg (· + _) (zero_tm _)).trans (zero_add _)
    | add z z' hz hz' => rw [map_add, map_add, map_add, map_add, hz, hz']
  have hG : ∀ z, (tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g).hom.toAlgHom (e z) =
      G.lTensor R z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact map_zero _
    | tmul r y => exact tensorToOfAlgebra_tm (𝟙 (ofAlgebra k R)) g r y
    | add z z' hz hz' =>
      rw [map_add, map_add]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) hz hz')
  obtain ⟨z, rfl⟩ := e.surjective a
  have hψ : ψ.lTensor R z = 0 := by
    refine (TensorProduct.prodRight k k R Y.obj.carrier A).injective ?_
    rw [map_zero]
    have key : ∀ w, TensorProduct.prodRight k k R Y.obj.carrier A (ψ.lTensor R w) =
        (Y.obj.d.lTensor R w, G.lTensor R w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, Prod.mk_zero_zero]
      | tmul r y => simp [ψ]
      | add w w' hw hw' => simp [hw, hw']
    rw [key]
    refine Prod.ext (e.injective ?_) ?_
    · exact ((hD z).symm.trans hda).trans (map_zero e).symm
    · exact (hG z).symm.trans ha
  obtain ⟨c, hc⟩ := (Module.Flat.lTensor_exact R hex z).1 hψ
  refine ⟨e ((LinearMap.ker G).subtype.lTensor R c), ?_, ?_⟩
  · rw [hG, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  · rw [hD, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact congrArg e hc

/-- **The tensor product of resolutions resolves the tensor product.** -/
theorem exists_primitive_tensorToOfAlgebra [Module.Flat k R] (hY : IsSemifree Y)
    (hf : Function.Surjective f.hom.toAlgHom)
    (hfker : ∀ a, f.hom.toAlgHom a = 0 → X.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ X.obj.d c = a)
    (hg : Function.Surjective g.hom.toAlgHom)
    (hgker : ∀ a, g.hom.toAlgHom a = 0 → Y.obj.d a = 0 →
      ∃ c, g.hom.toAlgHom c = 0 ∧ Y.obj.d c = a)
    (a : TensorCarrier X Y) (ha : (tensorToOfAlgebra f g).hom.toAlgHom a = 0)
    (hda : tensorD X Y a = 0) :
    ∃ c, (tensorToOfAlgebra f g).hom.toAlgHom c = 0 ∧ tensorD X Y c = a := by
  have hf' := isHomologyBijective_of_surjective f hf hfker
  have h₁ : IsHomologyBijective (tensorMap f (𝟙 Y)) := by
    refine isHomologyBijective_of_bijective_homologyModuleMap _ fun n => ?_
    have h := bijective_homologyModuleMap_tensor (fun _ : Unit => f) hY (fun m =>
      ⟨fun x y e => (bijective_homologyModuleMap_of_isHomologyBijective hf' m).1 (congrFun e ()),
        fun z => by
          obtain ⟨x, hx⟩ := (bijective_homologyModuleMap_of_isHomologyBijective hf' m).2 (z ())
          exact ⟨x, funext fun _ => hx⟩⟩) n
    exact ⟨fun x y e => h.1 (funext fun _ => e),
      fun z => (h.2 fun _ => z).imp fun x hx => congrFun hx ()⟩
  have h₂ := isHomologyBijective_of_surjective (tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g)
    (surjective_tensorToOfAlgebra Function.surjective_id hg)
    (exists_primitive_tensorToOfAlgebra_id hgker)
  have hq : tensorMap f (𝟙 Y) ≫ tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g =
      tensorToOfAlgebra f g := by
    rw [tensorToOfAlgebra, tensorToOfAlgebra, ← Category.assoc, ← tensorMap_comp,
      Category.comp_id, Category.id_comp]
  have happ : ∀ x, (tensorToOfAlgebra f g).hom.toAlgHom x =
      (tensorToOfAlgebra (𝟙 (ofAlgebra k R)) g).hom.toAlgHom
        ((tensorMap f (𝟙 Y)).hom.toAlgHom x) := fun x => by
    rw [← hq]
    rfl
  obtain ⟨b', -, hb'⟩ := exists_primitive_tensorToOfAlgebra_id hgker
    ((tensorMap f (𝟙 Y)).hom.toAlgHom a) ((happ a).symm.trans ha)
    (((tensorMap f (𝟙 Y)).hom.map_d a).symm.trans
      ((congrArg _ hda).trans (map_zero _)))
  obtain ⟨b, hb⟩ := h₁.2 a hda ⟨b', hb'⟩
  obtain ⟨e', w, he', hew⟩ := h₂.1 ((tensorToOfAlgebra f g).hom.toAlgHom b) rfl
  obtain ⟨e, v, he, hev⟩ := h₁.1 e' he'
  refine ⟨b - e, ?_, ?_⟩
  · rw [map_sub]
    refine sub_eq_zero.2 (hew.symm.trans ?_)
    rw [happ e, ← hev, map_add, DGAlgCat.Hom.map_d]
    simp
  · exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) hb he).trans (sub_zero a))

end CommDGAlgCat
