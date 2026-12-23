import Canon.Lemmas.ComplementaryLemmas.GradedModules.Symmetric
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Spheres in graded modules

The graded module `single k M` has the module `M` in degree `k` and zero elsewhere. The maps from
`single k R` to a graded module are its elements of degree `k`, and the tensor product of
`single k M` and `single l N` is `single (k + l) (M ⊗ N)`. So the graded modules `single k R` behave
like the spheres in stable homotopy theory.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules.GradedMod

variable {R : Type u} [CommRing R]

/-- Every element of `single k M` has degree `k`. -/
theorem mem_single_self {k : ℤ} {M : ModuleCat.{u} R} (v : M) : v ∈ (single k M).piece k :=
  mem_single.2 (Or.inl rfl)

/-- A map between graded modules in two different degrees is zero. -/
theorem single_hom_eq_zero {k l : ℤ} (h : k ≠ l) {M N : ModuleCat.{u} R}
    (f : single k M ⟶ single l N) : f = 0 :=
  hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
    (mem_single.1 (f.mem k v (mem_single_self v))).resolve_left h))

/-- The map of graded modules in degree `k` of a map of modules. -/
@[simps]
def singleMap (k : ℤ) {M N : ModuleCat.{u} R} (f : M ⟶ N) : single k M ⟶ single k N where
  toHom := f
  mem _ _ hv := mem_single.2
    ((mem_single.1 hv).imp_right fun h => (congrArg f.hom h).trans (map_zero f.hom))

/-- The isomorphism of graded modules in degree `k` of an isomorphism of modules. -/
@[simps]
def singleIso (k : ℤ) {M N : ModuleCat.{u} R} (e : M ≅ N) : single k M ≅ single k N where
  hom := singleMap k e.hom
  inv := singleMap k e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The tensor product of two graded modules in single degrees is one in the sum of the degrees. -/
def singleTensor {k l n : ℤ} (h : k + l = n) (M N : ModuleCat.{u} R) :
    single k M ⊗ single l N ≅ single n (M ⊗ N) :=
  isoMk (Iso.refl (M ⊗ N))
    (fun m t ht => by
      refine apply_mem_of_tmul (X := single k M) (Y := single l N) (N := (single n (M ⊗ N)).piece m)
        LinearMap.id (fun i j hij v hv w hw => mem_single.2 ?_) ht
      rcases mem_single.1 hv with rfl | rfl
      · rcases mem_single.1 hw with rfl | rfl
        · exact Or.inl (hij.symm.trans h)
        · exact Or.inr (tmul_zero _ v)
      · exact Or.inr (zero_tmul _ w))
    (fun m t ht => by
      rcases mem_single.1 ht with rfl | rfl
      · exact TensorProduct.induction_on t (Submodule.zero_mem _)
          (fun v w => tmul_mem (X := single k M) (Y := single l N) h (mem_single_self v)
            (mem_single_self w)) (fun _ _ => Submodule.add_mem _)
      · exact Submodule.zero_mem _)

/-- The isomorphism `singleTensor` is the identity on the tensor product of the modules. -/
@[simp]
theorem singleTensor_hom_toHom {k l n : ℤ} (h : k + l = n) (M N : ModuleCat.{u} R) :
    (singleTensor h M N).hom.toHom = 𝟙 (M ⊗ N) := rfl

variable (R) in
/-- The sphere of dimension `k` in graded modules: the ring in degree `k`. -/
def sphere (k : ℤ) : GradedMod R := single k (𝟙_ _)

/-- The maps from the sphere of dimension `k` to a graded module are its elements of degree `k`. -/
def sphereHomEquiv (k : ℤ) (X : GradedMod R) : (sphere R k ⟶ X) ≃+ X.piece k where
  toFun f := ⟨f.toHom (1 : R), f.mem k (1 : R) (mem_single_self (M := 𝟙_ _) (1 : R))⟩
  invFun v := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R X.carrier v.1), fun n r hr => by
    rcases mem_single.1 hr with rfl | rfl
    · exact (X.piece n).smul_mem _ v.2
    · exact (map_zero (LinearMap.toSpanSingleton R X.carrier v.1)).symm ▸ (X.piece n).zero_mem⟩
  left_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _)))
  right_inv v := Subtype.ext (one_smul R _)
  map_add' _ _ := rfl

/-- The product of the spheres of dimensions `k` and `l` is the sphere of dimension `k + l`. -/
def sphereAdd (k l : ℤ) : sphere R k ⊗ sphere R l ≅ sphere R (k + l) :=
  singleTensor rfl _ _ ≪≫ singleIso (k + l) (λ_ _)

/-- The isomorphism between two spheres of the same dimension is the identity of the ring. -/
theorem eqToHom_sphere_toHom {k l : ℤ} (h : k = l) :
    (eqToHom (congrArg (sphere R) h)).toHom = 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  subst h
  rfl

/-- The isomorphism `S⁰ ⊗ Sᵏ ≅ Sᵏ` is the left unitor. -/
theorem sphereAdd_zero_left (k : ℤ) : (sphereAdd (R := R) 0 k).hom =
    (λ_ (sphere R k)).hom ≫ eqToHom (congrArg (sphere R) (zero_add k).symm) := by
  refine hom_ext ?_
  rw [comp_toHom, eqToHom_sphere_toHom (zero_add k).symm]
  rfl

/-- The isomorphism `Sᵏ ⊗ S⁰ ≅ Sᵏ` is the right unitor. -/
theorem sphereAdd_zero_right (k : ℤ) : (sphereAdd (R := R) k 0).hom =
    (ρ_ (sphere R k)).hom ≫ eqToHom (congrArg (sphere R) (add_zero k).symm) := by
  refine hom_ext ?_
  rw [comp_toHom, eqToHom_sphere_toHom (add_zero k).symm]
  exact unitors_equal (C := ModuleCat.{u} R)

/-- The isomorphisms `Sᵏ ⊗ Sˡ ≅ Sᵏ⁺ˡ` are associative. -/
theorem sphereAdd_assoc (k l m : ℤ) :
    ((sphereAdd k l).hom ▷ sphere R m) ≫ (sphereAdd (k + l) m).hom =
      (α_ _ _ _).hom ≫ (sphere R k ◁ (sphereAdd l m).hom) ≫ (sphereAdd k (l + m)).hom ≫
        eqToHom (congrArg (sphere R) (add_assoc k l m).symm) := by
  refine hom_ext ?_
  rw [comp_toHom, comp_toHom, comp_toHom, comp_toHom,
    eqToHom_sphere_toHom (add_assoc k l m).symm]
  exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun (a b c : R) => smul_assoc a b c)

/-- The symmetry of `Sᵏ ⊗ Sˡ` is multiplication by `(-1)ᵏˡ` on `Sᵏ⁺ˡ`. -/
theorem sphereAdd_comm (k l : ℤ) : (β_ (sphere R k) (sphere R l)).hom ≫ (sphereAdd l k).hom =
    (k * l).negOnePow • ((sphereAdd k l).hom ≫ eqToHom (congrArg (sphere R) (add_comm k l))) := by
  refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (a b : R) => ?_))
  rw [Units.smul_def]
  change TensorProduct.lid R R (signFlip (sphere R k) (sphere R l) (a ⊗ₜ b)) =
    ((k * l).negOnePow : ℤ) • ((sphereAdd k l).hom ≫
      eqToHom (congrArg (sphere R) (add_comm k l))).toHom (a ⊗ₜ b)
  rw [comp_toHom, eqToHom_sphere_toHom (add_comm k l)]
  refine (congrArg (TensorProduct.lid R R) (signFlip_tmul (X := sphere R k) (Y := sphere R l)
    (mem_single_self (M := 𝟙_ _) a) (mem_single_self (M := 𝟙_ _) b))).trans ?_
  refine (map_smul (TensorProduct.lid R R) _ _).trans ?_
  change sign R (k * l) • (b * a) = ((k * l).negOnePow : ℤ) • (a * b)
  rw [sign_smul, mul_comm b a, Units.smul_def]

end ComplementaryLemmas.GradedModules.GradedMod

end
