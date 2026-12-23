import Canon.Lemmas.DerivedGeometry.SupportConditions.ExteriorKernel

/-!
# Maps of exterior algebras along maps of scalars

A map of algebras `f : C → C'` and a map of modules `w : W → W'` semilinear over it give a map of
the exterior algebras as dg algebras over the ground ring, functorially in the pair.

## Main definitions

* `DerivedGeometry.SupportConditions.exteriorMap f w hw`: the map.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions

section RingHom

variable {C C' : Type u} [CommRing C] [CommRing C'] {W W' : Type u} [AddCommGroup W] [Module C W]
  [AddCommGroup W'] [Module C' W'] (f : C →+* C') (w : W →+ W')
  (hw : ∀ c x, w (c • x) = f c • w x)

/-- The map of exterior algebras as rings. -/
noncomputable def exteriorRingHom : ExteriorAlgebra C W →+* ExteriorAlgebra C' W' :=
  letI : Algebra C (ExteriorAlgebra C' W') := Algebra.compHom _ f
  let l : W →ₗ[C] ExteriorAlgebra C' W' :=
    { toFun := fun x => ExteriorAlgebra.ι C' (w x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [hw, map_smul]
        rfl }
  (ExteriorAlgebra.lift C ⟨l, fun x => ExteriorAlgebra.ι_sq_zero (w x)⟩).toRingHom

theorem exteriorRingHom_ι (x : W) :
    exteriorRingHom f w hw (ExteriorAlgebra.ι C x) = ExteriorAlgebra.ι C' (w x) :=
  letI : Algebra C (ExteriorAlgebra C' W') := Algebra.compHom _ f
  ExteriorAlgebra.lift_ι_apply C _ _ x

theorem exteriorRingHom_algebraMap (c : C) :
    exteriorRingHom f w hw (algebraMap C (ExteriorAlgebra C W) c) =
      algebraMap C' (ExteriorAlgebra C' W') (f c) :=
  letI : Algebra C (ExteriorAlgebra C' W') := Algebra.compHom _ f
  AlgHom.commutes _ c

/-- The map is semilinear over the map of scalars. -/
theorem exteriorRingHom_smul (c : C) (a : ExteriorAlgebra C W) :
    exteriorRingHom f w hw (c • a) = f c • exteriorRingHom f w hw a := by
  rw [Algebra.smul_def, map_mul, exteriorRingHom_algebraMap, ← Algebra.smul_def]

/-- The map keeps the exterior powers. -/
theorem exteriorRingHom_mem {i : ℕ} {a : ExteriorAlgebra C W} (ha : a ∈ ⋀[C]^i W) :
    exteriorRingHom f w hw a ∈ ⋀[C']^i W' := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [exteriorRingHom_algebraMap]
    exact Submodule.algebraMap_mem _
  | add a b l _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem_mul m hm l a _ ha =>
    obtain ⟨x, rfl⟩ := hm
    rw [map_mul, exteriorRingHom_ι]
    exact (pow_succ' (LinearMap.range (ExteriorAlgebra.ι C' (M := W'))) l).ge
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ha)

end RingHom

variable {k : Type u} [CommRing k] {C C' C'' : Type u} [CommRing C] [Algebra k C] [CommRing C']
  [Algebra k C'] [CommRing C''] [Algebra k C'']
  {W W' W'' : Type u} [AddCommGroup W] [Module C W] [Module k W] [IsScalarTower k C W]
  [AddCommGroup W'] [Module C' W'] [Module k W'] [IsScalarTower k C' W']
  [AddCommGroup W''] [Module C'' W''] [Module k W''] [IsScalarTower k C'' W'']
  (f : C →ₐ[k] C') (w : W →+ W') (hw : ∀ c x, w (c • x) = f c • w x)

/-- The map of exterior algebras, as algebras over the ground ring. -/
noncomputable def exteriorAlgHom : ExteriorAlgebra C W →ₐ[k] ExteriorAlgebra C' W' where
  toRingHom := exteriorRingHom f.toRingHom w hw
  commutes' r := by
    change exteriorRingHom f.toRingHom w hw (algebraMap k (ExteriorAlgebra C W) r) = _
    rw [IsScalarTower.algebraMap_apply k C (ExteriorAlgebra C W), exteriorRingHom_algebraMap]
    change algebraMap C' (ExteriorAlgebra C' W') (f (algebraMap k C r)) = _
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem exteriorAlgHom_ι (x : W) :
    exteriorAlgHom f w hw (ExteriorAlgebra.ι C x) = ExteriorAlgebra.ι C' (w x) :=
  exteriorRingHom_ι f.toRingHom w hw x

theorem exteriorAlgHom_algebraMap (c : C) :
    exteriorAlgHom f w hw (algebraMap C (ExteriorAlgebra C W) c) =
      algebraMap C' (ExteriorAlgebra C' W') (f c) :=
  exteriorRingHom_algebraMap f.toRingHom w hw c

/-- **The map of exterior algebras on generators of degree one**, as dg algebras. -/
noncomputable def exteriorMap : exteriorDG k C W ⟶ exteriorDG k C' W' :=
  InducedCategory.homMk
    { toAlgHom := exteriorAlgHom f w hw
      map_mem := fun {n a} (ha : a ∈ exteriorDeg k C W n) => by
        change exteriorAlgHom f w hw a ∈ exteriorDeg k C' W' n
        rcases lt_or_ge n 0 with hn | hn
        · obtain rfl := eq_zero_of_mem_exteriorDeg k C W hn ha
          rw [map_zero]
          exact zero_mem _
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          exact mem_exteriorDeg.2 (exteriorRingHom_mem f.toRingHom w hw (mem_exteriorDeg.1 ha))
      map_d := fun _ => map_zero _ }

theorem exteriorMap_apply (a : ExteriorAlgebra C W) :
    (exteriorMap f w hw).hom.toAlgHom a = exteriorAlgHom f w hw a :=
  rfl

omit [Module k W] [IsScalarTower k C W] [Module k W'] [IsScalarTower k C' W'] in
/-- Ring maps out of an exterior algebra agree when they agree on scalars and generators. -/
theorem exterior_ringHom_ext {S : Type*} [Semiring S] {F G : ExteriorAlgebra C W →+* S}
    (h₀ : ∀ c, F (algebraMap C _ c) = G (algebraMap C _ c))
    (h₁ : ∀ x, F (ExteriorAlgebra.ι C x) = G (ExteriorAlgebra.ι C x)) : F = G := by
  refine RingHom.ext fun a => ?_
  induction a using CliffordAlgebra.induction with
  | algebraMap c => exact h₀ c
  | ι x => exact h₁ x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

variable {f w}

/-- The map of the identities is the identity. -/
theorem exteriorMap_id (f : C →ₐ[k] C) (w : W →+ W) (hw : ∀ c x, w (c • x) = f c • w x)
    (hf : ∀ c, f c = c) (hw' : ∀ x, w x = x) : exteriorMap f w hw = 𝟙 (exteriorDG k C W) := by
  refine InducedCategory.hom_ext (DGAlgCat.Hom.ext (AlgHom.coe_ringHom_injective
    (exterior_ringHom_ext (fun c => ?_) fun x => ?_)))
  · exact (exteriorAlgHom_algebraMap f w hw c).trans (congrArg _ (hf c))
  · exact (exteriorAlgHom_ι f w hw x).trans (congrArg _ (hw' x))

/-- The map of a composite is the composite of the maps. -/
theorem exteriorMap_comp (g : C' →ₐ[k] C'') (v : W' →+ W'') (hv : ∀ c x, v (c • x) = g c • v x)
    (gf : C →ₐ[k] C'') (vw : W →+ W'') (hvw : ∀ c x, vw (c • x) = gf c • vw x)
    (hgf : ∀ c, gf c = g (f c)) (h : ∀ x, vw x = v (w x)) :
    exteriorMap f w hw ≫ exteriorMap g v hv = exteriorMap gf vw hvw := by
  refine InducedCategory.hom_ext (DGAlgCat.Hom.ext (AlgHom.coe_ringHom_injective
    (exterior_ringHom_ext (fun c => ?_) fun x => ?_)))
  · refine (congrArg (exteriorAlgHom g v hv) (exteriorAlgHom_algebraMap f w hw c)).trans ?_
    rw [exteriorAlgHom_algebraMap, ← hgf]
    exact (exteriorAlgHom_algebraMap gf vw hvw c).symm
  · refine (congrArg (exteriorAlgHom g v hv) (exteriorAlgHom_ι f w hw x)).trans ?_
    rw [exteriorAlgHom_ι, ← h]
    exact (exteriorAlgHom_ι gf vw hvw x).symm

end DerivedGeometry.SupportConditions
