/-
Affine torsors bundled, with the maps over maps of the bases.
-/
import Canon.Lemmas.AffineGroup.Torsor.Isom

/-!
# Maps of affine torsors over maps of bases

An affine torsor over `Spec B` is here a comodule algebra over `B` with the torsor property, and a
map over `ψ : B → B'` is an equivariant algebra map compatible with `ψ`.  Such a map exhibits the
target as the base change of the source: maps out of the source extend uniquely to it.

## Main definitions

* `HopfAlgebra.AffineTorsor k H B`: a torsor under `Spec H` over `Spec B`.
* `HopfAlgebra.AffineTorsor.Hom ψ T T'`: a map over `ψ`.
* `HopfAlgebra.AffineTorsor.baseChange`: the base change, with `baseChangeHom`.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.bijective`: a map over the identity is bijective.
* `HopfAlgebra.AffineTorsor.Hom.existsUnique_extend`: the universal property of a map.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra

/-- A torsor under `Spec H` over the affine scheme `Spec B`, as a comodule algebra. -/
structure AffineTorsor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (B : Type u)
    [CommRing B] [Algebra k B] where
  /-- The functions on the torsor. -/
  A : Type u
  [commRing : CommRing A]
  [algebraBase : Algebra B A]
  [algebra : Algebra k A]
  [isScalarTower : IsScalarTower k B A]
  /-- The coaction. -/
  coaction : RightComodule k H A
  /-- The coaction is a map of algebras. -/
  isAlgebraCoaction : coaction.IsAlgebraCoaction
  /-- The torsor property. -/
  isTorsor : isAlgebraCoaction.IsTorsor B

namespace AffineTorsor

variable {k H B B' B'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']

instance instCommRing (T : AffineTorsor k H B) : CommRing T.A :=
  T.commRing

instance instAlgebraBase (T : AffineTorsor k H B) : Algebra B T.A :=
  T.algebraBase

instance instAlgebra (T : AffineTorsor k H B) : Algebra k T.A :=
  T.algebra

instance instIsScalarTower (T : AffineTorsor k H B) : IsScalarTower k B T.A :=
  T.isScalarTower

instance : CoeSort (AffineTorsor k H B) (Type u) :=
  ⟨A⟩

/-- A map of torsors over a map of bases `ψ`. -/
@[ext]
structure Hom (ψ : B →ₐ[k] B') (T : AffineTorsor k H B) (T' : AffineTorsor k H B') where
  /-- The map of functions. -/
  toAlgHom : T.A →ₐ[k] T'.A
  /-- It is equivariant. -/
  isEquivariant : T.coaction.IsEquivariant T'.coaction toAlgHom.toLinearMap
  /-- It lies over `ψ`. -/
  map_algebraMap : ∀ b, toAlgHom (algebraMap B T.A b) = algebraMap B' T'.A (ψ b)

namespace Hom

variable {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {T : AffineTorsor k H B}
  {T' : AffineTorsor k H B'} {T'' : AffineTorsor k H B''}

/-- The identity map of a torsor. -/
def id (T : AffineTorsor k H B) : Hom (AlgHom.id k B) T T where
  toAlgHom := AlgHom.id k T.A
  isEquivariant := LinearMap.ext fun a ↦ by
    simp [AlgHom.toLinearMap_id]
  map_algebraMap _ := rfl

/-- The composition of maps of torsors, over any name of the composition of the bases. -/
def comp (g : Hom ψ' T' T'') (f : Hom ψ T T') {χ : B →ₐ[k] B''} (hχ : ∀ b, χ b = ψ' (ψ b)) :
    Hom χ T T'' where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  isEquivariant := LinearMap.ext fun a ↦ by
    have h₁ : f.toAlgHom.toLinearMap.rTensor H (T.coaction.coact a) =
        T'.coaction.coact (f.toAlgHom a) := LinearMap.congr_fun f.isEquivariant a
    have h₂ : g.toAlgHom.toLinearMap.rTensor H (T'.coaction.coact (f.toAlgHom a)) =
        T''.coaction.coact (g.toAlgHom (f.toAlgHom a)) :=
      LinearMap.congr_fun g.isEquivariant (f.toAlgHom a)
    simp [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply, h₁, h₂]
  map_algebraMap b := by
    rw [AlgHom.comp_apply, f.map_algebraMap, g.map_algebraMap, hχ]

@[simp]
theorem id_toAlgHom (T : AffineTorsor k H B) : (id T).toAlgHom = AlgHom.id k T.A :=
  rfl

@[simp]
theorem comp_toAlgHom (g : Hom ψ' T' T'') (f : Hom ψ T T') {χ : B →ₐ[k] B''}
    (hχ : ∀ b, χ b = ψ' (ψ b)) : (g.comp f hχ).toAlgHom = g.toAlgHom.comp f.toAlgHom :=
  rfl

/-- A map over a map of bases that is a bijection is a bijection. -/
theorem bijective {ψ : B →ₐ[k] B} (hψ : ∀ b, ψ b = b) {T T' : AffineTorsor k H B}
    (f : Hom ψ T T') : Function.Bijective f.toAlgHom := by
  let g : T.A →ₐ[B] T'.A :=
    { f.toAlgHom.toRingHom with commutes' := fun b ↦ (f.map_algebraMap b).trans (by rw [hψ]) }
  exact T.isTorsor.bijective_of_isEquivariant T'.isTorsor g f.isEquivariant

/-- The inverse of a map over the identity. -/
def inv {ψ : B →ₐ[k] B} (hψ : ∀ b, ψ b = b) {T T' : AffineTorsor k H B} (f : Hom ψ T T') :
    Hom ψ T' T where
  toAlgHom := (AlgEquiv.ofBijective f.toAlgHom (f.bijective hψ)).symm.toAlgHom
  isEquivariant := by
    set e := AlgEquiv.ofBijective f.toAlgHom (f.bijective hψ)
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    have h : T.coaction.coact a =
        e.symm.toAlgHom.toLinearMap.rTensor H (e.toAlgHom.toLinearMap.rTensor H
          (T.coaction.coact a)) := by
      rw [← LinearMap.rTensor_comp_apply,
        show e.symm.toAlgHom.toLinearMap ∘ₗ e.toAlgHom.toLinearMap = LinearMap.id from
          LinearMap.ext e.symm_apply_apply, LinearMap.rTensor_id_apply]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [show e.symm.toAlgHom (e a) = a from e.symm_apply_apply a, h]
    exact congrArg _ (f.isEquivariant.apply a).symm
  map_algebraMap b := by
    refine (AlgEquiv.ofBijective f.toAlgHom (f.bijective hψ)).symm_apply_eq.mpr ?_
    exact ((f.map_algebraMap _).trans (by rw [hψ, hψ])).symm

/-- The inverse composed with the map is the identity. -/
theorem inv_apply_apply {ψ : B →ₐ[k] B} (hψ : ∀ b, ψ b = b) {T T' : AffineTorsor k H B}
    (f : Hom ψ T T') (a : T.A) : (f.inv hψ).toAlgHom (f.toAlgHom a) = a :=
  (AlgEquiv.ofBijective f.toAlgHom (f.bijective hψ)).symm_apply_apply a

/-- The map composed with the inverse is the identity. -/
theorem apply_inv_apply {ψ : B →ₐ[k] B} (hψ : ∀ b, ψ b = b) {T T' : AffineTorsor k H B}
    (f : Hom ψ T T') (a : T'.A) : f.toAlgHom ((f.inv hψ).toAlgHom a) = a :=
  (AlgEquiv.ofBijective f.toAlgHom (f.bijective hψ)).apply_symm_apply a

end Hom

/-- The base change of a torsor along a map of bases. -/
def baseChange (T : AffineTorsor k H B) (ψ : B →ₐ[k] B') : AffineTorsor k H B' :=
  letI : Algebra B B' := ψ.toAlgebra
  haveI : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  { A := B' ⊗[B] T.A
    coaction := (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := B')).relTensor
      (fun _ ↦ rfl) T.isAlgebraCoaction T.isTorsor.isInvariantOver
    isAlgebraCoaction := IsAlgebraCoaction.isAlgebraCoaction_relTensor _ _ _ _
    isTorsor := T.isTorsor.baseChange B' }

/-- The map from a torsor to its base change. -/
def baseChangeHom (T : AffineTorsor k H B) (ψ : B →ₐ[k] B') : Hom ψ T (T.baseChange ψ) :=
  letI : Algebra B B' := ψ.toAlgebra
  haveI : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  { toAlgHom := (Algebra.TensorProduct.includeRight : T.A →ₐ[B] B' ⊗[B] T.A).restrictScalars k
    isEquivariant := IsAlgebraCoaction.isEquivariant_relIncludeRight _ _ _ _
    map_algebraMap := fun b ↦ by
      show (1 : B') ⊗ₜ[B] algebraMap B T.A b = algebraMap B' (B' ⊗[B] T.A) (algebraMap B B' b)
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul'] }

namespace Hom

variable {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- Maps out of the source of a map of torsors extend uniquely to the target, which is thus the
base change. -/
theorem existsUnique_extend (f : Hom ψ T T') {χ : B' →ₐ[k] B''} {χ' : B →ₐ[k] B''}
    (hχ : ∀ b, χ' b = χ (ψ b)) {T'' : AffineTorsor k H B''} (g : Hom χ' T T'') :
    ∃! e : Hom χ T' T'', e.toAlgHom.comp f.toAlgHom = g.toAlgHom := by
  let _ : Algebra B B' := ψ.toAlgebra
  have : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let hT := isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := B')
  -- Maps out of `B' ⊗ T`.
  have hom : ∀ {C : Type u} [CommRing C] [Algebra k C] {χ₀ : B' →ₐ[k] C}
      {U : AffineTorsor k H C} {χ₁ : B →ₐ[k] C} (_ : ∀ b, χ₁ b = χ₀ (ψ b)) (u : Hom χ₁ T U),
      ∃ e : Hom χ₀ (T.baseChange ψ) U, ∀ b a,
        e.toAlgHom (b ⊗ₜ[B] a : B' ⊗[B] T.A) = algebraMap C U.A (χ₀ b) * u.toAlgHom a := by
    intro C _ _ χ₀ U χ₁ hc u
    let _ : Algebra B U.A := ((algebraMap C U.A).comp χ₁.toRingHom).toAlgebra
    let l : B' →ₐ[B] U.A :=
      { ((algebraMap C U.A).comp χ₀.toRingHom) with
        commutes' := fun b ↦ (congrArg (algebraMap C U.A) (hc b)).symm }
    let r : T.A →ₐ[B] U.A := { u.toAlgHom.toRingHom with commutes' := u.map_algebraMap }
    let L : B' ⊗[B] T.A →ₐ[B] U.A :=
      Algebra.TensorProduct.lift l r fun _ _ ↦ Commute.all _ _
    have hL : ∀ b a, L (b ⊗ₜ a) = algebraMap C U.A (χ₀ b) * u.toAlgHom a := fun b a ↦
      Algebra.TensorProduct.lift_tmul ..
    have : IsScalarTower k B U.A := .of_algebraMap_eq fun x ↦ by
      show algebraMap k U.A x = algebraMap C U.A (χ₁ (algebraMap k B x))
      rw [χ₁.commutes, ← IsScalarTower.algebraMap_apply k C U.A]
    refine ⟨⟨L.restrictScalars k, ?_, fun b ↦ ?_⟩, hL⟩
    · refine IsAlgebraCoaction.isEquivariant_of_relTensor hT (fun _ ↦ rfl) T.isAlgebraCoaction
        T.isTorsor.isInvariantOver U.isAlgebraCoaction (L.restrictScalars k)
        (LinearMap.ext fun b ↦ ?_) ?_
      · have hb : ∀ b, L (b ⊗ₜ 1) = algebraMap C U.A (χ₀ b) := fun b ↦ by
          rw [hL, map_one, mul_one]
        simpa [hb, trivialAlgebra_coact] using (U.isTorsor.isInvariantOver (χ₀ b)).symm
      · have e : ((L.restrictScalars k).comp ((Algebra.TensorProduct.includeRight :
            T.A →ₐ[B] B' ⊗[B] T.A).restrictScalars k)).toLinearMap = u.toAlgHom.toLinearMap :=
          LinearMap.ext fun a ↦ by simp [hL]
        exact e ▸ u.isEquivariant
    · show L (algebraMap B' (B' ⊗[B] T.A) b) = _
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, hL, map_one,
        mul_one]
  obtain ⟨c, hc⟩ := hom (χ₀ := AlgHom.id k B') (χ₁ := ψ) (fun _ ↦ rfl) f
  obtain ⟨d, hd⟩ := hom (χ₀ := χ) hχ g
  have hid : ∀ b : B', AlgHom.id k B' b = b := fun b ↦ AlgHom.id_apply b
  have hbij := c.bijective hid
  refine ⟨d.comp (c.inv hid) fun b ↦ congrArg χ (hid b).symm, AlgHom.ext fun a ↦ ?_, fun e he ↦ ?_⟩
  · have h1 : c.toAlgHom (1 ⊗ₜ[B] a : B' ⊗[B] T.A) = f.toAlgHom a :=
      (hc 1 a).trans (by simp)
    calc d.toAlgHom ((c.inv hid).toAlgHom (f.toAlgHom a))
        = d.toAlgHom (1 ⊗ₜ[B] a : B' ⊗[B] T.A) := by rw [← h1]; exact congrArg _ (inv_apply_apply ..)
      _ = g.toAlgHom a := (hd 1 a).trans (by simp)
  · refine Hom.ext (AlgHom.ext fun x ↦ ?_)
    obtain ⟨z, rfl⟩ := hbij.2 x
    refine Eq.trans ?_ (congrArg d.toAlgHom (inv_apply_apply hid c z)).symm
    refine DFunLike.congr_fun (f := e.toAlgHom.comp c.toAlgHom) (g := d.toAlgHom)
      (IsAlgebraCoaction.algHom_relTensor_ext (fun b ↦ ?_) fun a ↦ ?_) z
    · calc e.toAlgHom (c.toAlgHom (b ⊗ₜ[B] (1 : T.A) : B' ⊗[B] T.A))
          = e.toAlgHom (algebraMap B' T'.A b) := congrArg _ ((hc b 1).trans (by simp))
        _ = algebraMap B'' T''.A (χ b) := e.map_algebraMap b
        _ = d.toAlgHom (b ⊗ₜ[B] (1 : T.A) : B' ⊗[B] T.A) :=
          (by simp : _ = algebraMap B'' T''.A (χ b) * g.toAlgHom 1).trans (hd b 1).symm
    · calc e.toAlgHom (c.toAlgHom ((1 : B') ⊗ₜ[B] a : B' ⊗[B] T.A))
          = e.toAlgHom (f.toAlgHom a) := congrArg _ ((hc 1 a).trans (by simp))
        _ = g.toAlgHom a := DFunLike.congr_fun he a
        _ = d.toAlgHom ((1 : B') ⊗ₜ[B] a : B' ⊗[B] T.A) :=
          (by simp : _ = algebraMap B'' T''.A (χ 1) * g.toAlgHom a).trans (hd 1 a).symm

/-- Two maps out of the target that agree after a map of torsors agree. -/
theorem extend_unique (f : Hom ψ T T') {χ : B' →ₐ[k] B''} {T'' : AffineTorsor k H B''}
    {e e' : Hom χ T' T''} (h : e.toAlgHom.comp f.toAlgHom = e'.toAlgHom.comp f.toAlgHom) :
    e = e' :=
  (f.existsUnique_extend (fun _ ↦ rfl) (e.comp f (χ := χ.comp ψ) fun _ ↦ rfl)).unique rfl h.symm

end Hom

end AffineTorsor

end HopfAlgebra
