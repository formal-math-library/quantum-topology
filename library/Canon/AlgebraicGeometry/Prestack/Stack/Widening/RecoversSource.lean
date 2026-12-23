import Canon.AlgebraicGeometry.Prestack.Stack.Sanity

universe w v u
open CategoryTheory Opposite Limits TopologicalSpace
open scoped TensorProduct
namespace AlgebraicGeometry

/-- The source's case (`Y = Spec k`, `k` a field): for a `k`-scheme `f : X ⟶ Spec k`,
`T_x(X/Spec k)` is the `κ(x)`-dual of `κ(x) ⊗ Ω_{O_{X,x}/k}`, with `O_{X,x}` a `k`-algebra through
`k → O_{Spec k, f x} → O_{X,x}`: the stalk of `Spec k` is `k`, so `Ω_{O_{X,x}/O_{Spec k, f x}}` is
`Ω_{O_{X,x}/k}`. No finiteness of `X` is used.
Catalogue: rt-def-tangent-space-algebraic-space-point. -/
theorem Scheme.Hom.nonempty_tangentSpace_linearEquiv_dual_kaehlerDifferential_field
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    letI : Algebra k (X.presheaf.stalk x) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom.toAlgebra
    Nonempty (f.TangentSpace x ≃ₗ[IsLocalRing.ResidueField (X.presheaf.stalk x)]
      Module.Dual (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (IsLocalRing.ResidueField (X.presheaf.stalk x) ⊗[X.presheaf.stalk x]
          KaehlerDifferential k (X.presheaf.stalk x))) := by
  let _ : Algebra k (X.presheaf.stalk x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x).hom.toAlgebra
  let A := (Spec (CommRingCat.of k)).presheaf.stalk (f x)
  let _ : Algebra A (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  let _ : Algebra k A :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f x) trivial).hom.toAlgebra
  have : IsScalarTower k A (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p : PrimeSpectrum (CommRingCat.of k) := f x
  have : p.asIdeal.IsPrime := p.isPrime
  have hU : p.asIdeal.primeCompl ≤ IsUnit.submonoid (CommRingCat.of k) := fun y hy =>
    (IsUnit.mem_submonoid_iff y).mpr (isUnit_iff_ne_zero.mpr fun h0 => hy (h0 ▸ zero_mem _))
  have hloc : Function.Surjective
      (algebraMap (CommRingCat.of k) (Localization.AtPrime p.asIdeal)) := fun s => by
    obtain ⟨r, hr⟩ := (IsLocalization.atUnits (CommRingCat.of k) p.asIdeal.primeCompl
      (S := Localization.AtPrime p.asIdeal) hU).surjective s
    exact ⟨r, hr⟩
  have hs : Function.Surjective (algebraMap k A) := by
    intro a
    obtain ⟨s, rfl⟩ : ∃ s, (Spec.stalkIso (CommRingCat.of k) p).inv.hom s = a :=
      ⟨(Spec.stalkIso (CommRingCat.of k) p).hom.hom a, by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]⟩
    obtain ⟨r, rfl⟩ := hloc s
    refine ⟨r, ?_⟩
    exact (congrArg (fun g => CommRingCat.Hom.hom g r)
      (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of k) (x := p))).symm
  have : Algebra.FormallyUnramified k A :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId _ _) hs
  have h0 : ∀ t, KaehlerDifferential.mapBaseChange k A (X.presheaf.stalk x) t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have hinj : Function.Injective (KaehlerDifferential.map k A (X.presheaf.stalk x)
      (X.presheaf.stalk x)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : w ∈ LinearMap.ker (KaehlerDifferential.map k A (X.presheaf.stalk x)
        (X.presheaf.stalk x)) := hw
    rw [← KaehlerDifferential.range_mapBaseChange] at hw'
    obtain ⟨t, rfl⟩ := hw'
    exact h0 t
  let e := LinearEquiv.ofBijective _ ⟨hinj, KaehlerDifferential.map_surjective k A
    (X.presheaf.stalk x)⟩
  exact ⟨(LinearEquiv.baseChange (X.presheaf.stalk x)
    (IsLocalRing.ResidueField (X.presheaf.stalk x)) _ _ e).dualMap⟩

end AlgebraicGeometry
