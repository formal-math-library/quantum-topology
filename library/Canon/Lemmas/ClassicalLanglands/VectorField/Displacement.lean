import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.VectorField.Invariant

/-!
# Translating a point by an infinitesimal multiple of a tangent vector

Let `v` be a tangent vector at the identity of a group scheme `G` with invariant derivations `d`,
and `τ : Y → Spec k[ε]` a morphism, `t` the pullback of `ε`. The point `g · (τ ≫ v)` of `G` with
values in `Y` agrees with `g` on points and pulls a function `a` back to `g a + t g (d a)`.

## Main results

* `AlgebraicGeometry.point_mul_tangentPoint`: the formula on an affine test scheme.
* `ClassicalLanglands.preimage_mul_tangent`: the two morphisms agree on points.
* `ClassicalLanglands.appLE_mul_tangent`: pullback of functions.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TrivSqZeroExt

open scoped DualNumber MonObj

namespace AlgebraicGeometry

variable {k B C : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The image of `ε` squares to zero. -/
theorem map_eps_mul_self (ψ : k[ε] →ₐ[k] C) : ψ ε * ψ ε = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- A point of a chart times a tangent vector scaled by a function of square zero. -/
theorem point_mul_tangentPoint (v : TangentVector k G)
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
    (φ : B →ₐ[k] C) (ψ : k[ε] →ₐ[k] C) :
    ∃ Φ : B →ₐ[k] C, (∀ b, Φ b = φ b + ψ ε * φ (invariantDerivation j v b)) ∧
      specMap Φ ≫ j = specMap φ ≫ j * specMap ψ ≫ v.1 := by
  let ev : B[ε] →ₐ[k] C := DualNumber.lift ⟨(φ, ψ ε), map_eps_mul_self ψ, fun b => Commute.all _ _⟩
  have hev : ∀ x : B[ε], ev x = φ x.fst + ψ ε * φ x.snd := fun x => by
    simp only [ev, DualNumber.lift_apply_apply]
    ring
  have e₁ : ev.comp (inlAlgHom k B B) = φ := AlgHom.ext fun b => by simp [hev]
  have e₂ : ev.comp (dualNumberMap (Algebra.ofId k B)) = ψ := by
    refine DualNumber.algHom_ext ?_
    simp [hev, dualNumberMap]
  have sv : specMap (derivationLift (A := B) (invariantDerivation j v)) ≫ j =
      specMap (inlAlgHom k B B) ≫ j * specMap (dualNumberMap (Algebra.ofId k B)) ≫ v.1 :=
    invariantDerivation_spec j v
  refine ⟨ev.comp (derivationLift (A := B) (invariantDerivation j v)), fun b => ?_, ?_⟩
  · simp [hev, derivationLift]
  · rw [specMap_comp, Category.assoc, sv, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      ← specMap_comp, ← specMap_comp, e₁, e₂]

/-- A tangent vector scaled by zero is the identity. -/
theorem specMap_comp_tangent_of_eps_eq_zero (v : TangentVector k G) (ψ : k[ε] →ₐ[k] C)
    (h : ψ ε = 0) : specMap ψ ≫ v.1 = 1 := by
  have hψ : ψ = (Algebra.ofId k C).comp (fstHom k k k) :=
    DualNumber.algHom_ext (by simp [h])
  have hv : specMap (fstHom k k k) ≫ v.1 = 1 := v.2
  rw [hψ, specMap_comp, Category.assoc, hv, MonObj.comp_one]

end AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {G Y : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Pullback of functions as a map of algebras. -/
def pullSectionAlgHom (p : Y ⟶ G) {U : G.left.Opens} {V : Y.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) : Γ(G.left, U) →ₐ[k] Γ(Y.left, V) :=
  { pullSection p h with commutes' := pullSection_algebraMap p h }

/-- A morphism on an affine open into an affine open is the map of spectra of pullback. -/
theorem affineChart_comp_eq (p : Y ⟶ G) {U : G.left.Opens} {V : Y.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ p.left ⁻¹ᵁ U) :
    affineChart hV ≫ p = specMap (pullSectionAlgHom p h) ≫
      (show (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U))) ⟶ G from
        affineChart hU) :=
  Over.OverMorphism.ext (hU.SpecMap_appLE_fromSpec p.left hV h).symm

variable (τ : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))

/-- The pullback of `ε`. -/
abbrev epsSection : Γ(Y.left, ⊤) :=
  τ.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε)

/-- On an affine open a morphism to the dual numbers is given by the image of `ε`. -/
theorem exists_algHom_affineChart_comp {V : Y.left.Opens} (hV : IsAffineOpen V) :
    ∃ ψ : k[ε] →ₐ[k] Γ(Y.left, V),
      (show (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(Y.left, V))) ⟶ Y from
        affineChart hV) ≫ τ = specMap ψ ∧
      ψ ε = Y.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (epsSection τ) := by
  obtain ⟨φ, hφ⟩ := (algSpec.fullyFaithful.map_bijective _ _).2
    ((show (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(Y.left, V))) ⟶ Y from
      affineChart hV) ≫ τ)
  refine ⟨φ.unop.hom, hφ.symm, ?_⟩
  have h : Spec.map (CommRingCat.ofHom φ.unop.hom.toRingHom) = hV.fromSpec ≫ τ.left :=
    congrArg CommaMorphism.left hφ
  have h' := congr(Scheme.Hom.appTop $h ((Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε))
  have h'' : (Scheme.ΓSpecIso Γ(Y.left, V)).inv (φ.unop.hom ε) =
      hV.fromSpec.appTop (epsSection τ) :=
    (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.unop.hom.toRingHom)) ε)).trans h'
  rw [Scheme.Hom.appTop, IsAffineOpen.fromSpec_app_of_le (hU := hV) ⊤ le_top] at h''
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Y.left, V)).inv).1
  exact h''.trans (by rfl)

variable [GrpObj G] (v : TangentVector k G) (g : Y ⟶ G)

omit [GrpObj G] in
/-- Two morphisms which agree on a point over each point agree on the underlying spaces. -/
theorem preimage_eq_of_forall_exists_comp_eq {f f' : Y ⟶ G}
    (h : ∀ y : Y.left, ∃ (Z : Over (Spec (CommRingCat.of k))) (w : Z ⟶ Y),
      y ∈ Set.range w.left ∧ w ≫ f = w ≫ f') (U : G.left.Opens) :
    f.left ⁻¹ᵁ U = f'.left ⁻¹ᵁ U := by
  have key : ∀ y, f.left y = f'.left y := fun y => by
    obtain ⟨Z, w, ⟨z, rfl⟩, hw⟩ := h y
    exact congr($(congrArg Over.Hom.left hw) z)
  exact TopologicalSpace.Opens.ext (Set.ext fun y => by simp [key y])

/-- Over each point a tangent vector scaled by a function of square zero is the identity. -/
theorem exists_point_comp_tangent_eq_one (y : Y.left) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (w : Z ⟶ Y),
      y ∈ Set.range w.left ∧ w ≫ τ ≫ v.1 = 1 := by
  obtain ⟨V, hV, hyV, -⟩ :=
    Opens.isBasis_iff_nbhd.1 Y.left.isBasis_affineOpens (U := ⊤) (x := y) trivial
  obtain ⟨ψ, hψ, -⟩ := exists_algHom_affineChart_comp τ hV
  let q := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let r : Γ(Y.left, V) →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k _ _
  let jV : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(Y.left, V))) ⟶ Y :=
    affineChart hV
  refine ⟨_, specMap r ≫ jV, ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum q.ResidueField), ?_⟩, ?_⟩
  · change hV.fromSpec (PrimeSpectrum.comap r.toRingHom _) = y
    rw [show PrimeSpectrum.comap r.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ = hV.primeIdealOf ⟨y, hyV⟩ from
      PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField q)]
    exact hV.fromSpec_primeIdealOf _
  · have : (specMap r ≫ jV) ≫ τ = specMap (r.comp ψ) := by
      rw [specMap_comp, ← hψ, Category.assoc]
    rw [← Category.assoc, this, specMap_comp_tangent_of_eps_eq_zero v _
      (mul_self_eq_zero.1 (map_eps_mul_self (r.comp ψ)))]

/-- A morphism and its translate by an infinitesimal tangent vector agree on points. -/
theorem preimage_mul_tangent (U : G.left.Opens) :
    (g * (τ ≫ v.1)).left ⁻¹ᵁ U = g.left ⁻¹ᵁ U := by
  refine preimage_eq_of_forall_exists_comp_eq (fun y => ?_) U
  obtain ⟨Z, w, hy, hw⟩ := exists_point_comp_tangent_eq_one τ v y
  exact ⟨Z, w, hy, by rw [MonObj.comp_mul, hw, _root_.mul_one]⟩

/-- Pullback of a function by the translate. -/
theorem appLE_mul_tangent {U : G.left.Opens} (hU : IsAffineOpen U) {W : Y.left.Opens}
    (h : W ≤ (g * (τ ≫ v.1)).left ⁻¹ᵁ U) (h' : W ≤ g.left ⁻¹ᵁ U) (a : Γ(G.left, U)) :
    haveI := isOpenImmersion_affineChart hU
    (g * (τ ≫ v.1)).left.appLE U W h a = g.left.appLE U W h' a +
      Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (epsSection τ) *
        g.left.appLE U W h' (invariantDerivation (B := Γ(G.left, U)) (affineChart hU) v a) := by
  have := isOpenImmersion_affineChart hU
  refine eq_of_forall_affine (X := Y) fun V hVW hV => ?_
  simp only [restrictSections, AlgHom.coe_mk, ← ConcreteCategory.comp_apply, map_add, map_mul,
    Scheme.Hom.appLE_map, ← Functor.map_comp]
  let jU : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U))) ⟶ G :=
    affineChart hU
  let jV : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(Y.left, V))) ⟶ Y :=
    affineChart hV
  obtain ⟨ψ, hψ, hψε⟩ := exists_algHom_affineChart_comp τ hV
  obtain ⟨Φ, hΦ, hΦj⟩ := point_mul_tangentPoint v jU (pullSectionAlgHom g (hVW.trans h')) ψ
  have e : specMap (pullSectionAlgHom (g * (τ ≫ v.1)) (hVW.trans h)) ≫ jU = specMap Φ ≫ jU := by
    rw [hΦj, ← affineChart_comp_eq g hU hV (hVW.trans h'), ← hψ, Category.assoc]
    exact (affineChart_comp_eq (g * (τ ≫ v.1)) hU hV (hVW.trans h)).symm.trans
      (MonObj.comp_mul _ _ _)
  have : Mono jU.left := inferInstanceAs (Mono hU.fromSpec)
  have e' := DFunLike.congr_fun (congrArg (fun f => f.unop.hom) (algSpec.fullyFaithful.map_injective
    (Over.OverMorphism.ext ((cancel_mono jU.left).1 (congrArg CommaMorphism.left e))))) a
  refine e'.trans ((hΦ a).trans ?_)
  rw [hψε]
  rfl

end ClassicalLanglands
