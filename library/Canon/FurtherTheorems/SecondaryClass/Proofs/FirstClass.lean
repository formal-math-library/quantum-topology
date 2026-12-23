/-
The first Mumford–Morita–Miller class of a closed surface and Meyer's signature.
-/
import Canon.Lemmas.StableMappingClass.Examples.CappedPushLifts
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.StableMappingClass.Kappa.CentralInjective
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.EulerModel
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.Existence
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.NonVanishing
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.Pairing
import Canon.FurtherTheorems.SecondaryClass.Proofs.ClosedSignature

/-!
# The first class of a closed surface is minus three times Meyer's signature

On a surface with one boundary circle, marked by the stabiliser of the surface word, the first
Mumford–Morita–Miller class of the closed surface is the pairing of a crossed homomorphism, and so
minus three times Meyer's signature.  A class of the closed surface is seen on the bordered one: the
Euler class is up to multiples the only class that vanishes there, and it has the value `2 - 2g` on
the fibre.  The directions of the boundary twist and of the intersection form agree.

## Main results

* `StableMappingClass.exists_signatureCocycle_eq`: the cocycle.
-/

open Set Topology Function AlgebraicTopology
open CategoryTheory hiding Aut
open FiniteTypeFoundations.MoritaCore
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointMap wordTwist)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- **Naturality for an Euler class read in a model.** -/
theorem IsKappaIntegral.map_eq_pow_smul {g i : ℕ} {A B M P P' : Type} [Group A] [Group B] [Group M]
    [Group P] [Group P'] {p : P →* M} {s : P →* P'} {ε : ℚ}
    {ψ : groupCohomology (Rep.trivial ℚ P' ℚ) 2} {κ₁ : groupCohomology (Rep.trivial ℚ M ℚ) (2 * i)}
    (h₁ : IsKappaIntegral p (groupCohomology.map s (𝟙 (Rep.trivial ℚ P ℚ)) 2 (ε • ψ)) g i κ₁)
    (hp : Surjective p) (hg : 2 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker) {q : A →* P}
    {f : B →* P} {r : B →* A} (hf : p.comp f = (p.comp q).comp r) (hε : ε * ε = 1)
    {κ : groupCohomology (Rep.trivial ℚ A ℚ) (2 * i)}
    (h : IsKappaIntegral r (groupCohomology.map (s.comp f) (𝟙 (Rep.trivial ℚ B ℚ)) 2 ψ) g i κ) :
    groupCohomology.map (p.comp q) (𝟙 (Rep.trivial ℚ A ℚ)) (2 * i) κ₁ = ε ^ i • κ := by
  have h' : ε • groupCohomology.map f (𝟙 (Rep.trivial ℚ B ℚ)) 2
      (groupCohomology.map s (𝟙 (Rep.trivial ℚ P ℚ)) 2 (ε • ψ)) =
      groupCohomology.map (s.comp f) (𝟙 (Rep.trivial ℚ B ℚ)) 2 ψ := by
    rw [map_hom_comp, map_smul, smul_smul, hε, one_smul]
  rw [← h'] at h
  have h2 := h₁.eq_pow_smul_map hp hg e hf hε h
  have h3 : ε ^ i * ε ^ i = 1 := by rw [← mul_pow, hε, one_pow]
  rw [h2, smul_smul, h3, one_smul]
  rfl

/-- The pull-back of the class of a cocycle of two variables. -/
theorem exists_map_H2π_eq {G H : Type} [Group G] [Group H] (f : H →* G)
    (z : groupCohomology.cocycles₂ (Rep.trivial ℚ G ℚ)) :
    ∃ z' : groupCohomology.cocycles (Rep.trivial ℚ H ℚ) 2,
      groupCohomology.map f (𝟙 (Rep.trivial ℚ H ℚ)) 2 (groupCohomology.H2π _ z) =
        groupCohomology.π _ 2 z' ∧
      ∀ x, groupCohomology.iCocycles (Rep.trivial ℚ H ℚ) 2 z' x = z (f (x 0), f (x 1)) := by
  obtain ⟨z', hz', h⟩ := map_π f ((groupCohomology.isoCocycles₂ (Rep.trivial ℚ G ℚ)).inv z)
  refine ⟨z', hz', fun x => (h x).trans ?_⟩
  exact congrFun (groupCohomology.isoCocycles₂_inv_comp_iCocycles_apply (Rep.trivial ℚ G ℚ) z)
    (f ∘ x)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {g : ℕ} {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}

/-- **The first class of a closed surface is represented by minus three times Meyer's
signature.** -/
theorem exists_signatureCocycle_eq (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (hge : IsGluingOn o o' e 0 1) (hxe : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t)
    {ev : groupCohomology (Rep.trivial ℚ (Surface.Mod o' ({x} : Set S')) ℚ) 2}
    (hev : IsExtensionClass cap t ev)
    {e₁ : groupCohomology (Rep.trivial ℚ (Surface.Mod o' (∅ : Set S')) ℚ) 2}
    (he₁ : IsKappaIntegral (forgetMarked o' ({x} : Set S')) ev g 1 e₁)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S'))} (hb : Surface.IsSymplecticBasis o' b) :
    ∃ z : groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o' (∅ : Set S')) ℚ),
      (∀ φ ψ, z (φ, ψ) = -3 * (Surface.HomeoMod.homologySignature o' b
        (Surface.Mod.toHomeoMod o' ∅ φ, Surface.Mod.toHomeoMod o' ∅ ψ) : ℚ)) ∧
      groupCohomology.H2π _ z = e₁ := by
  have := hS'.compactSpace
  have := hS'.connectedSpace
  have := hS'.pathConnectedSpace
  obtain ⟨c, hx, μ, E, t₀, ε, hci, hcr, hμ, hE, ht₀, hεt⟩ := exists_markedModel (o := o) hS hg
  obtain rfl := ht₀.eq_of_isPreconnected
    (isPathConnected_boundary_model_of_isOfType hS).isConnected.isPreconnected ht
  have : Nonempty S := ⟨c 1⟩
  have hT := twistKernel_of_mulEquiv hS hg hcr hx μ hμ E hE
  obtain ⟨ψ, hψ⟩ := Kappa.exists_twistClass hg
  obtain ⟨w, hw, hwv⟩ := Kappa.exists_kappaOne_pairing (ρ := E.toMonoidHom) hT hψ (by omega)
    E.surjective
  -- the Euler class in the model
  obtain ⟨Q, Φ, hQ, hΦ, hpoint⟩ :=
    exists_bundleModel hS hS' hg hge hxe hcap hci hcr hx μ hμ E hE hT
  have hEt : E t₀ = wordTwist g ^ (ε : ℤ) := Subtype.ext (by
    rw [hE, hεt, SubgroupClass.coe_zpow, Kappa.coe_wordTwist, map_zpow])
  have hclass := (hψ.zpow_unit ε).map_mulEquiv E.symm Q.symm (q' := cap) fun θ =>
    Q.injective (by rw [hQ, E.apply_symm_apply, Q.apply_symm_apply])
  rw [← hEt, E.symm_apply_apply] at hclass
  obtain rfl := hev.unique hclass
  have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hpt : Q.symm.symm.toMonoidHom.comp ((bundlePoint o o' x cap).comp Φ.toMonoidHom) =
      pointMap hT (Kappa.closedAction E.toMonoidHom) := MonoidHom.ext hpoint
  obtain ⟨-, -, -, -, ρ, -, -, -, -, -, -, -, -, -, -, hrange, hinj⟩ :=
    CappedPushes.exists_pushes hS hS' (by omega) hge hxe hcap ht₀ hev.1 hev.2.2.2.1
  have h := he₁.map_eq_pow_smul (forgetMarked_singleton_surjective o' x) hg
    ((MonoidHom.ofInjective (hinj hg)).trans (MulEquiv.subgroupCongr hrange)) (q := cap)
    (f := (bundlePoint o o' x cap).comp Φ.toMonoidHom) (r := SemidirectProduct.rightHom)
    (MonoidHom.ext fun y => (Φ y).2.symm.trans
      (congrArg (fun φ => forgetMarked o' {x} (cap φ)) (hΦ y))) hε (by rw [hpt]; exact hw)
  -- Meyer's signature as a cocycle
  have hsymp := fun φ => Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb
    (P := (∅ : Set S')) φ
  let z : groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o' (∅ : Set S')) ℚ) :=
    ⟨fun p => -3 * (Surface.HomeoMod.homologySignature o' b
        (Surface.Mod.toHomeoMod o' ∅ p.1, Surface.Mod.toHomeoMod o' ∅ p.2) : ℚ),
      (groupCohomology.mem_cocycles₂_iff _).2 fun φ ψ χ => by
        have h := (groupCohomology.mem_cocycles₂_iff _).1 (Surface.meyerCocycle_mem_cocycles₂ hsymp)
          (Surface.Mod.toHomeoMod o' ∅ φ) (Surface.Mod.toHomeoMod o' ∅ ψ)
          (Surface.Mod.toHomeoMod o' ∅ χ)
        rw [← map_mul (Surface.Mod.toHomeoMod o' ∅), ← map_mul (Surface.Mod.toHomeoMod o' ∅)] at h
        have key : ∀ a b c d : ℤ, a + b = c + d →
            -3 * (a : ℚ) + -3 * (b : ℚ) = -3 * (c : ℚ) + -3 * (d : ℚ) := fun a b c d h => by
          rw [← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add, h]
        exact key _ _ _ _ h⟩
  refine ⟨z, fun _ _ => rfl, ?_⟩
  obtain ⟨T, hv, hint⟩ := id he₁
  have hr : IsUnit (2 - 2 * (g : ℚ)) := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    exact (ne_of_lt (by linarith)).isUnit
  refine hev.injective_map_comp hint.1 hr hv ?_
  obtain ⟨z', hz', hzv⟩ := exists_map_H2π_eq ((forgetMarked o' {x}).comp cap) z
  obtain ⟨d, hd⟩ := exists_isCoreFun g
  rw [hz']
  refine Eq.trans ?_ h.symm
  rw [pow_one, ← map_smul, ← sub_eq_zero, ← map_sub, groupCohomology.TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
  refine ⟨fun y => -((ε : ℤ) : ℚ) * d (E (y 0)), ?_⟩
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles _ 2)).1 inferInstance
  rw [groupCohomology.iCocycles_toCocycles, groupCohomology.inhomogeneousCochains.d_def, map_sub,
    map_smul]
  funext y
  refine (d_one_apply (fun a => -((ε : ℤ) : ℚ) * d (E a)) y).trans ?_
  have hsig := homologySignature_extension hS hS' hg hge (isExtensionHom_forgetMarked_comp hge hcap)
    hci hcr hx μ hμ E hE ht hεt hb (y 0) (y 1)
  have hdy := hd (E (y 0)) (E (y 1))
  have hwy := hwv (y 0) (y 1)
  rw [show ![y 0, y 1] = y from funext fun i => by fin_cases i <;> rfl] at hwy
  rw [map_mul]
  change _ = groupCohomology.iCocycles _ 2 z' y - ((ε : ℤ) : ℚ) * groupCohomology.iCocycles _ 2 w y
  rw [hzv, hwy]
  change _ = -3 * ((_ : ℤ) : ℚ) - _ * (pairCocycle (E (y 0)) (E (y 1)) : ℚ)
  rw [hsig]
  push_cast
  linear_combination -((ε : ℤ) : ℚ) * hdy

end StableMappingClass
