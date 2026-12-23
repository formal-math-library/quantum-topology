import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.OverCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Points of smooth schemes lift along nilpotent thickenings of local schemes
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

/-- **Lifting of points of smooth schemes**: a point with values in a quotient of a local ring by a
nilpotent ideal comes from a point with values in the local ring. -/
theorem exists_lift_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] {B C : CommRingCat.{u}}
    [IsLocalRing B] [IsLocalRing C] (φ : B ⟶ C) (hφ : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom)) (b : Spec B ⟶ S) (c : Spec C ⟶ X)
    (w : c ≫ f = Spec.map φ ≫ b) : ∃ d : Spec B ⟶ X, Spec.map φ ≫ d = c ∧ d ≫ f = b := by
  let x := c (IsLocalRing.closedPoint C)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ U) hxU
  have e : V ≤ f ⁻¹ᵁ U := hVU
  have hb : b (IsLocalRing.closedPoint B) = f x := by
    have : IsLocalHom φ.hom := .of_surjective _ hφ
    have h : Spec.map φ (IsLocalRing.closedPoint C) = IsLocalRing.closedPoint B :=
      IsLocalRing.comap_closedPoint φ.hom
    exact (congrArg b h).symm.trans
      (congrArg (fun g : Spec C ⟶ S => g (IsLocalRing.closedPoint C)) w.symm)
  have hbU := range_subset_of_closedPoint_mem b U (hb ▸ hxU)
  have hcV := range_subset_of_closedPoint_mem c V hxV
  rw [← hU.range_fromSpec] at hbU
  rw [← hV.range_fromSpec] at hcV
  let β := Spec.preimage (IsOpenImmersion.lift hU.fromSpec b hbU)
  let γ := Spec.preimage (IsOpenImmersion.lift hV.fromSpec c hcV)
  have hβ : Spec.map β ≫ hU.fromSpec = b := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hγ : Spec.map γ ≫ hV.fromSpec = c := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hs : (f.appLE U V e).hom.Smooth := f.smooth_appLE hU hV e
  have hc : f.appLE U V e ≫ γ = β ≫ φ := by
    refine Spec.map_injective ?_
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hβ,
      hU.SpecMap_appLE_fromSpec f hV e, reassoc_of% hγ, w]
  let := (f.appLE U V e).hom.toAlgebra
  let := β.hom.toAlgebra
  let := (β ≫ φ).hom.toAlgebra
  have : Algebra.Smooth Γ(S, U) Γ(X, V) := hs
  let γ' : Γ(X, V) →ₐ[Γ(S, U)] C :=
    { γ.hom with commutes' := fun r => congrArg (fun g => g.hom r) hc }
  let φ' : B →ₐ[Γ(S, U)] C := { φ.hom with commutes' := fun r => rfl }
  let δ := Algebra.FormallySmooth.liftOfSurjective γ' φ' hφ hn
  refine ⟨Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hγ]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact Algebra.FormallySmooth.liftOfSurjective_apply γ' φ' hφ hn a
  · rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV e, ← Category.assoc, ← Spec.map_comp, ← hβ]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun a => δ.commutes a)

end ComplementaryLemmas
