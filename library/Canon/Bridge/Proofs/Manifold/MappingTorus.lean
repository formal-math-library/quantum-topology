/-
Mapping tori in the two parts of the library.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Manifold3.MappingTorusQuotient
import Canon.Other.Proofs.Manifold.MappingTorus

/-!
# Mapping tori in the two parts of the library

A mapping torus given by its projection, over oriented compact manifolds in any universe, gives a
mapping torus of the other part of the library over the copies of the two manifolds in the lowest universe.
The monodromy is conjugated and keeps its order.

## Main results

* `Manifold.Orientation.toOther_realLine`: the two standard orientations of the line agree.
* `Manifold3.IsMappingTorusQuotient.isMappingTorus_other`: the mapping torus of the other part of the library
  along orientation preserving diffeomorphisms.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

/-- The two standard orientations of the real line agree. -/
theorem Manifold.Orientation.toOther_realLine :
    Manifold3.realLineOrientation.toOther = Canon.ManifoldOrientation.real := by
  rw [Manifold3.realLineOrientation, Manifold.Orientation.toOther_ofModel]
  change Canon.ManifoldOrientation.ofVectorSpace _ =
    Canon.ManifoldOrientation.ofVectorSpace Canon.realOrientation
  congr 1

namespace Manifold3

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  [IsManifold (𝓡 d) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]

omit [IsManifold (𝓡 d) ∞ S] in
/-- An integer power of a conjugated diffeomorphism, as a permutation, is the conjugated power. -/
theorem toEquiv_conj_zpow {T : Type*} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] (f : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S)
    (Φ : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ T) (n : ℤ) (x : T) :
    (((Φ.symm.trans (f.trans Φ)).toEquiv : Equiv.Perm T) ^ n) x =
      Φ ((f.toHomeomorph ^ n) (Φ.symm x)) := by
  have h1 : ((Φ.symm.trans (f.trans Φ)).toEquiv : Equiv.Perm T) =
      Φ.toEquiv.permCongrHom (f.toEquiv : Equiv.Perm S) := rfl
  have h2 : ∀ (n : ℤ) (y : S), (f.toHomeomorph ^ n) y = ((f.toEquiv : Equiv.Perm S) ^ n) y := by
    intro n y
    induction n using Int.induction_on generalizing y with
    | zero => rfl
    | succ k hk =>
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Equiv.Perm.mul_apply, hk]
      rfl
    | pred k hk =>
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Equiv.Perm.mul_apply, hk]
      rfl
  rw [h1, ← map_zpow, h2]
  rfl

omit [IsManifold (𝓡 d) ∞ S] in
/-- The order of the conjugated diffeomorphism. -/
theorem toEquiv_conj_pow_eq_one {T : Type*} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] {f : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S}
    (Φ : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ T) {m : ℕ} (hm : ∀ x, f^[m] x = x) :
    ((Φ.symm.trans (f.trans Φ)).toEquiv : Equiv.Perm T) ^ m = 1 := by
  have h1 : ((Φ.symm.trans (f.trans Φ)).toEquiv : Equiv.Perm T) =
      Φ.toEquiv.permCongrHom (f.toEquiv : Equiv.Perm S) := rfl
  have h2 : (f.toEquiv : Equiv.Perm S) ^ m = 1 := Equiv.ext fun x => by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact hm x
  rw [h1, ← map_pow, h2, map_one]

/-- A mapping torus given by its projection is a mapping torus of the other part of the library, on any copies
of the two manifolds there. -/
theorem IsMappingTorusQuotient.isMappingTorus_other {f : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S} {p : S × ℝ → M}
    (hp : IsMappingTorusQuotient (𝓡 (d + 1)) f p) {oS : Manifold.Orientation (𝓡 d) S}
    {o : Manifold.Orientation (𝓡 (d + 1)) M}
    (hpo : (oS.prod realLineOrientation).Preserves o p)
    {T : Canon.ClosedOrientedManifold d} (Φ : S ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ T.carrier)
    (hΦ : oS.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)
    {N : Canon.ClosedOrientedManifold (d + 1)} (Ψ : M ≃ₘ^∞⟮𝓡 (d + 1), 𝓡 (d + 1)⟯ N.carrier)
    (hΨ : o.Preserves (Manifold.Orientation.ofOther N.orientation) Ψ) :
    Canon.IsMappingTorus N (Φ.symm.trans (f.trans Φ)) := by
  obtain ⟨⟨e, he⟩, hloc⟩ := hp
  set Q : (T.carrier × ℝ) ≃ₘ^∞⟮(𝓡 d).prod 𝓘(ℝ, ℝ), (𝓡 d).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    Φ.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) with hQ
  have hp1 : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ (p ∘ Q) :=
    (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff Q).2 hloc
  refine ⟨Ψ ∘ p ∘ Q, Ψ.surjective.comp ((?_ : Function.Surjective p).comp Q.surjective),
    (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff Ψ).2 hp1, ?_, fun x y t s => ?_⟩
  · rw [he]
    exact e.surjective.comp Quotient.mk_surjective
  · have h1 : (T.orientation.prod Canon.ManifoldOrientation.real) =
        ((Manifold.Orientation.ofOther T.orientation).prod realLineOrientation).toOther := by
      rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_realLine,
        Manifold.Orientation.toOther_ofOther]
    rw [h1, ← Manifold.Orientation.toOther_ofOther N.orientation,
      Manifold.Orientation.preserves_toOther_iff]
    intro z
    have hid : realLineOrientation.Preserves realLineOrientation (id : ℝ → ℝ) := fun x =>
      Manifold.Orientation.preservesAt_id _ x
    have hq : ((Manifold.Orientation.ofOther T.orientation).prod realLineOrientation).Preserves
        (oS.prod realLineOrientation) Q :=
      Manifold.Orientation.Preserves.prodMap hΦ.diffeomorph_symm hid
        (Φ.symm.mdifferentiable (by simp)) mdifferentiable_id
    exact Manifold.Orientation.PreservesAt.comp (hΨ _)
      (Manifold.Orientation.PreservesAt.comp (hpo _) (hq z)
        ((hloc.contMDiff.mdifferentiable (by simp)) _) (Q.mdifferentiable (by simp) _))
      (Ψ.mdifferentiable (by simp) _) ((hp1.contMDiff.mdifferentiable (by simp)) _)
  · refine (Ψ.injective.eq_iff (a := p (Q (x, t))) (b := p (Q (y, s)))).trans ?_
    rw [he, Function.comp_apply, Function.comp_apply, e.injective.eq_iff]
    change MappingTorusB.mk _ (Φ.symm x, t) = MappingTorusB.mk _ (Φ.symm y, s) ↔ _
    refine Quotient.eq.trans (exists_congr fun n => ?_)
    rw [toEquiv_conj_zpow, Prod.ext_iff]
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ eq_comm
    · exact (congrArg Φ h).symm.trans (Φ.apply_symm_apply y)
    · rw [← h]
      exact Φ.symm_apply_apply _

end Manifold3
