import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.CocyclePoints
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Representation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.UnitValue

/-!
# Equivariant structures from representations on sections

Let an affine group scheme `G` over `ℂ` act on `X`, with a cover of `X` by affine opens that `G`
preserves.  Compatible regular representations of the points of `G` on the sections of a
quasi-coherent module over these opens come from an equivariant structure.

## Main results

* `ComplementaryLemmas.exists_sheafEquivariance`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MatrixFactorization

noncomputable section

namespace ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isField_sections : IsField Γ(Spec (.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField ℂ)

section Laws

variable {G X : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G X] {E : X.left.Modules}
  {T : Type} [Group T] {pt : T →* (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)} {V : X.left.Opens}
  (hW : IsStableOpen G X V) [Module ℂ Γ(E, V)] {ρ : Representation ℂ T Γ(E, V)}
  {φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E}
  (h : ∀ t m, actionAtPoint φ hW (pt t) m = ρ t⁻¹ m)
include h

theorem actionAtPoint_one_of_rep (m : Γ(E, V)) : actionAtPoint φ hW 1 m = m := by
  have e : actionAtPoint φ hW 1 = actionAtPoint φ hW (pt 1) := congrArg _ pt.map_one.symm
  have e' : ρ 1⁻¹ m = m := by
    rw [inv_one, map_one]
    rfl
  exact (DFunLike.congr_fun e m).trans ((h 1 m).trans e')

theorem actionAtPoint_mul_of_rep (s t : T) (m : Γ(E, V)) :
    actionAtPoint φ hW (pt s * pt t) m =
      actionAtPoint φ hW (pt t) (actionAtPoint φ hW (pt s) m) := by
  have e : actionAtPoint φ hW (pt s * pt t) = actionAtPoint φ hW (pt (s * t)) :=
    congrArg _ (pt.map_mul s t).symm
  have e' : ρ (s * t)⁻¹ m = ρ t⁻¹ (ρ s⁻¹ m) := by
    rw [mul_inv_rev, map_mul]
    rfl
  exact (DFunLike.congr_fun e m).trans ((h _ m).trans (e'.trans
    ((h t _).symm.trans (congrArg (actionAtPoint φ hW (pt t)) (h s m).symm))))

end Laws

variable {G X : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G X] (E : X.left.Modules)
  {T : Type} [Group T] {pt : T →* (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)}
  (hpt : Function.Surjective pt)
  {R : Subalgebra ℂ (T → ℂ)} (e : Γ(G.left, ⊤) ≃+* R) (he : ∀ h t, (e h).1 t = pointValue (pt t) h)
  {κ : Type} [Preorder κ] {V : κ → X.left.Opens} (hV : ∀ k, IsAffineOpen (V k))
  (hcov : ∀ x, ∃ k, x ∈ V k) (hmono : ∀ {k l}, k ≤ l → V l ≤ V k)
  (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q) (hW : ∀ k, IsStableOpen G X (V k))
  [hM : ∀ k, Module ℂ Γ(E, V k)] (hc : ∀ k (c : ℂ) (m : Γ(E, V k)), c • m = constants (V k) c • m)
  {ρ : ∀ k, Representation ℂ T Γ(E, V k)}
  (hρ : ∀ k m, (fun t => ρ k t m) ∈ regularMaps R Γ(E, V k))
  (hρ' : ∀ k m, (fun t => ρ k t⁻¹ m) ∈ regularMaps R Γ(E, V k))
  (hsmul : ∀ k t (a : Γ(X.left, V k)) m, ρ k t⁻¹ (a • m) =
    (pointSection X (pt t) ≫ γ[G, X]).left.appLE _ _ (le_preimage_pointSection_smul (hW k) _) a •
      ρ k t⁻¹ m)
  (hres : ∀ {k l} (h : k ≤ l) t m, ρ l t (E.res (hmono h) m) = E.res (hmono h) (ρ k t m))

include he hV hcov hinf hc hρ hρ' hsmul hres hpt in
/-- **Representations on the sections over charts come from an equivariant structure.** -/
theorem exists_sheafEquivariance [IsAffine G.left] [hE : E.IsQuasicoherent] :
    ∃ φ : SheafEquivariance G X E,
      ∀ k t m, actionAtPoint φ.iso.hom (hW k) (pt t) m = ρ k t⁻¹ m := by
  obtain ⟨φ, hφ⟩ := exists_iso_actionAtPoint E e he hV hcov hmono hinf hW hc hρ hρ' hsmul hres
  refine ⟨⟨φ, (iso_unit_iff hW hV hcov φ).2 fun k => actionAtPoint_one_of_rep (hW k) (hφ k),
    (iso_cocycle_iff isField_sections (fun f hf => ?_) hW hV hcov φ).2 fun k s t => ?_⟩, hφ⟩
  · refine e.map_eq_zero_iff.1 (Subtype.ext (funext fun t => ?_))
    rw [he, pointValue, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (congrArg _ (hf (pt t))).trans (map_zero _)
  · obtain ⟨s, rfl⟩ := hpt s
    obtain ⟨t, rfl⟩ := hpt t
    exact actionAtPoint_mul_of_rep (hW k) (hφ k) s t

end ComplementaryLemmas
