/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.Coordinates

/-!
# Every state sum theory is the theory of marks and fillings

Coordinates on the colourings of marks, projected to the spaces of the theory of marks and
fillings, are a natural and monoidal family of linear bijections: the projector of the coordinates
and the idempotent of a mark absorb one another, as both are values of filled cylinders.

## Main results

* `DefectTQFT.MarkCoordinates.exists_hom_kernel`: the isomorphism from coordinates.
* `DefectTQFT.IsStateSumTheory.exists_hom_kernel`: the isomorphism from a state sum theory.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum Matrix
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace MarkCoordinates

variable {R : Reps k γ} {H : HQFT.{u} X x 2 k} (Co : MarkCoordinates φ R H)
  (L : TransportLaws.{u} φ R)
include L

/-- The idempotent of a mark absorbs the projector of the coordinates. -/
theorem idem_mul_proj_mul_idem {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.idem φ R * Co.proj m * m.idem φ R = m.idem φ R := by
  classical
  obtain ⟨W, Cy, Z, hZ⟩ := Co.exists_filling m
  obtain ⟨Z₀, hZ₀⟩ := L.cylinder Cy m
  rw [hZ, ← L.sandwich_submatrix (Mark.pushIso Cy.base₀ m) (Mark.pushIso Cy.base₁ m),
    ← L.cobMatrix_eq Z, L.cobMatrix_eq Z₀, L.sandwich_submatrix, hZ₀, Mark.idem, ← pow_succ,
    ← pow_add, add_assoc, pow_five_add (L.collar_pow m)]

omit L in
/-- A cylinder over an X-surface acts as the identity. -/
theorem τ_cylinderCobordism_apply (M : XManifold.{u} X x 2) (y : H.space M) :
    H.τ M.cylinderCobordism y = y := by
  have hr : ∀ z : H.space M, H.act (XManifold.XHomeomorph.refl M) z = z := fun z =>
    ((H.act _).injective (LinearEquiv.congr_fun (H.act_comp (XManifold.XHomeomorph.refl M)
      (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl M) fun _ => rfl) z)).symm
  have h : H.τ M.cylinderCobordism (H.act (XManifold.XHomeomorph.refl M) y) =
      H.act (XManifold.XHomeomorph.refl M) y :=
    LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y
  rwa [hr] at h

/-- The projector of the coordinates absorbs the idempotent of a mark. -/
theorem proj_mul_idem_mul_proj {M : XManifold.{u} X x 2} (m : Mark x M) :
    Co.proj m * m.idem φ R * Co.proj m = Co.proj m := by
  classical
  obtain ⟨F, hF⟩ := L.toCollarLaws.exists_cylValue_eq_idem m
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  obtain ⟨y, hy⟩ := Co.exists_coord_eq m v
  have key : Co.coord m (H.τ M.cylinderCobordism y) =
      (Co.proj m * m.idem φ R) *ᵥ Co.coord m y := hF ▸ Co.coord_τ F y
  rw [τ_cylinderCobordism_apply M y, hy, mulVec_mulVec] at key
  exact key.symm

/-- In the idempotent image the map of an X-cobordism is the matrix of the marks. -/
theorem idem_mulVec_coord_τ {W : XCobordism.{u} X x 2} (a : Mark x W.xBase₀)
    (b : Mark x W.xBase₁) (y : H.space W.xBase₀) :
    b.idem φ R *ᵥ Co.coord b (H.τ W y) = cobMatrix φ R W a b *ᵥ Co.coord a y := by
  classical
  obtain ⟨F⟩ := L.nonempty W a b
  obtain ⟨F₁, h₁⟩ := L.exists_value_eq_mul_pow F 5
  obtain ⟨F₂, h₂⟩ := L.exists_value_eq_pow_mul F₁ 5
  have h : F₂.value φ R = b.idem φ R * F.value φ R * a.idem φ R := by
    rw [h₂, h₁, Matrix.mul_assoc]
    rfl
  have habs := Co.idem_mul_proj_mul_idem L b
  rw [Co.coord_τ F₂, L.cobMatrix_eq F, h, mulVec_mulVec]
  refine congrArg (· *ᵥ Co.coord a y) ?_
  simp only [← Matrix.mul_assoc]
  rw [habs]

/-- The change of a mark to itself is its idempotent. -/
theorem kernel_act_refl (U : UnionLaws.{u} φ R) {M : XManifold.{u} X x 2} (m : Mark x M) :
    (L.kernel U).act (XManifold.XHomeomorph.refl M) m m = m.idem φ R :=
  L.actMatrix_refl m

include Co in
/-- **Coordinates give a bijective morphism to the theory of marks and fillings.** -/
theorem exists_hom_kernel (U : UnionLaws.{u} φ R) :
    ∃ f : HQFT.Hom H (L.kernel U).theory, ∀ M, Function.Bijective (f.app M) := by
  classical
  set K := L.kernel U with hK
  -- the projection of a mark, with the colourings of marks as colours
  let pr : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
      (m.Col φ R → k) →ₗ[k] K.spaceRange M := fun m => K.markProj m
  let mk : ∀ M : XManifold.{u} X x 2, Mark x M := fun M => K.mark M
  let g : ∀ M : XManifold.{u} X x 2, H.space M →ₗ[k] K.spaceRange M := fun M =>
    (pr (mk M)).comp (Co.coord (mk M))
  have hpr : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) (v w : m.Col φ R → k),
      pr m v = pr m w ↔ m.idem φ R *ᵥ v = m.idem φ R *ᵥ w := fun {M} m v w => by
    rw [← kernel_act_refl L U m]
    exact K.markProj_eq_iff m v w
  -- cobordisms
  have hτ : ∀ (W : XCobordism.{u} X x 2) (a : Mark x W.xBase₀) (b : Mark x W.xBase₁)
      (y : H.space W.xBase₀),
      K.cobMap W (pr a (Co.coord a y)) = pr b (Co.coord b (H.τ W y)) := fun W a b y =>
    ((K.cobMap_markProj W a b (Co.coord a y)).trans
      (congrArg (pr b) (Co.idem_mulVec_coord_τ L a b y).symm)).trans
        (L.markProj_idem_mulVec U b _)
  -- any mark computes the map
  have hg : ∀ (M : XManifold.{u} X x 2) (m : Mark x M) (y : H.space M),
      pr m (Co.coord m y) = g M y := by
    intro M m y
    refine (τ_cylinderCobordism_apply (H := K.theory) M _).symm.trans
      ((hτ M.cylinderCobordism m (mk M) y).trans ?_)
    exact congrArg (fun z => pr (mk M) (Co.coord (mk M) z)) (τ_cylinderCobordism_apply M y)
  refine ⟨{
    app := g
    app_act := fun {M N} f => LinearMap.ext fun y => by
      change g N (H.act f y) = K.actEquiv f (g M y)
      rw [← hg N ((mk M).push f), Co.coord_act]
      exact (L.actEquiv_markProj_iso U (Mark.pushIso f (mk M)) _).symm
    app_tensor := fun {M N P} D => LinearMap.ext fun z => by
      obtain ⟨t, rfl⟩ := (H.tensorIso D).symm.surjective z
      change K.splitEquiv D (g P ((H.tensorIso D).symm t)) =
        TensorProduct.map (g M) (g N) (H.tensorIso D ((H.tensorIso D).symm t))
      rw [LinearEquiv.apply_symm_apply]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul y z =>
        rw [TensorProduct.map_tmul, ← hg P ((mk M).union D (mk N)), Co.coord_union]
        exact K.splitEquiv_markProj D (mk M) (mk N) _ _
    app_unit := fun M hM => LinearMap.ext fun y => by
      change K.coord M (pr (mk M) (Co.coord (mk M) y)) (K.emptyCol hM) = H.unitIso M hM y
      refine (congrFun (K.coord_markProj _ _) _).trans ((K.refl_mulVec_empty hM _ _ _
        (K.emptyCol hM) _).trans (Co.coord_empty hM _ _ _))
    app_τ := fun W => LinearMap.ext fun y => by
      change g W.xBase₁ (H.τ W y) = K.cobMap W (g W.xBase₀ y)
      exact (hτ W (mk _) (mk _) y).symm }, fun M => ?_⟩
  change Function.Bijective (g M)
  constructor
  · intro y y' hy
    refine Co.injective (mk M) ?_
    have h := congrArg (Co.proj (mk M) *ᵥ ·) ((hpr (mk M) _ _).1 hy)
    rw [← Co.proj_mulVec_coord (mk M) y, ← Co.proj_mulVec_coord (mk M) y'] at h
    simp only [mulVec_mulVec, ← Matrix.mul_assoc] at h
    rwa [Co.proj_mul_idem_mul_proj L, Co.proj_mulVec_coord, Co.proj_mulVec_coord] at h
  · intro z
    obtain ⟨v, rfl⟩ : ∃ v, pr (mk M) v = z := K.markProj_surjective (mk M) z
    obtain ⟨y, hy⟩ := Co.exists_coord_eq (mk M) ((mk M).idem φ R *ᵥ v)
    refine ⟨y, (hpr (mk M) _ _).2 ?_⟩
    rw [hy, mulVec_mulVec, mulVec_mulVec, Co.idem_mul_proj_mul_idem L]

end MarkCoordinates

variable {n : G → ℕ} {S : ∀ a, Fin (n a) → C}

/-- **A state sum theory is isomorphic to the theory of marks and fillings.** -/
theorem IsStateSumTheory.exists_hom_kernel {hγ : γ.IsGFusion k}
    {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)}
    {H : HQFT.{u} X x 2 k} (hH : IsStateSumTheory (gradedSimples hS) γ φ H)
    (L : TransportLaws.{u} φ (Reps.ofFamily hγ n S hS))
    (U : UnionLaws.{u} φ (Reps.ofFamily hγ n S hS)) :
    ∃ f : HQFT.Hom H (L.kernel U).theory, ∀ M, Function.Bijective (f.app M) := by
  obtain ⟨Co⟩ := hH.nonempty_markCoordinates (hγ := hγ) (hS := hS)
  exact Co.exists_hom_kernel L U

end DefectTQFT

end
