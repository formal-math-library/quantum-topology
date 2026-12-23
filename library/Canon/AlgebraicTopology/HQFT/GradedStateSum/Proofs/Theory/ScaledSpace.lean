/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Projection
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol

/-!
# The spaces of the state sum theory in rescaled coordinates

Coordinates on the colourings of a mark, divided by weights, embed the space of the surface with
the image of the rescaled projection of the mark.

## Main definitions

* `HQFT.StateSum.scaledIdem`, `HQFT.StateSum.TransportLaws.markEmb`

## Main statements

* `HQFT.StateSum.TransportLaws.markEmb_cobMap`, `HQFT.StateSum.TransportLaws.markEmb_actEquiv`,
  `HQFT.StateSum.TransportLaws.markEmb_union`
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold TensorProduct Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {R : Reps k γ}

/-- The projection of a mark in coordinates divided by weights. -/
def scaledIdem {M : XManifold.{u} X x 2} (m : Mark x M) {Y : Type*} (e : m.Col φ R ≃ Y)
    (w : Y → k) : Matrix Y Y k :=
  .of fun c c' => (w c)⁻¹ * m.idem φ R (e.symm c) (e.symm c') * w c'

/-- Rescaled matrices act on rescaled vectors. -/
theorem scaled_mulVec {A B Y Z : Type*} [Fintype A] [Fintype Y] (e : A ≃ Y) (e' : B ≃ Z)
    {w : Y → k} (hw : ∀ c, w c ≠ 0) (w' : Z → k) (P : Matrix B A k) (v : A → k) :
    ((Matrix.of fun c' c => (w' c')⁻¹ * P (e'.symm c') (e.symm c) * w c) *ᵥ
        fun c => (w c)⁻¹ * v (e.symm c)) =
      fun c' => (w' c')⁻¹ * (P *ᵥ v) (e'.symm c') := by
  funext c'
  simp only [mulVec, dotProduct, of_apply, Finset.mul_sum]
  refine Fintype.sum_equiv e.symm _ _ fun d => ?_
  rw [mul_assoc, mul_inv_cancel_left₀ (hw d), mul_assoc]

namespace TransportLaws

variable (L : TransportLaws.{u} φ R) (U : UnionLaws.{u} φ R)
include L U

/-- The embedding of the space of a surface in rescaled coordinates on the colourings of a
mark. -/
def markEmb {M : XManifold.{u} X x 2} (m : Mark x M) {Y : Type*} (e : m.Col φ R ≃ Y)
    (w : Y → k) : (L.kernel U).spaceRange M →ₗ[k] (Y → k) :=
  LinearMap.pi fun c => (w c)⁻¹ • (LinearMap.proj (e.symm c)).comp
    (((L.kernel U).act (XManifold.XHomeomorph.refl M) ((L.kernel U).mark M) m).mulVecLin.comp
      ((L.kernel U).coord M))

/-- The embedding of the projection of a vector. -/
theorem markEmb_markProj {M : XManifold.{u} X x 2} (m : Mark x M) {Y : Type*}
    (e : m.Col φ R ≃ Y) (w : Y → k) (v : m.Col φ R → k) :
    L.markEmb U m e w ((L.kernel U).markProj m v) =
      fun c => (w c)⁻¹ * (m.idem φ R *ᵥ v) (e.symm c) := by
  classical
  rw [← L.actMatrix_refl m]
  funext c
  refine congrArg ((w c)⁻¹ * ·) ?_
  refine ((congrFun (congrArg (fun z => (L.kernel U).act (XManifold.XHomeomorph.refl M)
    ((L.kernel U).mark M) m *ᵥ z) ((L.kernel U).coord_markProj m v)) _).trans
      (congrFun ((L.kernel U).refl_mulVec_act (XManifold.XHomeomorph.refl M) m
        ((L.kernel U).mark M) m v) _))

/-- The embedding is injective. -/
theorem markEmb_injective {M : XManifold.{u} X x 2} (m : Mark x M) {Y : Type*}
    (e : m.Col φ R ≃ Y) {w : Y → k} (hw : ∀ c, w c ≠ 0) :
    Function.Injective (L.markEmb U m e w) := fun y y' h => by
  refine (L.kernel U).coord_injective M ?_
  rw [← (L.kernel U).idem_mulVec_coord y, ← (L.kernel U).idem_mulVec_coord y']
  refine ((L.kernel U).refl_mulVec_act (XManifold.XHomeomorph.refl M) ((L.kernel U).mark M) m
    ((L.kernel U).mark M) _).symm.trans ((congrArg _ ?_).trans ((L.kernel U).refl_mulVec_act
      (XManifold.XHomeomorph.refl M) ((L.kernel U).mark M) m ((L.kernel U).mark M) _))
  funext c
  rw [← e.symm_apply_apply c]
  exact mul_left_cancel₀ (inv_ne_zero (hw _)) (congrFun h (e c))

/-- The image of the embedding is that of the rescaled projection. -/
theorem range_markEmb {M : XManifold.{u} X x 2} (m : Mark x M) {Y : Type*} [Fintype Y]
    (e : m.Col φ R ≃ Y) {w : Y → k} (hw : ∀ c, w c ≠ 0) :
    LinearMap.range (L.markEmb U m e w) = LinearMap.range (scaledIdem m e w).mulVecLin := by
  classical
  ext z
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v : m.Col φ R → k, (L.kernel U).markProj m v = y :=
      (L.kernel U).markProj_surjective m y
    exact ⟨_, (scaled_mulVec e e hw w _ v).trans (L.markEmb_markProj U m e w v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(L.kernel U).markProj m fun c => w (e c) * v (e c), ?_⟩
    refine (L.markEmb_markProj U m e w _).trans ?_
    refine (scaled_mulVec e e hw w (m.idem φ R) fun c => w (e c) * v (e c)).symm.trans ?_
    refine congrArg (_ *ᵥ ·) (funext fun c => ?_)
    simp [hw c]

/-- Through the embeddings an X-cobordism acts by the rescaled value of every filling, followed
by the rescaled projection of the outgoing mark. -/
theorem markEmb_cobMap {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b) {Ya Yb : Type*} [Fintype Ya] [Fintype Yb] (ea : a.Col φ R ≃ Ya)
    (eb : b.Col φ R ≃ Yb) {wa : Ya → k} {wb : Yb → k} (hwa : ∀ c, wa c ≠ 0) (hwb : ∀ c, wb c ≠ 0)
    (Z : Matrix Yb Ya k)
    (hZ : ∀ c₁ c₀, Z (eb c₁) (ea c₀) = (wb (eb c₁))⁻¹ * F.value φ R c₁ c₀ * wa (ea c₀))
    (y : (L.kernel U).spaceRange W.xBase₀) :
    L.markEmb U b eb wb ((L.kernel U).cobMap W y) =
      (scaledIdem b eb wb * Z) *ᵥ L.markEmb U a ea wa y := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v : a.Col φ R → k, (L.kernel U).markProj a v = y :=
    (L.kernel U).markProj_surjective a y
  have hZ' : Z = .of fun c' c => (wb c')⁻¹ * F.value φ R (eb.symm c') (ea.symm c) * wa c := by
    ext c' c
    simpa using hZ (eb.symm c') (ea.symm c)
  rw [← mulVec_mulVec, L.markEmb_markProj U a ea wa v, hZ', scaled_mulVec ea eb hwa wb, scaledIdem,
    scaled_mulVec eb eb hwb wb]
  exact (congrArg (L.markEmb U b eb wb) ((congrArg ((L.kernel U).cobMap W)
    (L.markProj_idem_mulVec U a v).symm).trans (L.cobMap_markProj_idem U F v))).trans
      (L.markEmb_markProj U b eb wb _)

/-- The embeddings follow isomorphisms of marks. -/
theorem markEmb_actEquiv {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} {m : Mark x M}
    {m' : Mark x N} (i : Mark.Iso f m m') {Y Y' : Type*} (e : m.Col φ R ≃ Y)
    (e' : m'.Col φ R ≃ Y') {w : Y → k} {w' : Y' → k} {c : Y} {c' : Y'}
    (hc : c' = e' (i.colEquiv φ R (e.symm c))) (hw : w' c' = w c)
    (y : (L.kernel U).spaceRange M) :
    L.markEmb U m' e' w' ((L.kernel U).actEquiv f y) c' = L.markEmb U m e w y c := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v : m.Col φ R → k, (L.kernel U).markProj m v = y :=
    (L.kernel U).markProj_surjective m y
  refine (congrFun ((congrArg (L.markEmb U m' e' w') (L.actEquiv_markProj_iso U i v)).trans
    (L.markEmb_markProj U m' e' w' _)) _).trans (Eq.trans ?_
      (congrFun (L.markEmb_markProj U m e w v) _).symm)
  rw [hw]
  refine congrArg _ ?_
  rw [← L.idem_natural i, submatrix_mulVec_equiv, hc, Equiv.symm_apply_apply]
  rfl

/-- On a mark isomorphic to a union the embedding is the product of the embeddings. -/
theorem markEmb_union {M N P : XManifold.{u} X x 2} (D : M.DisjointUnion N P) {a : Mark x M}
    {b : Mark x N} {m : Mark x P} (iso : Mark.Iso (XManifold.XHomeomorph.refl P) (a.union D b) m)
    {Ya Yb Y : Type*} (ea : a.Col φ R ≃ Ya) (eb : b.Col φ R ≃ Yb) (e : m.Col φ R ≃ Y)
    {wa : Ya → k} {wb : Yb → k} {w : Y → k} {ca : Ya} {cb : Yb} {c : Y}
    (d : (a.union D b).Col φ R) (hd : e (iso.colEquiv φ R d) = c)
    (hca : ea (a.unionColEquiv D b φ R d).1 = ca) (hcb : eb (a.unionColEquiv D b φ R d).2 = cb)
    (hw : w c = wa ca * wb cb) (y : (L.kernel U).spaceRange M) (z : (L.kernel U).spaceRange N) :
    L.markEmb U m e w (((L.kernel U).splitEquiv D).symm (y ⊗ₜ z)) c =
      L.markEmb U a ea wa y ca * L.markEmb U b eb wb z cb := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v : a.Col φ R → k, (L.kernel U).markProj a v = y :=
    (L.kernel U).markProj_surjective a y
  obtain ⟨v', rfl⟩ : ∃ v' : b.Col φ R → k, (L.kernel U).markProj b v' = z :=
    (L.kernel U).markProj_surjective b z
  let P' : (a.union D b).Col φ R → k := fun c =>
    v (a.unionColEquiv D b φ R c).1 * v' (a.unionColEquiv D b φ R c).2
  have hsplit : ((L.kernel U).splitEquiv D).symm
      ((L.kernel U).markProj a v ⊗ₜ (L.kernel U).markProj b v') =
        (L.kernel U).markProj m (P' ∘ (iso.colEquiv φ R).symm) :=
    (LinearEquiv.symm_apply_eq _).2 (L.splitEquiv_markProj_iso U D iso v v').symm
  refine (congrFun ((congrArg (L.markEmb U m e w) hsplit).trans (L.markEmb_markProj U m e w _))
    _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrFun (L.markEmb_markProj U a ea wa v) _).symm
      (congrFun (L.markEmb_markProj U b eb wb v') _).symm))
  rw [hw, mul_inv, mul_mul_mul_comm]
  refine congrArg _ ?_
  subst hd hca hcb
  simp only [Equiv.symm_apply_apply]
  have h₁ : (m.idem φ R *ᵥ (P' ∘ (iso.colEquiv φ R).symm)) (iso.colEquiv φ R d) =
      ((a.union D b).idem φ R *ᵥ P') d := by
    rw [← L.idem_natural iso, submatrix_mulVec_equiv]
    simp
  have h₂ : ((a.union D b).idem φ R *ᵥ P') d =
      ((a.idem φ R ⊗ₖ b.idem φ R) *ᵥ fun q => v q.1 * v' q.2) (a.unionColEquiv D b φ R d) := by
    rw [← TransportLaws.idem_union U D a b, submatrix_mulVec_equiv, Function.comp_apply,
      Equiv.symm_apply_apply]
    rfl
  exact h₁.trans (h₂.trans (kronecker_mulVec_mul _ _ v v' _))

/-- On the empty surface the embedding is the identification of the space with the field, over
the weight. -/
theorem markEmb_empty {M : XManifold.{u} X x 2} (hM : IsEmpty M.M) (m : Mark x M) {Y : Type*}
    (e : m.Col φ R ≃ Y) {w : Y → k} {c : Y} (hw : w c = 1) (y : (L.kernel U).spaceRange M) :
    L.markEmb U m e w y c = (L.kernel U).theory.unitIso M hM y := by
  refine (congrArg (fun a : k => a⁻¹ * _) hw).trans ?_
  rw [inv_one, one_mul]
  exact (L.kernel U).refl_mulVec_empty hM _ _ _ ((L.kernel U).emptyCol hM) (e.symm c)

end TransportLaws

end HQFT.StateSum

end
