/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Tensor
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue

/-!
# Coherence of the identifications of spaces of intertwiners

The identifications for disjoint unions are natural, symmetric and associative, and the
intertwiners of an empty surface are the scalars, compatibly with the identifications.

## Main definitions

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.emptyEquiv`: the scalars of an empty surface.

## Main results

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.unionEquiv_natural`,
  `unionEquiv_swap`, `unionEquiv_assoc`, `unionEquiv_unit_right`, `unionEquiv_unit_left`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k]

/-- A vector beside the unit on a union with an empty second piece. -/
theorem tensorIso_act_of_isEmpty (E : ExtendedHQFT X x k) {M N L : ExtendedXSurface X x}
    (D : M.DisjointUnion N L) (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) (a : E.space M) :
    E.tensorIso D (E.act e a) = a ⊗ₜ (E.unitIso N hN).symm 1 := by
  apply (TensorProduct.congr (LinearEquiv.refl k (E.space M)) (E.unitIso N hN)).injective
  apply (TensorProduct.rid k (E.space M)).injective
  refine (LinearMap.congr_fun (E.tensorIso_unit_right D hN e he) (E.act e a)).trans ?_
  simp

/-- Empty extended surfaces are isomorphic. -/
theorem nonempty_iso_of_isEmpty (M N : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) : Nonempty (M.Iso N) := by
  have := hM
  have := AlgebraicTopology.subsingleton_singularCohomology_of_subsingleton ℝ M.toXManifold.M ℝ
    one_ne_zero
  exact ⟨⟨emptyHomeo _ _ hM hN, Subsingleton.elim _ _⟩⟩

variable {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {V H : ExtendedHQFT X x k} {M N P L M' N' L' : ExtendedXSurface X x}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- Carrying along an isomorphism that moves no point changes nothing. -/
theorem conjIso_refl (e : M.Iso M) (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = m)
    (T : V.space M →ₗ[k] H.space M) : conjIso V H e T = T := by
  refine LinearMap.ext fun y => ?_
  simp only [conjIso, LinearEquiv.arrowCongr_apply, act_eq_refl H e he]
  exact congrArg T ((LinearEquiv.symm_apply_eq _).2 (act_eq_refl V e he y).symm)

/-- A carried intertwiner on a carried vector. -/
theorem conjIso_act (f : M.Iso N) (T : V.space M →ₗ[k] H.space M) (a : V.space M) :
    conjIso V H f T (V.act f a) = H.act f (T a) := by
  simp [conjIso, LinearEquiv.arrowCongr_apply]

variable [RightRigidCategory C] [PivotalCategoryB C] {D' : k}
  (hΦ : IsIntertwiningFamily V H D' Φ)
include hΦ

/-- The identification in terms of joining. -/
theorem IsIntertwiningFamily.unionEquiv_eq_of_unionHom (D : M.DisjointUnion N L)
    {T : intertwiners Φ L} {t : intertwiners Φ M ⊗[k] intertwiners Φ N}
    (h : unionHom Φ D t = T) : hΦ.unionEquiv D T = t :=
  injective_unionHom Φ D ((hΦ.unionHom_unionEquiv D T).trans h.symm)

/-- The identification undone. -/
theorem IsIntertwiningFamily.coe_unionEquiv_symm (D : M.DisjointUnion N L)
    (t : intertwiners Φ M ⊗[k] intertwiners Φ N) :
    ((hΦ.unionEquiv D).symm t : V.space L →ₗ[k] H.space L) = unionHom Φ D t :=
  rfl

/-- **Naturality.** -/
theorem IsIntertwiningFamily.unionEquiv_natural (D : M.DisjointUnion N L)
    (E : M'.DisjointUnion N' L') (f : M.Iso M') (g : N.Iso N') (h : L.Iso L')
    (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      E.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      E.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) (T : intertwiners Φ L) :
    hΦ.unionEquiv E (actIntertwiners Φ h T) = TensorProduct.map
      (actIntertwiners Φ f).toLinearMap (actIntertwiners Φ g).toLinearMap (hΦ.unionEquiv D T) := by
  refine hΦ.unionEquiv_eq_of_unionHom E ?_
  rw [coe_actIntertwiners, ← hΦ.unionHom_unionEquiv D T]
  generalize hΦ.unionEquiv D T = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    refine LinearMap.ext fun y => (H.tensorIso E).injective ?_
    obtain ⟨y, rfl⟩ := (V.act h).surjective y
    rw [TensorProduct.map_tmul, tensorIso_unionHom, conjIso_act,
      show V.tensorIso E (V.act h y) = _ from
        LinearMap.congr_fun (V.tensorIso_natural D E f g h hi hj) y,
      show H.tensorIso E (H.act h _) = _ from
        LinearMap.congr_fun (H.tensorIso_natural D E f g h hi hj) _]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorIso_unionHom]
    generalize V.tensorIso D y = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp [conjIso_act]

/-- **Symmetry.** -/
theorem IsIntertwiningFamily.unionEquiv_swap (D : M.DisjointUnion N L)
    (E : N.DisjointUnion M L) (hi : ∀ m, E.toDisjointUnion.i m = D.toDisjointUnion.j m)
    (hj : ∀ m, E.toDisjointUnion.j m = D.toDisjointUnion.i m) (T : intertwiners Φ L) :
    hΦ.unionEquiv E T = TensorProduct.comm k _ _ (hΦ.unionEquiv D T) := by
  refine hΦ.unionEquiv_eq_of_unionHom E ?_
  rw [← hΦ.unionHom_unionEquiv D T]
  generalize hΦ.unionEquiv D T = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    refine LinearMap.ext fun y => (H.tensorIso E).injective ?_
    rw [TensorProduct.comm_tmul, tensorIso_unionHom,
      show V.tensorIso E y = _ from LinearMap.congr_fun (V.tensorIso_swap D E hi hj) y,
      show H.tensorIso E _ = _ from LinearMap.congr_fun (H.tensorIso_swap D E hi hj) _]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorIso_unionHom]
    generalize V.tensorIso D y = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp

/-- **Associativity.** -/
theorem IsIntertwiningFamily.unionEquiv_assoc {MN NP : ExtendedXSurface X x}
    (D₁ : M.DisjointUnion N MN) (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP)
    (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m)
    (h₂ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
      E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m))
    (h₃ : ∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m))
    (T : intertwiners Φ L) :
    TensorProduct.assoc k _ _ _ (TensorProduct.map (hΦ.unionEquiv D₁).toLinearMap LinearMap.id
        (hΦ.unionEquiv D₂ T)) =
      TensorProduct.map LinearMap.id (hΦ.unionEquiv E₁).toLinearMap (hΦ.unionEquiv E₂ T) := by
  -- on joined triples
  have key : ∀ (a : intertwiners Φ M) (b : intertwiners Φ N) (c : intertwiners Φ P),
      unionHom Φ D₂ ((hΦ.unionEquiv D₁).symm (a ⊗ₜ b) ⊗ₜ c) =
        unionHom Φ E₂ (a ⊗ₜ (hΦ.unionEquiv E₁).symm (b ⊗ₜ c)) := by
    intro a b c
    refine LinearMap.ext fun y => ?_
    refine (H.tensorIso E₂).injective ((TensorProduct.congr (LinearEquiv.refl k (H.space M))
      (H.tensorIso E₁)).injective ?_)
    have hH := fun v => LinearMap.congr_fun (H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃) v
    have hV := LinearMap.congr_fun (V.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hH hV
    refine (hH _).symm.trans ?_
    rw [tensorIso_unionHom, tensorIso_unionHom]
    have e₁ : ∀ s, TensorProduct.map (H.tensorIso D₁).toLinearMap LinearMap.id (TensorProduct.map
        ((hΦ.unionEquiv D₁).symm (a ⊗ₜ b) : V.space MN →ₗ[k] H.space MN)
        (c : V.space P →ₗ[k] H.space P) s) = TensorProduct.map (TensorProduct.map
          (a : V.space M →ₗ[k] H.space M) (b : V.space N →ₗ[k] H.space N))
          (c : V.space P →ₗ[k] H.space P)
          (TensorProduct.map (V.tensorIso D₁).toLinearMap LinearMap.id s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [hΦ.coe_unionEquiv_symm, tensorIso_unionHom]
    have e₂ : ∀ s, TensorProduct.congr (LinearEquiv.refl k (H.space M)) (H.tensorIso E₁)
        (TensorProduct.map (a : V.space M →ₗ[k] H.space M)
          ((hΦ.unionEquiv E₁).symm (b ⊗ₜ c) : V.space NP →ₗ[k] H.space NP) s) =
        TensorProduct.map (a : V.space M →ₗ[k] H.space M) (TensorProduct.map
          (b : V.space N →ₗ[k] H.space N) (c : V.space P →ₗ[k] H.space P))
          (TensorProduct.map LinearMap.id (V.tensorIso E₁).toLinearMap s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [hΦ.coe_unionEquiv_symm, tensorIso_unionHom]
    rw [e₁, e₂, ← hV]
    generalize TensorProduct.map (V.tensorIso D₁).toLinearMap LinearMap.id (V.tensorIso D₂ y) = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q =>
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
      | tmul p p' => simp
  obtain ⟨t, rfl⟩ := (hΦ.unionEquiv D₂).symm.surjective T
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul u c =>
    obtain ⟨u, rfl⟩ := (hΦ.unionEquiv D₁).symm.surjective u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add] at hp hq ⊢; rw [hp, hq]
    | tmul a b =>
      rw [hΦ.unionEquiv_eq_of_unionHom E₂ (t := a ⊗ₜ (hΦ.unionEquiv E₁).symm (b ⊗ₜ c))
        ((key a b c).symm.trans (hΦ.coe_unionEquiv_symm D₂ _).symm)]
      simp

variable (hM : IsEmpty M.toXManifold.M)

omit hΦ in
/-- The scalar of an intertwiner on an empty surface. -/
def emptyScalar : intertwiners Φ M →ₗ[k] k :=
  (H.unitIso M hM).toLinearMap ∘ₗ LinearMap.applyₗ ((V.unitIso M hM).symm 1) ∘ₗ
    (intertwiners Φ M).subtype

/-- Intertwiners of an empty surface are determined by their scalars, which fill the ground
field. -/
theorem IsIntertwiningFamily.bijective_emptyScalar :
    Function.Bijective (emptyScalar (Φ := Φ) hM) := by
  refine ⟨fun T T' h => Subtype.ext (LinearMap.ext fun y => ?_), ?_⟩
  · obtain ⟨r, rfl⟩ := (V.unitIso M hM).symm.surjective y
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, map_smul]
    exact congrArg (r • ·) ((H.unitIso M hM).injective h)
  · obtain ⟨P, hP, hne⟩ := hΦ.exists_ne_zero
    obtain ⟨e⟩ := nonempty_iso_of_isEmpty P.surface M hP hM
    have hc : emptyScalar hM ⟨_, conjIso_mem P e⟩ ≠ 0 := fun h0 => hne (by
      refine (conjIso V H e).injective ?_
      rw [map_zero]
      refine LinearMap.ext fun y => ?_
      obtain ⟨r, rfl⟩ := (V.unitIso M hM).symm.surjective y
      rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul,
        show conjIso V H e (Φ P) ((V.unitIso M hM).symm 1) = 0 from
          (H.unitIso M hM).map_eq_zero_iff.1 h0]
      simp)
    exact fun r => ⟨(r / emptyScalar hM ⟨_, conjIso_mem P e⟩) • ⟨_, conjIso_mem P e⟩, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]⟩

/-- The intertwiners of an empty surface are the scalars. -/
def IsIntertwiningFamily.emptyEquiv : intertwiners Φ M ≃ₗ[k] k :=
  LinearEquiv.ofBijective (emptyScalar hM) (hΦ.bijective_emptyScalar hM)

omit hM

/-- **A second empty piece is dropped.** -/
theorem IsIntertwiningFamily.unionEquiv_unit_right (D : M.DisjointUnion N L)
    (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) (T : intertwiners Φ L) :
    TensorProduct.rid k _ (TensorProduct.map LinearMap.id (hΦ.emptyEquiv hN).toLinearMap
      (hΦ.unionEquiv D T)) = (actIntertwiners Φ e).symm T := by
  refine ((actIntertwiners Φ e).eq_symm_apply).2 (Subtype.ext ?_)
  rw [coe_actIntertwiners, ← hΦ.unionHom_unionEquiv D T]
  generalize hΦ.unionEquiv D T = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
  | tmul a b =>
    refine LinearMap.ext fun y => (H.tensorIso D).injective ?_
    obtain ⟨y, rfl⟩ := (V.act e).surjective y
    rw [tensorIso_unionHom, conjIso_act, tensorIso_act_of_isEmpty V D hN e he,
      tensorIso_act_of_isEmpty H D hN e he, TensorProduct.map_tmul]
    have hb : (b : V.space N →ₗ[k] H.space N) ((V.unitIso N hN).symm 1) =
        hΦ.emptyEquiv hN b • (H.unitIso N hN).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact ((H.unitIso N hN).symm_apply_apply _).symm
    rw [TensorProduct.map_tmul, hb]
    simp [TensorProduct.smul_tmul]

/-- **A first empty piece is dropped.** -/
theorem IsIntertwiningFamily.unionEquiv_unit_left (D : M.DisjointUnion N L)
    (hM : IsEmpty M.toXManifold.M) (e : N.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.j m) (T : intertwiners Φ L) :
    TensorProduct.lid k _ (TensorProduct.map (hΦ.emptyEquiv hM).toLinearMap LinearMap.id
      (hΦ.unionEquiv D T)) = (actIntertwiners Φ e).symm T := by
  refine Eq.trans ?_ (hΦ.unionEquiv_unit_right (swapUnion D) hM e he T)
  rw [hΦ.unionEquiv_swap D (swapUnion D) (fun _ => rfl) fun _ => rfl]
  generalize hΦ.unionEquiv D T = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

end ShortProofs.SurgeryHQFT

end
