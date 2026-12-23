/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageSliceKernel
import Canon.Lemmas.ClassicalLanglands.DModule.PreimageGerms
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitFrame

/-!
# Bimodules presented by equations of a subscheme

Let `j : Z ⟶ X` be an immersion, `U` an affine open of `X` with coordinates adapted to `Z` and `T`
a bimodule under `j⁻¹D_X` and `D_Z` generated on `j⁻¹U` by a section `e₀` as the transfer bimodule
is by the pullback of functions. Then `T` is presented there by `e₀` and the equations, and on
each stalk the equations act locally nilpotently with common kernel free on the germ of `e₀`.

## Main results

* `ClassicalLanglands.GeneratesAlong`: the hypotheses on `e₀`.
* `ClassicalLanglands.GeneratesAlong.isPresentedBy`
* `ClassicalLanglands.GeneratesAlong.torsion`, `.spans`, `.free`: Kashiwara's hypotheses.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient
open DerivedTensor (ringStalk ringGerm)

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

/-- An element lies in the left ideal of the first of the given ones. -/
private structure IsInLeftIdeal {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (i : ℕ) (x : R) :
    Prop where
  mem : x ∈ RightQuotient.leftIdeal a i

/-- The same for the elements of an object of the category of rings. -/
private theorem IsInLeftIdeal.mem_object {A : RingCat.{u}} {d i : ℕ} {a : Fin d → A} {x : A}
    (h : @IsInLeftIdeal A A.ring d a i x) : x ∈ RightQuotient.leftIdeal a i :=
  h.mem

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] (j : Z ⟶ X) [IsImmersion j.left]
  (T : RelativeBimodule (𝟙 Z.left.toTopCat)
    (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj
    (differentialOperatorSheaf Z).obj)
  {U : X.left.Opens} (hU : IsAffineOpen U) (hb : U ≤ j.left.coborderRange) {r d : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))

/-- The equations of `Z`, as sections of `j⁻¹D_X`. -/
abbrev equationGerms :
    Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
      (op (j.left ⁻¹ᵁ U)) :=
  functionGerms j fun l => c.coord (.inr l)

/-- A section generates `T` along a chart adapted to `Z` as the pullback of functions does: it is
moved to the right by functions and tangent fields, generates, has no annihilator on the right, and
`T` is localising for the functions on `U`. -/
structure GeneratesAlong (e₀ : T.carrier.obj (op (j.left ⁻¹ᵁ U))) : Prop where
  /-- The coordinates are adapted to `Z`. -/
  ker_eq : RingHom.ker (preimageSections j U) = c.subspaceIdeal
  /-- Functions move to the right. -/
  smul_eq : ∀ b : Γ(X.left, U), operatorScalar j (operatorsToPushforward j) (mulOn X U b) • e₀ =
    rightAction j T (mulOn Z (j.left ⁻¹ᵁ U) (preimageSections j U b)) e₀
  /-- Tangent fields move to the right. -/
  op_smul_eq : ∀ (i : Fin r) (Q : differentialOperatorsOn Z (j.left ⁻¹ᵁ U)),
    (∀ b, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange j hU hb).isCompact Q).1
        (preimageSections j U b) = preimageSections j U (c.deriv (.inl i) b)) →
    operatorScalar j (operatorsToPushforward j)
      ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op (Fin.castAdd d i)) • e₀ =
        rightAction j T Q e₀
  /-- The section generates. -/
  generates : ∀ t, ∃ P : differentialOperatorsOn X U,
    operatorScalar j (operatorsToPushforward j) P • e₀ = t
  /-- It has no annihilator on the right. -/
  eq_zero : ∀ Q, rightAction j T Q e₀ = 0 → Q = 0
  /-- Sections over basic opens extend after multiplication by a power. -/
  exists_lift : ∀ (g : Γ(X.left, U)) (t : T.carrier.obj (op (j.left ⁻¹ᵁ X.left.basicOpen g))),
    ∃ (n : ℕ) (t' : _), T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) t' =
      operatorScalar j (operatorsToPushforward j) (mulOn X (X.left.basicOpen g)
        (restrictSections X (X.left.basicOpen_le g) g ^ n)) • t
  /-- Sections vanishing on a basic open are killed by a power. -/
  exists_torsion : ∀ (g : Γ(X.left, U)) (t : T.carrier.obj (op (j.left ⁻¹ᵁ U))),
    T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) t = 0 →
      ∃ n : ℕ, operatorScalar j (operatorsToPushforward j) (mulOn X U (g ^ n)) • t = 0

omit [CharZero k] [Smooth Z.hom] in
include hU in
/-- Basic opens of `U` give a basis of the neighbourhoods in `Z`. -/
theorem exists_basicOpen_preimage_le {W : Z.left.Opens} {z : Z.left} (hz : z ∈ W)
    (hzU : j.left z ∈ U) :
    ∃ g : Γ(X.left, U), j.left z ∈ X.left.basicOpen g ∧ j.left ⁻¹ᵁ X.left.basicOpen g ≤ W := by
  obtain ⟨O, hO, hOW⟩ := j.left.isEmbedding.isInducing.isOpen_iff.1 W.isOpen
  obtain ⟨g, hgO, hzg⟩ := hU.exists_basicOpen_le (V := ⟨O, hO⟩)
    ⟨j.left z, (Set.ext_iff.1 hOW z).2 hz⟩ hzU
  exact ⟨g, hzg, fun w hw => (Set.ext_iff.1 hOW w).1 (hgO hw)⟩

omit [CharZero k] [Smooth Z.hom] [IsImmersion j.left] in
/-- The equations restricted to the preimage of a basic open. -/
theorem resRing_equationGerms (g : Γ(X.left, U)) (l : Fin d) :
    resRing (inverseImageRing j.left.base (differentialOperatorSheaf X).obj)
        (j.left.preimage_mono (X.left.basicOpen_le g)) (equationGerms j c l) =
      preimageGerms j le_rfl (mulOn X _ (coordRestrict c g l)) :=
  ((congrArg (preimageGerms j le_rfl)
    (restrictOperators_mulOn (X.left.basicOpen_le g) (c.coord (.inr l))).symm).trans
      (preimageGerms_restrict j (X.left.basicOpen_le g) le_rfl _)).symm

variable {T hU hb c} {e₀ : T.carrier.obj (op (j.left ⁻¹ᵁ U))}
  (he : GeneratesAlong j T hU hb c e₀)
include he

/-- The facts on the basic opens. -/
theorem GeneratesAlong.kashiwara (g : Γ(X.left, U)) :
    (∀ (t : T.carrier.obj (op (j.left ⁻¹ᵁ X.left.basicOpen g))) (l : Fin d), ∃ p : ℕ,
      operatorScalar j (operatorsToPushforward j) (mulOn X _ (coordRestrict c g l ^ p)) • t = 0) ∧
    (∀ t, (∀ l, operatorScalar j (operatorsToPushforward j) (mulOn X _ (coordRestrict c g l)) • t
        = 0) → ∃ Q, rightAction j T Q
          (T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) e₀) = t) ∧
    ∀ P : differentialOperatorsOn X (X.left.basicOpen g),
      operatorScalar j (operatorsToPushforward j) P •
        T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) e₀ = 0 →
      P ∈ RightQuotient.leftIdeal (fun l => mulOn X _ (coordRestrict c g l)) d :=
  kashiwara_of_generator_basicOpen j (operatorsToPushforward j) T hU
    (isAffineOpen_preimage_of_le_coborderRange j hU hb) c he.ker_eq e₀ he.smul_eq he.op_smul_eq
    he.generates he.eq_zero hb g (he.exists_lift g) (he.exists_torsion g)

omit [Smooth Z.hom] in
/-- The equations kill the generator. -/
theorem GeneratesAlong.killed (l : Fin d) : equationGerms j c l • e₀ = 0 := by
  refine (he.smul_eq (c.coord (.inr l))).trans ?_
  have h : preimageSections j U (c.coord (.inr l)) = 0 := by
    rw [← RingHom.mem_ker, he.ker_eq]
    exact Ideal.subset_span ⟨l, rfl⟩
  rw [h, map_zero]
  exact LinearMap.congr_fun (map_zero (T.act (selfNhds (j.left ⁻¹ᵁ U)).2)) e₀

/-- **The presentation.** -/
theorem GeneratesAlong.isPresentedBy : IsPresentedBy T e₀ (equationGerms j c) where
  killed := he.killed
  generates W hW t x hx := by
    obtain ⟨g, hxg, hgW⟩ := exists_basicOpen_preimage_le j hU hx (hW hx)
    obtain ⟨P, hP⟩ := exists_smul_res_eq j (operatorsToPushforward j) T e₀ he.generates g
      (he.exists_lift g) (T.res (homOfLE hgW) t)
    exact ⟨_, hgW, hxg, operatorScalar j (operatorsToPushforward j) P, hP⟩
  relations W hW r hr x hx := by
    obtain ⟨W₁, V, P, hxW₁, hW₁, hW₁V, heq⟩ := r.2 x hx
    obtain ⟨O, hO, hOW⟩ := j.left.isEmbedding.isInducing.isOpen_iff.1 W₁.isOpen
    obtain ⟨g, hgO, hxg⟩ := hU.exists_basicOpen_le (V := ⟨O, hO⟩ ⊓ V)
      ⟨j.left x, (Set.ext_iff.1 hOW x).2 hxW₁, hW₁V hxW₁⟩ (hW hx)
    have hgW₁ : j.left ⁻¹ᵁ X.left.basicOpen g ≤ W₁ :=
      fun w hw => (Set.ext_iff.1 hOW w).1 (hgO hw).1
    have hgW := hgW₁.trans hW₁
    refine ⟨_, hgW, hxg, ?_⟩
    let P' := restrictOperators X (hgO.trans inf_le_right) P
    have hr' : resRing (inverseImageRing j.left.base (differentialOperatorSheaf X).obj) hgW r =
        preimageGerms j le_rfl P' :=
      Subtype.ext (funext fun y => (heq y.1 (hgW₁ y.2)).trans
        (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf X).obj
          (homOfLE (hgO.trans inf_le_right)) _ y.2 P).symm)
    have h0 : operatorScalar j (operatorsToPushforward j) P' •
        T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) e₀ = 0 := by
      refine (congrArg (· • T.res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) e₀)
        hr'.symm).trans ?_
      have h := congrArg (T.res (homOfLE hgW)) hr
      rw [bimoduleRes_smul, bimoduleRes_res, map_zero] at h
      exact h
    rw [hr']
    refine toGerms_mem_leftIdeal (f := j.left.base) (R := differentialOperatorSheaf X)
      (le_refl (j.left ⁻¹ᵁ U)) (fun l => mulOn X U (c.coord (.inr l))) le_rfl
      (j.left.preimage_mono (X.left.basicOpen_le g)) (X.left.basicOpen_le g) ?_
    have h : IsInLeftIdeal (fun l => mulOn X _ (coordRestrict c g l)) d P' :=
      ⟨(he.kashiwara j g).2.2 P' h0⟩
    rw [show (fun l => mulOn X _ (coordRestrict c g l)) = fun l =>
        restrictOperators X (X.left.basicOpen_le g) (mulOn X U (c.coord (.inr l))) from
      funext fun l => (restrictOperators_mulOn (X.left.basicOpen_le g) _).symm] at h
    exact IsInLeftIdeal.mem_object h

variable {z : Z.left} (hz : z ∈ j.left ⁻¹ᵁ U)

omit he [CharZero k] [Smooth Z.hom] [IsImmersion j.left] in
/-- Equations act on germs as on sections. -/
theorem leftSMul_equationGerms (g : Γ(X.left, U)) (hzg : z ∈ j.left ⁻¹ᵁ X.left.basicOpen g)
    (l : Fin d) (p : ℕ) (t : T.carrier.obj (op (j.left ⁻¹ᵁ X.left.basicOpen g))) :
    T.leftSMul hz (equationGerms j c l ^ p) (T.rightGerm _ z hzg t) =
      T.rightGerm _ z hzg
        (operatorScalar j (operatorsToPushforward j)
          (mulOn X _ (coordRestrict c g l ^ p)) • t) := by
  refine (T.leftSMulHom_germ hz _ (j.left.preimage_mono (X.left.basicOpen_le g)) hzg t).trans ?_
  refine congrArg (fun r => T.rightGerm _ z hzg (r • t)) ?_
  rw [map_pow, resRing_equationGerms, map_pow]
  exact (map_pow (preimageGerms j le_rfl) _ p).symm

/-- The equations are locally nilpotent on the stalks. -/
theorem GeneratesAlong.torsion (t : T.RightStalk z) (l : Fin d) :
    ∃ p : ℕ, T.leftSMul hz (equationGerms j c l ^ p) t = 0 := by
  obtain ⟨W, hzW, t, rfl⟩ := T.exists_rightGerm_eq t
  obtain ⟨g, hzg, hgW⟩ := exists_basicOpen_preimage_le j hU hzW hz
  obtain ⟨p, hp⟩ := (he.kashiwara j g).1 (T.res (homOfLE hgW) t) l
  refine ⟨p, ?_⟩
  rw [← T.rightGerm_res (homOfLE hgW) hzg t, leftSMul_equationGerms j hz g hzg l p, hp, map_zero]

/-- Their common kernel is spanned by the germ of the generator. -/
theorem GeneratesAlong.spans (t : T.RightStalk z)
    (ht : ∀ l, T.leftSMul hz (equationGerms j c l) t = 0) :
    ∃ q : ringStalk (differentialOperatorSheaf Z).obj
        ((𝟙 Z.left.toTopCat : Z.left.toTopCat ⟶ Z.left.toTopCat) z),
      MulOpposite.op q • T.rightGerm (j.left ⁻¹ᵁ U) z hz e₀ = t := by
  obtain ⟨W, hzW, t, rfl⟩ := T.exists_rightGerm_eq t
  obtain ⟨g₁, hzg₁, hg₁W⟩ := exists_basicOpen_preimage_le j hU hzW hz
  let t₁ := T.res (homOfLE hg₁W) t
  have hl : ∀ l, ∃ W' : Z.left.Opens, z ∈ W' ∧ ∃ h : W' ≤ j.left ⁻¹ᵁ X.left.basicOpen g₁,
      T.res (homOfLE h) (operatorScalar j (operatorsToPushforward j)
        (mulOn X _ (coordRestrict c g₁ l)) • t₁) = 0 := fun l => by
    have h := leftSMul_equationGerms (T := T) (c := c) j hz g₁ hzg₁ l 1 t₁
    rw [pow_one, pow_one, T.rightGerm_res (homOfLE hg₁W) hzg₁ t, ht l] at h
    obtain ⟨W', hzW', i, i', hW'⟩ := TopCat.Presheaf.germ_eq T.carrier.presheaf
      (U := j.left ⁻¹ᵁ X.left.basicOpen g₁) (V := j.left ⁻¹ᵁ X.left.basicOpen g₁) z hzg₁ hzg₁ _ 0
      (h.symm.trans (map_zero _).symm)
    exact ⟨W', hzW', i.le, hW'.trans (map_zero _)⟩
  choose W' hzW' hW'le hW' using hl
  let W₂ : Z.left.Opens := j.left ⁻¹ᵁ X.left.basicOpen g₁ ⊓ Finset.univ.inf W'
  have hinf : ∀ s : Finset (Fin d), z ∈ s.inf W' := fun s => by
    induction s using Finset.induction_on with
    | empty => exact trivial
    | insert l s _ ih => rw [Finset.inf_insert]; exact ⟨hzW' l, ih⟩
  have hzW₂ : z ∈ W₂ := ⟨hzg₁, hinf _⟩
  obtain ⟨g, hzg, hgW₂⟩ := exists_basicOpen_preimage_le j hU hzW₂ hz
  have hgg₁ := hgW₂.trans inf_le_left
  have hkill : ∀ l, operatorScalar j (operatorsToPushforward j)
      (mulOn X _ (coordRestrict c g l)) • T.res (homOfLE hgg₁) t₁ = 0 := fun l => by
    have h := congrArg (T.res (homOfLE (hgW₂.trans (inf_le_right.trans (Finset.inf_le
      (Finset.mem_univ l)))))) (hW' l)
    rw [bimoduleRes_res, bimoduleRes_smul, map_zero] at h
    refine Eq.trans (congrArg (· • T.res (homOfLE hgg₁) t₁) ?_) h
    refine (resRing_equationGerms j c g l).symm.trans ?_
    refine ((congrArg (resRing _ hgg₁) (resRing_equationGerms j c g₁ l)).symm.trans
      (resRing_resRing _ _ _ _)).symm
  obtain ⟨Q, hQ⟩ := (he.kashiwara j g).2.1 _ hkill
  refine ⟨ringGerm (differentialOperatorSheaf Z).obj z (j.left ⁻¹ᵁ X.left.basicOpen g) hzg Q, ?_⟩
  rw [← T.rightGerm_res (homOfLE (j.left.preimage_mono (X.left.basicOpen_le g))) hzg e₀]
  refine (T.op_ringGerm_smul hzg Q le_rfl hzg _).trans ((congrArg _ hQ).trans ?_)
  exact (T.rightGerm_res (homOfLE hgg₁) hzg t₁).trans (T.rightGerm_res (homOfLE hg₁W) hzg₁ t)

/-- The germ of the generator is free. -/
theorem GeneratesAlong.free
    (q : ringStalk (differentialOperatorSheaf Z).obj
      ((𝟙 Z.left.toTopCat : Z.left.toTopCat ⟶ Z.left.toTopCat) z))
    (hq : MulOpposite.op q • T.rightGerm (j.left ⁻¹ᵁ U) z hz e₀ = 0) : q = 0 := by
  obtain ⟨V, hzV, Q, rfl⟩ := DerivedTensor.exists_ringGerm_eq q
  let V' : Z.left.Opens := V ⊓ j.left ⁻¹ᵁ U
  rw [← T.rightGerm_res (homOfLE (inf_le_right : V' ≤ j.left ⁻¹ᵁ U))
      (show z ∈ V' from ⟨hzV, hz⟩) e₀,
    T.op_ringGerm_smul hzV Q (show V' ≤ (Opens.map (𝟙 _)).obj V from inf_le_left)] at hq
  obtain ⟨W', hzW', i, i', hW'⟩ := TopCat.Presheaf.germ_eq T.carrier.presheaf
    (U := V') (V := V') z ⟨hzV, hz⟩ ⟨hzV, hz⟩ _ 0 (hq.trans (map_zero _).symm)
  obtain ⟨g, hzg, hgW'⟩ := exists_basicOpen_preimage_le j hU hzW' hz
  have hgV : j.left ⁻¹ᵁ X.left.basicOpen g ≤ V := hgW'.trans (i.le.trans inf_le_left)
  have h := (congrArg (T.res (homOfLE hgW')) (hW'.trans (map_zero _))).trans (map_zero _)
  have hQ : restrictOperators Z hgV Q = 0 := by
    refine eq_zero_of_rightAction_res j (operatorsToPushforward j) T hU hb e₀ he.smul_eq
      he.eq_zero g (he.exists_torsion g) _ ?_
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (T.res_comp _ _ _)
    refine Eq.trans ?_ (T.res_act (homOfLE (hgW'.trans i.le))
      (show V' ≤ (Opens.map (𝟙 _)).obj V from inf_le_left) Q _).symm
    rw [← T.res_comp]
    exact T.act_map_right (homOfLE hgV) (selfNhds _).2 Q _
  refine (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) (differentialOperatorSheaf Z).obj
    (homOfLE hgV) z hzg Q).symm.trans ?_
  exact (congrArg _ hQ).trans (map_zero _)

end ClassicalLanglands
