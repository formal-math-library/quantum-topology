/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceGenerator
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageSliceBasis
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraHolonomic

/-!
# Equations on a bimodule generated along a coordinate subspace

Let a bimodule under the operators of `X` and of `Z` be generated over those of an affine open `U`
with coordinates adapted to `Z` by a section `e₀`, moved to the right by functions and tangent
fields and without annihilator on the right. The equations of `Z` act locally nilpotently, their
common kernel consists of the right multiples of `e₀`, and they generate the annihilator of `e₀`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open RelativeBimodule SixOperations

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
  {S : Sheaf (Opens.grothendieckTopology Z.left) RingCat.{u}}
  (φ : differentialOperatorSheaf X ⟶
    ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology Z.left)).obj S)
  (T : RelativeBimodule (𝟙 Z.left.toTopCat) S.obj (differentialOperatorSheaf Z).obj)
  {U : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U))

/-- The sections of `T` over the preimage as a module over the operators on `U`. -/
abbrev operatorsModule : Module (differentialOperatorsOn X U) (T.carrier.obj (op (f.left ⁻¹ᵁ U))) :=
  Module.compHom (R := S.obj.obj (op (f.left ⁻¹ᵁ U))) _ (φ.hom.app (op U)).hom

variable {r d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
  (hπ : Function.Surjective (preimageSections f U))
  (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal)
  (e₀ : T.carrier.obj (op (f.left ⁻¹ᵁ U)))
  (hfun : ∀ b : Γ(X.left, U), operatorScalar f φ (mulOn X U b) • e₀ =
    rightAction f T (mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U b)) e₀)
  (hfield : ∀ (i : Fin r) (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)),
    (∀ b, (evalOperators Z hV.isCompact Q).1 (preimageSections f U b) =
      preimageSections f U (c.deriv (.inl i) b)) →
    operatorScalar f φ ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op
      (Fin.castAdd d i)) • e₀ = rightAction f T Q e₀)
  (hgen : ∀ t, ∃ P : differentialOperatorsOn X U, operatorScalar f φ P • e₀ = t)
  (hinj : ∀ Q, rightAction f T Q e₀ = 0 → Q = 0)

/-- The right multiples of a section. -/
def rightMultiples :
    differentialOperatorsOn Z (f.left ⁻¹ᵁ U) →+ T.carrier.obj (op (f.left ⁻¹ᵁ U)) :=
  AddMonoidHom.mk' (fun Q => rightAction f T Q e₀) fun Q Q' =>
    LinearMap.congr_fun (map_add (T.act (selfNhds _).2) (MulOpposite.op Q) (MulOpposite.op Q')) e₀

omit [CharZero k] in
/-- An operator moved to the right on the section acts on its multiples by multiplication. -/
theorem smul_rightMultiples {P : differentialOperatorsOn X U}
    {Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)}
    (h : operatorScalar f φ P • e₀ = rightAction f T Q e₀) (Q' : _) :
    operatorScalar f φ P • rightMultiples f T e₀ Q' = rightMultiples f T e₀ (Q * Q') :=
  (rightAction_smul f φ T P Q' e₀).symm.trans
    ((congrArg (rightAction f T Q') h).trans (rightAction_mul f T Q Q' e₀).symm)

include hπ hker hfun hfield hgen hinj in
/-- The facts on one chart. -/
theorem kashiwara_of_generator :
    (∀ (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) (l : Fin d), ∃ p : ℕ,
      operatorScalar f φ (mulOn X U (c.coord (.inr l) ^ p)) • t = 0) ∧
    (∀ t, (∀ l, operatorScalar f φ (mulOn X U (c.coord (.inr l))) • t = 0) →
      ∃ Q, rightAction f T Q e₀ = t) ∧
    ∀ P : differentialOperatorsOn X U, operatorScalar f φ P • e₀ = 0 →
      P ∈ RightQuotient.leftIdeal (fun l => mulOn X U (c.coord (.inr l))) d := by
  let := operatorsModule f φ T (U := U)
  let : Algebra ℚ Γ(X.left, U) := ((algebraMap k Γ(X.left, U)).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨cV, hderiv⟩ := exists_coordinateSystem_deriv_eq c (preimageSections f U) hπ hker
  let Sl := sliceOn hU hV c (preimageSections f U) hπ hker hderiv
  let _ := Sl.ratModule (T.carrier.obj (op (f.left ⁻¹ᵁ U)))
  let Φ := differentialFrameOn X hU (c.reindex finSumFinEquiv)
  let Ψ := differentialFrameOn Z hV cV
  let j := rightMultiples f T e₀
  have hΦ := coe_differentialFrameOn_coeff X hU (c.reindex finSumFinEquiv)
  have hcoeff : ∀ b Q, Φ.coeff b • j Q = j (Ψ.coeff (Sl.proj b) • Q) := fun b Q => by
    rw [hΦ, coe_differentialFrameOn_coeff Z hV cV]
    exact smul_rightMultiples f φ T e₀ (hfun b) Q
  have hop : ∀ i Q, Φ.op (Fin.castAdd d i) • j Q = j (Ψ.op i • Q) := fun i Q =>
    smul_rightMultiples f φ T e₀ (hfield i _ fun b =>
      (differentialFrameOn_op_apply Z hV cV i _).trans (hderiv i b)) Q
  have hone : j 1 = e₀ := LinearMap.congr_fun (map_one (T.act (selfNhds (f.left ⁻¹ᵁ U)).2)) e₀
  have hspan : Submodule.span (differentialOperatorsOn X U) (Set.range j) = ⊤ :=
    eq_top_iff.2 fun t _ => by
      obtain ⟨P, rfl⟩ := hgen t
      exact Submodule.smul_mem _ P (Submodule.subset_span ⟨1, hone⟩)
  have htor : Sl.IsTorsion _ := Sl.isTorsion_of_generators j hcoeff hspan
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 hinj
  refine ⟨fun t l => (htor t l).imp fun p hp => (congrArg (· • t) (hΦ _)).symm.trans hp,
    fun t ht => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ⟩ := (Sl.bijective_kernelEmbedding j hcoeff hop hspan hj).2
      ⟨t, fun l => (congrArg (· • t) (hΦ _)).trans (ht l)⟩
    exact ⟨Q, congrArg Subtype.val hQ⟩
  · have h := Sl.mem_leftIdeal_of_generators j hcoeff hop hspan hj (P := P)
      ((congrArg (P • ·) hone).trans hP)
    rwa [show (fun l => Φ.coeff (Sl.coord l)) = fun l => mulOn X U (c.coord (.inr l)) from
      funext fun l => hΦ _] at h

section BasicOpen

variable [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] (hb : U ≤ f.left.coborderRange)
  (g : Γ(X.left, U))
  (hlift : ∀ t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g)), ∃ (n : ℕ) (t' : _),
    T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t' =
      operatorScalar f φ (mulOn X (X.left.basicOpen g)
        (restrictSections X (X.left.basicOpen_le g) g ^ n)) • t)
  (htor : ∀ t : T.carrier.obj (op (f.left ⁻¹ᵁ U)),
    T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t = 0 →
      ∃ n : ℕ, operatorScalar f φ (mulOn X U (g ^ n)) • t = 0)

/-- The equations of `Z`, restricted to a basic open. -/
abbrev coordRestrict (l : Fin d) : Γ(X.left, X.left.basicOpen g) :=
  restrictSections X (X.left.basicOpen_le g) (c.coord (.inr l))

include hb hker hfun hfield hgen hinj hlift htor in
omit [Smooth X.hom] hπ in
/-- The facts on the basic opens. -/
theorem kashiwara_of_generator_basicOpen :
    (∀ (t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g))) (l : Fin d), ∃ p : ℕ,
      operatorScalar f φ (mulOn X _ (coordRestrict c g l ^ p)) • t = 0) ∧
    (∀ t, (∀ l, operatorScalar f φ (mulOn X _ (coordRestrict c g l)) • t = 0) →
      ∃ Q, rightAction f T Q
        (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) = t) ∧
    ∀ P : differentialOperatorsOn X (X.left.basicOpen g), operatorScalar f φ P •
        T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ = 0 →
      P ∈ RightQuotient.leftIdeal (fun l => mulOn X _ (coordRestrict c g l)) d := by
  have hb' := (X.left.basicOpen_le g).trans hb
  obtain ⟨c', -, hc', hker', hfield'⟩ :=
    exists_adapted_basicOpen f φ T hU hb c hker e₀ hfield g
  have h := kashiwara_of_generator f φ T (hU.basicOpen g)
    (isAffineOpen_preimage_of_le_coborderRange f (hU.basicOpen g) hb') c'
    (surjective_preimageSections f (hU.basicOpen g) hb') hker' _
    (smul_res_eq_rightAction f φ T hU e₀ hfun g) hfield'
    (exists_smul_res_eq f φ T e₀ hgen g hlift)
    (eq_zero_of_rightAction_res f φ T hU hb e₀ hfun hinj g htor)
  simpa only [hc'] using h

end BasicOpen

end ClassicalLanglands
